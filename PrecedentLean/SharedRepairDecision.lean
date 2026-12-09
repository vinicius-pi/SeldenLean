import PrecedentLean.SharedRepairSearch

namespace PrecedentLean.SharedRepair.Search
open PrecedentGames BoundedWidthGames DeadlockEscapeFPT ReplyObligations UniformReadings VerifiedSolver DynamicCanavotto

def deletable (F : Family) (s : Side) (a : Nat) :=
  F.worlds.all fun w => decide ((F.record w a).outcome = s.flip)

def options (F : Family) (s : Side) (a : Nat) (E : List Nat) :=
  E.map Action.cite ++ (if deletable F s a then [.drop a] else [])

def instanceRows (F : Family) (f : Filing Nat) (s : Side) : Rows :=
  F.worlds.flatMap fun w => F.keys.flatMap fun a =>
    ((rows [F.record w a] f s).tail).map (options F s a)

private theorem row_mem {F f s L} : L ∈ instanceRows F f s ↔
    ∃ w ∈ F.worlds, ∃ a ∈ F.keys, ∃ E ∈ (rows [F.record w a] f s).tail, options F s a E = L := by
  simp only [instanceRows,List.mem_flatMap,List.mem_map]

private theorem choice_mem {F s a E x} : x ∈ options F s a E ↔
    (∃ i ∈ E, Action.cite i = x) ∨ (deletable F s a = true ∧ Action.drop a = x) := by
  cases h : deletable F s a <;> simp [options,h,eq_comm]

def factors (P : Plan) := P.filterMap fun | .cite i => some i | .drop _ => none
def drops (P : Plan) := P.filterMap fun | .cite _ => none | .drop a => some a

private theorem projections (P : Plan) :
    (factors P).length = P.countP cites ∧ (drops P).length = P.countP (fun a => !cites a) ∧
    (∀ i, i ∈ factors P ↔ .cite i ∈ P) ∧ (∀ i, i ∈ drops P ↔ .drop i ∈ P) := by
  induction P with
  | nil => simp [factors,drops]
  | cons a P ih =>
    obtain ⟨w,d,m,n⟩ := ih
    cases a <;> simp_all [factors,drops,cites,List.countP_cons]

private theorem packed (T D : List Nat) :
    let P := T.map Action.cite ++ D.map Action.drop
    factors P = T ∧ drops P = D := by
  simp [factors,drops,List.filterMap_append,List.filterMap_map,Function.comp_def]

private def reading (F : Family) (D : List Nat) : ReadingFamily Nat where
  readings := F.worlds
  nonempty := F.inhabited
  docket w := retained F w D
  consistent _ hw := retained_consistent hw

/-- Fill the immutable side obligation after all historical rows have been handled. -/
def finish (side T : List Nat) := if side.any T.contains then T else side.take 1

private theorem finish_ok {side T : List Nat} {k : Nat} (nonempty : side ≠ [])
    (pos : 0 < k) (cap : T.length ≤ k) :
    (finish side T).length ≤ k ∧ (∃ i ∈ side, i ∈ finish side T) ∧
      ∀ E : List Nat, E ⊆ side → (∃ i ∈ E, i ∈ T) → ∃ i ∈ E, i ∈ finish side T := by
  unfold finish
  split <;> rename_i test
  · refine ⟨cap,?_,fun _ _ hit => hit⟩
    simpa only [List.any_eq_true,List.contains_iff_mem] using test
  · cases side with
    | nil => exact False.elim (nonempty rfl)
    | cons i tail =>
      refine ⟨pos,⟨i,List.mem_cons_self,List.mem_cons_self⟩,?_⟩
      rintro E sub ⟨j,hj,mem⟩
      exact False.elim (test (List.any_eq_true.mpr ⟨j,sub hj,List.contains_iff_mem.mpr mem⟩))

private theorem inside {c : Case Nat} {f s E} (he : E ∈ (rows [c] f s).tail) :
    E ⊆ sideIds f s := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  exact fun _ h => (List.mem_filter.mp h).1

def deletionKeys (F : Family) (s : Side) (P : Plan) :=
  F.keys.filter fun a => (drops P).contains a && deletable F s a

private theorem plan_spec {F f s k m P} (nonempty : sideIds f s ≠ []) (pos : 0 < k)
    (fit : Fits k m (instanceRows F f s) P) :
    let D := deletionKeys F s P
    let T := finish (sideIds f s) (factors P)
    Eligible F s D ∧ D.Nodup ∧ D.length ≤ m ∧ T.length ≤ k ∧ Hits T (jointRows (reading F D) f s) := by
  let D := deletionKeys F s P
  let side := sideIds f s
  let T := factors P
  have proj := projections P
  obtain ⟨width,mandatory,keep⟩ := finish_ok nonempty pos (proj.1 ▸ fit.1)
  have dataD {a} : a ∈ D ↔ a ∈ F.keys ∧ a ∈ drops P ∧ deletable F s a = true := by
    simp [D,deletionKeys]
  have hits : Hits (finish side T) (jointRows (reading F D) f s) := by
    intro E he
    obtain ⟨w,hw,hrow⟩ := List.mem_flatMap.mp he
    change E ∈ rows (retained F w D) f s at hrow
    rw [retained_rows] at hrow
    rcases List.mem_cons.mp hrow with rfl | hrow
    · exact mandatory
    obtain ⟨a,ha,entry⟩ := List.mem_flatMap.mp hrow
    obtain ⟨key,notDel⟩ := List.mem_filter.mp ha
    obtain ⟨x,hx,xP⟩ := fit.2.2 _ (row_mem.mpr ⟨w,hw,a,key,E,entry,rfl⟩)
    rcases choice_mem.mp hx with ⟨i,hi,rfl⟩ | ⟨ok,rfl⟩
    · exact keep E (inside entry) ⟨i,hi,(proj.2.2.1 i).mpr xP⟩
    · exact False.elim ((of_decide_eq_true notDel) (dataD.mpr ⟨key,(proj.2.2.2 a).mpr xP,ok⟩))
  have nd : D.Nodup := F.distinct.filter _
  refine ⟨?_,nd,?_,width,hits⟩
  · intro a h
    obtain ⟨key,_,ok⟩ := dataD.mp h
    exact ⟨key,fun w hw => of_decide_eq_true (List.all_eq_true.mp ok w hw)⟩
  · exact Nat.le_trans (FiniteCapacity.length_bound nd (fun _ h => (dataD.mp h).2.1)) (proj.2.1 ▸ fit.2.1)

theorem from_plan {F f s k m P} (nonempty : sideIds f s ≠ []) (pos : 0 < k)
    (fit : Fits k m (instanceRows F f s) P) : SharedRepairable F f s k m := by
  obtain ⟨elig,nd,cost,width,hits⟩ := plan_spec nonempty pos fit
  obtain ⟨r,hs,ok⟩ := (uniform_side_reply_iff_hitting_set _ _ _ _).mpr ⟨_,width,hits⟩
  exact ⟨r,_,hs,elig,nd,cost,ok⟩

theorem to_plan {F f s k m} (h : SharedRepairable F f s k m) :
    sideIds f s ≠ [] ∧ 0 < k ∧ ∃ P, Fits k m (instanceRows F f s) P := by
  obtain ⟨r,D,rfl,elig,_,cost,legal⟩ := h
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ F.inhabited
  have valid := legal w hw
  let T := r.ratio.map Factor.id
  let P := T.map Action.cite ++ D.map Action.drop
  obtain ⟨fac,del⟩ := packed T D
  have proj := projections P
  have hit := ((legal_ratio_iff_hits (retained_consistent hw) valid.1.1).mp valid).2
  obtain ⟨i,hi,_⟩ := hit _ List.mem_cons_self
  change i ∈ sideIds f r.outcome at hi
  refine ⟨fun e => List.not_mem_nil (e ▸ hi),Nat.lt_of_lt_of_le (List.length_pos_iff.mpr r.ratio_nonempty) valid.2,
    P,?_,?_,?_⟩
  · rw [←proj.1,fac,List.length_map]; exact valid.2
  · rwa [←proj.2.1,del]
  · intro L hL
    obtain ⟨v,hv,a,key,E,entry,rfl⟩ := row_mem.mp hL
    by_cases deleted : a ∈ D
    · have ok := (elig a deleted).2
      refine ⟨.drop a,choice_mem.mpr (.inr ⟨List.all_eq_true.mpr (fun v hv => decide_eq_true (ok v hv)),rfl⟩),?_⟩
      exact (proj.2.2.2 a).mp (del.symm ▸ deleted)
    · have mem : E ∈ rows (retained F v D) f r.outcome := by
        rw [retained_rows]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨key,decide_eq_true deleted⟩,entry⟩)
      obtain ⟨j,hj,used⟩ := ((legal_ratio_iff_hits (retained_consistent hv) valid.1.1).mp (legal v hv)).2 E mem
      exact ⟨.cite j,choice_mem.mpr (.inl ⟨j,hj,rfl⟩),(proj.2.2.1 j).mp (fac.symm ▸ used)⟩

def solve (F : Family) (f : Filing Nat) (s : Side) (k m : Nat) : Result :=
  if sideIds f s = [] ∨ k = 0 then (none,1) else run (k+m) k m (instanceRows F f s)

theorem solve_exact (F f s k m) :
    (∃ P, (solve F f s k m).1 = some P) ↔ SharedRepairable F f s k m := by
  constructor
  · rintro ⟨P,hP⟩
    unfold solve at hP
    split at hP
    · cases hP
    · rename_i valid
      exact from_plan (fun h => valid (.inl h)) (Nat.pos_of_ne_zero (fun h => valid (.inr h))) (sound hP)
  · intro h
    obtain ⟨ne,pos,P,fit⟩ := to_plan h
    have good : ¬ (sideIds f s = [] ∨ k = 0) := fun bad => bad.elim ne (Nat.ne_of_gt pos)
    simpa only [solve,ite_eq_right good] using complete (Nat.le_refl _) fit

theorem solve_calls (F f s k m d) (arity : ∀ w ∈ F.worlds, ∀ a ∈ F.keys,
    ∀ E ∈ (rows [F.record w a] f s).tail, E.length ≤ d) :
    (solve F f s k m).2 ≤ geomSum (d+1) (k+m) := by
  unfold solve
  split
  · cases k+m <;> simp [geomSum]
  · apply node_bound
    intro L h
    obtain ⟨w,hw,a,ha,E,he,rfl⟩ := row_mem.mp h
    have bound := arity w hw a ha E he
    cases test : deletable F s a <;> simp [options,test] <;> omega

/-- Concrete deletion IDs and citation IDs. A history discharged entirely by deletions
uses the first permitted citation. The side filter also makes the interface total on raw plans. -/
def materialize (F : Family) (f : Filing Nat) (s : Side) (P : Plan) :=
  (deletionKeys F s P, (finish (sideIds f s) (factors P)).filter (sideIds f s).contains)

def repair (F : Family) (f : Filing Nat) (s : Side) (k m : Nat) :=
  (solve F f s k m).1.map (materialize F f s)

private theorem side_mem {i s f} :
    i ∈ sideIds f s ↔ (⟨i,s⟩ : Factor Nat) ∈ f.scenario := by
  constructor
  · intro h
    obtain ⟨⟨j,t⟩,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨old,pol⟩ := List.mem_filter.mp mem
    obtain rfl : t = s := beq_iff_eq.mp pol
    exact old
  · intro h
    exact List.mem_map.mpr ⟨⟨i,s⟩,List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩

theorem repair_sound {F f s k m D T} (answer : repair F f s k m = some (D,T)) :
    Eligible F s D ∧ D.Nodup ∧ D.length ≤ m ∧ ∃ r : Case Nat, r.outcome = s ∧
      r.ratio.map Factor.id = T ∧ ∀ w ∈ F.worlds, LegalReplyBounded k (retained F w D) f r := by
  obtain ⟨P,found,eq⟩ := Option.map_eq_some_iff.mp answer
  cases eq
  unfold solve at found
  split at found
  · cases found
  rename_i good
  have pos := Nat.pos_of_ne_zero (fun h => good (.inr h))
  obtain ⟨ok,nd,cost,len,hit⟩ := plan_spec (fun h => good (.inl h)) pos (sound found)
  let U := finish (sideIds f s) (factors P)
  let kept := U.filter (sideIds f s).contains
  let F' := reading F (deletionKeys F s P)
  have covers : Hits kept (jointRows F' f s) := by
    intro E he
    obtain ⟨i,hi,inU⟩ := hit E he
    obtain ⟨w,_,hrow⟩ := List.mem_flatMap.mp he
    have valid : i ∈ sideIds f s := by
      rcases List.mem_cons.mp hrow with rfl | tail
      · exact hi
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp tail
      exact (List.mem_filter.mp hi).1
    exact ⟨i,hi,List.mem_filter.mpr ⟨inU,List.contains_iff_mem.mpr valid⟩⟩
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ F.inhabited
  obtain ⟨i,_,hi⟩ := covers (sideIds f s) (List.mem_flatMap.mpr ⟨w,hw,List.mem_cons_self⟩)
  let r : Case Nat := {
    name := f.id, facts := f.scenario, outcome := s, ratio := kept.map (onSide s)
    ratio_nonempty := fun e => List.not_mem_nil (e ▸ List.mem_map_of_mem (f := onSide s) hi)
    ratio_in_facts := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact side_mem.mp (List.contains_iff_mem.mp (List.mem_filter.mp ha).2)
    ratio_polarity := by intro x hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; rfl }
  have ids : r.ratio.map Factor.id = kept := by
    change (kept.map (onSide s)).map Factor.id = kept
    simp [List.map_map,onSide,Function.comp_def]
  refine ⟨ok,nd,cost,r,rfl,ids,?_⟩
  apply (uniform_legal_ratio_iff_hits F' (r := r) (f := f) ⟨rfl,rfl⟩).mpr
  refine ⟨?_,ids ▸ covers⟩
  change (kept.map _).length ≤ k
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) len

theorem repair_none_iff (F f s k m) :
    repair F f s k m = none ↔ ¬ SharedRepairable F f s k m := by
  rw [←solve_exact]
  unfold repair
  cases (solve F f s k m).1 <;> simp

end PrecedentLean.SharedRepair.Search
