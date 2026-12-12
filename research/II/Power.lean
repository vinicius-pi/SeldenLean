import research.II.Examples

/-! Every Boolean vector of length n yields a different world profile.
This family uses no repeated record and no initially won world.
The entire dual language at horizon one is independent of the vector. -/
namespace PrecedentLean.Power
open PrecedentGames CapturePolicy BoundedWidthGames Language Fixtures

abbrev Bits (n : Nat) := Fin n → Bool
variable {n : Nat}

def fresh (i : Fin n) := p (i.val+1)
def subject (n : Nat) : Filing Nat :=
  ⟨"",[p 0,d 0,d 1] ++ (List.finRange n).map fresh⟩

def block (u : Bits n) : Case Nat :=
  ⟨"",d 0 :: p (n+1) :: ((List.finRange n).filter (fun i => !u i)).map fresh,
    [d 0],.defendant,by simp,by simp [SubFactors],by simp [d]⟩

def mask (u : Bits n) (w : Nat) : Bits n :=
  if w = 1 then u else fun i => decide (i.val < w-2)

def books (u : Bits n) (w : Nat) : CaseBase Nat :=
  if w = 0 then guardPair else block (mask u w) :: guardPair

def state (u : Bits n) : Position Nat Nat := ⟨List.range (n+2), books u⟩
def issue (n : Nat) (wide : Bool) : Game Nat :=
  ⟨1,[subject n],if wide then (subject n).scenario else [p 0,d 0,d 1],.plaintiff⟩

theorem forbidden (u : Bits n) (i : Fin n) :
    fresh i ∈ (block u).facts ↔ u i = false := by
  have ne : i.val ≠ n := Nat.ne_of_lt i.isLt
  simp [block, fresh, p, d, ne, Fin.val_inj]

theorem guards : Consistent guardPair := by
  rw [Consistent, inconsistent_iff_pairwise_conflict]
  decide

theorem absent (u : Bits n) : p 0 ∉ (block u).facts := by
  intro m
  rcases List.mem_cons.mp m with h|m
  · cases h
  rcases List.mem_cons.mp m with h|m
  · cases h
  obtain ⟨i,_,h⟩ := List.mem_map.mp m
  cases h

theorem clean (u : Bits n) (w : Nat) :
    Consistent (books u w) ∧ (books u w).Nodup := by
  unfold books
  split
  · exact ⟨guards,by decide⟩
  · refine ⟨(WidthOne.cons_iff guards _).mpr ?_,List.nodup_cons.mpr ⟨?_,by decide⟩⟩
    · intro c h clash
      have t : p 0 ∈ c.ratio := by
        rcases List.mem_cons.mp h with h|h
        · rw [h]; exact List.mem_cons_self
        · rw [List.mem_singleton.mp h]; exact List.mem_cons_self
      exact absent _ (clash.2.2 _ t)
    · intro h
      have h' : (block (mask u w)).outcome = .plaintiff := by
        rcases List.mem_cons.mp h with h|h
        · rw [h]; rfl
        · rw [List.mem_singleton.mp h]; rfl
      cases h'

def response {a : Factor Nat} (h : a ∈ (subject n).scenario) : Case Nat :=
  ⟨"",(subject n).scenario,[a],a.side,by simp,by simpa [SubFactors] using h,by simp⟩

def ruling (i : Fin n) : Case Nat := response (n := n) (a := fresh i)
  (by simp [subject])
def common (n : Nat) : Case Nat := response (n := n) (a := p 0) (by simp [subject])

theorem enabled (u : Bits n) (w : Nat) (i : Fin n) :
    LegalReplyBounded 1 (books u w) (subject n) (ruling i) ↔
      w = 0 ∨ mask u w i = true := by
  have h : ¬ PairwiseConflict (ruling i) (block (mask u w)) ↔ mask u w i = true := by
    change ¬ (Side.plaintiff = Side.defendant.flip ∧
      SubFactors [fresh i] (block (mask u w)).facts ∧ SubFactors [d 0] (subject n).scenario) ↔ _
    simp [SubFactors, Side.flip, forbidden,subject]
  have hm : MatchesFiling (subject n) (ruling i) := ⟨rfl,rfl⟩
  have hw : (ruling i).ratio.length ≤ 1 := Nat.le_refl _
  rw [LegalReplyBounded,LegalReply,Permissible,WidthOne.cons_iff (clean u w).1]
  have hg : ∀ c ∈ guardPair, ¬PairwiseConflict (ruling i) c := by
    simp [guardPair,PairwiseConflict,ruling,response,pin,Side.flip,fresh,p]
  simp only [hm,hw,true_and,and_true]
  unfold books
  split
  · next e => simp [e]; exact hg
  · next e => simp [e,h]; exact fun _ => hg

theorem faithful (u v : Bits n)
    (eq : ∀ i : Fin n, LegalReplyBounded 1 (books u 1) (subject n) (ruling i) ↔
        LegalReplyBounded 1 (books v 1) (subject n) (ruling i)) : u = v := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simpa [enabled,mask] using eq i

theorem always (u : Bits n) (w : Nat) :
    LegalReplyBounded 1 (books u w) (subject n) (common n) := by
  refine ⟨⟨⟨rfl,rfl⟩,(WidthOne.cons_iff (clean u w).1 _).mpr ?_⟩,Nat.le_refl _⟩
  have hg : ∀ c ∈ guardPair, ¬PairwiseConflict (common n) c := by
    simp [guardPair,PairwiseConflict,common,response,pin,Side.flip,p]
  unfold books
  split
  · exact hg
  · intro c h
    rcases List.mem_cons.mp h with h|h
    · subst c
      exact fun clash => absent _ (clash.2.1 _ List.mem_cons_self)
    · exact hg c h

theorem no_source (u : Bits n) (w : Nat) (b : Bool) :
    ∀ c ∈ books u w, ¬ Supports c (issue n b).q .plaintiff := by
  have l0 : d 0 ∈ ((issue n b).q.forSide Side.defendant) := by
    cases b <;> simp [issue,subject,Scenario.forSide,d]
  have l1 : d 1 ∈ ((issue n b).q.forSide Side.defendant) := by
    cases b <;> simp [issue,subject,Scenario.forSide,d]
  have hg : ∀ c ∈ guardPair, ¬Supports c (issue n b).q .plaintiff := by
    intro c h s
    rcases List.mem_cons.mp h with h|h
    · have o := s.2.2 _ l1
      rw [h] at o
      revert o
      decide
    · have o := s.2.2 _ l0
      rw [List.mem_singleton.mp h] at o
      revert o
      decide
  unfold books
  split
  · exact hg
  · intro c h
    rcases List.mem_cons.mp h with h|h
    · rw [h]
      intro s
      cases s.1
    · exact hg c h

theorem first (u : Bits n) : 0 ∈ (state u).W := by simp [state]

theorem ongoing (u : Bits n) (b : Bool) : done (issue n b) (state u) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have t : ParaForced (books u 0) (issue n b).q .plaintiff :=
    of_decide_eq_true (List.all_eq_true.mp h 0 (first u))
  obtain ⟨c,hc,s⟩ := (paraForced_conservative_extension _ (clean u 0).1 ..).mp t
  exact no_source u 0 b c hc s

theorem good (u : Bits n) (b : Bool) : legal (issue n b) (state u) (subject n) = true := by
  have a : admissible (subject n) = true := by
    simp [admissible, subject, Scenario.forSide, p, d]
  rw [legal,a,Bool.true_and,playable_exact]
  exact fun w _ => ⟨_,always u w⟩

theorem shared (u : Bits n) (b : Bool) (r : Case Nat) :
    r ∈ obs (issue n b) (state u) (subject n) ↔
    LegalReplyBounded 1 guardPair (subject n) r := by
  rw [obs, reachable_exact]
  constructor
  · rintro ⟨w,_,⟨hm,hc⟩,hw⟩
    refine ⟨⟨hm,(WidthOne.cons_iff guards r).mpr ?_⟩,hw⟩
    intro c m
    apply (WidthOne.cons_iff (clean u w).1 r).mp hc
    unfold books
    split <;> simp [m]
  · exact fun h => ⟨0,first u,h⟩

theorem after (u : Bits n) (b : Bool) {r : Case Nat}
    (hr : LegalReplyBounded 1 guardPair (subject n) r) :
    done (issue n b) (step (issue n b) (state u) (subject n) r) = true ↔
    Supports r (issue n b).q .plaintiff := by
  simp only [done,terminal,List.all_eq_true,step,survivors_exact]
  constructor
  · intro h
    have k := of_decide_eq_true (h 0 ⟨first u,hr⟩)
    obtain ⟨c,hc,s⟩ := (paraForced_conservative_extension _ hr.1.2 ..).mp k
    rcases List.mem_cons.mp hc with rfl|m
    · exact s
    · exact False.elim (no_source u 0 b c m s)
  · rintro s w ⟨_,h⟩
    apply decide_eq_true
    exact (paraForced_conservative_extension _ h.1.2 ..).mpr ⟨r,List.mem_cons_self,s⟩

theorem collapse (u v : Bits n) (b : Bool) :
    Same (issue n b) (state u) (state v) 1 := by
  have eq (r) (h : LegalReplyBounded 1 guardPair (subject n) r) :
      done (issue n b) (step (issue n b) (state u) (subject n) r) =
      done (issue n b) (step (issue n b) (state v) (subject n) r) :=
    Bool.eq_iff_iff.mpr ((after u b h).trans (after v b h).symm)
  intro polarity a
  have pool : (issue n b).P = [subject n] := rfl
  have z (t : Bits n) (r) (c : Advice Nat 0) (x : Bool) :
      run (issue n b) (step (issue n b) (state t) (subject n) r) x 0 c =
      (done (issue n b) (step (issue n b) (state t) (subject n) r) == x) := rfl
  apply Bool.eq_iff_iff.mpr
  cases polarity with
  | true =>
    simp only [pos,ongoing,Bool.false_eq_true,false_or,pool,List.mem_singleton,
      exists_eq_left,good,true_and,shared,z]
    exact forall_congr' fun r => forall_congr' fun h => by rw [eq r h]
  | false =>
    simp only [neg,ongoing,true_and,pool,List.mem_singleton,forall_eq,true_implies,good,shared,z]
    apply exists_congr
    intro r
    exact and_congr_right fun h => by rw [eq r h]

theorem all_support {r : Case Nat} (hr : LegalReplyBounded 1 guardPair (subject n) r) :
    Supports r (issue n true).q .plaintiff := by
  have sub : SubFactors r.ratio (subject n).scenario := hr.1.1.2 ▸ r.ratio_in_facts
  have win : r.outcome = .plaintiff := by
    cases e : r.outcome with
    | plaintiff => rfl
    | defendant =>
      have avoid := (WidthOne.cons_iff guards r).mp hr.1.2
      have small := hr.2
      have ne := r.ratio_nonempty
      cases h : r.ratio with
      | nil => contradiction
      | cons x xs =>
        have z : xs = [] := by simpa [h] using small
        subst xs
        have m := sub x (by simp [h])
        have side := r.ratio_polarity x (by simp [h])
        rw [e] at side
        simp only [subject,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
          List.mem_map] at m
        have clash (j : Nat) (m : pin (p 0) (d j) ∈ guardPair) (t : x = d j) : False := by
          apply avoid _ m
          refine ⟨e,?_,?_⟩
          · simp [h,t,pin,SubFactors]
          · rw [hr.1.1.2]
            simp [pin,SubFactors,subject]
        rcases m with (rfl|a|a)|⟨i,_,rfl⟩
        · cases side
        · exact False.elim (clash 0 (by decide) a)
        · exact False.elim (clash 1 (by decide) a)
        · cases side
  refine ⟨win,sub,fun t ht => ?_⟩
  rw [hr.1.1.2]
  exact (List.mem_filter.mp ht).1

theorem success (u : Bits n) : possible (issue n true) (state u) true 1 := by
  apply tree_complete
  simp only [search, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.all_eq_true]
  have l := good u true
  simp only [legal,Bool.and_eq_true] at l
  refine .inr ⟨subject n,List.mem_cons_self,l,fun r hr => ?_⟩
  have valid := (shared u true r).mp hr
  exact (after u true valid).mpr (all_support valid)

theorem failure (u : Bits n) (i : Fin n) : possible (issue n false) (state u) false 1 := by
  apply tree_complete
  have t : terminal (state u).W (state u).D (issue n false).q (issue n false).s = false :=
    ongoing u false
  have p : (issue n false).P = [subject n] := rfl
  have legal0 : LegalReplyBounded 1 guardPair (subject n) (ruling i) :=
    (enabled u 0 i).mpr (.inl rfl)
  have no : ¬ Supports (ruling i) (issue n false).q .plaintiff := by
    intro s
    have mem := s.2.1 (fresh i) List.mem_cons_self
    rcases List.mem_cons.mp mem with h|m
    · cases h
    rcases List.mem_cons.mp m with h|m
    · cases h
    cases congrArg Factor.side (List.mem_singleton.mp m)
  have notDone := Bool.eq_false_iff.mpr (fun h => no ((after u false legal0).mp h))
  rw [search, t, Bool.false_or, p, List.any_eq_false]
  intro f hf
  rw [List.mem_singleton.mp hf]
  intro h
  simp only [Bool.and_eq_true,List.all_eq_true] at h
  have c := h.2 (ruling i) ((shared u false _).mpr legal0)
  exact Bool.false_ne_true (notDone.symm.trans c)

#print axioms collapse
#print axioms faithful
#print axioms success
#print axioms failure

-- Count actual legal occurrences, allowing both worlds and replies to be permuted.
def incidence (u : Bits n) (i : Fin n) (w : Nat) :=
  (BoundedSearch.replies 1 (books u w) (subject n)).contains (ruling i)

def degree (u : Bits n) (i : Fin n) := (state u).W.countP (incidence u i)
def spectrum (u : Bits n) := (List.finRange n).map (degree u)

theorem tally (u : Bits n) (i : Fin n) (m : Nat) :
    (List.range (m+2)).countP (incidence u i) =
      1 + (if u i then 1 else 0) + (m - (i.val+1)) := by
  have eq (w : Nat) : incidence u i w = true ↔ w = 0 ∨ mask u w i = true := by
    rw [incidence,List.contains_iff_mem,BoundedSearch.replies_exact,enabled]
  induction m with
  | zero =>
    change [0,1].countP (incidence u i) = _
    simp [List.countP_cons,eq,mask,Nat.add_comm]
  | succ m ih =>
    rw [List.range_succ,List.countP_append,List.countP_singleton,ih]
    have t : incidence u i (m+2) = true ↔ i.val < m := by simp [eq,mask]
    simp only [t]
    by_cases h : i.val < m
    · rw [ite_eq_left h, Nat.succ_sub (show i.val + 1 ≤ m from h), Nat.add_assoc]
    · have l := Nat.le_of_not_gt h
      rw [ite_eq_right h, Nat.sub_eq_zero_of_le (Nat.le_succ_of_le l),
          Nat.sub_eq_zero_of_le (Nat.succ_le_succ l), Nat.add_zero]

theorem height (u : Bits n) (i : Fin n) :
    degree u i = n - i.val + (if u i then 1 else 0) := by
  change (List.range (n+2)).countP _ = _
  rw [tally]
  rw [Nat.add_right_comm, Nat.add_comm 1, ← Nat.sub_sub,
    Nat.sub_add_cancel (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact i.isLt))]

theorem decreasing (u : Bits n) : (spectrum u).Pairwise (· ≥ ·) := by
  apply List.pairwise_map.mpr
  apply (List.pairwise_lt_finRange n).imp
  intro i j h
  rw [height,height]
  have one : (if u j then 1 else 0) ≤ 1 := by cases u j <;> decide
  have step : n - j.val ≤ n - i.val - 1 := by
    rw [Nat.sub_sub]
    exact Nat.sub_le_sub_left h n
  have enough : 1 ≤ n - i.val := Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact i.isLt)
  have t := Nat.add_le_add step one
  rw [Nat.sub_add_cancel enough] at t
  exact Nat.le_trans t (Nat.le_add_right _ _)

theorem rigid (u v : Bits n) (same : (spectrum u).Perm (spectrum v)) : u = v := by
  have e := List.Perm.eq_of_pairwise (fun _ _ _ _ h t => Nat.le_antisymm t h)
    (decreasing u) (decreasing v) same
  funext i
  have h := List.map_inj_left.mp e i (List.mem_finRange i)
  rw [height,height] at h
  have t := Nat.add_left_cancel h
  cases a : u i <;> cases b : v i <;> rw [a,b] at t <;> first | rfl | cases t

#print axioms tally
#print axioms decreasing
#print axioms height
#print axioms rigid
end PrecedentLean.Power
