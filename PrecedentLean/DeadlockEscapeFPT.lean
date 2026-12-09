import PrecedentLean.DynamicCanavotto
import PrecedentLean.FiniteCapacity

namespace PrecedentLean.DeadlockEscapeFPT
open PrecedentGames BoundedWidthGames VerifiedSolver ReplyObligations DynamicCanavotto

private abbrev Result := Option (List Nat) × Nat

/-- Try the children of one node from left to right. The counter is the sum of the
recursive node counts actually visited, including failed children before a success. -/
private def branches (child : Nat → Result) : List Nat → Result
  | [] => (none,0)
  | x::xs =>
    let (answer,work) := child x
    match answer with
    | some T => (some (x::T),work)
    | none =>
      let (next,rest) := branches child xs
      (next,work+rest)

private def remaining (x : Nat) (H : List (List Nat)) := H.filter (fun E ↦ !E.contains x)

private def search : Nat → List (List Nat) → Result
  | _,[] => (some [],1)
  | 0,_::_ => (none,1)
  | k+1,E::H =>
    let (answer,children) := branches (fun x ↦ search k (remaining x H)) E
    (answer,1+children)

def hittingSetFPT (k : Nat) (H : List (List Nat)) := (search k H).1
def hittingSetFPTSteps (k : Nat) (H : List (List Nat)) := (search k H).2

def geomSum (d : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => 1+d*geomSum d k

private theorem branch_sound {child : Nat → Result} {E T} (ok : (branches child E).1 = some T) :
    ∃ x ∈ E, ∃ S, (child x).1 = some S ∧ T = x::S := by
  induction E with
  | nil => cases ok
  | cons x xs ih =>
    cases h : (child x).1 with
    | some S => simp only [branches,h,Option.some.injEq] at ok; exact ⟨x,List.mem_cons_self,S,h,ok.symm⟩
    | none =>
      obtain ⟨y,hy,S,yes,eq⟩ := ih (by simpa only [branches,h] using ok)
      exact ⟨y,List.mem_cons_of_mem _ hy,S,yes,eq⟩

private theorem branch_complete {child : Nat → Result} {E : List Nat}
    (yes : ∃ x ∈ E, ∃ S, (child x).1 = some S) : ∃ T, (branches child E).1 = some T := by
  induction E with
  | nil => obtain ⟨_,bad,_⟩ := yes; cases bad
  | cons x xs ih =>
    cases h : (child x).1 with
    | some T => exact ⟨x::T,by simp only [branches,h]⟩
    | none =>
      obtain ⟨y,hy,S,ok⟩ := yes
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [h] at ok; cases ok
      · obtain ⟨T,e⟩ := ih ⟨y,hy,S,ok⟩
        exact ⟨T,by simpa only [branches,h] using e⟩

private theorem branch_cost (child : Nat → Result) (E : List Nat) (b : Nat)
    (small : ∀ x ∈ E, (child x).2 ≤ b) : (branches child E).2 ≤ E.length*b := by
  induction E with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx := small x List.mem_cons_self
    have tail := ih (fun y hy ↦ small y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*b) b]
    cases e : (child x).1 with
    | some _ => simpa only [branches,e] using Nat.le_add_right_of_le (k := xs.length*b) hx
    | none => simpa only [branches,e] using Nat.add_le_add hx tail

private theorem rem_mem {x E H} : E ∈ remaining x H ↔ E ∈ H ∧ x ∉ E := by
  simp only [remaining,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff]
  exact and_congr Iff.rfl (not_congr List.contains_iff_mem)

theorem hittingSetFPT_sound {k H T} (ok : hittingSetFPT k H = some T) : T.length ≤ k ∧ Hits T H := by
  induction k generalizing H T with
  | zero =>
    cases H with
    | nil => obtain rfl : ([] : List Nat) = T := Option.some.inj ok; exact ⟨Nat.le_refl _,fun _ h ↦ nomatch h⟩
    | cons E H => cases ok
  | succ k ih =>
    cases H with
    | nil => obtain rfl : ([] : List Nat) = T := Option.some.inj ok; exact ⟨Nat.zero_le _,fun _ h ↦ nomatch h⟩
    | cons E H =>
      obtain ⟨x,hx,S,yes,rfl⟩ := branch_sound (child := fun x ↦ search k (remaining x H)) ok
      obtain ⟨len,hit⟩ := ih yes
      refine ⟨Nat.succ_le_succ len,?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨x,hx,List.mem_cons_self⟩
      · by_cases present : x ∈ e
        · exact ⟨x,present,List.mem_cons_self⟩
        · obtain ⟨y,hy,mem⟩ := hit e (rem_mem.mpr ⟨he,present⟩)
          exact ⟨y,hy,List.mem_cons_of_mem _ mem⟩

theorem hittingSetFPT_complete {k H} (existsHit : ∃ T, List.length T ≤ k ∧ Hits T H) :
    ∃ T, hittingSetFPT k H = some T := by
  induction k generalizing H with
  | zero =>
    cases H with
    | nil => exact ⟨[],rfl⟩
    | cons E H =>
      obtain ⟨T,sz,hit⟩ := existsHit
      obtain rfl : T = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp sz)
      obtain ⟨_,_,bad⟩ := hit E List.mem_cons_self
      cases bad
  | succ k ih =>
    cases H with
    | nil => exact ⟨[],rfl⟩
    | cons E H =>
      obtain ⟨T,len,hit⟩ := existsHit
      obtain ⟨x,hx,mem⟩ := hit E List.mem_cons_self
      have short : (T.erase x).length ≤ k := by
        apply Nat.le_of_succ_le_succ
        change (T.erase x).length+1 ≤ k+1
        rw [erase_length mem]; exact len
      have hits : Hits (T.erase x) (remaining x H) := by
        intro e h
        obtain ⟨inH,ne⟩ := rem_mem.mp h
        obtain ⟨y,hy,found⟩ := hit e (List.mem_cons_of_mem _ inH)
        exact ⟨y,hy,erase_keeps (show y ≠ x from fun eq ↦ ne (eq ▸ hy)) found⟩
      obtain ⟨S,e⟩ := ih ⟨T.erase x,short,hits⟩
      exact branch_complete (child := fun x ↦ search k (remaining x H)) ⟨x,hx,S,e⟩

/-- Exact visited-node counter. For d=1 its majorant is k+1; d=0 has one
node. Scanning and removing rows adds polynomial input work per visited node. -/
theorem hittingSetFPT_calls (d k : Nat) (H : List (List Nat)) (bounded : ∀ E ∈ H, E.length ≤ d) :
    hittingSetFPTSteps k H ≤ geomSum d k := by
  induction k generalizing H with
  | zero => cases H <;> exact Nat.le_refl 1
  | succ k ih =>
    cases H with
    | nil => exact Nat.le_add_right _ _
    | cons E H =>
      apply Nat.add_le_add_left _ 1
      exact Nat.le_trans (branch_cost _ E (geomSum d k)
        (fun x _ ↦ ih (remaining x H) (fun e he ↦ bounded _ (List.mem_cons_of_mem _ (rem_mem.mp he).1))))
        (Nat.mul_le_mul_right _ (bounded E List.mem_cons_self))

def onSide (s : Side) (i : Nat) : Factor Nat := ⟨i,s⟩

private theorem ids_mem {f s i} : i ∈ sideIds f s ↔ onSide s i ∈ f.scenario := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨original,side⟩ := List.mem_filter.mp m
    obtain rfl : b = s := beq_iff_eq.mp side
    exact original
  · intro h
    exact List.mem_map.mpr ⟨onSide s i,List.mem_filter.mpr ⟨h,beq_iff_eq.mpr rfl⟩,rfl⟩

private theorem row_inside {G f s E} (he : E ∈ rows G f s) : E ⊆ sideIds f s := by
  rcases List.mem_cons.mp he with rfl | h
  · exact fun _ hx ↦ hx
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact fun _ hx ↦ (List.mem_filter.mp hx).1

private def cited (f : Filing Nat) (s : Side) (S : List Nat) :=
  S.filter (fun i ↦ (sideIds f s).contains i)

private theorem retain {G f s S} (hits : Hits S (rows G f s)) :
    Hits (cited f s S) (rows G f s) := by
  intro E he
  obtain ⟨i,hi,hs⟩ := hits E he
  exact ⟨i,hi,List.mem_filter.mpr ⟨hs,List.contains_iff_mem.mpr (row_inside he hi)⟩⟩

private def fromHits (G : CaseBase Nat) (f : Filing Nat) (s : Side) (S : List Nat)
    (hit : Hits S (rows G f s)) : Case Nat where
  name := f.id
  facts := f.scenario
  outcome := s
  ratio := (cited f s S).map (onSide s)
  ratio_nonempty := by
    obtain ⟨i,_,hi⟩ := retain hit (sideIds f s) List.mem_cons_self
    intro e
    exact List.not_mem_nil (e ▸ List.mem_map.mpr ⟨i,hi,rfl⟩)
  ratio_in_facts := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact ids_mem.mp (List.contains_iff_mem.mp (List.mem_filter.mp hi).2)
  ratio_polarity := by intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; rfl

private theorem fromHits_ok {G f s S k} (consistent : Consistent G) (len : S.length ≤ k)
    (hit : Hits S (rows G f s)) : LegalReplyBounded k G f (fromHits G f s S hit) := by
  apply (legal_ratio_iff_hits consistent ⟨rfl,rfl⟩).mpr
  constructor
  · change ((cited f s S).map _).length ≤ k
    rw [List.length_map]; exact Nat.le_trans (List.length_filter_le ..) len
  · change Hits (((cited f s S).map (onSide s)).map Factor.id) _
    change Hits (((cited f s S).map (onSide s)).map Factor.id) (rows G f s)
    rw [List.map_map]; change Hits ((cited f s S).map id) (rows G f s)
    rw [List.map_id]; exact retain hit

def Feasible (G : CaseBase Nat) (f : Filing Nat) (s : Side) (k : Nat) :=
  ∃ r, r.outcome = s ∧ LegalReplyBounded k G f r

theorem feasible_iff {G f s k} (hc : Consistent G) :
    Feasible G f s k ↔ ∃ S, List.length S ≤ k ∧ Hits S (rows G f s) := by
  constructor
  · rintro ⟨r,rfl,h⟩
    exact ⟨r.ratio.map Factor.id,by simpa only [List.length_map] using h.2,((legal_ratio_iff_hits hc h.1.1).mp h).2⟩
  · rintro ⟨S,w,hit⟩
    exact ⟨fromHits G f s S hit,rfl,fromHits_ok hc w hit⟩

private def historyRows (G : CaseBase Nat) (f : Filing Nat) (s : Side) := (rows G f s).tail

/-- If there are no historical rows, one permitted citation suffices. Otherwise
every historical row already lies inside the mandatory full-side row. Keeping that
large row as the first branching edge would lose the difference-arity guarantee. -/
private def solveRows (f : Filing Nat) (s : Side) : List (List Nat) → List (List Nat)
  | [] => [(sideIds f s).take 1]
  | E::H => E::H

private theorem extend_hit {G f s S} (h : Hits S (solveRows f s (historyRows G f s))) :
    Hits S (rows G f s) := by
  have splitRows : rows G f s = sideIds f s :: historyRows G f s := rfl
  intro E he
  rw [splitRows] at he
  cases e : historyRows G f s with
  | nil =>
    rw [e] at he h
    obtain rfl := List.mem_singleton.mp he
    obtain ⟨i,hi,mem⟩ := h _ List.mem_cons_self
    exact ⟨i,List.mem_of_mem_take hi,mem⟩
  | cons a as =>
    rw [e] at h he
    rcases List.mem_cons.mp he with rfl | hm
    · obtain ⟨i,hi,mem⟩ := h a List.mem_cons_self
      have old : a ∈ rows G f s := splitRows ▸ e ▸ List.mem_cons_of_mem _ List.mem_cons_self
      exact ⟨i,row_inside old hi,mem⟩
    · exact h E hm

private theorem small_problem {G f s k} (h : Feasible G f s k) (hc : Consistent G) :
    ∃ S, List.length S ≤ k ∧ Hits S (solveRows f s (historyRows G f s)) := by
  obtain ⟨S,len,hit⟩ := (feasible_iff hc).mp h
  cases e : historyRows G f s with
  | cons a as =>
    exact ⟨S,len,fun E he ↦ hit E (List.mem_cons_of_mem _ (show E ∈ historyRows G f s by rw [e]; exact he))⟩
  | nil =>
    obtain ⟨i,hi,mem⟩ := hit (sideIds f s) List.mem_cons_self
    cases ids : sideIds f s with
    | nil => rw [ids] at hi; cases hi
    | cons x xs =>
      refine ⟨[x],Nat.le_trans (List.length_pos_of_mem mem) len,?_⟩
      intro E he
      obtain rfl := List.mem_singleton.mp he
      exact ⟨x,by rw [ids]; exact List.mem_cons_self,List.mem_cons_self⟩

/-- A successful result carries a kernel proof of legality for the requested outcome. -/
def legalReplyFPT (G : CaseBase Nat) (f : Filing Nat) (s : Side) (k : Nat) :
    Option {r : Case Nat // r.outcome = s ∧ LegalReplyBounded k G f r} :=
  if bad : ∃ a ∈ G, ∃ b ∈ G, PairwiseConflict a b then none else
  match e : hittingSetFPT k (solveRows f s (historyRows G f s)) with
  | none => none
  | some S =>
    let sound := hittingSetFPT_sound e
    let hit := extend_hit sound.2
    some ⟨fromHits G f s S hit,rfl,fromHits_ok (fun h ↦ bad ((inconsistent_iff_pairwise_conflict _).mp h)) sound.1 hit⟩

theorem legalReplyFPT_exact (G f s k) :
    (∃ r, legalReplyFPT G f s k = some r) ↔ Feasible G f s k := by
  constructor
  · rintro ⟨r,_⟩; exact ⟨r.val,r.property⟩
  · intro play
    obtain ⟨r,side,ok⟩ := play
    have good : ¬ ∃ a ∈ G, ∃ b ∈ G, PairwiseConflict a b := by
      rintro ⟨a,ha,b,hb,conf⟩
      exact ok.1.2 ((inconsistent_iff_pairwise_conflict _).mpr
        ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,conf⟩)
    have hc : Consistent G := fun h ↦ good ((inconsistent_iff_pairwise_conflict _).mp h)
    obtain ⟨T,hT⟩ := hittingSetFPT_complete (small_problem (show Feasible G f s k from ⟨r,side,ok⟩) hc)
    unfold legalReplyFPT
    rw [dite_eq_right good]
    split
    · rename_i fail; rw [hT] at fail; cases fail
    · exact ⟨_,rfl⟩

theorem legalReplyFPT_calls (G f s k d) (pos : 0 < d)
    (arity : ∀ E ∈ (rows G f s).tail, E.length ≤ d) :
    hittingSetFPTSteps k (solveRows f s (historyRows G f s)) ≤ geomSum d k := by
  apply hittingSetFPT_calls
  cases e : historyRows G f s with
  | nil =>
    intro E h
    obtain rfl := List.mem_singleton.mp h
    exact Nat.le_trans (List.length_take_le ..) pos
  | cons E H => exact fun a ha ↦ arity a (show a ∈ historyRows G f s by rw [e]; exact ha)

theorem legalReplyFPT_none_iff (G f s k) :
    legalReplyFPT G f s k = none ↔ ¬ Feasible G f s k := by
  rw [← legalReplyFPT_exact]
  cases legalReplyFPT G f s k <;> simp

/-- Delete exactly the indicated number of opposing historical occurrences,
preserving all other occurrences in order. -/
inductive Overrule (s : Side) : Nat → CaseBase Nat → CaseBase Nat → Prop where
  | nil : Overrule s 0 [] []
  | keep {m G R} (c) : Overrule s m G R → Overrule s m (c::G) (c::R)
  | drop {m G R} (c) : c.outcome = s.flip → Overrule s m G R → Overrule s (m+1) (c::G) R

def Repairable (G : CaseBase Nat) (f : Filing Nat) (s : Side) (k m : Nat) :=
  ∃ j ≤ m, ∃ R, Overrule s j G R ∧ Feasible R f s k

private def overlaps (T E : List Nat) := E.any (fun i ↦ T.contains i)

/-- Count missed row occurrences. Empty rows always count, including duplicates. -/
def missed (T : List Nat) (H : List (List Nat)) := H.countP (fun E ↦ !overlaps T E)

private theorem overlap_iff {T E} : overlaps T E = true ↔ ∃ i ∈ E, i ∈ T := by
  simp only [overlaps,List.any_eq_true,List.contains_iff_mem]

private def isActive (f : Filing Nat) (s : Side) (c : Case Nat) :=
  decide (s = c.outcome.flip ∧ SubFactors c.ratio f.scenario)

private def gap (f : Filing Nat) (s : Side) (c : Case Nat) :=
  (sideIds f s).filter (fun i ↦ decide (onSide s i ∉ c.facts))

private theorem hist_cons (c G f s) :
    historyRows (c::G) f s = if isActive f s c then gap f s c :: historyRows G f s
      else historyRows G f s := by
  change ((List.filter _ (c::G)).map _) = _
  rw [List.filter_cons]
  split <;> rename_i h
  · rw [ite_eq_left (show isActive f s c = true from h)]; rfl
  · rw [ite_eq_right (show ¬ isActive f s c = true from h)]; rfl

private theorem missed_cons (T E H) :
    missed T (E::H) = if overlaps T E then missed T H else missed T H + 1 := by
  cases h : overlaps T E <;> simp [missed,h]

private theorem overrule_subset {s j G R} (edit : Overrule s j G R) : R ⊆ G := by
  induction edit with
  | nil => exact fun _ h ↦ h
  | keep c _ ih => exact List.cons_subset_cons _ ih
  | drop c _ _ ih => exact fun _ h ↦ List.mem_cons_of_mem _ (ih h)

private theorem retained_consistent {s j G R} (ok : Consistent G) (edit : Overrule s j G R) :
    Consistent R := by
  intro bad
  obtain ⟨a,ha,b,hb,conf⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
  exact ok ((inconsistent_iff_pairwise_conflict _).mpr
    ⟨a,overrule_subset edit ha,b,overrule_subset edit hb,conf⟩)

private theorem missed_lower {s j G R} (edit : Overrule s j G R) (f T)
    (hits : Hits T (historyRows R f s)) : missed T (historyRows G f s) ≤ j := by
  induction edit with
  | nil => exact Nat.le_refl 0
  | keep c _ ih =>
    rw [hist_cons] at hits ⊢
    split at hits <;> rename_i h
    · rw [ite_eq_left h,missed_cons,ite_eq_left (overlap_iff.mpr (hits _ List.mem_cons_self))]
      exact ih (fun E he ↦ hits E (List.mem_cons_of_mem _ he))
    · rw [ite_eq_right h]; exact ih hits
  | drop c _ _ ih =>
    rw [hist_cons]; split
    · rw [missed_cons]; split
      · exact Nat.le_succ_of_le (ih hits)
      · exact Nat.succ_le_succ (ih hits)
    · exact Nat.le_succ_of_le (ih hits)

private theorem delete_missed (G : CaseBase Nat) (f s T) :
    ∃ R, Overrule s (missed T (historyRows G f s)) G R ∧ Hits T (historyRows R f s) := by
  induction G with
  | nil => exact ⟨[],.nil,fun _ h ↦ nomatch h⟩
  | cons c G ih =>
    obtain ⟨R,edit,hit⟩ := ih
    rw [hist_cons]
    split <;> rename_i act
    · rw [missed_cons]; split <;> rename_i touches
      · refine ⟨c::R,.keep c edit,?_⟩
        rw [hist_cons,ite_eq_left act]
        intro E he
        exact (List.mem_cons.mp he).elim (fun eq ↦ eq ▸ overlap_iff.mp touches) (hit E)
      · have side := (of_decide_eq_true (show decide _ = true from act)).1
        exact ⟨R,.drop c (by rw [side,Side.flip_flip]) edit,hit⟩
    · exact ⟨c::R,.keep c edit,by rw [hist_cons,ite_eq_right act]; exact hit⟩

/-- A deletion budget suffices exactly when a capped candidate meets the immutable
filing side and misses at most that many historical occurrences. -/
theorem repairable_iff_missed {G f s k m} (hc : Consistent G) :
    Repairable G f s k m ↔ ∃ T : List Nat, T.length ≤ k ∧
      (∃ i ∈ sideIds f s, i ∈ T) ∧ missed T (rows G f s).tail ≤ m := by
  constructor
  · rintro ⟨j,bound,R,edit,feas⟩
    obtain ⟨T,len,hit⟩ := (feasible_iff (retained_consistent hc edit)).mp feas
    exact ⟨T,len,hit _ List.mem_cons_self,Nat.le_trans (missed_lower edit f T
      (fun E he ↦ hit E (List.mem_cons_of_mem _ he))) bound⟩
  · rintro ⟨T,len,side,bound⟩
    obtain ⟨R,edit,hit⟩ := delete_missed G f s T
    refine ⟨_,bound,R,edit,(feasible_iff (retained_consistent hc edit)).mpr ⟨T,len,?_⟩⟩
    intro E he
    exact (List.mem_cons.mp he).elim (fun eq ↦ eq ▸ side) (hit E)

private theorem restore_hits (T : List Nat) (H : List (List Nat))
    (ne : ∀ E ∈ H, E ≠ []) : ∃ U : List Nat, T ⊆ U ∧
    U.length ≤ T.length + missed T H ∧ Hits U H := by
  induction H with
  | nil => exact ⟨T,fun _ h ↦ h,Nat.le_refl _,fun _ h ↦ nomatch h⟩
  | cons E H ih =>
    obtain ⟨U,sub,len,hit⟩ := ih (fun e he ↦ ne e (List.mem_cons_of_mem _ he))
    rw [missed_cons]
    split <;> rename_i h
    · obtain ⟨x,hx,xt⟩ := overlap_iff.mp h
      refine ⟨U,sub,len,?_⟩
      intro e he
      exact (List.mem_cons.mp he).elim (fun eq ↦ eq ▸ ⟨x,hx,sub xt⟩) (hit e)
    · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil E (ne E List.mem_cons_self)
      refine ⟨x::U,fun _ hm ↦ List.mem_cons_of_mem _ (sub hm),by simpa only [List.length_cons,Nat.succ_eq_add_one,Nat.add_assoc] using Nat.succ_le_succ len,?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨x,hx,List.mem_cons_self⟩
      · obtain ⟨y,hy,yu⟩ := hit e he
        exact ⟨y,hy,List.mem_cons_of_mem _ yu⟩

theorem overrule_implies_width {G f s k m} (hc : Consistent G)
    (nonempty : ∀ E ∈ (rows G f s).tail, E ≠ []) (repair : Repairable G f s k m) :
    Feasible G f s (k+m) := by
  obtain ⟨T,len,⟨i,hi,mem⟩,cost⟩ := (repairable_iff_missed hc).mp repair
  obtain ⟨U,sub,sz,hit⟩ := restore_hits T _ nonempty
  refine (feasible_iff hc).mpr ⟨U,Nat.le_trans sz (Nat.add_le_add len cost),?_⟩
  intro E he
  exact (List.mem_cons.mp he).elim (fun eq ↦ eq ▸ ⟨i,hi,sub mem⟩) (hit E)

def usedIds (G : CaseBase Nat) (f : Filing Nat) :=
  (f.scenario ++ G.flatMap Case.facts).map Factor.id

def extendFiling (f : Filing Nat) (s : Side) (newIds : List Nat) : Filing Nat :=
  ⟨f.id,newIds.map (onSide s) ++ f.scenario⟩

private theorem le_sum {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left_of_le (ih h)

/-- Over the unlimited Nat identifier universe one fresh signed fact suffices at
every positive cap. The filing identifier and the entire historical docket stay fixed. -/
theorem fresh_singleton_escape (G f s k) (hc : Consistent G) (pos : 0 < k) :
    ∃ i, i ∉ usedIds G f ∧ Feasible G (extendFiling f s [i]) s k := by
  let i := (usedIds G f).sum + 1
  have outside : i ∉ usedIds G f := fun h ↦ Nat.not_succ_le_self _ (le_sum h)
  let g := extendFiling f s [i]
  let x := onSide s i
  let r : Case Nat := {
    name := g.id, facts := g.scenario, outcome := s, ratio := [x]
    ratio_nonempty := by intro e; cases e
    ratio_in_facts := fun y hy ↦ List.mem_singleton.mp hy ▸ List.mem_cons_self
    ratio_polarity := fun y hy ↦ List.mem_singleton.mp hy ▸ rfl }
  refine ⟨i,outside,r,rfl,⟨⟨rfl,rfl⟩,(WidthOne.cons_iff hc r).mpr ?_⟩,pos⟩
  intro c mem conf
  exact outside (List.mem_map.mpr ⟨x,List.mem_append_right _
    (List.mem_flatMap.mpr ⟨c,mem,conf.2.1 _ List.mem_cons_self⟩),rfl⟩)

theorem fresh_budget_iff {G f s k n} (hc : Consistent G) (pos : 0 < k) :
    (∃ L : List Nat, L.length ≤ n ∧ (∀ i ∈ L, i ∉ usedIds G f) ∧
      Feasible G (extendFiling f s L) s k) ↔ Feasible G f s k ∨ 0 < n := by
  constructor
  · rintro ⟨L,len,_,play⟩
    cases L with
    | nil => exact .inl play
    | cons x xs => exact .inr (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) len)
  · rintro (play | budget)
    · exact ⟨[],Nat.zero_le _,(fun _ h ↦ nomatch h),play⟩
    · obtain ⟨i,hi,yes⟩ := fresh_singleton_escape G f s k hc pos
      exact ⟨[i],budget,fun _ h ↦ List.mem_singleton.mp h ▸ hi,yes⟩

private theorem empty_lower (T : List Nat) (H : List (List Nat)) :
    H.countP List.isEmpty ≤ missed T H := by
  induction H with
  | nil => exact Nat.le_refl _
  | cons E H ih =>
    rw [missed_cons,List.countP_cons]
    cases E with
    | nil => simpa [overlaps] using Nat.succ_le_succ ih
    | cons x xs =>
      simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false]
      split
      · exact ih
      · exact Nat.le_succ_of_le ih

/-- With arbitrary width, the exact historical deletion charge is the number of
empty historical rows, provided the filing has a factor on the requested side. -/
theorem some_width_repair_iff {G f s m} (hc : Consistent G) :
    (∃ k, Repairable G f s k m) ↔ sideIds f s ≠ [] ∧
      (rows G f s).tail.countP List.isEmpty ≤ m := by
  constructor
  · rintro ⟨k,repair⟩
    obtain ⟨T,_,⟨i,hi,_⟩,cost⟩ := (repairable_iff_missed hc).mp repair
    exact ⟨fun e ↦ List.not_mem_nil (e ▸ hi),Nat.le_trans (empty_lower T _) cost⟩
  · rintro ⟨nonempty,budget⟩
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ nonempty
    refine ⟨_,(repairable_iff_missed hc).mpr ⟨sideIds f s,Nat.le_refl _,⟨i,hi,hi⟩,?_⟩⟩
    apply Nat.le_trans _ budget
    apply Nat.le_of_eq
    apply List.countP_congr
    intro E he
    cases E with
    | nil => rfl
    | cons x xs =>
      have included := row_inside (G := G) (f := f) (s := s) (List.mem_cons_of_mem _ he)
      have touch : overlaps (sideIds f s) (x::xs) = true := overlap_iff.mpr ⟨x,List.mem_cons_self,included List.mem_cons_self⟩
      simp [touch]

end PrecedentLean.DeadlockEscapeFPT
