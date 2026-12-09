import PrecedentLean.DeadlockEscapeFPT

namespace PrecedentLean.UniformDeletion
open PrecedentGames BoundedWidthGames UniformReadings DynamicCanavotto
open ReplyObligations DeadlockEscapeFPT VerifiedSolver

private abbrev p (i : Nat) : Factor Nat := ⟨i,.plaintiff⟩
private abbrev d : Factor Nat := ⟨0,.defendant⟩

/-- The observed filing is identical in every world. -/
def filing (n : Nat) : Filing Nat := ⟨String.ofList [], d :: (List.range n).map p⟩

/-- One historical record with a fixed name, outcome and singleton ratio. World
i omits its i-th plaintiff fact. An extra plaintiff fact makes its own historical
filing two-sided even at n=1. That extra fact is absent from the observed filing. -/
def record (n i : Nat) : Case Nat where
  name := String.ofList []
  outcome := .defendant
  facts := d :: p n :: ((List.range n).filter (· != i)).map p
  ratio := [d]
  ratio_nonempty := by intro e; cases e
  ratio_in_facts := fun _ h ↦ List.mem_singleton.mp h ▸ List.mem_cons_self
  ratio_polarity := fun _ h ↦ List.mem_singleton.mp h ▸ rfl

private theorem singleton_ok (n i) : Consistent [record n i] := by
  intro bad
  obtain ⟨a,ha,b,hb,conf⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
  obtain rfl := List.mem_singleton.mp ha
  obtain rfl := List.mem_singleton.mp hb
  cases conf.1

/-- The sole shared deletion key is position zero in a singleton docket.
A single Boolean choice is used across all readings. -/
def family (n : Nat) (hn : 0 < n) (deleted : Bool) : ReadingFamily Nat where
  readings := List.range n
  nonempty := fun e ↦ List.not_mem_nil (e ▸ List.mem_range.mpr hn)
  docket i := if deleted then [] else [record n i]
  consistent i live := by
    have polarity : ∀ c ∈ (List.range n).map (record n), c.outcome = .defendant := by
      intro c hc
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
      rfl
    have sub : (if deleted then [] else [record n i]) ⊆ (List.range n).map (record n) := by
      intro c hc
      cases deleted with
      | true => cases hc
      | false =>
        obtain rfl := List.mem_singleton.mp hc
        exact List.mem_map_of_mem live
    intro bad
    obtain ⟨x,hx,y,hy,conf⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
    have opposite := conf.1
    rw [polarity x (sub hx),polarity y (sub hy)] at opposite
    contradiction

theorem chronological_record (n i : Nat) : Built .defendant [record n i] := by
  let c := record n i
  let f : Filing Nat := ⟨c.name,c.facts⟩
  refine .step (f := f) .empty ?_ ⟨⟨⟨rfl,rfl⟩,singleton_ok n i⟩,Nat.le_refl 1⟩ rfl
  intro s
  cases s <;> intro e <;> cases e

theorem shared_overrule (n : Nat) (hn : 0 < n) (i : Nat) :
    Overrule .plaintiff 1 ((family n hn false).docket i) ((family n hn true).docket i) :=
  .drop (record n i) rfl .nil

private theorem hit_mem {n i j} (hj : j < n) :
    p j ∈ (record n i).facts ↔ j ≠ i := by
  change p j ∈ d :: p n :: ((List.range n).filter (· != i)).map p ↔ _
  constructor
  · intro h
    rcases List.mem_cons.mp h with eq | h
    · cases eq
    rcases List.mem_cons.mp h with eq | h
    · exact False.elim (Nat.ne_of_lt hj (congrArg Factor.id eq))
    obtain ⟨z,hz,e⟩ := List.mem_map.mp h
    obtain rfl : z = j := congrArg Factor.id e
    exact bne_iff_ne.mp (List.mem_filter.mp hz).2
  · intro ne
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,bne_iff_ne.mpr ne⟩,rfl⟩))

private theorem side_range (n : Nat) : sideIds (filing n) .plaintiff = List.range n := by
  have proj (L : List Nat) :
      (Scenario.forSide (d :: L.map p) .plaintiff).map Factor.id = L := by
    induction L with
    | nil => rfl
    | cons x xs ih => exact congrArg (x::·) ih
  exact proj _

private theorem history_row {n i} (hi : i < n) :
    rows [record n i] (filing n) .plaintiff = [List.range n,[i]] := by
  have active : Side.plaintiff = (record n i).outcome.flip ∧
      SubFactors (record n i).ratio (filing n).scenario :=
    ⟨rfl,fun _ h ↦ List.mem_singleton.mp h ▸ List.mem_cons_self⟩
  change sideIds _ _ :: (List.filter _ [record n i]).map _ = _
  rw [side_range,List.filter_cons]
  split <;> rename_i h
  · change List.range n :: [(sideIds (filing n) .plaintiff).filter
      (fun j ↦ decide (p j ∉ (record n i).facts))] = _
    rw [side_range]
    have same : (List.range n).filter (fun j ↦ decide (p j ∉ (record n i).facts)) =
        (List.range n).filter (fun j ↦ j == i) := by
      apply List.filter_congr
      intro j hj
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,beq_iff_eq,hit_mem (List.mem_range.mp hj),Decidable.not_not]
    rw [same]
    have singleton (L : List Nat) (nd : L.Nodup) (mem : i ∈ L) :
        L.filter (fun j ↦ j == i) = [i] := by
      induction L with
      | nil => cases mem
      | cons x xs ih =>
        obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
        by_cases eq : x = i
        · subst x
          rw [List.filter_cons_of_pos (p := fun j ↦ j == i) (beq_iff_eq.mpr rfl)]
          have empty : xs.filter (fun j ↦ j == i) = [] := by
            cases h : xs.filter (fun j ↦ j == i) with
            | nil => rfl
            | cons y ys =>
              have m := List.mem_filter.mp (h ▸ List.mem_cons_self)
              exact False.elim (fresh (beq_iff_eq.mp m.2 ▸ m.1))
          rw [empty]
        · rw [List.filter_cons_of_neg (p := fun j ↦ j == i) (fun h ↦ eq (beq_iff_eq.mp h))]
          exact ih tail ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
    rw [singleton _ (FiniteCapacity.distinct_range _) (List.mem_range.mpr hi)]
  · exact False.elim (h (decide_eq_true active))

def common (F : ReadingFamily Nat) (n k : Nat) := ∃ r : Case Nat, r.outcome = .plaintiff ∧
  ∀ i, F.toInvocable.admits i → LegalReplyBounded k (F.docket i) (filing n) r

/-- A shared deletion changes the minimum common width from n to one, for every
positive n. Historical width is one in every reading. -/
theorem exact_common_width (n : Nat) (hn : 0 < n) (deleted : Bool) (k : Nat) :
    common (family n hn deleted) n k ↔ (if deleted then 1 else n) ≤ k := by
  unfold common
  rw [uniform_side_reply_iff_hitting_set]
  have mem : 0 ∈ List.range n := List.mem_range.mpr hn
  cases deleted
  · constructor
    · rintro ⟨T,len,hit⟩
      have covers : List.range n ⊆ T := by
        intro i hi
        have witness : [i] ∈ jointRows (family n hn false) (filing n) .plaintiff :=
          List.mem_flatMap.mpr ⟨i,hi,by change [i] ∈ rows [record n i] _ _; rw [history_row (List.mem_range.mp hi)]; simp⟩
        obtain ⟨x,hx,xt⟩ := hit _ witness
        exact List.mem_singleton.mp hx ▸ xt
      have low := FiniteCapacity.length_bound (FiniteCapacity.distinct_range n) covers
      rw [List.length_range] at low
      exact Nat.le_trans low len
    · intro bound
      refine ⟨List.range n,by rwa [List.length_range],?_⟩
      intro E he
      obtain ⟨i,hi,entry⟩ := List.mem_flatMap.mp he
      change E ∈ rows [record n i] _ _ at entry
      rw [history_row (List.mem_range.mp hi)] at entry
      rcases List.mem_cons.mp entry with rfl | tail
      · exact ⟨0,mem,mem⟩
      · obtain rfl := List.mem_singleton.mp tail; exact ⟨i,List.mem_cons_self,hi⟩
  · have row (i : Nat) : rows ((family n hn true).docket i) (filing n) .plaintiff = [List.range n] :=
      congrArg (fun L ↦ [L]) (side_range n)
    constructor
    · rintro ⟨T,len,hit⟩
      obtain ⟨_,_,m⟩ := hit (List.range n) (List.mem_flatMap.mpr ⟨0,mem,by rw [row]; exact List.mem_cons_self⟩)
      exact Nat.le_trans (List.length_pos_of_mem m) len
    · intro bound
      refine ⟨[0],bound,?_⟩
      intro E he
      obtain ⟨i,_,entry⟩ := List.mem_flatMap.mp he
      rw [row] at entry
      obtain rfl := List.mem_singleton.mp entry
      exact ⟨0,mem,List.mem_cons_self⟩

theorem filing_admissible (n : Nat) (hn : 0 < n) : AdmissibleFiling (filing n) := by
  intro s h
  cases s with
  | plaintiff =>
    have empty : sideIds (filing n) .plaintiff = [] := congrArg (List.map Factor.id) h
    rw [side_range] at empty
    exact List.not_mem_nil (empty ▸ List.mem_range.mpr hn)
  | defendant => cases h

/-- Every reading admits its own width-one plaintiff reply even before the common edit. -/
theorem individual_width_one {n i} (hi : i < n) :
    Feasible [record n i] (filing n) .plaintiff 1 := by
  apply (feasible_iff (singleton_ok n i)).mpr
  refine ⟨[i],Nat.le_refl _,?_⟩
  rw [history_row hi]
  intro E he
  rcases List.mem_cons.mp he with rfl | tail
  · exact ⟨i,List.mem_range.mpr hi,List.mem_cons_self⟩
  · obtain rfl := List.mem_singleton.mp tail
    exact ⟨i,List.mem_cons_self,List.mem_cons_self⟩

end PrecedentLean.UniformDeletion
