import PrecedentLean.ReplyObligations
import PrecedentLean.AdaptiveReadings

/-! Article 6 upstream 786da0935e9d996edf5d33188ea5be9ea5b204ce.
Four-blob SHA-256 manifest 30cbb07e425e139c4d0eac3a4d0ac18fca3ae2fe087c9d3c7f91f200a3ca01e0.
Graph constants in this module describe selected induced witness subgraphs. Case IDs in each block are in compact vertex order. -/
namespace PrecedentLean.EmpiricalSpectrum
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver ContinuationMemory AdaptiveReadings

private def ruling (f : Filing Nat) (s : Side) (r : Reason Nat)
    (hn : r ≠ []) (hs : SubFactors r f.scenario) (hp : ∀ x ∈ r, x.side = s) : Case Nat :=
  ⟨f.id, f.scenario, r, s, hn, hs, hp⟩

private def filing (xs : Scenario Nat) : Filing Nat := ⟨String.ofList [], xs⟩
private def p (i : Nat) : Factor Nat := ⟨i,.plaintiff⟩
private def d (i : Nat) : Factor Nat := ⟨i,.defendant⟩

/-- Entire prior-day docket for 2015-01-15: 001-149202 and 001-149205. -/
def jan13 : CaseBase Nat := [ruling (filing [d 1]) .defendant [d 1] (by decide) (by decide) (by decide),
  ruling (filing [d 7]) .defendant [d 7] (by decide) (by decide) (by decide)]

/-- 001-150319, including both signed votes. -/
def jan15 : Filing Nat := filing [p 15,d 0]

private theorem jan_ok : Consistent jan13 := fun h =>
  (by decide : ¬ ∃ a ∈ jan13, ∃ b ∈ jan13, PairwiseConflict a b)
    ((inconsistent_iff_pairwise_conflict _).mp h)

theorem jan15_width_one :
    AdmissibleFiling jan15 ∧
    (∃ r, r.ratio = [d 0] ∧ LegalReplyBounded 1 jan13 jan15 r) ∧
    ∀ k r, LegalReplyBounded k jan13 jan15 r → 1 ≤ k := by
  refine ⟨?_, ?_, ?_⟩
  · intro s; cases s <;> decide
  · let r := ruling jan15 .defendant [d 0] (by decide) (by decide) (by decide)
    refine ⟨r,rfl,(legal_ratio_iff_hits jan_ok (r := r) ⟨rfl,rfl⟩).mpr ⟨by decide,?_⟩⟩
    change ∀ e ∈ rows jan13 jan15 .defendant, ∃ i ∈ e, i ∈ [0]
    decide
  · intro k r h
    obtain ⟨S,cap,hits⟩ := (reply_iff_hitting_set jan13 jan15 k).mp ⟨r,h⟩
    exact Nat.le_trans (packing_lower_bound (cert := [[15,0]]) (by decide) hits) cap

/-- 001-150309, same date and same complete prior docket, with neither side signed. -/
theorem jan15_empty_no_reply (k : Nat) : ¬ ∃ r, LegalReplyBounded k jan13 (filing []) r := by
  intro h
  obtain ⟨_,_,hits⟩ := (reply_iff_hitting_set _ _ _).mp h
  obtain ⟨_,absurdMem,_⟩ := hits [] (by decide)
  exact List.not_mem_nil absurdMem

private def obs (pairs : List (Nat × Nat)) : List Comparison :=
  pairs.map fun (u,v) => ⟨u,v,true⟩

/-- 001-169203, 001-187902, 001-202700, 001-191909, 001-158157, 001-211577. -/
def pairObs := obs [(1,5),(2,0),(3,1),(3,4),(3,5),(5,4)]
def pairA : Slots := [[0,-1,0,0,0,0],[1,0,0,-1,1,0]]
def pairB : Slots := [[-1,-1,0,0,0,0],[1,0,0,-1,1,0]]

theorem mask65600_orbits : ValidAssignment 6 2 pairObs pairA ∧
    ValidAssignment 6 2 pairObs pairB ∧ ¬ SameSlotOrbit pairA pairB :=
  distinct_orbits_sound (by decide +kernel)

/-- 001-170452, 001-174119, 001-159054, 001-180827, 001-176760, 001-163435. -/
def tripleObs := obs [(0,1),(2,3),(2,4),(2,5),(3,2),(3,4),(3,5),
  (4,2),(4,3),(4,5),(5,2),(5,3),(5,4)]
def tripleA : Slots := [[0,0,-1,1,0,1],[0,0,1,-1,1,0],[0,1,0,0,-1,-1]]
def tripleB : Slots := [[0,0,-1,1,0,1],[-1,0,1,-1,1,0],[0,1,0,0,-1,-1]]

theorem mask131075_orbits : ValidAssignment 6 3 tripleObs tripleA ∧
    ValidAssignment 6 3 tripleObs tripleB ∧ ¬ SameSlotOrbit tripleA tripleB :=
  distinct_orbits_sound (by decide +kernel)

private abbrev value (c : List Int) (v : Nat) := c[v]?.getD 0

private theorem trit {n k observations slots} (h : ValidAssignment n k observations slots)
    {c} (hc : c ∈ slots) (i : Nat) : -1 ≤ value c i ∧ value c i ≤ 1 := by
  have shape := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h.1).2 c hc
  have bound := List.all_eq_true.mp (Bool.and_eq_true_iff.mp shape).2
  by_cases hi : i < c.length
  · simpa [value, List.getElem?_eq_getElem hi] using
      (of_decide_eq_true (bound c[i] (List.getElem_mem hi)))
  · simp [value, List.getElem?_eq_none (by omega : c.length ≤ i)]

theorem mask65600_minimum {k slots} (h : ValidAssignment 6 k pairObs slots) : 2 ≤ k := by
  have len : slots.length = k := of_decide_eq_true (Bool.and_eq_true_iff.mp h.1).1
  have inc u v (hm : (⟨u,v,true⟩ : Comparison) ∈ pairObs) := (h.2 _ hm).2.2
  have a := inc 3 1 (by decide)
  have b := inc 1 5 (by decide)
  have e := inc 5 4 (by decide)
  cases slots with
  | nil => contradiction
  | cons c rest =>
    cases rest with
    | cons => simp at len; omega
    | nil =>
      have lo := trit h (c := c) (by simp) 3
      have hi := trit h (c := c) (by simp) 4
      simp only [value] at lo hi
      simp [compareCases] at a b e
      omega

private theorem different (x y : List Int) (i j : Nat)
    (f : compareCases [x,y] i j = true) (g : compareCases [x,y] j i = true) :
    value x i ≠ value x j := by
  unfold value
  simp [compareCases] at f g
  omega

theorem mask131075_minimum {k slots} (h : ValidAssignment 6 k tripleObs slots) : 3 ≤ k := by
  have len : slots.length = k := of_decide_eq_true (Bool.and_eq_true_iff.mp h.1).1
  have inc u v (hm : (⟨u,v,true⟩ : Comparison) ∈ tripleObs) := (h.2 _ hm).2.2
  cases slots with
  | nil => have := inc 2 3 (by decide); contradiction
  | cons x rest =>
    cases rest with
    | nil =>
      have a := inc 2 3 (by decide)
      have b := inc 3 2 (by decide)
      simp [compareCases] at a b
      exact False.elim (Int.lt_asymm a b)
    | cons y tail =>
      cases tail with
      | cons => simp at len; omega
      | nil =>
        have diff i j hf hg := different x y i j (inc i j hf) (inc j i hg)
        have d23 := diff 2 3 (by decide) (by decide)
        have d24 := diff 2 4 (by decide) (by decide)
        have d25 := diff 2 5 (by decide) (by decide)
        have d34 := diff 3 4 (by decide) (by decide)
        have d35 := diff 3 5 (by decide) (by decide)
        have d45 := diff 4 5 (by decide) (by decide)
        have b2 := trit h (c := x) (by simp) 2
        have b3 := trit h (c := x) (by simp) 3
        have b4 := trit h (c := x) (by simp) 4
        have b5 := trit h (c := x) (by simp) 5
        omega

/-! Counterfactual comparison interface. Anchors 2 and 3 are named case indices.
A plaintiff atom means the queried case improves strictly somewhere on the anchor;
a defendant atom reverses the comparison. The rule is invariant under slot relabeling.
The retained precedent is vertex 0 with its observed formal plaintiff outcome.
The external filing is vertex 3 in both worlds. -/
def comparisons (world : Slots) (v : Nat) : Filing Nat := filing
  (([2,3].filter (fun a => compareCases world a v)).map p ++
   ([2,3].filter (fun a => compareCases world v a)).map d)

private def reading (world : Slots)
    (hn : ((comparisons world 0).scenario.forSide .plaintiff) ≠ []) : Case Nat :=
  let f := comparisons world 0
  ruling f .plaintiff (f.scenario.forSide .plaintiff) hn
    (fun _ hx => (List.mem_filter.mp hx).1)
    (fun _ hx => beq_iff_eq.mp (List.mem_filter.mp hx).2)

def worldA := [reading tripleA (by decide)]
def worldB := [reading tripleB (by decide)]
def query := comparisons tripleA 3

private theorem consistent_of_check {B : CaseBase Nat}
    (h : ¬ ∃ a ∈ B, ∃ b ∈ B, PairwiseConflict a b) : Consistent B :=
  fun bad => h ((inconsistent_iff_pairwise_conflict B).mp bad)

/-- Chamber 001-167114 and Grand Chamber 001-181821 share a HUDOC application.
Their recorded outcomes differ. The projected signed records coexist consistently. -/
theorem family167114_opposite_consistent :
    ∃ a b : Case Nat, a.facts = [d 4] ∧ a.outcome = .defendant ∧
      b.facts = [p 4,p 5] ∧ b.outcome = .plaintiff ∧ Consistent [a,b] := by
  let a := ruling (filing [d 4]) .defendant [d 4] (by decide) (by decide) (by decide)
  let b := ruling (filing [p 4,p 5]) .plaintiff [p 4,p 5] (by decide) (by decide) (by decide)
  exact ⟨a,b,rfl,rfl,rfl,rfl,consistent_of_check (by decide)⟩

/-- 001-174953 and 001-195850 share this signed scenario with opposite recorded outcomes.
The latter has no well-formed defendant ratio on the available annotations. -/
theorem case195850_no_winning_ratio :
    ¬ ∃ r : Case Nat, r.facts = [p 0,p 15] ∧ r.outcome = .defendant := by
  rintro ⟨r, facts, outcome⟩
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil r.ratio r.ratio_nonempty
  have inside := r.ratio_in_facts x hx
  have side := r.ratio_polarity x hx
  rw [facts] at inside
  rw [outcome] at side
  simp at inside
  rcases inside with rfl | rfl <;> contradiction

theorem mask131075_separating_trace : query = comparisons tripleB 3 ∧
    ∃ r, Trace 1 worldA [(query,r)] ∧ ¬ Trace 1 worldB [(query,r)] := by
  let r := ruling query .defendant [d 2] (by decide) (by decide) (by decide)
  have adm : AdmissibleFiling query := by intro s; cases s <;> decide
  have ha : LegalReplyBounded 1 worldA query r :=
    ⟨⟨⟨rfl,rfl⟩,consistent_of_check (by decide)⟩, by decide⟩
  have hb : Inconsistent (r :: worldB) := (inconsistent_iff_pairwise_conflict _).mpr (by decide)
  exact ⟨rfl,r,⟨adm,ha,True.intro⟩,fun t => t.2.1.1.2 hb⟩

theorem mask131075_different_menus : ¬ SameMenu 1 worldA worldB := by
  obtain ⟨_,r,t,nt⟩ := mask131075_separating_trace
  exact fun same => nt ⟨t.1,(same query t.1 r).mp t.2.1,True.intro⟩

theorem mask131075_shared_transcript :
    Shared (fun _ => query) 1 1 [] worldA worldB := by
  let r := ruling query .plaintiff [p 2] (by decide) (by decide) (by decide)
  exact ⟨r,⟨⟨⟨rfl,rfl⟩,consistent_of_check (by decide)⟩,by decide⟩,
    ⟨⟨⟨rfl,rfl⟩,consistent_of_check (by decide)⟩,by decide⟩,True.intro⟩

end PrecedentLean.EmpiricalSpectrum
