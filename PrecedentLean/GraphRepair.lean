import PrecedentLean.SharedRepair
import PrecedentLean.UniformDeletion

namespace PrecedentLean.SharedRepair.Graph
open PrecedentGames BoundedWidthGames DynamicCanavotto UniformDeletion
private abbrev p (i : Nat) : Factor Nat := ⟨i,.plaintiff⟩
private abbrev d : Factor Nat := ⟨0,.defendant⟩
private theorem clean (n : Nat) (xs : List Nat) : Consistent (xs.map (record n)) := by
  intro bad
  obtain ⟨a,ha,b,hb,c⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  cases c.1

theorem chronological (n : Nat) (xs : List Nat) : Built .defendant (xs.map (record n)) := by
  induction xs with
  | nil => exact .empty
  | cons i xs ih =>
    let c := record n i
    let f : Filing Nat := ⟨c.name,c.facts⟩
    refine .step (f := f) ih ?_ ⟨⟨⟨rfl,rfl⟩,clean n (i::xs)⟩,Nat.le_refl 1⟩ rfl
    intro s
    cases s <;> intro h <;> cases h

def endpoint (left right : Nat → Nat) (w a : Nat) := if w=0 then left a else right a

def family (n : Nat) (ids : List Nat) (nd : ids.Nodup) (left right : Nat → Nat) : Family where
  worlds := [0,1]
  inhabited := by decide
  keys := ids
  distinct := nd
  record w a := UniformDeletion.record n (endpoint left right w a)
  consistent w hw := by
    have consistentAt (v : Nat) : Consistent (ids.map (fun a => record n (endpoint left right v a))) := by
      simpa only [List.map_map,Function.comp_def] using clean n (ids.map (endpoint left right v))
    rcases List.mem_cons.mp hw with rfl | tail
    · exact consistentAt 0
    · exact (List.mem_singleton.mp tail) ▸ consistentAt 1

private theorem vertex_mem {i j n : Nat} (hj : j<n) :
    p j ∈ (record n i).facts ↔ j ≠ i := by
  change p j ∈ d :: p n :: ((List.range n).filter (· != i)).map p ↔ _
  constructor
  · intro h
    rcases List.mem_cons.mp h with h | h
    · cases h
    rcases List.mem_cons.mp h with h | h
    · exact False.elim ((Nat.ne_of_lt hj) (congrArg Factor.id h))
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
    obtain rfl : x = j := congrArg Factor.id eq
    exact bne_iff_ne.mp (List.mem_filter.mp hx).2
  · intro ne
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,bne_iff_ne.mpr ne⟩,rfl⟩))

theorem endpoint_conflict {n i : Nat} {r : Case Nat} (hm : MatchesFiling (filing n) r)
    (side : r.outcome = .plaintiff) :
    PairwiseConflict r (record n i) ↔ i ∉ r.ratio.map Factor.id := by
  have in_range {x : Factor Nat} (hx : x ∈ r.ratio) : x = p x.id ∧ x.id < n := by
    have pol := (r.ratio_polarity x hx).trans side
    obtain ⟨j,s⟩ := x
    change s = .plaintiff at pol
    subst s
    refine ⟨rfl,?_⟩
    have h := hm.2 ▸ r.ratio_in_facts _ hx
    change p j ∈ d :: (List.range n).map p at h
    rcases List.mem_cons.mp h with contra | h
    · cases contra
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
    exact (congrArg Factor.id eq) ▸ List.mem_range.mp hy
  constructor
  · intro conflict h
    obtain ⟨x,hx,e⟩ := List.mem_map.mp h
    obtain ⟨shape,small⟩ := in_range hx
    have present := conflict.2.1 x hx
    have pp : p x.id ∈ (record n i).facts := shape ▸ present
    exact (vertex_mem small).mp pp e
  · intro absent
    refine ⟨side,?_,?_⟩
    · intro x hx
      obtain ⟨shape,small⟩ := in_range hx
      have ne : x.id ≠ i := fun eq ↦ absent (List.mem_map.mpr ⟨x,hx,eq⟩)
      exact shape.symm ▸ ((vertex_mem small).mpr ne)
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      rw [hm.2]
      exact List.mem_cons_self

def induced (ids : List Nat) (left right : Nat → Nat) (T : List Nat) :=
  ids.filter (fun a ↦ T.contains (left a) && T.contains (right a))

theorem edge_cost {n : Nat} {r : Case Nat} (hm : MatchesFiling (filing n) r)
    (side : r.outcome = .plaintiff) (ids : List Nat) (nd : ids.Nodup) (left right : Nat → Nat) :
    (missedKeys (family n ids nd left right) r).length =
      ids.length - (induced ids left right (r.ratio.map Factor.id)).length := by
  let T := r.ratio.map Factor.id
  let keep := fun a ↦ T.contains (left a) && T.contains (right a)
  have filter_eq : missedKeys (family n ids nd left right) r = ids.filter (fun a ↦ !(keep a)) := by
    apply List.filter_congr
    intro a _
    apply Bool.eq_iff_iff.mpr
    simp [family,List.any_cons,endpoint,endpoint_conflict hm side,keep,T]
  rw [filter_eq]
  change (ids.filter (fun a ↦ !(keep a))).length = ids.length - (ids.filter keep).length
  have cnt (xs : List Nat) :
      (xs.filter (fun a ↦ !(keep a))).length + (xs.filter keep).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih => cases h : keep a <;> simp [h] <;> omega
  have eq := cnt ids
  omega
end PrecedentLean.SharedRepair.Graph

namespace PrecedentLean.SharedRepair.Graph
open PrecedentGames BoundedWidthGames DynamicCanavotto UniformDeletion
/-- Enumerating pairs in vertex-list order gives each unordered pair once on the canonical universe. -/
def pairs : List Nat → List (Nat × Nat)
  | [] => []
  | x::xs => xs.map (fun y ↦ (x,y)) ++ pairs xs

def chooseTwo : Nat → Nat
  | 0 => 0
  | n+1 => n + chooseTwo n

theorem pairs_length (S : List Nat) : (pairs S).length = chooseTwo S.length := by
  induction S with
  | nil => rfl
  | cons x xs ih => simp [pairs,chooseTwo,ih]

private theorem pairs_filter (q : Nat → Bool) (V : List Nat) :
    pairs (V.filter q) = (pairs V).filter (fun e ↦ q e.1 && q e.2) := by
  induction V with
  | nil => rfl
  | cons x xs ih =>
    have skip (ys : List Nat) : ys.filter (fun _ => false) = [] := by
      induction ys with
      | nil => rfl
      | cons y ys ih => exact ih
    cases hx : q x <;> simp only [List.filter_cons,hx,Bool.false_eq_true,
      ite_false,ite_true,pairs,ih,List.filter_append,List.filter_map,Function.comp_def,
      Bool.false_and,Bool.true_and,skip,List.map_nil,List.nil_append]

def edges (n : Nat) (adj : Nat × Nat → Bool) := (pairs (List.range n)).filter adj

def vertexSet (n : Nat) (T : List Nat) := (List.range n).filter T.contains

def Clique (n k : Nat) (adj : Nat × Nat → Bool) :=
  ∃ T : List Nat, (vertexSet n T).length = k ∧ ∀ e ∈ pairs (vertexSet n T), adj e = true

def endpoints (E : List (Nat × Nat)) (a : Nat) := E[a]?.getD (0,0)

private theorem enumerate (E : List (Nat × Nat)) :
    (List.range E.length).map (endpoints E) = E := by
  apply List.ext_getElem
  · simp
  · intro i h j
    simp [endpoints,j]

private theorem induced_count (n : Nat) (adj : Nat × Nat → Bool) (T : List Nat) :
    let E := edges n adj
    (induced (List.range E.length) (fun a ↦ (endpoints E a).1)
      (fun a ↦ (endpoints E a).2) T).length = ((pairs (vertexSet n T)).filter adj).length := by
  intro E
  let q := fun (e : Nat × Nat) ↦ T.contains e.1 && T.contains e.2
  have eq : ((List.range E.length).map (endpoints E)).filter q = E.filter q := by rw [enumerate]
  have cnt := congrArg List.length eq
  simp only [List.filter_map,List.length_map] at cnt
  change ((List.range E.length).filter (q ∘ endpoints E)).length = _
  rw [cnt]
  change ((pairs (List.range n)).filter adj |>.filter q).length = _
  unfold vertexSet
  rw [pairs_filter]
  simp only [List.filter_filter]
  congr 2
  funext e
  exact Bool.and_comm ..

private theorem choose_mono {a b : Nat} (h : a ≤ b) : chooseTwo a ≤ chooseTwo b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => simp only [chooseTwo]; omega

private theorem choose_strict {a b : Nat} (hb : 2 ≤ b) (h : a < b) :
    chooseTwo a < chooseTwo b := by
  cases b with
  | zero => omega
  | succ b => have small := choose_mono (show a ≤ b by omega); simp only [chooseTwo]; omega

def graphFamily (n : Nat) (adj : Nat × Nat → Bool) : Family :=
  let E := edges n adj
  family n (List.range E.length) (FiniteCapacity.distinct_range _)
    (fun a ↦ (endpoints E a).1) (fun a ↦ (endpoints E a).2)

theorem graph_cost {n} {r : Case Nat} (hm : MatchesFiling (filing n) r) (side : r.outcome = .plaintiff)
    (adj : Nat × Nat → Bool) :
    (missedKeys (graphFamily n adj) r).length =
      (edges n adj).length - ((pairs (vertexSet n (r.ratio.map Factor.id))).filter adj).length := by
  unfold graphFamily
  rw [edge_cost hm side,List.length_range,induced_count]

private theorem canon_id (n : Nat) (T : List Nat) : vertexSet n (vertexSet n T) = vertexSet n T := by
  unfold vertexSet
  apply List.filter_congr
  intro i hi
  apply Bool.eq_iff_iff.mpr
  simp [hi]

private theorem candidate (n : Nat) (S : List Nat) (good : ∀ i ∈ S, i < n) (ne : S ≠ []) :
    ∃ r : Case Nat, MatchesFiling (filing n) r ∧ r.outcome = .plaintiff ∧ r.ratio.map Factor.id = S := by
  let r : Case Nat := {
    name := (filing n).id, facts := (filing n).scenario, ratio := S.map p, outcome := .plaintiff
    ratio_nonempty := by simpa using ne
    ratio_polarity := by intro x h; obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; rfl
    ratio_in_facts := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (good i hi),rfl⟩) }
  refine ⟨r,⟨rfl,rfl⟩,rfl,?_⟩
  change (S.map p).map Factor.id = S
  simp [List.map_map,Function.comp_def]

/-- The threshold is a natural budget only in the stated branch. -/
theorem clique_threshold {n k : Nat} (hk : 2 ≤ k) (adj : Nat × Nat → Bool)
    (enough : chooseTwo k ≤ (edges n adj).length) :
    Clique n k adj ↔ ∃ r : Case Nat, MatchesFiling (filing n) r ∧ r.outcome = .plaintiff ∧
      r.ratio.length ≤ k ∧ (missedKeys (graphFamily n adj) r).length ≤ (edges n adj).length - chooseTwo k := by
  constructor
  · rintro ⟨T,size,clique⟩
    let S := vertexSet n T
    have ne : S ≠ [] := by intro e; change S.length = k at size; rw [e] at size; simp at size; omega
    obtain ⟨r,hm,hs,rv⟩ := candidate n S (fun i h ↦ List.mem_range.mp (List.mem_filter.mp h).1) ne
    have len := congrArg List.length rv
    simp only [List.length_map] at len
    refine ⟨r,hm,hs,Nat.le_of_eq (len.trans size),?_⟩
    rw [graph_cost hm hs,rv,canon_id, (List.length_filter_eq_length_iff.mpr clique),pairs_length,size]
    exact Nat.le_refl _
  · rintro ⟨r,hm,hs,cap,cost⟩
    let T := r.ratio.map Factor.id
    let S := vertexSet n T
    have short : S.length ≤ k := by
      have small := FiniteCapacity.length_bound ((FiniteCapacity.distinct_range n).filter T.contains)
        (b := T) (fun i hi ↦ List.contains_iff_mem.mp (List.mem_filter.mp hi).2)
      exact Nat.le_trans small (by simpa [T] using cap)
    rw [graph_cost hm hs] at cost
    change (edges n adj).length - ((pairs S).filter adj).length ≤ (edges n adj).length - chooseTwo k at cost
    have bound := List.length_filter_le adj (pairs S)
    rw [pairs_length] at bound
    have size : S.length = k := by
      by_cases eq : S.length = k
      · exact eq
      · have strict := choose_strict hk (show S.length < k by omega)
        omega
    refine ⟨T,size,List.length_filter_eq_length_iff.mp ?_⟩
    change ((pairs S).filter adj).length = (pairs S).length
    rw [pairs_length,size]
    rw [size] at bound
    omega
end PrecedentLean.SharedRepair.Graph

namespace PrecedentLean.SharedRepair.Graph
open PrecedentGames UniformDeletion

theorem repair_iff {n k m : Nat} (adj : Nat × Nat → Bool) :
    SharedRepairable (graphFamily n adj) (filing n) .plaintiff k m ↔
      ∃ r : Case Nat, MatchesFiling (filing n) r ∧ r.outcome = .plaintiff ∧
      r.ratio.length ≤ k ∧ (missedKeys (graphFamily n adj) r).length ≤ m := by
  rw [budget_iff]
  constructor
  · rintro ⟨r,hs,hm,cap,_,cost⟩; exact ⟨r,hm,hs,cap,cost⟩
  · rintro ⟨r,hm,hs,cap,cost⟩
    exact ⟨r,hs,hm,cap,fun _ h ↦ ⟨(mem_missed.mp h).1,fun _ _ ↦ rfl⟩,cost⟩

theorem clique_iff_repair {n k : Nat} (hk : 2 ≤ k) (adj : Nat × Nat → Bool)
    (enough : chooseTwo k ≤ (edges n adj).length) :
    Clique n k adj ↔ SharedRepairable (graphFamily n adj) (filing n) .plaintiff k
      ((edges n adj).length - chooseTwo k) := (clique_threshold hk adj enough).trans (repair_iff adj).symm

/-- Nonempty, bounded vertex subsets suffice even for ordered, repeated ruling ratios. -/
theorem vertex_budget_iff {n k m : Nat} (adj : Nat × Nat → Bool) :
    SharedRepairable (graphFamily n adj) (filing n) .plaintiff k m ↔
      ∃ T : List Nat, let S := vertexSet n T
        0 < S.length ∧ S.length ≤ k ∧ (edges n adj).length - ((pairs S).filter adj).length ≤ m := by
  rw [repair_iff]
  constructor
  · rintro ⟨r,hm,hs,cap,cost⟩
    let T := r.ratio.map Factor.id
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ r.ratio_nonempty
    have side := (r.ratio_polarity x hx).trans hs
    have facts := hm.2 ▸ r.ratio_in_facts x hx
    change x ∈ d :: (List.range n).map p at facts
    have inV : x.id ∈ List.range n := by
      rcases List.mem_cons.mp facts with eq | facts
      · cases eq; cases side
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp facts; exact hj
    have has : x.id ∈ vertexSet n T := List.mem_filter.mpr ⟨inV,List.contains_iff_mem.mpr
      (List.mem_map.mpr ⟨x,hx,rfl⟩)⟩
    have small := FiniteCapacity.length_bound ((FiniteCapacity.distinct_range n).filter T.contains)
        (b := T) (fun i hi ↦ List.contains_iff_mem.mp (List.mem_filter.mp hi).2)
    exact ⟨T,List.length_pos_of_mem has,Nat.le_trans small (by simpa [T] using cap),
      (graph_cost hm hs adj) ▸ cost⟩
  · rintro ⟨T,pos,cap,cost⟩
    let S := vertexSet n T
    obtain ⟨r,hm,hs,rv⟩ := candidate n S (fun _ h ↦ List.mem_range.mp (List.mem_filter.mp h).1)
      (fun e ↦ by change 0 < S.length at pos; rw [e] at pos; exact Nat.lt_irrefl _ pos)
    have len := congrArg List.length rv
    simp only [List.length_map] at len
    exact ⟨r,hm,hs,len ▸ cap,by rw [graph_cost hm hs,rv,canon_id]; exact cost⟩

theorem triangle_frontier (k m : Nat) :
    SharedRepairable (graphFamily 3 (fun _ ↦ true)) (filing 3) .plaintiff k m ↔
    (1 ≤ k ∧ 3 ≤ m) ∨ (2 ≤ k ∧ 2 ≤ m) ∨ 3 ≤ k := by
  rw [vertex_budget_iff]
  constructor
  · rintro ⟨T,pos,cap,cost⟩
    let S := vertexSet 3 T
    change 3 - ((pairs S).filter (fun _ ↦ true)).length ≤ m at cost
    rw [List.length_filter_eq_length_iff.mpr (fun _ _ ↦ rfl),pairs_length] at cost
    change 0 < S.length at pos
    change S.length ≤ k at cap
    rcases Nat.lt_or_ge S.length 2 with low | high
    · have eq : S.length = 1 := by omega
      rw [eq] at cost
      exact .inl ⟨by omega,cost⟩
    · by_cases eq : S.length = 2
      · rw [eq] at cost; exact .inr (.inl ⟨by omega,cost⟩)
      · exact .inr (.inr (by omega))
  · rintro (⟨cap,cost⟩ | ⟨cap,cost⟩ | cap)
    · exact ⟨[0],by decide,cap,cost⟩
    · exact ⟨[0,1],by decide,cap,cost⟩
    · exact ⟨[0,1,2],by decide,cap,Nat.zero_le _⟩

/-- Arithmetic for the triangle example: for natural `a` and positive `b`, the cost
`2*a+2*b` of budget (2, 2) is never at most both `a+3*b` and `3*a`. The link to
`triangle_frontier` and to weighted selection is not formalized. -/
theorem unsupported_middle (a b : Nat) (hb : 0 < b) :
    ¬ (2*a+2*b ≤ a+3*b ∧ 2*a+2*b ≤ 3*a) := by omega

private theorem clique_zero (n adj) : Clique n 0 adj := by
  have e : vertexSet n [] = [] := by
    unfold vertexSet
    induction List.range n with
    | nil => rfl
    | cons x xs ih => exact ih
  exact ⟨[],by rw [e]; rfl,by rw [e]; simp [pairs]⟩
private theorem clique_one (n adj) (pos : 0<n) : Clique n 1 adj := by
  have choice : vertexSet n [0] = [0] := by
    have mem : 0 ∈ vertexSet n [0] := List.mem_filter.mpr ⟨List.mem_range.mpr pos,by decide⟩
    have bound := FiniteCapacity.length_bound ((FiniteCapacity.distinct_range n).filter ([0] : List Nat).contains)
      (b := [0]) (fun i hi ↦ List.contains_iff_mem.mp (List.mem_filter.mp hi).2)
    change 0 ∈ vertexSet n [0] at mem
    change (vertexSet n [0]).length ≤ 1 at bound
    cases e : vertexSet n [0] with
    | nil => exact False.elim (List.not_mem_nil (e ▸ mem))
    | cons j js =>
      rw [e] at bound mem
      have len : js.length = 0 := by simp only [List.length_cons] at bound; omega
      obtain rfl := List.length_eq_zero_iff.mp len
      obtain rfl := List.mem_singleton.mp mem
      rfl
  exact ⟨[0],by rw [choice]; rfl,by rw [choice]; simp [pairs]⟩

private theorem clique_bound {n k adj} (h : Clique n k adj) :
    k ≤ n ∧ chooseTwo k ≤ (edges n adj).length := by
  obtain ⟨T,size,cliq⟩ := h
  let E := edges n adj
  have small := List.length_filter_le (fun a ↦ T.contains (endpoints E a).1 && T.contains (endpoints E a).2)
    (List.range E.length)
  change (induced (List.range E.length) _ _ T).length ≤ _ at small
  rw [induced_count,List.length_range,List.length_filter_eq_length_iff.mpr cliq,pairs_length,size] at small
  have bound := List.length_filter_le T.contains (List.range n)
  rw [←size]
  exact ⟨by simpa only [vertexSet,List.length_range] using bound,size.symm ▸ small⟩

structure Instance where
  vertices : Nat
  adjacency : Nat × Nat → Bool
  cap : Nat
  budget : Nat

def Instance.accepts (I : Instance) := SharedRepairable (graphFamily I.vertices I.adjacency)
    (filing I.vertices) .plaintiff I.cap I.budget

private def fixed (yes : Bool) : Instance :=
  ⟨3,fun _ ↦ true,1,if yes then 3 else 0⟩

private theorem fixed_iff (b : Bool) : (fixed b).accepts ↔ b = true := by
  change SharedRepairable (graphFamily 3 (fun _ ↦ true)) (filing 3) .plaintiff 1 (if b then 3 else 0) ↔ _
  rw [triangle_frontier]
  cases b <;> decide

def reduceClique (n k : Nat) (adj : Nat × Nat → Bool) : Instance :=
  if k = 0 then fixed true
  else if n < k then fixed false
  else if k = 1 then fixed true
  else if chooseTwo k ≤ (edges n adj).length then ⟨n,adj,k,(edges n adj).length - chooseTwo k⟩
  else fixed false

theorem reduceClique_correct (n k : Nat) (adj : Nat × Nat → Bool) :
    (reduceClique n k adj).accepts ↔ Clique n k adj := by
  unfold reduceClique
  split
  · rename_i zero; subst k
    exact ⟨fun _ ↦ clique_zero n adj,fun _ ↦ (fixed_iff true).mpr rfl⟩
  split
  · rename_i over
    exact ⟨(fun h ↦ by cases (fixed_iff false).mp h),fun h ↦ False.elim ((Nat.not_le_of_lt over) (clique_bound h).1)⟩
  split
  · rename_i one; subst k
    exact ⟨fun _ ↦ clique_one n adj (by omega),fun _ ↦ (fixed_iff true).mpr rfl⟩
  split
  · rename_i enough; exact (clique_iff_repair (by omega) adj enough).symm
  · rename_i few
    exact ⟨(fun h ↦ by cases (fixed_iff false).mp h),fun h ↦ False.elim (few (clique_bound h).2)⟩
end PrecedentLean.SharedRepair.Graph
