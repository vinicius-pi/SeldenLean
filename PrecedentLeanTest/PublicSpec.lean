import PrecedentLeanTest.GameStatements
import PrecedentLean.ReleaseRoot

/-! The 63 original statements are imported from their frozen specification.
The comparison driver independently elaborates all 157 propositions in their owner modules. -/

local macro "privateRef% " mod:ident decl:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore mod.getId decl.getId))

namespace PrecedentLean.UniformDeletion
open PrecedentGames BoundedWidthGames UniformReadings DynamicCanavotto
open ReplyObligations DeadlockEscapeFPT VerifiedSolver

-- Source module: PrecedentLean.UniformDeletion
theorem Statement.chronological_record (n i : Nat) : Built .defendant [record n i] := by
  apply _root_.PrecedentLean.UniformDeletion.chronological_record <;> assumption

end PrecedentLean.UniformDeletion

namespace PrecedentLean.UniformDeletion
open PrecedentGames BoundedWidthGames UniformReadings DynamicCanavotto
open ReplyObligations DeadlockEscapeFPT VerifiedSolver

-- Source module: PrecedentLean.UniformDeletion
theorem Statement.filing_admissible (n : Nat) (hn : 0 < n) : AdmissibleFiling (filing n) := by
  apply _root_.PrecedentLean.UniformDeletion.filing_admissible <;> assumption

end PrecedentLean.UniformDeletion

namespace PrecedentLean.UniformDeletion
open PrecedentGames BoundedWidthGames UniformReadings DynamicCanavotto
open ReplyObligations DeadlockEscapeFPT VerifiedSolver

-- Source module: PrecedentLean.UniformDeletion
theorem Statement.individual_width_one {n i} (hi : i < n) :
    Feasible [record n i] (filing n) .plaintiff 1 := by
  apply _root_.PrecedentLean.UniformDeletion.individual_width_one <;> assumption

end PrecedentLean.UniformDeletion

namespace PrecedentLean.UniformDeletion
open PrecedentGames BoundedWidthGames UniformReadings DynamicCanavotto
open ReplyObligations DeadlockEscapeFPT VerifiedSolver

-- Source module: PrecedentLean.UniformDeletion
theorem Statement.shared_overrule (n : Nat) (hn : 0 < n) (i : Nat) :
    Overrule .plaintiff 1 ((family n hn false).docket i) ((family n hn true).docket i) := by
  apply _root_.PrecedentLean.UniformDeletion.shared_overrule <;> assumption

end PrecedentLean.UniformDeletion

namespace PrecedentLean.UniformDeletion
open PrecedentGames BoundedWidthGames UniformReadings DynamicCanavotto
open ReplyObligations DeadlockEscapeFPT VerifiedSolver

-- Source module: PrecedentLean.UniformDeletion
theorem Statement.exact_common_width (n : Nat) (hn : 0 < n) (deleted : Bool) (k : Nat) :
    common (family n hn deleted) n k ↔ (if deleted then 1 else n) ≤ k := by
  apply _root_.PrecedentLean.UniformDeletion.exact_common_width <;> assumption

end PrecedentLean.UniformDeletion

namespace PrecedentLean.SharedRepair
open PrecedentGames BoundedWidthGames DeadlockEscapeFPT ReplyObligations DynamicCanavotto

-- Source module: PrecedentLean.SharedRepair
theorem Statement.retained_rows (F : Family) (w D f s) :
    rows (retained F w D) f s = sideIds f s ::
      (F.keys.filter (fun a => a ∉ D)).flatMap (fun a => (rows [F.record w a] f s).tail) := by
  apply _root_.PrecedentLean.SharedRepair.retained_rows <;> assumption

end PrecedentLean.SharedRepair

namespace PrecedentLean.SharedRepair
open PrecedentGames BoundedWidthGames DeadlockEscapeFPT ReplyObligations DynamicCanavotto

-- Source module: PrecedentLean.SharedRepair
theorem Statement.conflict_iff_missed_row {f r} (hm : MatchesFiling f r) (c : Case Nat) :
    PairwiseConflict r c ↔ ¬ VerifiedSolver.Hits (r.ratio.map Factor.id)
      ((rows [c] f r.outcome).tail) := by
  apply _root_.PrecedentLean.SharedRepair.conflict_iff_missed_row <;> assumption

end PrecedentLean.SharedRepair

namespace PrecedentLean.SharedRepair
open PrecedentGames BoundedWidthGames DeadlockEscapeFPT ReplyObligations DynamicCanavotto

-- Source module: PrecedentLean.SharedRepair
theorem Statement.legal_after_iff {F : Family} {f r k} (matchF : MatchesFiling f r)
    (width : r.ratio.length ≤ k) (D : List Nat) :
    (∀ w ∈ F.worlds, LegalReplyBounded k (retained F w D) f r) ↔ missedKeys F r ⊆ D := by
  apply _root_.PrecedentLean.SharedRepair.legal_after_iff <;> assumption

end PrecedentLean.SharedRepair

namespace PrecedentLean.SharedRepair
open PrecedentGames BoundedWidthGames DeadlockEscapeFPT ReplyObligations DynamicCanavotto

-- Source module: PrecedentLean.SharedRepair
theorem Statement.budget_iff (F : Family) (f s k m) :
    SharedRepairable F f s k m ↔ ∃ r : Case Nat, r.outcome = s ∧ MatchesFiling f r ∧
      r.ratio.length ≤ k ∧ Eligible F s (missedKeys F r) ∧ (missedKeys F r).length ≤ m := by
  apply _root_.PrecedentLean.SharedRepair.budget_iff <;> assumption

end PrecedentLean.SharedRepair

namespace PrecedentLean.SharedRepair
open PrecedentGames BoundedWidthGames DeadlockEscapeFPT ReplyObligations DynamicCanavotto

-- Source module: PrecedentLean.RepairRecovery
theorem Statement.one_world_iff {F : Family} {w : Nat} (single : F.worlds = [w]) (f s k m) :
    SharedRepairable F f s k m ↔ Repairable (F.keys.map (F.record w)) f s k m := by
  apply _root_.PrecedentLean.SharedRepair.one_world_iff <;> assumption

end PrecedentLean.SharedRepair

namespace PrecedentLean.SharedRepair
open PrecedentGames BoundedWidthGames DeadlockEscapeFPT ReplyObligations DynamicCanavotto

-- Source module: PrecedentLean.RepairRecovery
theorem Statement.one_record_budget (n) (pos : 0 < n) (k m) :
    SharedRepairable (oneRecord n pos) (UniformDeletion.filing n) .plaintiff k m ↔
      n ≤ k ∨ (0 < m ∧ 0 < k) := by
  apply _root_.PrecedentLean.SharedRepair.one_record_budget <;> assumption

end PrecedentLean.SharedRepair

namespace PrecedentLean.SharedRepair
open PrecedentGames BoundedWidthGames DeadlockEscapeFPT ReplyObligations DynamicCanavotto

-- Source module: PrecedentLean.RepairRecovery
theorem Statement.cap_zero (F : Family) (f s m) : ¬ SharedRepairable F f s 0 m := by
  apply _root_.PrecedentLean.SharedRepair.cap_zero <;> assumption

end PrecedentLean.SharedRepair

namespace PrecedentLean.SharedRepair
open PrecedentGames BoundedWidthGames DeadlockEscapeFPT ReplyObligations DynamicCanavotto

-- Source module: PrecedentLean.RepairRecovery
theorem Statement.empty_side (F : Family) {f s k m} (empty : f.scenario.forSide s = []) :
    ¬ SharedRepairable F f s k m := by
  apply _root_.PrecedentLean.SharedRepair.empty_side <;> assumption

end PrecedentLean.SharedRepair

namespace PrecedentLean.SharedRepair
open PrecedentGames BoundedWidthGames DeadlockEscapeFPT ReplyObligations DynamicCanavotto

-- Source module: PrecedentLean.RepairRecovery
theorem Statement.alignment_width_one (swap : Bool) (m : Nat) :
    SharedRepairable (alignment swap) (UniformDeletion.filing 2) .plaintiff 1 m ↔
      (if swap then 2 else 1) ≤ m := by
  apply _root_.PrecedentLean.SharedRepair.alignment_width_one <;> assumption

end PrecedentLean.SharedRepair

namespace PrecedentLean.SharedRepair
open PrecedentGames BoundedWidthGames DeadlockEscapeFPT ReplyObligations DynamicCanavotto

-- Source module: PrecedentLean.RepairRecovery
theorem Statement.alignment_same_multisets (w : Nat) (hw : w ∈ [0,1]) :
    ((alignment false).keys.map ((alignment false).record w)).Perm
      ((alignment true).keys.map ((alignment true).record w)) := by
  apply _root_.PrecedentLean.SharedRepair.alignment_same_multisets <;> assumption

end PrecedentLean.SharedRepair

namespace PrecedentLean.SharedRepair
open PrecedentGames BoundedWidthGames DeadlockEscapeFPT ReplyObligations DynamicCanavotto

-- Source module: PrecedentLean.RepairRecovery
theorem Statement.duplicates_exact (n k m : Nat) :
    SharedRepairable (duplicates n) (UniformDeletion.filing 2) .plaintiff k m ↔
      0 < k ∧ n ≤ m := by
  apply _root_.PrecedentLean.SharedRepair.duplicates_exact <;> assumption

end PrecedentLean.SharedRepair

namespace PrecedentLean.SharedRepair.Support
open DynamicCanavotto

-- Source module: PrecedentLean.SharedSupport
theorem Statement.preserves_after_iff (W K : List Nat) (rec : Nat → Nat → Case Nat) (r : Case Nat)
    (D : List Nat) (eligible : ∀ a ∈ D, ∀ w ∈ W, (rec w a).outcome = r.outcome.flip) :
    (∀ w ∈ W, Preserves ((K.filter (fun a => a ∉ D)).map (rec w)) r) ↔ required W K rec r ⊆ D := by
  apply _root_.PrecedentLean.SharedRepair.Support.preserves_after_iff <;> assumption

end PrecedentLean.SharedRepair.Support

namespace PrecedentLean.SharedRepair.Support
open DynamicCanavotto

-- Source module: PrecedentLean.SharedSupport
theorem Statement.fixed_cost (W K : List Nat) (nd : K.Nodup) (rec : Nat → Nat → Case Nat) (r : Case Nat) (m : Nat) :
    (∃ D : List Nat, D.Nodup ∧ D.length ≤ m ∧
      (∀ a ∈ D, a ∈ K ∧ ∀ w ∈ W, (rec w a).outcome = r.outcome.flip) ∧
      ∀ w ∈ W, Preserves ((K.filter (fun a => a ∉ D)).map (rec w)) r) ↔
    (required W K rec r).length ≤ m ∧
      ∀ a ∈ required W K rec r, ∀ w ∈ W, (rec w a).outcome = r.outcome.flip := by
  apply _root_.PrecedentLean.SharedRepair.Support.fixed_cost <;> assumption

end PrecedentLean.SharedRepair.Support

namespace PrecedentLean.SharedRepair.Stable
open PrecedentGames ReplyObligations VerifiedSolver Search

-- Source module: PrecedentLean.StableRepair
theorem Statement.collapse {F f r row} (stable : Represents F f r.outcome row) (hm : MatchesFiling f r) :
    missedKeys F r = F.keys.filter (uncovered row (r.ratio.map Factor.id)) := by
  apply _root_.PrecedentLean.SharedRepair.Stable.collapse <;> assumption

end PrecedentLean.SharedRepair.Stable

namespace PrecedentLean.SharedRepair.Stable
open PrecedentGames ReplyObligations VerifiedSolver Search

-- Source module: PrecedentLean.StableRepair
theorem Statement.mandatory_row {F f r row a E} (stable : Represents F f r.outcome row)
    (hm : MatchesFiling f r) (ha : a ∈ F.keys) (active : row a = some E)
    (fixed : deletable F r.outcome a = false) (ok : Eligible F r.outcome (missedKeys F r)) :
    ∃ i ∈ E, i ∈ r.ratio.map Factor.id := by
  apply _root_.PrecedentLean.SharedRepair.Stable.mandatory_row <;> assumption

end PrecedentLean.SharedRepair.Stable

namespace PrecedentLean.SharedRepair.Stable
open PrecedentGames ReplyObligations VerifiedSolver Search

-- Source module: PrecedentLean.StableRepair
theorem Statement.singleton_cost {F f r label} (stable : Represents F f r.outcome (singletonRows label))
    (hm : MatchesFiling f r) :
    (missedKeys F r).length = F.keys.countP (unselected label (r.ratio.map Factor.id)) := by
  apply _root_.PrecedentLean.SharedRepair.Stable.singleton_cost <;> assumption

end PrecedentLean.SharedRepair.Stable

namespace PrecedentLean.SharedRepair.Stable
open PrecedentGames ReplyObligations VerifiedSolver Search

-- Source module: PrecedentLean.StableRepair
theorem Statement.marginal (keys T : List Nat) (label : Nat → Option Nat) (i : Nat) (fresh : i ∉ T) :
    keys.countP (unselected label (i::T)) + keys.countP (fun a => decide (label a = some i)) =
    keys.countP (unselected label T) := by
  apply _root_.PrecedentLean.SharedRepair.Stable.marginal <;> assumption

end PrecedentLean.SharedRepair.Stable

namespace PrecedentLean.SharedRepair.Search
open DeadlockEscapeFPT

-- Source module: PrecedentLean.SharedRepairSearch
theorem Statement.sound {fuel k m H P} (ok : (run fuel k m H).1 = some P) : Fits k m H P := by
  apply _root_.PrecedentLean.SharedRepair.Search.sound <;> assumption

end PrecedentLean.SharedRepair.Search

namespace PrecedentLean.SharedRepair.Search
open DeadlockEscapeFPT

-- Source module: PrecedentLean.SharedRepairSearch
theorem Statement.complete {fuel k m H P} (enough : k+m ≤ fuel) (fit : Fits k m H P) :
    ∃ Q, (run fuel k m H).1 = some Q := by
  apply _root_.PrecedentLean.SharedRepair.Search.complete <;> assumption

end PrecedentLean.SharedRepair.Search

namespace PrecedentLean.SharedRepair.Search
open DeadlockEscapeFPT

-- Source module: PrecedentLean.SharedRepairSearch
theorem Statement.node_bound (b fuel k m H) (arity : ∀ E ∈ H, List.length E ≤ b) :
    (run fuel k m H).2 ≤ geomSum b fuel := by
  apply _root_.PrecedentLean.SharedRepair.Search.node_bound <;> assumption

end PrecedentLean.SharedRepair.Search

namespace PrecedentLean.SharedRepair.Search
open PrecedentGames BoundedWidthGames DeadlockEscapeFPT ReplyObligations UniformReadings VerifiedSolver DynamicCanavotto

-- Source module: PrecedentLean.SharedRepairDecision
theorem Statement.solve_exact (F f s k m) :
    (∃ P, (solve F f s k m).1 = some P) ↔ SharedRepairable F f s k m := by
  apply _root_.PrecedentLean.SharedRepair.Search.solve_exact <;> assumption

end PrecedentLean.SharedRepair.Search

namespace PrecedentLean.SharedRepair.Search
open PrecedentGames BoundedWidthGames DeadlockEscapeFPT ReplyObligations UniformReadings VerifiedSolver DynamicCanavotto

-- Source module: PrecedentLean.SharedRepairDecision
theorem Statement.solve_calls (F f s k m d) (arity : ∀ w ∈ F.worlds, ∀ a ∈ F.keys,
    ∀ E ∈ (rows [F.record w a] f s).tail, E.length ≤ d) :
    (solve F f s k m).2 ≤ geomSum (d+1) (k+m) := by
  apply _root_.PrecedentLean.SharedRepair.Search.solve_calls <;> assumption

end PrecedentLean.SharedRepair.Search

namespace PrecedentLean.SharedRepair.Search
open PrecedentGames BoundedWidthGames DeadlockEscapeFPT ReplyObligations UniformReadings VerifiedSolver DynamicCanavotto

-- Source module: PrecedentLean.SharedRepairDecision
theorem Statement.repair_sound {F f s k m D T} (answer : repair F f s k m = some (D,T)) :
    Eligible F s D ∧ D.Nodup ∧ D.length ≤ m ∧ ∃ r : Case Nat, r.outcome = s ∧
      r.ratio.map Factor.id = T ∧ ∀ w ∈ F.worlds, LegalReplyBounded k (retained F w D) f r := by
  apply _root_.PrecedentLean.SharedRepair.Search.repair_sound <;> assumption

end PrecedentLean.SharedRepair.Search

namespace PrecedentLean.SharedRepair.Search
open PrecedentGames BoundedWidthGames DeadlockEscapeFPT ReplyObligations UniformReadings VerifiedSolver DynamicCanavotto

-- Source module: PrecedentLean.SharedRepairDecision
theorem Statement.repair_none_iff (F f s k m) :
    repair F f s k m = none ↔ ¬ SharedRepairable F f s k m := by
  apply _root_.PrecedentLean.SharedRepair.Search.repair_none_iff <;> assumption

end PrecedentLean.SharedRepair.Search

namespace PrecedentLean.SharedRepair.Graph
open PrecedentGames BoundedWidthGames DynamicCanavotto UniformDeletion

-- Source module: PrecedentLean.GraphRepair
theorem Statement.chronological (n : Nat) (xs : List Nat) : Built .defendant (xs.map (record n)) := by
  apply _root_.PrecedentLean.SharedRepair.Graph.chronological <;> assumption

end PrecedentLean.SharedRepair.Graph

namespace PrecedentLean.SharedRepair.Graph
open PrecedentGames BoundedWidthGames DynamicCanavotto UniformDeletion

-- Source module: PrecedentLean.GraphRepair
theorem Statement.endpoint_conflict {n i : Nat} {r : Case Nat} (hm : MatchesFiling (filing n) r)
    (side : r.outcome = .plaintiff) :
    PairwiseConflict r (record n i) ↔ i ∉ r.ratio.map Factor.id := by
  apply _root_.PrecedentLean.SharedRepair.Graph.endpoint_conflict <;> assumption

end PrecedentLean.SharedRepair.Graph

namespace PrecedentLean.SharedRepair.Graph
open PrecedentGames BoundedWidthGames DynamicCanavotto UniformDeletion

-- Source module: PrecedentLean.GraphRepair
theorem Statement.graph_cost {n} {r : Case Nat} (hm : MatchesFiling (filing n) r) (side : r.outcome = .plaintiff)
    (adj : Nat × Nat → Bool) :
    (missedKeys (graphFamily n adj) r).length =
      (edges n adj).length - ((pairs (vertexSet n (r.ratio.map Factor.id))).filter adj).length := by
  apply _root_.PrecedentLean.SharedRepair.Graph.graph_cost <;> assumption

end PrecedentLean.SharedRepair.Graph

namespace PrecedentLean.SharedRepair.Graph
open PrecedentGames UniformDeletion

-- Source module: PrecedentLean.GraphRepair
theorem Statement.reduceClique_correct (n k : Nat) (adj : Nat × Nat → Bool) :
    (reduceClique n k adj).accepts ↔ Clique n k adj := by
  apply _root_.PrecedentLean.SharedRepair.Graph.reduceClique_correct <;> assumption

end PrecedentLean.SharedRepair.Graph

namespace PrecedentLean.SharedRepair.Graph
open PrecedentGames UniformDeletion

-- Source module: PrecedentLean.GraphRepair
theorem Statement.triangle_frontier (k m : Nat) :
    SharedRepairable (graphFamily 3 (fun _ ↦ true)) (filing 3) .plaintiff k m ↔
    (1 ≤ k ∧ 3 ≤ m) ∨ (2 ≤ k ∧ 2 ≤ m) ∨ 3 ≤ k := by
  apply _root_.PrecedentLean.SharedRepair.Graph.triangle_frontier <;> assumption

end PrecedentLean.SharedRepair.Graph

namespace PrecedentLean.SharedRepair.Graph
open PrecedentGames UniformDeletion

-- Source module: PrecedentLean.GraphRepair
theorem Statement.unsupported_middle (a b : Nat) (hb : 0 < b) :
    ¬ (2*a+2*b ≤ a+3*b ∧ 2*a+2*b ≤ 3*a) := by
  apply _root_.PrecedentLean.SharedRepair.Graph.unsupported_middle <;> assumption

end PrecedentLean.SharedRepair.Graph

namespace PrecedentLean.SharedRepair.Graph
open ComplexityBounds UniformDeletion

-- Source module: PrecedentLean.GraphEncoding
theorem Statement.graph_encoding_bound (n k m : Nat) (adj : Nat × Nat → Bool) :
    instanceBits n k m adj ≤ 2*(1+(edges n adj).length*(1+(privateRef% PrecedentLean.GraphEncoding PrecedentLean.SharedRepair.Graph.recordBound) n)) +
      (4+(n+1)*(2+natBits n)) + natBits k + natBits m := by
  apply _root_.PrecedentLean.SharedRepair.Graph.graph_encoding_bound <;> assumption

end PrecedentLean.SharedRepair.Graph

namespace PrecedentLean.CapturePolicy
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames
variable {α ι : Type} [DecidableEq α]

-- Source module: PrecedentLean.CapturePolicy
theorem Statement.search_exact (k : Nat) (P : List (Filing α)) (q : Scenario α) (s : Side) (n : Nat)
    (W : List ι) (D : ι → CaseBase α) :
    search k P q s n W D = true ↔ UniformWinsWithin k n (· ∈ W) D P q s := by
  apply _root_.PrecedentLean.CapturePolicy.search_exact <;> assumption

end PrecedentLean.CapturePolicy

namespace PrecedentLean.CapturePolicy
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames
variable {α ι : Type} [DecidableEq α]

-- Source module: PrecedentLean.CapturePolicy
theorem Statement.all_horizons (k : Nat) (P : List (Filing α)) (q : Scenario α) (s : Side)
    (W : List ι) (D : ι → CaseBase α) :
    search k P q s (ComplexityBounds.extDedup P).length W D = true ↔
      ∃ n, UniformWinsWithin k n (· ∈ W) D P q s := by
  apply _root_.PrecedentLean.CapturePolicy.all_horizons <;> assumption

end PrecedentLean.CapturePolicy

namespace PrecedentLean.CapturePolicy
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames
variable {α ι : Type} [DecidableEq α]

-- Source module: PrecedentLean.CapturePolicy
theorem Statement.check_sound (k : Nat) (P : List (Filing α)) (q : Scenario α) (s : Side)
    (v : Bool) (n : Nat) (W : List ι) (D : ι → CaseBase α) (a : Advice α n)
    (ok : check k P q s v n W D a = true) : search k P q s n W D = v := by
  apply _root_.PrecedentLean.CapturePolicy.check_sound <;> assumption

end PrecedentLean.CapturePolicy

namespace PrecedentLean.CapturePolicy
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames
variable {α ι : Type} [DecidableEq α]

-- Source module: PrecedentLean.CapturePolicy
theorem Statement.tree_complete (k : Nat) (P : List (Filing α)) (q : Scenario α) (s : Side)
    (n : Nat) (W : List ι) (D : ι → CaseBase α) (v : Bool)
    (result : search k P q s n W D = v) :
    check k P q s v n W D (tree k P n W D) = true := by
  apply _root_.PrecedentLean.CapturePolicy.tree_complete <;> assumption

end PrecedentLean.CapturePolicy

namespace PrecedentLean.CapturePolicy
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames
variable {α ι : Type} [DecidableEq α]

-- Source module: PrecedentLean.CapturePolicy
theorem Statement.goal_update {r : Case α} {D} (h : Consistent (r::D)) (q : Scenario α) (s : Side) :
    ParaForced (r::D) q s ↔ ParaForced D q s ∨ Supports r q s := by
  apply _root_.PrecedentLean.CapturePolicy.goal_update <;> assumption

end PrecedentLean.CapturePolicy

namespace PrecedentLean.CapturePolicy
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames
variable {α ι : Type} [DecidableEq α]

-- Source module: PrecedentLean.CapturePolicy
theorem Statement.menu_update {r t : Case α} {D f k} (h : Consistent (r::D)) :
    LegalReplyBounded k (r::D) f t ↔ LegalReplyBounded k D f t ∧ ¬PairwiseConflict t r := by
  apply _root_.PrecedentLean.CapturePolicy.menu_update <;> assumption

end PrecedentLean.CapturePolicy

namespace PrecedentLean.CapturePolicy
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames
variable {α ι : Type} [DecidableEq α]

-- Source module: PrecedentLean.CapturePolicy
theorem Statement.profile_game_iff {k P q s n} {A A' : ι → Prop} {D E : ι → CaseBase α}
    (live : ∀ i, A i ↔ A' i) (p : ∀ i, A i → SameProfile k P q s (D i) (E i)) :
    UniformWinsWithin k n A D P q s ↔ UniformWinsWithin k n A' E P q s := by
  apply _root_.PrecedentLean.CapturePolicy.profile_game_iff <;> assumption

end PrecedentLean.CapturePolicy

namespace PrecedentLean.CapturePolicy.MenuControl
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames
variable {α ι : Type} [DecidableEq α]

-- Source module: PrecedentLean.CapturePolicy
theorem Statement.same_menus (f : Filing Nat) (t : Case Nat) :
    LegalReplyBounded 1 small f t ↔ LegalReplyBounded 1 large f t := by
  apply _root_.PrecedentLean.CapturePolicy.MenuControl.same_menus <;> assumption

end PrecedentLean.CapturePolicy.MenuControl

namespace PrecedentLean.CapturePolicy.MenuControl
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames
variable {α ι : Type} [DecidableEq α]

-- Source module: PrecedentLean.CapturePolicy
theorem Statement.goal_differs : ¬ParaForced small target .plaintiff ∧ ParaForced large target .plaintiff := by
  apply _root_.PrecedentLean.CapturePolicy.MenuControl.goal_differs <;> assumption

end PrecedentLean.CapturePolicy.MenuControl

namespace PrecedentLean.CapturePolicy
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames
variable {α ι : Type} [DecidableEq α]

-- Source module: PrecedentLean.CapturePolicy
theorem Statement.solve_checked (k : Nat) (P : List (Filing α)) (q : Scenario α) (s : Side)
    (first : ι) (rest : List ι) (D : ι → CaseBase α) :
    let (v,c) := solve k P q s first rest D
    check k P q s v (ComplexityBounds.extDedup P).length (first::rest) D c = true := by
  apply _root_.PrecedentLean.CapturePolicy.solve_checked <;> assumption

end PrecedentLean.CapturePolicy

namespace PrecedentLean.CapturePolicy
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames
variable {α ι : Type} [DecidableEq α]

-- Source module: PrecedentLean.CapturePolicy
theorem Statement.observed_nonempty {k W D f} {r : Case α} (h : r ∈ reachable k (ι := ι) W D f) :
    survivors k W D f r ≠ [] := by
  apply _root_.PrecedentLean.CapturePolicy.observed_nonempty <;> assumption

end PrecedentLean.CapturePolicy

namespace PrecedentLean.ContinuationChecks
open EpistemicGames UniformReadings CapturePolicy SharedRepair

-- Source module: PrecedentLean.ContinuationChecks
theorem Statement.capture_fixtures :
    (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.policyTest) Capture.pool 1 false = true ∧
    (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.policyTest) (Capture.probe :: Capture.pool) 1 false = true ∧
    (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.policyTest) (Capture.probe :: Capture.pool) 2 true = true ∧
    check 1 (Capture.probe :: Capture.pool) Capture.target .plaintiff true 2 (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.W) Capture.docket [] = false ∧
    search 1 [Defense.filing] Defense.filing.scenario .plaintiff 1 (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.W) Defense.docket = false := by
  apply _root_.PrecedentLean.ContinuationChecks.capture_fixtures <;> assumption

end PrecedentLean.ContinuationChecks

namespace PrecedentLean.ContinuationChecks
open EpistemicGames UniformReadings CapturePolicy SharedRepair

-- Source module: PrecedentLean.ContinuationChecks
theorem Statement.sharp_observations :
    (reachable 1 (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.W) Sharp.family.docket Sharp.filing).length = 4 ∧
    (reachable 1 (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.W) Sharp.family.docket Sharp.filing).all (fun r =>
      (survivors 1 (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.W) Sharp.family.docket Sharp.filing r).length == 1) = true ∧
    (reachable 2 (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.W) Sharp.family.docket Sharp.filing).any (fun r =>
      survivors 2 (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.W) Sharp.family.docket Sharp.filing r == (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.W)) = true ∧
    (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.W).all (fun w => [Side.plaintiff,Side.defendant].all (fun s =>
      (BoundedSearch.replies 1 (Sharp.family.docket w) Sharp.filing).any (fun r => r.outcome == s))) = true := by
  apply _root_.PrecedentLean.ContinuationChecks.sharp_observations <;> assumption

end PrecedentLean.ContinuationChecks

namespace PrecedentLean.ContinuationChecks
open EpistemicGames UniformReadings CapturePolicy SharedRepair

-- Source module: PrecedentLean.ContinuationChecks
theorem Statement.append_controls :
    (reachable 1 (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.W) Sharp.family.docket Sharp.filing).any (fun r =>
      let live := survivors 1 (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.W) Sharp.family.docket Sharp.filing r
      r.outcome == .defendant && (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.commonAt) Sharp.filing live Sharp.family.docket 1 &&
        !((privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.commonAt) Sharp.filing live (fun i => r :: Sharp.family.docket i) 1)) = true ∧
    (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.commonAt) PostRulingWidth.Overlap.followup (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.W) PostRulingWidth.Overlap.family.docket 1 = false ∧
    (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.commonAt) PostRulingWidth.Overlap.followup (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.W) PostRulingWidth.Overlap.family.docket 2 = true ∧
    (reachable 1 (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.W) PostRulingWidth.Overlap.family.docket PostRulingWidth.Overlap.probe).all (fun r =>
      let live := survivors 1 (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.W) PostRulingWidth.Overlap.family.docket PostRulingWidth.Overlap.probe r
      (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.commonAt) PostRulingWidth.Overlap.followup live PostRulingWidth.Overlap.family.docket 1 &&
        (privateRef% PrecedentLean.ContinuationChecks PrecedentLean.ContinuationChecks.commonAt) PostRulingWidth.Overlap.followup live (fun i => r :: PostRulingWidth.Overlap.family.docket i) 1) = true := by
  apply _root_.PrecedentLean.ContinuationChecks.append_controls <;> assumption

end PrecedentLean.ContinuationChecks

namespace PrecedentLean.ContinuationChecks
open EpistemicGames UniformReadings CapturePolicy SharedRepair

-- Source module: PrecedentLean.ContinuationChecks
theorem Statement.emitted_repair :
    Search.repair (duplicates 2) (UniformDeletion.filing 2) .plaintiff 1 2 = some ([0,1],[0]) ∧
    Search.repair (duplicates 2) (UniformDeletion.filing 2) .plaintiff 1 1 = none ∧
    (Search.repair (alignment false) (UniformDeletion.filing 2) .plaintiff 1 1).isSome = true ∧
    Search.repair (alignment true) (UniformDeletion.filing 2) .plaintiff 1 1 = none := by
  apply _root_.PrecedentLean.ContinuationChecks.emitted_repair <;> assumption

end PrecedentLean.ContinuationChecks

namespace PrecedentLean.SharedRepair.Restoration
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver DynamicCanavotto

-- Source module: PrecedentLean.SharedRestoration
theorem Statement.augment_iff {F : Family} {f s D T} (keys : D ⊆ F.keys)
    (old : ∀ w ∈ F.worlds, Hits T (rows (retained F w D) f s)) (U : List Nat) :
    (∀ w ∈ F.worlds, Hits (T ++ U) (rows (F.keys.map (F.record w)) f s)) ↔
      Hits U (residual F f s D T) := by
  apply _root_.PrecedentLean.SharedRepair.Restoration.augment_iff <;> assumption

end PrecedentLean.SharedRepair.Restoration

namespace PrecedentLean.SharedRepair.Restoration
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver DynamicCanavotto

-- Source module: PrecedentLean.SharedRestoration
theorem Statement.residual_bound (F f s D T) :
    (residual F f s D T).length ≤ F.worlds.length * D.length := by
  apply _root_.PrecedentLean.SharedRepair.Restoration.residual_bound <;> assumption

end PrecedentLean.SharedRepair.Restoration

namespace PrecedentLean.SharedRepair.Restoration
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver DynamicCanavotto

-- Source module: PrecedentLean.SharedRestoration
theorem Statement.restore_ruling {F : Family} {f r k D} (keys : D ⊆ F.keys)
    (old : ∀ w ∈ F.worlds, LegalReplyBounded k (retained F w D) f r)
    (possible : [] ∉ residual F f r.outcome D (r.ratio.map Factor.id)) :
    ∃ r' : Case Nat, r'.outcome = r.outcome ∧ r.ratio <+: r'.ratio ∧
      ∀ w ∈ F.worlds, LegalReplyBounded
        (r.ratio.length + (residual F f r.outcome D (r.ratio.map Factor.id)).length)
        (F.keys.map (F.record w)) f r' := by
  apply _root_.PrecedentLean.SharedRepair.Restoration.restore_ruling <;> assumption

end PrecedentLean.SharedRepair.Restoration

namespace PrecedentLean.SharedRepair.Restoration
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver DynamicCanavotto

-- Source module: PrecedentLean.SharedRestoration
theorem Statement.restore_width {F : Family} {f s k m} (edit : SharedRepairable F f s k m)
    (gaps : ∀ w ∈ F.worlds, ∀ a ∈ F.keys, [] ∉ (rows [F.record w a] f s).tail) :
    SharedRepairable F f s (k + F.worlds.length*m) 0 := by
  apply _root_.PrecedentLean.SharedRepair.Restoration.restore_width <;> assumption

end PrecedentLean.SharedRepair.Restoration

namespace PrecedentLean.SharedRepair.Restoration
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver DynamicCanavotto

-- Source module: PrecedentLean.SharedRestoration
theorem Statement.restoration_iff {F : Family} {f s k m} (edit : SharedRepairable F f s k m) :
    (∃ b, SharedRepairable F f s b 0) ↔
    (∀ w ∈ F.worlds, ∀ a ∈ F.keys, [] ∉ (rows [F.record w a] f s).tail) := by
  apply _root_.PrecedentLean.SharedRepair.Restoration.restoration_iff <;> assumption

end PrecedentLean.SharedRepair.Restoration

namespace PrecedentLean.SharedRepair.Restoration.Sharp
open PrecedentGames BoundedWidthGames DynamicCanavotto UniformDeletion ReplyObligations

-- Source module: PrecedentLean.RestorationSharp
theorem Statement.chronology (q k m w) (hq : 0 < q) :
    let F := family q k m hq
    Built .defendant (F.keys.map (F.record w)) := by
  apply _root_.PrecedentLean.SharedRepair.Restoration.Sharp.chronology <;> assumption

end PrecedentLean.SharedRepair.Restoration.Sharp

namespace PrecedentLean.SharedRepair.Restoration.Sharp
open PrecedentGames BoundedWidthGames DynamicCanavotto UniformDeletion ReplyObligations

-- Source module: PrecedentLean.RestorationSharp
theorem Statement.nonempty_gaps (q k m) (hq : 0 < q) (hk : 0 < k) :
    let F := family q k m hq
    ∀ w ∈ F.worlds, ∀ a ∈ F.keys,
      [] ∉ (rows [F.record w a] (filing (k+q*m)) .plaintiff).tail := by
  apply _root_.PrecedentLean.SharedRepair.Restoration.Sharp.nonempty_gaps <;> assumption

end PrecedentLean.SharedRepair.Restoration.Sharp

namespace PrecedentLean.SharedRepair.Restoration.Sharp
open PrecedentGames BoundedWidthGames DynamicCanavotto UniformDeletion ReplyObligations

-- Source module: PrecedentLean.RestorationSharp
theorem Statement.frontier (q k m b d) (hq : 0 < q) (hk : 0 < k) (hd : d ≤ m) :
    SharedRepairable (family q k m hq) (filing (k+q*m)) .plaintiff b d ↔ k+q*(m-d) ≤ b := by
  apply _root_.PrecedentLean.SharedRepair.Restoration.Sharp.frontier <;> assumption

end PrecedentLean.SharedRepair.Restoration.Sharp

namespace PrecedentLean.SharedRepair.Restoration.Sharp
open PrecedentGames BoundedWidthGames DynamicCanavotto UniformDeletion ReplyObligations

-- Source module: PrecedentLean.RestorationSharp
theorem Statement.minimum_deletions (q k m d) (hq : 0 < q) (hk : 0 < k) :
    SharedRepairable (family q k m hq) (filing (k+q*m)) .plaintiff k d ↔ m ≤ d := by
  apply _root_.PrecedentLean.SharedRepair.Restoration.Sharp.minimum_deletions <;> assumption

end PrecedentLean.SharedRepair.Restoration.Sharp

namespace PrecedentLean.SharedRepair.Restoration.Sharp
open PrecedentGames BoundedWidthGames DynamicCanavotto UniformDeletion ReplyObligations

-- Source module: PrecedentLean.RestorationSharp
theorem Statement.anchor_survives {q k m i} (hi : i < k) (D : List Nat) (budget : D.length ≤ m) :
    ∃ a ∈ List.range (keyCount k m), a ∉ D ∧ ∀ w, requiredId q k m w a = i := by
  apply _root_.PrecedentLean.SharedRepair.Restoration.Sharp.anchor_survives <;> assumption

end PrecedentLean.SharedRepair.Restoration.Sharp

namespace PrecedentLean.SharedRepair.Restoration.Sharp
open PrecedentGames BoundedWidthGames DynamicCanavotto UniformDeletion ReplyObligations

-- Source module: PrecedentLean.RestorationSharp
theorem Statement.union_consistent (q k m : Nat) :
    Consistent ((List.range q).flatMap fun w => (List.range (keyCount k m)).map
      (fun a => record (k+q*m) (requiredId q k m w a))) := by
  apply _root_.PrecedentLean.SharedRepair.Restoration.Sharp.union_consistent <;> assumption

end PrecedentLean.SharedRepair.Restoration.Sharp

namespace PrecedentLean.StructuralDichotomies
open SharedRepair UniformReadings DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.representative_iff {F f s a E} (stable : StableGaps F f s) (key : a ∈ F.keys) :
    (gapsAt F f s a).head? = some E ↔ E ∈ gapsAt F f s a := by
  apply _root_.PrecedentLean.StructuralDichotomies.representative_iff <;> assumption

end PrecedentLean.StructuralDichotomies

namespace PrecedentLean.StructuralDichotomies
open SharedRepair UniformReadings DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.stable_missed {F f r a} (hm : MatchesFiling f r) (stable : StableGaps F f r.outcome)
    (key : a ∈ F.keys) :
    a ∈ missedKeys F r ↔ ∃ E, (gapsAt F f r.outcome a).head? = some E ∧
      ¬ ∃ i ∈ E, i ∈ r.ratio.map Factor.id := by
  apply _root_.PrecedentLean.StructuralDichotomies.stable_missed <;> assumption

end PrecedentLean.StructuralDichotomies

namespace PrecedentLean.StructuralDichotomies
open SharedRepair UniformReadings DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.undeletable_empty {F f s a} (key : a ∈ F.keys) (stable : StableGaps F f s)
    (empty : (gapsAt F f s a).head? = some []) (fixed : ¬ Eligible F s [a]) (k m) :
    ¬ SharedRepairable F f s k m := by
  apply _root_.PrecedentLean.StructuralDichotomies.undeletable_empty <;> assumption

end PrecedentLean.StructuralDichotomies

namespace PrecedentLean.StructuralDichotomies
open SharedRepair UniformReadings DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.singleton_missed_keys {F f r lab} (hm : MatchesFiling f r)
    (stable : StableGaps F f r.outcome) (labels : SingletonLabels F f r.outcome lab) :
    missedKeys F r = F.keys.filter (singletonMiss lab (r.ratio.map Factor.id)) := by
  apply _root_.PrecedentLean.StructuralDichotomies.singleton_missed_keys <;> assumption

end PrecedentLean.StructuralDichotomies

namespace PrecedentLean.StructuralDichotomies
open SharedRepair UniformReadings DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.distinct_coverage (T L : List Nat) (nd : T.Nodup) :
    L.countP (fun i => decide (i ∈ T)) = (T.map L.count).sum := by
  apply _root_.PrecedentLean.StructuralDichotomies.distinct_coverage <;> assumption

end PrecedentLean.StructuralDichotomies

namespace PrecedentLean.StructuralDichotomies
open SharedRepair UniformReadings DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.singleton_cost {F f r lab} (hm : MatchesFiling f r)
    (stable : StableGaps F f r.outcome) (labels : SingletonLabels F f r.outcome lab)
    (T : List Nat) (nd : T.Nodup) (same : ∀ x, x ∈ T ↔ x ∈ r.ratio.map Factor.id) :
    (missedKeys F r).length + (T.map (F.keys.filterMap lab).count).sum =
      (F.keys.filterMap lab).length := by
  apply _root_.PrecedentLean.StructuralDichotomies.singleton_cost <;> assumption

end PrecedentLean.StructuralDichotomies

namespace PrecedentLean.StructuralDichotomies
open SharedRepair UniformReadings DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.mandatory_iff {F f r} (hm : MatchesFiling f r) (stable : StableGaps F f r.outcome) :
    Eligible F r.outcome (missedKeys F r) ↔
      ∀ a ∈ F.keys, ¬ Eligible F r.outcome [a] → ∀ E,
        (gapsAt F f r.outcome a).head? = some E → ∃ i ∈ E, i ∈ r.ratio.map Factor.id := by
  apply _root_.PrecedentLean.StructuralDichotomies.mandatory_iff <;> assumption

end PrecedentLean.StructuralDichotomies

namespace PrecedentLean.StructuralDichotomies
open SharedRepair UniformReadings DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.ranked_prefix {A B : List Nat} (sub : A.Sublist B) (sorted : B.Pairwise (· ≥ ·))
    (k : Nat) (cap : A.length ≤ k) : A.sum ≤ (B.take k).sum := by
  apply _root_.PrecedentLean.StructuralDichotomies.ranked_prefix <;> assumption

end PrecedentLean.StructuralDichotomies

namespace PrecedentLean.StructuralDichotomies
open SharedRepair UniformReadings DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.topFactors_optimal {pool labels T : List Nat} (nd : pool.Nodup)
    (inside : labels ⊆ pool) {k : Nat} (cap : T.length ≤ k) :
    labels.countP (fun i ↦ decide (i ∈ T)) ≤
      labels.countP (fun i ↦ decide (i ∈ topFactors pool labels k)) := by
  apply _root_.PrecedentLean.StructuralDichotomies.topFactors_optimal <;> assumption

end PrecedentLean.StructuralDichotomies

namespace PrecedentLean.StructuralDichotomies
open SharedRepair UniformReadings DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.shared_gap {F f s} (shared : SharedProFacts F s) : StableGaps F f s := by
  apply _root_.PrecedentLean.StructuralDichotomies.shared_gap <;> assumption

end PrecedentLean.StructuralDichotomies

namespace PrecedentLean.StructuralDichotomies
open SharedRepair UniformReadings DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.shared_restore {F f s k m} (shared : SharedProFacts F s)
    (edited : SharedRepairable F f s k m) (finite : ∃ b, SharedRepairable F f s b 0) :
    SharedRepairable F f s (k+m) 0 := by
  apply _root_.PrecedentLean.StructuralDichotomies.shared_restore <;> assumption

end PrecedentLean.StructuralDichotomies

namespace PrecedentLean.StructuralDichotomies
open SharedRepair UniformReadings DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.one_delete_at_one {F f s} (shared : SharedProFacts F s)
    (edited : SharedRepairable F f s 1 1) (finite : ∃ b, SharedRepairable F f s b 0) :
    SharedRepairable F f s 2 0 := by
  apply _root_.PrecedentLean.StructuralDichotomies.one_delete_at_one <;> assumption

end PrecedentLean.StructuralDichotomies

namespace PrecedentLean.StructuralDichotomies
open SharedRepair UniformReadings DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.stutter_contraction (G : ReachGame State Act) (rank : State → Nat)
    (replay : ∀ x, ∀ a ∈ G.actions, G.step x a x ∨ ∀ y, G.step x a y → rank y < rank x)
    {x n} (win : G.Wins n x) : G.Wins (rank x) x := by
  apply _root_.PrecedentLean.StructuralDichotomies.stutter_contraction <;> assumption

end PrecedentLean.StructuralDichotomies

namespace PrecedentLean.StructuralDichotomies
open SharedRepair UniformReadings DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.occurrence_refiling :
    AdmissibleFiling (privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.repeatedFiling) ∧ LegalReplyBounded 1 [] (privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.repeatedFiling) (privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.blockReply) ∧
    LegalReplyBounded 1 [(privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.blockReply)] (privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.repeatedFiling) (privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.blockReply) ∧
    DeadlockEscapeFPT.Repairable [(privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.blockReply)] (privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.repeatedFiling) .plaintiff 1 1 ∧
    ¬ DeadlockEscapeFPT.Repairable [(privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.blockReply),(privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.blockReply)] (privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.repeatedFiling) .plaintiff 1 1 := by
  apply _root_.PrecedentLean.StructuralDichotomies.occurrence_refiling <;> assumption

end PrecedentLean.StructuralDichotomies

namespace PrecedentLean.StructuralDichotomies
open SharedRepair UniformReadings DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.post_probe_equivalent {ι : Type} {k P q s h} {A B : ι → Prop} {D E : ι → CaseBase Nat}
    {f g : Filing Nat} {r t : Case Nat}
    (live : ∀ i, EpistemicGames.After k A D f r i ↔ EpistemicGames.After k B E g t i)
    (profile : ∀ i, EpistemicGames.After k A D f r i →
      CapturePolicy.SameProfile k P q s (r :: D i) (t :: E i)) :
    EpistemicGames.UniformWinsWithin k h (EpistemicGames.After k A D f r)
      (fun i ↦ r :: D i) P q s ↔
    EpistemicGames.UniformWinsWithin k h (EpistemicGames.After k B E g t)
      (fun i ↦ t :: E i) P q s := by
  apply _root_.PrecedentLean.StructuralDichotomies.post_probe_equivalent <;> assumption

end PrecedentLean.StructuralDichotomies

namespace PrecedentLean.StructuralDichotomies.Realization
open SharedRepair UniformReadings DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.aligned_universality (worlds keys U : List Nat) (hw : worlds ≠ []) (hk : keys.Nodup)
    (nonempty : U ≠ []) (s : Side) (input : Nat → Nat → Option (List Nat)) :
    let F := realize worlds keys U hw hk s input
    AdmissibleFiling (filing U s) ∧
      (∀ w, Built s.flip (F.keys.map (F.record w))) ∧
      Consistent (F.worlds.flatMap (fun w ↦ F.keys.map (F.record w))) ∧
      (∀ w a, (rows [F.record w a] (filing U s) s).tail =
        (input w a).toList.map (fun E ↦ U.filter (fun i ↦ E.contains i))) := by
  apply _root_.PrecedentLean.StructuralDichotomies.Realization.aligned_universality <;> assumption

end PrecedentLean.StructuralDichotomies.Realization

namespace PrecedentLean.StructuralDichotomies.Append
open SharedRepair DynamicCanavotto ReplyObligations PrecedentGames BoundedWidthGames VerifiedSolver UniformReadings

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.extend_iff (F : ReadingFamily Nat) (c : Nat → Case Nat) (ok f s k) :
    width (extend F c ok) f s k ↔ ∃ T : List Nat, T.length ≤ k ∧
      Hits T (jointRows F f s) ∧ Hits T (added F c f s) := by
  apply _root_.PrecedentLean.StructuralDichotomies.Append.extend_iff <;> assumption

end PrecedentLean.StructuralDichotomies.Append

namespace PrecedentLean.StructuralDichotomies.Append
open SharedRepair DynamicCanavotto ReplyObligations PrecedentGames BoundedWidthGames VerifiedSolver UniformReadings

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.contested_bounds {F c ok f s t} (minimum : ∀ b, width F f s b ↔ t ≤ b) :
    (∀ b, width (extend F c ok) f s b → t ≤ b) ∧
    ((∀ b, ¬ width (extend F c ok) f s b) ↔ [] ∈ added F c f s) ∧
    ([] ∉ added F c f s → width (extend F c ok) f s (t+F.readings.length)) := by
  apply _root_.PrecedentLean.StructuralDichotomies.Append.contested_bounds <;> assumption

end PrecedentLean.StructuralDichotomies.Append

namespace PrecedentLean.StructuralDichotomies.Append
open SharedRepair DynamicCanavotto ReplyObligations PrecedentGames BoundedWidthGames VerifiedSolver UniformReadings

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.stable_of_shared {F c f s}
    (shared : ∀ v ∈ F.readings, ∀ w ∈ F.readings, ∀ i : Nat,
      (⟨i,s⟩ : Factor Nat) ∈ (c v).facts ↔ ⟨i,s⟩ ∈ (c w).facts) : Stable F c f s := by
  apply _root_.PrecedentLean.StructuralDichotomies.Append.stable_of_shared <;> assumption

end PrecedentLean.StructuralDichotomies.Append

namespace PrecedentLean.StructuralDichotomies.Append
open SharedRepair DynamicCanavotto ReplyObligations PrecedentGames BoundedWidthGames VerifiedSolver UniformReadings

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.stable_one {F c f s w} (one : F.readings = [w]) : Stable F c f s := by
  apply _root_.PrecedentLean.StructuralDichotomies.Append.stable_one <;> assumption

end PrecedentLean.StructuralDichotomies.Append

namespace PrecedentLean.StructuralDichotomies.Append
open SharedRepair DynamicCanavotto ReplyObligations PrecedentGames BoundedWidthGames VerifiedSolver UniformReadings

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.stable_trichotomy {F c ok f s t} (stable : Stable F c f s)
    (minimum : ∀ b, width F f s b ↔ t ≤ b) :
    ((∀ b, width (extend F c ok) f s b ↔ t ≤ b) ↔ optimumHits F c f s t) ∧
    ((∀ b, width (extend F c ok) f s b ↔ t+1 ≤ b) ↔
       [] ∉ added F c f s ∧ ¬ optimumHits F c f s t) ∧
    ((∀ b, ¬ width (extend F c ok) f s b) ↔ [] ∈ added F c f s) := by
  apply _root_.PrecedentLean.StructuralDichotomies.Append.stable_trichotomy <;> assumption

end PrecedentLean.StructuralDichotomies.Append

namespace PrecedentLean.StructuralDichotomies.Append
open SharedRepair DynamicCanavotto ReplyObligations PrecedentGames BoundedWidthGames VerifiedSolver UniformReadings
open SharedRepair.Restoration.Sharp

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.sharp_contested (q t : Nat) (hq : 0<q) (ht : 0<t) :
    ∃ (F : ReadingFamily Nat) (f : Filing Nat) (c : Nat → Case Nat)
      (ok : ∀ w ∈ F.readings, Consistent (c w :: F.docket w)),
      F.readings.length = q ∧ AdmissibleFiling f ∧ (∀ w, (c w).outcome = .defendant) ∧
      (∀ w, Built .defendant (c w :: F.docket w)) ∧
      (∀ b, width F f .plaintiff b ↔ t ≤ b) ∧
      (∀ b, width (extend F c ok) f .plaintiff b ↔ t+q ≤ b) := by
  apply _root_.PrecedentLean.StructuralDichotomies.Append.sharp_contested <;> assumption

end PrecedentLean.StructuralDichotomies.Append

namespace PrecedentLean.StructuralDichotomies.Probe
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames CapturePolicy

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.consistent_union : Consistent (docket false ++ docket true) := by
  apply _root_.PrecedentLean.StructuralDichotomies.Probe.consistent_union <;> assumption

end PrecedentLean.StructuralDichotomies.Probe

namespace PrecedentLean.StructuralDichotomies.Probe
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames CapturePolicy

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.unique_probes (w : Bool) :
    replies 1 (docket w) domino = [progress] ∧ replies 1 (docket w) info = [observed w] := by
  apply _root_.PrecedentLean.StructuralDichotomies.Probe.unique_probes <;> assumption

end PrecedentLean.StructuralDichotomies.Probe

namespace PrecedentLean.StructuralDichotomies.Probe
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames CapturePolicy

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.partition_inversion :
    observed false ≠ observed true ∧
    (∀ w, survivors 1 (privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.Probe.worlds) docket info (observed w) = [w]) ∧
    survivors 1 (privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.Probe.worlds) docket domino progress = (privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.Probe.worlds) ∧
    (∀ f ∈ [domino,info,target], AdmissibleFiling f) := by
  apply _root_.PrecedentLean.StructuralDichotomies.Probe.partition_inversion <;> assumption

end PrecedentLean.StructuralDichotomies.Probe

namespace PrecedentLean.StructuralDichotomies.Probe
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames CapturePolicy

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.domino_two_rounds :
    ¬ UniformWinsWithin 1 1 (· ∈ (privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.Probe.worlds)) docket [target] target.scenario .plaintiff ∧
    ¬ UniformWinsWithin 1 1 (· ∈ (privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.Probe.worlds)) docket [domino,target] target.scenario .plaintiff ∧
    UniformWinsWithin 1 1 (· ∈ (privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.Probe.worlds)) (fun i => progress :: docket i) [target] target.scenario .plaintiff ∧
    UniformWinsWithin 1 2 (· ∈ (privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.Probe.worlds)) docket [domino,target] target.scenario .plaintiff := by
  apply _root_.PrecedentLean.StructuralDichotomies.Probe.domino_two_rounds <;> assumption

end PrecedentLean.StructuralDichotomies.Probe

namespace PrecedentLean.StructuralDichotomies.Probe
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames CapturePolicy

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.identifying_loses (w : Bool) (r : Case Nat) (hr : LegalReplyBounded 1 (docket w) info r)
    (k h : Nat) (pool : List (Filing Nat)) :
    ¬ UniformWinsWithin k h (After 1 (· ∈ (privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.Probe.worlds)) docket info r) (fun j => r::docket j)
       pool target.scenario .plaintiff := by
  apply _root_.PrecedentLean.StructuralDichotomies.Probe.identifying_loses <;> assumption

end PrecedentLean.StructuralDichotomies.Probe

namespace PrecedentLean.StructuralDichotomies.Probe
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames CapturePolicy

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.info_blocks_reply (w : Bool) (r : Case Nat) (hr : LegalReplyBounded 1 (docket w) info r)
    {t : Case Nat} {k : Nat} (leg : LegalReplyBounded k (r :: docket w) target t) :
    t.outcome ≠ .plaintiff := by
  apply _root_.PrecedentLean.StructuralDichotomies.Probe.info_blocks_reply <;> assumption

end PrecedentLean.StructuralDichotomies.Probe

namespace PrecedentLean.StructuralDichotomies.Probe.Matched
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames CapturePolicy
open Stage

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.matched_commitments (n : Nat) :
    Nonempty (ObsBijection (n+1) (privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.Probe.worlds) (family n) (probe n safe) (probe n hazard)) ∧
    (∀ w, Consistent (family n w)) ∧
    (∀ w i, ∃ r, LegalReplyBounded (n+1) (family n w) (probe n i) r) ∧
    (∀ r w, LegalReplyBounded (n+1) (family n w) (probe n safe) r →
      ∃ t, LegalReplyBounded (n+1) (r :: family n w) (probe n query) t) ∧
    (∀ r w, LegalReplyBounded (n+1) (family n w) (probe n hazard) r →
      ¬ ∃ t, LegalReplyBounded (n+1) (r :: family n w) (probe n query) t) := by
  apply _root_.PrecedentLean.StructuralDichotomies.Probe.Matched.matched_commitments <;> assumption

end PrecedentLean.StructuralDichotomies.Probe.Matched

namespace PrecedentLean.StructuralDichotomies.Probe.Matched
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames CapturePolicy
open Stage

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.matching_identifies (n : Nat) (i : Stage) (used : i = safe ∨ i = hazard)
    (r : Case (privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.Probe.Matched.Lifted)) (w v : Bool) (a : LegalReplyBounded (n+1) (family n w) (probe n i) r)
    (b : LegalReplyBounded (n+1) (family n v) (probe n i) r) : w = v := by
  apply _root_.PrecedentLean.StructuralDichotomies.Probe.Matched.matching_identifies <;> assumption

end PrecedentLean.StructuralDichotomies.Probe.Matched

namespace PrecedentLean.StructuralDichotomies.Probe.Matched
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames CapturePolicy
open Stage

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.probe_admissible (n : Nat) (i : Stage) : AdmissibleFiling (probe n i) := by
  apply _root_.PrecedentLean.StructuralDichotomies.Probe.Matched.probe_admissible <;> assumption

end PrecedentLean.StructuralDichotomies.Probe.Matched

namespace PrecedentLean.StructuralDichotomies.Probe.Matched
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames CapturePolicy
open Stage

-- Source module: PrecedentLean.StructuralDichotomies
theorem Statement.common_after_safe (n : Nat) (r : Case (privateRef% PrecedentLean.StructuralDichotomies PrecedentLean.StructuralDichotomies.Probe.Matched.Lifted)) :
    ∃ t, ∀ w, LegalReplyBounded (n+1) (family n w) (probe n safe) r →
      LegalReplyBounded (n+1) (r :: family n w) (probe n query) t := by
  apply _root_.PrecedentLean.StructuralDichotomies.Probe.Matched.common_after_safe <;> assumption

end PrecedentLean.StructuralDichotomies.Probe.Matched
