import research.Experiment

namespace PrecedentLean.Trial
open SharedRepair RepairIndex CapturePolicy EpistemicGames

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- A cache using the number of eligible deletions in place of the profile
    would give the wrong certificate verdict even at cost one. -/
theorem cost_collision :
    eligible (family 2) [2] = true ∧ eligible (family 2) [3] = true ∧
    direct (family 2) [2] = true ∧ direct (family 2) [3] = false ∧
    query (table (family 2)) [2] ≠ query (table (family 2)) [3] := by decide

theorem reject_edits :
    eligible (family 2) [2,2] = false ∧ eligible (family 2) [2,3,6] = false ∧
    eligible (family 2) [14] = false ∧ eligible (family 2) [0] = false := by decide

theorem no_action :
    check 1 [] Capture.target .plaintiff true 2 CloudPolicy.worlds Capture.docket
      CloudPolicy.policy = false := by decide

-- An observation filters the worlds. Retaining the actual new precedent can
-- change the set of legal continuations even if the survivors stay fixed.
#check ContinuationChecks.append_controls
#check StructuralDichotomies.Probe.Matched.matched_commitments
#check CapturePolicy.MenuControl.same_menus
#check CapturePolicy.MenuControl.goal_differs
#check SharedRepair.alignment_same_multisets
#check SharedRepair.alignment_width_one
#check SharedRepair.duplicates_exact
#print axioms cost_collision
#print axioms reject_edits
#print axioms no_action

-- Exploratory control with no added duplicate keys, outside the timed protocol.
#eval show IO Unit from do
  let F := family 0
  let ds := edits F
  let t := table F
  unless ds.all (fun d => query t d == reference F d) do
    throw <| IO.userError "unextended family disagrees"
  let distinct := (ds.map (query t)).eraseDups.length
  IO.println s!"unextended: {ds.length} edits, {distinct} profiles"

-- Separate static repair task. Print the shared keys and ratio, then
-- include the source theorems certifying both exact minimum budgets.
theorem aligned_threshold (swap : Bool) (m : Nat) :
    SharedRepairable (alignment swap) (UniformDeletion.filing 2) .plaintiff 1 m ↔
      (if swap then 2 else 1) ≤ m := alignment_width_one swap m

#eval show IO Unit from do
  for swap in [false,true] do
    for budget in [0,1,2] do
      let result := Search.repair (alignment swap) (UniformDeletion.filing 2) .plaintiff 1 budget
      unless result.isSome == decide ((if swap then 2 else 1) ≤ budget) do
        throw <| IO.userError "repair threshold disagreement"
      IO.println s!"swap={swap} budget={budget} result={repr result}"
#print axioms aligned_threshold

end PrecedentLean.Trial
