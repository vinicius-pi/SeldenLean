import Lean
import PrecedentLeanTest.PublicSpec
import PrecedentLeanTest.JointApplications

open Lean Elab Command

private def inventory : String := include_str "../comparator.json"

-- Check the configured target names against their transitive axiom sets.
run_cmd do
  let config ← IO.ofExcept <| Json.parse inventory
  let targets ← IO.ofExcept <| config.getObjValAs? (List String) "theorem_names"
  unless targets.length == 157 && targets.eraseDups.length == 157 do
    throwError "Expected 157 distinct target names"
  for target in targets do
    let name := target.toName
    let .thmInfo _ ← getConstInfo name | throwError "{name} is not a theorem"
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun ax => ax == ``propext || ax == ``Quot.sound) do
      throwError "{name} uses {axioms}"
    logInfo m!"{name}: {axioms}"

  -- These two concrete defenses apply the abstract theorem inside their constructive proofs.
  for (fixture, target) in [
      (``PrecedentLean.EpistemicGames.Defense.two_reading_ghost_defense,
       ``PrecedentLean.EpistemicGames.epistemic_all_horizon_defense),
      (``PrecedentLean.DynamicCanavotto.inconsistent_defense_witness,
       ``PrecedentLean.DynamicCanavotto.canavotto_all_horizon_court_defense)] do
    let some proof := (← getConstInfo fixture).value? true | throwError "Missing proof for {fixture}"
    unless proof.getUsedConstants.contains target do
      throwError "{fixture} did not exercise {target}"
