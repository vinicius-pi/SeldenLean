import Lean
import Selden

/-!
Every declaration in the library, private ones included, may depend on `propext` and `Quot.sound`
and on no other axiom. So there is no `sorry`, no `native_decide` and no choice.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`Selden).isPrefixOf mod do continue
    for name in data.constNames do
      checked := checked + 1
      for ax in ← collectAxioms name do
        unless [``propext, ``Quot.sound].contains ax do
          throwError "{name} depends on the axiom {ax}"
  if checked < 200 then throwError "only {checked} declarations found"
  logInfo m!"{checked} declarations, axioms ⊆ [propext, Quot.sound]"

/-!
`Challenge.lean` states the main theorems without proofs, and `lake comparator` checks the ones that
`comparator.json` lists. A theorem that is on the page and not on the list would look checked when
nobody had proved it. So the page, the list and the library must name the same theorems, and the
page and the library must state them the same way.
-/

run_cmd do
  let config ← ofExcept (Json.parse (include_str "comparator.json"))
  let listed ← ofExcept (config.getObjValAs? (Array Name) "theorem_names")
  let library ← getEnv
  let page ← importModules #[`Challenge] {}
  let some i := page.getModuleIdx? `Challenge | throwError "Challenge.lean was not built"
  for name in page.header.moduleData[i]!.constNames do
    unless listed.contains name do
      throwError "{name} is in Challenge.lean but not in comparator.json, so nothing checks it"
  for name in listed do
    let some stated := page.find? name
      | throwError "{name} is in comparator.json but not in Challenge.lean"
    let some proved := library.find? name
      | throwError "{name} is in Challenge.lean but not in the library"
    unless stated.type == proved.type do
      throwError "Challenge.lean and the library state {name} differently"
  logInfo m!"{listed.size} theorems in Challenge.lean, all listed and stated as in the library"
