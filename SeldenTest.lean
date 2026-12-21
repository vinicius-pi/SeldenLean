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
