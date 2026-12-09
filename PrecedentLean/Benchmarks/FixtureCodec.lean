import PrecedentLean.Core

namespace PrecedentLean.Benchmarks.FixtureCodec

/-- Decode a fixture row with a nonempty ratio contained in the winner's recorded facts. -/
def toCase {α : Type} [DecidableEq α] (ofFin : Fin 64 → α)
    (name : String) (pIdxs dIdxs rIdxs : List Nat) (outcome : Side) : Option (Case α) := do
  let toFin (n : Nat) : Option (Fin 64) :=
    if h : n < 64 then some ⟨n, h⟩ else none
  let pIds ← pIdxs.mapM toFin
  let dIds ← dIdxs.mapM toFin
  let rIds ← rIdxs.mapM toFin
  let asFactor (side : Side) (i : Fin 64) : Factor α := ⟨ofFin i, side⟩
  let facts := pIds.map (asFactor .plaintiff) ++ dIds.map (asFactor .defendant)
  let ratio := rIds.map (asFactor outcome)
  if h : ratio ≠ [] ∧ SubFactors ratio facts then
    return ⟨name, facts, ratio, outcome, h.1, h.2, by
      intro factor hf
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
      rfl⟩
  else
    none

end PrecedentLean.Benchmarks.FixtureCodec
