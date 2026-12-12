import research.II.Chains
import research.II.Decide
/-! Independently decide both languages of each chain against a representative,
on the original retained dockets. No compiled profile or code is trusted. -/
namespace PrecedentLean.Validation
open Chains SharedRepair Language

def realize (F : Family) (e : List Nat) : Position Nat Nat :=
  let cache := F.worlds.map fun w => (w,retained F w e)
  ⟨F.worlds,fun w => (cache.lookup w).getD []⟩

def validate (n : Nat) (h : valid n = true) (shard parts : Nat) : IO Unit := do
  let F := family n h
  let G := cfg n
  let es := edits n
  let rep := realize F (es.headD [])
  for (e,i) in es.zipIdx do
    if i%parts == shard then
      let Y := realize F e
      demand (F.worlds.all fun w => Y.D w == retained F w e) "docket identity drift"
      demand (equivalent G rep Y 1) s!"refutations differ on {e}"
      demand (equivalent G rep Y 2) s!"strategies differ on {e}"
      IO.println s!"same,{2*n},{i},1,2"
end PrecedentLean.Validation

def main (args : List String) : IO Unit := do
  let shard := ((args[0]?.getD "0").toNat?).getD 0
  let parts := ((args[1]?.getD "1").toNat?).getD 1
  for n in [1,2,3,4] do
    if h : PrecedentLean.Chains.valid n then PrecedentLean.Validation.validate n h shard parts
    else throw (IO.userError "invalid input")
