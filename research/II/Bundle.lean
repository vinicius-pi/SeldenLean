import research.II.Chains
import Lean.Data.Json
/-! Data-only export. Complete cases and filing lists, in original order.
A case is [name, facts, ratio, side], a factor [id, side], and a filing
[id, facts]. Side 0 is plaintiff. A leaf certificate is JSON null. -/
namespace PrecedentLean.Bundle
open CapturePolicy PrecedentGames Chains SharedRepair
open Lean (Json toJson)

def side (s : Side) := if s == .plaintiff then 0 else 1
def facts (xs : Scenario Nat) := toJson (xs.map fun x => [x.id,side x.side])
def action (f : Filing Nat) : Json := toJson [toJson f.id,facts f.scenario]
def record (c : Case Nat) : Json :=
  toJson [toJson c.name,facts c.facts,facts c.ratio,toJson (side c.outcome)]

def advice : (m : Nat) → Advice Nat m → Json
  | 0, _ => .null
  | m+1, a => toJson (a.map fun row => [action row.1,
    toJson (row.2.map fun col => [record col.1,advice m col.2])])

def exportData (n : Nat) (h : valid n = true) : Json :=
  let G := cfg n
  let F := family n h
  let B := reference F G []
  Json.mkObj [
    ("factors",toJson (2*n)), ("width",toJson G.k),
    ("pool",toJson (G.P.map action)), ("target",facts G.q), ("side",toJson (side G.s)),
    ("worlds",toJson F.worlds), ("keys",toJson F.keys),
    ("books",toJson (F.worlds.map fun w => F.keys.map fun a => record (F.record w a))),
    ("repairs",toJson ((edits n).map fun e => Json.mkObj
      [("delete",toJson e),("cost",toJson e.length)])),
    ("strategy2",advice 2 (pack 2 (summary G B 2))),
    ("refutation1",advice 1 (pack 1 (summary G B 1)))]

end PrecedentLean.Bundle

def main : IO Unit := do
  for n in [1,2,3,4] do
    if h : PrecedentLean.Chains.valid n then
      IO.println (PrecedentLean.Bundle.exportData n h).compress
    else throw (IO.userError "invalid input")
