import Selden.Examples

open Selden

private def table {W A F : Type} [DecidableEq F] [DecidableEq A] (title : String)
    (H : Record W A F) (X : Facts F) (most : Nat) : IO Unit := do
  IO.println s!"{title}\n\n  set aside   citations"
  for d in List.range (most + 1) do
    let price := (H.price X .plaintiff d).elim "impossible" toString
    IO.println s!"  {d}           {price}"
  IO.println ""

def main : IO Unit := do
  table "Notice and receipt: one old case, two readings" Notice.record Notice.dispute 1
  table "Five old cases, two readings" FiveCases.record (dispute FiveCases.letters) 2
