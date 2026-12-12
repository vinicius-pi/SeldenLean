import research.II.Chains
/-! Exploratory ablation. Both engines have the identical profile accelerator.
One executes supplied advice directly. The other compiles the two full languages
and runs each complete batch of supplied advice once per distinct paired code. -/
namespace PrecedentLean.Ablation
open CapturePolicy Chains Language SharedRepair RepairIndex PrecedentGames

def evaluate (G : Game Nat) (U : Layer) (sign : Bool) :
    (h : Nat) → Profile → Advice Nat h → Bool
  | 0, B, _ => B.all Prod.fst == sign
  | h+1, B, a =>
    let test (act : Action × Nat) :=
      let ((f,rs),i) := act
      let good := admissible f && B.all (fun row => !(row.2[i]?.getD []).isEmpty)
      let branch (r : Case Nat) :=
        if B.any (has · i r) then
          listed a f r (evaluate G U sign h (advance G B i r))
        else sign
      if sign then good && rs.all branch else !good || rs.any branch
    if sign then B.all Prod.fst || U.zipIdx.any test
    else !(B.all Prod.fst) && U.zipIdx.all test

-- The first pair is intact. Each subsequent mask deletes a nonempty
-- subset of the first few winning replies on BOTH probe continuations.
abbrev Pair := Advice Nat 2 × Advice Nat 1

def variants (a : Advice Nat 2) (b : Advice Nat 1) (m : Nat) : List Pair :=
  (List.range m).map fun mask =>
    let vary (s : Advice Nat 1) : Advice Nat 1 :=
      s.map fun row => (row.1,(row.2.zipIdx.filter (fun z => !mask.testBit z.2)).map Prod.fst)
    (a.map (fun row => (row.1,row.2.map (fun c => (c.1,vary c.2)))), if mask == 0 then b else [])

abbrev Results := List (Bool × Bool)
abbrev Report := List (List Nat × Nat × Results)

@[noinline] def measure (F : Family) (G : Game Nat) (inputs : List (List Nat))
    (advice : List Pair) (compress : Bool) : Report := Id.run do
  let index := table F G
  let U := layer G
  let mut out := []
  let mut cached : List ((Code × Code) × Results) := []
  for e in inputs do
    let B := query index e
    let mut result := []
    if compress then
      let K := (encode G U 2 B,encode G U 1 B)
      match cached.lookup K with
      | some v => result := v
      | none =>
        result := advice.map fun (a,b) => (readCode true 2 K.1 a,readCode false 1 K.2 b)
        cached := (K,result)::cached
    else
      result := advice.map fun (a,b) => (evaluate G U true 2 B a, evaluate G U false 1 B b)
    out := (e,e.length,result)::out
  return out.reverse

def compare (n : Nat) (h : valid n = true) : IO Unit := do
  let G := cfg n
  let F := family n h
  let base := reference F G []
  let a := pack 2 (summary G base 2)
  let b := pack 1 (summary G base 1)
  let es := edits n
  for m in [1, 2^min (2*n+1) 4] do
    let tests := variants a b m
    let answers := (List.range m).map fun i => (i == 0,i == 0)
    let expected := es.map fun e => (e,e.length,answers)
    for cycle in [:5] do
      for j in [:2] do
        let compressed := (cycle+j)%2 == 1
        let t ← IO.monoNanosNow
        let result := measure F G es tests compressed
        let finish ← IO.monoNanosNow
        demand (expected == result) "profile ablation failed"
        IO.println s!"ablation,{2*n},{cycle},{compressed},{es.length},{m},{finish-t}"
end PrecedentLean.Ablation

def main : IO Unit := do
  for n in [1,2,3,4] do
    if h : PrecedentLean.Chains.valid n then PrecedentLean.Ablation.compare n h
    else throw (IO.userError "invalid input")
