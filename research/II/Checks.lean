import research.II.Chains
import research.II.Power

namespace PrecedentLean.Checks
open CapturePolicy Chains Language Fixtures PrecedentGames SharedRepair

def controls : IO Unit := do
  for b in [false,true] do
    let G := game b
    demand ((separate G A B 1).isNone) "false separator"
    let U := allTree G A 1
    for t in [[], U, U ++ U, U.reverse, U.map (fun (f,cs) => (f,cs.reverse ++ cs)),
        [(EpistemicGames.Capture.probe,[(lock,())])]] do
      for v in [false,true] do
        demand (run G A v 1 t == run G B v 1 t) "junk disagreement"
  let G := game true
  let some (v,t) := separate G A C 1 | throw (IO.userError "missing separator")
  let l := run G A v 1 t
  let r := run G C v 1 t
  demand (l != r && v) "bad separator"
  IO.println s!"same winner, separated: sign={v} left={l} right={r}"
  for row in t do
    IO.println s!"filing={repr row.1.scenario}, columns={row.2.map fun c => CloudPolicy.describe c.1}"
  let wrong := start repair []
  let fixed := start repair [0]
  let policy : Game Nat := ⟨1,CloudPolicy.filings, EpistemicGames.Capture.target,.plaintiff⟩
  demand (!(run policy wrong true 2 CloudPolicy.policy) &&
    run policy fixed true 2 CloudPolicy.policy) "stale public repair"
  let f := UniformDeletion.filing 2
  let G2 : Game Nat := ⟨2,[f],f.scenario,.defendant⟩
  let mut samples := []
  let mut nonunit := false
  for swap in [false,true] do
    let F := alignment swap
    for e in [[],[0],[1],[0,1]] do
      let X := start F e
      let B := reference F G2 e
      demand (B == RepairIndex.query (table F G2) e) "width two menu"
      let K := summary G2 B 1
      nonunit := nonunit || (obs G2 X f).any (fun z => z.ratio.length == 2)
      samples := (X,K)::samples
  demand nonunit "width control was unary"
  let mut sep := 0
  let mut total := 0
  for (X,k) in samples do
    for (Y,j) in samples do
      let w := separate G2 X Y 1
      demand (w.isNone == (k == j)) "width two comparator"
      if let some (sign,a) := w then
        demand (run G2 X sign 1 a != run G2 Y sign 1 a) "width two witness"
        sep := sep+1
      total := total+1
  demand (sep > 0 && sep < total) "width two needs both agreements and disagreements"
  IO.println s!"width two, {total} ordered comparisons, {sep} separators replayed"
  let empty : Game Nat := { G with P := [] }
  demand (run empty A false 2 [] && !run empty A true 2 []) "deadlock"
  IO.println "duplicates, malformed advice, stale repair and deadlock passed"

-- Independently realize Rust bit rows by finding actual Lean dockets.
def factors : List (Factor Nat) := [p 0,p 1,d 0,d 1]
def fs : List (Filing Nat) := [5,6,7,9,10,11,13,14,15].map fun (k : Nat) =>
  ⟨"", (factors.zipIdx.filter (fun z => k.testBit z.2)).map Prod.fst⟩
def cases24 := fs.flatMap (BoundedSearch.replies 1 [])
def allBooks := [[]] ++ cases24.map (fun c => [c]) ++
  cases24.flatMap fun c => (cases24.filter fun b => c != b && !decide (PairwiseConflict c b)).map
    fun b => [c,b]

def grid (side pool : Nat) : Game Nat :=
  ⟨1,(fs.zipIdx.filter (fun z => pool.testBit z.2)).map Prod.fst,[p 0,d 0],
    if side == 0 then .plaintiff else .defendant⟩

def profiles (G : Game Nat) := Id.run do
  let mut reps : List (Nat × CaseBase Nat × Bool × List (List (Case Nat))) := []
  for D in allBooks do
    let goal := decide (ParaForced D G.q G.s)
    let rs := G.P.map (BoundedSearch.replies 1 D)
    let mask := rs.flatten.foldl (fun a r => a + 2^(cases24.idxOf r)) (if goal then 2^24 else 0)
    if (reps.lookup mask).isNone then reps := (mask,D,goal,rs)::reps
  return reps

def replay (path : String) : IO Unit := do
  demand (cases24.length == 24 && allBooks.length == 449) "input grammar"
  let rows := (← IO.FS.lines path)
  let mut last := (2,0)
  let mut level := 4
  let mut G := grid 0 0
  let mut reps := []
  let mut seen : List (Code × Nat) := []
  let mut rejected := 0
  for line in rows do
    let [side,target,pool,h,x,y,_,label] := (line.splitOn " ").filterMap String.toNat?
      | throw (IO.userError "bad row")
    demand (target == 5) "unexpected trace target"
    if last != (side,pool) then
      G := grid side pool
      last := (side,pool)
      reps := profiles G
      seen := []
    if level != h then
      level := h
      seen := []
    let some (a,u) := reps.lookup x | throw (IO.userError "unrealizable left")
    let some (b,v) := reps.lookup y | throw (IO.userError "unrealizable right")
    let X : Position Nat Bool := ⟨[false,true],fun w => if w then b else a⟩
    let K := summary G [u,v] h
    let key := (seen.lookup K).getD (2*seen.length + (!won K).toNat)
    demand (key == label) s!"label mismatch {line}"
    if (seen.lookup K).isNone then seen := (K,key)::seen
    let t := pack h K
    demand (run G X (won K) h t && !(run G X (!won K) h t)) s!"raw verdict mismatch {line}"
    -- The deck and the raw checker must agree on a missing root row.
    if let m+1 := h then
      let damaged : Advice Nat (m+1) := (pack (m+1) K).drop 1
      for sign in [false,true] do
        let ok := run G X sign (m+1) damaged
        demand (ok == readCode sign (m+1) K damaged) s!"mutation mismatch {line}"
        if sign == won K && !ok then rejected := rejected+1
  demand (rows.size == 23544) "incomplete slice"
  IO.println s!"{rows.size} Lean representative pairs matched Rust labels, {rejected} missing rows rejected on original polarity"
end PrecedentLean.Checks

def main (args : List String) : IO Unit := do
  PrecedentLean.Checks.controls
  if let file::_ := args then PrecedentLean.Checks.replay file
