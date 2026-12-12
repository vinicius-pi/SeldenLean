import research.II.Examples
import research.RepairIndex

namespace PrecedentLean.Chains
open EpistemicGames EpistemicGames.Capture SharedRepair RepairIndex PrecedentGames
open CapturePolicy Language Fixtures

def atom (j : Nat) := p (100+j)
def atoms (n : Nat) := (List.range (2*n)).map atom
def extend (c : Case Nat) (xs : Scenario Nat) : Case Nat :=
  { c with facts := c.facts ++ xs
           ratio_in_facts := fun a h => List.mem_append_left _ (c.ratio_in_facts a h) }

-- Reading 0 is B, reading 1 is A*, readings 2..n+2 are the fixed A_j.
def records (n w : Nat) : CaseBase Nat :=
  let fixed := (List.range (2*n)).filter fun i =>
    if i < n then w-2 ≤ i else i-n < w-2
  let base := docket (w == 0)
  let start := if w < 2 then base else
    base.set 2 (extend (base[2]?.getD opposing) (fixed.map atom))
  start ++ (atoms n).map (pin (d (if w == 1 then 10 else 14)))

def key (n w a : Nat) := (records n w)[a]?.getD opposing
def keys (n : Nat) := List.range (12+2*n)
def labels (n : Nat) := List.range (n+3)
def valid (n : Nat) := (labels n).all fun w =>
  let B := (keys n).map (key n w)
  decide B.Nodup && decide (¬ ∃ a ∈ B, ∃ b ∈ B, PairwiseConflict a b)

def family (n : Nat) (h : valid n = true) : Family where
  worlds := labels n
  inhabited := by simp [labels]
  keys := keys n
  distinct := FiniteCapacity.distinct_range _
  record := key n
  consistent w hw := by
    rw [Consistent, inconsistent_iff_pairwise_conflict]
    have t := List.all_eq_true.mp h w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at t
    exact t.2

def cfg (n : Nat) : Game Nat :=
  ⟨1, probe :: pool.map (fun f => {f with scenario := f.scenario ++ atoms n}),
    target ++ atoms n,.plaintiff⟩
def start (F : Family) (e : List Nat) : Position Nat Nat := ⟨F.worlds, edited F e⟩
def combos : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | m+1, x::xs => ((combos m xs).map (x :: ·)) ++ combos (m+1) xs

def edits (n : Nat) := combos n ((List.range (2*n)).map (12+·))

-- Each cell is one complete menu per filing, in candidate order.
abbrev Profile := List (Bool × List (List (Case Nat)))
abbrev Action := Filing Nat × List (Case Nat)
abbrev Layer := List Action
def layer (G : Game Nat) := G.P.map fun f => (f, (BoundedSearch.replies G.k [] f).eraseDups)

def table (F : Family) (G : Game Nat) := compile F G.k G.P G.q G.s
def reference (F : Family) (G : Game Nat) (e : List Nat) : Profile :=
  F.worlds.map fun w =>
    let B := retained F w e
    (decide (ParaForced B G.q G.s), G.P.map (BoundedSearch.replies G.k B))

def has (row : Bool × List (List (Case Nat))) (i : Nat) (r : Case Nat) :=
  (row.2[i]?.getD []).contains r

def advance (G : Game Nat) (B : Profile) (i : Nat) (r : Case Nat) : Profile :=
  let support := decide (Supports r G.q G.s)
  (B.filter (has · i r)).map fun row =>
    (support || row.1, row.2.map (fun rs => rs.filter fun t => !decide (PairwiseConflict t r)))

-- Canonical order comes from the common pool and complete candidate universe.
-- Compare whole keys. Hash equality alone never authorizes reuse.
inductive Code where
  | node (win : Bool) (rows : List (Filing Nat × List (Case Nat × Code)))
  deriving BEq

def won : Code → Bool | .node v _ => v

def encode (G : Game Nat) (U : Layer) : Nat → Profile → Code
  | 0, B => .node (B.all Prod.fst) []
  | h+1, B => Id.run do
    if B.all Prod.fst then return .node true []
    let mut wins := []
    let mut losses := []
    for ((f,rs),i) in U.zipIdx do
      if admissible f && B.all (fun row => !(row.2[i]?.getD []).isEmpty) then
        let mut branches := []
        let mut bad := []
        for r in rs do
          let C := advance G B i r
          if !C.isEmpty then
            let child := encode G U h C
            if won child then branches := (r,child)::branches
            else bad := (r,child)::bad
        if bad.isEmpty then wins := (f,branches)::wins
        else losses := (f,bad)::losses
    if wins.isEmpty then return .node false losses
    return .node true wins

def pack : (h : Nat) → Code → Advice Nat h
  | 0, _ => ()
  | h+1, .node v rows =>
    (if v then rows.take 1 else rows).map fun (f,rs) =>
      (f,(if v then rs else rs.take 1).map fun (r,t) => (r,pack h t))

def readCode (v : Bool) : (h : Nat) → Code → Advice Nat h → Bool
  | 0, .node sign _, _ => v == sign
  | h+1, .node sign rows, a =>
    let ok (row : Filing Nat × List (Case Nat × Code)) (col : Case Nat × Code) :=
      listed a row.1 col.1 (readCode v h col.2)
    v == sign && (if v then rows.isEmpty || rows.any (fun row => row.2.all (ok row))
      else rows.all (fun row => row.2.any (ok row)))

def summary (G : Game Nat) (B : Profile) (h : Nat) := encode G (layer G) h B

def demand (b : Bool) (s : String) : IO Unit := unless b do throw (IO.userError s)

def degrees (n : Nat) (B : Profile) :=
  ((atoms n).map fun x => ((B.drop 1).filter fun row =>
    (row.2[1]?.getD []).any (fun r => r.ratio == [x])).length).mergeSort

def trace (n : Nat) (B : Profile) : IO Unit := do
  for (row,i) in B.zipIdx do
    IO.println s!"{i}: {row.1}, {row.2.map (·.map CloudPolicy.describe)}"
  IO.println (degrees n B)
end PrecedentLean.Chains
