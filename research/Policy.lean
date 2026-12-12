import PrecedentLean.ContinuationChecks
import PrecedentLean.StructuralDichotomies

/-! A public two-round policy with one filing per decision. Run from the
SeldenLean root with lake env lean research/Policy.lean. -/
namespace PrecedentLean.CloudPolicy
open CapturePolicy EpistemicGames PrecedentGames
open EpistemicGames.Capture

theorem checked_win {α ι : Type} [DecidableEq α] {k n : Nat}
    {P : List (Filing α)} {q : Scenario α} {s : Side} {W : List ι}
    {D : ι → CaseBase α} {a : Advice α n}
    (live : W ≠ []) (accepted : check k P q s true n W D a = true) :
    W ≠ [] ∧ UniformWinsWithin k n (· ∈ W) D P q s :=
  ⟨live, (search_exact ..).mp (check_sound _ _ _ _ _ _ _ _ _ accepted)⟩

def worlds := [false, true]
def filings := probe :: pool
def live (r : Case Nat) := survivors 1 worlds docket probe r
def after (r : Case Nat) (w : Bool) := r :: docket w

-- Select the second filing from the observed ruling alone.
def continuation (r : Case Nat) : Advice Nat 1 :=
  ((tree 1 pool 1 (live r) (after r)).filter fun row =>
    check 1 pool target .plaintiff true 1 (live r) (after r) [row]).take 1

def branches := (reachable 1 worlds docket probe).map fun r => (r, continuation r)
def policy : Advice Nat 2 := [(probe, branches)]
def accepts (a : Advice Nat 2) :=
  check 1 filings target .plaintiff true 2 worlds docket a

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem accepted : accepts policy = true := by decide
theorem missing_reply : accepts [(probe, branches.drop 1)] = false := by decide
theorem two_round_win :
    UniformWinsWithin 1 2 (· ∈ worlds) docket filings target .plaintiff :=
  (checked_win (W := worlds) (D := docket) (P := filings) (k := 1) (n := 2)
    (q := target) (s := .plaintiff) (a := policy) (by decide) accepted).2

#check EpistemicGames.epistemic_horizon_penalty
#check StructuralDichotomies.Probe.identifying_loses
#check StructuralDichotomies.Probe.domino_two_rounds
#print axioms checked_win
#print axioms two_round_win
#print axioms missing_reply

def describe (r : Case Nat) : String :=
  let side := if r.outcome == .plaintiff then "P" else "D"
  s!"{side}{r.ratio.map Factor.id}"

def trace : IO Unit := do
  unless accepts policy && !(accepts [(probe, branches.drop 1)]) do
    throw <| IO.userError "unexpected certificate result"
  IO.println "width 1 | worlds [false,true] | first filing Capture.probe"
  for (r, child) in branches do
    for (f, replies) in child do
      IO.println s!"observed {describe r} -> live {live r}, append ruling, file Capture.pool[{pool.idxOf f}]"
      for (t, _) in replies do
        let W := survivors 1 (live r) (after r) f t
        let D := fun i => t :: after r i
        IO.println s!"  observed {describe t} -> live {W}, docket sizes {W.map fun w => (D w).length}, target {terminal W D target .plaintiff}"
  IO.println "accepted | missing reply rejected"
end PrecedentLean.CloudPolicy

#eval PrecedentLean.CloudPolicy.trace
