import research.Policy
import research.RepairIndex

namespace PrecedentLean.Trial
open EpistemicGames SharedRepair RepairIndex CapturePolicy EpistemicGames.Capture

def base (w : Nat) := docket (w != 0)
def extra (w : Nat) := (base w)[2]'(by unfold base; cases (w != 0) <;> decide)
def atKey (w a : Nat) := (base w)[a]?.getD (extra w)

theorem member (w a : Nat) : atKey w a ∈ base w := by
  unfold atKey
  cases h : (base w)[a]? with
  | none => exact List.getElem_mem _
  | some c => exact List.mem_of_getElem? h

def family (n : Nat) : Family where
  worlds := [0,1]
  inhabited := by decide
  keys := List.range (12+n)
  distinct := FiniteCapacity.distinct_range _
  record := atKey
  consistent w _ := by
    have ok : Consistent (base w) := by rw [Consistent,inconsistent_iff_pairwise_conflict]; unfold base; cases (w != 0) <;> decide
    intro bad
    obtain ⟨r,hr,t,ht,clash⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ht
    exact ok ((inconsistent_iff_pairwise_conflict _).mpr ⟨_,member w a,_,member w b,clash⟩)

def table (F : Family) := compile F 1 CloudPolicy.filings target .plaintiff
def direct (F : Family) (D : List Nat) :=
  check 1 CloudPolicy.filings target .plaintiff true 2 F.worlds (edited F D) CloudPolicy.policy

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem concrete :
    Eligible (family 2) .plaintiff [12,13] ∧
    UniformWinsWithin 1 2 (· ∈ (family 2).worlds) (edited (family 2) [12,13])
      CloudPolicy.filings target .plaintiff := by
  have ok : direct (family 2) [] = true := by decide
  have eq : query (table (family 2)) [] = query (table (family 2)) [12,13] := by decide
  refine ⟨?_, (reuse (F := family 2) (n := 2) CloudPolicy.policy eq ok).2⟩
  unfold Eligible
  decide

#print axioms concrete

def eligible (F : Family) (D : List Nat) :=
  decide D.Nodup && D.length ≤ 2 && D.all fun a =>
    F.keys.contains a && F.worlds.all fun w => (F.record w a).outcome == .defendant

theorem eligible_exact (F : Family) (D : List Nat) :
    eligible F D = true ↔ D.Nodup ∧ D.length ≤ 2 ∧ Eligible F .plaintiff D := by
  simp [eligible, Eligible, Side.flip, and_assoc]

#print axioms eligible_exact

def edits (F : Family) :=
  let keys := F.keys.filter fun a => eligible F [a]
  [[]] ++ keys.map (fun a => [a]) ++
    keys.flatMap fun a => (keys.filter (a < ·)).map fun b => [a,b]

def reference (F : Family) (D : List Nat) :=
  F.worlds.map fun w =>
    let B := retained F w D
    (decide (ParaForced B target .plaintiff), CloudPolicy.filings.map (BoundedSearch.replies 1 B))

abbrev Output := List (List Nat × Nat × Bool)
abbrev Signature := List (Bool × List (List (Case Nat)))

structure Cache where
  index : Table := []
  exactEdits : List (List Nat × Bool) := []
  profiles : List (Signature × Bool) := []

-- Internal only. Each measurement scope closes over one immutable family,
-- goal, pool, certificate and horizon. No cross-context cache import.
private def batch (mode : String) (F : Family) (ds : List (List Nat)) (old : Cache) :
    IO (Cache × Output × Nat) := do
  let mut cache := if mode == "invalidate" then {} else old
  let mut answers := []
  let mut misses := 0
  if (mode == "indexed" || mode == "invalidate") && cache.index.isEmpty then
    cache := {cache with index := table F}
  for d in ds do
    unless eligible F d do throw <| IO.userError "invalid shared edit"
    let sig := if cache.index.isEmpty then [] else query cache.index d
    let hit := if mode == "direct" then none else if mode == "exact" then
      cache.exactEdits.lookup d else cache.profiles.lookup sig
    let value ← match hit with
      | some result => pure result
      | none => do
        misses := misses + 1
        let result := direct F d
        if mode == "exact" then
          cache := {cache with exactEdits := (d,result) :: cache.exactEdits}
        else if !cache.index.isEmpty then
          cache := {cache with profiles := (sig,result) :: cache.profiles}
        pure result
    answers := (d,d.length,value) :: answers
  return (cache, answers.reverse, misses)

def exercise (n : Nat) : IO Unit := do
  let F := family n
  let ds := edits F
  let t := table F
  if eligible F [12,12] || eligible F [n+12] || eligible F [0] then
    throw <| IO.userError "bad eligibility"
  for d in ds do
    unless query t d == reference F d do
      throw <| IO.userError s!"profile disagreement: {n} {d}"
  let expected := ds.map fun d => (d, d.length, direct F d)
  IO.println s!"size={n} edits={ds.length} accepted={(expected.filter fun x => x.2.2).length}"
  for (d,c,v) in expected do
    IO.println s!"result {n} {d} {c} {v}"
  let modes := #["direct","exact","indexed","invalidate"]
  for rep in [:5] do
    for j in [:4] do
      let mode := modes[(rep+j)%4]!
      let mut cache : Cache := {}
      for phase in [:2] do
        let start ← IO.monoNanosNow
        let (next,out,misses) ← batch mode F ds cache
        let elapsed := (← IO.monoNanosNow) - start
        unless out == expected do throw <| IO.userError s!"disagreement: {mode} {n} {rep}"
        IO.println s!"time {n} {rep} {mode} {phase} {misses} {elapsed}"
        cache := next

end PrecedentLean.Trial

def main (args : List String) : IO Unit := do
  if args == ["--development"] then PrecedentLean.Trial.exercise 2
  else if args.isEmpty then
    for n in [2,8,24] do PrecedentLean.Trial.exercise n
  else throw <| IO.userError "expected --development or no arguments"
