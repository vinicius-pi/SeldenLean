import research.II.Chains

namespace PrecedentLean.Chains
open EpistemicGames EpistemicGames.Capture SharedRepair RepairIndex PrecedentGames
open CapturePolicy Language Fixtures

structure Task where
  F : Family
  G : Game Nat
  inputs : List (List Nat)
  policy : Advice Nat 2
  defense : Advice Nat 1

def task (n : Nat) (h : valid n = true) : Task :=
  let F := family n h
  let G := cfg n
  let B := reference F G []
  ⟨F,G,edits n,pack 2 (summary G B 2),pack 1 (summary G B 1)⟩

abbrev Answer := Bool × Bool
abbrev Output := List (List Nat × Nat × Answer)
abbrev Twin := Code × Code

def direct (T : Task) (e : List Nat) : Answer :=
  let X := start T.F e
  (run T.G X true 2 T.policy,run T.G X false 1 T.defense)

structure Store where
  index : Table := []
  catalog : Layer := []
  byEdit : List (List Nat × Answer) := []
  byProfile : List (Profile × Answer) := []
  byCode : List (Twin × Answer) := []

def setup (T : Task) (mode : Nat) : Store :=
  { index := if mode ≥ 2 then table T.F T.G else []
    catalog := if mode == 3 then layer T.G else [] }

def batch (T : Task) (mode : Nat) (C : Store) : Output × Store × Nat := Id.run do
  let mut cache := C
  let mut out := []
  let mut misses := 0
  for e in T.inputs do
    let mut answer := (false,false)
    if mode == 0 then
      answer := direct T e
      misses := misses+1
    else if mode == 1 then
      match cache.byEdit.lookup e with
      | some v => answer := v
      | none =>
        answer := direct T e
        cache := {cache with byEdit := (e,answer) :: cache.byEdit}
        misses := misses+1
    else
      let B := query C.index e
      if mode == 2 then
        match cache.byProfile.lookup B with
        | some v => answer := v
        | none =>
          answer := direct T e
          cache := {cache with byProfile := (B,answer) :: cache.byProfile}
          misses := misses+1
      else
        let K := (encode T.G C.catalog 2 B, encode T.G C.catalog 1 B)
        match cache.byCode.lookup K with
        | some v => answer := v
        | none =>
          answer := direct T e
          cache := {cache with byCode := (K,answer) :: cache.byCode}
          misses := misses+1
    out := (e,e.length,answer)::out
  return (out.reverse,cache,misses)

@[noinline] def execute (T : Task) (mode : Nat) (C : Option Store) :=
  batch T mode (match C with | none => setup T mode | some s => s)

def bench (n count : Nat) (T : Task) : IO Unit := do
  let expected : Output := T.inputs.map fun e => (e,e.length,true,true)
  for cycle in [:count] do
    for j in [:4] do
      let method := (j+cycle)%4
      let mut C := none
      for phase in ["cold","warm","invalidate"] do
        let t ← IO.monoNanosNow
        let (results,store,misses) := execute T method (if phase == "warm" then C else none)
        let finish ← IO.monoNanosNow
        C := some store
        demand (results == expected) "batch disagreement"
        let want := if method == 0 then expected.length else
            if phase == "warm" then 0 else if method == 3 then 1 else expected.length
        demand (misses == want) "miss count"
        IO.println s!"time,{2*n},{cycle},{method},{phase},{results.length},{misses},{finish-t}"

def inspect (n : Nat) (T : Task) : IO Unit := do
  let F := T.F
  let G := T.G
  let U := layer G
  let index := table F G
  let mut groups := []
  let mut modes := []
  let mut histogram := []
  let mut reduced := []
  let mut clean := []
  for e in T.inputs do
    demand (decide e.Nodup && e.length == n && e.all fun a =>
      F.keys.contains a && F.worlds.all fun w => (F.record w a).outcome == .defendant) "eligibility"
    let B := query index e
    demand (B == reference F G e) "profile drift"
    demand (B.all (fun row => !row.1 && row.2.all (fun rs => !rs.isEmpty))) "deadlock or goal"
    let K := (encode G U 2 B,encode G U 1 B)
    demand (won K.1 && !(won K.2) && readCode true 2 K.1 T.policy &&
      readCode false 1 K.2 T.defense) "shape"
    let X := start F e
    demand (direct T e == (true,true)) "direct replay"
    demand (search G.k G.P G.q G.s 2 X.W X.D &&
      !search G.k G.P G.q G.s 1 X.W X.D) "search mismatch"
    -- Extract the actual probe, then check mutation of the winning follow-up.
    let r := ((B[1]?.getD (false,[])).2.headD []).headD opposing
    let post := advance G B 0 r
    let liveReplies := (post.headD (false,[])).2[1]?.getD []
    for j in [:2*n] do
      demand (liveReplies.any (fun t => t.ratio == [atom j]) == e.contains (12+j)) "ineffective edit"
    let sig := degrees n B
    groups := B :: groups
    modes := K :: modes
    histogram := sig :: histogram
    if B.eraseDups.length == B.length then
      clean := sig :: clean
      reduced := B :: reduced
    IO.println s!"edit,{2*n},{repr e},{repr sig},{B.eraseDups.length}"
  let size := T.inputs.length
  demand (groups.eraseDups.length == size && modes.eraseDups.length == 1) "partition"
  IO.println s!"scale,{2*n},{size},{groups.eraseDups.length},{modes.eraseDups.length},{histogram.eraseDups.length},{reduced.length},{clean.eraseDups.length}"

end PrecedentLean.Chains
open PrecedentLean.Chains

def main (args : List String) : IO Unit := do
  for n in [1,2,3,4] do
    if h : valid n then
      let T := task n h
      if args.contains "audit" then inspect n T
      else bench n (if args.contains "quick" then 1 else 5) T
    else throw (IO.userError "inconsistent or repeated record")
