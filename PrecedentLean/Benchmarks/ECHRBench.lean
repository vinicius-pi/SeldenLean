import PrecedentLean.Benchmarks.TypeCWitness
import PrecedentLean.Core
import PrecedentLean.ReasonModel
import PrecedentLean.FastBitBase
import PrecedentLean.Paraconsistent
import PrecedentLean.Dimensions
import PrecedentLean.Intermediate
import PrecedentLean.DHRM
import PrecedentLean.Benchmarks.ECHRData

namespace PrecedentLean.Benchmarks.ECHRBench

open PrecedentLean
open PrecedentLean.Dimensions
open PrecedentLean.FastBitBase
open PrecedentLean.DHRM
open PrecedentLean.Benchmarks.ECHRData

local instance : Inhabited BitCase := ⟨⟨0, 0, 0, .plaintiff⟩⟩

/-! ### 1. Sealed Kernel-Audited Theorems (W4SealCheck) -/

/--
  Sealed Theorem 1 (`echr_slice32_fast_refines_spec`):
  Invokes `consistent_of_fastIsConsistent` from `FastBitBase.lean` to certify
  that the 32-case ECHR Art. 6 slice is kernel-consistent (`Consistent echrSlice32`).
-/
theorem echr_slice32_fast_refines_spec : Consistent echrSlice32 :=
  consistent_of_fastIsConsistent echrSlice32 (by decide)

/-! ### 2. ECHR Benchmark Metrics & Landmark Detection -/

structure ECHRCaseMetric where
  caseId         : String
  actual         : Side
  flatForced     : Option Side
  binaryHForced  : Option Side
  dhrmForced     : Option Side
  paraForced     : Option Side
  isTypeB        : Bool
  isTypeC        : Bool
  typeCDissolved : Bool
  deriving Repr

private def sideToStr : Side → String
  | .plaintiff => "plaintiff"
  | .defendant => "defendant"

private def optSideToStr : Option Side → String
  | some s => sideToStr s
  | none   => "open"

private def bitSupportsCase (c : BitCase) (X : BitScenario) (s : Side) : Bool :=
  (c.ratioMask != 0) &&
  (c.outcome == s) &&
  maskSub c.ratioMask (X.maskFor s) &&
  maskSub (X.maskFor s.flip) (c.factsFor s.flip)

private def bitForcedOpt (arr : Array BitCase) (skipIdx : Nat) (X : BitScenario) : Option Side := Id.run do
  let mut fp := false
  let mut fd := false
  for j in [:arr.size] do
    if j != skipIdx then
      let c := arr[j]!
      if !fp && bitSupportsCase c X .plaintiff then fp := true
      if !fd && bitSupportsCase c X .defendant then fd := true
  if fp && !fd then some .plaintiff
  else if fd && !fp then some .defendant
  else none

/--
  Returns `true` iff removing `Γ[idx]` changes forcing on at least one other case in `Γ`
  (i.e. `Γ[idx]` is the sole supporting precedent for some peer case's outcome).
-/
def isLandmarkBit (Γ : List BitCase) (idx : Nat) : Bool := Id.run do
  let arr := Γ.toArray
  if h : idx < arr.size then
    let target := arr[idx]
    for j in [:arr.size] do
      if j != idx then
        let cj := arr[j]!
        let Xj : BitScenario := { pMask := cj.pMask, dMask := cj.dMask }
        if bitSupportsCase target Xj target.outcome then
          let mut otherSupports := false
          for k in [:arr.size] do
            if k != j && k != idx then
              if bitSupportsCase arr[k]! Xj target.outcome then
                otherSupports := true
                break
          if !otherSupports then
            return true
    return false
  else
    return false

/-! ### 3. Latency Benchmark Mode (`bench_w4 latency <N> <reps>`) -/

@[noinline] private def benchFast (xs : List BitCase) (r : Nat) : Bool :=
  fastIsConsistent (if r == 9999999 then [] else xs)

@[noinline] private def benchList (xs : List (Case ECHRFactorId)) (r : Nat) : Bool :=
  isConsistent (if r == 9999999 then [] else xs)

def runLatencyMode (n reps : Nat) : IO Unit := do
  let bitSlice := (echrBitCases.take n).filter fun c => c.ratioMask != 0
  let listSlice := echrActivePrefix n
  let mut checksum : Nat := 0
  for r in [:reps] do
    let t0 ← IO.monoNanosNow
    let bFast ← IO.lazyPure fun () => benchFast bitSlice r
    let t1 ← IO.monoNanosNow
    let bList ← IO.lazyPure fun () => benchList listSlice r
    let t2 ← IO.monoNanosNow
    if bFast then checksum := checksum + 1
    if bList then checksum := checksum + 2
    let fastNs := t1 - t0
    let listNs := t2 - t1
    IO.println s!"LATENCY|fast_ns={fastNs}|list_ns={listNs}"
  if checksum == 999999999 then
    IO.println s!"CHECKSUM|{checksum}"

/-! ### 4. ECHR 695-Case LOO Evaluation Mode (`bench_w4 echr`) -/

private def signInt (v : Int) : Int :=
  if v > 0 then 1 else if v < 0 then -1 else 0

private def binHDominates (s : Side) (g1 g2 : Array Int) : Bool :=
  let b12 := signInt (g1.getD 12 0)
  let b13 := signInt (g1.getD 13 0)
  let b14 := signInt (g1.getD 14 0)
  let x12 := signInt (g2.getD 12 0)
  let x13 := signInt (g2.getD 13 0)
  let x14 := signInt (g2.getD 14 0)
  match s with
  | .plaintiff => (b12 <= x12) && (b13 <= x13) && (b14 <= x14)
  | .defendant => (x12 <= b12) && (x13 <= b13) && (x14 <= b14)

private def dhrmDominates (s : Side) (g1 g2 : Array Int) : Bool :=
  let b12 := g1.getD 12 0
  let b13 := g1.getD 13 0
  let b14 := g1.getD 14 0
  let x12 := g2.getD 12 0
  let x13 := g2.getD 13 0
  let x14 := g2.getD 14 0
  match s with
  | .plaintiff => (b12 <= x12) && (b13 <= x13) && (b14 <= x14)
  | .defendant => (x12 <= b12) && (x13 <= b13) && (x14 <= b14)

private def eligibleAfterHoldout (degree : Nat) (candidate held : BitCase) : Bool :=
  degree == 0 || (degree == 1 && held.ratioMask != 0 && bitPairwiseConflict candidate held)

def runECHRMode : IO Unit := do
  let bitArr := echrBitCases.toArray
  let n := bitArr.size
  -- Count incident conflicts so each fold can remove the held-out edge.
  let mut conflictDegree : Array Nat := Array.replicate n 0
  let mut conflictPairs : Nat := 0
  for i in [:n] do
    let ci := bitArr[i]!
    for j in [i + 1 : n] do
      let cj := bitArr[j]!
      if ci.ratioMask != 0 && cj.ratioMask != 0 && bitPairwiseConflict ci cj then
        conflictPairs := conflictPairs + 1
        conflictDegree := conflictDegree.set! i (conflictDegree[i]! + 1)
        conflictDegree := conflictDegree.set! j (conflictDegree[j]! + 1)

  -- Precompute landmarks in O(n^2)
  let mut landmarkFlags : Array Bool := Array.replicate n false
  for j in [:n] do
    let cj := bitArr[j]!
    let Xj : BitScenario := { pMask := cj.pMask, dMask := cj.dMask }
    let mut pSupCount : Nat := 0
    let mut pSupIdx : Nat := 0
    let mut dSupCount : Nat := 0
    let mut dSupIdx : Nat := 0
    for k in [:n] do
      if k != j then
        let ck := bitArr[k]!
        if bitSupportsCase ck Xj .plaintiff then
          pSupCount := pSupCount + 1
          pSupIdx := k
        if bitSupportsCase ck Xj .defendant then
          dSupCount := dSupCount + 1
          dSupIdx := k
    if pSupCount == 1 then landmarkFlags := landmarkFlags.set! pSupIdx true
    if dSupCount == 1 then landmarkFlags := landmarkFlags.set! dSupIdx true

  let mut landmarks : Nat := 0
  for i in [:n] do
    if landmarkFlags[i]! then landmarks := landmarks + 1

  -- Leave-one-out evaluation across all 695 cases
  for i in [:n] do
    let ci := bitArr[i]!
    let cid := echrCaseIds.getD i s!"case_{i}"
    let Xi : BitScenario := { pMask := ci.pMask, dMask := ci.dMask }
    let fPred := bitForcedOpt bitArr i Xi

    -- Paraconsistent LOO: only unconflicted precedents
    let mut pp := false
    let mut pd := false
    for j in [:n] do
      if j != i && eligibleAfterHoldout (conflictDegree[j]!) (bitArr[j]!) ci then
        let cj := bitArr[j]!
        if !pp && bitSupportsCase cj Xi .plaintiff then pp := true
        if !pd && bitSupportsCase cj Xi .defendant then pd := true
    let paraPred : Option Side :=
      if pp && !pd then some .plaintiff
      else if pd && !pp then some .defendant
      else none

    -- Binary H and Graded DHRM LOO over the 3 intermediate grades
    let gi := (echrDHRMGrades.getD i ("", .defendant, #[])).2.2
    let mut hp := false
    let mut hd := false
    let mut dp := false
    let mut dd := false
    for j in [:n] do
      if j != i && (bitArr[j]!).ratioMask != 0 then
        let (_, oj, gj) := echrDHRMGrades.getD j ("", .defendant, #[])
        match oj with
        | .plaintiff =>
          if !hp && binHDominates .plaintiff gj gi then hp := true
          if !dp && dhrmDominates .plaintiff gj gi then dp := true
        | .defendant =>
          if !hd && binHDominates .defendant gj gi then hd := true
          if !dd && dhrmDominates .defendant gj gi then dd := true
    let hPred : Option Side :=
      if hp && !hd then some .plaintiff
      else if hd && !hp then some .defendant
      else none
    let dhrmPred : Option Side :=
      if dp && !dd then some .plaintiff
      else if dd && !dp then some .defendant
      else none

    let isTypeB := fPred.isSome && hPred.isNone
    let isTypeC := fPred.isNone && hPred.isSome
    let typeCDissolved := isTypeC && dhrmPred.isNone

    IO.println s!"ECHR_ROW|case_id={cid}|actual={sideToStr ci.outcome}|f_pred={optSideToStr fPred}|h_pred={optSideToStr hPred}|dhrm_pred={optSideToStr dhrmPred}|para_pred={optSideToStr paraPred}|type_b={isTypeB}|type_c={isTypeC}|type_c_dissolved={typeCDissolved}"

  let consistent := conflictPairs == 0
  IO.println s!"ECHR_SUMMARY|consistent={consistent}|conflict_pairs={conflictPairs}|landmarks={landmarks}"

/-! ### 5. Untrusted-Input Projection Screen Mode (`bench_w4 echr-real <cases_file> <masks_file>`) -/

private structure RealBitCase where
  caseId    : String
  outcome   : Side
  pMask     : UInt64
  dMask     : UInt64
  ratioMask : UInt64
  deriving Repr

local instance : Inhabited RealBitCase := ⟨⟨"", .plaintiff, 0, 0, 0⟩⟩

private def uint64MaxNat : Nat := 18446744073709551615

private def isAsciiDigits (s : String) : Bool :=
  !s.isEmpty && s.toList.all fun c => '0' ≤ c && c ≤ '9'

private def trimSpaces (s : String) : String :=
  let cs := ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse
  cs.foldl (fun acc c => acc.push c) ""

private def parseStrictUInt64 (s : String) (maxBits? : Option Nat) : Except String UInt64 := do
  if !isAsciiDigits s then
    throw s!"malformed unsigned integer: '{s}'"
  match s.toNat? with
  | none => throw s!"malformed unsigned integer: '{s}'"
  | some n =>
    if n > uint64MaxNat then
      throw s!"bit overflow (>= 64): '{s}'"
    match maxBits? with
    | some k =>
      if k < 64 && n >= (1 <<< k) then
        throw s!"bit overflow (>= num_factors={k}): '{s}'"
      pure (UInt64.ofNat n)
    | none => pure (UInt64.ofNat n)

private def parseNumFactorsLine (s : String) : Except String (Option Nat) := do
  let rest := s.toList.dropWhile Char.isWhitespace
  match rest with
  | '#' :: afterHash =>
    let body := afterHash.dropWhile Char.isWhitespace
    let pfx := "num_factors=".toList
    if body.take pfx.length == pfx then
      let kStr := ((body.drop pfx.length).foldl (fun acc c => acc.push c) "")
      let kTrim := trimSpaces kStr
      if !isAsciiDigits kTrim then
        throw s!"malformed num_factors header: '{s}'"
      match kTrim.toNat? with
      | some k =>
        if k == 0 || k > 64 then
          throw s!"num_factors out of range (1..64): {k}"
        pure (some k)
      | none =>
        throw s!"malformed num_factors header: '{s}'"
    else
      pure none
  | _ => pure none

private def parseCasesText (contents : String) : Except String (Array RealBitCase × Option Nat) := do
  let lines := (contents.replace "\r\n" "\n").splitOn "\n"
  if lines.any (fun l => l.contains '\r') then throw "embedded CR"
  let mut numFactors? : Option Nat := none
  let mut seenCases := false
  let mut cases : Array RealBitCase := #[]
  for rawLine in lines do
    let line := rawLine.replace "\r" ""
    let trimmed := trimSpaces line
    if trimmed.isEmpty then
      continue
    if trimmed.startsWith "#" then
      match (← parseNumFactorsLine trimmed) with
      | some k =>
        if seenCases then
          throw "num_factors header must appear before case rows"
        if numFactors?.isSome then
          throw "duplicate num_factors header"
        numFactors? := some k
      | none => pure ()
      continue
    seenCases := true
    let cols := line.splitOn "|"
    if cols.length != 6 then
      throw s!"wrong column count ({cols.length}, expected 6): '{line}'"
    let caseId := cols[0]!
    let outStr := cols[1]!
    let pStr := cols[2]!
    let dStr := cols[3]!
    let rStr := cols[4]!
    let actStr := cols[5]!
    if (trimSpaces caseId).isEmpty then
      throw s!"empty case_id in line: '{line}'"
    let outcome ← match outStr with
      | "plaintiff" => pure Side.plaintiff
      | "defendant" => pure Side.defendant
      | _ => throw s!"invalid outcome '{outStr}' in case '{caseId}'"
    let pMask ← parseStrictUInt64 pStr numFactors?
    let dMask ← parseStrictUInt64 dStr numFactors?
    let ratioMask ← parseStrictUInt64 rStr numFactors?
    let active ← match actStr with
      | "1" | "true" => pure true
      | "0" | "false" => pure false
      | _ => throw s!"invalid active flag '{actStr}' in case '{caseId}'"
    if (pMask &&& dMask) != 0 then
      throw s!"overlapping pMask and dMask in case '{caseId}'"
    let winMask := match outcome with
      | .plaintiff => pMask
      | .defendant => dMask
    if (ratioMask &&& ~~~winMask) != 0 then
      throw s!"ratioMask outside winning facts in case '{caseId}'"
    if active != (ratioMask != 0) then
      throw s!"inconsistent active flag in case '{caseId}'"
    cases := cases.push {
      caseId := caseId
      outcome := outcome
      pMask := pMask
      dMask := dMask
      ratioMask := ratioMask
    }
  let sortedIds := (cases.map (·.caseId)).qsort (· < ·)
  if sortedIds.size > 1 then
    for idx in [:sortedIds.size - 1] do
      if sortedIds[idx]! == sortedIds[idx + 1]! then
        throw s!"duplicate case_id: '{sortedIds[idx]!}'"
  if cases.isEmpty then throw "no case records"
  pure (cases, numFactors?)

private def parseMasksText (contents : String) (width : Option Nat) : Except String (Array UInt64) := do
  let lines := (contents.replace "\r\n" "\n").splitOn "\n"
  if lines.any (fun l => l.contains '\r') then throw "embedded CR"
  let mut masks : Array UInt64 := #[]
  for rawLine in lines do
    let line := trimSpaces (rawLine.replace "\r" "")
    if line.isEmpty then
      continue
    let m ← parseStrictUInt64 line width
    masks := masks.push m
  if masks.isEmpty then throw "no masks"
  pure masks

private def evalRealMask (cases : Array RealBitCase) (mask : UInt64) : IO Unit := do
  let keep : UInt64 := ~~~mask
  let n := cases.size
  let mut proj : Array BitCase := Array.mkEmpty n
  let mut activeFlags : Array Bool := Array.mkEmpty n
  let mut activeP : Array Nat := #[]
  let mut activeD : Array Nat := #[]
  let mut activeCount : Nat := 0
  for i in [:n] do
    let c := cases[i]!
    let pm := c.pMask &&& keep
    let dm := c.dMask &&& keep
    let rm := c.ratioMask &&& keep
    let act := rm != 0
    if act then
      activeCount := activeCount + 1
      match c.outcome with
      | .plaintiff => activeP := activeP.push i
      | .defendant => activeD := activeD.push i
    activeFlags := activeFlags.push act
    proj := proj.push { pMask := pm, dMask := dm, ratioMask := rm, outcome := c.outcome }

  let mut conflictDegree : Array Nat := Array.replicate n 0
  let mut conflictPairs : Nat := 0
  for i in activeP do
    let ci := proj[i]!
    for j in activeD do
      let cj := proj[j]!
      if bitPairwiseConflict ci cj then
        conflictPairs := conflictPairs + 1
        conflictDegree := conflictDegree.set! i (conflictDegree[i]! + 1)
        conflictDegree := conflictDegree.set! j (conflictDegree[j]! + 1)

  let mut landmarks : Nat := 0
  let mut flatForced : Nat := 0
  let mut flatCorrect : Nat := 0
  let mut flatWrong : Nat := 0
  let mut paraForced : Nat := 0
  let mut paraCorrect : Nat := 0
  let mut paraWrong : Nat := 0

  for i in [:n] do
    let ci := proj[i]!
    let actI := activeFlags[i]!
    let Xi : BitScenario := { pMask := ci.pMask, dMask := ci.dMask }
    let mut fp := false
    let mut pp := false
    for j in activeP do
      if j != i then
        let cj := proj[j]!
        if bitSupportsCase cj Xi .plaintiff then
          fp := true
          if (conflictDegree[j]! == 0) ||
             (conflictDegree[j]! == 1 && actI && bitPairwiseConflict cj ci) then
            pp := true
          if fp && pp then break
    let mut fd := false
    let mut pd := false
    for j in activeD do
      if j != i then
        let cj := proj[j]!
        if bitSupportsCase cj Xi .defendant then
          fd := true
          if (conflictDegree[j]! == 0) ||
             (conflictDegree[j]! == 1 && actI && bitPairwiseConflict cj ci) then
            pd := true
          if fd && pd then break

    if actI && !fp && !fd then
      landmarks := landmarks + 1

    if fp && !fd then
      flatForced := flatForced + 1
      if ci.outcome == .plaintiff then flatCorrect := flatCorrect + 1
      else flatWrong := flatWrong + 1
    else if fd && !fp then
      flatForced := flatForced + 1
      if ci.outcome == .defendant then flatCorrect := flatCorrect + 1
      else flatWrong := flatWrong + 1

    if pp && !pd then
      paraForced := paraForced + 1
      if ci.outcome == .plaintiff then paraCorrect := paraCorrect + 1
      else paraWrong := paraWrong + 1
    else if pd && !pp then
      paraForced := paraForced + 1
      if ci.outcome == .defendant then paraCorrect := paraCorrect + 1
      else paraWrong := paraWrong + 1

  let consistent := conflictPairs == 0
  IO.println s!"MASK_RESULT|mask={mask}|active={activeCount}|conflicts={conflictPairs}|consistent={consistent}|landmarks={landmarks}|flat_forced={flatForced}|flat_correct={flatCorrect}|flat_wrong={flatWrong}|para_forced={paraForced}|para_correct={paraCorrect}|para_wrong={paraWrong}"

def runECHRRealMode (casesPath masksPath : String) : IO UInt32 := do
  let casesText ←
    try IO.FS.readFile ⟨casesPath⟩
    catch e =>
      IO.eprintln s!"Failed to read cases file '{casesPath}': {e}"
      return 1
  let masksText ←
    try IO.FS.readFile ⟨masksPath⟩
    catch e =>
      IO.eprintln s!"Failed to read masks file '{masksPath}': {e}"
      return 1
  let (cases, width) ← match parseCasesText casesText with
    | .ok cs => pure cs
    | .error err =>
      IO.eprintln s!"Invalid cases input: {err}"
      return 1
  let masks ← match parseMasksText masksText width with
    | .ok ms => pure ms
    | .error err =>
      IO.eprintln s!"Invalid masks input: {err}"
      return 1
  for m in masks do
    evalRealMask cases m
  return 0

end PrecedentLean.Benchmarks.ECHRBench
