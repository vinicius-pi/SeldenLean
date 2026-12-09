import PrecedentLean.Core
import PrecedentLean.ReasonModel
import PrecedentLean.FastBitBase
import PrecedentLean.Reinterpretation
import PrecedentLean.Benchmarks.OKFData

namespace PrecedentLean.Benchmarks.OKFBench

open PrecedentLean
open PrecedentLean.FastBitBase
open PrecedentLean.Benchmarks.OKFData

local instance : Inhabited BitCase := ⟨⟨0, 0, 0, .plaintiff⟩⟩

private def sideStr : Side → String
  | .plaintiff => "plaintiff"
  | .defendant => "defendant"

private def listWithout (xs : List BitCase) (idx : Nat) : List BitCase :=
  (xs.zipIdx).filterMap fun (x, j) =>
    if j == idx || x.ratioMask == 0 then none else some x

private def predictLOO (cases : List BitCase) (idx : Nat) (c : BitCase) : String :=
  let train := listWithout cases idx
  let scen : BitScenario := { pMask := c.pMask, dMask := c.dMask }
  let pF := fastRequired train scen .plaintiff
  let dF := fastRequired train scen .defendant
  if pF && !dF then "plaintiff"
  else if dF && !pF then "defendant"
  else "open"

/-- Run leave-one-out forcing across the 100-case OKF-Legal sample on all 3 aligned lists. -/
def runOKFMode : IO Unit := do
  let resArr := okfResultCases.toArray
  let strArr := okfStrictReasonCases.toArray
  let brdArr := okfBroadReasonCases.toArray
  let n := okfCaseIds.size
  for i in [:n] do
    let cid := okfCaseIds[i]!
    let cRes := resArr[i]!
    let cStr := strArr[i]!
    let cBrd := brdArr[i]!
    let actual := sideStr cRes.outcome
    let resPred := predictLOO okfResultCases i cRes
    let strPred := predictLOO okfStrictReasonCases i cStr
    let brdPred := predictLOO okfBroadReasonCases i cBrd
    let reinterpSens := (strPred != resPred) || (brdPred != resPred)
    IO.println s!"OKF_ROW|case_id={cid}|actual={actual}|result_pred={resPred}|strict_reason_pred={strPred}|broad_reason_pred={brdPred}|reinterp_sensitive={reinterpSens}"

/--
  Sealed W4 Theorem (audited by `W4SealCheck.lean`):
  Concrete kernel-checked witness from `okf_01` invoking `required_of_fastRequired`
  and `fastRequired_iff_required`, proving that `Strict Reason` (`R = ratio`) forces
  `.plaintiff` on `okfWitnessScenario` whereas `Result Model` (`R = facts`) fails to force.
-/
theorem okf_strict_reason_dominates_result_witness :
    Required okfWitnessStrictBase okfWitnessScenario .plaintiff ∧
    ¬ Required okfWitnessResultBase okfWitnessScenario .plaintiff := by
  constructor
  · exact required_of_fastRequired okfWitnessStrictBase okfWitnessScenario .plaintiff (by decide)
  · intro hRes
    have hFast := (fastRequired_iff_required okfWitnessResultBase okfWitnessScenario .plaintiff).mpr hRes
    exact absurd hFast (by decide)

end PrecedentLean.Benchmarks.OKFBench
