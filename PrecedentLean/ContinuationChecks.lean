import PrecedentLean.StableRepair
import PrecedentLean.CapturePolicy
import PrecedentLean.SharedSupport
import PrecedentLean.GraphEncoding
import PrecedentLean.RepairRecovery

namespace PrecedentLean.ContinuationChecks
open EpistemicGames UniformReadings CapturePolicy SharedRepair

private def W := [false,true]
private def policyTest (P : List (PrecedentGames.Filing Nat)) (n : Nat) (v : Bool) :=
  CapturePolicy.check 1 P Capture.target .plaintiff v n W Capture.docket
    (tree 1 P n W Capture.docket)

theorem capture_fixtures :
    policyTest Capture.pool 1 false = true ∧
    policyTest (Capture.probe :: Capture.pool) 1 false = true ∧
    policyTest (Capture.probe :: Capture.pool) 2 true = true ∧
    check 1 (Capture.probe :: Capture.pool) Capture.target .plaintiff true 2 W Capture.docket [] = false ∧
    search 1 [Defense.filing] Defense.filing.scenario .plaintiff 1 W Defense.docket = false := by
  decide

theorem sharp_observations :
    (reachable 1 W Sharp.family.docket Sharp.filing).length = 4 ∧
    (reachable 1 W Sharp.family.docket Sharp.filing).all (fun r =>
      (survivors 1 W Sharp.family.docket Sharp.filing r).length == 1) = true ∧
    (reachable 2 W Sharp.family.docket Sharp.filing).any (fun r =>
      survivors 2 W Sharp.family.docket Sharp.filing r == W) = true ∧
    W.all (fun w => [Side.plaintiff,Side.defendant].all (fun s =>
      (BoundedSearch.replies 1 (Sharp.family.docket w) Sharp.filing).any (fun r => r.outcome == s))) = true := by
  decide

private def commonAt (f : PrecedentGames.Filing Nat) (W : List Bool) (D : Bool → CaseBase Nat) (k : Nat) :=
  (reachable k W D f).any fun r => r.outcome == .plaintiff && survivors k W D f r == W

theorem append_controls :
    (reachable 1 W Sharp.family.docket Sharp.filing).any (fun r =>
      let live := survivors 1 W Sharp.family.docket Sharp.filing r
      r.outcome == .defendant && commonAt Sharp.filing live Sharp.family.docket 1 &&
        !(commonAt Sharp.filing live (fun i => r :: Sharp.family.docket i) 1)) = true ∧
    commonAt PostRulingWidth.Overlap.followup W PostRulingWidth.Overlap.family.docket 1 = false ∧
    commonAt PostRulingWidth.Overlap.followup W PostRulingWidth.Overlap.family.docket 2 = true ∧
    (reachable 1 W PostRulingWidth.Overlap.family.docket PostRulingWidth.Overlap.probe).all (fun r =>
      let live := survivors 1 W PostRulingWidth.Overlap.family.docket PostRulingWidth.Overlap.probe r
      commonAt PostRulingWidth.Overlap.followup live PostRulingWidth.Overlap.family.docket 1 &&
        commonAt PostRulingWidth.Overlap.followup live (fun i => r :: PostRulingWidth.Overlap.family.docket i) 1) = true := by
  decide

theorem emitted_repair :
    Search.repair (duplicates 2) (UniformDeletion.filing 2) .plaintiff 1 2 = some ([0,1],[0]) ∧
    Search.repair (duplicates 2) (UniformDeletion.filing 2) .plaintiff 1 1 = none ∧
    (Search.repair (alignment false) (UniformDeletion.filing 2) .plaintiff 1 1).isSome = true ∧
    Search.repair (alignment true) (UniformDeletion.filing 2) .plaintiff 1 1 = none := by
  decide

end PrecedentLean.ContinuationChecks
