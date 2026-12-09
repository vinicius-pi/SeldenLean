import PrecedentLean.DHRM

namespace PrecedentLean.Benchmarks.ECHRBench

open PrecedentLean PrecedentLean.Dimensions PrecedentLean.DHRM

/-- 3-node ECHR Art. 6 DHRM hierarchy for the kernel-audited Type C dissolution witness. -/
inductive ECHRMiniNode where
  | impartiality
  | defenseRights
  | art6Verdict
  deriving DecidableEq, Repr

instance : FiniteDim ECHRMiniNode where
  allDims := [.impartiality, .defenseRights, .art6Verdict]
  mem_allDims d := by cases d <;> simp

def echrMiniHierarchy : DHRMHierarchy ECHRMiniNode where
  root := .art6Verdict
  level
    | .impartiality  => 0
    | .defenseRights => 0
    | .art6Verdict   => 1
  children
    | .impartiality  => []
    | .defenseRights => []
    | .art6Verdict   => [.impartiality, .defenseRights]
  acyclic d c hc := by
    cases d <;> simp at hc
    rcases hc with rfl | rfl <;> decide
  root_unique_max d hd := by
    cases d
    · decide
    · decide
    · exact absurd rfl hd
  root_nonleaf := by decide

/-- *Brandstetter v. Austria (1991)*: strong impartiality (80), moderate defense rights (45) -> non-violation. -/
def brandstetterDHRM : DHRMCase echrMiniHierarchy where
  name := "Brandstetter v. Austria (1991)"
  vals
    | .impartiality  => 80
    | .defenseRights => 45
    | .art6Verdict   => 1
  outcome := .plaintiff
  root_matches := rfl

/-- Weakened dispute: impartiality dropped from 80 to 60 (still positive in binary H, but strictly weaker in DHRM). -/
def echrWeakDispute : DimScenario ECHRMiniNode
  | .impartiality  => 60
  | .defenseRights => 60
  | .art6Verdict   => 0

/-- Stronger dispute: dominates Brandstetter on both impartiality (85 ≥ 80) and defense rights (50 ≥ 45). -/
def echrStrongDispute : DimScenario ECHRMiniNode
  | .impartiality  => 85
  | .defenseRights => 50
  | .art6Verdict   => 0

end PrecedentLean.Benchmarks.ECHRBench
