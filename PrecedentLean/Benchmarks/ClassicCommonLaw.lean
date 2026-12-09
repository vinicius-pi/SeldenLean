import PrecedentLean.Core
import PrecedentLean.ReasonModel
import PrecedentLean.DSL
import PrecedentLean.Hierarchy
import PrecedentLean.Paraconsistent
import PrecedentLean.Dimensions
import PrecedentLean.Intermediate

namespace PrecedentLean.Benchmarks.ClassicCommonLaw

open PrecedentLean
open PrecedentLean.Hierarchy
open PrecedentLean.Dimensions
open PrecedentLean.Intermediate

/-! ### Doctrine 1: Cross-jurisdiction authority and fictional vertical overruling -/

inductive TortFactorId where
  | latentDefect
  | foreseeablePhysicalDanger
  | expectedThirdPartyUse
  | noContractualPrivity
  deriving DecidableEq, Repr

def pLatent : Factor TortFactorId := ⟨.latentDefect, .plaintiff⟩
def pDanger : Factor TortFactorId := ⟨.foreseeablePhysicalDanger, .plaintiff⟩
def pThirdPartyUse : Factor TortFactorId := ⟨.expectedThirdPartyUse, .plaintiff⟩
def dNoPriv : Factor TortFactorId := ⟨.noContractualPrivity, .defendant⟩

def winterbottomPayload : Case TortFactorId :=
  precedent "Winterbottom v. Wright (1842)"
    facts: [pLatent, dNoPriv]
    ratio: [dNoPriv]
    held:  .defendant

def macphersonPayload : Case TortFactorId :=
  precedent "MacPherson v. Buick Motor Co. (1916)"
    facts: [pLatent, pDanger, pThirdPartyUse, dNoPriv]
    ratio: [pLatent, pDanger, pThirdPartyUse]
    held:  .plaintiff

def englishCourtOfExchequer : Court := ⟨"England", .trial⟩
def nyCourtAppeals : Court := ⟨"New York", .supreme⟩

def winterbottom1842 : ReportedCase (Case TortFactorId) :=
  { id        := "winterbottom_1842"
    court     := englishCourtOfExchequer
    timestamp := 1842
    overrules := []
    payload   := winterbottomPayload }

def macpherson1916 : ReportedCase (Case TortFactorId) :=
  { id        := "macpherson_1916"
    court     := nyCourtAppeals
    timestamp := 1916
    overrules := []
    payload   := macphersonPayload }

/--
  *MacPherson*, 217 N.Y. 382, 389, 392–93 (1916), discussed and distinguished
  *Winterbottom*, 10 M. & W. 109 (Exch. 1842). The docket records no supersession.
  The authority check also rejects an explicit cross-jurisdiction overruling citation.
-/
theorem macpherson_cannot_overrule_winterbottom :
    ¬ OverrulesValidly { macpherson1916 with overrules := [winterbottom1842.id] }
      winterbottom1842 ∧
    ¬ IsSuperseded [macpherson1916, winterbottom1842] winterbottom1842 := by
  decide

def fictionalPrivityPrecedent : ReportedCase (Case TortFactorId) :=
  { id        := "fictional_privity"
    court     := ⟨"Fictional State", .trial⟩
    timestamp := 1
    overrules := []
    payload   := precedent "Fictional privity decision"
      facts: [pLatent, pDanger, pThirdPartyUse, dNoPriv]
      ratio: [dNoPriv]
      held:  .defendant }

def fictionalDutyPrecedent : ReportedCase (Case TortFactorId) :=
  { id        := "fictional_duty"
    court     := ⟨"Fictional State", .supreme⟩
    timestamp := 2
    overrules := [fictionalPrivityPrecedent.id]
    payload   := precedent "Fictional manufacturer's duty decision"
      facts: [pLatent, pDanger, pThirdPartyUse, dNoPriv]
      ratio: [pLatent, pDanger, pThirdPartyUse]
      held:  .plaintiff }

/-- The fictional higher court supersedes the conflicting trial court holding. -/
theorem fictional_vertical_overrule_consistent :
    PairwiseConflict fictionalDutyPrecedent.payload fictionalPrivityPrecedent.payload ∧
    OverrulesValidly fictionalDutyPrecedent fictionalPrivityPrecedent ∧
    IsSuperseded [fictionalDutyPrecedent, fictionalPrivityPrecedent] fictionalPrivityPrecedent ∧
    HierarchicalConsistent PairwiseConflict [fictionalDutyPrecedent, fictionalPrivityPrecedent] := by
  decide

/-! ============================================================================
    DOCTRINE 2: Paraconsistent Circuit Split (Canavotto 2025)
    ============================================================================ -/

inductive SplitFactorId where
  | splitContestedRight
  | splitCounterPolicy
  | settledNoticeDuty
  deriving DecidableEq, Repr

def pSplit   : Factor SplitFactorId := ⟨.splitContestedRight, .plaintiff⟩
def dSplit   : Factor SplitFactorId := ⟨.splitCounterPolicy,  .defendant⟩
def pSettled : Factor SplitFactorId := ⟨.settledNoticeDuty,   .plaintiff⟩

def circuitACase : Case SplitFactorId :=
  precedent "Circuit A Split Holding"
    facts: [pSplit, dSplit]
    ratio: [pSplit]
    held:  .plaintiff

def circuitBCase : Case SplitFactorId :=
  precedent "Circuit B Split Holding"
    facts: [pSplit, dSplit]
    ratio: [dSplit]
    held:  .defendant

def settledNoticeCase : Case SplitFactorId :=
  precedent "Settled Notice Precedent"
    facts: [pSettled]
    ratio: [pSettled]
    held:  .plaintiff

def circuitSplitBase : CaseBase SplitFactorId :=
  [circuitACase, circuitBCase, settledNoticeCase]

def settledDispute : Scenario SplitFactorId := [pSettled]

/--
  Doctrine 2 Certificate:
  A 3-case circuit-split docket is classically inconsistent (`Inconsistent circuitSplitBase`),
  yet under `ParaForced` it does not explode on an unrelated dispute and still forces `.plaintiff`
  via the unconflicted settled precedent.
-/
theorem circuit_split_non_explosion :
    Inconsistent circuitSplitBase ∧
    ¬ (ParaForced circuitSplitBase settledDispute .plaintiff ∧
       ParaForced circuitSplitBase settledDispute .defendant) ∧
    ParaForced circuitSplitBase settledDispute .plaintiff := by
  refine ⟨?_, by decide, by decide⟩
  rw [inconsistent_iff_pairwise_conflict]
  decide

/-! ============================================================================
    DOCTRINE 3: Contract Enabler Gating (Canavotto & Horty, JURIX 2023)
    ============================================================================ -/

inductive ContractDim where
  | consideration
  | signedWriting
  deriving DecidableEq, Repr

instance : FiniteDim ContractDim where
  allDims := [.consideration, .signedWriting]
  mem_allDims d := by cases d <;> simp

inductive ContractConcept where
  | enforceableContract
  deriving DecidableEq, Repr

instance : FiniteConcept ContractConcept where
  allConcepts := [.enforceableContract]
  mem_allConcepts q := by cases q; simp

/--
  Statute-of-Frauds hierarchy: `consideration` is a weighed reason for `enforceableContract`,
  gated by the statutory enabler `signedWriting ≥ 1`.
-/
def contractHierarchy : EnabledHierarchy ContractDim ContractConcept where
  level       := fun _ => 0
  baseDims    := fun _ => [.consideration]
  subConcepts := fun _ => []
  acyclic     := by intro q e he; cases he
  uniqueChild := by intro q e₁ he₁; cases he₁
  dimEnablers
    | .enforceableContract, .consideration => [.dim ⟨.signedWriting, 1, .plaintiff⟩]
    | .enforceableContract, .signedWriting => []
  edgeEnablers := fun _ _ => []
  enablerAcyclic := by
    constructor
    · intro q d cv hmem
      cases q <;> cases d <;> simp at hmem
    · intro q c cv hmem
      simp at hmem

def mkContractFacts (consid writing : Int) : DimScenario ContractDim
  | .consideration => consid
  | .signedWriting => writing

def writtenContractPrecedent : StepCase contractHierarchy.toConceptHierarchy where
  name            := "Written Contract Precedent"
  target          := .enforceableContract
  baseFacts       := mkContractFacts 2 1
  subFacts        := []
  ratio           := [.dim ⟨.consideration, 1, .plaintiff⟩]
  outcome         := .plaintiff
  dimBound        := fun _ => .unconstrained
  ratio_nonempty  := by decide
  ratio_sat       := by decide
  ratio_favors    := by decide
  bound_coherence := by decide

/-- Oral agreement with strong consideration (2) but missing statutory writing (0). -/
def oralAgreementDispute : DimScenario ContractDim := mkContractFacts 2 0

/--
  Doctrine 3 Certificate:
  Without enabler gating, `writtenContractPrecedent` would force `.enforceableContract`
  on `oralAgreementDispute` (`HForced`). With the Statute-of-Frauds enabler gate active,
  the missing signed writing leaves `enforceableContract` open (`EnabledHOpen`).
-/
theorem contract_enabler_blocks_forcing :
    HForced [writtenContractPrecedent] oralAgreementDispute .enforceableContract .plaintiff ∧
    EnabledHOpen contractHierarchy [writtenContractPrecedent] oralAgreementDispute .enforceableContract := by
  decide

end PrecedentLean.Benchmarks.ClassicCommonLaw
