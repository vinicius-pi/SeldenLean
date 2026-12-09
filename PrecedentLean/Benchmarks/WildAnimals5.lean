import PrecedentLean.Core
import PrecedentLean.ReasonModel
import PrecedentLean.DSL
import PrecedentLean.WildAnimals
import PrecedentLean.Dimensions

namespace PrecedentLean.Benchmarks.WildAnimals5

open PrecedentLean
open PrecedentLean.Dimensions
open WildAnimals

/-! ### 1. 5-Case Boolean Wild Animals Corpus (Pierson, Keeble, Young, Ghen, Popov) -/

/-- *Ghen v. Rich* (1881): Whaler pursuing livelihood with customary bomb-lance capture on open sea -> Plaintiff wins. -/
def ghen : Case AnimalFactorId :=
  precedent "Ghen v. Rich (1881)"
    facts: [pTrade, dOpen]
    ratio: [pTrade]
    held:  .plaintiff

/-- *Popov v. Hayashi* (2002): Pre-possessory equitable interest in baseball interrupted by unlawful mob -> Plaintiff wins. -/
def popov : Case AnimalFactorId :=
  precedent "Popov v. Hayashi (2002)"
    facts: [pLand, pTrade, dOpen]
    ratio: [pLand, pTrade]
    held:  .plaintiff

/-- Full 5-case canonical Wild Animals precedent base. -/
def wildAnimals5Base : CaseBase AnimalFactorId :=
  [pierson, keeble, young, ghen, popov]

/-- Machine-checked certificate: The 5-case Wild Animals corpus is consistent. -/
theorem wild_animals_5_consistent : Consistent wildAnimals5Base := by
  stare_decisis

/-! ### 2. 9-Dimension Ordered Model & Popov Dimensional Non-Collapse Witness -/

/-- Nine ordered dimensions for the extended Wild Animals / Property Capture corpus. -/
inductive WildAnimalDim where
  | possessionDegree      -- Higher = closer to complete physical control (pro-plaintiff)
  | landOwnership         -- Higher = stronger proprietary right over locus (pro-plaintiff)
  | economicLivelihood    -- Higher = stronger commercial/economic interest (pro-plaintiff)
  | industryCustom        -- Higher = stronger customary appropriation rule (pro-plaintiff)
  | maliceInterference    -- Higher = more intentional/malicious disruption (pro-plaintiff)
  | publicAccess          -- Higher = more restricted/private locus; lower = fully public (pro-plaintiff)
  | quarryValue           -- Higher = greater economic/unique value of quarry (pro-plaintiff)
  | pursuitInvestment     -- Higher = greater skill/effort invested in pursuit (pro-plaintiff)
  | unlawfulInterruption  -- Higher = stronger third-party unlawful interference (pro-plaintiff)
  deriving DecidableEq, Repr

instance : FiniteDim WildAnimalDim where
  allDims :=
    [ .possessionDegree, .landOwnership, .economicLivelihood,
      .industryCustom, .maliceInterference, .publicAccess,
      .quarryValue, .pursuitInvestment, .unlawfulInterruption ]
  mem_allDims d := by cases d <;> simp

def mkWildScenario (poss land econ cust mal pub val inv unl : Int) : DimScenario WildAnimalDim
  | .possessionDegree     => poss
  | .landOwnership        => land
  | .economicLivelihood   => econ
  | .industryCustom       => cust
  | .maliceInterference   => mal
  | .publicAccess         => pub
  | .quarryValue          => val
  | .pursuitInvestment    => inv
  | .unlawfulInterruption => unl

/--
  *Popov v. Hayashi* (2002) encoded in the Modified Dimensional Reason Model (`ModDimCase`):
  Ratio relies on substantial pre-possessory control (`possessionDegree ≥ 6`) and
  third-party unlawful interruption (`unlawfulInterruption ≥ 7`), while holding that
  public venue access down to `-5` is outweighed.
-/
def popovDimCase : ModDimCase WildAnimalDim where
  name  := "Popov v. Hayashi (2002)"
  facts := mkWildScenario 7 1 5 4 6 (-2) 9 6 8
  ratio := [⟨.possessionDegree, 6, .plaintiff⟩, ⟨.unlawfulInterruption, 7, .plaintiff⟩]
  outcome := .plaintiff
  oppBound
    | .possessionDegree     => .capped 6
    | .landOwnership        => .unconstrained
    | .economicLivelihood   => .unconstrained
    | .industryCustom       => .unconstrained
    | .maliceInterference   => .unconstrained
    | .publicAccess         => .capped (-5)
    | .quarryValue          => .unconstrained
    | .pursuitInvestment    => .unconstrained
    | .unlawfulInterruption => .capped 7
  ratio_nonempty  := by decide
  ratio_sat       := by decide
  ratio_polarity  := by decide
  bound_coherence := by intro d; cases d <;> decide

/--
  Follow-up dispute with even more open public access (`publicAccess = -4 < -2`)
  while preserving `possessionDegree = 7 ≥ 6` and `unlawfulInterruption = 8 ≥ 7`.
-/
def popovFollowupDispute : DimScenario WildAnimalDim :=
  mkWildScenario 7 1 5 4 6 (-4) 9 6 8

/--
  Machine-checked Non-Collapse Witness for *Popov v. Hayashi*:
  `ModDimRequired` forces `.plaintiff` (since `-4 ≥ -5` is within the case-local bound),
  whereas the Result Model (`DimResultForced`) fails because `publicAccess` worsened from `-2` to `-4`.
-/
theorem popov_dimensional_non_collapse :
    ModDimRequired [popovDimCase] popovFollowupDispute .plaintiff ∧
    ¬ DimResultForced [popovDimCase.toNaive] popovFollowupDispute .plaintiff := by
  decide

end PrecedentLean.Benchmarks.WildAnimals5
