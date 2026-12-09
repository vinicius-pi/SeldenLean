import PrecedentLean.DSL

namespace WildAnimals
open PrecedentLean

inductive AnimalFactorId where
  | plaintiffOwnsLand       -- P: hunt occurred on plaintiff's own land
  | pursuingLivelihood      -- P: plaintiff was pursuing economic livelihood
  | noBodilyPossession      -- D: plaintiff did not physically capture/mortally wound quarry
  | openPublicLand          -- D: dispute occurred on public/unowned land
  deriving DecidableEq, Repr

def pLand  : Factor AnimalFactorId := ⟨.plaintiffOwnsLand,  .plaintiff⟩
def pTrade : Factor AnimalFactorId := ⟨.pursuingLivelihood, .plaintiff⟩
def dNoCap : Factor AnimalFactorId := ⟨.noBodilyPossession, .defendant⟩
def dOpen  : Factor AnimalFactorId := ⟨.openPublicLand,     .defendant⟩

/-- Pierson v. Post (1805): No bodily possession on open land -> Defendant wins. -/
def pierson : Case AnimalFactorId :=
  precedent "Pierson v. Post (1805)"
    facts: [dNoCap, dOpen]
    ratio: [dNoCap]
    held:  .defendant

/-- Keeble v. Hickeringill (1707): Own land + livelihood outweighs no capture -> Plaintiff wins. -/
def keeble : Case AnimalFactorId :=
  precedent "Keeble v. Hickeringill (1707)"
    facts: [pLand, pTrade, dNoCap]
    ratio: [pLand, pTrade]
    held:  .plaintiff

/-- Young v. Hitchens (1844): Open water + livelihood without capture -> Defendant wins. -/
def young : Case AnimalFactorId :=
  precedent "Young v. Hitchens (1844)"
    facts: [pTrade, dNoCap, dOpen]
    ratio: [dNoCap]
    held:  .defendant

def commonLawBase : CaseBase AnimalFactorId := [pierson, keeble, young]

/-- Machine-checked certificate: The 3-case wild animals corpus is consistent. -/
theorem wild_animals_consistent : Consistent commonLawBase := by
  stare_decisis

/-- Hypothetical: Plaintiff hunting for sport on open land without capture. -/
def newDispute : Scenario AnimalFactorId := [dNoCap, dOpen]

/-- Machine-checked certificate: Defendant verdict is legally required under stare decisis. -/
theorem defendant_required_in_new_dispute :
    Required commonLawBase newDispute .defendant := by
  stare_decisis

/-
  Distinguishing witness: Why Keeble did NOT conflict with Pierson.
  Evaluates to `[pLand, pTrade]`.
-/
#eval distinguishingFactors pierson keeble.facts

end WildAnimals
