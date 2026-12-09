import PrecedentLean.Core
import PrecedentLean.ReasonModel
import PrecedentLean.Hierarchy

namespace PrecedentLean
open PrecedentLean.Hierarchy

/--
  Restrictive reinterpretation (Mullins, Legal Theory 2026):
  A later court narrows precedent `c = ⟨X, R, s⟩` to `c' = ⟨X, R', s⟩`
  by adding extra facts from `X^s` that were NOT cited in `R` (`R ⊆ R' ⊆ X^s`).
-/
def RestrictiveReinterpretation {α : Type} (c c' : Case α) : Prop :=
  c'.name = c.name ∧
  c'.facts = c.facts ∧
  c'.outcome = c.outcome ∧
  SubFactors c.ratio c'.ratio

/-- Case base `Γ'` obtained by permissibly reinterpreting zero or more cases in `Γ`. -/
inductive ReinterpretsBase {α : Type} : CaseBase α → CaseBase α → Prop where
  | nil  : ReinterpretsBase [] []
  | cons : {a b : Case α} → {as bs : CaseBase α} →
      RestrictiveReinterpretation a b → ReinterpretsBase as bs →
      ReinterpretsBase (a :: as) (b :: bs)

/-- Result Model forcing: `c.facts.forSide s ⊆ X` and `X.forSide s.flip ⊆ c.facts`. -/
def ResultForced {α : Type} (Γ : CaseBase α) (X : Scenario α) (s : Side) : Prop :=
  ∃ c ∈ Γ,
    c.outcome = s ∧
    SubFactors (c.facts.forSide s) X ∧
    SubFactors (X.forSide s.flip) c.facts

/-- Forcing when later courts have unrestricted power to restrictively reinterpret prior ratios. -/
def ForcedUnderUnrestrictedReinterp {α : Type}
    (Γ : CaseBase α) (X : Scenario α) (s : Side) : Prop :=
  ∀ Γ', ReinterpretsBase Γ Γ' → Required Γ' X s

/-- Maximize a case's ratio to all `outcome`-favoring facts in `c.facts`. -/
def Case.maximizeRatio {α : Type} (c : Case α) : Case α where
  name           := c.name
  facts          := c.facts
  ratio          := c.facts.forSide c.outcome
  outcome        := c.outcome
  ratio_nonempty := by
    intro hEmpty
    cases h : c.ratio with
    | nil => exact c.ratio_nonempty h
    | cons x xs =>
      have hx : x ∈ c.ratio := by simp [h]
      have hxFacts : x ∈ c.facts := c.ratio_in_facts x hx
      have hxSide : x.side = c.outcome := c.ratio_polarity x hx
      have hxMem : x ∈ c.facts.forSide c.outcome := by
        simp [Scenario.forSide, hxFacts, hxSide]
      rw [hEmpty] at hxMem
      cases hxMem
  ratio_in_facts := by
    intro f hf
    simp [Scenario.forSide] at hf
    exact hf.1
  ratio_polarity := by
    intro f hf
    simp [Scenario.forSide] at hf
    exact hf.2

private theorem restrictive_maximizeRatio {α : Type} (c : Case α) :
    RestrictiveReinterpretation c c.maximizeRatio := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro f hf
  simp [Case.maximizeRatio, Scenario.forSide]
  exact ⟨c.ratio_in_facts f hf, c.ratio_polarity f hf⟩

private theorem reinterpretsBase_map_maximize {α : Type} (Γ : CaseBase α) :
    ReinterpretsBase Γ (Γ.map Case.maximizeRatio) := by
  induction Γ with
  | nil => exact ReinterpretsBase.nil
  | cons c cs ih =>
    exact ReinterpretsBase.cons (restrictive_maximizeRatio c) ih

/--
  Anchor Theorem T4 (Mullins 2026, Second Collapse Theorem):
  Over any case base `Γ`, unrestricted restrictive reinterpretation
  collapses the Reason Model into the Result Model.
-/
theorem unrestricted_reinterp_collapses_to_result_strong {α : Type} [DecidableEq α]
    (Γ : CaseBase α) (X : Scenario α) (s : Side) :
    ForcedUnderUnrestrictedReinterp Γ X s ↔ ResultForced Γ X s := by
  constructor
  · intro hForced
    have hReq := hForced (Γ.map Case.maximizeRatio) (reinterpretsBase_map_maximize Γ)
    rcases hReq with ⟨c', hc', hc'out, hc'rat, hc'opp⟩
    rcases List.mem_map.mp hc' with ⟨c, hcΓ, rfl⟩
    refine ⟨c, hcΓ, hc'out, ?_, hc'opp⟩
    dsimp [Case.maximizeRatio] at hc'rat hc'out
    rw [hc'out] at hc'rat
    exact hc'rat
  · rintro ⟨c, hcΓ, hcout, hsubS, hsubOpp⟩ Γ' hReinterp
    have hEx : ∃ c' ∈ Γ', RestrictiveReinterpretation c c' := by
      clear hcout hsubS hsubOpp
      induction hReinterp with
      | nil => cases hcΓ
      | @cons a b as bs hab _ ih =>
        cases List.mem_cons.mp hcΓ with
        | inl hEq => subst hEq; exact ⟨b, List.mem_cons_self, hab⟩
        | inr hMem =>
          rcases ih hMem with ⟨c', hc'bs, hrc'⟩
          exact ⟨c', List.mem_cons_of_mem b hc'bs, hrc'⟩
    rcases hEx with ⟨c', hc'Γ', hname, hfacts, hout, hrat⟩
    refine ⟨c', hc'Γ', hout.trans hcout, ?_, ?_⟩
    · intro f hf
      have hfFacts : f ∈ c'.facts := c'.ratio_in_facts f hf
      have hfSide : f.side = c'.outcome := c'.ratio_polarity f hf
      rw [hfacts] at hfFacts
      rw [hout, hcout] at hfSide
      exact hsubS f (by simp [Scenario.forSide, hfFacts, hfSide])
    · rw [hfacts]
      exact hsubOpp

set_option linter.unusedVariables false in
theorem unrestricted_reinterp_collapses_to_result {α : Type} [DecidableEq α]
    (Γ : CaseBase α) (_hCons : Consistent Γ) (X : Scenario α) (s : Side) :
    ForcedUnderUnrestrictedReinterp Γ X s ↔ ResultForced Γ X s :=
  unrestricted_reinterp_collapses_to_result_strong Γ X s

/-! ### Constrained Reinterpretation Wired to `PrecedentLean.Hierarchy` -/

/--
  Mullins (2026) constrained reinterpretation:
  A later court `cNew` may restrictively reinterpret an earlier precedent `cOld`
  only if `cNew` holds institutional overruling authority (`Court.canOverrule`)
  and is strictly later chronologically.
-/
def ConstrainedReinterpAct {α : Type}
    (cNew cOld : ReportedCase (Case α)) : Prop :=
  cNew.court.canOverrule cOld.court = true ∧
  cOld.timestamp < cNew.timestamp ∧
  RestrictiveReinterpretation cOld.payload cNew.payload

/-- A reinterpretation act in docket `H` is valid iff it targets an active precedent with authority. -/
def ValidReinterpretation {α : Type}
    (H : Docket (Case α)) (cNew : ReportedCase (Case α)) : Prop :=
  ∃ cOld ∈ activeCases H, ConstrainedReinterpAct cNew cOld

/-- Institutional authority theorem: valid reinterpretation requires `Court.canOverrule`. -/
theorem valid_reinterp_requires_authority {α : Type}
    {H : Docket (Case α)} {cNew cOld : ReportedCase (Case α)}
    (hAct : ConstrainedReinterpAct cNew cOld) :
    cNew.court.canOverrule cOld.court = true :=
  hAct.1

end PrecedentLean
