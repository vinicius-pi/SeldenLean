import PrecedentLean.Core
import PrecedentLean.FastBitBase

namespace PrecedentLean.Benchmarks.BehavioralDiff

open PrecedentLean
open PrecedentLean.FastBitBase

/--
  Unique forced outcome under `fastRequired` for bit-packed case base `Γ` and scenario `X`.
  Returns `some .plaintiff` if only plaintiff is forced, `some .defendant` if only defendant
  is forced, and `none` otherwise (open or conflicted).
-/
def bitForcedOutcome (Γ : List BitCase) (X : BitScenario) : Option Side :=
  let fp := fastRequired Γ X .plaintiff
  let fd := fastRequired Γ X .defendant
  if fp && !fd then some .plaintiff
  else if fd && !fp then some .defendant
  else none

/-- Concrete probe scenario witnessing behavioral divergence between two candidate cases `c₁, c₂`. -/
structure DisagreementWitness where
  probe    : BitScenario
  outcome1 : Option Side
  outcome2 : Option Side
  deriving DecidableEq, Repr

/--
  Search `probes` for the first scenario `X` where adding `c₁` vs `c₂` to `Γ`
  yields different forced outcomes.
-/
def findBehavioralDisagreement (Γ : List BitCase) (c₁ c₂ : BitCase) :
    List BitScenario → Option DisagreementWitness
  | [] => none
  | X :: xs =>
    let o1 := bitForcedOutcome (c₁ :: Γ) X
    let o2 := bitForcedOutcome (c₂ :: Γ) X
    if o1 != o2 then
      some { probe := X, outcome1 := o1, outcome2 := o2 }
    else
      findBehavioralDisagreement Γ c₁ c₂ xs

/--
  Two candidate encodings `c₁` and `c₂` are behaviorally equivalent over `Γ` and `probes`
  iff no probe distinguishes their forced outcomes.
-/
def BehaviorallyEquivalent (Γ : List BitCase) (c₁ c₂ : BitCase)
    (probes : List BitScenario) : Prop :=
  findBehavioralDisagreement Γ c₁ c₂ probes = none

instance (Γ : List BitCase) (c₁ c₂ : BitCase) (probes : List BitScenario) :
    Decidable (BehaviorallyEquivalent Γ c₁ c₂ probes) :=
  inferInstanceAs (Decidable (findBehavioralDisagreement Γ c₁ c₂ probes = none))

/-- Sealed Theorem 1 (`behavioralEquiv_refl`): Behavioral equivalence is reflexive. -/
theorem behavioralEquiv_refl (Γ : List BitCase) (c : BitCase)
    (probes : List BitScenario) :
    BehaviorallyEquivalent Γ c c probes := by
  unfold BehaviorallyEquivalent
  induction probes with
  | nil => rfl
  | cons X xs ih =>
    simp only [findBehavioralDisagreement, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact ih

/--
  Sealed Theorem 2 (`behavioralEquiv_iff_forall`):
  `BehaviorallyEquivalent Γ c₁ c₂ probes` holds iff every probe `X ∈ probes`
  receives identical forced outcomes under `c₁ :: Γ` and `c₂ :: Γ`.
-/
theorem behavioralEquiv_iff_forall (Γ : List BitCase) (c₁ c₂ : BitCase)
    (probes : List BitScenario) :
    BehaviorallyEquivalent Γ c₁ c₂ probes ↔
      ∀ X ∈ probes, bitForcedOutcome (c₁ :: Γ) X = bitForcedOutcome (c₂ :: Γ) X := by
  unfold BehaviorallyEquivalent
  induction probes with
  | nil =>
    simp [findBehavioralDisagreement]
  | cons X xs ih =>
    simp only [findBehavioralDisagreement]
    by_cases hne : (bitForcedOutcome (c₁ :: Γ) X != bitForcedOutcome (c₂ :: Γ) X) = true
    · rw [if_pos hne]
      constructor
      · intro h; cases h
      · intro hall
        have heq := hall X List.mem_cons_self
        rw [heq, bne_self_eq_false] at hne
        cases hne
    · rw [if_neg hne]
      have hEqX : bitForcedOutcome (c₁ :: Γ) X = bitForcedOutcome (c₂ :: Γ) X := by
        have hfalse : (bitForcedOutcome (c₁ :: Γ) X != bitForcedOutcome (c₂ :: Γ) X) = false :=
          Bool.eq_false_iff.mpr hne
        exact of_decide_eq_true (by simpa [bne] using hfalse)
      rw [ih]
      constructor
      · intro hall Y hY
        rcases List.mem_cons.mp hY with rfl | hYxs
        · exact hEqX
        · exact hall Y hYxs
      · intro hall Y hYxs
        exact hall Y (List.mem_cons_of_mem X hYxs)

/--
  Sealed Theorem 3 (`disagreement_witness_sound`):
  Any witness `w` returned by `findBehavioralDisagreement` is a genuine member of `probes`
  whose forced outcomes under `c₁ :: Γ` and `c₂ :: Γ` are `w.outcome1 ≠ w.outcome2`.
-/
theorem disagreement_witness_sound (Γ : List BitCase) (c₁ c₂ : BitCase)
    (probes : List BitScenario) (w : DisagreementWitness)
    (h : findBehavioralDisagreement Γ c₁ c₂ probes = some w) :
    w.probe ∈ probes ∧
    w.outcome1 ≠ w.outcome2 ∧
    bitForcedOutcome (c₁ :: Γ) w.probe = w.outcome1 ∧
    bitForcedOutcome (c₂ :: Γ) w.probe = w.outcome2 := by
  induction probes with
  | nil =>
    simp [findBehavioralDisagreement] at h
  | cons X xs ih =>
    simp only [findBehavioralDisagreement] at h
    by_cases hne : (bitForcedOutcome (c₁ :: Γ) X != bitForcedOutcome (c₂ :: Γ) X) = true
    · rw [if_pos hne] at h
      cases h
      refine ⟨List.mem_cons_self, ?_, rfl, rfl⟩
      intro heq
      dsimp only at heq
      rw [heq, bne_self_eq_false] at hne
      cases hne
    · rw [if_neg hne] at h
      obtain ⟨hmem, hdiff, ho1, ho2⟩ := ih h
      exact ⟨List.mem_cons_of_mem X hmem, hdiff, ho1, ho2⟩

end PrecedentLean.Benchmarks.BehavioralDiff
