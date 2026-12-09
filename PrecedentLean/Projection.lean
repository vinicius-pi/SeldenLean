import PrecedentLean.Core
import PrecedentLean.Dimensions
import PrecedentLean.ReasonModel
import PrecedentLean.Paraconsistent
import PrecedentLean.Reinterpretation
import PrecedentLean.FastBitBase

namespace PrecedentLean.Projection

open PrecedentLean
open PrecedentLean.FastBitBase

section FactorProjection

variable {α : Type}

private theorem mem_forSide {X : Scenario α} {s : Side} {f : Factor α} :
    f ∈ X.forSide s ↔ f ∈ X ∧ f.side = s := by
  simp [Scenario.forSide]

/-- Project a list of factors onto atoms satisfying predicate `P`. -/
def projectFactors (P : α → Bool) (fs : List (Factor α)) : List (Factor α) :=
  fs.filter (fun f => P f.id)

/-- Project a scenario onto atoms satisfying predicate `P`. -/
def projectScenario (P : α → Bool) (X : Scenario α) : Scenario α :=
  projectFactors P X

/-- A precedent case survives projection `P` iff at least one ratio factor survives. -/
def Survives (P : α → Bool) (c : Case α) : Prop :=
  projectFactors P c.ratio ≠ []

instance (P : α → Bool) (c : Case α) : Decidable (Survives P c) :=
  inferInstanceAs (Decidable (projectFactors P c.ratio ≠ []))

/-- Project a surviving case onto atoms satisfying `P`. -/
def projectCase (P : α → Bool) (c : Case α) (h : Survives P c) : Case α where
  name           := c.name
  facts          := projectFactors P c.facts
  ratio          := projectFactors P c.ratio
  outcome        := c.outcome
  ratio_nonempty := h
  ratio_in_facts := by
    intro f hf
    simp only [projectFactors, List.mem_filter] at hf ⊢
    exact ⟨c.ratio_in_facts f hf.1, hf.2⟩
  ratio_polarity := by
    intro f hf
    simp only [projectFactors, List.mem_filter] at hf
    exact c.ratio_polarity f hf.1

/-- Project a case base onto `P`, retaining all surviving cases. -/
def projectCaseBase (P : α → Bool) (Γ : CaseBase α) : CaseBase α :=
  Γ.filterMap fun c =>
    if h : Survives P c then some (projectCase P c h) else none

/-- Two cases are polar-disjoint iff they do not share factors on both winning sides. -/
def PolarDisjoint (c₁ c₂ : Case α) : Prop :=
  (∀ f ∈ c₁.facts, f.side = c₁.outcome → f ∉ c₂.facts) ∨
  (∀ f ∈ c₂.facts, f.side = c₂.outcome → f ∉ c₁.facts)

/-- Conflict blocker factors separating two cases `c₁` and `c₂`. -/
def conflictBlockers [DecidableEq α] (c₁ c₂ : Case α) : List (Factor α) :=
  (c₁.ratio.filter fun f => !(f ∈ c₂.facts)) ++
  (c₂.ratio.filter fun f => !(f ∈ c₁.facts))

/-- 1. Survival characterization. -/
theorem project_survives_iff (P : α → Bool) (c : Case α) :
    Survives P c ↔ ∃ f ∈ c.ratio, P f.id = true := by
  unfold Survives projectFactors
  constructor
  · intro hne
    cases hf : c.ratio.filter (fun f => P f.id) with
    | nil => exact absurd hf hne
    | cons x xs =>
      have hx : x ∈ c.ratio.filter (fun f => P f.id) := by simp [hf]
      have hx' := List.mem_filter.mp hx
      exact ⟨x, hx'.1, hx'.2⟩
  · rintro ⟨f, hf, hP⟩ hnil
    have hmem : f ∈ c.ratio.filter (fun f => P f.id) := List.mem_filter.mpr ⟨hf, hP⟩
    rw [hnil] at hmem
    cases hmem

/-- 2. Scenario membership under projection. -/
theorem mem_projectScenario_iff (P : α → Bool) (X : Scenario α) (f : Factor α) :
    f ∈ projectScenario P X ↔ f ∈ X ∧ P f.id = true := by
  simp [projectScenario, projectFactors, List.mem_filter]

/-- 3. Theorem B: Projected support holds iff all `relevantDifferences` are hidden (`P f.id = false`). -/
theorem project_supports_iff_blockers_subset [DecidableEq α]
    (P : α → Bool) (c : Case α) (X : Scenario α) (hSurv : Survives P c) :
    Supports (projectCase P c hSurv) (projectScenario P X) c.outcome ↔
      ∀ f ∈ relevantDifferences c X, P f.id = false := by
  unfold Supports projectCase projectScenario projectFactors relevantDifferences
  simp only [true_and]
  constructor
  · rintro ⟨hRX, hXfc⟩ f hf
    rcases List.mem_append.mp hf with hf1 | hf2
    · have hf' := List.mem_filter.mp hf1
      have hnot : f ∉ X.forSide c.outcome := by
        have h := hf'.2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact h
      cases hP : P f.id
      · rfl
      · exfalso
        have hfProj : f ∈ c.ratio.filter (fun g => P g.id) := List.mem_filter.mpr ⟨hf'.1, hP⟩
        have hfX := (List.mem_filter.mp (hRX f hfProj)).1
        exact hnot (mem_forSide.mpr ⟨hfX, c.ratio_polarity f hf'.1⟩)
    · have hf' := List.mem_filter.mp hf2
      have hmemX := mem_forSide.mp hf'.1
      have hnot : f ∉ c.facts.forSide c.outcome.flip := by
        have h := hf'.2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact h
      cases hP : P f.id
      · rfl
      · exfalso
        have hfProjX : f ∈ Scenario.forSide (X.filter (fun g => P g.id)) c.outcome.flip :=
          mem_forSide.mpr ⟨List.mem_filter.mpr ⟨hmemX.1, hP⟩, hmemX.2⟩
        have hfC := (List.mem_filter.mp (hXfc f hfProjX)).1
        exact hnot (mem_forSide.mpr ⟨hfC, hmemX.2⟩)
  · intro hAll
    constructor
    · intro f hf
      have hf' := List.mem_filter.mp hf
      apply List.mem_filter.mpr
      refine ⟨?_, hf'.2⟩
      by_cases hmem : f ∈ X.forSide c.outcome
      · exact (mem_forSide.mp hmem).1
      · exfalso
        have hdiff : f ∈ relevantDifferences c X := by
          unfold relevantDifferences
          apply List.mem_append.mpr
          left
          apply List.mem_filter.mpr
          refine ⟨hf'.1, ?_⟩
          simp [hmem]
        have hfalse := hAll f hdiff
        rw [hf'.2] at hfalse
        contradiction
    · intro f hf
      have hf' := mem_forSide.mp hf
      have hfX := List.mem_filter.mp hf'.1
      apply List.mem_filter.mpr
      refine ⟨?_, hfX.2⟩
      by_cases hmem : f ∈ c.facts.forSide c.outcome.flip
      · exact (mem_forSide.mp hmem).1
      · exfalso
        have hdiff : f ∈ relevantDifferences c X := by
          unfold relevantDifferences
          apply List.mem_append.mpr
          right
          apply List.mem_filter.mpr
          refine ⟨mem_forSide.mpr ⟨hfX.1, hf'.2⟩, ?_⟩
          simp [hmem]
        have hfalse := hAll f hdiff
        rw [hfX.2] at hfalse
        contradiction

/-- 4. Projected pairwise conflict holds iff outcomes flip and all conflict blockers are hidden. -/
theorem project_conflict_iff_blockers_subset [DecidableEq α]
    (P : α → Bool) (c₁ c₂ : Case α) (h₁ : Survives P c₁) (h₂ : Survives P c₂) :
    PairwiseConflict (projectCase P c₁ h₁) (projectCase P c₂ h₂) ↔
      c₁.outcome = c₂.outcome.flip ∧ ∀ f ∈ conflictBlockers c₁ c₂, P f.id = false := by
  unfold PairwiseConflict projectCase projectFactors conflictBlockers
  dsimp only
  constructor
  · rintro ⟨hflip, h12, h21⟩
    refine ⟨hflip, ?_⟩
    intro f hf
    rcases List.mem_append.mp hf with hf1 | hf2
    · have hf' := List.mem_filter.mp hf1
      have hnot : f ∉ c₂.facts := by
        have h := hf'.2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact h
      cases hP : P f.id
      · rfl
      · exfalso
        have hfProj : f ∈ c₁.ratio.filter (fun g => P g.id) := List.mem_filter.mpr ⟨hf'.1, hP⟩
        exact hnot (List.mem_filter.mp (h12 f hfProj)).1
    · have hf' := List.mem_filter.mp hf2
      have hnot : f ∉ c₁.facts := by
        have h := hf'.2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact h
      cases hP : P f.id
      · rfl
      · exfalso
        have hfProj : f ∈ c₂.ratio.filter (fun g => P g.id) := List.mem_filter.mpr ⟨hf'.1, hP⟩
        exact hnot (List.mem_filter.mp (h21 f hfProj)).1
  · rintro ⟨hflip, hAll⟩
    refine ⟨hflip, ?_, ?_⟩
    · intro f hf
      have hf' := List.mem_filter.mp hf
      apply List.mem_filter.mpr
      refine ⟨?_, hf'.2⟩
      by_cases hmem : f ∈ c₂.facts
      · exact hmem
      · exfalso
        have hblk : f ∈ (c₁.ratio.filter fun g => !(g ∈ c₂.facts)) ++
                      (c₂.ratio.filter fun g => !(g ∈ c₁.facts)) :=
          List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hf'.1, by simp [hmem]⟩))
        have hfalse := hAll f hblk
        rw [hf'.2] at hfalse
        contradiction
    · intro f hf
      have hf' := List.mem_filter.mp hf
      apply List.mem_filter.mpr
      refine ⟨?_, hf'.2⟩
      by_cases hmem : f ∈ c₁.facts
      · exact hmem
      · exfalso
        have hblk : f ∈ (c₁.ratio.filter fun g => !(g ∈ c₂.facts)) ++
                      (c₂.ratio.filter fun g => !(g ∈ c₁.facts)) :=
          List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hf'.1, by simp [hmem]⟩))
        have hfalse := hAll f hblk
        rw [hf'.2] at hfalse
        contradiction

/-- 5. Theorem A: Any projected pairwise conflict requires surviving shared opposing-polarity factors. -/
theorem project_conflict_requires_mixed_polarity
    (P : α → Bool) (c₁ c₂ : Case α) (h₁ : Survives P c₁) (h₂ : Survives P c₂)
    (hConf : PairwiseConflict (projectCase P c₁ h₁) (projectCase P c₂ h₂)) :
    (∃ f ∈ c₁.facts, f.side = c₁.outcome ∧ f ∈ c₂.facts ∧ P f.id = true) ∧
    (∃ g ∈ c₂.facts, g.side = c₂.outcome ∧ g ∈ c₁.facts ∧ P g.id = true) ∧
    ¬ PolarDisjoint c₁ c₂ := by
  rcases hConf with ⟨_, h12, h21⟩
  have ⟨f, hfR₁, hPf⟩ := (project_survives_iff P c₁).mp h₁
  have ⟨g, hgR₂, hPg⟩ := (project_survives_iff P c₂).mp h₂
  have hfProj : f ∈ (projectCase P c₁ h₁).ratio := List.mem_filter.mpr ⟨hfR₁, hPf⟩
  have hgProj : g ∈ (projectCase P c₂ h₂).ratio := List.mem_filter.mpr ⟨hgR₂, hPg⟩
  have hfC₂ : f ∈ c₂.facts := (List.mem_filter.mp (h12 f hfProj)).1
  have hgC₁ : g ∈ c₁.facts := (List.mem_filter.mp (h21 g hgProj)).1
  have hfC₁ : f ∈ c₁.facts := c₁.ratio_in_facts f hfR₁
  have hgC₂ : g ∈ c₂.facts := c₂.ratio_in_facts g hgR₂
  have hfSide : f.side = c₁.outcome := c₁.ratio_polarity f hfR₁
  have hgSide : g.side = c₂.outcome := c₂.ratio_polarity g hgR₂
  refine ⟨⟨f, hfC₁, hfSide, hfC₂, hPf⟩, ⟨g, hgC₂, hgSide, hgC₁, hPg⟩, ?_⟩
  rintro (hDisj₁ | hDisj₂)
  · exact hDisj₁ f hfC₁ hfSide hfC₂
  · exact hDisj₂ g hgC₂ hgSide hgC₁

private theorem survives_or_single {α : Type} [DecidableEq α] (P : α → Bool) (a : α) (c : Case α)
    (h : Survives P c) : Survives (fun x => P x || decide (x = a)) c := by
  rcases (project_survives_iff P c).mp h with ⟨f, hf, hPf⟩
  exact (project_survives_iff (fun x => P x || decide (x = a)) c).mpr ⟨f, hf, by simp [hPf]⟩

/-- 6. Corollary A.1: Pure-polarity (ratio-only / singleton-polarity) case bases remain consistent under every projection. -/
theorem singleton_ratios_projection_consistent [DecidableEq α]
    (P : α → Bool) (Γ : CaseBase α)
    (hPure : ∀ c ∈ Γ, ∀ f ∈ c.facts, f.side = c.outcome) :
    Consistent (projectCaseBase P Γ) := by
  intro hInc
  rw [inconsistent_iff_pairwise_conflict] at hInc
  rcases hInc with ⟨p₁, hp₁, p₂, hp₂, hflip, h12, _⟩
  simp only [projectCaseBase, List.mem_filterMap] at hp₁ hp₂
  rcases hp₁ with ⟨c₁, hc₁Γ, hEq₁⟩
  rcases hp₂ with ⟨c₂, hc₂Γ, hEq₂⟩
  by_cases hS₁ : Survives P c₁
  · simp only [hS₁, ↓reduceDIte, Option.some.injEq] at hEq₁
    subst hEq₁
    by_cases hS₂ : Survives P c₂
    · simp only [hS₂, ↓reduceDIte, Option.some.injEq] at hEq₂
      subst hEq₂
      rcases (project_survives_iff P c₁).mp hS₁ with ⟨f, hfR₁, hPf⟩
      have hfProj : f ∈ (projectCase P c₁ hS₁).ratio := List.mem_filter.mpr ⟨hfR₁, hPf⟩
      have hfC₂ : f ∈ c₂.facts := (List.mem_filter.mp (h12 f hfProj)).1
      have hs₁ : f.side = c₁.outcome := c₁.ratio_polarity f hfR₁
      have hs₂ : f.side = c₂.outcome := hPure c₂ hc₂Γ f hfC₂
      have hOut : c₁.outcome = c₂.outcome := hs₁.symm.trans hs₂
      dsimp [projectCase] at hflip
      rw [hOut] at hflip
      cases h : c₂.outcome <;> simp [Side.flip, h] at hflip
    · simp only [hS₂, ↓reduceDIte] at hEq₂
      cases hEq₂
  · simp only [hS₁, ↓reduceDIte] at hEq₁
    cases hEq₁

/-- 7. Theorem N: Admissible ratio conflict exists iff `¬ PolarDisjoint c₁ c₂` (shared opposing factors). -/
theorem project_conflict_exists_iff_shared_opposing_ratios
    (c₁ c₂ : Case α) (hOpp : c₁.outcome = c₂.outcome.flip) :
    (∃ c₁' c₂' : Case α,
      c₁'.facts = c₁.facts ∧ c₁'.outcome = c₁.outcome ∧
      c₂'.facts = c₂.facts ∧ c₂'.outcome = c₂.outcome ∧
      PairwiseConflict c₁' c₂') ↔
    ¬ PolarDisjoint c₁ c₂ := by
  constructor
  · rintro ⟨c₁', c₂', hf₁, ho₁, hf₂, ho₂, _, h12, h21⟩ hDisj
    cases hR₁ : c₁'.ratio with
    | nil => exact c₁'.ratio_nonempty hR₁
    | cons x xs =>
      cases hR₂ : c₂'.ratio with
      | nil => exact c₂'.ratio_nonempty hR₂
      | cons y ys =>
        have hxR : x ∈ c₁'.ratio := by simp [hR₁]
        have hyR : y ∈ c₂'.ratio := by simp [hR₂]
        have hxC₁ : x ∈ c₁.facts := hf₁ ▸ c₁'.ratio_in_facts x hxR
        have hyC₂ : y ∈ c₂.facts := hf₂ ▸ c₂'.ratio_in_facts y hyR
        have hxSide : x.side = c₁.outcome := ho₁ ▸ c₁'.ratio_polarity x hxR
        have hySide : y.side = c₂.outcome := ho₂ ▸ c₂'.ratio_polarity y hyR
        have hxC₂ : x ∈ c₂.facts := hf₂ ▸ h12 x hxR
        have hyC₁ : y ∈ c₁.facts := hf₁ ▸ h21 y hyR
        rcases hDisj with hD₁ | hD₂
        · exact hD₁ x hxC₁ hxSide hxC₂
        · exact hD₂ y hyC₂ hySide hyC₁
  · intro hNotDisj
    have hEx₁ : ∃ f ∈ c₁.facts, f.side = c₁.outcome ∧ f ∈ c₂.facts :=
      Classical.byContradiction fun hNone => by
        apply hNotDisj
        left
        intro f hf hside hf₂
        exact hNone ⟨f, hf, hside, hf₂⟩
    have hEx₂ : ∃ g ∈ c₂.facts, g.side = c₂.outcome ∧ g ∈ c₁.facts :=
      Classical.byContradiction fun hNone => by
        apply hNotDisj
        right
        intro g hg hside hg₁
        exact hNone ⟨g, hg, hside, hg₁⟩
    rcases hEx₁ with ⟨f, hf₁, hfside, hf₂⟩
    rcases hEx₂ with ⟨g, hg₂, hgside, hg₁⟩
    let c₁' : Case α :=
      { name           := c₁.name
        facts          := c₁.facts
        ratio          := [f]
        outcome        := c₁.outcome
        ratio_nonempty := by simp
        ratio_in_facts := fun x hx => by simp at hx; subst hx; exact hf₁
        ratio_polarity := fun x hx => by simp at hx; subst hx; exact hfside }
    let c₂' : Case α :=
      { name           := c₂.name
        facts          := c₂.facts
        ratio          := [g]
        outcome        := c₂.outcome
        ratio_nonempty := by simp
        ratio_in_facts := fun x hx => by simp at hx; subst hx; exact hg₂
        ratio_polarity := fun x hx => by simp at hx; subst hx; exact hgside }
    refine ⟨c₁', c₂', rfl, rfl, rfl, rfl, hOpp, ?_, ?_⟩
    · intro x hx; simp [c₁'] at hx; subst hx; exact hf₂
    · intro x hx; simp [c₂'] at hx; subst hx; exact hg₁

/-- 8. Mutual opposing support immediately induces a pairwise conflict. -/
theorem opposing_support_implies_pairwise_conflict
    (c₁ c₂ : Case α) (hFlip : c₁.outcome = c₂.outcome.flip)
    (hS₁ : Supports c₁ c₂.facts c₁.outcome)
    (hS₂ : Supports c₂ c₁.facts c₂.outcome) :
    PairwiseConflict c₁ c₂ :=
  ⟨hFlip, hS₁.2.1, hS₂.2.1⟩

end FactorProjection

section GainOrderAndGraph

variable {α : Type}

private theorem mem_forSide' {X : Scenario α} {s : Side} {f : Factor α} :
    f ∈ X.forSide s ↔ f ∈ X ∧ f.side = s := by
  simp [Scenario.forSide]

/-- Case `c₁` gains support on `c₂.facts` under projection `P`. -/
def GainEdge (P : α → Bool) (c₁ c₂ : Case α) (h₁ : Survives P c₁) : Prop :=
  ¬ Supports c₁ c₂.facts c₁.outcome ∧
  Supports (projectCase P c₁ h₁) (projectScenario P c₂.facts) c₁.outcome

/-- Theorem D strict-order orientation: `(j, i)` for `.plaintiff` gains, `(i, j)` for `.defendant` gains. -/
def OrientedGainEdge (P : α → Bool) (u v : Case α) : Prop :=
  (∃ h : Survives P v, v.outcome = .plaintiff ∧ GainEdge P v u h) ∨
  (∃ h : Survives P u, u.outcome = .defendant ∧ GainEdge P u v h)

/-- 9. Theorem D: Any gained support edge has nonempty hidden blockers and obeys faithful strict scoring. -/
theorem singleton_support_gain_strict_order [DecidableEq α]
    (P : α → Bool) (c₁ c₂ : Case α) (h₁ : Survives P c₁)
    (hGain : GainEdge P c₁ c₂ h₁)
    (score : Case α → Int)
    (hFaithful : ∀ u v, OrientedGainEdge P u v → score u < score v) :
    relevantDifferences c₁ c₂.facts ≠ [] ∧
    (∀ f ∈ relevantDifferences c₁ c₂.facts, P f.id = false) ∧
    (c₁.outcome = .plaintiff → score c₂ < score c₁) ∧
    (c₁.outcome = .defendant → score c₁ < score c₂) := by
  have hDiffNe : relevantDifferences c₁ c₂.facts ≠ [] := by
    intro hNil
    have hReq : Required [c₁] c₂.facts c₁.outcome :=
      (required_iff_empty_differences [c₁] c₂.facts c₁.outcome).mpr ⟨c₁, List.mem_cons_self, rfl, hNil⟩
    rcases hReq with ⟨c', hc', _, hRX, hOpp⟩
    simp only [List.mem_singleton] at hc'
    subst hc'
    exact hGain.1 ⟨rfl, hRX, hOpp⟩
  have hHidden : ∀ f ∈ relevantDifferences c₁ c₂.facts, P f.id = false :=
    (project_supports_iff_blockers_subset P c₁ c₂.facts h₁).mp hGain.2
  refine ⟨hDiffNe, hHidden, ?_, ?_⟩
  · intro hp
    exact hFaithful c₂ c₁ (Or.inl ⟨h₁, hp, hGain⟩)
  · intro hd
    exact hFaithful c₁ c₂ (Or.inr ⟨h₁, hd, hGain⟩)

/-- 10. Corollary D.1: A same-outcome support gain rules out any verdict-only scoring function. -/
theorem same_outcome_gain_excludes_verdict_score
    (P : α → Bool) (c₁ c₂ : Case α) (h₁ : Survives P c₁)
    (hSame : c₁.outcome = c₂.outcome)
    (hGain : GainEdge P c₁ c₂ h₁)
    (score : Case α → Int)
    (hVerdictOnly : ∀ a b, a.outcome = b.outcome → score a = score b) :
    ¬ (∀ u v, OrientedGainEdge P u v → score u < score v) := by
  intro hFaithful
  have hEq : score c₁ = score c₂ := hVerdictOnly c₁ c₂ hSame
  cases ho : c₁.outcome with
  | plaintiff =>
    have hlt := hFaithful c₂ c₁ (Or.inl ⟨h₁, ho, hGain⟩)
    omega
  | defendant =>
    have hlt := hFaithful c₁ c₂ (Or.inr ⟨h₁, ho, hGain⟩)
    omega

/-- A factor list is exclusive at atom `a` iff it does not contain both polarities of `a`. -/
def ExclusiveAt (fs : List (Factor α)) (a : α) : Prop :=
  ¬ (({ id := a, side := .plaintiff } : Factor α) ∈ fs ∧
     ({ id := a, side := .defendant } : Factor α) ∈ fs)

/-- Canonical plaintiff-oriented 3-valued coordinate level at atom `a`:
    `0` = defendant, `1` = absent, `2` = plaintiff. -/
def factorLevel [DecidableEq α] (fs : List (Factor α)) (a : α) : Fin 3 :=
  if ({ id := a, side := .plaintiff } : Factor α) ∈ fs then ⟨2, by omega⟩
  else if ({ id := a, side := .defendant } : Factor α) ∈ fs then ⟨0, by omega⟩
  else ⟨1, by omega⟩

private theorem factor_eq_of_fields {f : Factor α} {a : α} {s : Side}
    (hid : f.id = a) (hside : f.side = s) :
    f = { id := a, side := s } := by
  cases f
  simp only at hid hside
  subst hid; subst hside; rfl

private theorem factorLevel_plaintiff [DecidableEq α] (fs : List (Factor α)) (a : α)
    (hP : ({ id := a, side := .plaintiff } : Factor α) ∈ fs) :
    factorLevel fs a = ⟨2, by omega⟩ := by
  unfold factorLevel
  rw [if_pos hP]

private theorem factorLevel_defendant [DecidableEq α] (fs : List (Factor α)) (a : α)
    (hEx : ExclusiveAt fs a)
    (hD : ({ id := a, side := .defendant } : Factor α) ∈ fs) :
    factorLevel fs a = ⟨0, by omega⟩ := by
  have hNoP : ({ id := a, side := .plaintiff } : Factor α) ∉ fs :=
    fun hP => hEx ⟨hP, hD⟩
  unfold factorLevel
  rw [if_neg hNoP, if_pos hD]

private theorem factorLevel_lt_two [DecidableEq α] (fs : List (Factor α)) (a : α)
    (hNoP : ({ id := a, side := .plaintiff } : Factor α) ∉ fs) :
    factorLevel fs a < ⟨2, by omega⟩ := by
  unfold factorLevel
  rw [if_neg hNoP]
  by_cases hD : ({ id := a, side := .defendant } : Factor α) ∈ fs
  · rw [if_pos hD]
    exact Nat.zero_lt_two
  · rw [if_neg hD]
    exact Nat.lt_succ_self 1

private theorem factorLevel_gt_zero [DecidableEq α] (fs : List (Factor α)) (a : α)
    (hNoD : ({ id := a, side := .defendant } : Factor α) ∉ fs) :
    ⟨0, by omega⟩ < factorLevel fs a := by
  unfold factorLevel
  by_cases hP : ({ id := a, side := .plaintiff } : Factor α) ∈ fs
  · rw [if_pos hP]
    exact Nat.zero_lt_two
  · rw [if_neg hP, if_neg hNoD]
    exact Nat.zero_lt_one

/-- 11. Conflict gain under a singleton deletion mask hiding `a` witnesses nonempty hidden
    conflict blockers and derives strict `Fin 3` level separation directly from `ExclusiveAt`
    and `conflictBlockers` without assuming any score inequalities. -/
theorem singleton_conflict_gain_strict_order [DecidableEq α]
    (P : α → Bool) (a : α)
    (hSing : ∀ x, P x = false → x = a)
    (c₁ c₂ : Case α) (h₁ : Survives P c₁) (h₂ : Survives P c₂)
    (hNoConf : ¬ PairwiseConflict c₁ c₂)
    (hProjConf : PairwiseConflict (projectCase P c₁ h₁) (projectCase P c₂ h₂))
    (hEx₁ : ExclusiveAt c₁.facts a) (hEx₂ : ExclusiveAt c₂.facts a) :
    conflictBlockers c₁ c₂ ≠ [] ∧
    (∀ f ∈ conflictBlockers c₁ c₂, P f.id = false ∧ f.id = a) ∧
    (c₁.outcome = .plaintiff → factorLevel c₂.facts a < factorLevel c₁.facts a) ∧
    (c₁.outcome = .defendant → factorLevel c₁.facts a < factorLevel c₂.facts a) := by
  have hBlk := (project_conflict_iff_blockers_subset P c₁ c₂ h₁ h₂).mp hProjConf
  have hNe : conflictBlockers c₁ c₂ ≠ [] := by
    intro hNil
    apply hNoConf
    refine ⟨hBlk.1, ?_, ?_⟩
    · intro f hf
      by_cases hmem : f ∈ c₂.facts
      · exact hmem
      · exfalso
        have hm : f ∈ conflictBlockers c₁ c₂ :=
          List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hf, by simp [hmem]⟩))
        rw [hNil] at hm
        cases hm
    · intro f hf
      by_cases hmem : f ∈ c₁.facts
      · exact hmem
      · exfalso
        have hm : f ∈ conflictBlockers c₁ c₂ :=
          List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hf, by simp [hmem]⟩))
        rw [hNil] at hm
        cases hm
  have hAll : ∀ f ∈ conflictBlockers c₁ c₂, P f.id = false ∧ f.id = a :=
    fun f hf => ⟨hBlk.2 f hf, hSing f.id (hBlk.2 f hf)⟩
  have hExBlk : ∃ f, f ∈ conflictBlockers c₁ c₂ := by
    cases hcb : conflictBlockers c₁ c₂ with
    | nil => exact absurd hcb hNe
    | cons x xs => exact ⟨x, List.mem_cons_self⟩
  rcases hExBlk with ⟨f, hf⟩
  have hfid : f.id = a := (hAll f hf).2
  refine ⟨hNe, hAll, ?_, ?_⟩
  · intro hOut
    rcases List.mem_append.mp hf with hf₁ | hf₂
    · have hf' := List.mem_filter.mp hf₁
      have hfR : f ∈ c₁.ratio := hf'.1
      have hNot₂ : f ∉ c₂.facts := by
        have h := hf'.2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact h
      have hfeq : f = { id := a, side := .plaintiff } :=
        factor_eq_of_fields hfid ((c₁.ratio_polarity f hfR).trans hOut)
      have hIn₁ : ({ id := a, side := .plaintiff } : Factor α) ∈ c₁.facts :=
        hfeq ▸ c₁.ratio_in_facts f hfR
      have hOut₂ : ({ id := a, side := .plaintiff } : Factor α) ∉ c₂.facts :=
        hfeq ▸ hNot₂
      rw [factorLevel_plaintiff c₁.facts a hIn₁]
      exact factorLevel_lt_two c₂.facts a hOut₂
    · have hf' := List.mem_filter.mp hf₂
      have hfR : f ∈ c₂.ratio := hf'.1
      have hNot₁ : f ∉ c₁.facts := by
        have h := hf'.2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact h
      have hOut₂ : c₂.outcome = .defendant := by
        have hflip : c₂.outcome = c₁.outcome.flip := by rw [hBlk.1, Side.flip_flip]
        rw [hflip, hOut]; rfl
      have hfeq : f = { id := a, side := .defendant } :=
        factor_eq_of_fields hfid ((c₂.ratio_polarity f hfR).trans hOut₂)
      have hIn₂ : ({ id := a, side := .defendant } : Factor α) ∈ c₂.facts :=
        hfeq ▸ c₂.ratio_in_facts f hfR
      have hOut₁ : ({ id := a, side := .defendant } : Factor α) ∉ c₁.facts :=
        hfeq ▸ hNot₁
      rw [factorLevel_defendant c₂.facts a hEx₂ hIn₂]
      exact factorLevel_gt_zero c₁.facts a hOut₁
  · intro hOut
    rcases List.mem_append.mp hf with hf₁ | hf₂
    · have hf' := List.mem_filter.mp hf₁
      have hfR : f ∈ c₁.ratio := hf'.1
      have hNot₂ : f ∉ c₂.facts := by
        have h := hf'.2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact h
      have hfeq : f = { id := a, side := .defendant } :=
        factor_eq_of_fields hfid ((c₁.ratio_polarity f hfR).trans hOut)
      have hIn₁ : ({ id := a, side := .defendant } : Factor α) ∈ c₁.facts :=
        hfeq ▸ c₁.ratio_in_facts f hfR
      have hOut₂ : ({ id := a, side := .defendant } : Factor α) ∉ c₂.facts :=
        hfeq ▸ hNot₂
      rw [factorLevel_defendant c₁.facts a hEx₁ hIn₁]
      exact factorLevel_gt_zero c₂.facts a hOut₂
    · have hf' := List.mem_filter.mp hf₂
      have hfR : f ∈ c₂.ratio := hf'.1
      have hNot₁ : f ∉ c₁.facts := by
        have h := hf'.2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact h
      have hOut₂ : c₂.outcome = .plaintiff := by
        have hflip : c₂.outcome = c₁.outcome.flip := by rw [hBlk.1, Side.flip_flip]
        rw [hflip, hOut]; rfl
      have hfeq : f = { id := a, side := .plaintiff } :=
        factor_eq_of_fields hfid ((c₂.ratio_polarity f hfR).trans hOut₂)
      have hIn₂ : ({ id := a, side := .plaintiff } : Factor α) ∈ c₂.facts :=
        hfeq ▸ c₂.ratio_in_facts f hfR
      have hOut₁ : ({ id := a, side := .plaintiff } : Factor α) ∉ c₁.facts :=
        hfeq ▸ hNot₁
      rw [factorLevel_plaintiff c₂.facts a hIn₂]
      exact factorLevel_lt_two c₁.facts a hOut₁

/-- 11b. Support gain under a singleton deletion mask hiding `a` derives strict `Fin 3` level
    separation directly from `ExclusiveAt` and `relevantDifferences`. -/
theorem singleton_support_gain_level_order [DecidableEq α]
    (P : α → Bool) (a : α)
    (hSing : ∀ x, P x = false → x = a)
    (c₁ c₂ : Case α) (h₁ : Survives P c₁)
    (hGain : GainEdge P c₁ c₂ h₁)
    (hEx₁ : ExclusiveAt c₁.facts a) (hEx₂ : ExclusiveAt c₂.facts a) :
    relevantDifferences c₁ c₂.facts ≠ [] ∧
    (∀ f ∈ relevantDifferences c₁ c₂.facts, P f.id = false ∧ f.id = a) ∧
    (c₁.outcome = .plaintiff → factorLevel c₂.facts a < factorLevel c₁.facts a) ∧
    (c₁.outcome = .defendant → factorLevel c₁.facts a < factorLevel c₂.facts a) := by
  have hDiffNe : relevantDifferences c₁ c₂.facts ≠ [] := by
    intro hNil
    have hReq : Required [c₁] c₂.facts c₁.outcome :=
      (required_iff_empty_differences [c₁] c₂.facts c₁.outcome).mpr ⟨c₁, List.mem_cons_self, rfl, hNil⟩
    rcases hReq with ⟨c', hc', _, hRX, hOpp⟩
    simp only [List.mem_singleton] at hc'
    subst hc'
    exact hGain.1 ⟨rfl, hRX, hOpp⟩
  have hHidden : ∀ f ∈ relevantDifferences c₁ c₂.facts, P f.id = false :=
    (project_supports_iff_blockers_subset P c₁ c₂.facts h₁).mp hGain.2
  have hAll : ∀ f ∈ relevantDifferences c₁ c₂.facts, P f.id = false ∧ f.id = a :=
    fun f hf => ⟨hHidden f hf, hSing f.id (hHidden f hf)⟩
  have hExDiff : ∃ f, f ∈ relevantDifferences c₁ c₂.facts := by
    cases hd : relevantDifferences c₁ c₂.facts with
    | nil => exact absurd hd hDiffNe
    | cons x xs => exact ⟨x, List.mem_cons_self⟩
  rcases hExDiff with ⟨f, hf⟩
  have hfid : f.id = a := (hAll f hf).2
  refine ⟨hDiffNe, hAll, ?_, ?_⟩
  · intro hOut
    rcases List.mem_append.mp hf with hf₁ | hf₂
    · have hf' := List.mem_filter.mp hf₁
      have hfR : f ∈ c₁.ratio := hf'.1
      have hSide : f.side = .plaintiff := (c₁.ratio_polarity f hfR).trans hOut
      have hNot₂ : f ∉ c₂.facts := by
        intro hmem
        have h := hf'.2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact h (mem_forSide'.mpr ⟨hmem, c₁.ratio_polarity f hfR⟩)
      have hfeq : f = { id := a, side := .plaintiff } := factor_eq_of_fields hfid hSide
      rw [factorLevel_plaintiff c₁.facts a (hfeq ▸ c₁.ratio_in_facts f hfR)]
      exact factorLevel_lt_two c₂.facts a (hfeq ▸ hNot₂)
    · have hf' := List.mem_filter.mp hf₂
      have hfX := mem_forSide'.mp hf'.1
      have hSide : f.side = .defendant := by rw [hfX.2, hOut]; rfl
      have hNot₁ : f ∉ c₁.facts := by
        intro hmem
        have h := hf'.2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact h (mem_forSide'.mpr ⟨hmem, hfX.2⟩)
      have hfeq : f = { id := a, side := .defendant } := factor_eq_of_fields hfid hSide
      rw [factorLevel_defendant c₂.facts a hEx₂ (hfeq ▸ hfX.1)]
      exact factorLevel_gt_zero c₁.facts a (hfeq ▸ hNot₁)
  · intro hOut
    rcases List.mem_append.mp hf with hf₁ | hf₂
    · have hf' := List.mem_filter.mp hf₁
      have hfR : f ∈ c₁.ratio := hf'.1
      have hSide : f.side = .defendant := (c₁.ratio_polarity f hfR).trans hOut
      have hNot₂ : f ∉ c₂.facts := by
        intro hmem
        have h := hf'.2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact h (mem_forSide'.mpr ⟨hmem, c₁.ratio_polarity f hfR⟩)
      have hfeq : f = { id := a, side := .defendant } := factor_eq_of_fields hfid hSide
      rw [factorLevel_defendant c₁.facts a hEx₁ (hfeq ▸ c₁.ratio_in_facts f hfR)]
      exact factorLevel_gt_zero c₂.facts a (hfeq ▸ hNot₂)
    · have hf' := List.mem_filter.mp hf₂
      have hfX := mem_forSide'.mp hf'.1
      have hSide : f.side = .plaintiff := by rw [hfX.2, hOut]; rfl
      have hNot₁ : f ∉ c₁.facts := by
        intro hmem
        have h := hf'.2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact h (mem_forSide'.mpr ⟨hmem, hfX.2⟩)
      have hfeq : f = { id := a, side := .plaintiff } := factor_eq_of_fields hfid hSide
      rw [factorLevel_plaintiff c₂.facts a (hfeq ▸ hfX.1)]
      exact factorLevel_lt_two c₁.facts a (hfeq ▸ hNot₁)

/-- 12. Bridge to `Reinterpretation.lean`: narrowing `ratio` creates new support blockers and strict orientation. -/
theorem restrictive_ratio_enlargement_strict_order_strong [DecidableEq α]
    (c c' c₂ : Case α)
    (hSupp : Supports c c₂.facts c.outcome)
    (hNotSupp : ¬ Supports c' c₂.facts c'.outcome)
    (P : α → Bool) (hSurv' : Survives P c')
    (hGain' : Supports (projectCase P c' hSurv') (projectScenario P c₂.facts) c'.outcome)
    (score : Case α → Int)
    (hFaithful : ∀ u v, OrientedGainEdge P u v → score u < score v) :
    relevantDifferences c c₂.facts = [] ∧
    relevantDifferences c' c₂.facts ≠ [] ∧
    (c'.outcome = .plaintiff → score c₂ < score c') ∧
    (c'.outcome = .defendant → score c' < score c₂) := by
  have hEmpty : relevantDifferences c c₂.facts = [] := by
    rw [relevantDifferences, List.append_eq_nil_iff]
    constructor
    · rw [List.filter_eq_nil_iff]
      intro f hf
      have hfX := hSupp.2.1 f hf
      have hfs := c.ratio_polarity f hf
      simp [mem_forSide'.mpr ⟨hfX, hfs⟩]
    · rw [List.filter_eq_nil_iff]
      intro f hf
      have hf' := mem_forSide'.mp hf
      have hfC := hSupp.2.2 f hf
      simp [mem_forSide'.mpr ⟨hfC, hf'.2⟩]
  have hEdge : GainEdge P c' c₂ hSurv' := ⟨hNotSupp, hGain'⟩
  have hOrd := singleton_support_gain_strict_order P c' c₂ hSurv' hEdge score hFaithful
  exact ⟨hEmpty, hOrd.1, hOrd.2.2.1, hOrd.2.2.2⟩

set_option linter.unusedVariables false in
theorem restrictive_ratio_enlargement_strict_order [DecidableEq α]
    (c c' c₂ : Case α)
    (_hReinterp : RestrictiveReinterpretation c c')
    (hSupp : Supports c c₂.facts c.outcome)
    (hNotSupp : ¬ Supports c' c₂.facts c'.outcome)
    (P : α → Bool) (hSurv' : Survives P c')
    (hGain' : Supports (projectCase P c' hSurv') (projectScenario P c₂.facts) c'.outcome)
    (score : Case α → Int)
    (hFaithful : ∀ u v, OrientedGainEdge P u v → score u < score v) :
    relevantDifferences c c₂.facts = [] ∧
    relevantDifferences c' c₂.facts ≠ [] ∧
    (c'.outcome = .plaintiff → score c₂ < score c') ∧
    (c'.outcome = .defendant → score c' < score c₂) :=
  restrictive_ratio_enlargement_strict_order_strong c c' c₂ hSupp hNotSupp P hSurv' hGain' score hFaithful

/-- 16. Theorem L: Restoring any single factor from `relevantDifferences` breaks gained projected support. -/
theorem support_blocker_iff_single_restore_breaks [DecidableEq α]
    (P : α → Bool) (c : Case α) (X : Scenario α) (a : α)
    (hSurv : Survives P c)
    (hGain : Supports (projectCase P c hSurv) (projectScenario P X) c.outcome) :
    (∃ f ∈ relevantDifferences c X, f.id = a) ↔
      ¬ Supports (projectCase (fun x => P x || decide (x = a)) c (survives_or_single P a c hSurv))
        (projectScenario (fun x => P x || decide (x = a)) X) c.outcome := by
  rw [project_supports_iff_blockers_subset (fun x => P x || decide (x = a)) c X
    (survives_or_single P a c hSurv)]
  have hHidden : ∀ f ∈ relevantDifferences c X, P f.id = false :=
    (project_supports_iff_blockers_subset P c X hSurv).mp hGain
  constructor
  · rintro ⟨f, hf, rfl⟩ hAll
    have hFalse := hAll f hf
    simp at hFalse
  · intro hNotAll
    apply Classical.byContradiction
    intro hNone
    apply hNotAll
    intro f hf
    have hne : f.id ≠ a := fun heq => hNone ⟨f, hf, heq⟩
    simp [hHidden f hf, hne]

end GainOrderAndGraph

section TernaryAndGraphObstructions

/-- Canonical 3-valued scalar state (`-1 < 0 < +1`). -/
inductive TernaryState where
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

/-- Map an integer grade to its canonical `TernaryState`. -/
def ternaryState (v : Int) : TernaryState :=
  if v < 0 then .neg else if 0 < v then .pos else .zero

def TernaryState.toInt : TernaryState → Int
  | .neg  => -1
  | .zero => 0
  | .pos  => 1

def TernaryState.le (a b : TernaryState) : Prop := a.toInt ≤ b.toInt
def TernaryState.lt (a b : TernaryState) : Prop := a.toInt < b.toInt

/-- Two-dimensional ternary square `{-1, 0, +1}^2`. -/
abbrev TernarySquare := TernaryState × TernaryState

def TernarySquare.le (p q : TernarySquare) : Prop :=
  p.1.le q.1 ∧ p.2.le q.2

/-- 13. Theorem E: Any strict 2-edge chain in `TernaryState` uniquely identifies all three states. -/
theorem ternary_strict_chain_identifies_states
    (a b c : TernaryState) (hab : a.lt b) (hbc : b.lt c) :
    a = .neg ∧ b = .zero ∧ c = .pos := by
  cases a <;> cases b <;> cases c <;>
    simp only [TernaryState.lt, TernaryState.toInt] at hab hbc <;>
    first | exact ⟨rfl, rfl, rfl⟩ | omega

/-- 14. Theorem F: Any graph whose edges strictly flip `Side` has 2-edge paths starting and ending on the same side, and oriented `defendant -> plaintiff` graphs admit no 2-edge chains. -/
theorem opposite_outcome_graph_bipartite_ceiling {ι : Type}
    (out : ι → Side) (E : ι → ι → Prop)
    (hBip : ∀ u v, E u v → out u = (out v).flip) :
    (∀ u v w, E u v → E v w → out u = out w) ∧
    ((∀ u v, E u v → out u = .defendant ∧ out v = .plaintiff) →
      ∀ u v w, ¬ (E u v ∧ E v w)) := by
  constructor
  · intro u v w huv hvw
    rw [hBip u v huv, hBip v w hvw, Side.flip_flip]
  · intro hDir u v w ⟨huv, hvw⟩
    have h1 := (hDir u v huv).2
    have h2 := (hDir v w hvw).1
    rw [h1] at h2
    cases h2

/-- 15. Theorem H: A 2-edge chain with differing endpoint outcomes in a same/opposite-labeled graph must cross an opposite-outcome edge. -/
theorem mixed_channel_chain_requires_disagreement_strong {ι : Type}
    (out : ι → Side) (sameEdge oppEdge : ι → ι → Prop)
    (hSame : ∀ u v, sameEdge u v → out u = out v)
    (u v w : ι)
    (huv : sameEdge u v ∨ oppEdge u v)
    (hvw : sameEdge v w ∨ oppEdge v w)
    (hDiff : out u ≠ out w) :
    oppEdge u v ∨ oppEdge v w := by
  rcases huv with hs1 | ho1
  · rcases hvw with hs2 | ho2
    · exact absurd ((hSame u v hs1).trans (hSame v w hs2)) hDiff
    · exact Or.inr ho2
  · exact Or.inl ho1

set_option linter.unusedVariables false in
theorem mixed_channel_chain_requires_disagreement {ι : Type}
    (out : ι → Side) (sameEdge oppEdge : ι → ι → Prop)
    (hSame : ∀ u v, sameEdge u v → out u = out v)
    (hOpp  : ∀ u v, oppEdge u v → out u = (out v).flip)
    (u v w : ι)
    (huv : sameEdge u v ∨ oppEdge u v)
    (hvw : sameEdge v w ∨ oppEdge v w)
    (hDiff : out u ≠ out w) :
    oppEdge u v ∨ oppEdge v w :=
  mixed_channel_chain_requires_disagreement_strong out sameEdge oppEdge hSame u v w huv hvw hDiff

/-- 17. Theorem J: A bidirected edge excludes any strict scalar order embedding. -/
theorem bidirected_pair_excludes_merged {ι : Type}
    (R : ι → ι → Prop) (u v : ι) (huv : R u v) (hvu : R v u)
    (score : ι → Int) :
    ¬ (∀ x y, R x y → score x < score y) := by
  intro hOrd
  have h1 := hOrd u v huv
  have h2 := hOrd v u hvu
  omega

/-- 18. Theorem K: The ternary square `{-1, 0, +1}^2` contains a 3-element antichain. -/
theorem ternary_square_three_antichain :
    let p₁ : TernarySquare := (.pos, .neg)
    let p₂ : TernarySquare := (.zero, .zero)
    let p₃ : TernarySquare := (.neg, .pos)
    ¬ TernarySquare.le p₁ p₂ ∧ ¬ TernarySquare.le p₂ p₁ ∧
    ¬ TernarySquare.le p₁ p₃ ∧ ¬ TernarySquare.le p₃ p₁ ∧
    ¬ TernarySquare.le p₂ p₃ ∧ ¬ TernarySquare.le p₃ p₂ := by
  simp [TernarySquare.le, TernaryState.le, TernaryState.toInt]

private theorem ternary_pigeonhole_four (a₁ a₂ a₃ a₄ : TernaryState) :
    a₁ = a₂ ∨ a₁ = a₃ ∨ a₁ = a₄ ∨ a₂ = a₃ ∨ a₂ = a₄ ∨ a₃ = a₄ := by
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases a₄ <;> decide

private theorem ternary_same_fst_comparable {x : TernaryState} (b₁ b₂ : TernaryState) :
    TernarySquare.le (x, b₁) (x, b₂) ∨ TernarySquare.le (x, b₂) (x, b₁) := by
  cases b₁ <;> cases b₂ <;>
    simp only [TernarySquare.le, TernaryState.le, TernaryState.toInt] <;>
    omega

/-- 19. Theorem K.1: No 4-element antichain exists in `{-1, 0, +1}^2` (maximal antichain width is 3). -/
theorem ternary_square_no_four_antichain (p₁ p₂ p₃ p₄ : TernarySquare) :
    (TernarySquare.le p₁ p₂ ∨ TernarySquare.le p₂ p₁) ∨
    (TernarySquare.le p₁ p₃ ∨ TernarySquare.le p₃ p₁) ∨
    (TernarySquare.le p₁ p₄ ∨ TernarySquare.le p₄ p₁) ∨
    (TernarySquare.le p₂ p₃ ∨ TernarySquare.le p₃ p₂) ∨
    (TernarySquare.le p₂ p₄ ∨ TernarySquare.le p₄ p₂) ∨
    (TernarySquare.le p₃ p₄ ∨ TernarySquare.le p₄ p₃) := by
  rcases p₁ with ⟨a₁, b₁⟩
  rcases p₂ with ⟨a₂, b₂⟩
  rcases p₃ with ⟨a₃, b₃⟩
  rcases p₄ with ⟨a₄, b₄⟩
  rcases ternary_pigeonhole_four a₁ a₂ a₃ a₄ with h | h | h | h | h | h
  · rw [h]; exact Or.inl (ternary_same_fst_comparable b₁ b₂)
  · rw [h]; exact Or.inr (Or.inl (ternary_same_fst_comparable b₁ b₃))
  · rw [h]; exact Or.inr (Or.inr (Or.inl (ternary_same_fst_comparable b₁ b₄)))
  · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inl (ternary_same_fst_comparable b₂ b₃))))
  · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ternary_same_fst_comparable b₂ b₄)))))
  · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ternary_same_fst_comparable b₃ b₄)))))

/-- 20. Theorem M core (middle acquisition): A strict chain `a < b < c` forces middle state `b = .zero` and pins endpoints. -/
theorem identified_middle_zero_acquisition
    (a b c : TernaryState) (hab : a.lt b) (hbc : b.lt c) :
    b = .zero ∧
    (∀ b' : TernaryState, a.lt b' → b'.le c → b' = .zero ∨ b' = .pos) ∧
    (∀ b' : TernaryState, a.le b' → b'.lt c → b' = .neg ∨ b' = .zero) := by
  rcases ternary_strict_chain_identifies_states a b c hab hbc with ⟨rfl, rfl, rfl⟩
  refine ⟨rfl, ?_, ?_⟩
  · intro b' hb' _; cases b' <;> simp [TernaryState.lt, TernaryState.toInt] at hb' ⊢ <;> omega
  · intro b' _ hb'; cases b' <;> simp [TernaryState.lt, TernaryState.toInt] at hb' ⊢ <;> omega

/-- 21. Theorem M core (bipartite zero-neighbor forcing): In a strictly oriented graph, any `.zero` node forces in-neighbors to `.neg` and out-neighbors to `.pos`. -/
theorem bipartite_endpoint_zero_forces_neighbors {ι : Type}
    (E : ι → ι → Prop) (val : ι → TernaryState)
    (hOrd : ∀ u v, E u v → (val u).lt (val v))
    (x : ι) (hx : val x = .zero) :
    (∀ u, E u x → val u = .neg) ∧
    (∀ w, E x w → val w = .pos) := by
  constructor
  · intro u hux
    have hlt := hOrd u x hux
    rw [hx] at hlt
    cases hu : val u <;> simp [TernaryState.lt, TernaryState.toInt, hu] at hlt <;> first | rfl | omega
  · intro w hxw
    have hlt := hOrd x w hxw
    rw [hx] at hlt
    cases hw : val w <;> simp [TernaryState.lt, TernaryState.toInt, hw] at hlt <;> first | rfl | omega

end TernaryAndGraphObstructions

section HornClosureSeparation

variable {α : Type}

/-- Keep predicate corresponding to deleting (hiding) all factor IDs in `H`. -/
def keepOutside [DecidableEq α] (H : List α) : α → Bool :=
  fun a => !(a ∈ H)

/-- Factor IDs of `relevantDifferences c X` (the support blockers of `c` on `X`). -/
def supportBlockers [DecidableEq α] (c : Case α) (X : Scenario α) : List α :=
  (relevantDifferences c X).map Factor.id

/-- List-level set inclusion on factor IDs (`A ⊆ B`). -/
def IDsSubset (A B : List α) : Prop :=
  ∀ a ∈ A, a ∈ B

/-- Executable Boolean subset check on factor-ID lists. -/
def idsSubsetBool [DecidableEq α] (A B : List α) : Bool :=
  A.all fun a => decide (a ∈ B)

/-- Horn-closure predicate for `(Γ, X, s)`: every `s`-precedent in `Γ` whose support blockers
    are hidden by `H` also has its entire ratio hidden by `H`. -/
def HornClosed [DecidableEq α] (Γ : CaseBase α) (X : Scenario α) (s : Side) (H : List α) : Prop :=
  ∀ c ∈ Γ, c.outcome = s →
    IDsSubset (supportBlockers c X) H → IDsSubset (c.ratio.map Factor.id) H

/-- Single clause firing step for Horn closure. -/
def hornFire [DecidableEq α] (X : Scenario α) (s : Side) (acc : List α) (c : Case α) : List α :=
  if (c.outcome == s) && idsSubsetBool (supportBlockers c X) acc then
    acc ++ c.ratio.map Factor.id
  else
    acc

/-- Single Horn-closure firing pass over `Γ` for `(X, s)`. -/
def hornStep [DecidableEq α] (Γ : CaseBase α) (X : Scenario α) (s : Side) (H : List α) : List α :=
  Γ.foldl (hornFire X s) H

/-- Fuel-bounded iteration of `hornStep`. -/
def hornClosureFuel [DecidableEq α] (Γ : CaseBase α) (X : Scenario α) (s : Side) :
    Nat → List α → List α
  | 0, H => H
  | k + 1, H => hornClosureFuel Γ X s k (hornStep Γ X s H)

/-- Finite Horn closure of seed deletion set `H₀` under right-hand clauses `(Γ, X, s)`. -/
def hornClosure [DecidableEq α] (Γ : CaseBase α) (X : Scenario α) (s : Side) (H₀ : List α) :
    List α :=
  hornClosureFuel Γ X s Γ.length H₀

theorem idsSubsetBool_eq_true_iff [DecidableEq α] (A B : List α) :
    idsSubsetBool A B = true ↔ IDsSubset A B := by
  simp [idsSubsetBool, IDsSubset, List.all_eq_true]

private theorem keepOutside_eq_false_iff [DecidableEq α] (H : List α) (a : α) :
    keepOutside H a = false ↔ a ∈ H := by
  simp [keepOutside]

private theorem keepOutside_eq_true_iff [DecidableEq α] (H : List α) (a : α) :
    keepOutside H a = true ↔ a ∉ H := by
  simp [keepOutside]

private theorem idsSubset_supportBlockers_iff [DecidableEq α]
    (c : Case α) (X : Scenario α) (H : List α) :
    IDsSubset (supportBlockers c X) H ↔
      ∀ f ∈ relevantDifferences c X, keepOutside H f.id = false := by
  unfold IDsSubset supportBlockers
  constructor
  · intro hSub f hf
    exact (keepOutside_eq_false_iff H f.id).mpr (hSub f.id (List.mem_map.mpr ⟨f, hf, rfl⟩))
  · intro hAll a ha
    rcases List.mem_map.mp ha with ⟨f, hf, rfl⟩
    exact (keepOutside_eq_false_iff H f.id).mp (hAll f hf)

private theorem not_survives_keepOutside_iff [DecidableEq α]
    (H : List α) (c : Case α) :
    ¬ Survives (keepOutside H) c ↔ IDsSubset (c.ratio.map Factor.id) H := by
  rw [project_survives_iff]
  unfold IDsSubset
  constructor
  · intro hNot a ha
    rcases List.mem_map.mp ha with ⟨f, hf, rfl⟩
    by_cases hmem : f.id ∈ H
    · exact hmem
    · exfalso
      exact hNot ⟨f, hf, (keepOutside_eq_true_iff H f.id).mpr hmem⟩
  · rintro hSub ⟨f, hf, hkeep⟩
    have hmem : f.id ∈ H := hSub f.id (List.mem_map.mpr ⟨f, hf, rfl⟩)
    exact ((keepOutside_eq_true_iff H f.id).mp hkeep) hmem

/-- 25. B.ASTRA.2 (a): Projected non-bindingness is equivalent to Horn closure over support blockers. -/
theorem not_required_projected_iff_horn_closed [DecidableEq α]
    (Γ : CaseBase α) (X : Scenario α) (s : Side) (H : List α) :
    ¬ Required (projectCaseBase (keepOutside H) Γ) (projectScenario (keepOutside H) X) s ↔
      HornClosed Γ X s H := by
  unfold HornClosed
  constructor
  · intro hNotReq c hcΓ hco hBlk
    apply (not_survives_keepOutside_iff H c).mp
    intro hSurv
    have hAll : ∀ f ∈ relevantDifferences c X, keepOutside H f.id = false :=
      (idsSubset_supportBlockers_iff c X H).mp hBlk
    have hSupp := (project_supports_iff_blockers_subset (keepOutside H) c X hSurv).mpr hAll
    apply hNotReq
    refine ⟨projectCase (keepOutside H) c hSurv, ?_, hco, hSupp.2.1, ?_⟩
    · simp only [projectCaseBase, List.mem_filterMap]
      exact ⟨c, hcΓ, by simp [hSurv]⟩
    · rw [← hco]
      exact hSupp.2.2
  · intro hClosed hReq
    rcases hReq with ⟨p, hp, hpo, hRX, hXfp⟩
    simp only [projectCaseBase, List.mem_filterMap] at hp
    rcases hp with ⟨c, hcΓ, hEq⟩
    by_cases hSurv : Survives (keepOutside H) c
    · simp only [hSurv, ↓reduceDIte, Option.some.injEq] at hEq
      subst hEq
      have hco : c.outcome = s := hpo
      have hSupp : Supports (projectCase (keepOutside H) c hSurv)
          (projectScenario (keepOutside H) X) c.outcome :=
        ⟨rfl, hRX, hco.symm ▸ hXfp⟩
      have hAll := (project_supports_iff_blockers_subset (keepOutside H) c X hSurv).mp hSupp
      have hBlk := (idsSubset_supportBlockers_iff c X H).mpr hAll
      have hRatio := hClosed c hcΓ hco hBlk
      exact ((not_survives_keepOutside_iff H c).mpr hRatio) hSurv
    · simp only [hSurv, ↓reduceDIte] at hEq
      cases hEq

private theorem filter_length_le_self {β : Type} (xs : List β) (p : β → Bool) :
    (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;> simp <;> omega

private theorem filter_length_le {β : Type} (xs : List β) (p q : β → Bool)
    (himp : ∀ x ∈ xs, q x = true → p x = true) :
    (xs.filter q).length ≤ (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => himp y (List.mem_cons_of_mem x hy))
    simp only [List.filter_cons]
    cases hq : q x
    · cases hp : p x <;> simp <;> omega
    · have hp : p x = true := himp x List.mem_cons_self hq
      simp [hp]; omega

private theorem filter_length_lt {β : Type} (xs : List β) (p q : β → Bool)
    (himp : ∀ x ∈ xs, q x = true → p x = true)
    (hwit : ∃ x ∈ xs, p x = true ∧ q x = false) :
    (xs.filter q).length < (xs.filter p).length := by
  induction xs with
  | nil =>
    rcases hwit with ⟨x, hx, _⟩
    cases hx
  | cons x xs ih =>
    have himp' : ∀ y ∈ xs, q y = true → p y = true :=
      fun y hy => himp y (List.mem_cons_of_mem x hy)
    rcases hwit with ⟨w, hw, hpw, hqw⟩
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hw with rfl | hws
    · simp only [hpw, hqw, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      have hle := filter_length_le xs p q himp'
      omega
    · have hlt := ih himp' ⟨w, hws, hpw, hqw⟩
      cases hq : q x
      · cases hp : p x <;> simp <;> omega
      · have hp : p x = true := himp x List.mem_cons_self hq
        simp [hp]; omega

private theorem hornFire_mono [DecidableEq α] (X : Scenario α) (s : Side)
    (acc : List α) (c : Case α) :
    IDsSubset acc (hornFire X s acc c) := by
  unfold hornFire IDsSubset
  by_cases hcond : ((c.outcome == s) && idsSubsetBool (supportBlockers c X) acc) = true
  · rw [if_pos hcond]
    intro a ha
    exact List.mem_append.mpr (Or.inl ha)
  · rw [if_neg hcond]
    intro a ha
    exact ha

private theorem hornStep_mono [DecidableEq α] (Γ : CaseBase α) (X : Scenario α)
    (s : Side) (H : List α) :
    IDsSubset H (hornStep Γ X s H) := by
  unfold hornStep
  induction Γ generalizing H with
  | nil => intro a ha; exact ha
  | cons c cs ih =>
    simp only [List.foldl_cons]
    intro a ha
    exact ih (hornFire X s H c) a (hornFire_mono X s H c a ha)

private theorem hornStep_fires_mem [DecidableEq α]
    (Γ : CaseBase α) (X : Scenario α) (s : Side) (H : List α)
    (c : Case α) (hc : c ∈ Γ) (hco : c.outcome = s)
    (hBlk : IDsSubset (supportBlockers c X) H) :
    IDsSubset (c.ratio.map Factor.id) (hornStep Γ X s H) := by
  unfold hornStep
  induction Γ generalizing H with
  | nil => cases hc
  | cons c' cs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hc with rfl | hcs
    · have hcond : ((c.outcome == s) && idsSubsetBool (supportBlockers c X) H) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, idsSubsetBool_eq_true_iff]
        exact ⟨hco, hBlk⟩
      have hfire : hornFire X s H c = H ++ c.ratio.map Factor.id := by
        unfold hornFire
        rw [if_pos hcond]
      rw [hfire]
      intro a ha
      exact hornStep_mono cs X s (H ++ c.ratio.map Factor.id) a
        (List.mem_append.mpr (Or.inr ha))
    · have hBlk' : IDsSubset (supportBlockers c X) (hornFire X s H c') :=
        fun a ha => hornFire_mono X s H c' a (hBlk a ha)
      exact ih (hornFire X s H c') hcs hBlk'

private theorem hornStep_foldl_subset_of_closed [DecidableEq α]
    (Γ Γ' : CaseBase α) (X : Scenario α) (s : Side) (H M : List α)
    (hSubΓ : ∀ c ∈ Γ', c ∈ Γ)
    (hHM : IDsSubset H M) (hClosed : HornClosed Γ X s M) :
    IDsSubset (Γ'.foldl (hornFire X s) H) M := by
  induction Γ' generalizing H with
  | nil => exact hHM
  | cons c cs ih =>
    simp only [List.foldl_cons]
    apply ih (hornFire X s H c) (fun d hd => hSubΓ d (List.mem_cons_of_mem c hd))
    unfold hornFire
    by_cases hcond : ((c.outcome == s) && idsSubsetBool (supportBlockers c X) H) = true
    · rw [if_pos hcond]
      simp only [Bool.and_eq_true, beq_iff_eq, idsSubsetBool_eq_true_iff] at hcond
      have hBlkM : IDsSubset (supportBlockers c X) M :=
        fun a ha => hHM a (hcond.2 a ha)
      have hRatM : IDsSubset (c.ratio.map Factor.id) M :=
        hClosed c (hSubΓ c List.mem_cons_self) hcond.1 hBlkM
      intro a ha
      rcases List.mem_append.mp ha with haH | haR
      · exact hHM a haH
      · exact hRatM a haR
    · rw [if_neg hcond]
      exact hHM

private theorem hornClosureFuel_mono [DecidableEq α] (Γ : CaseBase α) (X : Scenario α)
    (s : Side) (k : Nat) (H : List α) :
    IDsSubset H (hornClosureFuel Γ X s k H) := by
  induction k generalizing H with
  | zero =>
    simp only [hornClosureFuel]
    intro a ha; exact ha
  | succ k ih =>
    simp only [hornClosureFuel]
    intro a ha
    exact ih (hornStep Γ X s H) a (hornStep_mono Γ X s H a ha)

private theorem hornClosureFuel_subset_of_closed [DecidableEq α]
    (Γ : CaseBase α) (X : Scenario α) (s : Side) (k : Nat) (H M : List α)
    (hHM : IDsSubset H M) (hClosed : HornClosed Γ X s M) :
    IDsSubset (hornClosureFuel Γ X s k H) M := by
  induction k generalizing H with
  | zero =>
    simp only [hornClosureFuel]
    exact hHM
  | succ k ih =>
    simp only [hornClosureFuel]
    exact ih (hornStep Γ X s H)
      (hornStep_foldl_subset_of_closed Γ Γ X s H M (fun _ hc => hc) hHM hClosed)

private def unfiredCount [DecidableEq α] (Γ : CaseBase α) (s : Side) (H : List α) : Nat :=
  (Γ.filter fun c => (c.outcome == s) && !(idsSubsetBool (c.ratio.map Factor.id) H)).length

private theorem hornClosureFuel_closed [DecidableEq α]
    (Γ : CaseBase α) (X : Scenario α) (s : Side) (k : Nat) (H : List α)
    (hFuel : unfiredCount Γ s H ≤ k) :
    HornClosed Γ X s (hornClosureFuel Γ X s k H) := by
  induction k generalizing H with
  | zero =>
    simp only [hornClosureFuel]
    have hZero : unfiredCount Γ s H = 0 := by omega
    intro c hcΓ hco _
    by_cases hRat : IDsSubset (c.ratio.map Factor.id) H
    · exact hRat
    · exfalso
      have hPred : ((c.outcome == s) && !(idsSubsetBool (c.ratio.map Factor.id) H)) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
        refine ⟨hco, ?_⟩
        cases hb : idsSubsetBool (c.ratio.map Factor.id) H
        · rfl
        · exact absurd ((idsSubsetBool_eq_true_iff _ _).mp hb) hRat
      have hMem : c ∈ Γ.filter (fun c => (c.outcome == s) && !(idsSubsetBool (c.ratio.map Factor.id) H)) :=
        List.mem_filter.mpr ⟨hcΓ, hPred⟩
      have hPos : 0 < (Γ.filter fun c => (c.outcome == s) && !(idsSubsetBool (c.ratio.map Factor.id) H)).length := by
        cases hf : Γ.filter (fun c => (c.outcome == s) && !(idsSubsetBool (c.ratio.map Factor.id) H)) with
        | nil => rw [hf] at hMem; cases hMem
        | cons _ _ => simp
      unfold unfiredCount at hZero
      omega
  | succ k ih =>
    by_cases hAlready : HornClosed Γ X s H
    · have hSubM : IDsSubset (hornClosureFuel Γ X s (k + 1) H) H :=
        hornClosureFuel_subset_of_closed Γ X s (k + 1) H H (fun _ ha => ha) hAlready
      have hSupM : IDsSubset H (hornClosureFuel Γ X s (k + 1) H) :=
        hornClosureFuel_mono Γ X s (k + 1) H
      intro c hcΓ hco hBlk
      have hBlkH : IDsSubset (supportBlockers c X) H :=
        fun a ha => hSubM a (hBlk a ha)
      have hRatH : IDsSubset (c.ratio.map Factor.id) H :=
        hAlready c hcΓ hco hBlkH
      exact fun a ha => hSupM a (hRatH a ha)
    · simp only [hornClosureFuel]
      have hWit : ∃ c ∈ Γ, c.outcome = s ∧
          IDsSubset (supportBlockers c X) H ∧ ¬ IDsSubset (c.ratio.map Factor.id) H := by
        apply Classical.byContradiction
        intro hNone
        apply hAlready
        intro c hcΓ hco hBlk
        apply Classical.byContradiction
        intro hNotRat
        exact hNone ⟨c, hcΓ, hco, hBlk, hNotRat⟩
      rcases hWit with ⟨w, hwΓ, hwo, hwBlk, hwNotRat⟩
      have hMono : IDsSubset H (hornStep Γ X s H) := hornStep_mono Γ X s H
      have hFired : IDsSubset (w.ratio.map Factor.id) (hornStep Γ X s H) :=
        hornStep_fires_mem Γ X s H w hwΓ hwo hwBlk
      have hLt : unfiredCount Γ s (hornStep Γ X s H) < unfiredCount Γ s H := by
        unfold unfiredCount
        apply filter_length_lt Γ
        · intro c _ hq
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hq ⊢
          refine ⟨hq.1, ?_⟩
          cases hb : idsSubsetBool (c.ratio.map Factor.id) H
          · rfl
          · exfalso
            have hSubH := (idsSubsetBool_eq_true_iff _ _).mp hb
            have hSubNext : IDsSubset (c.ratio.map Factor.id) (hornStep Γ X s H) :=
              fun a ha => hMono a (hSubH a ha)
            have hTrue := (idsSubsetBool_eq_true_iff _ _).mpr hSubNext
            rw [hq.2] at hTrue
            cases hTrue
        · refine ⟨w, hwΓ, ?_, ?_⟩
          · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
            refine ⟨hwo, ?_⟩
            cases hb : idsSubsetBool (w.ratio.map Factor.id) H
            · rfl
            · exact absurd ((idsSubsetBool_eq_true_iff _ _).mp hb) hwNotRat
          · have hTrue := (idsSubsetBool_eq_true_iff _ _).mpr hFired
            simp [hTrue]
      exact ih (hornStep Γ X s H) (by omega)

/-- 26. B.ASTRA.2 (b): For any left-hand witness `c_L`, `H_star := hornClosure Γ_R X s (supportBlockers c_L X)`
    is the unique inclusion-minimum deletion set containing `supportBlockers c_L X` that disables `Γ_R`;
    a distinguishing deletion set for `c_L` exists iff `c_L` survives `H_star`; and `H_star` minimizes every
    inclusion-isotone cost. -/
theorem hornClosure_sound_and_minimal [DecidableEq α]
    (Γ_R : CaseBase α) (X : Scenario α) (s : Side) (c_L : Case α) :
    let H_star := hornClosure Γ_R X s (supportBlockers c_L X)
    IDsSubset (supportBlockers c_L X) H_star ∧
    ¬ Required (projectCaseBase (keepOutside H_star) Γ_R) (projectScenario (keepOutside H_star) X) s ∧
    (∀ H : List α,
      IDsSubset (supportBlockers c_L X) H →
      ¬ Required (projectCaseBase (keepOutside H) Γ_R) (projectScenario (keepOutside H) X) s →
      IDsSubset H_star H) ∧
    (∀ H' : List α,
      IDsSubset (supportBlockers c_L X) H' →
      ¬ Required (projectCaseBase (keepOutside H') Γ_R) (projectScenario (keepOutside H') X) s →
      (∀ H : List α,
        IDsSubset (supportBlockers c_L X) H →
        ¬ Required (projectCaseBase (keepOutside H) Γ_R) (projectScenario (keepOutside H) X) s →
        IDsSubset H' H) →
      ∀ a, a ∈ H' ↔ a ∈ H_star) ∧
    ((∃ H : List α, ∃ hS : Survives (keepOutside H) c_L,
        Supports (projectCase (keepOutside H) c_L hS) (projectScenario (keepOutside H) X) c_L.outcome ∧
        ¬ Required (projectCaseBase (keepOutside H) Γ_R) (projectScenario (keepOutside H) X) s) ↔
      Survives (keepOutside H_star) c_L) ∧
    (∀ (cost : List α → Int),
      (∀ A B, IDsSubset A B → cost A ≤ cost B) →
      ∀ H : List α,
        (∃ hS : Survives (keepOutside H) c_L,
          Supports (projectCase (keepOutside H) c_L hS) (projectScenario (keepOutside H) X) c_L.outcome ∧
          ¬ Required (projectCaseBase (keepOutside H) Γ_R) (projectScenario (keepOutside H) X) s) →
        cost H_star ≤ cost H) := by
  dsimp only
  let H_star := hornClosure Γ_R X s (supportBlockers c_L X)
  have hSeed : IDsSubset (supportBlockers c_L X) H_star :=
    hornClosureFuel_mono Γ_R X s Γ_R.length (supportBlockers c_L X)
  have hClosed : HornClosed Γ_R X s H_star :=
    hornClosureFuel_closed Γ_R X s Γ_R.length (supportBlockers c_L X)
      (filter_length_le_self Γ_R _)
  have hDisables : ¬ Required (projectCaseBase (keepOutside H_star) Γ_R)
      (projectScenario (keepOutside H_star) X) s :=
    (not_required_projected_iff_horn_closed Γ_R X s H_star).mpr hClosed
  have hMin : ∀ H : List α,
      IDsSubset (supportBlockers c_L X) H →
      ¬ Required (projectCaseBase (keepOutside H) Γ_R) (projectScenario (keepOutside H) X) s →
      IDsSubset H_star H := by
    intro H hSubH hNotReqH
    have hClosedH := (not_required_projected_iff_horn_closed Γ_R X s H).mp hNotReqH
    exact hornClosureFuel_subset_of_closed Γ_R X s Γ_R.length (supportBlockers c_L X) H
      hSubH hClosedH
  refine ⟨hSeed, hDisables, hMin, ?_, ?_, ?_⟩
  · intro H' hSub' hNotReq' hMin' a
    exact ⟨fun ha => hMin' H_star hSeed hDisables a ha, fun ha => hMin H' hSub' hNotReq' a ha⟩
  · constructor
    · rintro ⟨H, hS, hSupp, hNotReq⟩
      have hBlkH : IDsSubset (supportBlockers c_L X) H :=
        (idsSubset_supportBlockers_iff c_L X H).mpr
          ((project_supports_iff_blockers_subset (keepOutside H) c_L X hS).mp hSupp)
      have hSub : IDsSubset H_star H := hMin H hBlkH hNotReq
      rcases (project_survives_iff (keepOutside H) c_L).mp hS with ⟨f, hf, hkeep⟩
      refine (project_survives_iff (keepOutside H_star) c_L).mpr ⟨f, hf, ?_⟩
      exact (keepOutside_eq_true_iff H_star f.id).mpr
        (fun hm => ((keepOutside_eq_true_iff H f.id).mp hkeep) (hSub f.id hm))
    · intro hS
      refine ⟨H_star, hS, ?_, hDisables⟩
      exact (project_supports_iff_blockers_subset (keepOutside H_star) c_L X hS).mpr
        ((idsSubset_supportBlockers_iff c_L X H_star).mp hSeed)
  · rintro cost hIso H ⟨hS, hSupp, hNotReq⟩
    have hBlkH : IDsSubset (supportBlockers c_L X) H :=
      (idsSubset_supportBlockers_iff c_L X H).mpr
        ((project_supports_iff_blockers_subset (keepOutside H) c_L X hS).mp hSupp)
    exact hIso H_star H (hMin H hBlkH hNotReq)

/-- 27. B.ASTRA.2 case-base separation: a projection making `s` required by `Γ_L` but not `Γ_R`
    exists iff some `s`-precedent `c_L ∈ Γ_L` survives its Horn closure against `Γ_R`. -/
theorem hornClosure_distinguishes_caseBases [DecidableEq α]
    (Γ_L Γ_R : CaseBase α) (X : Scenario α) (s : Side) :
    (∃ H : List α,
      Required (projectCaseBase (keepOutside H) Γ_L) (projectScenario (keepOutside H) X) s ∧
      ¬ Required (projectCaseBase (keepOutside H) Γ_R) (projectScenario (keepOutside H) X) s) ↔
    ∃ c_L ∈ Γ_L, c_L.outcome = s ∧
      Survives (keepOutside (hornClosure Γ_R X s (supportBlockers c_L X))) c_L := by
  constructor
  · rintro ⟨H, ⟨p, hp, hpo, hRX, hXfp⟩, hNotReqR⟩
    simp only [projectCaseBase, List.mem_filterMap] at hp
    rcases hp with ⟨c_L, hcL, hEq⟩
    by_cases hS : Survives (keepOutside H) c_L
    · simp only [hS, ↓reduceDIte, Option.some.injEq] at hEq
      subst hEq
      have hco : c_L.outcome = s := hpo
      have hSupp : Supports (projectCase (keepOutside H) c_L hS)
          (projectScenario (keepOutside H) X) c_L.outcome :=
        ⟨rfl, hRX, hco.symm ▸ hXfp⟩
      have hSound := hornClosure_sound_and_minimal Γ_R X s c_L
      exact ⟨c_L, hcL, hco, hSound.2.2.2.2.1.mp ⟨H, hS, hSupp, hNotReqR⟩⟩
    · simp only [hS, ↓reduceDIte] at hEq
      cases hEq
  · rintro ⟨c_L, hcL, hco, hSurv⟩
    have hSound := hornClosure_sound_and_minimal Γ_R X s c_L
    rcases hSound.2.2.2.2.1.mpr hSurv with ⟨H, hS, hSupp, hNotReqR⟩
    refine ⟨H, ?_, hNotReqR⟩
    refine ⟨projectCase (keepOutside H) c_L hS, ?_, hco, hSupp.2.1, ?_⟩
    · simp only [projectCaseBase, List.mem_filterMap]
      exact ⟨c_L, hcL, by simp [hS]⟩
    · rw [← hco]
      exact hSupp.2.2


section Fiber
variable [DecidableEq α]

def reqHidden (Γ : CaseBase α) (X : Scenario α) (s : Side) (H : List α) :=
  Required (projectCaseBase (keepOutside H) Γ) (projectScenario (keepOutside H) X) s

theorem required_intersection (Γ : CaseBase α) (X : Scenario α) (s : Side)
    (H K : List α) (h : reqHidden Γ X s (H.filter fun a => decide (a ∈ K))) :
    reqHidden Γ X s H ∨ reqHidden Γ X s K := by
  apply Classical.byContradiction
  intro hn
  apply (not_required_projected_iff_horn_closed Γ X s _).mpr _ h
  intro c hc ho hb a ha
  have hh := (not_required_projected_iff_horn_closed Γ X s H).mp (fun z => hn (.inl z))
  have hk := (not_required_projected_iff_horn_closed Γ X s K).mp (fun z => hn (.inr z))
  exact List.mem_filter.mpr ⟨hh c hc ho (fun b h' => (List.mem_filter.mp (hb b h')).1) a ha,
    decide_eq_true (hk c hc ho (fun b h' => of_decide_eq_true
      (List.mem_filter.mp (hb b h')).2) a ha)⟩

private def pc : Case Nat :=
  { name := "p", outcome := .plaintiff, facts := [⟨0,.plaintiff⟩,⟨3,.defendant⟩]
    ratio := [⟨0,.plaintiff⟩], ratio_nonempty := by decide
    ratio_in_facts := by decide
    ratio_polarity := by decide }

private def dc (n : Nat) : Case Nat :=
  { name := "d", outcome := .defendant, facts := [⟨0,.plaintiff⟩,⟨n,.defendant⟩,⟨3,.defendant⟩]
    ratio := [⟨n,.defendant⟩,⟨3,.defendant⟩], ratio_nonempty := by simp
    ratio_in_facts := by simp [SubFactors]
    ratio_polarity := by simp }

def paraProbe (H : List Nat) : Prop :=
  ParaForced (projectCaseBase (keepOutside H) [pc,dc 1,dc 2])
    (projectScenario (keepOutside H) pc.facts) .plaintiff

theorem para_intersection_refuted :
    ¬ paraProbe [1] ∧ ¬ paraProbe [2] ∧ paraProbe [] := by
  unfold paraProbe
  decide

private def projectedPlaintiff (Γ : CaseBase Nat) (H : List Nat) :=
  projectCaseBase (keepOutside H) Γ

private def plaintiffQuery (H : List Nat) := projectScenario (keepOutside H) pc.facts

/-- One mask kills the only supporting ratio; the other introduces a conflict. -/
theorem para_two_case_refutation :
    let Γ := [pc, dc 1]
    ¬ ParaForced (projectedPlaintiff Γ [0]) (plaintiffQuery [0]) .plaintiff ∧
    ¬ ParaForced (projectedPlaintiff Γ [1]) (plaintiffQuery [1]) .plaintiff ∧
    ParaForced (projectedPlaintiff Γ []) (plaintiffQuery []) .plaintiff := by decide

/-- A base of length at most one cannot contain opposite-outcome undercutters. -/
theorem para_flat_of_length_le_one (Γ : CaseBase α) (h : Γ.length ≤ 1)
    (X : Scenario α) (s : Side) : ParaForced Γ X s ↔ Required Γ X s := by
  apply paraForced_conservative_extension
  intro hi
  obtain ⟨a,ha,b,hb,conf⟩ := (inconsistent_iff_pairwise_conflict Γ).mp hi
  cases Γ with
  | nil => simp at ha
  | cons c cs =>
    cases cs with
    | nil =>
      simp only [List.mem_singleton] at ha hb
      subst a
      subst b
      have he := conf.1
      cases ho : c.outcome <;> simp [ho,Side.flip] at he
    | cons => simp at h

/-- The three-case control preserves a flat plaintiff witness in both projections. -/
theorem three_case_flat_survives :
    (∃ c ∈ projectedPlaintiff [pc,dc 1,dc 2] [1], Supports c (plaintiffQuery [1]) .plaintiff) ∧
    (∃ c ∈ projectedPlaintiff [pc,dc 1,dc 2] [2], Supports c (plaintiffQuery [2]) .plaintiff) := by
  decide

def dualIDs (X : Scenario α) : List α :=
  ((X.map Factor.id).eraseDups).filter fun a =>
    decide ((⟨a,.plaintiff⟩ : Factor α) ∈ X ∧ (⟨a,.defendant⟩ : Factor α) ∈ X)

private theorem fresh_head (Γ : CaseBase α) (X : Scenario α) (s : Side)
    (H : List α) (a : α) (ha : a ∈ hornStep Γ X s H) (hn : a ∉ H) :
    (⟨a,s⟩ : Factor α) ∈ X := by
  induction Γ generalizing H with
  | nil => exact False.elim (hn ha)
  | cons c cs ih =>
    by_cases h : a ∈ hornFire X s H c
    · unfold hornFire at h
      split at h
      next he =>
        simp only [Bool.and_eq_true] at he
        obtain ⟨ho,hb⟩ := he
        obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ((List.mem_append.mp h).resolve_left hn)
        have hs := (c.ratio_polarity f hf).trans (eq_of_beq ho)
        have hx : f ∈ X.forSide c.outcome := by
          apply Decidable.byContradiction
          intro hmiss
          exact hn ((idsSubsetBool_eq_true_iff _ _).mp hb f.id
            (List.mem_map.mpr ⟨f,List.mem_append.mpr (.inl
              (List.mem_filter.mpr ⟨hf,by simp [hmiss]⟩)),rfl⟩))
        rw [← hs]
        exact (mem_forSide.mp hx).1
      next => exact False.elim (hn h)
    · exact ih _ ha h

private theorem dual_blocker (c : Case α) (X : Scenario α) (a : α)
    (hb : a ∈ supportBlockers c X)
    (hx : (⟨a,c.outcome⟩ : Factor α) ∈ X) : a ∈ dualIDs X := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
  rcases List.mem_append.mp hf with h | h
  · obtain ⟨hr,hn⟩ := List.mem_filter.mp h
    have hs := c.ratio_polarity f hr
    rw [← hs] at hx
    have hm : f ∈ X.forSide c.outcome := mem_forSide.mpr ⟨hx,hs⟩
    simp [hm] at hn
  · have ⟨hm,hs⟩ := mem_forSide.mp (List.mem_filter.mp h).1
    have he : (⟨f.id,c.outcome.flip⟩ : Factor α) ∈ X := by rw [← hs]; exact hm
    refine List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩
    · exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨f,hm,rfl⟩)
    · cases h : c.outcome <;> rw [h] at hx he
      · exact ⟨hx,he⟩
      · exact ⟨he,hx⟩

private theorem step_closed_or_dual (Γ : CaseBase α) (X : Scenario α) (s : Side)
    (H : List α) (h : ∀ a ∈ dualIDs X, a ∈ hornStep Γ X s H → a ∈ H) :
    HornClosed Γ X s (hornStep Γ X s H) := by
  intro c hc ho hb
  apply hornStep_fires_mem Γ X s H c hc ho
  intro a ha
  by_cases hm : a ∈ H
  · exact hm
  · exact h a (dual_blocker c X a ha (ho.symm ▸ fresh_head Γ X s H a (hb a ha) hm)) (hb a ha)

theorem hornFuel_dual_bound (Γ : CaseBase α) (X : Scenario α) (s : Side)
    (H : List α) (k : Nat)
    (hk : ((dualIDs X).filter fun a => decide (a ∉ H)).length ≤ k) :
    HornClosed Γ X s (hornClosureFuel Γ X s (k+1) H) := by
  induction k generalizing H with
  | _ =>
    rw [hornClosureFuel]
    by_cases h : ¬ ∃ a ∈ dualIDs X, a ∈ hornStep Γ X s H ∧ a ∉ H
    · have hc := step_closed_or_dual Γ X s H (fun a hd he =>
        Decidable.byContradiction (fun hn => h ⟨a,hd,he,hn⟩))
      intro c hm ho hb a ha
      exact hornClosureFuel_mono Γ X s _ _ a (hc c hm ho (fun x hx =>
        hornClosureFuel_subset_of_closed Γ X s _ _ _ (fun _ e => e) hc x (hb x hx)) a ha)
    · obtain ⟨a,hd,he,hn⟩ := Classical.byContradiction h
      have lt := filter_length_lt (dualIDs X) (fun x => decide (x ∉ H))
        (fun x => decide (x ∉ hornStep Γ X s H))
        (fun x _ hx => decide_eq_true (fun hz =>
          (of_decide_eq_true hx) (hornStep_mono Γ X s H x hz)))
        ⟨a,hd,by simp [hn],by simp [he]⟩
      first | omega | apply_assumption; omega

theorem horn_exclusive_one (Γ : CaseBase α) (X : Scenario α) (s : Side)
    (H : List α) (hex : ∀ a, ExclusiveAt X a) :
    HornClosed Γ X s (hornStep Γ X s H) := by
  apply step_closed_or_dual
  intro a ha
  exact False.elim (hex a (of_decide_eq_true (List.mem_filter.mp ha).2))


theorem horn_bounded_exact (Γ : CaseBase α) (X : Scenario α) (s : Side) (H : List α)
    (a : α) :
    a ∈ hornClosure Γ X s H ↔
    a ∈ hornClosureFuel Γ X s ((dualIDs X).length + 1) H := by
  have h := hornFuel_dual_bound Γ X s H _ (List.length_filter_le _ _)
  have g := hornClosureFuel_closed Γ X s Γ.length H (filter_length_le_self Γ _)
  exact ⟨hornClosureFuel_subset_of_closed Γ X s _ _ _
    (hornClosureFuel_mono Γ X s _ H) h a,
    hornClosureFuel_subset_of_closed Γ X s _ _ _ (hornClosureFuel_mono Γ X s _ H) g a⟩

private theorem step_origin (Γ : CaseBase α) (X : Scenario α) (s : Side)
    (H : List α) (a : α) (ha : a ∈ hornStep Γ X s H) (hn : a ∉ H) :
    ∃ c ∈ Γ, c.outcome = s ∧ IDsSubset (supportBlockers c X) (hornStep Γ X s H) ∧
      a ∈ c.ratio.map Factor.id := by
  induction Γ generalizing H with
  | nil => exact False.elim (hn ha)
  | cons c cs ih =>
    by_cases hm : a ∈ hornFire X s H c
    · unfold hornFire at hm
      split at hm
      next he =>
        simp only [Bool.and_eq_true,beq_iff_eq,idsSubsetBool_eq_true_iff] at he
        exact ⟨c,List.mem_cons_self,he.1,fun b hb =>
          hornStep_mono (c::cs) X s H b (he.2 b hb),(List.mem_append.mp hm).resolve_left hn⟩
      next => exact False.elim (hn hm)
    · obtain ⟨d,hd,r⟩ := ih _ ha hm
      exact ⟨d,List.mem_cons.mpr (.inr hd),r⟩

theorem horn_exclusive_formula (Γ : CaseBase α) (X : Scenario α) (s : Side)
    (H : List α) (hex : ∀ a, ExclusiveAt X a) (a : α) :
    a ∈ hornClosure Γ X s H ↔ a ∈ H ∨
      ((⟨a,s⟩ : Factor α) ∈ X ∧ ∃ c ∈ Γ, c.outcome = s ∧
        IDsSubset (supportBlockers c X) H ∧ a ∈ c.ratio.map Factor.id) := by
  have g := hornClosureFuel_closed Γ X s Γ.length H (filter_length_le_self Γ _)
  have he := hornClosureFuel_mono Γ X s Γ.length H
  constructor
  · intro ha
    by_cases hm : a ∈ H
    · exact .inl hm
    have hs := hornClosureFuel_subset_of_closed Γ X s Γ.length H _
      (hornStep_mono Γ X s H) (horn_exclusive_one Γ X s H hex) a ha
    obtain ⟨c,hc,ho,hb,hr⟩ := step_origin Γ X s H a hs hm
    refine .inr ⟨fresh_head Γ X s H a hs hm,c,hc,ho,?_,hr⟩
    intro b h
    apply Decidable.byContradiction
    intro hn
    have hd := dual_blocker c X b h (ho.symm ▸ fresh_head Γ X s H b (hb b h) hn)
    exact hex b (of_decide_eq_true (List.mem_filter.mp hd).2)
  · rintro (ha | ⟨_,c,hc,ho,hb,hr⟩)
    · exact he a ha
    · exact g c hc ho (fun b h => he b (hb b h)) a hr

theorem horn_moore {ι : Type} (Γ : CaseBase α) (X : Scenario α) (s : Side)
    (F : ι → List α) (H : List α) (meet : ∀ a, a ∈ H ↔ ∀ i, a ∈ F i)
    (h : ∀ i, ¬ reqHidden Γ X s (F i)) : ¬ reqHidden Γ X s H := by
  apply (not_required_projected_iff_horn_closed Γ X s H).mpr
  intro c hc ho hb a ha
  exact (meet a).mpr fun i => (not_required_projected_iff_horn_closed Γ X s (F i)).mp
    (h i) c hc ho (fun b he => (meet b).mp (hb b he) i) a ha

/- The descending case order witnesses sharpness for the sequential evaluator. -/
private def tag (s : Side) (i : Nat) : Factor Nat := ⟨i,s⟩

private def chainQuery (m : Nat) : Scenario Nat :=
  ((List.range (m+1)).map (tag .plaintiff)) ++ ((List.range m).map (tag .defendant))

private theorem chain_p {m j : Nat} (hj : j ≤ m) :
    tag .plaintiff j ∈ chainQuery m := by
  apply List.mem_append.mpr
  exact .inl (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)

private theorem chain_d {m j : Nat} :
    tag .defendant j ∈ chainQuery m ↔ j < m := by
  simp [chainQuery, tag, List.mem_map]

private def chainCase (m j : Nat) : Case Nat where
  name := "chain"
  outcome := .plaintiff
  ratio := [tag .plaintiff j]
  facts := tag .plaintiff j :: ((chainQuery m).forSide .defendant).filter
    (fun f => decide (f.id + 1 ≠ j))
  ratio_nonempty := by simp
  ratio_in_facts := by simp [SubFactors]
  ratio_polarity := by simp [tag]

private def chainBase (m : Nat) : Nat → CaseBase Nat
  | 0 => []
  | n+1 => chainCase m n :: chainBase m n

private theorem chain_body {m j a : Nat} (hj : j ≤ m) :
    a ∈ supportBlockers (chainCase m j) (chainQuery m) ↔ a+1 = j := by
  have hp : tag .plaintiff j ∈ (chainQuery m).forSide .plaintiff :=
    mem_forSide.mpr ⟨chain_p hj,rfl⟩
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    rcases List.mem_append.mp hf with h | h
    · obtain ⟨hh,hn⟩ := List.mem_filter.mp h
      simp [chainCase] at hh
      subst f
      simp [chainCase,hp] at hn
    · obtain ⟨hx,hn⟩ := List.mem_filter.mp h
      apply Decidable.byContradiction
      intro hne
      have hfacts : f ∈ (chainCase m j).facts :=
        List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨hx,decide_eq_true hne⟩))
      have he := mem_forSide.mpr ⟨hfacts,(mem_forSide.mp hx).2⟩
      simp [he] at hn
  · intro h
    have ha : a < m := by omega
    have hx := mem_forSide.mpr (And.intro (chain_d.mpr ha)
      (rfl : (tag .defendant a).side = .defendant))
    apply List.mem_map.mpr
    refine ⟨tag .defendant a,List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hx,?_⟩)),rfl⟩
    simp [chainCase, mem_forSide, tag, h]

private def Prefix (H : List Nat) (n : Nat) := ∀ a, a ∈ H ↔ a < n

private theorem chain_pass {m n : Nat} (hn : n ≤ m+1) (H : List Nat) (t : Nat)
    (pref : Prefix H t) :
    Prefix (hornStep (chainBase m n) (chainQuery m) .plaintiff H) (if t < n then t+1 else t) := by
  induction n generalizing H t with
  | zero => simpa [chainBase,hornStep] using pref
  | succ n ih =>
    have hn' : n ≤ m := by omega
    have he : idsSubsetBool (supportBlockers (chainCase m n) (chainQuery m)) H = true ↔ n ≤ t := by
      rw [idsSubsetBool_eq_true_iff]
      constructor
      · intro hb
        cases n with
        | zero => omega
        | succ j =>
          have := (pref j).mp (hb j ((chain_body hn').mpr rfl))
          omega
      · intro h a ha
        have := (chain_body hn').mp ha
        exact (pref a).mpr (by omega)
    change Prefix (hornStep (chainBase m n) _ _ (hornFire _ _ H (chainCase m n))) _
    by_cases h : n ≤ t
    · have fire : hornFire (chainQuery m) .plaintiff H (chainCase m n) = H ++ [n] := by
        unfold hornFire
        rw [he.mpr h]
        rfl
      rw [fire]
      let u := if n = t then t+1 else t
      have hu : Prefix (H ++ [n]) u := by
        intro a
        simp only [List.mem_append,List.mem_singleton,pref a]
        dsimp [u]
        split <;> omega
      have eqn : (if u < n then u+1 else u) = (if t < n+1 then t+1 else t) := by
        dsimp [u]
        split <;> split <;> split <;> omega
      rw [← eqn]
      exact ih (by omega) _ _ hu
    · have off := Bool.eq_false_iff.mpr (fun hb => h (he.mp hb))
      have fire : hornFire (chainQuery m) .plaintiff H (chainCase m n) = H := by
        simp [hornFire,off]
      rw [fire]
      simpa [show t < n by omega, show t < n+1 by omega] using ih (by omega) H t pref

private theorem chain_fuel (m k t : Nat) (H : List Nat) (pref : Prefix H t) (h : t+k ≤ m+1) :
    Prefix (hornClosureFuel (chainBase m (m+1)) (chainQuery m) .plaintiff k H) (t+k) := by
  induction k generalizing t H with
  | zero => simpa [hornClosureFuel] using pref
  | succ k ih =>
    have step := chain_pass (m := m) (n := m+1) (Nat.le_refl _) H t pref
    have ht : t < m+1 := by omega
    simp only [if_pos ht] at step
    rw [show t + (k + 1) = (t+1)+k by omega]
    exact ih (t+1) _ step (by omega)

/-- Exactly the IDs below m are dual. The final head first appears on pass m+1. -/
theorem horn_fuel_sharp (m : Nat) :
    ∃ (Γ : CaseBase Nat) (X : Scenario Nat),
      (∀ a, a ∈ dualIDs X ↔ a < m) ∧
      m ∉ hornClosureFuel Γ X .plaintiff m [] ∧
      m ∈ hornClosureFuel Γ X .plaintiff (m+1) [] := by
  refine ⟨chainBase m (m+1),chainQuery m,?_,?_,?_⟩
  · intro a
    constructor
    · intro h
      exact chain_d.mp (of_decide_eq_true (List.mem_filter.mp h).2).2
    · intro h
      have hp := chain_p (Nat.le_of_lt h)
      exact List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,hp,rfl⟩),
        decide_eq_true ⟨hp,chain_d.mpr h⟩⟩
  · have he := chain_fuel m m 0 [] (by intro a; simp) (by omega) m
    simpa using he
  · have he := chain_fuel m (m+1) 0 [] (by intro a; simp) (by omega) m
    simpa using he

end Fiber

end HornClosureSeparation

section GradedProjection
open PrecedentLean.Dimensions

/-- Projection hides a whole dimension, including its ratio tests and opposing cap.
A precedent with no visible ratio test drops out. -/
def gradedRequired {δ : Type} (Γ : List (ModDimCase δ)) (X : DimScenario δ)
    (s : Side) (hidden : δ → Prop) : Prop :=
  ∃ c ∈ Γ, c.outcome = s ∧ (∃ st ∈ c.ratio, ¬ hidden st.dim) ∧
    (∀ st ∈ c.ratio, ¬ hidden st.dim → X.satisfies st) ∧
    (∀ d, ¬ hidden d → (c.oppBound d).outweighs s (X d))

def gradedBlocker {δ : Type} (c : ModDimCase δ) (X : DimScenario δ) (d : δ) : Prop :=
  (∃ st ∈ c.ratio, st.dim = d ∧ ¬ X.satisfies st) ∨
    ¬ (c.oppBound d).outweighs c.outcome (X d)

theorem graded_empty_iff {δ : Type} (Γ : List (ModDimCase δ)) (X : DimScenario δ) (s : Side) :
    gradedRequired Γ X s (fun _ => False) ↔ ModDimRequired Γ X s := by
  constructor
  · rintro ⟨c,hc,hs,_,hr,hb⟩
    exact ⟨c,hc,hs,fun st h => hr st h id,fun d => hb d id⟩
  · rintro ⟨c,hc,hs,hr,hb⟩
    obtain ⟨st,hst⟩ := List.exists_mem_of_ne_nil c.ratio c.ratio_nonempty
    exact ⟨c,hc,hs,⟨st,hst,id⟩,fun st h _ => hr st h,fun d _ => hb d⟩

theorem graded_not_required_iff_closed {δ : Type} (Γ : List (ModDimCase δ))
    (X : DimScenario δ) (s : Side) (H : δ → Prop) :
    ¬ gradedRequired Γ X s H ↔
      ∀ c ∈ Γ, c.outcome = s → (∀ d, gradedBlocker c X d → H d) →
        ∀ st ∈ c.ratio, H st.dim := by
  classical
  constructor
  · intro hn c hc hs hb st hst
    apply Classical.byContradiction
    intro hv
    apply hn
    refine ⟨c,hc,hs,⟨st,hst,hv⟩,?_,?_⟩
    · intro q hq hvisible
      exact Classical.byContradiction (fun fail => hvisible (hb _ (.inl ⟨q,hq,rfl,fail⟩)))
    · intro d hd
      subst s
      exact Classical.byContradiction (fun fail => hd (hb d (.inr fail)))
  · rintro closed ⟨c,hc,hs,⟨st,hst,hv⟩,hr,ho⟩
    apply hv
    apply closed c hc hs _ st hst
    intro d hb
    apply Classical.byContradiction
    intro hd
    rcases hb with ⟨q,hq,rfl,fail⟩ | fail
    · exact fail (hr q hq hd)
    · exact fail (hs.symm ▸ ho d hd)

theorem graded_moore {δ ι : Type} (Γ : List (ModDimCase δ)) (X : DimScenario δ)
    (s : Side) (F : ι → δ → Prop) (h : ∀ i, ¬ gradedRequired Γ X s (F i)) :
    ¬ gradedRequired Γ X s (fun d => ∀ i, F i d) := by
  apply (graded_not_required_iff_closed ..).mpr
  intro c hc hs hb st hst i
  exact (graded_not_required_iff_closed ..).mp (h i) c hc hs (fun d b => hb d b i) st hst

end GradedProjection

section BitProjectionRefinement

/-- Bitmask projection onto a mask `keepMask`. -/
@[inline] def bitProjectMask (keepMask m : UInt64) : UInt64 :=
  m &&& keepMask

/-- Bit-packed scenario projection onto `keepMask`. -/
@[inline] def bitProjectScenario (keepMask : UInt64) (X : BitScenario) : BitScenario :=
  { pMask := bitProjectMask keepMask X.pMask
    dMask := bitProjectMask keepMask X.dMask }

/-- Bit-packed case projection onto `keepMask`. -/
@[inline] def bitProjectCase (keepMask : UInt64) (c : BitCase) : BitCase :=
  { pMask     := bitProjectMask keepMask c.pMask
    dMask     := bitProjectMask keepMask c.dMask
    ratioMask := bitProjectMask keepMask c.ratioMask
    outcome   := c.outcome }

/-- Bit-packed Theorem B support blockers `b(c, X)` in `UInt64`. -/
@[inline] def bitSupportBlockers (c : BitCase) (X : BitScenario) : UInt64 :=
  (c.ratioMask &&& ~~~(X.maskFor c.outcome)) |||
  (X.maskFor c.outcome.flip &&& ~~~(c.factsFor c.outcome.flip))

/-- Bit-packed conflict blockers between two `BitCase`s in `UInt64`. -/
@[inline] def bitConflictBlockers (c₁ c₂ : BitCase) : UInt64 :=
  (c₁.ratioMask &&& ~~~(c₂.factsFor c₁.outcome)) |||
  (c₂.ratioMask &&& ~~~(c₁.factsFor c₂.outcome))

private theorem factsFor_encodeCase {α : Type} [BitIndex α] (c : Case α) (s : Side) :
    (encodeCase c).factsFor s = encodeSideMask c.facts s := by
  cases s <;> rfl

private theorem maskFor_encodeScenario {α : Type} [BitIndex α] (X : Scenario α) (s : Side) :
    (encodeScenario X).maskFor s = encodeSideMask X s := by
  cases s <;> rfl

private theorem encodeSideMask_project {α : Type} [BitIndex α]
    (P : α → Bool) (keepMask : UInt64)
    (hP : ∀ a : α, hasBit keepMask (BitIndex.toFin a) = P a)
    (fs : List (Factor α)) (s : Side) :
    bitProjectMask keepMask (encodeSideMask fs s) = encodeSideMask (projectFactors P fs) s := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let fi : Fin 64 := ⟨i, hi⟩
  change hasBit (bitProjectMask keepMask (encodeSideMask fs s)) fi =
    hasBit (encodeSideMask (projectFactors P fs) s) fi
  apply Bool.eq_iff_iff.mpr
  simp only [bitProjectMask, hasBit_and, Bool.and_eq_true, encodeSideMask_hasBit, projectFactors,
    List.mem_filter]
  constructor
  · rintro ⟨⟨f, hf, hfs, hfi⟩, hk⟩
    refine ⟨f, ⟨hf, ?_⟩, hfs, hfi⟩
    rw [← hP f.id, hfi]
    exact hk
  · rintro ⟨f, ⟨hf, hfP⟩, hfs, hfi⟩
    refine ⟨⟨f, hf, hfs, hfi⟩, ?_⟩
    rw [← hfi, hP f.id]
    exact hfP

/-- 22. Bitmask projection commutes with `encodeScenario` and `encodeCase`. -/
theorem mask_projection_commutes_encode {α : Type} [BitIndex α]
    (P : α → Bool) (keepMask : UInt64)
    (hP : ∀ a : α, hasBit keepMask (BitIndex.toFin a) = P a)
    (X : Scenario α) (c : Case α) (hSurv : Survives P c) :
    bitProjectScenario keepMask (encodeScenario X) = encodeScenario (projectScenario P X) ∧
    bitProjectCase keepMask (encodeCase c) = encodeCase (projectCase P c hSurv) := by
  constructor
  · unfold bitProjectScenario encodeScenario projectScenario
    simp only [encodeSideMask_project P keepMask hP]
  · unfold bitProjectCase encodeCase projectCase
    simp only [encodeSideMask_project P keepMask hP]

/-- 23. Exact refinement: `bitSupportBlockers` agrees bit-for-bit with `relevantDifferences`. -/
theorem bitSupportBlockers_refines {α : Type} [BitIndex α]
    (c : Case α) (X : Scenario α) (i : Fin 64) :
    hasBit (bitSupportBlockers (encodeCase c) (encodeScenario X)) i = true ↔
      ∃ f ∈ relevantDifferences c X, BitIndex.toFin f.id = i := by
  unfold bitSupportBlockers relevantDifferences
  simp only [factsFor_encodeCase, maskFor_encodeScenario,
    hasBit_or, hasBit_and, hasBit_not, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  dsimp only [encodeCase]
  rw [encodeSideMask_hasBit, encodeSideMask_hasBit]
  constructor
  · rintro (⟨⟨f, hfR, hfs, hfi⟩, hnot⟩ | ⟨⟨f, hfX, hfs, hfi⟩, hnot⟩)
    · refine ⟨f, List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hfR, ?_⟩)), hfi⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hmem
      have hX := (List.mem_filter.mp hmem).1
      have hbit : hasBit (encodeSideMask X c.outcome) i = true :=
        (encodeSideMask_hasBit X c.outcome i).mpr ⟨f, hX, hfs, hfi⟩
      rw [hnot] at hbit
      contradiction
    · refine ⟨f, List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hfX, beq_iff_eq.mpr hfs⟩, ?_⟩)), hfi⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hmem
      have hC := (List.mem_filter.mp hmem).1
      have hbit : hasBit (encodeSideMask c.facts c.outcome.flip) i = true :=
        (encodeSideMask_hasBit c.facts c.outcome.flip i).mpr ⟨f, hC, hfs, hfi⟩
      rw [hnot] at hbit
      contradiction
  · rintro ⟨f, hf, hfi⟩
    rcases List.mem_append.mp hf with hf1 | hf2
    · left
      have hf' := List.mem_filter.mp hf1
      have hnot : f ∉ X.forSide c.outcome := by
        have h := hf'.2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact h
      refine ⟨⟨f, hf'.1, c.ratio_polarity f hf'.1, hfi⟩, ?_⟩
      cases hb : hasBit (encodeSideMask X c.outcome) i
      · rfl
      · exfalso
        rcases (encodeSideMask_hasBit X c.outcome i).mp hb with ⟨g, hgX, hgs, hgi⟩
        have hid : g.id = f.id := BitIndex.toFin_injective (hgi.trans hfi.symm)
        have hgf : g = f := by
          cases g; cases f
          simp only at hid hgs
          subst hid
          have hfs := c.ratio_polarity _ hf'.1
          rw [hgs, ← hfs]
        exact hnot (List.mem_filter.mpr ⟨hgf ▸ hgX, beq_iff_eq.mpr (c.ratio_polarity f hf'.1)⟩)
    · right
      have hf' := List.mem_filter.mp hf2
      have hfX := List.mem_filter.mp hf'.1
      have hfs : f.side = c.outcome.flip := beq_iff_eq.mp hfX.2
      have hnot : f ∉ c.facts.forSide c.outcome.flip := by
        have h := hf'.2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact h
      refine ⟨⟨f, hfX.1, hfs, hfi⟩, ?_⟩
      cases hb : hasBit (encodeSideMask c.facts c.outcome.flip) i
      · rfl
      · exfalso
        rcases (encodeSideMask_hasBit c.facts c.outcome.flip i).mp hb with ⟨g, hgC, hgs, hgi⟩
        have hid : g.id = f.id := BitIndex.toFin_injective (hgi.trans hfi.symm)
        have hgf : g = f := by
          cases g; cases f
          simp only at hid hgs hfs
          subst hid; rw [hgs, ← hfs]
        exact hnot (List.mem_filter.mpr ⟨hgf ▸ hgC, beq_iff_eq.mpr hfs⟩)

/-- 24. Exact refinement: `bitConflictBlockers` agrees bit-for-bit with `conflictBlockers`. -/
theorem bitConflictBlockers_refines {α : Type} [BitIndex α]
    (c₁ c₂ : Case α) (i : Fin 64) :
    hasBit (bitConflictBlockers (encodeCase c₁) (encodeCase c₂)) i = true ↔
      ∃ f ∈ conflictBlockers c₁ c₂, BitIndex.toFin f.id = i := by
  unfold bitConflictBlockers conflictBlockers
  simp only [factsFor_encodeCase, hasBit_or, hasBit_and, hasBit_not,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  dsimp only [encodeCase]
  rw [encodeSideMask_hasBit, encodeSideMask_hasBit]
  constructor
  · rintro (⟨⟨f, hf₁, hfs, hfi⟩, hnot⟩ | ⟨⟨f, hf₂, hfs, hfi⟩, hnot⟩)
    · refine ⟨f, List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hf₁, ?_⟩)), hfi⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hmem
      have hbit : hasBit (encodeSideMask c₂.facts c₁.outcome) i = true :=
        (encodeSideMask_hasBit c₂.facts c₁.outcome i).mpr ⟨f, hmem, hfs, hfi⟩
      rw [hnot] at hbit
      contradiction
    · refine ⟨f, List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hf₂, ?_⟩)), hfi⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hmem
      have hbit : hasBit (encodeSideMask c₁.facts c₂.outcome) i = true :=
        (encodeSideMask_hasBit c₁.facts c₂.outcome i).mpr ⟨f, hmem, hfs, hfi⟩
      rw [hnot] at hbit
      contradiction
  · rintro ⟨f, hf, hfi⟩
    rcases List.mem_append.mp hf with hf1 | hf2
    · left
      have hf' := List.mem_filter.mp hf1
      have hnot : f ∉ c₂.facts := by
        have h := hf'.2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact h
      refine ⟨⟨f, hf'.1, c₁.ratio_polarity f hf'.1, hfi⟩, ?_⟩
      cases hb : hasBit (encodeSideMask c₂.facts c₁.outcome) i
      · rfl
      · exfalso
        rcases (encodeSideMask_hasBit c₂.facts c₁.outcome i).mp hb with ⟨g, hg₂, hgs, hgi⟩
        have hid : g.id = f.id := BitIndex.toFin_injective (hgi.trans hfi.symm)
        have hgf : g = f := by
          cases g; cases f
          simp only at hid hgs
          subst hid
          have hfs := c₁.ratio_polarity _ hf'.1
          rw [hgs, ← hfs]
        exact hnot (hgf ▸ hg₂)
    · right
      have hf' := List.mem_filter.mp hf2
      have hnot : f ∉ c₁.facts := by
        have h := hf'.2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact h
      refine ⟨⟨f, hf'.1, c₂.ratio_polarity f hf'.1, hfi⟩, ?_⟩
      cases hb : hasBit (encodeSideMask c₁.facts c₂.outcome) i
      · rfl
      · exfalso
        rcases (encodeSideMask_hasBit c₁.facts c₂.outcome i).mp hb with ⟨g, hg₁, hgs, hgi⟩
        have hid : g.id = f.id := BitIndex.toFin_injective (hgi.trans hfi.symm)
        have hgf : g = f := by
          cases g; cases f
          simp only at hid hgs
          subst hid
          have hfs := c₂.ratio_polarity _ hf'.1
          rw [hgs, ← hfs]
        exact hnot (hgf ▸ hg₁)

/-- Bitmask-to-list refinement relation: bit `i` is set iff some ID in `H` encodes to `i`. -/
def MaskRefines {α : Type} [BitIndex α] (H : List α) (m : UInt64) : Prop :=
  ∀ i : Fin 64, hasBit m i = true ↔ ∃ a ∈ H, BitIndex.toFin a = i

/-- Single bitwise Horn-closure firing step for one encoded right-hand case. -/
@[inline] def bitHornFire (X : BitScenario) (s : Side) (acc : UInt64) (c : BitCase) : UInt64 :=
  if (c.outcome == s) && maskSub (bitSupportBlockers c X) acc then
    acc ||| c.ratioMask
  else
    acc

/-- Single bitwise Horn-closure firing pass over encoded right-hand cases `Γ`. -/
def bitHornStep (Γ : List BitCase) (X : BitScenario) (s : Side) (hMask : UInt64) : UInt64 :=
  Γ.foldl (bitHornFire X s) hMask

/-- Fuel-bounded bitwise Horn closure with early fixed-point exit. -/
def bitHornClosureFuel (Γ : List BitCase) (X : BitScenario) (s : Side) : Nat → UInt64 → UInt64
  | 0, hMask => hMask
  | k + 1, hMask =>
    let next := bitHornStep Γ X s hMask
    if next == hMask then hMask else bitHornClosureFuel Γ X s k next

/-- Executable `UInt64` Horn closure of deletion mask `seed` under encoded `(Γ, X, s)`. -/
def bitHornClosure (Γ : List BitCase) (X : BitScenario) (s : Side) (seed : UInt64) : UInt64 :=
  bitHornClosureFuel Γ X s Γ.length seed

/-- Executable `UInt64` check: does encoded case `c` survive deletion mask `hMask`? -/
@[inline] def bitSurvivesDelete (hMask : UInt64) (c : BitCase) : Bool :=
  (c.ratioMask &&& ~~~hMask) != 0

/-- Executable `UInt64` minimum distinguishing mask for witness `c_L` against `Γ_R`, if any. -/
def bitWitnessClosure (Γ_R : List BitCase) (X : BitScenario) (s : Side) (c_L : BitCase) :
    Option UInt64 :=
  let hStar := bitHornClosure Γ_R X s (bitSupportBlockers c_L X)
  if bitSurvivesDelete hStar c_L then some hStar else none

private theorem encodeCase_ratioMask_hasBit {α : Type} [BitIndex α]
    (c : Case α) (i : Fin 64) :
    hasBit (encodeCase c).ratioMask i = true ↔
      ∃ f ∈ c.ratio, BitIndex.toFin f.id = i := by
  dsimp only [encodeCase]
  rw [encodeSideMask_hasBit]
  constructor
  · rintro ⟨f, hf, _, hfi⟩; exact ⟨f, hf, hfi⟩
  · rintro ⟨f, hf, hfi⟩; exact ⟨f, hf, c.ratio_polarity f hf, hfi⟩

private theorem maskRefines_supportBlockers {α : Type} [BitIndex α]
    (c : Case α) (X : Scenario α) :
    MaskRefines (supportBlockers c X) (bitSupportBlockers (encodeCase c) (encodeScenario X)) := by
  intro i
  rw [bitSupportBlockers_refines]
  unfold supportBlockers
  constructor
  · rintro ⟨f, hf, hfi⟩
    exact ⟨f.id, List.mem_map.mpr ⟨f, hf, rfl⟩, hfi⟩
  · rintro ⟨a, ha, hai⟩
    rcases List.mem_map.mp ha with ⟨f, hf, rfl⟩
    exact ⟨f, hf, hai⟩

private theorem maskSub_supportBlockers_eq_idsSubsetBool {α : Type} [BitIndex α]
    (c : Case α) (X : Scenario α) (H : List α) (hMask : UInt64)
    (hRef : MaskRefines H hMask) :
    maskSub (bitSupportBlockers (encodeCase c) (encodeScenario X)) hMask =
      idsSubsetBool (supportBlockers c X) H := by
  apply Bool.eq_iff_iff.mpr
  rw [maskSub_iff_bit_imp, idsSubsetBool_eq_true_iff]
  have hBlkRef := maskRefines_supportBlockers c X
  constructor
  · intro hImp a ha
    have hbit : hasBit (bitSupportBlockers (encodeCase c) (encodeScenario X)) (BitIndex.toFin a) = true :=
      (hBlkRef (BitIndex.toFin a)).mpr ⟨a, ha, rfl⟩
    have hm := hImp (BitIndex.toFin a) hbit
    rcases (hRef (BitIndex.toFin a)).mp hm with ⟨b, hbH, hbi⟩
    exact (BitIndex.toFin_injective hbi) ▸ hbH
  · intro hSub i hi
    rcases (hBlkRef i).mp hi with ⟨a, ha, hai⟩
    exact (hRef i).mpr ⟨a, hSub a ha, hai⟩

private theorem bitHornFire_refines {α : Type} [BitIndex α]
    (X : Scenario α) (s : Side) (H : List α) (hMask : UInt64) (c : Case α)
    (hRef : MaskRefines H hMask) :
    MaskRefines (hornFire X s H c) (bitHornFire (encodeScenario X) s hMask (encodeCase c)) := by
  unfold hornFire bitHornFire
  have hSubEq := maskSub_supportBlockers_eq_idsSubsetBool c X H hMask hRef
  have hOutEq : (encodeCase c).outcome = c.outcome := rfl
  rw [hOutEq, hSubEq]
  by_cases hcond : ((c.outcome == s) && idsSubsetBool (supportBlockers c X) H) = true
  · rw [if_pos hcond, if_pos hcond]
    intro i
    rw [hasBit_or, Bool.or_eq_true, hRef i, encodeCase_ratioMask_hasBit c i]
    constructor
    · rintro (⟨a, haH, hai⟩ | ⟨f, hfR, hfi⟩)
      · exact ⟨a, List.mem_append.mpr (Or.inl haH), hai⟩
      · exact ⟨f.id, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨f, hfR, rfl⟩)), hfi⟩
    · rintro ⟨a, ha, hai⟩
      rcases List.mem_append.mp ha with haH | haR
      · exact Or.inl ⟨a, haH, hai⟩
      · rcases List.mem_map.mp haR with ⟨f, hfR, rfl⟩
        exact Or.inr ⟨f, hfR, hai⟩
  · rw [if_neg hcond, if_neg hcond]
    exact hRef

private theorem bitHornStep_refines {α : Type} [BitIndex α]
    (Γ : CaseBase α) (X : Scenario α) (s : Side) (H : List α) (hMask : UInt64)
    (hRef : MaskRefines H hMask) :
    MaskRefines (hornStep Γ X s H)
      (bitHornStep (Γ.map encodeCase) (encodeScenario X) s hMask) := by
  unfold hornStep bitHornStep
  induction Γ generalizing H hMask with
  | nil =>
    simp only [List.map_nil, List.foldl_nil]
    exact hRef
  | cons c cs ih =>
    simp only [List.map_cons, List.foldl_cons]
    exact ih (hornFire X s H c) (bitHornFire (encodeScenario X) s hMask (encodeCase c))
      (bitHornFire_refines X s H hMask c hRef)

private theorem bitHornClosureFuel_refines_const {α : Type} [BitIndex α]
    (Γ : CaseBase α) (X : Scenario α) (s : Side) (k : Nat)
    (H : List α) (hMask : UInt64)
    (hFix : bitHornStep (Γ.map encodeCase) (encodeScenario X) s hMask = hMask)
    (hRef : MaskRefines H hMask) :
    MaskRefines (hornClosureFuel Γ X s k H) hMask := by
  induction k generalizing H with
  | zero =>
    simp only [hornClosureFuel]
    exact hRef
  | succ k ih =>
    simp only [hornClosureFuel]
    have hNext := bitHornStep_refines Γ X s H hMask hRef
    rw [hFix] at hNext
    exact ih (hornStep Γ X s H) hNext

private theorem bitHornClosureFuel_refines {α : Type} [BitIndex α]
    (Γ : CaseBase α) (X : Scenario α) (s : Side) (k : Nat)
    (H : List α) (hMask : UInt64) (hRef : MaskRefines H hMask) :
    MaskRefines (hornClosureFuel Γ X s k H)
      (bitHornClosureFuel (Γ.map encodeCase) (encodeScenario X) s k hMask) := by
  induction k generalizing H hMask with
  | zero =>
    simp only [hornClosureFuel, bitHornClosureFuel]
    exact hRef
  | succ k ih =>
    simp only [hornClosureFuel, bitHornClosureFuel]
    by_cases hEq : (bitHornStep (Γ.map encodeCase) (encodeScenario X) s hMask == hMask) = true
    · rw [if_pos hEq]
      have hFix : bitHornStep (Γ.map encodeCase) (encodeScenario X) s hMask = hMask :=
        beq_iff_eq.mp hEq
      have hNext := bitHornStep_refines Γ X s H hMask hRef
      rw [hFix] at hNext
      exact bitHornClosureFuel_refines_const Γ X s k (hornStep Γ X s H) hMask hFix hNext
    · rw [if_neg hEq]
      exact ih (hornStep Γ X s H) (bitHornStep (Γ.map encodeCase) (encodeScenario X) s hMask)
        (bitHornStep_refines Γ X s H hMask hRef)

private theorem uint64_ne_zero_iff_exists_hasBit (m : UInt64) :
    (m != 0) = true ↔ ∃ i : Fin 64, hasBit m i = true := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    apply Classical.byContradiction
    intro hNone
    apply hne
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change hasBit m ⟨i, hi⟩ = hasBit 0 ⟨i, hi⟩
    rw [hasBit_zero]
    cases hb : hasBit m ⟨i, hi⟩
    · rfl
    · exact absurd ⟨⟨i, hi⟩, hb⟩ hNone
  · rintro ⟨i, hi⟩ h0
    subst h0
    rw [hasBit_zero] at hi
    cases hi

/-- 28. Exact refinement: executable `UInt64` `bitHornClosure` agrees bit-for-bit with `hornClosure`. -/
theorem bitHornClosure_refines {α : Type} [BitIndex α]
    (Γ : CaseBase α) (X : Scenario α) (s : Side) (H₀ : List α) (seed : UInt64)
    (hSeed : MaskRefines H₀ seed) :
    MaskRefines (hornClosure Γ X s H₀)
      (bitHornClosure (Γ.map encodeCase) (encodeScenario X) s seed) := by
  unfold hornClosure bitHornClosure
  rw [List.length_map]
  exact bitHornClosureFuel_refines Γ X s Γ.length H₀ seed hSeed

/-- 29. Exact refinement: bitwise deletion survival matches `Survives (keepOutside H)`. -/
theorem bitSurvivesDelete_iff {α : Type} [BitIndex α]
    (H : List α) (hMask : UInt64) (hRef : MaskRefines H hMask) (c : Case α) :
    bitSurvivesDelete hMask (encodeCase c) = true ↔ Survives (keepOutside H) c := by
  unfold bitSurvivesDelete
  rw [uint64_ne_zero_iff_exists_hasBit, project_survives_iff]
  constructor
  · rintro ⟨i, hi⟩
    rw [hasBit_and, hasBit_not, Bool.and_eq_true, Bool.not_eq_true'] at hi
    rcases (encodeCase_ratioMask_hasBit c i).mp hi.1 with ⟨f, hfR, hfi⟩
    refine ⟨f, hfR, ?_⟩
    unfold keepOutside
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hmem
    have hbit : hasBit hMask i = true := (hRef i).mpr ⟨f.id, hmem, hfi⟩
    rw [hi.2] at hbit
    cases hbit
  · rintro ⟨f, hfR, hkeep⟩
    refine ⟨BitIndex.toFin f.id, ?_⟩
    rw [hasBit_and, hasBit_not, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · exact (encodeCase_ratioMask_hasBit c _).mpr ⟨f, hfR, rfl⟩
    · cases hb : hasBit hMask (BitIndex.toFin f.id)
      · rfl
      · exfalso
        rcases (hRef _).mp hb with ⟨a, haH, hai⟩
        have hid : a = f.id := BitIndex.toFin_injective hai
        subst hid
        unfold keepOutside at hkeep
        simp [haH] at hkeep

/-- 30. Exact refinement: `bitWitnessClosure` returns the bit-exact minimum distinguishing mask iff
    `c_L` survives its Horn closure against `Γ_R`. -/
theorem bitWitnessClosure_refines {α : Type} [BitIndex α]
    (Γ_R : CaseBase α) (X : Scenario α) (s : Side) (c_L : Case α) :
    let H_star := hornClosure Γ_R X s (supportBlockers c_L X)
    let bStar := bitHornClosure (Γ_R.map encodeCase) (encodeScenario X) s
      (bitSupportBlockers (encodeCase c_L) (encodeScenario X))
    (bitWitnessClosure (Γ_R.map encodeCase) (encodeScenario X) s (encodeCase c_L) = some bStar ∧
      MaskRefines H_star bStar ∧
      Survives (keepOutside H_star) c_L) ∨
    (bitWitnessClosure (Γ_R.map encodeCase) (encodeScenario X) s (encodeCase c_L) = none ∧
      ¬ Survives (keepOutside H_star) c_L) := by
  dsimp only
  let H_star := hornClosure Γ_R X s (supportBlockers c_L X)
  let bStar := bitHornClosure (Γ_R.map encodeCase) (encodeScenario X) s
    (bitSupportBlockers (encodeCase c_L) (encodeScenario X))
  have hRef : MaskRefines H_star bStar :=
    bitHornClosure_refines Γ_R X s (supportBlockers c_L X)
      (bitSupportBlockers (encodeCase c_L) (encodeScenario X))
      (maskRefines_supportBlockers c_L X)
  have hSurvIff := bitSurvivesDelete_iff H_star bStar hRef c_L
  unfold bitWitnessClosure
  dsimp only
  by_cases hb : bitSurvivesDelete bStar (encodeCase c_L) = true
  · left
    have hEq : (if bitSurvivesDelete bStar (encodeCase c_L) = true then some bStar else none) = some bStar :=
      if_pos hb
    exact ⟨hEq, hRef, hSurvIff.mp hb⟩
  · right
    have hEq : (if bitSurvivesDelete bStar (encodeCase c_L) = true then some bStar else none) = none :=
      if_neg hb
    exact ⟨hEq, fun hS => hb (hSurvIff.mpr hS)⟩

end BitProjectionRefinement

end PrecedentLean.Projection
