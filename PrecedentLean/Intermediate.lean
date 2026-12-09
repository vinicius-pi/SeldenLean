import PrecedentLean.Core
import PrecedentLean.Dimensions

namespace PrecedentLean.Intermediate
open PrecedentLean
open PrecedentLean.Dimensions

/-- Zero-dependency finite enumeration of open-textured legal concepts. -/
class FiniteConcept (ι : Type) where
  allConcepts     : List ι
  mem_allConcepts : ∀ q : ι, q ∈ allConcepts

instance {ι : Type} [FiniteConcept ι] (P : ι → Prop) [DecidablePred P] :
    Decidable (∀ q : ι, P q) :=
  if h : ∀ q ∈ FiniteConcept.allConcepts, P q then
    isTrue (fun q => h q (FiniteConcept.mem_allConcepts q))
  else
    isFalse (fun hall => h (fun q _ => hall q))

/-- Exhaustive decidable checker over all global valuations `V : ι → Side`. -/
private def checkAllOn {ι : Type} [DecidableEq ι]
    (rem : List ι) (base : ι → Side) (P : (ι → Side) → Prop) [DecidablePred P] :
    Decidable (∀ V : ι → Side, (∀ x, x ∉ rem → V x = base x) → P V) :=
  match rem with
  | [] =>
    match inferInstanceAs (Decidable (P base)) with
    | isTrue h =>
      isTrue fun V hEq => by
        have hfun : V = base := funext fun x => hEq x (by simp)
        rw [hfun]; exact h
    | isFalse h =>
      isFalse fun hall => h (hall base (fun _ _ => rfl))
  | q :: qs =>
    let baseP : ι → Side := fun x => if x = q then .plaintiff else base x
    let baseD : ι → Side := fun x => if x = q then .defendant else base x
    match checkAllOn qs baseP P, checkAllOn qs baseD P with
    | isTrue hP, isTrue hD =>
      isTrue fun V hEq => by
        cases hVq : V q with
        | plaintiff =>
          apply hP V
          intro x hx
          by_cases hxq : x = q
          · subst hxq; simp [baseP, hVq]
          · have hnot : x ∉ q :: qs := by
              intro hm
              rcases List.mem_cons.mp hm with rfl | htl
              · exact hxq rfl
              · exact hx htl
            simpa [baseP, hxq] using hEq x hnot
        | defendant =>
          apply hD V
          intro x hx
          by_cases hxq : x = q
          · subst hxq; simp [baseD, hVq]
          · have hnot : x ∉ q :: qs := by
              intro hm
              rcases List.mem_cons.mp hm with rfl | htl
              · exact hxq rfl
              · exact hx htl
            simpa [baseD, hxq] using hEq x hnot
    | isFalse hP, _ =>
      isFalse fun hall => hP fun V hEq => hall V fun x hnot => by
        have hxqs : x ∉ qs := fun h => hnot (by simp [h])
        have hxq : x ≠ q := fun h => hnot (by simp [h])
        simpa [baseP, hxq] using hEq x hxqs
    | _, isFalse hD =>
      isFalse fun hall => hD fun V hEq => hall V fun x hnot => by
        have hxqs : x ∉ qs := fun h => hnot (by simp [h])
        have hxq : x ≠ q := fun h => hnot (by simp [h])
        simpa [baseD, hxq] using hEq x hxqs

instance {ι : Type} [DecidableEq ι] [FiniteConcept ι] (P : (ι → Side) → Prop) [DecidablePred P] :
    Decidable (∀ V : ι → Side, P V) :=
  match checkAllOn FiniteConcept.allConcepts (fun _ => .plaintiff) P with
  | isTrue h =>
    isTrue fun V => h V fun x hx => False.elim (hx (FiniteConcept.mem_allConcepts x))
  | isFalse h =>
    isFalse fun hall => h fun V _ => hall V

/-- Edge orientation: `pro = true` means child `.plaintiff` favors parent `.plaintiff`. -/
def applyEdge (pro : Bool) (v : Side) : Side :=
  if pro then v else v.flip

@[simp] theorem applyEdge_invol (pro : Bool) (v : Side) :
    applyEdge pro (applyEdge pro v) = v := by
  cases pro <;> cases v <;> rfl

theorem applyEdge_eq_iff (pro : Bool) (v s : Side) :
    applyEdge pro v = s ↔ v = applyEdge pro s := by
  cases pro <;> cases v <;> cases s <;> decide

private theorem side_ne_flip (s : Side) : s ≠ s.flip := by
  cases s <;> decide

/-! ### 1. Stratified DAG of Open-Textured Legal Predicates (with Enablers) -/

/-- Canavotto & Horty (JURIX 2023): `reason` edges enter the weighed ratio; `enabler` edges gate applicability. -/
inductive EdgeKind where
  | reason
  | enabler
  deriving DecidableEq, Repr

/-- Directed support/opposition or enabler edge from a child concept into a parent concern. -/
structure ConceptEdge (ι : Type) where
  child    : ι
  pro      : Bool
  edgeKind : EdgeKind := .reason
  deriving DecidableEq, Repr

/--
  Stratified hierarchy mapping each open-textured concern `q` to:
  - its base dimensional inputs (`baseDims q`),
  - its lower-level intermediate concept inputs (`subConcepts q`),
  with structural acyclicity (`level e.child < level q`) and unambiguous edge signs.
-/
structure ConceptHierarchy (δ ι : Type) where
  level       : ι → Nat
  baseDims    : ι → List δ
  subConcepts : ι → List (ConceptEdge ι)
  acyclic     : ∀ q : ι, ∀ e ∈ subConcepts q, level e.child < level q
  uniqueChild : ∀ q : ι, ∀ e₁ ∈ subConcepts q, ∀ e₂ ∈ subConcepts q,
                  e₁.child = e₂.child → e₁.pro = e₂.pro ∧ e₁.edgeKind = e₂.edgeKind

/-- Concrete truth assignment to an intermediate concept (`.plaintiff` = holds, `.defendant` = fails). -/
structure ConceptVal (ι : Type) where
  concept : ι
  val     : Side
  deriving DecidableEq, Repr

/-- A local ratio premise: either a base dimensional threshold or an intermediate concept literal. -/
inductive Premise (δ ι : Type) where
  | dim     (st : DimStatement δ)
  | concept (cv : ConceptVal ι)
  deriving DecidableEq, Repr

/-- Premise `p` belongs to `q`'s immediate `reason` children (not `enabler`s) and favors outcome `s`. -/
def PremiseFavors {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    (h : ConceptHierarchy δ ι) (q : ι) (s : Side) : Premise δ ι → Prop
  | .dim st =>
    st.dim ∈ h.baseDims q ∧ st.side = s
  | .concept cv =>
    ∃ e ∈ h.subConcepts q, e.edgeKind = .reason ∧ e.child = cv.concept ∧ applyEdge e.pro cv.val = s

instance {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    (h : ConceptHierarchy δ ι) (q : ι) (s : Side) (p : Premise δ ι) :
    Decidable (PremiseFavors h q s p) := by
  cases p with
  | dim st     => exact inferInstanceAs (Decidable (_ ∧ _))
  | concept cv => exact inferInstanceAs (Decidable (∃ e ∈ h.subConcepts q, _))

def PremiseSat {δ ι : Type} [DecidableEq ι]
    (X : DimScenario δ) (subFacts : List (ConceptVal ι)) : Premise δ ι → Prop
  | .dim st     => X.satisfies st
  | .concept cv => cv ∈ subFacts

instance {δ ι : Type} [DecidableEq ι]
    (X : DimScenario δ) (subFacts : List (ConceptVal ι)) (p : Premise δ ι) :
    Decidable (PremiseSat X subFacts p) := by
  cases p with
  | dim st     => exact inferInstanceAs (Decidable (X.satisfies st))
  | concept cv => exact inferInstanceAs (Decidable (cv ∈ subFacts))

/-! ### 2. Local Step-Precedents & Pairwise Conflict -/

/--
  A step-precedent ruling on open-textured concern `target` in hierarchy `h`.
  Supports dimensional base facts (with case-local `dimBound`) and intermediate concept facts.
-/
structure StepCase {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    (h : ConceptHierarchy δ ι) where
  name            : String
  target          : ι
  baseFacts       : DimScenario δ
  subFacts        : List (ConceptVal ι)
  ratio           : List (Premise δ ι)
  outcome         : Side
  dimBound        : δ → OppBound
  ratio_nonempty  : ratio ≠ []
  ratio_sat       : ∀ p ∈ ratio, PremiseSat baseFacts subFacts p
  ratio_favors    : ∀ p ∈ ratio, PremiseFavors h target outcome p
  bound_coherence : ∀ d ∈ h.baseDims target, (dimBound d).outweighs outcome (baseFacts d)

def PremiseOutweighed {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} (c : StepCase h) : Premise δ ι → Prop
  | .dim st     => (c.dimBound st.dim).outweighs c.outcome st.val
  | .concept cv => cv ∈ c.subFacts

instance {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} (c : StepCase h) (p : Premise δ ι) :
    Decidable (PremiseOutweighed c p) := by
  cases p with
  | dim st     => exact inferInstanceAs (Decidable ((c.dimBound st.dim).outweighs c.outcome st.val))
  | concept cv => exact inferInstanceAs (Decidable (cv ∈ c.subFacts))

/-- Direct local conflict between two step-precedents deciding the same concern. -/
def StepPairwiseConflict {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} (c₁ c₂ : StepCase h) : Prop :=
  c₁.target = c₂.target ∧
  c₁.outcome = c₂.outcome.flip ∧
  (∀ p ∈ c₁.ratio, PremiseOutweighed c₂ p) ∧
  (∀ p ∈ c₂.ratio, PremiseOutweighed c₁ p)

instance {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} (c₁ c₂ : StepCase h) :
    Decidable (StepPairwiseConflict c₁ c₂) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem step_pairwise_symm {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} (c₁ c₂ : StepCase h) :
    StepPairwiseConflict c₁ c₂ → StepPairwiseConflict c₂ c₁ := by
  rintro ⟨ht, hflip, h12, h21⟩
  exact ⟨ht.symm, by rw [hflip, Side.flip_flip], h21, h12⟩

theorem step_pairwise_irrefl {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} (c : StepCase h) :
    ¬ StepPairwiseConflict c c := by
  rintro ⟨_, hflip, _, _⟩
  cases ho : c.outcome <;> simp [Side.flip, ho] at hflip

def StepConsistent {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} (Γ : List (StepCase h)) : Prop :=
  ∀ c₁ ∈ Γ, ∀ c₂ ∈ Γ, ¬ StepPairwiseConflict c₁ c₂

instance {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} (Γ : List (StepCase h)) :
    Decidable (StepConsistent Γ) :=
  inferInstanceAs (Decidable (∀ c₁ ∈ Γ, ∀ c₂ ∈ Γ, ¬ StepPairwiseConflict c₁ c₂))

/-! ### 3. Local Forcing & Soundness -/

/-- Project global concept valuation `V` onto `q`'s immediate child concepts. -/
def restrictChildren {δ ι : Type} (h : ConceptHierarchy δ ι) (q : ι) (V : ι → Side) :
    List (ConceptVal ι) :=
  (h.subConcepts q).map (fun e => ⟨e.child, V e.child⟩)

/-- Local precedential forcing at node `q` given base facts `X` and child assignments `V`. -/
def StepRequired {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} (Γ : List (StepCase h))
    (q : ι) (X : DimScenario δ) (V : ι → Side) (s : Side) : Prop :=
  ∃ c ∈ Γ,
    c.target = q ∧
    c.outcome = s ∧
    (∀ p ∈ c.ratio, PremiseSat X (restrictChildren h q V) p) ∧
    (∀ d ∈ h.baseDims q, (c.dimBound d).outweighs s (X d)) ∧
    (∀ e ∈ h.subConcepts q,
      e.edgeKind = .reason →
      applyEdge e.pro (V e.child) = s.flip → ⟨e.child, V e.child⟩ ∈ c.subFacts)

instance {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} (Γ : List (StepCase h))
    (q : ι) (X : DimScenario δ) (V : ι → Side) (s : Side) :
    Decidable (StepRequired Γ q X V s) :=
  inferInstanceAs (Decidable (∃ c ∈ Γ, _))

/-- Soundness: whenever `StepRequired` forces `s` at `q`, every opposing step-ruling conflicts with `Γ`. -/
theorem step_required_forces_outcome {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} (Γ : List (StepCase h))
    (q : ι) (X : DimScenario δ) (V : ι → Side) (s : Side)
    (hReq : StepRequired Γ q X V s) :
    ∀ c_opp : StepCase h,
      c_opp.target = q →
      c_opp.baseFacts = X →
      c_opp.subFacts = restrictChildren h q V →
      c_opp.outcome = s.flip →
      ∃ c ∈ Γ, StepPairwiseConflict c c_opp := by
  rcases hReq with ⟨c, hcΓ, hct, hco, hsat, hdim, hsub⟩
  intro c_opp ht hbf hsf hout
  refine ⟨c, hcΓ, hct.trans ht.symm, ?_, ?_, ?_⟩
  · rw [hco, hout, Side.flip_flip]
  · intro p hp
    have hpsat := hsat p hp
    have hpfav := c.ratio_favors p hp
    cases p with
    | dim st =>
      dsimp [PremiseSat, DimScenario.satisfies] at hpsat
      dsimp [PremiseFavors] at hpfav
      rcases hpfav with ⟨hdIn, hstSide⟩
      rw [hct] at hdIn
      rw [hco] at hstSide
      have hcoh := c_opp.bound_coherence st.dim (ht.symm ▸ hdIn)
      rw [hbf, hout] at hcoh
      dsimp [PremiseOutweighed]
      rw [hout]
      rw [hstSide] at hpsat
      cases hb : c_opp.dimBound st.dim with
      | unconstrained => trivial
      | capped lim =>
        rw [hb] at hcoh
        dsimp [OppBound.outweighs] at hcoh ⊢
        rw [Side.flip_flip] at hcoh ⊢
        exact leForSide_trans hpsat hcoh
    | concept cv =>
      dsimp [PremiseSat] at hpsat
      dsimp [PremiseOutweighed]
      rw [hsf]
      exact hpsat
  · intro p hp
    have hpsat := c_opp.ratio_sat p hp
    have hpfav := c_opp.ratio_favors p hp
    cases p with
    | dim st =>
      dsimp [PremiseSat, DimScenario.satisfies] at hpsat
      dsimp [PremiseFavors] at hpfav
      rcases hpfav with ⟨hdIn, hstSide⟩
      rw [ht] at hdIn
      rw [hout] at hstSide
      have hbx := hdim st.dim hdIn
      dsimp [PremiseOutweighed]
      rw [hco]
      rw [hstSide, hbf] at hpsat
      cases hb : c.dimBound st.dim with
      | unconstrained => trivial
      | capped lim =>
        rw [hb] at hbx
        dsimp [OppBound.outweighs] at hbx ⊢
        exact leForSide_trans hpsat hbx
    | concept cv =>
      dsimp [PremiseSat] at hpsat
      dsimp [PremiseFavors] at hpfav
      rw [ht, hout] at hpfav
      rcases hpfav with ⟨e, heSub, heKind, heChild, hePol⟩
      rw [hsf] at hpsat
      rcases List.mem_map.mp hpsat with ⟨e', he'Sub, he'Eq⟩
      have hchildEq : e'.child = e.child :=
        (congrArg ConceptVal.concept he'Eq).trans heChild.symm
      have huniq := h.uniqueChild q e' he'Sub e heSub hchildEq
      have hproEq : e'.pro = e.pro := huniq.1
      have hkindEq : e'.edgeKind = .reason := huniq.2.trans heKind
      have hvalEq : V e'.child = cv.val := congrArg ConceptVal.val he'Eq
      have happly : applyEdge e'.pro (V e'.child) = s.flip := by
        rw [hproEq, hvalEq]
        exact hePol
      have hmem := hsub e' he'Sub hkindEq happly
      dsimp [PremiseOutweighed]
      rw [← he'Eq]
      exact hmem

/-! ### 4. Global Hierarchical Constraint (H-Constraint) -/

/-- A complete resolution `V` of all open-textured predicates is permissible iff no node is violated. -/
def PermissibleAssignment {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} (Γ : List (StepCase h))
    (X : DimScenario δ) (V : ι → Side) : Prop :=
  ∀ q : ι, ¬ StepRequired Γ q X V (V q).flip

instance {δ ι : Type} [DecidableEq δ] [DecidableEq ι] [FiniteConcept ι]
    {h : ConceptHierarchy δ ι} (Γ : List (StepCase h))
    (X : DimScenario δ) (V : ι → Side) :
    Decidable (PermissibleAssignment Γ X V) :=
  inferInstanceAs (Decidable (∀ q : ι, ¬ StepRequired Γ q X V (V q).flip))

/--
  Hierarchical precedential constraint (H-constraint):
  Concept `q` is forced to `s` on base facts `X` iff every permissible hierarchical resolution
  sets `V q = s`. Captures multi-step chaining and disjunctive case splits over open predicates.
-/
def HForced {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} (Γ : List (StepCase h))
    (X : DimScenario δ) (q : ι) (s : Side) : Prop :=
  ∀ V : ι → Side, PermissibleAssignment Γ X V → V q = s

instance {δ ι : Type} [DecidableEq δ] [DecidableEq ι] [FiniteConcept ι]
    {h : ConceptHierarchy δ ι} (Γ : List (StepCase h))
    (X : DimScenario δ) (q : ι) (s : Side) :
    Decidable (HForced Γ X q s) :=
  inferInstanceAs (Decidable (∀ V : ι → Side, PermissibleAssignment Γ X V → V q = s))

/-- Open texture: neither `.plaintiff` nor `.defendant` is H-forced for concept `q`. -/
def HOpen {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} (Γ : List (StepCase h))
    (X : DimScenario δ) (q : ι) : Prop :=
  ¬ HForced Γ X q .plaintiff ∧ ¬ HForced Γ X q .defendant

instance {δ ι : Type} [DecidableEq δ] [DecidableEq ι] [FiniteConcept ι]
    {h : ConceptHierarchy δ ι} (Γ : List (StepCase h))
    (X : DimScenario δ) (q : ι) : Decidable (HOpen Γ X q) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ### 5. Polynomial-Time Bottom-Up Skeptical Propagator & Soundness -/

def KnownPremiseSat {δ ι : Type}
    (X : DimScenario δ) (known : ι → Option Side) : Premise δ ι → Prop
  | .dim st     => X.satisfies st
  | .concept cv => known cv.concept = some cv.val

instance {δ ι : Type} (X : DimScenario δ) (known : ι → Option Side) (p : Premise δ ι) :
    Decidable (KnownPremiseSat X known p) := by
  cases p with
  | dim st     => exact inferInstanceAs (Decidable (X.satisfies st))
  | concept cv => exact inferInstanceAs (Decidable (known cv.concept = some cv.val))

/-- Skeptical single-step forcing check using only already-propagated concept values. -/
def StepCanForce {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} (Γ : List (StepCase h))
    (X : DimScenario δ) (known : ι → Option Side) (q : ι) (s : Side) : Prop :=
  ∃ c ∈ Γ,
    c.target = q ∧
    c.outcome = s ∧
    (∀ p ∈ c.ratio, KnownPremiseSat X known p) ∧
    (∀ d ∈ h.baseDims q, (c.dimBound d).outweighs s (X d)) ∧
    (∀ e ∈ h.subConcepts q,
      e.edgeKind = .reason →
      known e.child = some (applyEdge e.pro s.flip).flip ∨
      ⟨e.child, applyEdge e.pro s.flip⟩ ∈ c.subFacts)

instance {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} (Γ : List (StepCase h))
    (X : DimScenario δ) (known : ι → Option Side) (q : ι) (s : Side) :
    Decidable (StepCanForce Γ X known q s) :=
  inferInstanceAs (Decidable (∃ c ∈ Γ, _))

def AgreesWith {ι : Type} (known : ι → Option Side) (V : ι → Side) : Prop :=
  ∀ q s, known q = some s → V q = s

private theorem forced_val_of_stepCanForce {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} {Γ : List (StepCase h)}
    {X : DimScenario δ} {known : ι → Option Side} {V : ι → Side}
    {q : ι} {s : Side}
    (hAgree : AgreesWith known V)
    (hPerm  : PermissibleAssignment Γ X V)
    (hCan   : StepCanForce Γ X known q s) :
    V q = s := by
  have hReq : StepRequired Γ q X V s := by
    rcases hCan with ⟨c, hcΓ, hct, hco, hsat, hdim, hsub⟩
    refine ⟨c, hcΓ, hct, hco, ?_, hdim, ?_⟩
    · intro p hp
      have hps := hsat p hp
      cases p with
      | dim st => exact hps
      | concept cv =>
        dsimp [KnownPremiseSat] at hps
        have hVcv : V cv.concept = cv.val := hAgree cv.concept cv.val hps
        have hpfav := c.ratio_favors (.concept cv) hp
        dsimp [PremiseFavors] at hpfav
        rw [hct] at hpfav
        rcases hpfav with ⟨e, heSub, _, heChild, _⟩
        dsimp [PremiseSat, restrictChildren]
        refine List.mem_map.mpr ⟨e, heSub, ?_⟩
        cases cv with
        | mk cId cVal =>
          dsimp at heChild hVcv
          subst heChild
          rw [hVcv]
    · intro e heSub heKind hOpp
      have hVopp : V e.child = applyEdge e.pro s.flip :=
        (applyEdge_eq_iff e.pro (V e.child) s.flip).mp hOpp
      rcases hsub e heSub heKind with hKnownGood | hInSub
      · have hVgood := hAgree e.child _ hKnownGood
        rw [hVopp] at hVgood
        exact False.elim (side_ne_flip (applyEdge e.pro s.flip) hVgood)
      · rw [hVopp]
        exact hInSub
  cases hVq : V q with
  | plaintiff =>
    cases s with
    | plaintiff => rfl
    | defendant =>
      have hnot := hPerm q
      rw [hVq] at hnot
      exact False.elim (hnot hReq)
  | defendant =>
    cases s with
    | plaintiff =>
      have hnot := hPerm q
      rw [hVq] at hnot
      exact False.elim (hnot hReq)
    | defendant => rfl

def propagatePass {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} (Γ : List (StepCase h))
    (X : DimScenario δ) (known : ι → Option Side) : ι → Option Side :=
  fun q =>
    match known q with
    | some v => some v
    | none   =>
      if StepCanForce Γ X known q .plaintiff then some .plaintiff
      else if StepCanForce Γ X known q .defendant then some .defendant
      else none

private theorem propagatePass_sound {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} {Γ : List (StepCase h)}
    {X : DimScenario δ} {known : ι → Option Side} {V : ι → Side}
    (hAgree : AgreesWith known V)
    (hPerm  : PermissibleAssignment Γ X V) :
    AgreesWith (propagatePass Γ X known) V := by
  intro q s hEq
  dsimp [propagatePass] at hEq
  cases hkq : known q with
  | some v =>
    rw [hkq] at hEq
    have hvs : v = s := Option.some.inj hEq
    rw [← hvs]
    exact hAgree q v hkq
  | none =>
    rw [hkq] at hEq
    by_cases hP : StepCanForce Γ X known q .plaintiff
    · rw [if_pos hP] at hEq
      have hs : s = .plaintiff := (Option.some.inj hEq).symm
      subst hs
      exact forced_val_of_stepCanForce hAgree hPerm hP
    · rw [if_neg hP] at hEq
      by_cases hD : StepCanForce Γ X known q .defendant
      · rw [if_pos hD] at hEq
        have hs : s = .defendant := (Option.some.inj hEq).symm
        subst hs
        exact forced_val_of_stepCanForce hAgree hPerm hD
      · rw [if_neg hD] at hEq
        cases hEq

def propagateIter {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : ConceptHierarchy δ ι} (Γ : List (StepCase h))
    (X : DimScenario δ) : Nat → (ι → Option Side)
  | 0     => fun _ => none
  | n + 1 => propagatePass Γ X (propagateIter Γ X n)

/-- Polynomial-time bottom-up skeptical propagator over a finite concept DAG. -/
def propagateForced {δ ι : Type} [DecidableEq δ] [DecidableEq ι] [FiniteConcept ι]
    {h : ConceptHierarchy δ ι} (Γ : List (StepCase h))
    (X : DimScenario δ) : ι → Option Side :=
  propagateIter Γ X (FiniteConcept.allConcepts (ι := ι)).length

/-- Soundness Certificate (T3a): Any assignment derived by `propagateForced` is guaranteed `HForced`. -/
theorem propagateForced_sound {δ ι : Type} [DecidableEq δ] [DecidableEq ι] [FiniteConcept ι]
    {h : ConceptHierarchy δ ι} (Γ : List (StepCase h))
    (X : DimScenario δ) (q : ι) (s : Side)
    (hProp : propagateForced Γ X q = some s) :
    HForced Γ X q s := by
  intro V hPerm
  have hIter : ∀ n, AgreesWith (propagateIter Γ X n) V := by
    intro n
    induction n with
    | zero => intro _ _ h; cases h
    | succ k ih => exact propagatePass_sound ih hPerm
  exact hIter (FiniteConcept.allConcepts (ι := ι)).length q s hProp

/-! ### 6. Canavotto & Horty (JURIX 2023) Enablers Extension -/

/--
  Hierarchy extended with explicit enabler conditions on base dimensions and child edges.
  Enablers gate applicability of a premise without entering the weighed ratio.
-/
structure EnabledHierarchy (δ ι : Type) extends ConceptHierarchy δ ι where
  dimEnablers    : ι → δ → List (Premise δ ι)
  edgeEnablers   : ι → ι → List (Premise δ ι)
  enablerAcyclic :
    (∀ q d cv, .concept cv ∈ dimEnablers q d → level cv.concept < level q) ∧
    (∀ q c cv, .concept cv ∈ edgeEnablers q c → level cv.concept < level q)

/-- Enablers gating premise `p` at node `q`. -/
def premiseEnablers {δ ι : Type} (h : EnabledHierarchy δ ι) (q : ι) :
    Premise δ ι → List (Premise δ ι)
  | .dim st     => h.dimEnablers q st.dim
  | .concept cv => h.edgeEnablers q cv.concept

def EvalPremiseSat {δ ι : Type} (X : DimScenario δ) (V : ι → Side) : Premise δ ι → Prop
  | .dim st     => X.satisfies st
  | .concept cv => V cv.concept = cv.val

instance {δ ι : Type} (X : DimScenario δ) (V : ι → Side) (p : Premise δ ι) :
    Decidable (EvalPremiseSat X V p) := by
  cases p with
  | dim st     => exact inferInstanceAs (Decidable (X.satisfies st))
  | concept cv => exact inferInstanceAs (Decidable (V cv.concept = cv.val))

/-- Premise `p` is enabled at `q` under `(X, V)` iff all its enablers hold. -/
def PremiseEnabled {δ ι : Type} (h : EnabledHierarchy δ ι) (q : ι)
    (X : DimScenario δ) (V : ι → Side) (p : Premise δ ι) : Prop :=
  ∀ en ∈ premiseEnablers h q p, EvalPremiseSat X V en

instance {δ ι : Type} (h : EnabledHierarchy δ ι) (q : ι)
    (X : DimScenario δ) (V : ι → Side) (p : Premise δ ι) :
    Decidable (PremiseEnabled h q X V p) :=
  inferInstanceAs (Decidable (∀ en ∈ premiseEnablers h q p, EvalPremiseSat X V en))

/-- Enabler-gated local precedential forcing at node `q`. -/
def EnabledStepRequired {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    (h : EnabledHierarchy δ ι) (Γ : List (StepCase h.toConceptHierarchy))
    (q : ι) (X : DimScenario δ) (V : ι → Side) (s : Side) : Prop :=
  ∃ c ∈ Γ,
    c.target = q ∧
    c.outcome = s ∧
    (∀ p ∈ c.ratio,
      PremiseSat X (restrictChildren h.toConceptHierarchy q V) p ∧
      PremiseEnabled h q X V p) ∧
    (∀ d ∈ h.baseDims q, (c.dimBound d).outweighs s (X d)) ∧
    (∀ e ∈ h.subConcepts q,
      e.edgeKind = .reason →
      applyEdge e.pro (V e.child) = s.flip → ⟨e.child, V e.child⟩ ∈ c.subFacts)

instance {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    (h : EnabledHierarchy δ ι) (Γ : List (StepCase h.toConceptHierarchy))
    (q : ι) (X : DimScenario δ) (V : ι → Side) (s : Side) :
    Decidable (EnabledStepRequired h Γ q X V s) :=
  inferInstanceAs (Decidable (∃ c ∈ Γ, _))

def EnabledPermissibleAssignment {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    (h : EnabledHierarchy δ ι) (Γ : List (StepCase h.toConceptHierarchy))
    (X : DimScenario δ) (V : ι → Side) : Prop :=
  ∀ q : ι, ¬ EnabledStepRequired h Γ q X V (V q).flip

instance {δ ι : Type} [DecidableEq δ] [DecidableEq ι] [FiniteConcept ι]
    (h : EnabledHierarchy δ ι) (Γ : List (StepCase h.toConceptHierarchy))
    (X : DimScenario δ) (V : ι → Side) :
    Decidable (EnabledPermissibleAssignment h Γ X V) :=
  inferInstanceAs (Decidable (∀ q : ι, ¬ EnabledStepRequired h Γ q X V (V q).flip))

def EnabledHForced {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    (h : EnabledHierarchy δ ι) (Γ : List (StepCase h.toConceptHierarchy))
    (X : DimScenario δ) (q : ι) (s : Side) : Prop :=
  ∀ V : ι → Side, EnabledPermissibleAssignment h Γ X V → V q = s

instance {δ ι : Type} [DecidableEq δ] [DecidableEq ι] [FiniteConcept ι]
    (h : EnabledHierarchy δ ι) (Γ : List (StepCase h.toConceptHierarchy))
    (X : DimScenario δ) (q : ι) (s : Side) :
    Decidable (EnabledHForced h Γ X q s) :=
  inferInstanceAs (Decidable (∀ V : ι → Side, EnabledPermissibleAssignment h Γ X V → V q = s))

def EnabledHOpen {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    (h : EnabledHierarchy δ ι) (Γ : List (StepCase h.toConceptHierarchy))
    (X : DimScenario δ) (q : ι) : Prop :=
  ¬ EnabledHForced h Γ X q .plaintiff ∧ ¬ EnabledHForced h Γ X q .defendant

instance {δ ι : Type} [DecidableEq δ] [DecidableEq ι] [FiniteConcept ι]
    (h : EnabledHierarchy δ ι) (Γ : List (StepCase h.toConceptHierarchy))
    (X : DimScenario δ) (q : ι) : Decidable (EnabledHOpen h Γ X q) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Conservative extension: when all enabler lists are empty, `EnabledHForced` coincides with `HForced`. -/
theorem enabled_conservative_extension {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    (h : EnabledHierarchy δ ι)
    (hEmptyDim : ∀ q d, h.dimEnablers q d = [])
    (hEmptyEdge : ∀ q c, h.edgeEnablers q c = [])
    (Γ : List (StepCase h.toConceptHierarchy))
    (X : DimScenario δ) (q : ι) (s : Side) :
    EnabledHForced h Γ X q s ↔ HForced Γ X q s := by
  have hEnab : ∀ q V p, PremiseEnabled h q X V p := by
    intro q₀ V p en hen
    cases p with
    | dim st =>
      dsimp [premiseEnablers] at hen
      rw [hEmptyDim q₀ st.dim] at hen
      cases hen
    | concept cv =>
      dsimp [premiseEnablers] at hen
      rw [hEmptyEdge q₀ cv.concept] at hen
      cases hen
  have hStep : ∀ q V s₀,
      EnabledStepRequired h Γ q X V s₀ ↔ StepRequired Γ q X V s₀ := by
    intro q₀ V s₀
    constructor
    · rintro ⟨c, hcΓ, hct, hco, hsat, hdim, hsub⟩
      exact ⟨c, hcΓ, hct, hco, fun p hp => (hsat p hp).1, hdim, hsub⟩
    · rintro ⟨c, hcΓ, hct, hco, hsat, hdim, hsub⟩
      exact ⟨c, hcΓ, hct, hco, fun p hp => ⟨hsat p hp, hEnab q₀ V p⟩, hdim, hsub⟩
  have hPerm : ∀ V,
      EnabledPermissibleAssignment h Γ X V ↔ PermissibleAssignment Γ X V := by
    intro V
    constructor
    · intro hP q₀ hReq
      exact hP q₀ ((hStep q₀ V (V q₀).flip).mpr hReq)
    · intro hP q₀ hReq
      exact hP q₀ ((hStep q₀ V (V q₀).flip).mp hReq)
  constructor
  · intro hEF V hP
    exact hEF V ((hPerm V).mpr hP)
  · intro hHF V hP
    exact hHF V ((hPerm V).mp hP)

def KnownPremiseEnabled {δ ι : Type} (h : EnabledHierarchy δ ι) (q : ι)
    (X : DimScenario δ) (known : ι → Option Side) (p : Premise δ ι) : Prop :=
  ∀ en ∈ premiseEnablers h q p, KnownPremiseSat X known en

instance {δ ι : Type} (h : EnabledHierarchy δ ι) (q : ι)
    (X : DimScenario δ) (known : ι → Option Side) (p : Premise δ ι) :
    Decidable (KnownPremiseEnabled h q X known p) :=
  inferInstanceAs (Decidable (∀ en ∈ premiseEnablers h q p, KnownPremiseSat X known en))

def EnabledStepCanForce {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    (h : EnabledHierarchy δ ι) (Γ : List (StepCase h.toConceptHierarchy))
    (X : DimScenario δ) (known : ι → Option Side) (q : ι) (s : Side) : Prop :=
  ∃ c ∈ Γ,
    c.target = q ∧
    c.outcome = s ∧
    (∀ p ∈ c.ratio, KnownPremiseSat X known p ∧ KnownPremiseEnabled h q X known p) ∧
    (∀ d ∈ h.baseDims q, (c.dimBound d).outweighs s (X d)) ∧
    (∀ e ∈ h.subConcepts q,
      e.edgeKind = .reason →
      known e.child = some (applyEdge e.pro s.flip).flip ∨
      ⟨e.child, applyEdge e.pro s.flip⟩ ∈ c.subFacts)

instance {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    (h : EnabledHierarchy δ ι) (Γ : List (StepCase h.toConceptHierarchy))
    (X : DimScenario δ) (known : ι → Option Side) (q : ι) (s : Side) :
    Decidable (EnabledStepCanForce h Γ X known q s) :=
  inferInstanceAs (Decidable (∃ c ∈ Γ, _))

private theorem enabled_forced_val_of_stepCanForce {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : EnabledHierarchy δ ι} {Γ : List (StepCase h.toConceptHierarchy)}
    {X : DimScenario δ} {known : ι → Option Side} {V : ι → Side}
    {q : ι} {s : Side}
    (hAgree : AgreesWith known V)
    (hPerm  : EnabledPermissibleAssignment h Γ X V)
    (hCan   : EnabledStepCanForce h Γ X known q s) :
    V q = s := by
  have hReq : EnabledStepRequired h Γ q X V s := by
    rcases hCan with ⟨c, hcΓ, hct, hco, hsat, hdim, hsub⟩
    refine ⟨c, hcΓ, hct, hco, ?_, hdim, ?_⟩
    · intro p hp
      have hps := (hsat p hp).1
      have hpen := (hsat p hp).2
      refine ⟨?_, ?_⟩
      · cases p with
        | dim st => exact hps
        | concept cv =>
          dsimp [KnownPremiseSat] at hps
          have hVcv : V cv.concept = cv.val := hAgree cv.concept cv.val hps
          have hpfav := c.ratio_favors (.concept cv) hp
          dsimp [PremiseFavors] at hpfav
          rw [hct] at hpfav
          rcases hpfav with ⟨e, heSub, _, heChild, _⟩
          dsimp [PremiseSat, restrictChildren]
          refine List.mem_map.mpr ⟨e, heSub, ?_⟩
          cases cv with
          | mk cId cVal =>
            dsimp at heChild hVcv
            subst heChild
            rw [hVcv]
      · intro en hen
        have hken := hpen en hen
        cases en with
        | dim st => exact hken
        | concept cv => exact hAgree cv.concept cv.val hken
    · intro e heSub heKind hOpp
      have hVopp : V e.child = applyEdge e.pro s.flip :=
        (applyEdge_eq_iff e.pro (V e.child) s.flip).mp hOpp
      rcases hsub e heSub heKind with hKnownGood | hInSub
      · have hVgood := hAgree e.child _ hKnownGood
        rw [hVopp] at hVgood
        exact False.elim (side_ne_flip (applyEdge e.pro s.flip) hVgood)
      · rw [hVopp]
        exact hInSub
  cases hVq : V q with
  | plaintiff =>
    cases s with
    | plaintiff => rfl
    | defendant =>
      have hnot := hPerm q
      rw [hVq] at hnot
      exact False.elim (hnot hReq)
  | defendant =>
    cases s with
    | plaintiff =>
      have hnot := hPerm q
      rw [hVq] at hnot
      exact False.elim (hnot hReq)
    | defendant => rfl

def propagateEnabledPass {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    (h : EnabledHierarchy δ ι) (Γ : List (StepCase h.toConceptHierarchy))
    (X : DimScenario δ) (known : ι → Option Side) : ι → Option Side :=
  fun q =>
    match known q with
    | some v => some v
    | none   =>
      if EnabledStepCanForce h Γ X known q .plaintiff then some .plaintiff
      else if EnabledStepCanForce h Γ X known q .defendant then some .defendant
      else none

private theorem propagateEnabledPass_sound {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    {h : EnabledHierarchy δ ι} {Γ : List (StepCase h.toConceptHierarchy)}
    {X : DimScenario δ} {known : ι → Option Side} {V : ι → Side}
    (hAgree : AgreesWith known V)
    (hPerm  : EnabledPermissibleAssignment h Γ X V) :
    AgreesWith (propagateEnabledPass h Γ X known) V := by
  intro q s hEq
  dsimp [propagateEnabledPass] at hEq
  cases hkq : known q with
  | some v =>
    rw [hkq] at hEq
    have hvs : v = s := Option.some.inj hEq
    rw [← hvs]
    exact hAgree q v hkq
  | none =>
    rw [hkq] at hEq
    by_cases hP : EnabledStepCanForce h Γ X known q .plaintiff
    · rw [if_pos hP] at hEq
      have hs : s = .plaintiff := (Option.some.inj hEq).symm
      subst hs
      exact enabled_forced_val_of_stepCanForce hAgree hPerm hP
    · rw [if_neg hP] at hEq
      by_cases hD : EnabledStepCanForce h Γ X known q .defendant
      · rw [if_pos hD] at hEq
        have hs : s = .defendant := (Option.some.inj hEq).symm
        subst hs
        exact enabled_forced_val_of_stepCanForce hAgree hPerm hD
      · rw [if_neg hD] at hEq
        cases hEq

def propagateEnabledIter {δ ι : Type} [DecidableEq δ] [DecidableEq ι]
    (h : EnabledHierarchy δ ι) (Γ : List (StepCase h.toConceptHierarchy))
    (X : DimScenario δ) : Nat → (ι → Option Side)
  | 0     => fun _ => none
  | n + 1 => propagateEnabledPass h Γ X (propagateEnabledIter h Γ X n)

def propagateEnabledForced {δ ι : Type} [DecidableEq δ] [DecidableEq ι] [FiniteConcept ι]
    (h : EnabledHierarchy δ ι) (Γ : List (StepCase h.toConceptHierarchy))
    (X : DimScenario δ) : ι → Option Side :=
  propagateEnabledIter h Γ X (FiniteConcept.allConcepts (ι := ι)).length

theorem propagateEnabledForced_sound {δ ι : Type} [DecidableEq δ] [DecidableEq ι] [FiniteConcept ι]
    (h : EnabledHierarchy δ ι) (Γ : List (StepCase h.toConceptHierarchy))
    (X : DimScenario δ) (q : ι) (s : Side)
    (hProp : propagateEnabledForced h Γ X q = some s) :
    EnabledHForced h Γ X q s := by
  intro V hPerm
  have hIter : ∀ n, AgreesWith (propagateEnabledIter h Γ X n) V := by
    intro n
    induction n with
    | zero => intro _ _ h; cases h
    | succ k ih => exact propagateEnabledPass_sound ih hPerm
  exact hIter (FiniteConcept.allConcepts (ι := ι)).length q s hProp

end PrecedentLean.Intermediate
