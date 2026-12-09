import PrecedentLean.Core
import PrecedentLean.Dimensions
import PrecedentLean.Intermediate

namespace PrecedentLean.DHRM
open PrecedentLean
open PrecedentLean.Dimensions

def sideToInt : Side → Int
  | .plaintiff => 1
  | .defendant => -1

structure DHRMHierarchy (δ : Type) where
  root            : δ
  level           : δ → Nat
  children        : δ → List δ
  acyclic         : ∀ d : δ, ∀ c ∈ children d, level c < level d
  root_unique_max : ∀ d : δ, d ≠ root → level d < level root
  root_nonleaf    : children root ≠ []

structure DHRMCase {δ : Type} (h : DHRMHierarchy δ) where
  name         : String
  vals         : δ → Int
  outcome      : Side
  root_matches : vals h.root = sideToInt outcome

/-- Strict non-leaf guard (`h.children d ≠ []`) MUST remain intact! -/
def NodeMonotonic {δ : Type} (h : DHRMHierarchy δ) (d : δ) (v₁ v₂ : δ → Int) : Prop :=
  h.children d ≠ [] → (∀ c ∈ h.children d, v₁ c ≤ v₂ c) → v₁ d ≤ v₂ d

instance {δ : Type} (h : DHRMHierarchy δ) (d : δ) (v₁ v₂ : δ → Int) :
    Decidable (NodeMonotonic h d v₁ v₂) :=
  inferInstanceAs (Decidable (h.children d ≠ [] → (∀ c ∈ h.children d, v₁ c ≤ v₂ c) → v₁ d ≤ v₂ d))

def DHRMConsistent {δ : Type} [FiniteDim δ] (h : DHRMHierarchy δ)
    (Γ : List (DHRMCase h)) : Prop :=
  ∀ d : δ, ∀ c₁ ∈ Γ, ∀ c₂ ∈ Γ, NodeMonotonic h d c₁.vals c₂.vals

instance {δ : Type} [FiniteDim δ] (h : DHRMHierarchy δ) (Γ : List (DHRMCase h)) :
    Decidable (DHRMConsistent h Γ) :=
  inferInstanceAs (Decidable (∀ d : δ, ∀ c₁ ∈ Γ, ∀ c₂ ∈ Γ, NodeMonotonic h d c₁.vals c₂.vals))

def DHRMPermissible {δ : Type} [FiniteDim δ] {h : DHRMHierarchy δ}
    (Γ : List (DHRMCase h)) (X : DimScenario δ) (c : DHRMCase h) : Prop :=
  (∀ d : δ, h.children d = [] → c.vals d = X d) ∧
  DHRMConsistent h (c :: Γ)

instance {δ : Type} [FiniteDim δ] {h : DHRMHierarchy δ}
    (Γ : List (DHRMCase h)) (X : DimScenario δ) (c : DHRMCase h) :
    Decidable (DHRMPermissible Γ X c) :=
  inferInstanceAs (Decidable (_ ∧ _))

def DHRMForced {δ : Type} [FiniteDim δ] {h : DHRMHierarchy δ}
    (Γ : List (DHRMCase h)) (X : DimScenario δ) (s : Side) : Prop :=
  ∀ c : DHRMCase h, DHRMPermissible Γ X c → c.outcome = s

def DHRMOpen {δ : Type} [FiniteDim δ] {h : DHRMHierarchy δ}
    (Γ : List (DHRMCase h)) (X : DimScenario δ) : Prop :=
  ¬ DHRMForced Γ X .plaintiff ∧ ¬ DHRMForced Γ X .defendant

structure DimInterval where
  lo : Option Int
  hi : Option Int
  deriving DecidableEq, Repr

def DimInterval.contains (iv : DimInterval) (v : Int) : Prop :=
  (match iv.lo with | none => True | some l => l ≤ v) ∧
  (match iv.hi with | none => True | some u => v ≤ u)

instance (iv : DimInterval) (v : Int) : Decidable (iv.contains v) := by
  dsimp [DimInterval.contains]
  cases iv.lo <;> cases iv.hi <;> infer_instance

/-! ### Private Option-Int Bound Helpers -/

private def optMax (a b : Option Int) : Option Int :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (max x y)

private def optMin (a b : Option Int) : Option Int :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

private def listMaxOpt : List Int → Option Int
  | [] => none
  | x :: xs => optMax (some x) (listMaxOpt xs)

private def listMinOpt : List Int → Option Int
  | [] => none
  | x :: xs => optMin (some x) (listMinOpt xs)

private theorem listMaxOpt_le {l : List Int} {v : Int}
    (h : ∀ x ∈ l, x ≤ v) :
    match listMaxOpt l with | none => True | some m => m ≤ v := by
  induction l with
  | nil => trivial
  | cons hd tl ih =>
    have hhd : hd ≤ v := h hd (List.mem_cons_self)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem hd hx))
    dsimp [listMaxOpt, optMax]
    cases hm : listMaxOpt tl with
    | none => exact hhd
    | some m =>
      rw [hm] at htl
      dsimp only
      omega

private theorem le_listMaxOpt {l : List Int} {x : Int} (hx : x ∈ l) :
    ∃ m, listMaxOpt l = some m ∧ x ≤ m := by
  induction l with
  | nil => cases hx
  | cons hd tl ih =>
    cases hx with
    | head =>
      dsimp [listMaxOpt, optMax]
      cases hm : listMaxOpt tl with
      | none => exact ⟨x, rfl, Int.le_refl _⟩
      | some m => exact ⟨max x m, rfl, by omega⟩
    | tail _ htl =>
      obtain ⟨m, hm, hxm⟩ := ih htl
      dsimp [listMaxOpt, optMax]
      rw [hm]
      exact ⟨max hd m, rfl, by omega⟩

private theorem listMaxOpt_mem {l : List Int} {m : Int} (hm : listMaxOpt l = some m) :
    m ∈ l := by
  induction l generalizing m with
  | nil => cases hm
  | cons hd tl ih =>
    dsimp [listMaxOpt, optMax] at hm
    cases htl : listMaxOpt tl with
    | none =>
      rw [htl] at hm
      cases hm
      exact List.mem_cons_self
    | some m' =>
      rw [htl] at hm
      cases hm
      by_cases hcmp : hd ≤ m'
      · have hmax : max hd m' = m' := by omega
        rw [hmax]
        exact List.mem_cons_of_mem hd (ih htl)
      · have hmax : max hd m' = hd := by omega
        rw [hmax]
        exact List.mem_cons_self

private theorem le_listMinOpt {l : List Int} {v : Int}
    (h : ∀ x ∈ l, v ≤ x) :
    match listMinOpt l with | none => True | some m => v ≤ m := by
  induction l with
  | nil => trivial
  | cons hd tl ih =>
    have hhd : v ≤ hd := h hd (List.mem_cons_self)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem hd hx))
    dsimp [listMinOpt, optMin]
    cases hm : listMinOpt tl with
    | none => exact hhd
    | some m =>
      rw [hm] at htl
      dsimp only
      omega

private theorem listMinOpt_le {l : List Int} {x : Int} (hx : x ∈ l) :
    ∃ m, listMinOpt l = some m ∧ m ≤ x := by
  induction l with
  | nil => cases hx
  | cons hd tl ih =>
    cases hx with
    | head =>
      dsimp [listMinOpt, optMin]
      cases hm : listMinOpt tl with
      | none => exact ⟨x, rfl, Int.le_refl _⟩
      | some m => exact ⟨min x m, rfl, by omega⟩
    | tail _ htl =>
      obtain ⟨m, hm, hmx⟩ := ih htl
      dsimp [listMinOpt, optMin]
      rw [hm]
      exact ⟨min hd m, rfl, by omega⟩

private theorem listMinOpt_mem {l : List Int} {m : Int} (hm : listMinOpt l = some m) :
    m ∈ l := by
  induction l generalizing m with
  | nil => cases hm
  | cons hd tl ih =>
    dsimp [listMinOpt, optMin] at hm
    cases htl : listMinOpt tl with
    | none =>
      rw [htl] at hm
      cases hm
      exact List.mem_cons_self
    | some m' =>
      rw [htl] at hm
      cases hm
      by_cases hcmp : hd ≤ m'
      · have hmin : min hd m' = hd := by omega
        rw [hmin]
        exact List.mem_cons_self
      · have hmin : min hd m' = m' := by omega
        rw [hmin]
        exact List.mem_cons_of_mem hd (ih htl)

/-! ### 1. Constructive Extension & Non-Explosion (Theorems 1 & 2) -/

private def extVal {δ : Type} {h : DHRMHierarchy δ}
    (Γ : List (DHRMCase h)) (X : DimScenario δ) (d : δ) : Int :=
  if (h.children d).isEmpty then
    X d
  else
    let chVals : List (δ × Int) :=
      (h.children d).attach.map (fun ⟨c, hc⟩ =>
        (c, have : h.level c < h.level d := h.acyclic d c hc; extVal Γ X c))
    let loList := Γ.filterMap (fun p =>
      if chVals.all (fun ⟨c, vc⟩ => decide (p.vals c ≤ vc)) then some (p.vals d) else none)
    let hiList := Γ.filterMap (fun q =>
      if chVals.all (fun ⟨c, vc⟩ => decide (vc ≤ q.vals c)) then some (q.vals d) else none)
    match listMaxOpt loList with
    | some l => l
    | none =>
      match listMinOpt hiList with
      | some u => u
      | none => 1
termination_by h.level d

private theorem extVal_leaf {δ : Type} {h : DHRMHierarchy δ}
    (Γ : List (DHRMCase h)) (X : DimScenario δ) (d : δ)
    (hleaf : h.children d = []) :
    extVal Γ X d = X d := by
  rw [extVal]
  have hempty : (h.children d).isEmpty = true := by rw [hleaf]; rfl
  rw [if_pos hempty]

private theorem extVal_bounds {δ : Type} [FiniteDim δ] {h : DHRMHierarchy δ}
    (Γ : List (DHRMCase h)) (hCons : DHRMConsistent h Γ) (X : DimScenario δ)
    (d : δ) (hne : h.children d ≠ []) :
    (∀ p ∈ Γ, (∀ c ∈ h.children d, p.vals c ≤ extVal Γ X c) → p.vals d ≤ extVal Γ X d) ∧
    (∀ q ∈ Γ, (∀ c ∈ h.children d, extVal Γ X c ≤ q.vals c) → extVal Γ X d ≤ q.vals d) ∧
    (extVal Γ X d = 1 ∨ ∃ p ∈ Γ, extVal Γ X d = p.vals d) := by
  have hnotEmpty : (h.children d).isEmpty = false := by
    cases hch : h.children d with
    | nil => exact absurd hch hne
    | cons _ _ => rfl
  rw [extVal]
  simp only [hnotEmpty, Bool.false_eq_true, ↓reduceIte]
  let chVals : List (δ × Int) :=
    (h.children d).attach.map (fun ⟨c, hc⟩ => (c, extVal Γ X c))
  let loList := Γ.filterMap (fun p =>
    if chVals.all (fun ⟨c, vc⟩ => decide (p.vals c ≤ vc)) then some (p.vals d) else none)
  let hiList := Γ.filterMap (fun q =>
    if chVals.all (fun ⟨c, vc⟩ => decide (vc ≤ q.vals c)) then some (q.vals d) else none)
  have hlo_iff : ∀ p : DHRMCase h, (chVals.all (fun ⟨c, vc⟩ => decide (p.vals c ≤ vc)) = true) ↔
      (∀ c ∈ h.children d, p.vals c ≤ extVal Γ X c) := by
    intro p
    simp only [chVals, List.all_eq_true, List.mem_map, List.mem_attach, true_and,
      Subtype.exists, decide_eq_true_eq]
    constructor
    · intro hall c hc
      exact hall (c, extVal Γ X c) ⟨c, hc, rfl⟩
    · rintro hall ⟨c, vc⟩ ⟨c', hc', heq⟩
      cases heq
      exact hall c hc'
  have hhi_iff : ∀ q : DHRMCase h, (chVals.all (fun ⟨c, vc⟩ => decide (vc ≤ q.vals c)) = true) ↔
      (∀ c ∈ h.children d, extVal Γ X c ≤ q.vals c) := by
    intro q
    simp only [chVals, List.all_eq_true, List.mem_map, List.mem_attach, true_and,
      Subtype.exists, decide_eq_true_eq]
    constructor
    · intro hall c hc
      exact hall (c, extVal Γ X c) ⟨c, hc, rfl⟩
    · rintro hall ⟨c, vc⟩ ⟨c', hc', heq⟩
      cases heq
      exact hall c hc'
  have hlo_mem_imp : ∀ x ∈ loList, ∃ p ∈ Γ,
      (∀ c ∈ h.children d, p.vals c ≤ extVal Γ X c) ∧ x = p.vals d := by
    intro x hx
    rw [List.mem_filterMap] at hx
    rcases hx with ⟨p, hpΓ, hfp⟩
    by_cases hcond : chVals.all (fun ⟨c, vc⟩ => decide (p.vals c ≤ vc)) = true
    · rw [if_pos hcond] at hfp
      cases hfp
      exact ⟨p, hpΓ, (hlo_iff p).mp hcond, rfl⟩
    · rw [if_neg hcond] at hfp
      cases hfp
  have hhi_mem_imp : ∀ x ∈ hiList, ∃ q ∈ Γ,
      (∀ c ∈ h.children d, extVal Γ X c ≤ q.vals c) ∧ x = q.vals d := by
    intro x hx
    rw [List.mem_filterMap] at hx
    rcases hx with ⟨q, hqΓ, hfq⟩
    by_cases hcond : chVals.all (fun ⟨c, vc⟩ => decide (vc ≤ q.vals c)) = true
    · rw [if_pos hcond] at hfq
      cases hfq
      exact ⟨q, hqΓ, (hhi_iff q).mp hcond, rfl⟩
    · rw [if_neg hcond] at hfq
      cases hfq
  change (∀ p ∈ Γ, (∀ c ∈ h.children d, p.vals c ≤ extVal Γ X c) →
            p.vals d ≤ match listMaxOpt loList with
                       | some l => l
                       | none => match listMinOpt hiList with | some u => u | none => 1) ∧
         (∀ q ∈ Γ, (∀ c ∈ h.children d, extVal Γ X c ≤ q.vals c) →
            (match listMaxOpt loList with
             | some l => l
             | none => match listMinOpt hiList with | some u => u | none => 1) ≤ q.vals d) ∧
         ((match listMaxOpt loList with
           | some l => l
           | none => match listMinOpt hiList with | some u => u | none => 1) = 1 ∨
          ∃ p ∈ Γ, (match listMaxOpt loList with
                    | some l => l
                    | none => match listMinOpt hiList with | some u => u | none => 1) = p.vals d)
  cases hmax : listMaxOpt loList with
  | some l =>
    obtain ⟨p₀, hp₀Γ, hp₀le, hlEq⟩ := hlo_mem_imp l (listMaxOpt_mem hmax)
    refine ⟨?_, ?_, Or.inr ⟨p₀, hp₀Γ, hlEq⟩⟩
    · intro p hpΓ hple
      have hmem : p.vals d ∈ loList := by
        rw [List.mem_filterMap]
        exact ⟨p, hpΓ, by rw [if_pos ((hlo_iff p).mpr hple)]⟩
      obtain ⟨m, hm, hpm⟩ := le_listMaxOpt hmem
      rw [hmax] at hm; cases hm
      exact hpm
    · intro q hqΓ hqle
      rw [hlEq]
      exact hCons d p₀ hp₀Γ q hqΓ hne (fun c hc => Int.le_trans (hp₀le c hc) (hqle c hc))
  | none =>
    have hlo_empty : ∀ p ∈ Γ, ¬ (∀ c ∈ h.children d, p.vals c ≤ extVal Γ X c) := by
      intro p hpΓ hple
      have hmem : p.vals d ∈ loList := by
        rw [List.mem_filterMap]
        exact ⟨p, hpΓ, by rw [if_pos ((hlo_iff p).mpr hple)]⟩
      obtain ⟨m, hm, _⟩ := le_listMaxOpt hmem
      rw [hmax] at hm; cases hm
    cases hmin : listMinOpt hiList with
    | some u =>
      obtain ⟨q₀, hq₀Γ, _, huEq⟩ := hhi_mem_imp u (listMinOpt_mem hmin)
      refine ⟨fun p hpΓ hple => False.elim (hlo_empty p hpΓ hple), ?_, Or.inr ⟨q₀, hq₀Γ, huEq⟩⟩
      intro q hqΓ hqle
      have hmem : q.vals d ∈ hiList := by
        rw [List.mem_filterMap]
        exact ⟨q, hqΓ, by rw [if_pos ((hhi_iff q).mpr hqle)]⟩
      obtain ⟨m, hm, hmq⟩ := listMinOpt_le hmem
      rw [hmin] at hm; cases hm
      exact hmq
    | none =>
      have hhi_empty : ∀ q ∈ Γ, ¬ (∀ c ∈ h.children d, extVal Γ X c ≤ q.vals c) := by
        intro q hqΓ hqle
        have hmem : q.vals d ∈ hiList := by
          rw [List.mem_filterMap]
          exact ⟨q, hqΓ, by rw [if_pos ((hhi_iff q).mpr hqle)]⟩
        obtain ⟨m, hm, _⟩ := listMinOpt_le hmem
        rw [hmin] at hm; cases hm
      exact ⟨fun p hpΓ hple => False.elim (hlo_empty p hpΓ hple),
             fun q hqΓ hqle => False.elim (hhi_empty q hqΓ hqle),
             Or.inl rfl⟩

/--
  Sealed Theorem 1 (`dhrm_extension_exists`):
  Every consistent DHRM case base admits a permissible extension for any base scenario `X`.
-/
theorem dhrm_extension_exists {δ : Type} [FiniteDim δ] {h : DHRMHierarchy δ}
    (Γ : List (DHRMCase h)) (hCons : DHRMConsistent h Γ) (X : DimScenario δ) :
    ∃ c : DHRMCase h, DHRMPermissible Γ X c := by
  have hroot := (extVal_bounds Γ hCons X h.root h.root_nonleaf).2.2
  have hside : ∃ s : Side, extVal Γ X h.root = sideToInt s := by
    rcases hroot with h1 | ⟨p, _, hp⟩
    · exact ⟨.plaintiff, h1⟩
    · exact ⟨p.outcome, hp.trans p.root_matches⟩
  rcases hside with ⟨s, hs⟩
  let c_new : DHRMCase h :=
    { name         := "dhrm_extension"
      vals         := extVal Γ X
      outcome      := s
      root_matches := hs }
  refine ⟨c_new, fun d hleaf => extVal_leaf Γ X d hleaf, ?_⟩
  intro d c₁ hc₁ c₂ hc₂ hne hch
  rcases List.mem_cons.mp hc₁ with rfl | hc₁Γ
  · rcases List.mem_cons.mp hc₂ with rfl | hc₂Γ
    · exact Int.le_refl _
    · exact (extVal_bounds Γ hCons X d hne).2.1 c₂ hc₂Γ hch
  · rcases List.mem_cons.mp hc₂ with rfl | hc₂Γ
    · exact (extVal_bounds Γ hCons X d hne).1 c₁ hc₁Γ hch
    · exact hCons d c₁ hc₁Γ c₂ hc₂Γ hne hch

/--
  Sealed Theorem 2 (`dhrm_non_explosion`):
  A consistent DHRM case base never forces both `.plaintiff` and `.defendant`.
-/
theorem dhrm_non_explosion {δ : Type} [FiniteDim δ] {h : DHRMHierarchy δ}
    (Γ : List (DHRMCase h)) (hCons : DHRMConsistent h Γ) (X : DimScenario δ) :
    ¬ (DHRMForced Γ X .plaintiff ∧ DHRMForced Γ X .defendant) := by
  rintro ⟨hP, hD⟩
  obtain ⟨c, hPerm⟩ := dhrm_extension_exists Γ hCons X
  have hp : c.outcome = .plaintiff := hP c hPerm
  have hd : c.outcome = .defendant := hD c hPerm
  rw [hp] at hd
  cases hd

/-! ### 2. Interval Propagation & Soundness (Theorems 3 & 4) -/

/--
  Bottom-up interval propagation over `h : DHRMHierarchy δ` using exact `Option Int` bounds
  (zero magic sentinels).
-/
def dhrmPropagate {δ : Type} {h : DHRMHierarchy δ}
    (Γ : List (DHRMCase h)) (X : DimScenario δ) (d : δ) : DimInterval :=
  if (h.children d).isEmpty then
    ⟨some (X d), some (X d)⟩
  else
    let chIvs : List (δ × DimInterval) :=
      (h.children d).attach.map (fun ⟨c, hc⟩ =>
        (c, have : h.level c < h.level d := h.acyclic d c hc; dhrmPropagate Γ X c))
    let loList := Γ.filterMap (fun p =>
      if chIvs.all (fun ⟨c, iv⟩ => match iv.lo with | some l => decide (p.vals c ≤ l) | none => false)
      then some (p.vals d) else none)
    let hiList := Γ.filterMap (fun q =>
      if chIvs.all (fun ⟨c, iv⟩ => match iv.hi with | some u => decide (u ≤ q.vals c) | none => false)
      then some (q.vals d) else none)
    ⟨listMaxOpt loList, listMinOpt hiList⟩
termination_by h.level d

/-- Sound polynomial-time forcing decision from root interval bounds. -/
def dhrmPropagateForced {δ : Type} {h : DHRMHierarchy δ}
    (Γ : List (DHRMCase h)) (X : DimScenario δ) : Option Side :=
  let iv := dhrmPropagate Γ X h.root
  if match iv.lo with | some l => decide (0 < l) | none => false then
    some .plaintiff
  else if match iv.hi with | some u => decide (u < 0) | none => false then
    some .defendant
  else
    none

private theorem dhrm_propagate_sound_aux {δ : Type} [FiniteDim δ] {h : DHRMHierarchy δ}
    (Γ : List (DHRMCase h)) (X : DimScenario δ) (c : DHRMCase h)
    (hPerm : DHRMPermissible Γ X c) :
    ∀ n : Nat, ∀ d : δ, h.level d ≤ n → (dhrmPropagate Γ X d).contains (c.vals d) := by
  intro n
  induction n with
  | zero =>
    intro d hlev
    have hleaf : h.children d = [] := by
      cases hch : h.children d with
      | nil => rfl
      | cons ch _ =>
        have hlt := h.acyclic d ch (by simp [hch])
        omega
    rw [dhrmPropagate]
    have hempty : (h.children d).isEmpty = true := by rw [hleaf]; rfl
    rw [if_pos hempty]
    dsimp only [DimInterval.contains]
    have hval := hPerm.1 d hleaf
    rw [hval]
    exact ⟨Int.le_refl _, Int.le_refl _⟩
  | succ k ih =>
    intro d hlev
    by_cases hleaf : h.children d = []
    · rw [dhrmPropagate]
      have hempty : (h.children d).isEmpty = true := by rw [hleaf]; rfl
      rw [if_pos hempty]
      dsimp only [DimInterval.contains]
      have hval := hPerm.1 d hleaf
      rw [hval]
      exact ⟨Int.le_refl _, Int.le_refl _⟩
    · have hne : h.children d ≠ [] := hleaf
      have hnotEmpty : (h.children d).isEmpty = false := by
        cases hch : h.children d with
        | nil => exact absurd hch hne
        | cons _ _ => rfl
      rw [dhrmPropagate]
      simp only [hnotEmpty, Bool.false_eq_true, ↓reduceIte, DimInterval.contains]
      let chIvs : List (δ × DimInterval) :=
        (h.children d).attach.map (fun ⟨ch, hchm⟩ => (ch, dhrmPropagate Γ X ch))
      let loList := Γ.filterMap (fun p =>
        if chIvs.all (fun ⟨ch, iv⟩ => match iv.lo with | some l => decide (p.vals ch ≤ l) | none => false)
        then some (p.vals d) else none)
      let hiList := Γ.filterMap (fun q =>
        if chIvs.all (fun ⟨ch, iv⟩ => match iv.hi with | some u => decide (u ≤ q.vals ch) | none => false)
        then some (q.vals d) else none)
      change (match listMaxOpt loList with | none => True | some l => l ≤ c.vals d) ∧
             (match listMinOpt hiList with | none => True | some u => c.vals d ≤ u)
      constructor
      · apply listMaxOpt_le
        intro x hx
        rw [List.mem_filterMap] at hx
        rcases hx with ⟨p, hpΓ, hfp⟩
        by_cases hcond : chIvs.all (fun ⟨ch, iv⟩ =>
            match iv.lo with | some l => decide (p.vals ch ≤ l) | none => false) = true
        · rw [if_pos hcond] at hfp
          cases hfp
          apply hPerm.2 d p (List.mem_cons_of_mem c hpΓ) c List.mem_cons_self hne
          intro ch hchm
          have hch_lev : h.level ch ≤ k := by
            have := h.acyclic d ch hchm; omega
          have hch_sat := (ih ch hch_lev).1
          have hcond_ch : (match (dhrmPropagate Γ X ch).lo with
              | some l => decide (p.vals ch ≤ l) | none => false) = true := by
            have hall := List.all_eq_true.mp hcond
            exact hall (ch, dhrmPropagate Γ X ch)
              (List.mem_map.mpr ⟨⟨ch, hchm⟩, List.mem_attach _ _, rfl⟩)
          cases hlo : (dhrmPropagate Γ X ch).lo with
          | none => rw [hlo] at hcond_ch; cases hcond_ch
          | some l =>
            rw [hlo] at hcond_ch hch_sat
            exact Int.le_trans (of_decide_eq_true hcond_ch) hch_sat
        · rw [if_neg hcond] at hfp; cases hfp
      · apply le_listMinOpt
        intro x hx
        rw [List.mem_filterMap] at hx
        rcases hx with ⟨q, hqΓ, hfq⟩
        by_cases hcond : chIvs.all (fun ⟨ch, iv⟩ =>
            match iv.hi with | some u => decide (u ≤ q.vals ch) | none => false) = true
        · rw [if_pos hcond] at hfq
          cases hfq
          apply hPerm.2 d c List.mem_cons_self q (List.mem_cons_of_mem c hqΓ) hne
          intro ch hchm
          have hch_lev : h.level ch ≤ k := by
            have := h.acyclic d ch hchm; omega
          have hch_sat := (ih ch hch_lev).2
          have hcond_ch : (match (dhrmPropagate Γ X ch).hi with
              | some u => decide (u ≤ q.vals ch) | none => false) = true := by
            have hall := List.all_eq_true.mp hcond
            exact hall (ch, dhrmPropagate Γ X ch)
              (List.mem_map.mpr ⟨⟨ch, hchm⟩, List.mem_attach _ _, rfl⟩)
          cases hhi : (dhrmPropagate Γ X ch).hi with
          | none => rw [hhi] at hcond_ch; cases hcond_ch
          | some u =>
            rw [hhi] at hcond_ch hch_sat
            exact Int.le_trans hch_sat (of_decide_eq_true hcond_ch)
        · rw [if_neg hcond] at hfq; cases hfq

/--
  Sealed Theorem 3 (`dhrm_propagate_sound`):
  Every permissible extension `c` lies within the propagated interval at every dimension `d`.
-/
theorem dhrm_propagate_sound {δ : Type} [FiniteDim δ] {h : DHRMHierarchy δ}
    (Γ : List (DHRMCase h)) (X : DimScenario δ) (c : DHRMCase h)
    (hPerm : DHRMPermissible Γ X c) :
    ∀ d : δ, (dhrmPropagate Γ X d).contains (c.vals d) :=
  fun d => dhrm_propagate_sound_aux Γ X c hPerm (h.level d) d (Nat.le_refl _)

/--
  Sealed Theorem 4 (`dhrm_propagateForced_sound`):
  Whenever `dhrmPropagateForced Γ X = some s`, `DHRMForced Γ X s` holds.
-/
theorem dhrm_propagateForced_sound {δ : Type} [FiniteDim δ] {h : DHRMHierarchy δ}
    (Γ : List (DHRMCase h)) (X : DimScenario δ) (s : Side)
    (hProp : dhrmPropagateForced Γ X = some s) :
    DHRMForced Γ X s := by
  intro c hPerm
  have hcont := dhrm_propagate_sound Γ X c hPerm h.root
  dsimp [DimInterval.contains] at hcont
  dsimp [dhrmPropagateForced] at hProp
  cases hlo : (dhrmPropagate Γ X h.root).lo with
  | some l =>
    rw [hlo] at hProp hcont
    by_cases hl : 0 < l
    · simp only [decide_eq_true hl, ↓reduceIte] at hProp
      cases hProp
      have hval := hcont.1
      rw [c.root_matches] at hval
      cases hout : c.outcome with
      | plaintiff => rfl
      | defendant => rw [hout] at hval; dsimp [sideToInt] at hval; omega
    · simp only [decide_eq_false hl, Bool.false_eq_true, ↓reduceIte] at hProp
      cases hhi : (dhrmPropagate Γ X h.root).hi with
      | none => rw [hhi] at hProp; cases hProp
      | some u =>
        rw [hhi] at hProp hcont
        by_cases hu : u < 0
        · simp only [decide_eq_true hu, ↓reduceIte] at hProp
          cases hProp
          have hval := hcont.2
          rw [c.root_matches] at hval
          cases hout : c.outcome with
          | defendant => rfl
          | plaintiff => rw [hout] at hval; dsimp [sideToInt] at hval; omega
        · simp only [decide_eq_false hu, Bool.false_eq_true, ↓reduceIte] at hProp
          cases hProp
  | none =>
    rw [hlo] at hProp hcont
    simp only [Bool.false_eq_true, ↓reduceIte] at hProp
    cases hhi : (dhrmPropagate Γ X h.root).hi with
    | none => rw [hhi] at hProp; cases hProp
    | some u =>
      rw [hhi] at hProp hcont
      by_cases hu : u < 0
      · simp only [decide_eq_true hu, ↓reduceIte] at hProp
        cases hProp
        have hval := hcont.2
        rw [c.root_matches] at hval
        cases hout : c.outcome with
        | defendant => rfl
        | plaintiff => rw [hout] at hval; dsimp [sideToInt] at hval; omega
      · simp only [decide_eq_false hu, Bool.false_eq_true, ↓reduceIte] at hProp
        cases hProp

/-! ### 3. Flat Collapse to Result Model (Theorem 5) -/

/--
  Sealed Theorem 5 (`dhrm_flat_iff_result_forced`):
  On a flat (depth-1) hierarchy where every child of `h.root` is a leaf,
  `DHRMForced` coincides exactly with Result-Model dominance over `h.children h.root`.
-/
theorem dhrm_flat_iff_result_forced {δ : Type} [FiniteDim δ] {h : DHRMHierarchy δ}
    (hFlat : ∀ d, d ∈ h.children h.root → h.children d = [])
    (Γ : List (DHRMCase h)) (hCons : DHRMConsistent h Γ) (X : DimScenario δ) (s : Side) :
    DHRMForced Γ X s ↔
      ∃ c ∈ Γ, c.outcome = s ∧ ∀ d ∈ h.children h.root, leForSide s (c.vals d) (X d) := by
  constructor
  · intro hForced
    by_cases hex : ∃ c ∈ Γ, c.outcome = s ∧ ∀ d ∈ h.children h.root, leForSide s (c.vals d) (X d)
    · exact hex
    · exfalso
      let oppVals : δ → Int := fun d =>
        if h.level d = h.level h.root then sideToInt s.flip else extVal Γ X d
      have hopp_root : oppVals h.root = sideToInt s.flip := by
        dsimp [oppVals]; simp
      have hopp_ne_root : ∀ d : δ, d ≠ h.root → oppVals d = extVal Γ X d := by
        intro d hd
        have hlt := h.root_unique_max d hd
        dsimp [oppVals]
        have hne : h.level d ≠ h.level h.root := Nat.ne_of_lt hlt
        simp [hne]
      have hopp_child : ∀ d : δ, ∀ ch ∈ h.children d, oppVals ch = extVal Γ X ch := by
        intro d ch hch
        apply hopp_ne_root
        intro heq
        subst heq
        have hlt := h.acyclic d h.root hch
        by_cases hd : d = h.root
        · subst hd; exact Nat.lt_irrefl _ hlt
        · have hlt2 := h.root_unique_max d hd
          omega
      let c_opp : DHRMCase h :=
        { name         := "flat_counter"
          vals         := oppVals
          outcome      := s.flip
          root_matches := hopp_root }
      have hPerm : DHRMPermissible Γ X c_opp := by
        constructor
        · intro d hleaf
          have hd : d ≠ h.root := fun heq => h.root_nonleaf (heq ▸ hleaf)
          rw [show c_opp.vals d = oppVals d from rfl, hopp_ne_root d hd, extVal_leaf Γ X d hleaf]
        · intro d c₁ hc₁ c₂ hc₂ hne hch
          rcases List.mem_cons.mp hc₁ with rfl | hc₁Γ
          · rcases List.mem_cons.mp hc₂ with rfl | hc₂Γ
            · exact Int.le_refl _
            · by_cases hd : d = h.root
              · subst hd
                rw [show c_opp.vals h.root = sideToInt s.flip from hopp_root]
                cases s with
                | plaintiff =>
                  dsimp [Side.flip, sideToInt]
                  rw [c₂.root_matches]
                  cases c₂.outcome <;> dsimp [sideToInt] <;> omega
                | defendant =>
                  dsimp [Side.flip, sideToInt]
                  rw [c₂.root_matches]
                  cases ho₂ : c₂.outcome with
                  | plaintiff => dsimp [sideToInt]; omega
                  | defendant =>
                    exfalso
                    apply hex
                    refine ⟨c₂, hc₂Γ, ho₂, ?_⟩
                    intro ch hchm
                    have hle := hch ch hchm
                    rw [show c_opp.vals ch = oppVals ch from rfl,
                        hopp_child h.root ch hchm,
                        extVal_leaf Γ X ch (hFlat ch hchm)] at hle
                    exact hle
              · rw [show c_opp.vals d = oppVals d from rfl, hopp_ne_root d hd]
                apply (extVal_bounds Γ hCons X d hne).2.1 c₂ hc₂Γ
                intro ch hchm
                have hle := hch ch hchm
                rw [show c_opp.vals ch = oppVals ch from rfl, hopp_child d ch hchm] at hle
                exact hle
          · rcases List.mem_cons.mp hc₂ with rfl | hc₂Γ
            · by_cases hd : d = h.root
              · subst hd
                rw [show c_opp.vals h.root = sideToInt s.flip from hopp_root]
                cases s with
                | defendant =>
                  dsimp [Side.flip, sideToInt]
                  rw [c₁.root_matches]
                  cases c₁.outcome <;> dsimp [sideToInt] <;> omega
                | plaintiff =>
                  dsimp [Side.flip, sideToInt]
                  rw [c₁.root_matches]
                  cases ho₁ : c₁.outcome with
                  | defendant => dsimp [sideToInt]; omega
                  | plaintiff =>
                    exfalso
                    apply hex
                    refine ⟨c₁, hc₁Γ, ho₁, ?_⟩
                    intro ch hchm
                    have hle := hch ch hchm
                    rw [show c_opp.vals ch = oppVals ch from rfl,
                        hopp_child h.root ch hchm,
                        extVal_leaf Γ X ch (hFlat ch hchm)] at hle
                    exact hle
              · rw [show c_opp.vals d = oppVals d from rfl, hopp_ne_root d hd]
                apply (extVal_bounds Γ hCons X d hne).1 c₁ hc₁Γ
                intro ch hchm
                have hle := hch ch hchm
                rw [show c_opp.vals ch = oppVals ch from rfl, hopp_child d ch hchm] at hle
                exact hle
            · exact hCons d c₁ hc₁Γ c₂ hc₂Γ hne hch
      have hEq := hForced c_opp hPerm
      cases s <;> cases hEq
  · rintro ⟨c, hcΓ, hco, hdom⟩ c_new hPerm
    cases s with
    | plaintiff =>
      have hmono := hPerm.2 h.root c (List.mem_cons_of_mem c_new hcΓ) c_new List.mem_cons_self
        h.root_nonleaf (fun ch hchm => by
          have hleaf := hFlat ch hchm
          rw [hPerm.1 ch hleaf]
          exact hdom ch hchm)
      rw [c.root_matches, c_new.root_matches, hco] at hmono
      cases ho : c_new.outcome with
      | plaintiff => rfl
      | defendant => rw [ho] at hmono; dsimp [sideToInt] at hmono; omega
    | defendant =>
      have hmono := hPerm.2 h.root c_new List.mem_cons_self c (List.mem_cons_of_mem c_new hcΓ)
        h.root_nonleaf (fun ch hchm => by
          have hleaf := hFlat ch hchm
          rw [hPerm.1 ch hleaf]
          exact hdom ch hchm)
      rw [c.root_matches, c_new.root_matches, hco] at hmono
      cases ho : c_new.outcome with
      | defendant => rfl
      | plaintiff => rw [ho] at hmono; dsimp [sideToInt] at hmono; omega

end PrecedentLean.DHRM
