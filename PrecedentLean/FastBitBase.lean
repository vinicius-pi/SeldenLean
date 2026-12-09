import PrecedentLean.Core
import PrecedentLean.ReasonModel

namespace PrecedentLean.FastBitBase

open PrecedentLean

/-- Injective indexing of a finite factor atom type into `Fin 64`. -/
class BitIndex (α : Type) where
  toFin : α → Fin 64
  toFin_injective : Function.Injective toFin

instance (priority := low) {α : Type} [BitIndex α] : DecidableEq α := fun a b =>
  if h : BitIndex.toFin a = BitIndex.toFin b then
    isTrue (BitIndex.toFin_injective h)
  else
    isFalse (fun hab => h (congrArg BitIndex.toFin hab))

/-- Read bit `i` of a 64-bit mask. -/
@[inline] def hasBit (m : UInt64) (i : Fin 64) : Bool :=
  m.toBitVec.getLsbD i.val

/-- O(1) bitwise subset check: `a ⊆ b` iff `(a &&& b) == a`. -/
@[inline] def maskSub (a b : UInt64) : Bool :=
  (a &&& b) == a

/-- Single-bit 64-bit mask for index `i`. -/
@[inline] def bitOf (i : Fin 64) : UInt64 :=
  (1 : UInt64) <<< UInt64.ofNat i.val

/-- Bit-packed scenario with separate plaintiff and defendant masks. -/
structure BitScenario where
  pMask : UInt64
  dMask : UInt64
  deriving DecidableEq, Repr

/-- Select the scenario mask for side `s`. -/
@[inline] def BitScenario.maskFor (X : BitScenario) : Side → UInt64
  | .plaintiff => X.pMask
  | .defendant => X.dMask

/-- Bit-packed precedent case. -/
structure BitCase where
  pMask     : UInt64
  dMask     : UInt64
  ratioMask : UInt64
  outcome   : Side
  deriving DecidableEq, Repr

/-- Select the case facts mask for side `s`. -/
@[inline] def BitCase.factsFor (c : BitCase) : Side → UInt64
  | .plaintiff => c.pMask
  | .defendant => c.dMask

/-- Encode all factors in `fs` favoring side `s` into a 64-bit mask. -/
def encodeSideMask {α : Type} [BitIndex α] (fs : List (Factor α)) (s : Side) : UInt64 :=
  fs.foldl (fun acc f => if f.side == s then acc ||| bitOf (BitIndex.toFin f.id) else acc) 0

/-- Encode a `Scenario α` into a `BitScenario`. -/
def encodeScenario {α : Type} [BitIndex α] (X : Scenario α) : BitScenario :=
  { pMask := encodeSideMask X .plaintiff
    dMask := encodeSideMask X .defendant }

/-- Encode a `Case α` into a `BitCase`. -/
def encodeCase {α : Type} [BitIndex α] (c : Case α) : BitCase :=
  { pMask     := encodeSideMask c.facts .plaintiff
    dMask     := encodeSideMask c.facts .defendant
    ratioMask := encodeSideMask c.ratio c.outcome
    outcome   := c.outcome }

/-- O(1) bitwise pairwise conflict check. -/
@[inline] def bitPairwiseConflict (c₁ c₂ : BitCase) : Bool :=
  (c₁.outcome == c₂.outcome.flip) &&
  maskSub c₁.ratioMask (c₂.factsFor c₁.outcome) &&
  maskSub c₂.ratioMask (c₁.factsFor c₂.outcome)

/-- O(n²) bitwise consistency check over an encoded case base. -/
def fastIsConsistent (Γ : List BitCase) : Bool :=
  !(Γ.any fun c₁ => Γ.any fun c₂ => bitPairwiseConflict c₁ c₂)

/-- O(n²) bitwise permissibility check for adding `c_new` to `Γ`. -/
def fastPermissible (Γ : List BitCase) (c_new : BitCase) : Bool :=
  fastIsConsistent (c_new :: Γ)

/-- O(n) bitwise bindingness check for outcome `s` in scenario `X`. -/
def fastRequired (Γ : List BitCase) (X : BitScenario) (s : Side) : Bool :=
  Γ.any fun c =>
    (c.outcome == s) &&
    maskSub c.ratioMask (X.maskFor s) &&
    maskSub (X.maskFor s.flip) (c.factsFor s.flip)

/-- O(1) bitwise extractor for distinguishing factors of `c` against `X`. -/
@[inline] def fastDistinguishing (c : BitCase) (X : BitScenario) : UInt64 :=
  X.maskFor c.outcome.flip &&& ~~~(c.factsFor c.outcome.flip)

/-! ### Bit-level helper lemmas -/

theorem hasBit_zero (i : Fin 64) : hasBit 0 i = false := by
  simp [hasBit]

theorem hasBit_or (a b : UInt64) (i : Fin 64) :
    hasBit (a ||| b) i = (hasBit a i || hasBit b i) := by
  simp [hasBit, UInt64.toBitVec_or, BitVec.getLsbD_or]

theorem hasBit_and (a b : UInt64) (i : Fin 64) :
    hasBit (a &&& b) i = (hasBit a i && hasBit b i) := by
  simp [hasBit, UInt64.toBitVec_and, BitVec.getLsbD_and]

theorem hasBit_not (a : UInt64) (i : Fin 64) :
    hasBit (~~~a) i = !(hasBit a i) := by
  simp [hasBit, UInt64.toBitVec_not, BitVec.getLsbD_not, i.isLt]

theorem hasBit_bitOf (j i : Fin 64) :
    hasBit (bitOf j) i = decide (i = j) := by
  have hmod1 : j.val % 2 ^ 64 % 64 = j.val := by have := j.isLt; omega
  have hmod2 : j.val % 64 = j.val := by have := j.isLt; omega
  simp only [hasBit, bitOf, UInt64.toBitVec_shiftLeft, UInt64.toNat_ofNat,
    UInt64.toBitVec_ofNat, BitVec.shiftLeft_eq', BitVec.toNat_umod, BitVec.toNat_ofNat,
    hmod1, hmod2, Nat.mod_eq_of_lt j.isLt, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  simp only [i.isLt, decide_true, Bool.true_and, Nat.mod_eq_of_lt j.isLt]
  by_cases hlt : i.val < j.val
  · have hne : i ≠ j := fun h => Nat.lt_irrefl _ (h ▸ hlt)
    simp [hlt, hne]; intro _; omega
  · by_cases heq : i.val = j.val
    · have hij : i = j := Fin.ext heq
      simp [hlt, heq, hij]; omega
    · have hne : i ≠ j := fun h => heq (congrArg Fin.val h)
      simp [hlt, hne]; intro _; omega

private theorem encodeSideMask_foldl_hasBit {α : Type} [BitIndex α]
    (fs : List (Factor α)) (s : Side) (acc : UInt64) (i : Fin 64) :
    hasBit (fs.foldl (fun a f => if f.side == s then a ||| bitOf (BitIndex.toFin f.id) else a) acc) i = true ↔
      hasBit acc i = true ∨ ∃ f ∈ fs, f.side = s ∧ BitIndex.toFin f.id = i := by
  induction fs generalizing acc with
  | nil =>
    simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hxs : x.side = s
    · simp only [hxs, beq_self_eq_true, ↓reduceIte, hasBit_or, Bool.or_eq_true, hasBit_bitOf,
        decide_eq_true_eq]
      constructor
      · rintro ((hacc | hxi) | ⟨f, hf, hfs, hfi⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨x, Or.inl rfl, hxs, hxi.symm⟩
        · exact Or.inr ⟨f, Or.inr hf, hfs, hfi⟩
      · rintro (hacc | ⟨f, (rfl | hf), hfs, hfi⟩)
        · exact Or.inl (Or.inl hacc)
        · exact Or.inl (Or.inr hfi.symm)
        · exact Or.inr ⟨f, hf, hfs, hfi⟩
    · have hbeq : (x.side == s) = false := beq_false_of_ne hxs
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (hacc | ⟨f, hf, hfs, hfi⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨f, Or.inr hf, hfs, hfi⟩
      · rintro (hacc | ⟨f, (rfl | hf), hfs, hfi⟩)
        · exact Or.inl hacc
        · exact absurd hfs hxs
        · exact Or.inr ⟨f, hf, hfs, hfi⟩

/-! ### Sealed Equivalence Theorems -/

/-- 1. Bitwise subset iff bit-by-bit implication. -/
theorem maskSub_iff_bit_imp (a b : UInt64) :
    maskSub a b = true ↔ ∀ i : Fin 64, hasBit a i = true → hasBit b i = true := by
  simp only [maskSub, beq_iff_eq, hasBit]
  constructor
  · intro h i ha
    have hbv : (a &&& b).toBitVec = a.toBitVec := congrArg UInt64.toBitVec h
    have hbit := congrArg (fun v => v.getLsbD i.val) hbv
    simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, ha, Bool.true_and] at hbit
    exact hbit
  · intro h
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt64.toBitVec_and, BitVec.getLsbD_and]
    cases ha : a.toBitVec.getLsbD i
    · simp
    · simp [h ⟨i, hi⟩ ha]

/-- 2. Bit `i` is set in `encodeSideMask fs s` iff some `s`-factor in `fs` maps to `i`. -/
theorem encodeSideMask_hasBit {α : Type} [BitIndex α]
    (fs : List (Factor α)) (s : Side) (i : Fin 64) :
    hasBit (encodeSideMask fs s) i = true ↔
      ∃ f ∈ fs, f.side = s ∧ BitIndex.toFin f.id = i := by
  unfold encodeSideMask
  rw [encodeSideMask_foldl_hasBit, hasBit_zero]
  simp

private theorem encodeSideMask_sub_iff {α : Type} [BitIndex α]
    (A B : List (Factor α)) (s : Side) (hPol : ∀ f ∈ A, f.side = s) :
    maskSub (encodeSideMask A s) (encodeSideMask B s) = true ↔ SubFactors A B := by
  rw [maskSub_iff_bit_imp]
  constructor
  · intro h f hf
    have hfs : f.side = s := hPol f hf
    have hA : hasBit (encodeSideMask A s) (BitIndex.toFin f.id) = true :=
      (encodeSideMask_hasBit A s _).mpr ⟨f, hf, hfs, rfl⟩
    have hB := (encodeSideMask_hasBit B s _).mp (h _ hA)
    rcases hB with ⟨g, hgB, hgs, hgi⟩
    have hid : g.id = f.id := BitIndex.toFin_injective hgi
    have hgf : g = f := by
      cases g; cases f
      simp only at hid hgs hfs
      subst hid; rw [hgs, ← hfs]
    exact hgf ▸ hgB
  · intro hSub i hA
    rcases (encodeSideMask_hasBit A s i).mp hA with ⟨f, hfA, hfs, hfi⟩
    exact (encodeSideMask_hasBit B s i).mpr ⟨f, hSub f hfA, hfs, hfi⟩

private theorem factsFor_encodeCase {α : Type} [BitIndex α] (c : Case α) (s : Side) :
    (encodeCase c).factsFor s = encodeSideMask c.facts s := by
  cases s <;> rfl

private theorem maskFor_encodeScenario {α : Type} [BitIndex α] (X : Scenario α) (s : Side) :
    (encodeScenario X).maskFor s = encodeSideMask X s := by
  cases s <;> rfl

/-- 3. Bitwise pairwise conflict iff kernel `PairwiseConflict`. -/
theorem bitPairwiseConflict_iff {α : Type} [BitIndex α] (c₁ c₂ : Case α) :
    bitPairwiseConflict (encodeCase c₁) (encodeCase c₂) = true ↔
      PairwiseConflict c₁ c₂ := by
  simp only [bitPairwiseConflict, PairwiseConflict, factsFor_encodeCase,
    Bool.and_eq_true, beq_iff_eq]
  dsimp only [encodeCase]
  rw [encodeSideMask_sub_iff c₁.ratio c₂.facts c₁.outcome c₁.ratio_polarity]
  rw [encodeSideMask_sub_iff c₂.ratio c₁.facts c₂.outcome c₂.ratio_polarity]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- 4. Fast consistency checker iff kernel `Consistent`. -/
theorem fastIsConsistent_iff_consistent {α : Type} [BitIndex α] (Γ : CaseBase α) :
    fastIsConsistent (Γ.map encodeCase) = true ↔ Consistent Γ := by
  unfold fastIsConsistent Consistent
  rw [inconsistent_iff_pairwise_conflict]
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Bool.not_eq_true]
  constructor
  · intro h ⟨c₁, hc₁, c₂, hc₂, hconf⟩
    have hfalse := h c₁ hc₁ c₂ hc₂
    have htrue := (bitPairwiseConflict_iff c₁ c₂).mpr hconf
    rw [hfalse] at htrue
    contradiction
  · intro h c₁ hc₁ c₂ hc₂
    cases hb : bitPairwiseConflict (encodeCase c₁) (encodeCase c₂)
    · rfl
    · exact absurd ⟨c₁, hc₁, c₂, hc₂, (bitPairwiseConflict_iff c₁ c₂).mp hb⟩ h

/-- 5. Fast permissibility checker iff kernel `Permissible`. -/
theorem fastPermissible_iff_permissible {α : Type} [BitIndex α]
    (Γ : CaseBase α) (c_new : Case α) :
    fastPermissible (Γ.map encodeCase) (encodeCase c_new) = true ↔
      Permissible Γ c_new := by
  unfold fastPermissible Permissible
  have hmap : encodeCase c_new :: Γ.map encodeCase = (c_new :: Γ).map encodeCase := rfl
  rw [hmap]
  exact fastIsConsistent_iff_consistent (c_new :: Γ)

/-- 6. Fast bindingness checker iff kernel `Required`. -/
theorem fastRequired_iff_required {α : Type} [BitIndex α]
    (Γ : CaseBase α) (X : Scenario α) (s : Side) :
    fastRequired (Γ.map encodeCase) (encodeScenario X) s = true ↔
      Required Γ X s := by
  unfold fastRequired Required
  simp only [List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨bc, ⟨c, hcΓ, rfl⟩, hcond⟩
    simp only [factsFor_encodeCase, maskFor_encodeScenario, Bool.and_eq_true, beq_iff_eq] at hcond
    dsimp only [encodeCase] at hcond
    rcases hcond with ⟨⟨hco, hR⟩, hOpp⟩
    refine ⟨c, hcΓ, hco, ?_, ?_⟩
    · rw [hco] at hR
      exact (encodeSideMask_sub_iff c.ratio X s (fun f hf => hco ▸ c.ratio_polarity f hf)).mp hR
    · intro f hf
      have hfX : f ∈ X := (List.mem_filter.mp hf).1
      have hfs : f.side = s.flip := beq_iff_eq.mp (List.mem_filter.mp hf).2
      have hXbit : hasBit (encodeSideMask X s.flip) (BitIndex.toFin f.id) = true :=
        (encodeSideMask_hasBit X s.flip _).mpr ⟨f, hfX, hfs, rfl⟩
      have hcbit := (maskSub_iff_bit_imp _ _).mp hOpp _ hXbit
      rcases (encodeSideMask_hasBit c.facts s.flip _).mp hcbit with ⟨g, hgc, hgs, hgi⟩
      have hid : g.id = f.id := BitIndex.toFin_injective hgi
      have hgf : g = f := by
        cases g; cases f
        simp only at hid hgs hfs
        subst hid; rw [hgs, ← hfs]
      exact hgf ▸ hgc
  · rintro ⟨c, hcΓ, hco, hRX, hXfc⟩
    refine ⟨encodeCase c, ⟨c, hcΓ, rfl⟩, ?_⟩
    simp only [factsFor_encodeCase, maskFor_encodeScenario, Bool.and_eq_true, beq_iff_eq]
    dsimp only [encodeCase]
    refine ⟨⟨hco, ?_⟩, ?_⟩
    · rw [hco]
      exact (encodeSideMask_sub_iff c.ratio X s (fun f hf => hco ▸ c.ratio_polarity f hf)).mpr hRX
    · rw [maskSub_iff_bit_imp]
      intro i hXbit
      rcases (encodeSideMask_hasBit X s.flip i).mp hXbit with ⟨f, hfX, hfs, hfi⟩
      have hfFor : f ∈ X.forSide s.flip :=
        List.mem_filter.mpr ⟨hfX, beq_iff_eq.mpr hfs⟩
      exact (encodeSideMask_hasBit c.facts s.flip i).mpr ⟨f, hXfc f hfFor, hfs, hfi⟩

/-- 7. Exact specification of `fastDistinguishing` against `distinguishingFactors`. -/
theorem fastDistinguishing_spec {α : Type} [BitIndex α]
    (c : Case α) (X : Scenario α) (i : Fin 64) :
    hasBit (fastDistinguishing (encodeCase c) (encodeScenario X)) i = true ↔
      ∃ f ∈ distinguishingFactors c X, BitIndex.toFin f.id = i := by
  unfold fastDistinguishing distinguishingFactors
  simp only [factsFor_encodeCase, maskFor_encodeScenario,
    hasBit_and, hasBit_not, Bool.and_eq_true, Bool.not_eq_true']
  dsimp only [encodeCase]
  rw [encodeSideMask_hasBit]
  constructor
  · rintro ⟨⟨f, hfX, hfs, hfi⟩, hnot⟩
    refine ⟨f, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hfX, beq_iff_eq.mpr hfs⟩, ?_⟩, hfi⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hfc
    have hbit : hasBit (encodeSideMask c.facts c.outcome.flip) i = true :=
      (encodeSideMask_hasBit c.facts c.outcome.flip i).mpr ⟨f, hfc, hfs, hfi⟩
    rw [hnot] at hbit
    contradiction
  · rintro ⟨f, hf, hfi⟩
    have hf' := List.mem_filter.mp hf
    have hfFor := List.mem_filter.mp hf'.1
    have hfX : f ∈ X := hfFor.1
    have hfs : f.side = c.outcome.flip := beq_iff_eq.mp hfFor.2
    have hnotc : f ∉ c.facts := by
      have h := hf'.2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact h
    refine ⟨⟨f, hfX, hfs, hfi⟩, ?_⟩
    cases hbit : hasBit (encodeSideMask c.facts c.outcome.flip) i
    · rfl
    · exfalso
      rcases (encodeSideMask_hasBit c.facts c.outcome.flip i).mp hbit with ⟨g, hgc, hgs, hgi⟩
      have hid : g.id = f.id := BitIndex.toFin_injective (hgi.trans hfi.symm)
      have hgf : g = f := by
        cases g; cases f
        simp only at hid hgs hfs
        subst hid; rw [hgs, ← hfs]
      exact hnotc (hgf ▸ hgc)

/-- 8. Soundness wrapper: extract `Consistent Γ` from `fastIsConsistent`. -/
theorem consistent_of_fastIsConsistent {α : Type} [BitIndex α] (Γ : CaseBase α)
    (h : fastIsConsistent (Γ.map encodeCase) = true) : Consistent Γ :=
  (fastIsConsistent_iff_consistent Γ).mp h

/-- 9. Soundness wrapper: extract `Required Γ X s` from `fastRequired`. -/
theorem required_of_fastRequired {α : Type} [BitIndex α]
    (Γ : CaseBase α) (X : Scenario α) (s : Side)
    (h : fastRequired (Γ.map encodeCase) (encodeScenario X) s = true) : Required Γ X s :=
  (fastRequired_iff_required Γ X s).mp h

end PrecedentLean.FastBitBase
