import PrecedentLean.Benchmarks.TypeCDiagram

namespace PrecedentLean.Benchmarks.ECHRBench

open PrecedentLean PrecedentLean.Dimensions PrecedentLean.DHRM

private theorem echrMini_flat :
    ∀ d, d ∈ echrMiniHierarchy.children echrMiniHierarchy.root →
      echrMiniHierarchy.children d = [] := by
  intro d hd
  simp only [echrMiniHierarchy, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> rfl

/--
  Sealed Theorem 2 (`echr_type_c_witness_audited`):
  Kernel-checked ECHR Art. 6 DHRM Type C witness:
  1. `[brandstetterDHRM]` is `DHRMConsistent`.
  2. `echrWeakDispute` (which would be forced under binary intermediate concepts) is `DHRMOpen`.
  3. `echrStrongDispute` is `DHRMForced` to `.plaintiff` via `dhrm_propagateForced_sound`.
-/
theorem echr_type_c_witness_audited :
    DHRMConsistent echrMiniHierarchy [brandstetterDHRM] ∧
    DHRMOpen [brandstetterDHRM] echrWeakDispute ∧
    DHRMForced [brandstetterDHRM] echrStrongDispute .plaintiff := by
  have hCons : DHRMConsistent echrMiniHierarchy [brandstetterDHRM] := by decide
  have hOpen : DHRMOpen [brandstetterDHRM] echrWeakDispute := by
    constructor
    · rw [dhrm_flat_iff_result_forced echrMini_flat [brandstetterDHRM] hCons echrWeakDispute .plaintiff]
      decide
    · rw [dhrm_flat_iff_result_forced echrMini_flat [brandstetterDHRM] hCons echrWeakDispute .defendant]
      decide
  have hStrong : DHRMForced [brandstetterDHRM] echrStrongDispute .plaintiff := by
    rw [dhrm_flat_iff_result_forced echrMini_flat [brandstetterDHRM] hCons echrStrongDispute .plaintiff]
    decide
  exact ⟨hCons, hOpen, hStrong⟩

end PrecedentLean.Benchmarks.ECHRBench
