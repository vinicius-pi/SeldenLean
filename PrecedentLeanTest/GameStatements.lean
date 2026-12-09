import Lean.PrivateName
import PrecedentLean.GameTheory

/-! Snapshot of explicit target propositions for local comparator construction. -/

set_option autoImplicit false
universe u

/-- The comparator compares constant identities. Some sealed propositions name
private data. Resolve those original data constants only in the specification. -/
local macro "privateRef% " mod:ident decl:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore mod.getId decl.getId))

namespace PrecedentLean.UniformReadings
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver
variable {Reading : Type}

-- Source module: PrecedentLean.UniformReadings
theorem Statement.uniform_legal_ratio_iff_hits (F : ReadingFamily Reading)
    {f : Filing Nat} {r : Case Nat} {k : Nat} (hm : MatchesFiling f r) :
    (∀ ω, F.toInvocable.admits ω → LegalReplyBounded k (F.docket ω) f r) ↔
      r.ratio.length ≤ k ∧ Hits (r.ratio.map Factor.id) (jointRows F f r.outcome) := by
  apply _root_.PrecedentLean.UniformReadings.uniform_legal_ratio_iff_hits <;> assumption

end PrecedentLean.UniformReadings

namespace PrecedentLean.UniformReadings.Sharp
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver
variable {Reading : Type}

-- Source module: PrecedentLean.UniformReadings
theorem Statement.sharp_width :
    AdmissibleFiling filing ∧ Consistent (family.readings.flatMap family.docket) ∧
    (∀ ω ∈ family.readings, ∀ s : Side, ∃ r : Case Nat,
      r.outcome = s ∧ LegalReplyBounded 1 (family.docket ω) filing r) ∧
    (¬ ∃ r : Case Nat, ∀ ω ∈ family.readings, LegalReplyBounded 1 (family.docket ω) filing r) ∧
    (∀ s : Side, ∃ r : Case Nat, r.outcome = s ∧
      ∀ ω ∈ family.readings, LegalReplyBounded 2 (family.docket ω) filing r) := by
  apply _root_.PrecedentLean.UniformReadings.Sharp.sharp_width <;> assumption

end PrecedentLean.UniformReadings.Sharp

namespace PrecedentLean.ContinuationMemory
open PrecedentGames BoundedWidthGames

-- Source module: PrecedentLean.ContinuationMemory
theorem Statement.same_menu_iff_all_continuations (k : Nat) (A B : CaseBase Nat) :
    SameMenu k A B ↔ ∀ h, Trace k A h ↔ Trace k B h := by
  apply _root_.PrecedentLean.ContinuationMemory.same_menu_iff_all_continuations <;> assumption

end PrecedentLean.ContinuationMemory

namespace PrecedentLean.AdaptiveReadings
open PrecedentGames BoundedWidthGames UniformReadings ContinuationMemory

-- Source module: PrecedentLean.AdaptiveReadings
theorem Statement.identifies_iff_no_shared_transcript (π : Policy) (k n : Nat)
    (h : History) (A B : CaseBase Nat) :
    Identifies π k n h A B ↔ Playable π k n h A B ∧ ¬ Shared π k n h A B := by
  apply _root_.PrecedentLean.AdaptiveReadings.identifies_iff_no_shared_transcript <;> assumption

-- Source module: PrecedentLean.AdaptiveReadings
theorem Statement.sharp_identification :
    Identifies (fun _ => Sharp.filing) 1 1 [] (Sharp.family.docket false)
      (Sharp.family.docket true) := by
  apply _root_.PrecedentLean.AdaptiveReadings.sharp_identification <;> assumption

-- Source module: PrecedentLean.AdaptiveReadings
theorem Statement.separating_trace_without_identification :
    (∃ r, Trace 1 [] [(Sharp.filing, r)] ∧
      ¬ Trace 1 (Sharp.family.docket false) [(Sharp.filing, r)]) ∧
    (∀ (π : Policy) k n, ¬ Identifies π k n [] [] (Sharp.family.docket false)) := by
  apply _root_.PrecedentLean.AdaptiveReadings.separating_trace_without_identification <;> assumption

end PrecedentLean.AdaptiveReadings

namespace PrecedentLean.ProbeWidth
open PrecedentGames BoundedWidthGames UniformReadings ContinuationMemory

-- Source module: PrecedentLean.ProbeWidth
theorem Statement.filtered_iff {r : Case Nat} {a : Bool} (ha : Survives r a) (k : Nat) :
    Feasible (Survives r) (privateRef% PrecedentLean.ProbeWidth PrecedentLean.ProbeWidth.base) k ↔ 1 ≤ k := by
  apply _root_.PrecedentLean.ProbeWidth.filtered_iff <;> assumption

-- Source module: PrecedentLean.ProbeWidth
theorem Statement.appended_iff {r : Case Nat} {a : Bool} (ha : Survives r a) (k : Nat) :
    Feasible (Survives r) (fun ω => r :: (privateRef% PrecedentLean.ProbeWidth PrecedentLean.ProbeWidth.base) ω) k ↔ r.outcome = .plaintiff ∧ 1 ≤ k := by
  apply _root_.PrecedentLean.ProbeWidth.appended_iff <;> assumption

-- Source module: PrecedentLean.ProbeWidth
theorem Statement.branches_playable :
    (∀ a s, ∃ r : Case Nat, r.outcome = s ∧ Survives r a) ∧
    (∀ r a, Survives r a → LegalReplyBounded 1 (r :: (privateRef% PrecedentLean.ProbeWidth PrecedentLean.ProbeWidth.base) a) Sharp.filing r) := by
  apply _root_.PrecedentLean.ProbeWidth.branches_playable <;> assumption

end PrecedentLean.ProbeWidth

namespace PrecedentLean.PostRulingWidth
open PrecedentGames BoundedWidthGames UniformReadings ContinuationMemory ReplyObligations VerifiedSolver
variable {Reading : Type}

-- Source module: PrecedentLean.PostRulingWidth
theorem Statement.post_width_iff_hits (F : ReadingFamily Reading) (probe next : Filing Nat) (s : Side)
    (b k : Nat) (r : Case Nat) (possible : ∃ ω, Survives F probe b r ω) :
    (∃ x : Case Nat, x.outcome = s ∧ ∀ ω, Survives F probe b r ω →
      LegalReplyBounded k (r :: F.docket ω) next x) ↔
    ∃ S : List Nat, S.length ≤ k ∧ Hits S (rows [r] next s) ∧
      ∀ ω, Survives F probe b r ω → Hits S (rows (F.docket ω) next s) := by
  apply _root_.PrecedentLean.PostRulingWidth.post_width_iff_hits <;> assumption

-- Source module: PrecedentLean.PostRulingWidth
theorem Statement.refiling_obstruction :
    ∃ r : Case Nat, r.outcome = .defendant ∧ Survives Sharp.family Sharp.filing 1 r false ∧
      ProbeWidth.Feasible (ProbeWidth.Survives r) Sharp.family.docket 1 ∧
      ∀ k, ¬ ∃ S : List Nat, S.length ≤ k ∧ Hits S (rows [r] Sharp.filing .plaintiff) ∧
        ∀ ω, Survives Sharp.family Sharp.filing 1 r ω →
          Hits S (rows (Sharp.family.docket ω) Sharp.filing .plaintiff) := by
  apply _root_.PrecedentLean.PostRulingWidth.refiling_obstruction <;> assumption

end PrecedentLean.PostRulingWidth

namespace PrecedentLean.PostRulingWidth.Overlap
open PrecedentGames BoundedWidthGames UniformReadings ContinuationMemory ReplyObligations VerifiedSolver
variable {Reading : Type}

-- Source module: PrecedentLean.PostRulingWidth
theorem Statement.every_branch_iff (k : Nat) (r : Case Nat) (possible : ∃ a, Survives family probe 1 r a) :
    (∃ x : Case Nat, x.outcome = .plaintiff ∧ ∀ b, Survives family probe 1 r b →
      LegalReplyBounded k ((privateRef% PrecedentLean.PostRulingWidth PrecedentLean.PostRulingWidth.Overlap.docket) b) followup x ∧
      LegalReplyBounded k (r :: (privateRef% PrecedentLean.PostRulingWidth PrecedentLean.PostRulingWidth.Overlap.docket) b) followup x) ↔ 1 ≤ k := by
  apply _root_.PrecedentLean.PostRulingWidth.Overlap.every_branch_iff <;> assumption

end PrecedentLean.PostRulingWidth.Overlap

namespace PrecedentLean.EpistemicGames
open PrecedentGames BoundedWidthGames
variable {ι : Type u} {α : Type}

-- Source module: PrecedentLean.EpistemicGames
theorem Statement.uniformWins_singleton_iff (k h : Nat) (i : ι) (D : ι → CaseBase α)
    (P : List (Filing α)) (q : Scenario α) (s : Side) :
    UniformWinsWithin k h (fun j ↦ j = i) D P q s ↔ Win k h P (D i) q s := by
  apply _root_.PrecedentLean.EpistemicGames.uniformWins_singleton_iff <;> assumption

end PrecedentLean.EpistemicGames

namespace PrecedentLean.EpistemicGames
open PrecedentGames BoundedWidthGames
variable {ι : Type u} {α : Type}
variable [DecidableEq α]

-- Source module: PrecedentLean.EpistemicGames
theorem Statement.epistemic_no_refiling {k h q s} {alive : ι → Prop} {docket : ι → CaseBase α}
    {pool : List (Filing α)} (win : UniformWinsWithin k h alive docket pool q s) :
    UniformWinsWithin k pool.eraseDups.length alive docket pool q s := by
  apply _root_.PrecedentLean.EpistemicGames.epistemic_no_refiling <;> assumption

omit [DecidableEq α] in
-- Source module: PrecedentLean.EpistemicGames
theorem Statement.epistemic_all_horizon_defense {k P q s}
    {I : (ι → Prop) → (ι → CaseBase α) → Prop}
    (blocks : ∀ A D, I A D → ¬ ∀ i, A i → ParaForced (D i) q s)
    (step : ∀ A D, I A D → ∀ f ∈ P, AdmissibleFiling f →
      (∀ i, A i → ∃ r, LegalReplyBounded k (D i) f r) →
      ∃ r, (∃ i, After k A D f r i) ∧ I (After k A D f r) (fun i ↦ r :: D i))
    {A D} (initial : I A D) (n : Nat) : ¬ UniformWinsWithin k n A D P q s := by
  apply _root_.PrecedentLean.EpistemicGames.epistemic_all_horizon_defense <;> assumption

end PrecedentLean.EpistemicGames

namespace PrecedentLean.EpistemicGames
open PrecedentGames BoundedWidthGames
variable {ι : Type u} {α : Type}
variable [DecidableEq α]
open Capture

-- Source module: PrecedentLean.EpistemicGames
theorem Statement.epistemic_capture_impossibility_separation :
    opposing.facts = target ∧ opposing.outcome = .defendant ∧ opposing.ratio.length = 1 ∧
    Consistent (opposing :: (docket false ++ docket true)) ∧
    (∀ w, ∀ c ∈ docket w, c.ratio.length = 1) ∧
    pool.length = 2 ∧ pool.Nodup ∧
    (∀ w, ∀ f ∈ pool, AdmissibleFiling f ∧ ∃ r, LegalReplyBounded 1 (docket w) f r) ∧
    (∀ w, Win 1 1 pool (docket w) target .plaintiff) ∧
    ∀ n, ¬ UniformWinsWithin 1 n (fun _ ↦ True) docket pool target .plaintiff := by
  apply _root_.PrecedentLean.EpistemicGames.epistemic_capture_impossibility_separation <;> assumption

-- Source module: PrecedentLean.EpistemicGames
theorem Statement.epistemic_horizon_penalty :
    probe ∉ pool ∧ AdmissibleFiling probe ∧
    (∀ w, ¬ Win 1 0 (probe :: pool) (docket w) target .plaintiff) ∧
    (∀ w, Win 1 1 (probe :: pool) (docket w) target .plaintiff) ∧
    (¬ UniformWinsWithin 1 1 (fun _ ↦ True) docket (probe :: pool) target .plaintiff) ∧
    (UniformWinsWithin 1 2 (fun _ ↦ True) docket (probe :: pool) target .plaintiff) ∧
    (∀ w, ∃ r, LegalReplyBounded 1 (docket w) probe r) ∧
    (∀ r, (∃ w, LegalReplyBounded 1 (docket w) probe r) →
      UniformWinsWithin 1 1 (After 1 (fun _ ↦ True) docket probe r)
        (fun w ↦ r :: docket w) pool target .plaintiff) := by
  apply _root_.PrecedentLean.EpistemicGames.epistemic_horizon_penalty <;> assumption

end PrecedentLean.EpistemicGames

namespace PrecedentLean.EpistemicGames
open PrecedentGames BoundedWidthGames
variable {ι : Type u} {α : Type}
variable [DecidableEq α]
open PostRulingWidth

-- Source module: PrecedentLean.EpistemicGames
theorem Statement.amortized_probe_savings (N : Nat) :
    let fs := (List.range N).map followup
    fs.length = N ∧ fs.Nodup ∧
    (∀ f ∈ fs, AdmissibleFiling f ∧ f ≠ Overlap.probe ∧
      ∀ k, CommonPlaintiff k (fun a ↦ a ∈ Overlap.family.readings) Overlap.family.docket f ↔ 2 ≤ k) ∧
    (∀ a s, Survives Overlap.family Overlap.probe 1 (Overlap.unitRuling 1 s a) a) ∧
    (∀ r, (∃ a, Survives Overlap.family Overlap.probe 1 r a) → ∀ f ∈ fs,
      (∀ k, CommonPlaintiff k (Survives Overlap.family Overlap.probe 1 r)
        (fun a ↦ r :: Overlap.family.docket a) f ↔ 1 ≤ k) ∧
      ∃ x : Case Nat, x.outcome = .plaintiff ∧ ∀ a, Survives Overlap.family Overlap.probe 1 r a →
        ∀ H : CaseBase Nat, Consistent (H ++ r :: Overlap.family.docket a) →
          (∀ t ∈ H, t.outcome = .plaintiff) →
          LegalReplyBounded 1 (H ++ r :: Overlap.family.docket a) f x) ∧
    (2 ≤ N → 1 + N < 2 * N) := by
  apply _root_.PrecedentLean.EpistemicGames.amortized_probe_savings <;> assumption

end PrecedentLean.EpistemicGames

namespace PrecedentLean.EmpiricalSpectrum
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver ContinuationMemory AdaptiveReadings

-- Source module: PrecedentLean.EmpiricalSpectrum
theorem Statement.jan15_width_one :
    AdmissibleFiling jan15 ∧
    (∃ r, r.ratio = [(privateRef% PrecedentLean.EmpiricalSpectrum PrecedentLean.EmpiricalSpectrum.d) 0] ∧ LegalReplyBounded 1 jan13 jan15 r) ∧
    ∀ k r, LegalReplyBounded k jan13 jan15 r → 1 ≤ k := by
  apply _root_.PrecedentLean.EmpiricalSpectrum.jan15_width_one <;> assumption

-- Source module: PrecedentLean.EmpiricalSpectrum
theorem Statement.jan15_empty_no_reply (k : Nat) : ¬ ∃ r, LegalReplyBounded k jan13 ((privateRef% PrecedentLean.EmpiricalSpectrum PrecedentLean.EmpiricalSpectrum.filing) []) r := by
  apply _root_.PrecedentLean.EmpiricalSpectrum.jan15_empty_no_reply <;> assumption

-- Source module: PrecedentLean.EmpiricalSpectrum
theorem Statement.family167114_opposite_consistent :
    ∃ a b : Case Nat, a.facts = [(privateRef% PrecedentLean.EmpiricalSpectrum PrecedentLean.EmpiricalSpectrum.d) 4] ∧ a.outcome = .defendant ∧
      b.facts = [(privateRef% PrecedentLean.EmpiricalSpectrum PrecedentLean.EmpiricalSpectrum.p) 4,(privateRef% PrecedentLean.EmpiricalSpectrum PrecedentLean.EmpiricalSpectrum.p) 5] ∧ b.outcome = .plaintiff ∧ Consistent [a,b] := by
  apply _root_.PrecedentLean.EmpiricalSpectrum.family167114_opposite_consistent <;> assumption

-- Source module: PrecedentLean.EmpiricalSpectrum
theorem Statement.case195850_no_winning_ratio :
    ¬ ∃ r : Case Nat, r.facts = [(privateRef% PrecedentLean.EmpiricalSpectrum PrecedentLean.EmpiricalSpectrum.p) 0,(privateRef% PrecedentLean.EmpiricalSpectrum PrecedentLean.EmpiricalSpectrum.p) 15] ∧ r.outcome = .defendant := by
  apply _root_.PrecedentLean.EmpiricalSpectrum.case195850_no_winning_ratio <;> assumption

-- Source module: PrecedentLean.EmpiricalSpectrum
theorem Statement.mask65600_orbits : ValidAssignment 6 2 pairObs pairA ∧
    ValidAssignment 6 2 pairObs pairB ∧ ¬ SameSlotOrbit pairA pairB := by
  apply _root_.PrecedentLean.EmpiricalSpectrum.mask65600_orbits <;> assumption

-- Source module: PrecedentLean.EmpiricalSpectrum
theorem Statement.mask65600_minimum {k slots} (h : ValidAssignment 6 k pairObs slots) : 2 ≤ k := by
  apply _root_.PrecedentLean.EmpiricalSpectrum.mask65600_minimum <;> assumption

-- Source module: PrecedentLean.EmpiricalSpectrum
theorem Statement.mask131075_orbits : ValidAssignment 6 3 tripleObs tripleA ∧
    ValidAssignment 6 3 tripleObs tripleB ∧ ¬ SameSlotOrbit tripleA tripleB := by
  apply _root_.PrecedentLean.EmpiricalSpectrum.mask131075_orbits <;> assumption

-- Source module: PrecedentLean.EmpiricalSpectrum
theorem Statement.mask131075_minimum {k slots} (h : ValidAssignment 6 k tripleObs slots) : 3 ≤ k := by
  apply _root_.PrecedentLean.EmpiricalSpectrum.mask131075_minimum <;> assumption

-- Source module: PrecedentLean.EmpiricalSpectrum
theorem Statement.mask131075_separating_trace : query = comparisons tripleB 3 ∧
    ∃ r, Trace 1 worldA [(query,r)] ∧ ¬ Trace 1 worldB [(query,r)] := by
  apply _root_.PrecedentLean.EmpiricalSpectrum.mask131075_separating_trace <;> assumption

-- Source module: PrecedentLean.EmpiricalSpectrum
theorem Statement.mask131075_different_menus : ¬ SameMenu 1 worldA worldB := by
  apply _root_.PrecedentLean.EmpiricalSpectrum.mask131075_different_menus <;> assumption

-- Source module: PrecedentLean.EmpiricalSpectrum
theorem Statement.mask131075_shared_transcript :
    Shared (fun _ => query) 1 1 [] worldA worldB := by
  apply _root_.PrecedentLean.EmpiricalSpectrum.mask131075_shared_transcript <;> assumption

end PrecedentLean.EmpiricalSpectrum

namespace PrecedentLean.ComplexityBounds
open PrecedentGames BoundedWidthGames Dimensions EpistemicGames

-- Source module: PrecedentLean.ComplexityBounds
theorem Statement.no_polynomial_same_cap_encoding (C d : Nat) :
    ∃ k, C * (hittingSetBits [0] [[0]] k)^d <
      filingBits (fun a : SameCapHittingSet.Label =>
        match a with | .real i | .marker i => 1 + natBits i) (SameCapHittingSet.filing [0] k) := by
  apply _root_.PrecedentLean.ComplexityBounds.no_polynomial_same_cap_encoding <;> assumption

end PrecedentLean.ComplexityBounds

namespace PrecedentLean.ComplexityBounds
open PrecedentGames BoundedWidthGames Dimensions EpistemicGames
variable {α : Type} [DecidableEq α]

-- Source module: PrecedentLean.ComplexityBounds
theorem Statement.canonical_ratio_iff (B : CaseBase α) (f : Filing α) (k : Nat) :
    (∃ r, LegalReplyBounded k B f r) ↔ ∃ r, LegalReplyBounded k B f r ∧ r.ratio.Nodup := by
  apply _root_.PrecedentLean.ComplexityBounds.canonical_ratio_iff <;> assumption

-- Source module: PrecedentLean.ComplexityBounds
theorem Statement.binary_legal_reply_iff (B : CaseBase α) (f : Filing α) (r : Case α) (k : Nat) :
    LegalReplyBounded k B f r ↔
      (MatchesFiling f r ∧ ModDimConsistent (binaryCase r :: B.map binaryCase)) ∧
        (binaryCase r).ratio.length ≤ k := by
  apply _root_.PrecedentLean.ComplexityBounds.binary_legal_reply_iff <;> assumption

-- Source module: PrecedentLean.ComplexityBounds
theorem Statement.uniform_ext_horizon {ι : Type u} {A : ι → Prop} {D : ι → CaseBase α} {k n P q s}
    (win : UniformWinsWithin k n A D P q s) : UniformWinsWithin k (extDedup P).length A D P q s := by
  apply _root_.PrecedentLean.ComplexityBounds.uniform_ext_horizon <;> assumption

-- Source module: PrecedentLean.ComplexityBounds
theorem Statement.reordered_pool_strict :
    let a : Factor Nat := ⟨0,.plaintiff⟩
    let b : Factor Nat := ⟨1,.defendant⟩
    let P : List (Filing Nat) := [⟨String.ofList [],[a,b]⟩,⟨String.ofList [],[b,a]⟩]
    (extDedup P).length = 1 ∧ P.eraseDups.length = 2 := by
  apply _root_.PrecedentLean.ComplexityBounds.reordered_pool_strict <;> assumption

end PrecedentLean.ComplexityBounds

namespace PrecedentLean.ComplexityBounds.SameCapHittingSetClamped
open PrecedentGames BoundedWidthGames Dimensions EpistemicGames
variable {α : Type} [DecidableEq α]
open VerifiedSolver SameCapHittingSet

-- Source module: PrecedentLean.ComplexityBounds
theorem Statement.exact_domain (U : List Nat) (H : List (List Nat)) (k : Nat) :
    (HasHittingSet U H k ↔ ∃ r, LegalReplyBounded k (encode U H k).1 (encode U H k).2 r) ↔
      0 < k ∨ H ≠ [] := by
  apply _root_.PrecedentLean.ComplexityBounds.SameCapHittingSetClamped.exact_domain <;> assumption

-- Source module: PrecedentLean.ComplexityBounds
theorem Statement.admissible_iff (U H k) :
    AdmissibleFiling (encode U H k).2 ↔ 0 < k ∧ (k ≤ U.length ∨ Hits U H) := by
  apply _root_.PrecedentLean.ComplexityBounds.SameCapHittingSetClamped.admissible_iff <;> assumption

-- Source module: PrecedentLean.ComplexityBounds
theorem Statement.clamped_full_cost (U H k) :
    let size := hittingSetBits U H k
    (baseBits labelBits (encode U H k).1 + filingBits labelBits (encode U H k).2 + natBits k ≤
      rawBitBudget size + 20 + size) ∧
      stepCount U H k + natBits k ≤ stepBudget size + size := by
  apply _root_.PrecedentLean.ComplexityBounds.SameCapHittingSetClamped.clamped_full_cost <;> assumption

-- Source module: PrecedentLean.ComplexityBounds
theorem Statement.branch_witnesses :
    HasHittingSet [0,0] [[0],[0]] 1 ∧ HasHittingSet [0] [[0]] 2 ∧
      ¬ HasHittingSet [0] [[]] 2 := by
  apply _root_.PrecedentLean.ComplexityBounds.SameCapHittingSetClamped.branch_witnesses <;> assumption

end PrecedentLean.ComplexityBounds.SameCapHittingSetClamped

namespace PrecedentLean.ComplexityBounds.QuantifiedBinary
open PrecedentGames BoundedWidthGames Dimensions EpistemicGames
variable {α : Type} [DecidableEq α]
open QuantifiedCNF QuantifiedCapture WidthOne

-- Source module: PrecedentLean.ComplexityBounds
theorem Statement.compile_exact (Q : Formula) : compile Q = (pool Q,initial Q) := by
  apply _root_.PrecedentLean.ComplexityBounds.QuantifiedBinary.compile_exact <;> assumption

-- Source module: PrecedentLean.ComplexityBounds
theorem Statement.compiler_binary_size (Q : Formula) :
    listBits (filingBits labelBits) (pool Q) + baseBits labelBits (initial Q) ≤
      outputBudget (qbfBits Q) := by
  apply _root_.PrecedentLean.ComplexityBounds.QuantifiedBinary.compiler_binary_size <;> assumption

-- Source module: PrecedentLean.ComplexityBounds
theorem Statement.compiler_steps_bound (Q : Formula) :
    compilerSteps Q ≤ visitBudget (qbfBits Q)+outputBudget (qbfBits Q) := by
  apply _root_.PrecedentLean.ComplexityBounds.QuantifiedBinary.compiler_steps_bound <;> assumption

end PrecedentLean.ComplexityBounds.QuantifiedBinary

namespace PrecedentLean.ComplexityBounds.LiftBinary
open PrecedentGames BoundedWidthGames Dimensions EpistemicGames
variable {α : Type} [DecidableEq α]
open WidthLift
variable {α : Type}

-- Source module: PrecedentLean.ComplexityBounds
theorem Statement.qbf_lift_size_steps (Q : QuantifiedCNF.Formula) (n : Nat) :
    let P := QuantifiedCapture.pool Q
    let G := QuantifiedCapture.initial Q
    let z := QuantifiedBinary.outputBudget (qbfBits Q)+n
    (listBits (filingBits (labelBits QuantifiedBinary.labelBits)) (pool n P) +
      baseBits (labelBits QuantifiedBinary.labelBits) (docket n (poolFactors P) G) ≤ outputBudget z) ∧
    QuantifiedBinary.compilerSteps Q + stepCount QuantifiedBinary.labelBits P G n ≤
      (QuantifiedBinary.visitBudget (qbfBits Q)+QuantifiedBinary.outputBudget (qbfBits Q)) +
        (visitBudget z+outputBudget z) := by
  apply _root_.PrecedentLean.ComplexityBounds.LiftBinary.qbf_lift_size_steps <;> assumption

end PrecedentLean.ComplexityBounds.LiftBinary

namespace PrecedentLean.DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver
variable {α : Type}

-- Source module: PrecedentLean.DynamicCanavotto
theorem Statement.canavotto_legal_iff (G : CaseBase Nat) (f : Filing Nat) (r : Case Nat) (k : Nat) :
    CanavottoLegalBounded k G f r ↔
      MatchesFiling f r ∧ r.ratio.length ≤ k ∧
      (Hits (r.ratio.map Factor.id) (rows G f r.outcome) ∨ ∃ c ∈ G, Subsumes c r) := by
  apply _root_.PrecedentLean.DynamicCanavotto.canavotto_legal_iff <;> assumption

-- Source module: PrecedentLean.DynamicCanavotto
theorem Statement.canavotto_all_horizon_court_defense [DecidableEq α] (P : List (Filing α)) (k : Nat)
    (width : ∀ f ∈ P, f.scenario.length ≤ k) (G : CaseBase α) (d : Case α) (q s)
    (facts : d.facts = q) (op : d.outcome = s.flip) (safe : Preserves G d) (h : Nat) :
    ¬ CanavottoWinsWithin k h P G q s := by
  apply _root_.PrecedentLean.DynamicCanavotto.canavotto_all_horizon_court_defense <;> assumption

-- Source module: PrecedentLean.DynamicCanavotto
theorem Statement.virgin_immunity [DecidableEq α] (s : Side) (k : Nat) (pos : 0 < k) (P : List (Filing α))
    (q : Scenario α) (h : Nat) : ¬ Win k h P [] q s := by
  apply _root_.PrecedentLean.DynamicCanavotto.virgin_immunity <;> assumption

-- Source module: PrecedentLean.DynamicCanavotto
theorem Statement.realizable_rows_iff (f : Filing Nat) (adm : AdmissibleFiling f) (s : Side) (H : List (List Nat)) :
    (∃ G, Built s.flip G ∧ rows G f s = sideIds f s :: H) ↔ ∀ E ∈ H, canonicalEdge f s E = E := by
  apply _root_.PrecedentLean.DynamicCanavotto.realizable_rows_iff <;> assumption

-- Source module: PrecedentLean.DynamicCanavotto
theorem Statement.inconsistent_defense_witness :
    Inconsistent (privateRef% PrecedentLean.DynamicCanavotto PrecedentLean.DynamicCanavotto.splitCourt) ∧ Preserves (privateRef% PrecedentLean.DynamicCanavotto PrecedentLean.DynamicCanavotto.splitCourt) (privateRef% PrecedentLean.DynamicCanavotto PrecedentLean.DynamicCanavotto.dcase) ∧ AdmissibleFiling ((privateRef% PrecedentLean.DynamicCanavotto PrecedentLean.DynamicCanavotto.sample) true) ∧
    ∀ h, ¬ CanavottoWinsWithin 2 h [(privateRef% PrecedentLean.DynamicCanavotto PrecedentLean.DynamicCanavotto.sample) true] (privateRef% PrecedentLean.DynamicCanavotto PrecedentLean.DynamicCanavotto.splitCourt) (privateRef% PrecedentLean.DynamicCanavotto PrecedentLean.DynamicCanavotto.dcase).facts .plaintiff := by
  apply _root_.PrecedentLean.DynamicCanavotto.inconsistent_defense_witness <;> assumption

-- Source module: PrecedentLean.DynamicCanavotto
theorem Statement.case_pair_deadlock :
    (∃ r, CanavottoLegalBounded 2 (privateRef% PrecedentLean.DynamicCanavotto PrecedentLean.DynamicCanavotto.splitCourt) ((privateRef% PrecedentLean.DynamicCanavotto PrecedentLean.DynamicCanavotto.sample) true) r) ∧
    ¬ ∃ r, MatchesFiling ((privateRef% PrecedentLean.DynamicCanavotto PrecedentLean.DynamicCanavotto.sample) true) r ∧
      ∀ a b, IncCase (r::(privateRef% PrecedentLean.DynamicCanavotto PrecedentLean.DynamicCanavotto.splitCourt)) a b → IncCase (privateRef% PrecedentLean.DynamicCanavotto PrecedentLean.DynamicCanavotto.splitCourt) a b := by
  apply _root_.PrecedentLean.DynamicCanavotto.case_pair_deadlock <;> assumption

-- Source module: PrecedentLean.DynamicCanavotto
theorem Statement.reversed_edge_obstruction :
    let f : Filing Nat := ⟨String.ofList [],[⟨0,.plaintiff⟩,⟨1,.plaintiff⟩,⟨2,.defendant⟩]⟩
    AdmissibleFiling f ∧ [1,0] ⊆ sideIds f .plaintiff ∧
      ∀ G, rows G f .plaintiff ≠ sideIds f .plaintiff :: [[1,0]] := by
  apply _root_.PrecedentLean.DynamicCanavotto.reversed_edge_obstruction <;> assumption

end PrecedentLean.DynamicCanavotto

namespace PrecedentLean.DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver
variable {α : Type}
open UniformReadings

-- Source module: PrecedentLean.DynamicCanavotto
theorem Statement.labels_uniform {f : Filing Nat} (adm : AdmissibleFiling f) (g : Filing Nat)
    (r : Case Nat) (k : Nat) (hm : MatchesFiling g r) :
    let F := labelReadings f adm
    (∀ i, i ∈ F.readings → EpistemicGames.After k (fun j ↦ j ∈ F.readings) F.docket g r i) ↔
      r.ratio.length ≤ k ∧ Hits (r.ratio.map Factor.id) (jointRows F g r.outcome) := by
  apply _root_.PrecedentLean.DynamicCanavotto.labels_uniform <;> assumption

-- Source module: PrecedentLean.DynamicCanavotto
theorem Statement.observed_family_obligation :
    ∃ F : ReadingFamily Side,
      (∃ a b : Case Nat, F.docket .defendant = [a] ∧ F.docket .plaintiff = [b] ∧
        a.facts = [⟨4,.defendant⟩] ∧ a.outcome = .defendant ∧
        b.facts = [⟨4,.plaintiff⟩,⟨5,.plaintiff⟩] ∧ b.outcome = .plaintiff ∧ Consistent [a,b]) ∧
      (¬ ∃ r : Case Nat, r.facts = [⟨4,.defendant⟩] ∧ r.outcome = .plaintiff) ∧
      ∀ g r k, MatchesFiling g r →
        ((∀ i, i ∈ F.readings → LegalReplyBounded k (F.docket i) g r) ↔
          r.ratio.length ≤ k ∧ Hits (r.ratio.map Factor.id) (jointRows F g r.outcome)) := by
  apply _root_.PrecedentLean.DynamicCanavotto.observed_family_obligation <;> assumption

end PrecedentLean.DynamicCanavotto

namespace PrecedentLean.DeadlockEscapeFPT
open PrecedentGames BoundedWidthGames VerifiedSolver ReplyObligations DynamicCanavotto

-- Source module: PrecedentLean.DeadlockEscapeFPT
theorem Statement.legalReplyFPT_exact (G f s k) :
    (∃ r, legalReplyFPT G f s k = some r) ↔ Feasible G f s k := by
  apply _root_.PrecedentLean.DeadlockEscapeFPT.legalReplyFPT_exact <;> assumption

-- Source module: PrecedentLean.DeadlockEscapeFPT
theorem Statement.legalReplyFPT_none_iff (G f s k) :
    legalReplyFPT G f s k = none ↔ ¬ Feasible G f s k := by
  apply _root_.PrecedentLean.DeadlockEscapeFPT.legalReplyFPT_none_iff <;> assumption

-- Source module: PrecedentLean.DeadlockEscapeFPT
theorem Statement.hittingSetFPT_calls (d k : Nat) (H : List (List Nat)) (bounded : ∀ E ∈ H, E.length ≤ d) :
    hittingSetFPTSteps k H ≤ geomSum d k := by
  apply _root_.PrecedentLean.DeadlockEscapeFPT.hittingSetFPT_calls <;> assumption

-- Source module: PrecedentLean.DeadlockEscapeFPT
theorem Statement.legalReplyFPT_calls (G f s k d) (pos : 0 < d)
    (arity : ∀ E ∈ (rows G f s).tail, E.length ≤ d) :
    hittingSetFPTSteps k ((privateRef% PrecedentLean.DeadlockEscapeFPT PrecedentLean.DeadlockEscapeFPT.solveRows) f s ((privateRef% PrecedentLean.DeadlockEscapeFPT PrecedentLean.DeadlockEscapeFPT.historyRows) G f s)) ≤ geomSum d k := by
  apply _root_.PrecedentLean.DeadlockEscapeFPT.legalReplyFPT_calls <;> assumption

-- Source module: PrecedentLean.DeadlockEscapeFPT
theorem Statement.repairable_iff_missed {G f s k m} (hc : Consistent G) :
    Repairable G f s k m ↔ ∃ T : List Nat, T.length ≤ k ∧
      (∃ i ∈ sideIds f s, i ∈ T) ∧ missed T (rows G f s).tail ≤ m := by
  apply _root_.PrecedentLean.DeadlockEscapeFPT.repairable_iff_missed <;> assumption

-- Source module: PrecedentLean.DeadlockEscapeFPT
theorem Statement.overrule_implies_width {G f s k m} (hc : Consistent G)
    (nonempty : ∀ E ∈ (rows G f s).tail, E ≠ []) (repair : Repairable G f s k m) :
    Feasible G f s (k+m) := by
  apply _root_.PrecedentLean.DeadlockEscapeFPT.overrule_implies_width <;> assumption

-- Source module: PrecedentLean.DeadlockEscapeFPT
theorem Statement.fresh_budget_iff {G f s k n} (hc : Consistent G) (pos : 0 < k) :
    (∃ L : List Nat, L.length ≤ n ∧ (∀ i ∈ L, i ∉ usedIds G f) ∧
      Feasible G (extendFiling f s L) s k) ↔ Feasible G f s k ∨ 0 < n := by
  apply _root_.PrecedentLean.DeadlockEscapeFPT.fresh_budget_iff <;> assumption

-- Source module: PrecedentLean.DeadlockEscapeFPT
theorem Statement.some_width_repair_iff {G f s m} (hc : Consistent G) :
    (∃ k, Repairable G f s k m) ↔ sideIds f s ≠ [] ∧
      (rows G f s).tail.countP List.isEmpty ≤ m := by
  apply _root_.PrecedentLean.DeadlockEscapeFPT.some_width_repair_iff <;> assumption

end PrecedentLean.DeadlockEscapeFPT

namespace PrecedentLean.EscapeFamilies
open PrecedentGames BoundedWidthGames ReplyObligations DynamicCanavotto DeadlockEscapeFPT

-- Source module: PrecedentLean.EscapeFamilies
theorem Statement.realize_profile (U : List Nat) (nonempty : U ≠ []) (H : List (List Nat))
    (inside : ∀ E ∈ H, E ⊆ U) :
    ∃ f G, AdmissibleFiling f ∧ sideIds f .plaintiff = U ∧ Built .defendant G ∧
      rows G f .plaintiff = U :: H.map (canonicalEdge f .plaintiff) ∧
      ∀ k m, Repairable G f .plaintiff k m ↔ ∃ T : List Nat, T.length ≤ k ∧
        (∃ i ∈ U, i ∈ T) ∧ missed T H ≤ m := by
  apply _root_.PrecedentLean.EscapeFamilies.realize_profile <;> assumption

-- Source module: PrecedentLean.EscapeFamilies
theorem Statement.empty_row_profile (n : Nat) :
    ∃ f G, AdmissibleFiling f ∧ Built .defendant G ∧
      ∀ k m, Repairable G f .plaintiff k m ↔ 0 < k ∧ n ≤ m := by
  apply _root_.PrecedentLean.EscapeFamilies.empty_row_profile <;> assumption

-- Source module: PrecedentLean.EscapeFamilies
theorem Statement.singleton_profile (n : Nat) (positive : 0 < n) :
    ∃ f G, AdmissibleFiling f ∧ Built .defendant G ∧
      ∀ k m, Repairable G f .plaintiff k m ↔ 0 < k ∧ n ≤ k+m := by
  apply _root_.PrecedentLean.EscapeFamilies.singleton_profile <;> assumption

-- Source module: PrecedentLean.EscapeFamilies
theorem Statement.star_profile (n M : Nat) (hn : 0 < n) :
    ∃ f G, AdmissibleFiling f ∧ Built .defendant G ∧
      ∀ k m, Repairable G f .plaintiff k m ↔ 0 < k ∧ M*(n-k) ≤ m := by
  apply _root_.PrecedentLean.EscapeFamilies.star_profile <;> assumption

end PrecedentLean.EscapeFamilies
