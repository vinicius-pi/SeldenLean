import PrecedentLeanTest.StructuralDichotomiesCheck
import PrecedentLeanTest.GamePremises
import PrecedentLeanTest.UnifiedPremises

/-! Closed applications to specific data exercise the conditional statements.
The restoration examples use a single family for agreement, edited feasibility
and unedited feasibility. The `shared_restore` and `one_delete_at_one` examples
take their finiteness premise from `strict_shared_restoration.2.2.2`, which is
the width-2 conclusion itself, on a family whose readings coincide. They check
that the statements apply. They do not exercise the bound on distinct readings. -/

namespace PrecedentLeanTest
open PrecedentLean

example :=
  EmpiricalSpectrum.mask65600_minimum GamePremises.actual_masks.1

example :=
  EmpiricalSpectrum.mask131075_minimum GamePremises.actual_masks.2

example :=
  EpistemicGames.epistemic_no_refiling GamePremises.live_capture

example :=
  ComplexityBounds.uniform_ext_horizon GamePremises.live_capture

example :=
  DynamicCanavotto.virgin_immunity (α := Nat) .plaintiff 1 (by decide) [] [] 1

example :=
  DynamicCanavotto.realizable_rows_iff _ GamePremises.matched_survivor.1 .plaintiff [[0]]

example :=
  EscapeFamilies.singleton_profile 1 (by decide)

example :=
  EscapeFamilies.star_profile 1 1 (by decide)

example :=
  UniformDeletion.filing_admissible 2 (by decide)

example :=
  UniformDeletion.individual_width_one (n := 2) (i := 1) (by decide)

example :=
  UniformDeletion.shared_overrule 2 (by decide) 1

example :=
  UniformDeletion.exact_common_width 2 (by decide) false 2

example :=
  SharedRepair.one_record_budget 2 (by decide) 1 1

example :=
  SharedRepair.one_world_iff (F := SharedRepair.oneRecord 1 (by decide)) (w := 0) (by decide) (UniformDeletion.filing 1) .plaintiff 1 1

example :=
  SharedRepair.empty_side (SharedRepair.oneRecord 1 (by decide)) (f := UniformDeletion.filing 0) (s := .plaintiff) (k := 1) (m := 1) (by decide)

example :=
  SharedRepair.alignment_same_multisets 1 (by decide)

example :=
  SharedRepair.Graph.unsupported_middle 1 2 (by decide)

example :=
  SharedRepair.Stable.marginal [0,1,2] [0,1] some 2 (by decide)

example :=
  SharedRepair.Restoration.Sharp.chronology 2 1 2 1 (by decide)

example :=
  SharedRepair.Restoration.Sharp.nonempty_gaps 2 1 2 (by decide) (by decide)

example :=
  SharedRepair.Restoration.Sharp.frontier 2 1 2 3 1 (by decide) (by decide) (by decide)

example :=
  SharedRepair.Restoration.Sharp.minimum_deletions 2 1 2 1 (by decide) (by decide)

example :=
  SharedRepair.Restoration.Sharp.anchor_survives (q := 2) (k := 1) (m := 2) (i := 0) (by decide) [0,1] (by decide)

example :=
  StructuralDichotomies.distinct_coverage [0,1] [0,0,1] (by decide)

example :=
  StructuralDichotomies.ranked_prefix (A := [2,1]) (B := [3,2,1]) (by decide) (by decide) 2 (by decide)

example :=
  StructuralDichotomies.topFactors_optimal (pool := [0,1]) (labels := [1,1,0]) (T := [1]) (k := 1) (by decide) (by decide) (by decide)

example :=
  StructuralDichotomies.Append.sharp_contested 2 1 (by decide) (by decide)

example :=
  StructuralDichotomies.Realization.aligned_universality [0,1] [0,1] [0,1] (by decide) (by decide) (by decide) .plaintiff (fun _ a ↦ some [a])

example :=
  StructuralDichotomies.Probe.identifying_loses false _ (UnifiedPremises.observed_reply_joint false).1 1 2 []

example :=
  SharedRepair.Restoration.restoration_iff UnifiedPremises.strict_shared_restoration.2.1

example :=
  StructuralDichotomies.shared_restore UnifiedPremises.strict_shared_restoration.1 UnifiedPremises.strict_shared_restoration.2.1 ⟨2, UnifiedPremises.strict_shared_restoration.2.2.2⟩

example :=
  StructuralDichotomies.one_delete_at_one UnifiedPremises.strict_shared_restoration.1 UnifiedPremises.strict_shared_restoration.2.1 ⟨2, UnifiedPremises.strict_shared_restoration.2.2.2⟩

example :=
  SharedRepair.Search.sound UnifiedPremises.operational_joint.2.1

example :=
  SharedRepair.Search.complete UnifiedPremises.operational_joint.2.2.1 UnifiedPremises.operational_joint.1


example := DeadlockEscapeFPT.hittingSetFPT_calls 1 1 [[0],[1]] (by decide)
example := EscapeFamilies.realize_profile [0,1] (by decide) [[0],[1]] (by decide)

-- A single ruling supplies both the filing match and survival in the chosen reading.
example : ∃ r, ProbeWidth.Survives r false ∧ ProbeWidth.Feasible (ProbeWidth.Survives r)
    UniformReadings.Sharp.family.docket 1 := by
  obtain ⟨adm,r,hm,ha⟩ := GamePremises.matched_survivor
  have _common := UniformReadings.uniform_legal_ratio_iff_hits UniformReadings.Sharp.family
    (k := 1) hm
  have _labels := DynamicCanavotto.labels_uniform adm _ r 1 hm
  have _after := ProbeWidth.appended_iff ha 1
  exact ⟨r,ha,(ProbeWidth.filtered_iff ha 1).2 (by decide)⟩

example : ∃ r a, PostRulingWidth.Survives PostRulingWidth.Overlap.family
    PostRulingWidth.Overlap.probe 1 r a ∧
    ∃ x : Case Nat, x.outcome = .plaintiff ∧ ∀ b,
      PostRulingWidth.Survives PostRulingWidth.Overlap.family PostRulingWidth.Overlap.probe 1 r b →
      BoundedWidthGames.LegalReplyBounded 1 (PostRulingWidth.Overlap.family.docket b)
        PostRulingWidth.Overlap.followup x ∧
      BoundedWidthGames.LegalReplyBounded 1 (r :: PostRulingWidth.Overlap.family.docket b)
        PostRulingWidth.Overlap.followup x := by
  obtain ⟨r,a,ha⟩ := GamePremises.overlap_survivor
  have possible := Exists.intro a ha
  have _hits := PostRulingWidth.post_width_iff_hits _ _ PostRulingWidth.Overlap.followup
    .plaintiff 1 1 r possible
  exact ⟨r,a,ha,(PostRulingWidth.Overlap.every_branch_iff 1 r possible).2 (by decide)⟩

example : ∃ G f, Consistent G ∧ DeadlockEscapeFPT.Repairable G f .plaintiff 1 1 ∧
    DeadlockEscapeFPT.Feasible G f .plaintiff 2 := by
  obtain ⟨G,f,hc,nonempty,repair,_,arity⟩ := GamePremises.live_overrule
  have _steps := DeadlockEscapeFPT.legalReplyFPT_calls G f .plaintiff 1 1 (by decide) arity
  have _keys := DeadlockEscapeFPT.repairable_iff_missed (f := f) (s := .plaintiff)
    (k := 1) (m := 1) hc
  have _fresh := DeadlockEscapeFPT.fresh_budget_iff (f := f) (s := .plaintiff)
    (n := 1) hc (k := 1) (by decide)
  have _width := DeadlockEscapeFPT.some_width_repair_iff (f := f) (s := .plaintiff) (m := 1) hc
  exact ⟨G,f,hc,repair,DeadlockEscapeFPT.overrule_implies_width hc nonempty repair⟩

example : ∃ F c q ok, StructuralDichotomies.Append.width
    (StructuralDichotomies.Append.extend F c ok) q .plaintiff 2 := by
  obtain ⟨F,q,c,ok,_,stable,minimum,newWidth⟩ := UnifiedPremises.append_joint
  have _extension := StructuralDichotomies.Append.extend_iff F c ok q .plaintiff 2
  have _bounds := StructuralDichotomies.Append.contested_bounds (c := c) (ok := ok) minimum
  have _cases := StructuralDichotomies.Append.stable_trichotomy (ok := ok) stable minimum
  exact ⟨F,c,q,ok,(newWidth 2).2 (by decide)⟩

open StructuralDichotomies.Probe in
example : ∃ r, BoundedWidthGames.LegalReplyBounded 1 (Matched.family 0 false)
    (Matched.probe 0 .safe) r ∧ ∀ v, BoundedWidthGames.LegalReplyBounded 1 (Matched.family 0 v)
      (Matched.probe 0 .safe) r → false = v := by
  obtain ⟨r,a⟩ := StructuralWitnesses.matched_premises.2 false
  have _inhabited := Matched.matching_identifies 0 .safe (Or.inl rfl) r false false a a
  exact ⟨r,a,fun v b ↦ Matched.matching_identifies 0 .safe (Or.inl rfl) r false v a b⟩

-- Both defensive constructions apply the universal defense theorem in their proof.
-- Instantiating the last horizon argument closes the entire application.
example := EpistemicGames.Defense.two_reading_ghost_defense.2.2.2.2.2 2
example := DynamicCanavotto.inconsistent_defense_witness.2.2.2 2

end PrecedentLeanTest
