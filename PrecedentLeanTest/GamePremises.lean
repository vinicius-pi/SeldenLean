import PrecedentLean.GameTheory

namespace PrecedentLeanTest.GamePremises
open PrecedentLean PrecedentGames BoundedWidthGames VerifiedSolver UniformReadings
open DeadlockEscapeFPT DynamicCanavotto

/-- The same legal ruling supplies the filing match and a surviving reading. -/
theorem matched_survivor : AdmissibleFiling Sharp.filing ∧
    ∃ r, MatchesFiling Sharp.filing r ∧ ProbeWidth.Survives r false := by
  obtain ⟨r,_,legal⟩ := ProbeWidth.branches_playable.1 false .plaintiff
  exact ⟨Sharp.sharp_width.1,r,legal.1.1,legal⟩

theorem overlap_survivor : ∃ r, ∃ a,
    PostRulingWidth.Survives PostRulingWidth.Overlap.family
      PostRulingWidth.Overlap.probe 1 r a :=
  ⟨_,false,PostRulingWidth.Overlap.four_probe_replies false .plaintiff⟩

/-- The positive win premise in both horizon contractions has a live reading. -/
theorem live_capture : EpistemicGames.UniformWinsWithin 1 1 (fun b ↦ b = false)
    EpistemicGames.Capture.docket EpistemicGames.Capture.pool EpistemicGames.Capture.target
    .plaintiff := by
  obtain ⟨_,_,_,_,_,_,_,_,wins,_⟩ := EpistemicGames.epistemic_capture_impossibility_separation
  exact (EpistemicGames.uniformWins_singleton_iff ..).mpr (wins false)

theorem actual_masks : ValidAssignment 6 2 EmpiricalSpectrum.pairObs EmpiricalSpectrum.pairA ∧
    ValidAssignment 6 3 EmpiricalSpectrum.tripleObs EmpiricalSpectrum.tripleA :=
  ⟨EmpiricalSpectrum.mask65600_orbits.1,EmpiricalSpectrum.mask131075_orbits.1⟩

/-- Two distinct singleton obligations force an actual deletion at width one. -/
theorem live_overrule : ∃ G f, Consistent G ∧
    (∀ E ∈ (ReplyObligations.rows G f .plaintiff).tail, E ≠ []) ∧
    Repairable G f .plaintiff 1 1 ∧ ¬ Repairable G f .plaintiff 1 0 ∧
    (∀ E ∈ (ReplyObligations.rows G f .plaintiff).tail, E.length ≤ 1) := by
  obtain ⟨f,G,_,side,built,rows,profile⟩ := EscapeFamilies.realize_profile [0,1] (by decide)
    [[0],[1]] (by decide)
  have hc : Consistent G := by
    cases built with
    | empty => intro h; obtain ⟨_,bad,_⟩ := (inconsistent_iff_pairwise_conflict _).mp h; cases bad
    | step _ _ legal _ => exact legal.1.2
  have es : (ReplyObligations.rows G f .plaintiff).tail = [[0],[1]] := by
    rw [rows]; simp only [List.tail_cons,List.map_cons,List.map_nil,canonicalEdge,side]; rfl
  refine ⟨G,f,hc,by rw [es]; decide, (profile 1 1).mpr ⟨[0],by decide,by decide,by decide⟩,?_,
    by rw [es]; decide⟩
  intro repair
  obtain ⟨T,len,_,miss⟩ := (profile 1 0).mp repair
  cases T with
  | nil => exact (by decide : ¬ missed [] [[0],[1]] ≤ 0) miss
  | cons x xs =>
    have e : xs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at len; omega)
    subst xs
    by_cases h : x = 0
    · subst x; exact (by decide : ¬ missed [0] [[0],[1]] ≤ 0) miss
    · have pos : 0 < missed [x] [[0],[1]] := by
        unfold missed
        rw [List.countP_cons]
        change 0 < _ + (if (!([0].any ([x].contains))) = true then 1 else 0)
        simp [Ne.symm h]
      omega

end PrecedentLeanTest.GamePremises
