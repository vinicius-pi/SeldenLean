import PrecedentLean.StructuralDichotomies

namespace PrecedentLeanTest.StructuralDichotomiesCheck
open PrecedentLean SharedRepair StructuralDichotomies PrecedentGames BoundedWidthGames

private def p (n : Nat) : Factor Nat := ⟨n,.plaintiff⟩
private def d : Factor Nat := ⟨0,.defendant⟩
private def file : Filing Nat := ⟨String.ofList [],[p 0,p 1,d]⟩

private def one (x : Factor Nat) (rest : List (Factor Nat)) : Case Nat :=
  ⟨String.ofList [],x::rest,[x],x.side,(fun h ↦ by cases h),
    fun _ h ↦ List.mem_singleton.mp h ▸ List.mem_cons_self,fun _ h ↦ List.mem_singleton.mp h ▸ rfl⟩

private def recAt (w a : Nat) : Case Nat :=
  if a = 0 then if w = 0 then one d [p 1,p 2] else one (p 2) [p 1,d]
  else one d [p 0]

private def exampleFamily : Family where
  worlds := [0,1]
  inhabited := by decide
  keys := [0,1,2]
  distinct := by decide
  record := recAt
  consistent w hw := by
    intro bad
    have h := (inconsistent_iff_pairwise_conflict _).mp bad
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;> exact (by decide : ¬ _) h

private def candidate (x : Factor Nat) (hx : x ∈ file.scenario) : Case Nat :=
  ⟨file.id,file.scenario,[x],x.side,(fun h ↦ by cases h),fun _ h ↦ List.mem_singleton.mp h ▸ hx,
    fun _ h ↦ List.mem_singleton.mp h ▸ rfl⟩

private def x := candidate (p 0) (by decide)
private def y := candidate (p 1) (by decide)

/-- The top multiplicity is unique. Choosing it misses a globally ineligible ID. -/
example : topFactors [0,1] [0,1,1] 1 = [1] ∧ missedKeys exampleFamily y = [0] ∧
    ¬ Eligible exampleFamily .plaintiff [0] ∧ missedKeys exampleFamily x = [1,2] ∧
    Eligible exampleFamily .plaintiff [1,2] := by
  refine ⟨by simp [topFactors,List.count_cons],by decide,fun h ↦ ?_,by decide,?_⟩
  · have bad := (h 0 (by decide)).2 1 (by decide)
    contradiction
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> exact ⟨by decide,fun _ _ ↦ rfl⟩

example : SharedProFacts exampleFamily .plaintiff := by
  intro a ha v hv w hw i
  simp only [exampleFamily,List.mem_cons,List.not_mem_nil,or_false] at ha hv hw
  rcases ha with rfl|rfl|rfl <;> rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;>
    simp [exampleFamily,recAt,one,p,d,or_comm]

example : (Search.repair exampleFamily file .plaintiff 0 3).isSome = false ∧
    (Search.repair exampleFamily file .plaintiff 1 1).isSome = false ∧
    (Search.repair exampleFamily file .plaintiff 1 2).isSome = true := by decide

end PrecedentLeanTest.StructuralDichotomiesCheck

namespace PrecedentLean.StructuralWitnesses
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames StructuralDichotomies
open StructuralDichotomies.Probe

/-- Both observing and legally continuing on the defendant side are possible. -/
theorem info_premises (w : Bool) :
    LegalReplyBounded 1 (docket w) info (observed w) ∧
    ∃ t, LegalReplyBounded 1 (observed w :: docket w) target t ∧ t.outcome = .defendant := by
  refine ⟨replies_exact.mp (by rw [(unique_probes w).2]; exact List.mem_cons_self),?_⟩
  have candidates : ((replies 1 (observed w :: docket w) target).any
    (fun t => t.outcome == .defendant)) = true := by cases w <;> decide
  obtain ⟨t,mem,out⟩ := List.any_eq_true.mp candidates
  exact ⟨t,replies_exact.mp mem,beq_iff_eq.mp out⟩

theorem profile_premises :
    let live := fun _ : Bool => True
    let after := After 1 live docket domino progress
    (∀ i, after i) ∧ (∀ i, after i ↔ after i) ∧
    (∀ i, after i → CapturePolicy.SameProfile 1 [target] target.scenario .plaintiff
      (progress :: docket i) (progress :: docket i)) := by
  refine ⟨fun i => ⟨True.intro,replies_exact.mp (by rw [(unique_probes i).1]; exact List.mem_cons_self)⟩,
    fun _ => Iff.rfl,fun _ _ => ⟨Iff.rfl,fun _ _ _ => Iff.rfl⟩⟩

theorem matched_premises :
    (∀ w, ∃ r, LegalReplyBounded 1 (Matched.family 0 w) (Matched.probe 0 .hazard) r) ∧
    (∀ w, ∃ r, LegalReplyBounded 1 (Matched.family 0 w) (Matched.probe 0 .safe) r) :=
  ⟨fun w => (Matched.matched_commitments 0).2.2.1 w _,fun w => (Matched.matched_commitments 0).2.2.1 w _⟩

private def game : ReachGame Bool Bool where
  actions := [false,true]
  goal := (· = true)
  step x a y := if a then y = true else y = x

private def rank (x : Bool) := if x then 0 else 1

theorem stutter_premises :
    (∀ x, ∀ a ∈ game.actions, game.step x a x ∨ ∀ y, game.step x a y → rank y < rank x) ∧
      game.Wins 2 false ∧ ¬game.goal false ∧ game.step false false false ∧ game.step false true true := by
  constructor
  · intro x a _
    cases x <;> cases a
    · exact .inl rfl
    · exact .inr (fun y h => (show y = true from h) ▸ (by decide : rank true < rank false))
    · exact .inl rfl
    · exact .inl rfl
  · refine ⟨.inr ⟨true,by decide,⟨true,rfl⟩,?_⟩,(by decide : false ≠ true),rfl,rfl⟩
    intro y h
    exact .inl (show y = true from h)
end PrecedentLean.StructuralWitnesses
