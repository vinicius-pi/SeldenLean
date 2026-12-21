import Selden.SetAside

/-!
# Asking first

One way out of an ambiguous record is to bring a small case first and let the court's answer show
which reading it follows. But the answer is itself a decision, and it joins the record. Two test
cases can be equally informative and leave you in very different positions.
-/

namespace Selden

variable {F : Type} [DecidableEq F]

/-- **When a lost case shuts you out.** A case `c` defeats every ruling for `s` on the facts `X`,
whatever the ruling cites, exactly when the reason `c` was decided for is present in `X` and `s`
has nothing in `X` that the losing side did not already have in `c`. -/
theorem shut_out_iff {c : Case F} {X : Facts F} {s : Side} (ne : X.on s ≠ []) :
    (∀ r : Case F, r.facts = X → r.winner = s → Conflict r c) ↔
      c.InTheWay X s ∧ X.on s ⊆ c.facts.on s := by
  constructor
  · intro always
    let r : Case F := ⟨X, s, X.on s, ne, fun _ h ↦ h⟩
    obtain ⟨way, miss⟩ := (conflict_iff r c).mp (always r rfl rfl)
    refine ⟨way, fun f hf ↦ Decidable.byContradiction fun h ↦ miss f hf (mem_gap.mpr ⟨hf, h⟩)⟩
  · rintro ⟨way, sub⟩ r rfl rfl
    exact (conflict_iff r c).mpr ⟨way, fun f hf hg ↦ (mem_gap.mp hg).2 (sub (r.reason_sub hf))⟩

/-- **A lost test case binds.** If you bring a test with every fact you have (or more) and lose for
a reason that is present in your own dispute, then your own dispute is lost as well, on every
reading, whatever you cite, for as long as the answer stands. -/
theorem lost_test_binds {test : Case F} {X : Facts F} {s : Side} (lost : test.InTheWay X s)
    (yours : X.on s ⊆ test.facts.on s) {Γ : Docket F} (stands : test ∈ Γ) :
    ¬ ∃ r : Case F, r.facts = X ∧ r.winner = s ∧ Allowed Γ r := by
  rintro ⟨r, hX, hs, ok⟩
  have ne : X.on s ≠ [] := fun e ↦ r.reason_ne (List.eq_nil_of_subset_nil
    (e ▸ hX ▸ hs ▸ r.reason_sub))
  exact ok test stands ((shut_out_iff ne).mpr ⟨lost, yours⟩ r hX hs)

/-- **Hold one fact back.** A test that lacked one of your facts cannot be used against a ruling
that cites that fact, whatever the answer was. -/
theorem held_back {test r : Case F} {f : F} (cited : f ∈ r.reason)
    (absent : f ∉ test.facts.on r.winner) : ¬ Conflict r test := fun bad ↦
  ((conflict_iff r test).mp bad).2 f cited (mem_gap.mpr ⟨r.reason_sub cited, absent⟩)

/-! ### Courts that give one reason

To say what a test case reveals we need to know every answer the court could give. Suppose the
court always rests its decision on a single factor. -/

/-- Every one-factor answer to the dispute `X` that the docket allows: who wins, and why. -/
def answers (Γ : Docket F) (X : Facts F) : List (Side × F) :=
  [Side.plaintiff, .defendant].flatMap fun s ↦
    ((X.on s).filter fun f ↦ ∀ c ∈ Γ, c.InTheWay X s → f ∈ gap c X s).map (s, ·)

theorem mem_answers {Γ : Docket F} {X : Facts F} {s : Side} {f : F} :
    (s, f) ∈ answers Γ X ↔
      ∃ r : Case F, r.facts = X ∧ r.winner = s ∧ r.reason = [f] ∧ Allowed Γ r := by
  have both : s ∈ [Side.plaintiff, .defendant] := by cases s <;> simp
  constructor
  · intro h
    obtain ⟨t, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨g, hg, e⟩ := List.mem_map.mp h
    cases e
    obtain ⟨hf, ok⟩ := List.mem_filter.mp hg
    refine ⟨⟨X, s, [f], by simp, fun _ h ↦ List.mem_singleton.mp h ▸ hf⟩, rfl, rfl, rfl, ?_⟩
    exact (allowed_iff _ _).mpr fun c hc way ↦ ⟨f, List.mem_cons_self, of_decide_eq_true ok c hc way⟩
  · rintro ⟨r, rfl, rfl, one, ok⟩
    refine List.mem_flatMap.mpr ⟨_, both, List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩⟩
    · exact r.reason_sub (one ▸ List.mem_cons_self)
    · refine decide_eq_true fun c hc way ↦ ?_
      obtain ⟨g, hg, hc⟩ := (allowed_iff _ r).mp ok c hc way
      rw [one] at hg
      exact List.mem_singleton.mp hg ▸ hc

/-- For a ruling that cites one factor, being allowed is the same as being one of the answers. -/
theorem allowed_iff_answer {Γ : Docket F} {r : Case F} {f : F} (one : r.reason = [f]) :
    Allowed Γ r ↔ (r.winner, f) ∈ answers Γ r.facts := by
  refine ⟨fun ok ↦ mem_answers.mpr ⟨r, rfl, rfl, one, ok⟩, fun h ↦ ?_⟩
  obtain ⟨⟨_, _, _, _, _⟩, rfl, rfl, rfl, ok⟩ := mem_answers.mp h
  obtain ⟨_, _, _, _, _⟩ := r
  cases one
  exact ok

/-! ### Two tests, one question

You can show `notice` and `receipt`. Your opponent has `delay`, `fault` and `waiver`. There are four
old cases, and two readers disagree about two of them. -/

namespace TwoTests

inductive Factor where
  | notice | receipt | photo | witness
  | delay | fault | waiver | expiry
  deriving DecidableEq, Repr

open Factor

/-- The four old cases, on each of the two readings. -/
def docket (w : Bool) : Docket Factor :=
  [ -- The defendant won because of `expiry`.
    ⟨⟨[notice, receipt, witness], [expiry]⟩, .defendant, [expiry], by simp, fun _ h ↦ h⟩,
    -- The defendant won because of `waiver`. Did that plaintiff have notice, or a receipt?
    ⟨⟨[photo, if w then notice else receipt], [waiver]⟩, .defendant, [waiver], by simp, fun _ h ↦ h⟩,
    -- The plaintiff won because of the photo. Did that defendant argue fault, or delay?
    ⟨⟨[photo], [expiry, if w then fault else delay]⟩, .plaintiff, [photo], by simp, fun _ h ↦ h⟩,
    -- The plaintiff won because of the witness.
    ⟨⟨[witness], [waiver]⟩, .plaintiff, [witness], by simp, fun _ h ↦ h⟩ ]

/-- Your own dispute. -/
def yours : Facts Factor := ⟨[notice, receipt], [delay, fault, waiver]⟩

/-- A test case with a stranger's facts. -/
def strangers : Facts Factor := ⟨[photo, witness], [delay, fault, waiver, expiry]⟩

/-- The same test with your two facts added. -/
def withYours : Facts Factor :=
  ⟨[notice, receipt, photo, witness], [delay, fault, waiver, expiry]⟩

/-- What the court will say, in either test. -/
def answer (w : Bool) : Factor := if w then delay else fault

/-- Neither reading of the record contradicts itself. -/
theorem consistent : ∀ w, ∀ c ∈ docket w, ∀ d ∈ docket w, ¬ Conflict c d := by decide

/-- You need to know which reading is right. Each leaves you exactly one way to win with a single
citation, and the two ways are different. -/
theorem way_to_win (w : Bool) (f : Factor) :
    (.plaintiff, f) ∈ answers (docket w) yours ↔ f = if w then receipt else notice := by
  cases w <;> cases f <;> decide

/-- Both tests settle the question. On each reading they have the same single possible answer. -/
theorem same_answers : ∀ w,
    answers (docket w) strangers = [(.defendant, answer w)] ∧
      answers (docket w) withYours = [(.defendant, answer w)] := by decide

/-- After the stranger's test you can still win, whichever reading is right. -/
theorem strangers_test_is_safe (w : Bool) {test : Case Factor} (asked : test.facts = strangers) :
    ∃ r : Case Factor, r.facts = yours ∧ r.winner = .plaintiff ∧ r.reason.length = 1 ∧
      Allowed (test :: docket w) r := by
  have absent : (if w then receipt else notice) ∉ strangers.plaintiff := by cases w <;> decide
  obtain ⟨r, hX, hs, one, ok⟩ := mem_answers.mp ((way_to_win w _).mpr rfl)
  refine ⟨r, hX, hs, by rw [one]; rfl, List.forall_mem_cons.mpr ⟨?_, ok⟩⟩
  exact held_back (one ▸ List.mem_cons_self) (by rw [asked, hs]; exact absent)

/-- After the test with your own facts you cannot win, whichever reading is right and however many
factors you cite. -/
theorem own_test_is_fatal (w : Bool) {test : Case Factor} (asked : test.facts = withYours)
    (lost : test.winner = .defendant) (why : test.reason = [answer w]) :
    ¬ ∃ r : Case Factor, r.facts = yours ∧ r.winner = .plaintiff ∧
      Allowed (test :: docket w) r := by
  refine lost_test_binds ⟨lost, ?_⟩ ?_ List.mem_cons_self
  · rw [why]
    cases w <;> decide
  · rw [asked]
    decide

end TwoTests

/-- **Two tests can tell you the same thing and cost you very different amounts.** Here is a record
with two readings, and a dispute `X` that you cannot win with one citation unless you know which
reading is right. You could bring one of two test cases first. The court cites one factor at a time.
Then on each reading both tests have the same single possible answer, and the answer says which
reading is right. After the first test you can win `X` with one citation. After the second you
cannot win `X` at all, whatever you cite. -/
theorem two_tests :
    ∃ (F : Type) (_ : DecidableEq F) (docket : Bool → Docket F) (X first second : Facts F)
      (answer : Bool → F),
      (∀ w, Consistent (docket w)) ∧
      (¬ ∃ r : Case F, r.facts = X ∧ r.winner = .plaintiff ∧ r.reason.length = 1 ∧
        ∀ w, Allowed (docket w) r) ∧
      answer true ≠ answer false ∧
      (∀ w, ∀ test : Case F, test.facts = first ∨ test.facts = second → test.reason.length = 1 →
        (Allowed (docket w) test ↔ test.winner = .defendant ∧ test.reason = [answer w])) ∧
      (∀ w, ∀ test : Case F, test.facts = first →
        ∃ r : Case F, r.facts = X ∧ r.winner = .plaintiff ∧ r.reason.length = 1 ∧
          Allowed (test :: docket w) r) ∧
      (∀ w, ∀ test : Case F, test.facts = second → test.winner = .defendant →
        test.reason = [answer w] →
        ¬ ∃ r : Case F, r.facts = X ∧ r.winner = .plaintiff ∧ Allowed (test :: docket w) r) := by
  open TwoTests in
  refine ⟨Factor, inferInstance, docket, yours, strangers, withYours, answer, consistent, ?_,
    by decide, ?_, fun w _ ↦ strangers_test_is_safe w, fun w _ ↦ own_test_is_fatal w⟩
  · rintro ⟨r, hX, hs, len, ok⟩
    obtain ⟨f, one⟩ := List.length_eq_one_iff.mp len
    have cite (w : Bool) : f = if w then .receipt else .notice :=
      (way_to_win w f).mp (hX ▸ hs ▸ (allowed_iff_answer one).mp (ok w))
    exact absurd ((cite true).symm.trans (cite false)) (by decide)
  · intro w test asked len
    obtain ⟨f, one⟩ := List.length_eq_one_iff.mp len
    have only : answers (docket w) test.facts = [(.defendant, answer w)] := by
      rcases asked with h | h <;> rw [h]
      · exact (same_answers w).1
      · exact (same_answers w).2
    rw [allowed_iff_answer one, only, one, List.mem_singleton, Prod.mk.injEq, List.cons.injEq]
    simp

end Selden
