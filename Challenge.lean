import Selden.Basic

/-!
# The results, on one page

Every main theorem of the library, stated with the definitions in `Selden/Basic.lean` and nothing
else. The proofs are left out here on purpose. `lake comparator` checks that the library proves
exactly these statements, so to trust the results you need to read only that file and this one.
-/

namespace Selden

variable {F : Type}

/-- **The model is Horty's.** A docket has no conflicting pair iff no two of its decisions rank a pair
of opposing reasons in opposite orders. -/
theorem consistent_iff_no_cycle (Γ : Docket F) :
    Consistent Γ ↔
      ¬ ∃ s V U, (∃ c ∈ Γ, c.Ranks s V U) ∧ (∃ d ∈ Γ, d.Ranks s.other U V) := by
  sorry

variable [DecidableEq F]

/-- **The shortest opinion.** Side `s` can win `X` with at most `k` citations iff some list of at most
`k` factors contains a fact that helps `s` and a member of the gap of every case in the way. So the
shortest opinion is a minimum hitting set. -/
theorem shortest_opinion (Γ : Docket F) (X : Facts F) (s : Side) (k : Nat) :
    (∃ r : Case F, r.facts = X ∧ r.winner = s ∧ r.reason.length ≤ k ∧ Allowed Γ r) ↔
      ∃ R : List F, R.length ≤ k ∧ (∃ f ∈ X.on s, f ∈ R) ∧
        ∀ c ∈ Γ, c.InTheWay X s → ∃ f ∈ gap c X s, f ∈ R := by
  sorry

/-- **One disputed case can cost any number of citations.** There is a single old case. On each
reading taken alone, one citation is enough to distinguish it. A ruling that holds on all `n`
readings has to cite `n` factors. Set the case aside and one citation is enough again. -/
theorem one_case (n : Nat) (hn : 0 < n) :
    ∃ (F : Type) (_ : DecidableEq F) (H : Record Nat Unit F) (X : Facts F),
      H.readings = List.range n ∧ H.cases = [()] ∧
      (∀ w ∈ H.readings, ∃ r : Case F, r.facts = X ∧ r.winner = .plaintiff ∧
        r.reason.length = 1 ∧ Allowed (H.docket w []) r) ∧
      (∀ k, H.CommonRuling X .plaintiff k 0 ↔ n ≤ k) ∧
      (∀ k, H.CommonRuling X .plaintiff k 1 ↔ 1 ≤ k) := by
  sorry

namespace Record

variable {F W A : Type} {H : Record W A F} {X : Facts F} {s : Side} [DecidableEq F] [DecidableEq A]

/-- **The exchange rate.** If a common ruling exists with `k` citations and `d` cases set aside,
and no case in the way is unanswerable, then the same ruling with at most one more citation per
reading and per case works with nothing set aside. -/
theorem restore {k d : Nat} (h : H.CommonRuling X s k d) (op : H.Answerable X s) :
    H.CommonRuling X s (k + H.readings.length * d) 0 := by
  sorry

/-- **Agreement removes the number of readings from the price.** If the readings agree on the
facts that help the winner, putting a case back costs at most one citation, however many
readings there are. -/
theorem restore_of_agree {k d : Nat} (h : H.CommonRuling X s k d) (op : H.Answerable X s)
    (agree : H.AgreeOn s) : H.CommonRuling X s (k + d) 0 := by
  sorry

end Record

/-- **The price list.** There are a record and a dispute on which a ruling that holds on all `q`
readings, with at most `d` cases set aside, needs exactly `k + q * (m - d)` citations, for every `d`
from `0` to `m` at once. Each of the first `m` cases set aside saves exactly `q` citations, so the
exchange rate in `Record.restore` is the best possible at every point. -/
theorem price_list (q k m : Nat) (hq : 0 < q) (hk : 0 < k) :
    ∃ (A F : Type) (_ : DecidableEq A) (_ : DecidableEq F) (H : Record Nat A F) (X : Facts F),
      H.readings = List.range q ∧ (∀ w ∈ H.readings, Consistent (H.docket w [])) ∧
      ∀ d ≤ m, ∀ b, H.CommonRuling X .plaintiff b d ↔ k + q * (m - d) ≤ b := by
  sorry

/-- **A lost test case binds.** If you bring a test with every fact you have (or more) and lose for
a reason that is present in your own dispute, then your own dispute is lost as well, on every
reading, whatever you cite, for as long as the answer stands. -/
theorem lost_test_binds {test : Case F} {X : Facts F} {s : Side} (lost : test.InTheWay X s)
    (yours : X.on s ⊆ test.facts.on s) {Γ : Docket F} (stands : test ∈ Γ) :
    ¬ ∃ r : Case F, r.facts = X ∧ r.winner = s ∧ Allowed Γ r := by
  sorry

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
  sorry

end Selden
