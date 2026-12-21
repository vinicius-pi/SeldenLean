import Selden.Price
import Selden.Calculator

/-!
# Examples

The two worked examples from the README. Every number is computed by `Record.price` and checked by
Lean when this file is compiled. `lake exe selden` prints the same tables.
-/

namespace Selden

/-! ### Notice and receipt -/

namespace Notice

inductive Factor where
  | notice | receipt
  | delay | waiver
  deriving DecidableEq, Repr

open Factor

/-- One old case, read by two lawyers. They agree that the defendant won, and why. One thinks the old
plaintiff had given notice but had no receipt. The other thinks it was the other way round. -/
def record : Record Bool Unit Factor where
  readings := [true, false]
  cases := [()]
  read w _ :=
    ⟨⟨[if w then notice else receipt], [delay]⟩, .defendant, [delay], by simp, fun _ h ↦ h⟩

/-- The new plaintiff has both. -/
def dispute : Facts Factor := ⟨[notice, receipt], [delay]⟩

/-- If you knew which lawyer was right, one fact would do. -/
example : ∀ w, { record with readings := [w] }.price dispute .plaintiff 0 = some 1 := by decide

/-- An opinion that holds up either way has to cite both. -/
example : record.price dispute .plaintiff 0 = some 2 := by decide

/-- Or the court can set the old case aside. -/
example : record.price dispute .plaintiff 1 = some 1 := by decide

/-- The same old case with a different quarrel. Now the lawyers agree on what the old plaintiff had,
and disagree about why he lost. -/
def quarrelOverReason : Record Bool Unit Factor where
  readings := [true, false]
  cases := [()]
  read w _ :=
    ⟨⟨[notice], [delay, waiver]⟩, .defendant, [if w then delay else waiver], by simp,
      by cases w <;> decide⟩

/-- That quarrel costs nothing: the receipt distinguishes the old case on both readings. -/
example :
    quarrelOverReason.price ⟨[notice, receipt], [delay, waiver]⟩ .plaintiff 0 = some 1 := by
  decide

/-- It is an instance of `Record.restore_of_agree`, with two readings that really differ. -/
example : quarrelOverReason.AgreeOn .plaintiff ∧
    quarrelOverReason.read true () ≠ quarrelOverReason.read false () := by
  refine ⟨fun a _ v _ w _ f ↦ Iff.rfl, fun h ↦ ?_⟩
  exact absurd (congrArg Case.reason h) (by decide)

end Notice

/-! ### Five old cases -/

namespace FiveCases

inductive Letter where
  | A | B | C | D | E
  deriving DecidableEq, Repr

inductive Old where
  | K1 | K2 | K3 | K4 | K5
  deriving DecidableEq, Repr

open Letter Old

/-- What the plaintiff was missing in each old case. The readings differ about `K1` and `K2`. -/
def missing : Bool → Old → List Letter
  | true, K1 => [B]
  | false, K1 => [C]
  | true, K2 => [D]
  | false, K2 => [E]
  | _, _ => [A]

def letters : List Letter := [A, B, C, D, E]

def record : Record Bool Old (Fact Letter) := ofGaps [true, false] [K1, K2, K3, K4, K5] letters missing

/-- The price drops by two, one for each reading, with each of the first two cases set aside. -/
example : (List.range 4).map (record.price (dispute letters) .plaintiff) =
    [some 5, some 3, some 1, some 1] := by decide

/-- Setting aside the wrong two cases saves nothing. -/
example : { record with cases := [K1, K2, K5] }.price (dispute letters) .plaintiff 0 = some 5 := by
  decide

end FiveCases
end Selden
