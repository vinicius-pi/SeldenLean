/-!
# The model

Everything the theorems in this library talk about is defined in this file.

The model of precedent is John Horty's *reason model*. A decided case records the facts,
the side that won, and the reason the court gave for it. A later court is free to decide
as it likes, provided its decision does not contradict an earlier one.

What is added here is the **record**: the same list of decided cases, read in more than one
way. Readers may disagree about what the facts of an old case were, or even about who won it.
-/

namespace Selden

/-- The two sides of a dispute. -/
inductive Side where
  | plaintiff
  | defendant
  deriving DecidableEq, Repr

/-- The opposing side. -/
def Side.other : Side → Side
  | .plaintiff => .defendant
  | .defendant => .plaintiff

/-- The facts of a dispute. Each entry is a *factor*: a fact that helps one side. -/
structure Facts (F : Type) where
  plaintiff : List F
  defendant : List F
  deriving DecidableEq, Repr

/-- The factors that help side `s`. -/
def Facts.on {F : Type} (X : Facts F) : Side → List F
  | .plaintiff => X.plaintiff
  | .defendant => X.defendant

/-- A decided case: the facts, the winner, and the court's reason.
A reason is a nonempty list of factors that helped the winner. -/
structure Case (F : Type) where
  facts : Facts F
  winner : Side
  reason : List F
  reason_ne : reason ≠ []
  reason_sub : reason ⊆ facts.on winner

variable {F : Type}

/-- Two cases conflict when different sides won and each court had before it everything the
other court relied on. -/
def Conflict (c d : Case F) : Prop :=
  c.winner ≠ d.winner ∧ c.reason ⊆ d.facts.on c.winner ∧ d.reason ⊆ c.facts.on d.winner

/-- Horty's own way of putting it. A decision *ranks* the reason `V` above the opposing reason `U`
when `V` includes everything the court relied on and `U` was all before it. A conflict is a pair of
decisions that rank two reasons in opposite orders. See `consistent_iff_no_cycle`. -/
def Case.Ranks (c : Case F) (s : Side) (V U : List F) : Prop :=
  c.winner = s ∧ c.reason ⊆ V ∧ U ⊆ c.facts.on s.other

/-- The decided cases a court has to respect. -/
abbrev Docket (F : Type) := List (Case F)

/-- No two cases in the docket conflict. -/
def Consistent (Γ : Docket F) : Prop := ∀ c ∈ Γ, ∀ d ∈ Γ, ¬ Conflict c d

/-- A new ruling is allowed when it conflicts with no earlier case. -/
def Allowed (Γ : Docket F) (r : Case F) : Prop := ∀ c ∈ Γ, ¬ Conflict r c

/-- `c` stands in the way of side `s` in the dispute `X`: the other side won `c`, and the
reason it won for is present again in `X`. -/
def Case.InTheWay (c : Case F) (X : Facts F) (s : Side) : Prop :=
  c.winner = s.other ∧ c.reason ⊆ X.on s.other

variable [DecidableEq F]

/-- What side `s` can point to in `X` that the court deciding `c` did not have before it. -/
def gap (c : Case F) (X : Facts F) (s : Side) : List F :=
  (X.on s).filter (· ∉ c.facts.on s)

/-- One record of decided cases, read in several ways. `H.read w a` is what reading `w` says
about case `a`. Every reading has the same list of cases. -/
structure Record (W A F : Type) where
  readings : List W
  cases : List A
  read : W → A → Case F

variable {W A : Type} [DecidableEq A]

namespace Record

/-- The docket on reading `w`, once the cases in `D` have been set aside. -/
def docket (H : Record W A F) (w : W) (D : List A) : Docket F :=
  (H.cases.filter (· ∉ D)).map (H.read w)

/-- The cases in `D` may be set aside in favor of `s`: they are on the record, and the other
side won them on every reading. -/
def MaySetAside (H : Record W A F) (s : Side) (D : List A) : Prop :=
  ∀ a ∈ D, a ∈ H.cases ∧ ∀ w ∈ H.readings, (H.read w a).winner = s.other

/-- One ruling on the dispute `X`, for side `s` and citing at most `k` factors, that is
allowed on every reading after setting aside at most `d` cases. The ruling and the cases set
aside are chosen before anyone knows which reading is right. -/
def CommonRuling (H : Record W A F) (X : Facts F) (s : Side) (k d : Nat) : Prop :=
  ∃ (r : Case F) (D : List A),
    r.facts = X ∧ r.winner = s ∧ r.reason.length ≤ k ∧
    H.MaySetAside s D ∧ D.length ≤ d ∧
    ∀ w ∈ H.readings, Allowed (H.docket w D) r

/-- Every case standing in the way of `s`, on every reading, leaves `s` something to point to. -/
def Answerable (H : Record W A F) (X : Facts F) (s : Side) : Prop :=
  ∀ w ∈ H.readings, ∀ a ∈ H.cases, (H.read w a).InTheWay X s → gap (H.read w a) X s ≠ []

/-- The readings agree, case by case, on the facts that helped side `s`. They may still disagree
about the other side's facts, about the reasons given, and about who won. -/
def AgreeOn (H : Record W A F) (s : Side) : Prop :=
  ∀ a ∈ H.cases, ∀ v ∈ H.readings, ∀ w ∈ H.readings, ∀ f,
    f ∈ (H.read v a).facts.on s ↔ f ∈ (H.read w a).facts.on s

end Record
end Selden
