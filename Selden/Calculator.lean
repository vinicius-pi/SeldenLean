import Selden.SetAside

/-!
# A calculator

`Record.price` works out the shortest common ruling on any concrete record, and
`Record.commonRuling_iff_price` proves that it is right. It tries every reason, so it is slow. Do not
expect a fast one: `commonRuling_ofGaps` turns any minimum hitting set problem into this one.
-/

namespace Selden

variable {W A F : Type}

/-- All ways of keeping some entries of a list and dropping the others. -/
def choices : List F → List (List F)
  | [] => [[]]
  | f :: L => choices L ++ (choices L).map (f :: ·)

theorem filter_mem_choices (p : F → Bool) : ∀ L : List F, L.filter p ∈ choices L
  | [] => by simp [choices]
  | f :: L => by
    have ih := filter_mem_choices p L
    by_cases h : p f <;> simp [choices, h, ih]

theorem subset_of_mem_choices : ∀ {L R : List F}, R ∈ choices L → R ⊆ L
  | [], R, h => by simp_all [choices]
  | f :: L, R, h => by
    rcases List.mem_append.mp h with h | h
    · exact fun _ hx ↦ List.mem_cons_of_mem _ (subset_of_mem_choices h hx)
    · obtain ⟨R', h', rfl⟩ := List.mem_map.mp h
      exact List.cons_subset_cons f (subset_of_mem_choices h')

/-- The smallest number in a list, if there is one. -/
def least : List Nat → Option Nat
  | [] => none
  | n :: L => match least L with
    | none => some n
    | some j => some (if n ≤ j then n else j)

theorem least_le_iff {k : Nat} : ∀ {L : List Nat},
    (∃ j, least L = some j ∧ j ≤ k) ↔ ∃ n ∈ L, n ≤ k
  | [] => by simp [least]
  | n :: L => by
    have head : (∃ m ∈ n :: L, m ≤ k) ↔ n ≤ k ∨ ∃ m ∈ L, m ≤ k := by simp
    rw [head, ← least_le_iff, least]
    cases least L with
    | none => simp
    | some j =>
      simp only [Option.some.injEq, exists_eq_left']
      split
      · next h => exact ⟨.inl, fun h' ↦ h'.elim id (Nat.le_trans h)⟩
      · next h => exact ⟨.inr, fun h' ↦ h'.elim (Nat.le_trans (Nat.le_of_not_le h)) id⟩

namespace Record

variable [DecidableEq F]

/-- The cases that a reason `R` for `s` fails to distinguish on some reading. -/
def missedBy (H : Record W A F) (X : Facts F) (s : Side) (R : List F) : List A :=
  H.cases.filter fun a ↦ H.readings.any fun w ↦
    (H.read w a).InTheWay X s ∧ ∀ f ∈ R, f ∉ gap (H.read w a) X s

/-- Every reason `s` could give, with the cases that would have to be set aside for it. -/
def options (H : Record W A F) (X : Facts F) (s : Side) : List (List F × List A) :=
  ((choices (X.on s)).filter (· ≠ [])).map fun R ↦ (R, H.missedBy X s R)

variable {H : Record W A F} {X : Facts F} {s : Side}

theorem missedBy_congr {R R' : List F} (same : ∀ f ∈ X.on s, f ∈ R ↔ f ∈ R') :
    H.missedBy X s R = H.missedBy X s R' := by
  refine List.filter_congr fun a _ ↦ ?_
  congr 1
  funext w
  refine decide_eq_decide.mpr (and_congr_right fun _ ↦ ?_)
  exact ⟨fun h f hf hg ↦ h f ((same f (mem_gap.mp hg).1).mpr hf) hg,
    fun h f hf hg ↦ h f ((same f (mem_gap.mp hg).1).mp hf) hg⟩

theorem missed_eq (r : Case F) : H.missed r = H.missedBy r.facts r.winner r.reason := by
  refine List.filter_congr fun a _ ↦ ?_
  congr 1
  funext w
  exact decide_eq_decide.mpr (conflict_iff r (H.read w a))

variable [DecidableEq A]

instance (H : Record W A F) (s : Side) (D : List A) : Decidable (H.MaySetAside s D) :=
  inferInstanceAs (Decidable (∀ a ∈ D, a ∈ H.cases ∧ ∀ w ∈ H.readings, _))

/-- The fewest citations for `s` that work on every reading when at most `d` cases may be set
aside, or `none` if nothing works. -/
def price (H : Record W A F) (X : Facts F) (s : Side) (d : Nat) : Option Nat :=
  least (((H.options X s).filter fun o ↦ H.MaySetAside s o.2 ∧ o.2.length ≤ d).map (·.1.length))

/-- **The calculator is right.** -/
theorem commonRuling_iff_price (distinct : H.cases.Nodup) (once : (X.on s).Nodup) {k d : Nat} :
    H.CommonRuling X s k d ↔ ∃ j, H.price X s d = some j ∧ j ≤ k := by
  rw [commonRuling_iff distinct, price, least_le_iff]
  constructor
  · rintro ⟨r, rfl, rfl, len, may, few⟩
    let R := (r.facts.on r.winner).filter (· ∈ r.reason)
    have same : ∀ f ∈ r.facts.on r.winner, f ∈ R ↔ f ∈ r.reason := fun f hf ↦ by
      simp [R, hf]
    have shorter : R.length ≤ r.reason.length := length_le_of_subset
      (once.filter _) fun f hf ↦ of_decide_eq_true (List.mem_filter.mp hf).2
    rw [missed_eq, ← missedBy_congr same] at may few
    refine ⟨R.length, List.mem_map.mpr ⟨(R, _), List.mem_filter.mpr ⟨List.mem_map.mpr
      ⟨R, List.mem_filter.mpr ⟨filter_mem_choices _ _, ?_⟩, rfl⟩, decide_eq_true ⟨may, few⟩⟩, rfl⟩,
      Nat.le_trans shorter len⟩
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ r.reason_ne
    exact decide_eq_true (List.ne_nil_of_mem ((same f (r.reason_sub hf)).mpr hf))
  · rintro ⟨n, hn, le⟩
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hn
    obtain ⟨ho, ok⟩ := List.mem_filter.mp ho
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp ho
    obtain ⟨hR, ne⟩ := List.mem_filter.mp hR
    have ⟨may, few⟩ := of_decide_eq_true ok
    let r : Case F := ⟨X, s, R, of_decide_eq_true ne, subset_of_mem_choices hR⟩
    exact ⟨r, rfl, rfl, le, (missed_eq r).symm ▸ may, (missed_eq r).symm ▸ few⟩

end Record
end Selden
