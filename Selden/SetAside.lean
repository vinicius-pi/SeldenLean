import Selden.ChoiceFree
import Selden.Gap

/-!
# Setting cases aside

A court that may set a few old cases aside can get away with a shorter opinion. This file
works out the exchange rate. With `q` readings of the record, putting one case back costs at
most `q` citations, one for each reading. If the readings agree on the facts that help the
winner, it costs at most one.
-/

namespace Selden

namespace Record

variable {F W A : Type} {H : Record W A F} {X : Facts F} {s : Side}

theorem mem_docket [DecidableEq A] {w : W} {D : List A} {c : Case F} :
    c ∈ H.docket w D ↔ ∃ a ∈ H.cases, a ∉ D ∧ H.read w a = c := by
  simp [docket, and_assoc]

variable [DecidableEq F]

instance (r c : Case F) : Decidable (Conflict r c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The cases that `r` conflicts with on at least one reading. -/
def missed (H : Record W A F) (r : Case F) : List A :=
  H.cases.filter fun a ↦ H.readings.any fun w ↦ decide (Conflict r (H.read w a))

theorem mem_missed {r : Case F} {a : A} :
    a ∈ H.missed r ↔ a ∈ H.cases ∧ ∃ w ∈ H.readings, Conflict r (H.read w a) := by
  simp [missed]

variable [DecidableEq A]

/-- A ruling is allowed on every reading once `D` is set aside iff `D` contains everything the
ruling conflicts with. -/
theorem allowed_without_iff (r : Case F) (D : List A) :
    (∀ w ∈ H.readings, Allowed (H.docket w D) r) ↔ H.missed r ⊆ D := by
  constructor
  · intro ok a ha
    obtain ⟨hc, w, hw, bad⟩ := mem_missed.mp ha
    exact Decidable.byContradiction fun h ↦ ok w hw _ (mem_docket.mpr ⟨a, hc, h, rfl⟩) bad
  · intro sub w hw c hc bad
    obtain ⟨a, ha, keep, rfl⟩ := mem_docket.mp hc
    exact keep (sub (mem_missed.mpr ⟨ha, w, hw, bad⟩))

/-- **Choose the reason first.** Once the reason is fixed there is nothing left to decide about
which cases to set aside: they are exactly the ones the reason misses. -/
theorem commonRuling_iff (distinct : H.cases.Nodup) (k d : Nat) :
    H.CommonRuling X s k d ↔
      ∃ r : Case F, r.facts = X ∧ r.winner = s ∧ r.reason.length ≤ k ∧
        H.MaySetAside s (H.missed r) ∧ (H.missed r).length ≤ d := by
  constructor
  · rintro ⟨r, D, hX, hs, len, may, few, ok⟩
    have sub := (allowed_without_iff r D).mp ok
    exact ⟨r, hX, hs, len, fun a ha ↦ may a (sub ha),
      Nat.le_trans (length_le_of_subset (distinct.filter _) sub) few⟩
  · rintro ⟨r, hX, hs, len, may, few⟩
    exact ⟨r, _, hX, hs, len, may, few, (allowed_without_iff r _).mpr fun _ h ↦ h⟩

omit [DecidableEq F] [DecidableEq A] in
/-- Extend a reason by further factors of the same side. -/
def _root_.Selden.Case.cite (r : Case F) (more : List F) (h : more ⊆ r.facts.on r.winner) : Case F :=
  { r with
    reason := r.reason ++ more
    reason_ne := fun e ↦ r.reason_ne (List.append_eq_nil_iff.mp e).1
    reason_sub := List.append_subset.mpr ⟨r.reason_sub, h⟩ }

/-- Put the cases in `D` back, adding to the reason whatever is needed to distinguish them. -/
theorem put_back {r : Case F} {D : List A} (more : List F) (sub : more ⊆ r.facts.on r.winner)
    (ok : ∀ w ∈ H.readings, Allowed (H.docket w D) r)
    (hits : ∀ w ∈ H.readings, ∀ a ∈ D, a ∈ H.cases → (H.read w a).InTheWay r.facts r.winner →
      ∃ f ∈ more, f ∈ gap (H.read w a) r.facts r.winner) :
    ∀ w ∈ H.readings, Allowed (H.docket w []) (r.cite more sub) := by
  intro w hw
  refine (allowed_iff _ _).mpr fun c hc way ↦ ?_
  obtain ⟨a, ha, _, rfl⟩ := mem_docket.mp hc
  by_cases hD : a ∈ D
  · obtain ⟨f, hf, hg⟩ := hits w hw a hD ha way
    exact ⟨f, List.mem_append_right _ hf, hg⟩
  · obtain ⟨f, hf, hg⟩ := (allowed_iff _ r).mp (ok w hw) _ (mem_docket.mpr ⟨a, ha, hD, rfl⟩) way
    exact ⟨f, List.mem_append_left _ hf, hg⟩

/-- **The exchange rate.** If a common ruling exists with `k` citations and `d` cases set aside,
and no case in the way is unanswerable, then the same ruling with at most one more citation per
reading and per case works with nothing set aside. -/
theorem restore {k d : Nat} (h : H.CommonRuling X s k d) (op : H.Answerable X s) :
    H.CommonRuling X s (k + H.readings.length * d) 0 := by
  obtain ⟨r, D, rfl, rfl, len, may, few, ok⟩ := h
  -- For each reading and each case set aside, cite one fact from the gap.
  let pick (w : W) : List F := D.filterMap fun a ↦ (gap (H.read w a) r.facts r.winner).head?
  let more := H.readings.flatMap pick
  have sub : more ⊆ r.facts.on r.winner := by
    intro f hf
    obtain ⟨w, _, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hf
    exact (mem_gap.mp (List.mem_of_head? ha)).1
  have size : ∀ L : List W, (L.flatMap pick).length ≤ L.length * d := by
    intro L
    induction L with
    | nil => simp
    | cons w L ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ih (Nat.le_trans (List.length_filterMap_le _ _) few)
  refine ⟨r.cite more sub, [], rfl, rfl, ?_, (fun _ h ↦ nomatch h), Nat.le_refl _,
    put_back more sub ok fun w hw a hD ha way ↦ ?_⟩
  · change (r.reason ++ more).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add len (size _)
  · cases e : gap (H.read w a) r.facts r.winner with
    | nil => exact absurd e (op w hw a ha way)
    | cons f _ =>
      refine ⟨f, List.mem_flatMap.mpr ⟨w, hw, List.mem_filterMap.mpr ⟨a, hD, ?_⟩⟩, List.mem_cons_self⟩
      rw [e]
      rfl

/-- Once some edited ruling exists, an unedited one exists iff every case in the way is
answerable. -/
theorem restore_iff {k d : Nat} (h : H.CommonRuling X s k d) :
    (∃ j, H.CommonRuling X s j 0) ↔ H.Answerable X s := by
  refine ⟨?_, fun op ↦ ⟨_, restore h op⟩⟩
  rintro ⟨_, r, D, rfl, rfl, _, _, none, ok⟩ w hw a ha way empty
  obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp none)
  obtain ⟨f, _, hg⟩ := (allowed_iff _ r).mp (ok w hw) _
    (mem_docket.mpr ⟨a, ha, List.not_mem_nil, rfl⟩) way
  rw [empty] at hg
  cases hg

/-- **Agreement removes the number of readings from the price.** If the readings agree on the
facts that help the winner, putting a case back costs at most one citation, however many
readings there are. -/
theorem restore_of_agree {k d : Nat} (h : H.CommonRuling X s k d) (op : H.Answerable X s)
    (agree : H.AgreeOn s) : H.CommonRuling X s (k + d) 0 := by
  obtain ⟨r, D, rfl, rfl, len, may, few, ok⟩ := h
  cases hr : H.readings with
  | nil =>
    refine ⟨r, [], rfl, rfl, Nat.le_trans len (Nat.le_add_right _ _), (fun _ h ↦ nomatch h),
      Nat.le_refl _, fun w hw ↦ ?_⟩
    rw [hr] at hw
    cases hw
  | cons v _ =>
    have hv : v ∈ H.readings := hr ▸ List.mem_cons_self
    -- What distinguishes a case on reading `v` distinguishes it on every reading.
    let more := D.filterMap fun a ↦ (gap (H.read v a) r.facts r.winner).head?
    have sub : more ⊆ r.facts.on r.winner := by
      intro f hf
      obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hf
      exact (mem_gap.mp (List.mem_of_head? ha)).1
    refine ⟨r.cite more sub, [], rfl, rfl, ?_, (fun _ h ↦ nomatch h), Nat.le_refl _,
      put_back more sub ok fun w hw a hD ha way ↦ ?_⟩
    · change (r.reason ++ more).length ≤ _
      rw [List.length_append]
      exact Nat.add_le_add len (Nat.le_trans (List.length_filterMap_le _ _) few)
    · have same : gap (H.read v a) r.facts r.winner = gap (H.read w a) r.facts r.winner :=
        List.filter_congr fun f _ ↦ by simp only [agree a ha v hv w hw f]
      cases e : gap (H.read v a) r.facts r.winner with
      | nil => exact absurd (same ▸ e) (op w hw a ha way)
      | cons f _ =>
        exact ⟨f, List.mem_filterMap.mpr ⟨a, hD, by rw [e]; rfl⟩, same ▸ e ▸ List.mem_cons_self⟩

end Record
end Selden
