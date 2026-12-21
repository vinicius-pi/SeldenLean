import Selden.SetAside

/-!
# The exact price of an ambiguous record

`Selden.SetAside` shows that a case costs at most one citation per reading to put back. Here are
records on which it costs exactly that much, however many cases are set aside.
-/

namespace Selden

/-! ### Every pattern of gaps occurs -/

/-- Factors for the constructions below. `claim x` is something the new plaintiff can cite. `past`
helped every old plaintiff and is missing now, so no old case was one-sided. `defense` helped every
defendant. -/
inductive Fact (α : Type) where
  | claim (x : α)
  | past
  | defense
  deriving DecidableEq, Repr

variable {W A α : Type}

/-- The new dispute: the plaintiff has `U`, the defendant has the usual defense. -/
def dispute (U : List α) : Facts (Fact α) := ⟨U.map .claim, [.defense]⟩

variable [DecidableEq α]

/-- A record with any prescribed gaps. On reading `w`, the plaintiff in case `a` had everything the
new plaintiff has except `G w a`. The defendant won every case, always for the same reason. -/
def ofGaps (readings : List W) (cases : List A) (U : List α) (G : W → A → List α) :
    Record W A (Fact α) where
  readings := readings
  cases := cases
  read w a :=
    { facts := ⟨.past :: (U.filter (· ∉ G w a)).map .claim, [.defense]⟩
      winner := .defendant
      reason := [.defense]
      reason_ne := by simp
      reason_sub := fun _ h ↦ h }

variable {readings : List W} {cases : List A} {U : List α} {G : W → A → List α}

theorem mem_gap_ofGaps {w : W} {a : A} {f : Fact α} :
    f ∈ gap ((ofGaps readings cases U G).read w a) (dispute U) .plaintiff ↔
      ∃ x ∈ U, x ∈ G w a ∧ f = .claim x := by
  rw [mem_gap]
  simp only [ofGaps, dispute, Facts.on, List.mem_map, List.mem_cons, List.mem_filter]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    refine ⟨x, hx, Decidable.byContradiction fun hG ↦ h (Or.inr ⟨x, ⟨hx, by simpa using hG⟩, rfl⟩), rfl⟩
  · rintro ⟨x, hx, hG, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro (h | ⟨y, ⟨_, hy⟩, e⟩)
    · cases h
    · cases e
      simp [hG] at hy

/-- Even if all the readings of such a record are put on one docket, no two decisions conflict. -/
theorem consistent_ofGaps :
    Consistent (readings.flatMap fun w ↦ cases.map ((ofGaps readings cases U G).read w)) := by
  have lost : ∀ c ∈ readings.flatMap (fun w ↦ cases.map ((ofGaps readings cases U G).read w)),
      c.winner = .defendant := by
    intro c hc
    obtain ⟨w, _, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    rfl
  exact fun c hc d hd bad ↦ bad.1 ((lost c hc).trans (lost d hd).symm)

variable [DecidableEq A]

/-- On such a record, writing a common ruling is a covering problem about `G` and nothing else. With
`d = 0` it asks for a list of at most `k` elements of `U` that meets every set `G w a`, and any family of
sets can be `G`. -/
theorem commonRuling_ofGaps {k d : Nat} :
    (ofGaps readings cases U G).CommonRuling (dispute U) .plaintiff k d ↔
      ∃ (R : List α) (D : List A), R ≠ [] ∧ R ⊆ U ∧ R.length ≤ k ∧ D ⊆ cases ∧ D.length ≤ d ∧
        ∀ w ∈ readings, ∀ a ∈ cases, a ∉ D → ∃ x ∈ R, x ∈ G w a := by
  have way (w : W) (a : A) :
      ((ofGaps readings cases U G).read w a).InTheWay (dispute U) .plaintiff :=
    ⟨rfl, fun _ h ↦ h⟩
  constructor
  · rintro ⟨r, D, hX, hs, len, may, few, ok⟩
    have own : ∀ f ∈ r.reason, ∃ x ∈ U, f = .claim x := by
      intro f hf
      have := r.reason_sub hf
      rw [hX, hs] at this
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp this
      exact ⟨x, hx, rfl⟩
    let R := r.reason.filterMap fun | .claim x => some x | _ => none
    have mem {x : α} : x ∈ R ↔ .claim x ∈ r.reason := by
      refine List.mem_filterMap.trans ⟨?_, fun h ↦ ⟨_, h, rfl⟩⟩
      rintro ⟨f, hf, e⟩
      cases f <;> cases e
      exact hf
    refine ⟨R, D, ?_, ?_, Nat.le_trans (List.length_filterMap_le _ _) len,
      fun a ha ↦ (may a ha).1, few, ?_⟩
    · obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ r.reason_ne
      obtain ⟨x, _, rfl⟩ := own f hf
      exact List.ne_nil_of_mem (mem.mpr hf)
    · intro x hx
      obtain ⟨y, hy, e⟩ := own _ (mem.mp hx)
      cases e
      exact hy
    · intro w hw a ha keep
      obtain ⟨f, hf, hg⟩ := (allowed_iff _ r).mp (ok w hw) _
        (Record.mem_docket.mpr ⟨a, ha, keep, rfl⟩) (by rw [hX, hs]; exact way w a)
      rw [hX, hs] at hg
      obtain ⟨x, _, hG, rfl⟩ := mem_gap_ofGaps.mp hg
      exact ⟨x, mem.mpr hf, hG⟩
  · rintro ⟨R, D, ne, sub, len, inside, few, hits⟩
    let r : Case (Fact α) :=
      { facts := dispute U, winner := .plaintiff, reason := R.map .claim
        reason_ne := fun e ↦ ne (List.map_eq_nil_iff.mp e)
        reason_sub := List.map_subset _ sub }
    refine ⟨r, D, rfl, rfl, by simpa [r] using len, fun a ha ↦ ⟨inside ha, fun _ _ ↦ rfl⟩, few, ?_⟩
    intro w hw
    refine (allowed_iff _ r).mpr fun c hc _ ↦ ?_
    obtain ⟨a, ha, keep, rfl⟩ := Record.mem_docket.mp hc
    obtain ⟨x, hx, hG⟩ := hits w hw a ha keep
    exact ⟨_, List.mem_map_of_mem hx, mem_gap_ofGaps.mpr ⟨x, sub hx, hG, rfl⟩⟩

/-! ### One old case, many readings -/

/-- The one-case record: on reading `w` the old plaintiff was missing exactly factor `w`. -/
def oneCase (n : Nat) : Record Nat Unit (Fact Nat) :=
  ofGaps (List.range n) [()] (List.range n) fun w _ ↦ [w]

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
  refine ⟨Fact Nat, inferInstance, oneCase n, dispute (List.range n), rfl, rfl,
    fun w hw ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · refine ⟨⟨dispute (List.range n), .plaintiff, [.claim w], by simp, ?_⟩, rfl, rfl, rfl, ?_⟩
    · intro f hf
      obtain rfl := List.mem_singleton.mp hf
      exact List.mem_map_of_mem hw
    · refine (allowed_iff _ _).mpr fun c hc _ ↦ ?_
      obtain ⟨a, _, _, rfl⟩ := Record.mem_docket.mp hc
      exact ⟨_, List.mem_cons_self, mem_gap_ofGaps.mpr ⟨w, hw, List.mem_cons_self, rfl⟩⟩
  · rw [oneCase, commonRuling_ofGaps]
    constructor
    · rintro ⟨R, D, _, _, len, _, none, hits⟩
      obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp none)
      have all : List.range n ⊆ R := fun w hw ↦ by
        obtain ⟨x, hx, e⟩ := hits w hw () List.mem_cons_self List.not_mem_nil
        exact List.mem_singleton.mp e ▸ hx
      have := length_le_of_subset (nodup_range _) all
      rw [List.length_range] at this
      exact Nat.le_trans this len
    · intro h
      refine ⟨List.range n, [], List.ne_nil_of_mem (List.mem_range.mpr hn), fun _ h ↦ h, by simpa,
        (fun _ h ↦ nomatch h), Nat.le_refl _, fun w hw _ _ _ ↦ ⟨w, hw, List.mem_cons_self⟩⟩
  · rw [oneCase, commonRuling_ofGaps]
    constructor
    · rintro ⟨R, _, ne, _, len, _⟩
      exact Nat.le_trans (List.length_pos_iff.mpr ne) len
    · intro h
      refine ⟨[0], [()], by simp, fun x hx ↦ ?_, h, fun _ h ↦ h, Nat.le_refl _,
        fun _ _ a ha keep ↦ absurd ha keep⟩
      exact List.mem_singleton.mp hx ▸ List.mem_range.mpr hn

/-! ### The whole price list

The record below has two kinds of old case. The readings disagree about what was missing in each
*disputed* case. They agree about the *settled* ones, which come in so many copies that setting a
few aside is no help. -/

namespace PriceList

/-- What the new plaintiff can cite: one factor for each settled point, and one for each disputed
case and reading. -/
inductive Point where
  | settled (i : Nat)
  | disputed (a w : Nat)
  deriving DecidableEq, Repr

/-- The old cases: `m` disputed ones, and `m + 1` copies of each settled one. -/
inductive Old where
  | disputed (a : Nat)
  | settled (i copy : Nat)
  deriving DecidableEq, Repr

/-- What was missing in each old case, on each reading. -/
def missing (w : Nat) : Old → List Point
  | .disputed a => [.disputed a w]
  | .settled i _ => [.settled i]

/-- All factors the new plaintiff can cite. -/
def points (q k m : Nat) : List Point :=
  (List.range k).map .settled ++ (List.range m).flatMap fun a ↦ (List.range q).map (.disputed a)

/-- All old cases. -/
def oldCases (k m : Nat) : List Old :=
  (List.range m).map .disputed ++ (List.range k).flatMap fun i ↦ (List.range (m + 1)).map (.settled i)

/-- The record with `q` readings, `k` settled points and `m` disputed cases. -/
def record (q k m : Nat) : Record Nat Old (Fact Point) :=
  ofGaps (List.range q) (oldCases k m) (points q k m) missing

private theorem mem_disputed {k m a : Nat} : .disputed a ∈ oldCases k m ↔ a < m := by
  simp [oldCases]

private theorem mem_settled {k m i j : Nat} : .settled i j ∈ oldCases k m ↔ i < k ∧ j ≤ m := by
  simp [oldCases, Nat.lt_succ_iff]

/-- What a ruling has to cite when only the disputed cases in `L` are left. -/
private def needed (q k : Nat) (L : List Nat) : List Point :=
  (List.range k).map .settled ++ L.flatMap fun a ↦ (List.range q).map (.disputed a)

private theorem needed_length (q k : Nat) (L : List Nat) :
    (needed q k L).length = k + L.length * q := by
  have : (L.flatMap fun a ↦ (List.range q).map (Point.disputed a)).length = L.length * q := by
    induction L with
    | nil => simp
    | cons a L ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  simp [needed, this]

private theorem needed_nodup (q k : Nat) {L : List Nat} (once : L.Nodup) :
    (needed q k L).Nodup := by
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · exact List.pairwise_map.mpr ((nodup_range _).imp fun ne e ↦ ne (Point.settled.inj e))
  · refine List.pairwise_flatMap.mpr ⟨fun a _ ↦ ?_, ?_⟩
    · exact List.pairwise_map.mpr ((nodup_range _).imp fun ne e ↦ ne (Point.disputed.inj e).2)
    · refine once.imp fun ne x hx y hy e ↦ ne ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact (Point.disputed.inj e).1
  · intro x hx y hy e
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    cases e

/-- Setting aside `D` removes at most `D.length` disputed cases. -/
private theorem disputed_left (m : Nat) (D : List Old) :
    m ≤ ((List.range m).filter (.disputed · ∉ D)).length + D.length := by
  have gone : (((List.range m).filter (.disputed · ∈ D)).map Old.disputed).length ≤ D.length := by
    refine length_le_of_subset ?_ fun x hx ↦ ?_
    · exact List.pairwise_map.mpr
        (((nodup_range _).filter _).imp fun ne e ↦ ne (Old.disputed.inj e))
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      simpa using (List.mem_filter.mp ha).2
  have split := List.length_eq_countP_add_countP (fun a ↦ decide (Old.disputed a ∈ D))
    (l := List.range m)
  simp only [List.length_range, List.countP_eq_length_filter, List.length_map,
    decide_eq_true_eq] at split gone
  omega

/-- A settled point survives: there are more copies of it than cases set aside. -/
private theorem copy_left {k m i : Nat} (hi : i < k) {D : List Old} (few : D.length ≤ m) :
    ∃ j ≤ m, .settled i j ∈ oldCases k m ∧ .settled i j ∉ D := by
  refine Decidable.byContradiction fun none ↦ ?_
  have all : (List.range (m + 1)).map (Old.settled i) ⊆ D := fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hj := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
    exact Decidable.byContradiction fun h ↦ none ⟨j, hj, mem_settled.mpr ⟨hi, hj⟩, h⟩
  have := length_le_of_subset
    (List.pairwise_map.mpr ((nodup_range _).imp fun ne e ↦ ne (Old.settled.inj e).2)) all
  simp only [List.length_map, List.length_range] at this
  omega

/-- The exact number of citations needed on the record above. -/
theorem exact (q k m : Nat) (hq : 0 < q) (hk : 0 < k) {d : Nat} (hd : d ≤ m) (b : Nat) :
    (record q k m).CommonRuling (dispute (points q k m)) .plaintiff b d ↔ k + q * (m - d) ≤ b := by
  rw [record, commonRuling_ofGaps]
  constructor
  · rintro ⟨R, D, _, _, len, _, few, hits⟩
    have must : needed q k ((List.range m).filter (.disputed · ∉ D)) ⊆ R := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        obtain ⟨j, _, hj, keep⟩ := copy_left (List.mem_range.mp hi) (Nat.le_trans few hd)
        obtain ⟨y, hy, e⟩ := hits 0 (List.mem_range.mpr hq) _ hj keep
        exact List.mem_singleton.mp e ▸ hy
      · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
        obtain ⟨ha, keep⟩ := List.mem_filter.mp ha
        obtain ⟨y, hy, e⟩ := hits w hw (.disputed a) (mem_disputed.mpr (List.mem_range.mp ha))
          (by simpa using keep)
        exact List.mem_singleton.mp e ▸ hy
    have size := length_le_of_subset (needed_nodup q k ((nodup_range m).filter _)) must
    rw [needed_length] at size
    have many := disputed_left m D
    generalize ((List.range m).filter (.disputed · ∉ D)).length = left at size many
    have : (m - d) * q ≤ left * q := Nat.mul_le_mul_right q (by omega)
    rw [Nat.mul_comm q]
    omega
  · -- Set aside the first `d` disputed cases and cite what the others need.
    intro enough
    refine ⟨needed q k (List.range' d (m - d)), (List.range d).map .disputed, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact List.ne_nil_of_mem (List.mem_append_left _
        (List.mem_map_of_mem (List.mem_range.mpr hk)))
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ hx
      · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
        have := List.mem_range'_1.mp ha
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), hx⟩)
    · rw [needed_length, List.length_range', Nat.mul_comm]
      exact enough
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact mem_disputed.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp ha) hd)
    · simp
    · intro w hw a ha keep
      cases a with
      | disputed a =>
        have late : d ≤ a := Nat.le_of_not_lt fun lt ↦
          keep (List.mem_map_of_mem (List.mem_range.mpr lt))
        have early := mem_disputed.mp ha
        exact ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨a, List.mem_range'_1.mpr ⟨late, by omega⟩, List.mem_map_of_mem hw⟩), List.mem_cons_self⟩
      | settled i j =>
        exact ⟨_, List.mem_append_left _
          (List.mem_map_of_mem (List.mem_range.mpr (mem_settled.mp ha).1)), List.mem_cons_self⟩

end PriceList

/-- **The price list.** There are a record and a dispute on which a ruling that holds on all `q`
readings, with at most `d` cases set aside, needs exactly `k + q * (m - d)` citations, for every `d`
from `0` to `m` at once. Each of the first `m` cases set aside saves exactly `q` citations, so the
exchange rate in `Record.restore` is the best possible at every point. -/
theorem price_list (q k m : Nat) (hq : 0 < q) (hk : 0 < k) :
    ∃ (A F : Type) (_ : DecidableEq A) (_ : DecidableEq F) (H : Record Nat A F) (X : Facts F),
      H.readings = List.range q ∧ (∀ w ∈ H.readings, Consistent (H.docket w [])) ∧
      ∀ d ≤ m, ∀ b, H.CommonRuling X .plaintiff b d ↔ k + q * (m - d) ≤ b := by
  refine ⟨PriceList.Old, Fact PriceList.Point, inferInstance, inferInstance,
    PriceList.record q k m, dispute (PriceList.points q k m), rfl, fun w hw c hc c' hc' ↦ ?_,
    fun d hd b ↦ PriceList.exact q k m hq hk hd b⟩
  have on_one_docket {c : Case (Fact PriceList.Point)}
      (h : c ∈ (PriceList.record q k m).docket w []) :
      c ∈ (List.range q).flatMap fun w ↦
        (PriceList.oldCases k m).map ((PriceList.record q k m).read w) := by
    obtain ⟨a, ha, _, rfl⟩ := Record.mem_docket.mp h
    exact List.mem_flatMap.mpr ⟨w, hw, List.mem_map_of_mem ha⟩
  exact consistent_ofGaps c (on_one_docket hc) c' (on_one_docket hc')

end Selden
