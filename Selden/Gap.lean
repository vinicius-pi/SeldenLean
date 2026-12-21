import Selden.Basic

/-!
# What a reason has to do

A ruling is allowed exactly when its reason picks up, for every earlier case standing in the
way, at least one fact that the earlier court did not have before it. So writing an
opinion is a covering problem: each case in the way contributes a set of facts, its *gap*,
and the reason has to meet every gap.
-/

namespace Selden

variable {F : Type}

@[simp] theorem Side.other_other (s : Side) : s.other.other = s := by cases s <;> rfl

theorem Side.ne_iff {s t : Side} : s ≠ t ↔ t = s.other := by
  cases s <;> cases t <;> simp [Side.other]

theorem Side.other_ne (s : Side) : s.other ≠ s := by cases s <;> simp [Side.other]

/-- **The model is Horty's.** A docket has no conflicting pair iff no two of its decisions rank a pair
of opposing reasons in opposite orders. -/
theorem consistent_iff_no_cycle (Γ : Docket F) :
    Consistent Γ ↔
      ¬ ∃ s V U, (∃ c ∈ Γ, c.Ranks s V U) ∧ (∃ d ∈ Γ, d.Ranks s.other U V) := by
  constructor
  · rintro ok ⟨s, V, U, ⟨c, hc, rfl, cV, Uc⟩, d, hd, hw, dU, Vd⟩
    refine ok c hc d hd ⟨fun e ↦ c.winner.other_ne (hw.symm.trans e.symm), ?_, ?_⟩
    · rw [Side.other_other] at Vd
      exact fun f hf ↦ Vd (cV hf)
    · rw [hw]
      exact fun f hf ↦ Uc (dU hf)
  · intro none c hc d hd ⟨ne, cd, dc⟩
    have hw := Side.ne_iff.mp ne
    refine none ⟨c.winner, c.reason, d.reason, ⟨c, hc, rfl, fun _ h ↦ h, hw ▸ dc⟩,
      d, hd, hw, fun _ h ↦ h, ?_⟩
    rw [Side.other_other]
    exact cd

/-- Adding an allowed ruling to a consistent docket keeps it consistent, and only an allowed
ruling does. -/
theorem consistent_cons (r : Case F) (Γ : Docket F) :
    Consistent (r :: Γ) ↔ Allowed Γ r ∧ Consistent Γ := by
  have symm {c d : Case F} : Conflict c d → Conflict d c := fun ⟨n, a, b⟩ ↦ ⟨n.symm, b, a⟩
  constructor
  · intro ok
    exact ⟨fun c hc ↦ ok r List.mem_cons_self c (List.mem_cons_of_mem _ hc),
      fun c hc d hd ↦ ok c (List.mem_cons_of_mem _ hc) d (List.mem_cons_of_mem _ hd)⟩
  · rintro ⟨new, old⟩ c hc d hd bad
    rcases List.mem_cons.mp hc with rfl | hc' <;> rcases List.mem_cons.mp hd with rfl | hd'
    · exact bad.1 rfl
    · exact new d hd' bad
    · exact new c hc' (symm bad)
    · exact old c hc' d hd' bad

variable [DecidableEq F]

theorem mem_gap {c : Case F} {X : Facts F} {s : Side} {f : F} :
    f ∈ gap c X s ↔ f ∈ X.on s ∧ f ∉ c.facts.on s := by
  simp [gap]

/-- A ruling conflicts with an earlier case exactly when that case stands in the way and the
reason cites nothing from the gap. -/
theorem conflict_iff (r c : Case F) :
    Conflict r c ↔ c.InTheWay r.facts r.winner ∧ ∀ f ∈ r.reason, f ∉ gap c r.facts r.winner := by
  constructor
  · rintro ⟨ne, rc, cr⟩
    have hw := Side.ne_iff.mp ne
    exact ⟨⟨hw, hw ▸ cr⟩, fun f hf hg ↦ (mem_gap.mp hg).2 (rc hf)⟩
  · rintro ⟨⟨hw, sub⟩, miss⟩
    refine ⟨Side.ne_iff.mpr hw, fun f hf ↦ ?_, hw ▸ sub⟩
    refine Decidable.byContradiction fun h ↦ miss f hf (mem_gap.mpr ⟨r.reason_sub hf, h⟩)

/-- **What a reason has to do.** A ruling is allowed iff, for every earlier case standing in its
way, it cites something from that case's gap. -/
theorem allowed_iff (Γ : Docket F) (r : Case F) :
    Allowed Γ r ↔
      ∀ c ∈ Γ, c.InTheWay r.facts r.winner → ∃ f ∈ r.reason, f ∈ gap c r.facts r.winner := by
  constructor
  · intro ok c hc way
    refine Decidable.byContradiction fun none ↦ ok c hc ((conflict_iff r c).mpr ⟨way, ?_⟩)
    exact fun f hf hg ↦ none ⟨f, hf, hg⟩
  · intro hits c hc bad
    obtain ⟨way, miss⟩ := (conflict_iff r c).mp bad
    obtain ⟨f, hf, hg⟩ := hits c hc way
    exact miss f hf hg

/-! ### Which cases matter -/

instance (c : Case F) (X : Facts F) (s : Side) : Decidable (c.InTheWay X s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Everything a reason for `s` has to meet. The first set is the duty to give a reason at all.
The others are the gaps of the cases in the way. -/
def duties (Γ : Docket F) (X : Facts F) (s : Side) : List (List F) :=
  X.on s :: (Γ.filter (·.InTheWay X s)).map (gap · X s)

/-- The list `R` contains a member of every set in `𝒢`. -/
def Meets (R : List F) (𝒢 : List (List F)) : Prop := ∀ G ∈ 𝒢, ∃ f ∈ G, f ∈ R

instance (R : List F) (𝒢 : List (List F)) : Decidable (Meets R 𝒢) :=
  inferInstanceAs (Decidable (∀ G ∈ 𝒢, ∃ f ∈ G, f ∈ R))

theorem duties_sub {Γ : Docket F} {X : Facts F} {s : Side} :
    ∀ G ∈ duties Γ X s, G ⊆ X.on s := by
  intro G hG
  rcases List.mem_cons.mp hG with rfl | hG
  · exact fun _ h ↦ h
  · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hG
    exact fun f hf ↦ (mem_gap.mp hf).1

/-- Turn a list that meets every duty into a ruling. Anything in it that is not a fact on the
right side is dropped. -/
def ruling (X : Facts F) (s : Side) (R : List F) (h : ∃ f ∈ X.on s, f ∈ R) : Case F where
  facts := X
  winner := s
  reason := R.filter (· ∈ X.on s)
  reason_ne := by
    obtain ⟨f, hf, hR⟩ := h
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hR, by simpa using hf⟩)
  reason_sub := by
    intro f hf
    simpa using (List.mem_filter.mp hf).2

theorem meets_of_allowed {Γ : Docket F} {r : Case F} (ok : Allowed Γ r) :
    Meets r.reason (duties Γ r.facts r.winner) := by
  intro G hG
  rcases List.mem_cons.mp hG with rfl | hG
  · obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ r.reason_ne
    exact ⟨f, r.reason_sub hf, hf⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hG
    obtain ⟨hc, way⟩ := List.mem_filter.mp hc
    obtain ⟨f, hf, hg⟩ := (allowed_iff Γ r).mp ok c hc (of_decide_eq_true way)
    exact ⟨f, hg, hf⟩

theorem allowed_ruling {Γ : Docket F} {X : Facts F} {s : Side} {R : List F}
    (meets : Meets R (duties Γ X s)) :
    Allowed Γ (ruling X s R (meets _ List.mem_cons_self)) := by
  refine (allowed_iff _ _).mpr fun c hc way ↦ ?_
  have mem : gap c X s ∈ duties Γ X s := List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true way⟩, rfl⟩)
  obtain ⟨f, hg, hR⟩ := meets _ mem
  exact ⟨f, List.mem_filter.mpr ⟨hR, decide_eq_true (mem_gap.mp hg).1⟩, hg⟩

theorem meets_duties {Γ : Docket F} {X : Facts F} {s : Side} {R : List F} :
    Meets R (duties Γ X s) ↔ (∃ f ∈ X.on s, f ∈ R) ∧
      ∀ c ∈ Γ, c.InTheWay X s → ∃ f ∈ gap c X s, f ∈ R := by
  refine List.forall_mem_cons.trans (and_congr_right fun _ ↦ ?_)
  constructor
  · exact fun h c hc way ↦ h _ (List.mem_map.mpr
      ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true way⟩, rfl⟩)
  · intro h G hG
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hG
    exact h c (List.mem_filter.mp hc).1 (of_decide_eq_true (List.mem_filter.mp hc).2)

/-- **The shortest opinion.** Side `s` can win `X` with at most `k` citations iff some list of at most
`k` factors contains a fact that helps `s` and a member of the gap of every case in the way. So the
shortest opinion is a minimum hitting set. -/
theorem shortest_opinion (Γ : Docket F) (X : Facts F) (s : Side) (k : Nat) :
    (∃ r : Case F, r.facts = X ∧ r.winner = s ∧ r.reason.length ≤ k ∧ Allowed Γ r) ↔
      ∃ R : List F, R.length ≤ k ∧ (∃ f ∈ X.on s, f ∈ R) ∧
        ∀ c ∈ Γ, c.InTheWay X s → ∃ f ∈ gap c X s, f ∈ R := by
  constructor
  · rintro ⟨r, rfl, rfl, len, ok⟩
    exact ⟨r.reason, len, meets_duties.mp (meets_of_allowed ok)⟩
  · rintro ⟨R, len, meets⟩
    exact ⟨_, rfl, rfl, Nat.le_trans (List.length_filter_le _ _) len,
      allowed_ruling (meets_duties.mpr meets)⟩

/-- Leaving out all of `H` still meets every set in `𝒢`, unless one of them lies inside `H`. -/
theorem meets_without {U : List F} {𝒢 : List (List F)} (inside : ∀ G ∈ 𝒢, G ⊆ U) {H : List F}
    (none : ∀ G ∈ 𝒢, ¬ G ⊆ H) : Meets (U.filter (· ∉ H)) 𝒢 := by
  intro G hG
  refine Decidable.byContradiction fun miss ↦ none G hG fun f hf ↦ ?_
  refine Decidable.byContradiction fun hH ↦ miss ⟨f, hf, ?_⟩
  exact List.mem_filter.mpr ⟨inside G hG hf, by simpa using hH⟩

/-- **When one more requirement costs nothing.** Suppose a list of facts already has to meet every
set in `𝒢`. Having to meet `H` as well rules nothing out exactly when `H` contains one of the
sets already in `𝒢`. -/
theorem free_iff {U : List F} {𝒢 : List (List F)} (inside : ∀ G ∈ 𝒢, G ⊆ U) (H : List F) :
    (∀ R, R ⊆ U → Meets R 𝒢 → ∃ f ∈ H, f ∈ R) ↔ ∃ G ∈ 𝒢, G ⊆ H := by
  constructor
  · intro always
    refine Decidable.byContradiction fun none ↦ ?_
    obtain ⟨f, hH, hR⟩ := always (U.filter (· ∉ H)) (fun f hf ↦ (List.mem_filter.mp hf).1)
      (meets_without inside fun G hG sub ↦ none ⟨G, hG, sub⟩)
    simp [hH] at hR
  · rintro ⟨G, hG, sub⟩ R _ meets
    obtain ⟨f, hf, hR⟩ := meets G hG
    exact ⟨f, sub hf, hR⟩

/-- Let `Γ` be the rest of the docket. The case `c` is *load-bearing* for `X` when some ruling for `s`
conflicts with `c` and with nothing in `Γ`. Setting aside a case that is not load-bearing changes
nothing. -/
def LoadBearing (c : Case F) (Γ : Docket F) (X : Facts F) (s : Side) : Prop :=
  ∃ r : Case F, r.facts = X ∧ r.winner = s ∧ Allowed Γ r ∧ Conflict r c

/-- **Which cases matter.** A case is load-bearing iff it stands in the way and its gap does not
contain any of the other duties. -/
theorem loadBearing_iff (c : Case F) (Γ : Docket F) (X : Facts F) (s : Side) :
    LoadBearing c Γ X s ↔ c.InTheWay X s ∧ ∀ G ∈ duties Γ X s, ¬ G ⊆ gap c X s := by
  constructor
  · rintro ⟨r, rfl, rfl, ok, bad⟩
    obtain ⟨way, miss⟩ := (conflict_iff r c).mp bad
    refine ⟨way, fun G hG sub ↦ ?_⟩
    obtain ⟨f, hf, hR⟩ := meets_of_allowed ok G hG
    exact miss f hR (sub hf)
  · rintro ⟨way, none⟩
    have meets := meets_without duties_sub none
    refine ⟨ruling X s _ (meets _ List.mem_cons_self), rfl, rfl, allowed_ruling meets, ?_⟩
    refine (conflict_iff _ c).mpr ⟨way, fun f hf hg ↦ ?_⟩
    have := (List.mem_filter.mp (List.mem_filter.mp hf).1).2
    simp only [decide_eq_true_eq] at this
    exact this hg

end Selden
