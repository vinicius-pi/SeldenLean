import PrecedentLean.Paraconsistent

namespace PrecedentLean.FeasibleExtrema
variable {α : Type}

def BipolarLE (X Y : Scenario α) : Prop :=
  SubFactors (X.forSide .plaintiff) (Y.forSide .plaintiff) ∧
  SubFactors (Y.forSide .defendant) (X.forSide .defendant)

structure Semantics (α : Type) where
  holds : Scenario α → Side → Prop
  plaintiff_mono : ∀ X Y, BipolarLE X Y → holds X .plaintiff → holds Y .plaintiff
  defendant_anti : ∀ X Y, BipolarLE X Y → holds Y .defendant → holds X .defendant

structure Verdict4 where
  plaintiff : Prop
  defendant : Prop

def verdict (S : Semantics α) (X : Scenario α) : Verdict4 :=
  ⟨S.holds X .plaintiff, S.holds X .defendant⟩

def Agrees (a b : Verdict4) : Prop :=
  (a.plaintiff ↔ b.plaintiff) ∧ (a.defendant ↔ b.defendant)

private theorem liftSupport {c : Case α} {X Y : Scenario α} {s : Side}
    (f : SubFactors (X.forSide s) (Y.forSide s))
    (g : SubFactors (Y.forSide s.flip) (X.forSide s.flip))
    (h : Supports c X s) : Supports c Y s := by
  refine ⟨h.1, fun a ha => ?_, fun a ha => h.2.2 a (g a ha)⟩
  exact (List.mem_filter.mp (f a (List.mem_filter.mpr
    ⟨h.2.1 a ha, beq_iff_eq.mpr ((c.ratio_polarity a ha).trans h.1)⟩))).1

def flatSemantics (Γ : CaseBase α) : Semantics α where
  holds := Required Γ
  plaintiff_mono := by
    rintro X Y h ⟨c,hc,hs⟩
    exact ⟨c,hc,liftSupport (c := c) (s := .plaintiff) h.1 h.2 hs⟩
  defendant_anti := by
    rintro X Y h ⟨c,hc,hs⟩
    exact ⟨c,hc,liftSupport (c := c) (s := .defendant) h.2 h.1 hs⟩

def paraSemantics (Γ : CaseBase α) : Semantics α where
  holds := ParaForced Γ
  plaintiff_mono := by
    rintro X Y h ⟨c,hc,hs,hu⟩
    exact ⟨c,hc,liftSupport h.1 h.2 hs,hu⟩
  defendant_anti := by
    rintro X Y h ⟨c,hc,hs,hu⟩
    exact ⟨c,hc,liftSupport h.2 h.1 hs,hu⟩

def Stable (S : Semantics α) (Ω : List (Scenario α)) : Prop :=
  Ω ≠ [] ∧ ∀ X ∈ Ω, ∀ Y ∈ Ω, Agrees (verdict S X) (verdict S Y)

variable (S : Semantics α) (Ω : List (Scenario α))

theorem stable_iff_feasible_extrema (lo hi : Scenario α) (hl : lo ∈ Ω) (hh : hi ∈ Ω)
    (hb : ∀ X ∈ Ω, BipolarLE lo X ∧ BipolarLE X hi) :
    Stable S Ω ↔ Agrees (verdict S lo) (verdict S hi) := by
  refine ⟨fun h => h.2 _ hl _ hh, fun h => ⟨?_, ?_⟩⟩
  · rintro rfl; cases hl
  · have f : ∀ X ∈ Ω, ∀ Y ∈ Ω, S.holds X .plaintiff → S.holds Y .plaintiff :=
      fun _ hx _ hy a => S.plaintiff_mono _ _ (hb _ hy).1
        (h.1.mpr (S.plaintiff_mono _ _ (hb _ hx).2 a))
    have g : ∀ X ∈ Ω, ∀ Y ∈ Ω, S.holds X .defendant → S.holds Y .defendant :=
      fun _ hx _ hy a => S.defendant_anti _ _ (hb _ hy).2
        (h.2.mp (S.defendant_anti _ _ (hb _ hx).1 a))
    exact fun _ hx _ hy => ⟨⟨f _ hx _ hy,f _ hy _ hx⟩,⟨g _ hx _ hy,g _ hy _ hx⟩⟩

def Minimal (X : Scenario α) : Prop :=
  X ∈ Ω ∧ ∀ Y ∈ Ω, BipolarLE Y X → BipolarLE X Y

def Maximal (X : Scenario α) : Prop :=
  X ∈ Ω ∧ ∀ Y ∈ Ω, BipolarLE X Y → BipolarLE Y X

def Frontier (X : Scenario α) := Minimal Ω X ∨ Maximal Ω X

private theorem lower {β : Type} (R : β → β → Prop)
    (refl : ∀ x, R x x) (tr : ∀ {x y z}, R x y → R y z → R x z)
    (l : List β) (x : β) (hx : ∃ y ∈ l, R y x) :
    ∃ y ∈ l, R y x ∧ ∀ z ∈ l, R z y → R y z := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases he : ∃ y ∈ l, R y x
    · obtain ⟨y,hy,hr,hm⟩ := ih he
      by_cases ha : R a y ∧ ¬ R y a
      · refine ⟨a,by simp,tr ha.1 hr,?_⟩
        intro z hz h
        rcases List.mem_cons.mp hz with rfl | hz
        · exact refl _
        · exact False.elim (ha.2 (tr (hm z hz (tr h ha.1)) h))
      · refine ⟨y,by simp [hy],hr,?_⟩
        intro z hz h
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Classical.byContradiction fun hn => ha ⟨h,hn⟩
        · exact hm z hz h
    · obtain ⟨y,hy,hr⟩ := hx
      refine ⟨y,hy,hr,?_⟩
      intro z hz h
      rcases List.mem_cons.mp hy with rfl | hy
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact refl _
        · exact False.elim (he ⟨_,hz,tr h hr⟩)
      · exact False.elim (he ⟨_,hy,hr⟩)

theorem finite_frontier_bounds (X : Scenario α) (hx : X ∈ Ω) :
    ∃ lo hi, Minimal Ω lo ∧ Maximal Ω hi ∧ BipolarLE lo X ∧ BipolarLE X hi := by
  have r : ∀ x : Scenario α, BipolarLE x x := fun _ => ⟨fun _ h => h,fun _ h => h⟩
  have t : ∀ {x y z : Scenario α}, BipolarLE x y → BipolarLE y z → BipolarLE x z :=
    fun h g => ⟨fun _ a => g.1 _ (h.1 _ a),fun _ a => h.2 _ (g.2 _ a)⟩
  obtain ⟨l,hl,rl,ml⟩ := lower BipolarLE r (@t) Ω X ⟨X,hx,r X⟩
  obtain ⟨u,hu,ru,mu⟩ := lower (fun a b => BipolarLE b a) r
    (fun h g => t g h) Ω X ⟨X,hx,r X⟩
  exact ⟨l,u,⟨hl,ml⟩,⟨hu,mu⟩,rl,ru⟩

theorem stable_iff_frontier (hne : Ω ≠ []) :
    Stable S Ω ↔ ∀ X Y, Frontier Ω X → Frontier Ω Y → Agrees (verdict S X) (verdict S Y) := by
  have mem : ∀ x, Frontier Ω x → x ∈ Ω := fun _ h => h.elim And.left And.left
  refine ⟨fun h _ _ a b => h.2 _ (mem _ a) _ (mem _ b), fun h => ⟨hne, ?_⟩⟩
  intro x hx y hy
  obtain ⟨l,u,hl,hu,lx,xu⟩ := finite_frontier_bounds Ω x hx
  obtain ⟨a,b,ha,hb,ay,yb⟩ := finite_frontier_bounds Ω y hy
  have i := h u a (.inr hu) (.inl ha)
  have j := h b l (.inr hb) (.inl hl)
  exact ⟨⟨fun p => S.plaintiff_mono _ _ ay (i.1.mp (S.plaintiff_mono _ _ xu p)),
          fun p => S.plaintiff_mono _ _ lx (j.1.mp (S.plaintiff_mono _ _ yb p))⟩,
         ⟨fun p => S.defendant_anti _ _ yb (j.2.mpr (S.defendant_anti _ _ lx p)),
          fun p => S.defendant_anti _ _ xu (i.2.mpr (S.defendant_anti _ _ ay p))⟩⟩

theorem skeptical_plaintiff_iff_strong :
    (∀ X ∈ Ω, S.holds X .plaintiff) ↔
    (∀ X, Minimal Ω X → S.holds X .plaintiff) := by
  constructor
  · exact fun h _ a => h _ a.1
  · intro h x hx
    obtain ⟨l,u,hl,hu,lx,xu⟩ := finite_frontier_bounds Ω x hx
    exact S.plaintiff_mono _ _ lx (h _ hl)

set_option linter.unusedVariables false in
theorem skeptical_plaintiff_iff (_hne : Ω ≠ []) :
    (∀ X ∈ Ω, S.holds X .plaintiff) ↔
    (∀ X, Minimal Ω X → S.holds X .plaintiff) :=
  skeptical_plaintiff_iff_strong S Ω

theorem credulous_plaintiff_iff_strong :
    (∃ X ∈ Ω, S.holds X .plaintiff) ↔
    (∃ X, Maximal Ω X ∧ S.holds X .plaintiff) := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨l,u,hl,hu,lx,xu⟩ := finite_frontier_bounds Ω x hx
    exact ⟨_,hu,S.plaintiff_mono _ _ xu h⟩
  · rintro ⟨_,ha,h⟩; exact ⟨_,ha.1,h⟩

set_option linter.unusedVariables false in
theorem credulous_plaintiff_iff (_hne : Ω ≠ []) :
    (∃ X ∈ Ω, S.holds X .plaintiff) ↔
    (∃ X, Maximal Ω X ∧ S.holds X .plaintiff) :=
  credulous_plaintiff_iff_strong S Ω

theorem skeptical_defendant_iff_strong :
    (∀ X ∈ Ω, S.holds X .defendant) ↔
    (∀ X, Maximal Ω X → S.holds X .defendant) := by
  constructor
  · exact fun h _ a => h _ a.1
  · intro h x hx
    obtain ⟨l,u,hl,hu,lx,xu⟩ := finite_frontier_bounds Ω x hx
    exact S.defendant_anti _ _ xu (h _ hu)

set_option linter.unusedVariables false in
theorem skeptical_defendant_iff (_hne : Ω ≠ []) :
    (∀ X ∈ Ω, S.holds X .defendant) ↔
    (∀ X, Maximal Ω X → S.holds X .defendant) :=
  skeptical_defendant_iff_strong S Ω

theorem credulous_defendant_iff_strong :
    (∃ X ∈ Ω, S.holds X .defendant) ↔
    (∃ X, Minimal Ω X ∧ S.holds X .defendant) := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨l,u,hl,hu,lx,xu⟩ := finite_frontier_bounds Ω x hx
    exact ⟨_,hl,S.defendant_anti _ _ lx h⟩
  · rintro ⟨_,ha,h⟩; exact ⟨_,ha.1,h⟩

set_option linter.unusedVariables false in
theorem credulous_defendant_iff (_hne : Ω ≠ []) :
    (∃ X ∈ Ω, S.holds X .defendant) ↔
    (∃ X, Minimal Ω X ∧ S.holds X .defendant) :=
  credulous_defendant_iff_strong S Ω

end PrecedentLean.FeasibleExtrema
