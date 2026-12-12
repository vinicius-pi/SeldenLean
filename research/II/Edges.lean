import research.II.Language

namespace PrecedentLean.Language
open CapturePolicy PrecedentGames
variable {α ι : Type} [DecidableEq α]
variable (G : Game α) (X Y : Position α ι)

/-- Equal labelled trees modulo row order and multiplicity. A successful tree
contains all winning filings and all their responses. A refuting tree contains
all legal filings and precisely their losing responses. The other polarity
has the empty language. -/
def Match (v : Bool) : Nat → Position α ι → Position α ι → Prop
  | 0, A, B => possible G A v 0 ↔ possible G B v 0
  | n+1, A, B =>
    if v then
      done G A = done G B ∧ (done G A = false →
       ∀ f ∈ G.P, (winning G A f n ↔ winning G B f n) ∧ (winning G A f n →
        ∀ r, (r ∈ obs G A f ↔ r ∈ obs G B f) ∧
         (r ∈ obs G A f → Match v n (step G A f r) (step G B f r))))
    else
      (possible G A false (n+1) ↔ possible G B false (n+1)) ∧
       (possible G A false (n+1) →
        ∀ f ∈ G.P, (legal G A f = true ↔ legal G B f = true) ∧ (legal G A f = true →
          ∀ r, ((r ∈ obs G A f ∧ possible G (step G A f r) false n) ↔
            (r ∈ obs G B f ∧ possible G (step G B f r) false n)) ∧
            (r ∈ obs G A f → possible G (step G A f r) false n →
             Match v n (step G A f r) (step G B f r))))

theorem possible_of_sim {n v} (h : Sim G v n X Y) (w : possible G X v n) :
    possible G Y v n := universal _ _ (transfer _ _ _ _ _ h _ w)

theorem win_of_sim {n f} (hf : f ∈ G.P) (h : Sim G true (n+1) X Y)
    (d : done G Y = false) (win : winning G X f n) : winning G Y f n := by
  simp only [Sim, ↓reduceIte, d, Bool.false_eq_true, false_or] at h
  obtain ⟨l,b⟩ := h.2 f hf win
  exact ⟨l,fun r hr => possible_of_sim _ _ _ (b r hr).2 (win.2 r (b r hr).1)⟩

theorem match_iff (v : Bool) (m : Nat) :
    Match G v m X Y ↔ Sim G v m X Y ∧ Sim G v m Y X := by
  induction m generalizing X Y with
  | zero => simp only [Match, Sim, iff_iff_implies_and_implies]
  | succ m ih =>
    cases v with
    | true =>
      constructor
      · simp only [Match, Sim, ↓reduceIte]
        rintro ⟨d,rel⟩
        cases e : done G Y with
        | true => exact ⟨.inl rfl,.inl (d.trans e)⟩
        | false =>
          have g := d.trans e
          constructor
          · refine .inr ⟨g,fun f hf w => ⟨((rel g f hf).1.mp w).1,fun r hr => ?_⟩⟩
            obtain ⟨eq,child⟩ := (rel g f hf).2 w r
            exact ⟨eq.mpr hr, ((ih ..).mp (child (eq.mpr hr))).1⟩
          · refine .inr ⟨rfl,fun f hf w => ?_⟩
            have x := (rel g f hf).1.mpr w
            refine ⟨x.1,fun r hr => ?_⟩
            obtain ⟨eq,child⟩ := (rel g f hf).2 x r
            exact ⟨eq.mp hr,((ih ..).mp (child hr)).2⟩
      · rintro ⟨xy,yx⟩
        have a := xy
        have b := yx
        simp only [Sim, ↓reduceIte] at a b
        have e : done G X = done G Y := by
          cases x : done G X <;> cases y : done G Y <;> simp_all only [Bool.false_eq_true,
            Bool.true_eq_false, false_and, or_self]
        simp only [Match, ↓reduceIte]
        refine ⟨e,fun x f hf => ?_⟩
        have y := e.symm.trans x
        have eq := Iff.intro (win_of_sim G X Y hf xy y) (win_of_sim G Y X hf yx x)
        refine ⟨eq,fun w r => ?_⟩
        have p := ((a.resolve_left (by simp [y])).2 f hf w).2 r
        have q := ((b.resolve_left (by simp [x])).2 f hf (eq.mp w)).2 r
        exact ⟨⟨fun h => (q h).1,fun h => (p h).1⟩,fun h =>
          (ih ..).mpr ⟨(p (q h).1).2,(q h).2⟩⟩
    | false =>
      constructor
      · simp only [Match, Sim, Bool.false_eq_true, ↓reduceIte]
        rintro ⟨eq,rel⟩
        constructor
        · intro a
          refine ⟨((neg ..).mp (eq.mp a)).1, fun f hf l => ?_⟩
          have x := (rel a f hf).1.mpr l
          refine ⟨x,fun r hr w => ?_⟩
          obtain ⟨e,c⟩ := (rel a f hf).2 x r
          exact ⟨(e.mp ⟨hr,w⟩).1,((ih ..).mp (c hr w)).1⟩
        · intro b
          have a := eq.mpr b
          refine ⟨((neg ..).mp a).1, fun f hf l => ⟨(rel a f hf).1.mp l,fun r hr w => ?_⟩⟩
          obtain ⟨e,c⟩ := (rel a f hf).2 l r
          obtain ⟨mem,t⟩ := e.mpr ⟨hr,w⟩
          exact ⟨mem,((ih ..).mp (c mem t)).2⟩
      · rintro ⟨xy,yx⟩
        have eq := Iff.intro (possible_of_sim G X Y xy) (possible_of_sim G Y X yx)
        simp only [Match, Sim, Bool.false_eq_true, ↓reduceIte] at xy yx ⊢
        refine ⟨eq,fun a f hf => ?_⟩
        have p := (xy a).2 f hf
        have q := (yx (eq.mp a)).2 f hf
        refine ⟨⟨fun x => (q x).1,fun y => (p y).1⟩,fun l r => ?_⟩
        have u := (p (q l).1).2 r
        have t := (q l).2 r
        constructor
        · exact ⟨fun ⟨h,w⟩ => ⟨(u h w).1,possible_of_sim _ _ _ (u h w).2 w⟩,
            fun ⟨h,w⟩ => ⟨(t h w).1,possible_of_sim _ _ _ (t h w).2 w⟩⟩
        · intro hr w
          obtain ⟨mem,sub⟩ := u hr w
          exact (ih ..).mpr ⟨sub,(t mem (possible_of_sim _ _ _ sub w)).2⟩

theorem exact_edges (m : Nat) : (∀ v, Match G v m X Y) ↔ Same G X Y m := by
  simp only [match_iff, structural]

#print axioms exact_edges
end PrecedentLean.Language
