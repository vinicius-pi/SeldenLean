import PrecedentLean.CapturePolicy

/-! Literal strategy and refutation languages, including arbitrary junk, duplicate
rows and columns, and impossible observations. No consistency assumption. -/
namespace PrecedentLean.Language
open CapturePolicy PrecedentGames

structure Game (α : Type) where
  k : Nat
  P : List (Filing α)
  q : Scenario α
  s : Side

structure Position (α ι : Type) where
  W : List ι
  D : ι → CaseBase α

variable {α ι : Type} [DecidableEq α]
variable (G : Game α) (X Y : Position α ι)

def done := terminal X.W X.D G.q G.s
def legal (f : Filing α) := admissible f && playable G.k X.W X.D f
def obs (f : Filing α) := reachable G.k X.W X.D f
def step (f : Filing α) (r : Case α) : Position α ι :=
  ⟨survivors G.k X.W X.D f r, fun i => r :: X.D i⟩
def allTree (n : Nat) := tree G.k G.P n X.W X.D
def run (v : Bool) (n : Nat) (a : Advice α n) := check G.k G.P G.q G.s v n X.W X.D a

variable {n : Nat}
def Has (a : List (Row α n)) (f : Filing α) (r : Case α) (c : Advice α n) :=
  ∃ cs, (f,cs) ∈ a ∧ (r,c) ∈ cs

theorem listed_has {a : List (Row α n)} {f r p} :
    listed a f r p = true ↔ ∃ c, Has a f r c ∧ p c = true := by
  rw [listed_exact]
  constructor
  · rintro ⟨⟨f,cs⟩,h,rfl,⟨r,c⟩,m,rfl,k⟩
    exact ⟨c,⟨cs,h,m⟩,k⟩
  · rintro ⟨c,⟨cs,h,m⟩,k⟩
    exact ⟨_,h,rfl,_,m,rfl,k⟩

theorem pos (a : Advice α (n+1)) : run G X true (n+1) a = true ↔
    done G X = true ∨ ∃ f ∈ G.P, legal G X f = true ∧
      ∀ r ∈ obs G X f, ∃ c, Has a f r c ∧ run G (step G X f r) true n c = true := by
  simp only [run, check, ↓reduceIte, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true, List.all_eq_true, listed_has, done, legal, obs, step]

theorem neg (a : Advice α (n+1)) : run G X false (n+1) a = true ↔
    done G X = false ∧ ∀ f ∈ G.P, legal G X f = true →
      ∃ r ∈ obs G X f, ∃ c, Has a f r c ∧ run G (step G X f r) false n c = true := by
  simp only [run, check, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    listed_has, done, legal, obs, step, ← Bool.not_eq_true, Decidable.imp_iff_not_or]

theorem universal {v} {a : Advice α n} (h : run G X v n a = true) :
    run G X v n (allTree G X n) = true :=
  tree_complete _ _ _ _ _ _ _ _ (check_sound _ _ _ _ _ _ _ _ _ h)

theorem exists_obs {f} (d : done G X = false) (l : legal G X f = true) :
    ∃ r, r ∈ obs G X f := by
  have ne : X.W ≠ [] := by intro h; simp [done,h,terminal] at d
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨r,hr⟩ := playable_exact.mp (by simpa [legal] using l : admissible f = true ∧ playable G.k X.W X.D f = true).2 i hi
  exact ⟨r,reachable_exact.mpr ⟨i,hi,hr⟩⟩

-- One filing, with all its replies. The continuation may be varied at one reply.
def onlyRow (f : Filing α) (k : Case α → Advice α n) : List (Row α n) :=
  [(f, (obs G X f).map fun r => (r,k r))]

theorem only_has {f g r} {k : Case α → Advice α n} {c} :
    Has (onlyRow G X f k) g r c ↔ g = f ∧ r ∈ obs G X f ∧ k r = c := by
  simp [Has, onlyRow, and_assoc, and_comm]

-- All filings except one, with the option to restore a single reply there.
def without (f : Filing α) (n : Nat) : List (Row α n) :=
  (allTree G X (n+1)).filter fun t => t.1 != f

def single (f : Filing α) (r : Case α) (c : Advice α n) : List (Row α n) :=
  (f,[(r,c)]) :: without G X f n

theorem without_has {f g r} {c : Advice α n} :
    Has (without G X f n) g r c ↔ g ≠ f ∧ Has (allTree G X (n+1)) g r c := by
  constructor
  · rintro ⟨cs,h,m⟩
    obtain ⟨mem,x⟩ := List.mem_filter.mp h
    exact ⟨by simpa using x,cs,mem,m⟩
  · rintro ⟨x,cs,h,m⟩
    exact ⟨cs,List.mem_filter.mpr ⟨h,by simpa using x⟩,m⟩

theorem single_has {f r t} {b c : Advice α n} :
    Has (single G X f r b) f t c ↔ t = r ∧ c = b := by
  simp [Has, single, without]

def fill (f : Filing α) (n : Nat) (r : Case α) := allTree G (step G X f r) n

def tests (v : Bool) : (n : Nat) → Position α ι → List (Advice α n)
  | 0, _ => [()]
  | n+1, Z =>
    allTree G Z (n+1) :: [] :: G.P.flatMap fun f =>
      (if v then onlyRow G Z f (fill G Z f n) else without G Z f n) ::
      (obs G Z f).flatMap fun r =>
        (tests v n (step G Z f r)).map fun b =>
          if v then onlyRow G Z f (fun t => if t = r then b else fill G Z f n t)
          else single G Z f r b

theorem in_tests (v : Bool) (m : Nat) : allTree G X m ∈ tests G v m X := by
  cases m <;> simp [tests, allTree, tree]

def Incl (v : Bool) (m : Nat) :=
  ∀ a ∈ tests G v m X, run G X v m a = true → run G Y v m a = true

theorem local_test {v} {f} (hf : f ∈ G.P) (h : Incl G X Y v (n+1)) :
    let a := if v then onlyRow G X f (fill G X f n) else without G X f n
    run G X v (n+1) a = true → run G Y v (n+1) a = true := by
  apply h
  rw [tests]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨f,hf,List.mem_cons_self⟩))

theorem varied {v} {f r} {b : Advice α n} (hf : f ∈ G.P) (hr : r ∈ obs G X f)
    (hb : b ∈ tests G v n (step G X f r)) (h : Incl G X Y v (n+1)) :
    let a := if v then onlyRow G X f (fun t => if t = r then b else fill G X f n t)
      else single G X f r b
    run G X v (n+1) a = true → run G Y v (n+1) a = true := by
  apply h
  rw [tests]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨f,hf,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨b,hb,rfl⟩⟩)⟩))

def possible (v : Bool) (m : Nat) := run G X v m (allTree G X m) = true
def winning (f : Filing α) (m : Nat) :=
  legal G X f = true ∧ ∀ r ∈ obs G X f, possible G (step G X f r) true m

/-- Directional structural test. No quantification over advice. On a positive
node Y may require fewer replies. On a negative node it may require fewer
filings, but must take every losing reply that X can use for those filings. -/
def Sim (v : Bool) : Nat → Position α ι → Position α ι → Prop
  | 0, A, B => possible G A v 0 → possible G B v 0
  | m+1, A, B =>
    if v then
      done G B = true ∨ (done G A = false ∧
        ∀ f ∈ G.P, winning G A f m → legal G B f = true ∧
          ∀ r ∈ obs G B f, r ∈ obs G A f ∧ Sim v m (step G A f r) (step G B f r))
    else
      possible G A false (m+1) → done G B = false ∧
        ∀ f ∈ G.P, legal G B f = true → legal G A f = true ∧
          ∀ r ∈ obs G A f, possible G (step G A f r) false m →
            r ∈ obs G B f ∧ Sim v m (step G A f r) (step G B f r)

theorem transfer (v : Bool) (m : Nat) (h : Sim G v m X Y) (a : Advice α m)
    (ok : run G X v m a = true) : run G Y v m a = true := by
  induction m generalizing X Y with
  | zero => cases a; exact h ok
  | succ m ih =>
    cases v with
    | true =>
      rw [Sim, ite_eq_left rfl] at h
      apply (pos ..).mpr
      rcases h with endB | ⟨endA,rel⟩
      · exact .inl endB
      rcases (pos ..).mp ok with endX | ⟨f,hf,l,br⟩
      · simp [endA] at endX
      have win : winning G X f m := by
        refine ⟨l,fun r hr => ?_⟩
        obtain ⟨c,_,w⟩ := br r hr
        exact universal _ _ w
      obtain ⟨g,sub⟩ := rel f hf win
      refine .inr ⟨f,hf,g,fun r hr => ?_⟩
      obtain ⟨mem,sim⟩ := sub r hr
      obtain ⟨c,hc,w⟩ := br r mem
      exact ⟨c,hc,ih _ _ sim c w⟩
    | false =>
      rw [Sim, ite_eq_right (by decide)] at h
      obtain ⟨d,rel⟩ := h (universal _ _ ok)
      refine (neg ..).mpr ⟨d,fun f hf l => ?_⟩
      obtain ⟨g,sub⟩ := rel f hf l
      obtain ⟨r,hr,c,hc,w⟩ := ((neg ..).mp ok).2 f hf g
      obtain ⟨mem,sim⟩ := sub r hr (universal _ _ w)
      exact ⟨r,mem,c,hc,ih _ _ sim c w⟩

theorem inspect_pos {f} {k : Case α → Advice α n} (d : done G Y = false)
    (h : run G Y true (n+1) (onlyRow G X f k) = true) :
    legal G Y f = true ∧ ∀ r ∈ obs G Y f,
      r ∈ obs G X f ∧ run G (step G Y f r) true n (k r) = true := by
  rcases (pos ..).mp h with e | ⟨g,_,l,b⟩
  · simp [d] at e
  obtain ⟨r,hr⟩ := exists_obs _ _ d l
  obtain ⟨_,hc,_⟩ := b r hr
  have eq := (only_has .. |>.mp hc).1
  subst g
  refine ⟨l,fun t ht => ?_⟩
  obtain ⟨c,mem,w⟩ := b t ht
  obtain ⟨_,m,rfl⟩ := (only_has ..).mp mem
  exact ⟨m,w⟩

theorem inspect_neg {f r} {b : Advice α n} (hf : f ∈ G.P)
    (l : legal G Y f = true) (h : run G Y false (n+1) (single G X f r b) = true) :
    r ∈ obs G Y f ∧ run G (step G Y f r) false n b = true := by
  obtain ⟨t,ht,c,mem,w⟩ := ((neg ..).mp h).2 f hf l
  obtain ⟨rfl,rfl⟩ := (single_has ..).mp mem
  exact ⟨ht,w⟩

theorem force_neg {f r} {b : Advice α n} (ok : possible G X false (n+1))
    (hr : r ∈ obs G X f) (w : run G (step G X f r) false n b = true) :
    run G X false (n+1) (single G X f r b) = true := by
  obtain ⟨d,br⟩ := (neg ..).mp ok
  refine (neg ..).mpr ⟨d,fun g hg l => ?_⟩
  by_cases gg : g = f
  · subst g
    exact ⟨r,hr,b,(single_has ..).mpr ⟨rfl,rfl⟩,w⟩
  obtain ⟨t,ht,c,mem,hc⟩ := br g hg l
  obtain ⟨cs,mm,mt⟩ := (without_has ..).mpr ⟨gg,mem⟩
  exact ⟨t,ht,c,⟨cs,List.mem_cons_of_mem _ mm,mt⟩,hc⟩

theorem complete (v : Bool) (m : Nat) (h : Incl G X Y v m) : Sim G v m X Y := by
  induction m generalizing X Y with
  | zero => exact h _ (in_tests ..)
  | succ m ih =>
    cases v with
    | true =>
      simp only [Sim, ↓reduceIte]
      cases d : done G Y with
      | true => exact .inl rfl
      | false =>
        right
        constructor
        · cases e : done G X with
          | false => rfl
          | true =>
            have ok := h [] (by simp [tests]) ((pos ..).mpr (.inl e))
            rcases (pos ..).mp ok with endY | ⟨f,_,l,b⟩
            · simp [d] at endY
            obtain ⟨r,hr⟩ := exists_obs _ _ d l
            obtain ⟨_,⟨_,nil,_⟩,_⟩ := b r hr
            exact False.elim (List.not_mem_nil nil)
        · intro f hf win
          have ok := local_test _ _ _ hf h ((pos ..).mpr (.inr
            ⟨f,hf,win.1,fun r hr => ⟨_, (only_has ..).mpr ⟨rfl,hr,rfl⟩,win.2 r hr⟩⟩))
          obtain ⟨l,sub⟩ := inspect_pos G X Y d ok
          refine ⟨l,fun r hr => ?_⟩
          have mem := (sub r hr).1
          refine ⟨mem,ih _ _ ?_⟩
          intro b hb w
          have acc : run G X true (m+1)
              (onlyRow G X f (fun t => if t = r then b else fill G X f m t)) = true := by
            refine (pos ..).mpr (.inr ⟨f,hf,win.1,fun t ht =>
              ⟨_,(only_has ..).mpr ⟨rfl,ht,rfl⟩,?_⟩⟩)
            split
            · next e => subst t; exact w
            · exact win.2 t ht
          have pass := varied G X Y hf mem hb h acc
          simpa using ((inspect_pos G X Y d pass).2 r hr).2
    | false =>
      simp only [Sim, Bool.false_eq_true, ↓reduceIte]
      intro ok
      have full := h _ (in_tests ..) ok
      refine ⟨((neg ..).mp full).1,fun f hf l => ?_⟩
      constructor
      · by_cases g : legal G X f = true
        · exact g
        obtain ⟨d,br⟩ := (neg ..).mp ok
        have none : run G X false (m+1) (without G X f m) = true := by
          refine (neg ..).mpr ⟨d,fun t ht lt => ?_⟩
          obtain ⟨r,hr,c,hc,w⟩ := br t ht lt
          exact ⟨r,hr,c,(without_has ..).mpr ⟨fun e => g (e ▸ lt),hc⟩,w⟩
        have y := local_test _ _ _ hf h none
        obtain ⟨_,_,_,hc,_⟩ := ((neg ..).mp y).2 f hf l
        exact False.elim (((without_has ..).mp hc).1 rfl)
      · intro r hr w
        have sub := fun b hb wb =>
          inspect_neg G X Y hf l (varied G X Y hf hr (b := b) hb h
            (force_neg G X ok hr wb))
        exact ⟨(sub _ (in_tests ..) w).1, ih _ _ fun b hb wb => (sub b hb wb).2⟩

theorem exact_inclusion (v : Bool) (m : Nat) :
    Sim G v m X Y ↔ ∀ a, run G X v m a = true → run G Y v m a = true :=
  ⟨transfer G X Y v m,fun h => complete G X Y v m fun a _ => h a⟩

def Same (m : Nat) := ∀ v a, run G X v m a = run G Y v m a

theorem structural (m : Nat) :
    Same G X Y m ↔ ∀ v, Sim G v m X Y ∧ Sim G v m Y X := by
  simp only [Same, exact_inclusion]
  exact ⟨fun h v => ⟨fun a w => (h v a).symm.trans w,fun a w => (h v a).trans w⟩,
    fun h v a => Bool.eq_iff_iff.mpr ⟨(h v).1 a,(h v).2 a⟩⟩

abbrev Probe (α : Type) (m : Nat) := Bool × Advice α m

def suite (m : Nat) : List (Probe α m) :=
  [true,false].flatMap fun v => (tests G v m X ++ tests G v m Y).map (v,·)

def separate (m : Nat) : Option (Probe α m) :=
  (suite G X Y m).find? fun t => run G X t.1 m t.2 != run G Y t.1 m t.2

theorem witness {p : Probe α n} (h : separate G X Y n = some p) :
    run G X p.1 n p.2 ≠ run G Y p.1 n p.2 := by
  unfold separate at h
  simpa using List.find?_some h

theorem exact (m : Nat) : separate G X Y m = none ↔ Same G X Y m := by
  rw [separate,List.find?_eq_none]
  simp only [suite, List.mem_flatMap, List.mem_map, List.mem_append, Bool.not_eq_true, bne_eq_false_iff_eq]
  constructor
  · intro h
    apply (structural ..).mpr
    intro v
    have vv : v ∈ [true,false] := by cases v <;> simp
    constructor
    · apply complete
      intro a ha ok
      exact (h (v,a) ⟨v,vv,a,.inl ha,rfl⟩).symm.trans ok
    · apply complete
      intro a ha ok
      exact (h (v,a) ⟨v,vv,a,.inr ha,rfl⟩).trans ok
  · exact fun h p _ => h p.1 p.2

/-- Every sound summary refines this equivalence. -/
theorem coarsest {β : Type} (m : Nat) (key : Position α ι → β)
    (sound : ∀ A B, key A = key B → Same G A B m)
    (e : key X = key Y) : separate G X Y m = none :=
  (exact ..).mpr (sound X Y e)

#print axioms exact
#print axioms witness
#print axioms structural
#print axioms without_has
#print axioms neg
#print axioms complete
#print axioms transfer
end PrecedentLean.Language
