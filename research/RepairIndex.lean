import PrecedentLean.ContinuationChecks

/-! Reuse of literal positive certificates across source-key edits.
    Scope: fixed public action pool, full public replies, append-only play after edits. -/
namespace PrecedentLean.RepairIndex
open CapturePolicy EpistemicGames PrecedentGames BoundedWidthGames SharedRepair

/-- Unlike outcome equivalence, this transports the *same* advice, including
    partial trees. No reordering or decoding of hidden-world identities is needed. -/
theorem transport {α ι : Type} [DecidableEq α] {k P q s} (n : Nat)
    {W : List ι} {D E : ι → CaseBase α} (a : Advice α n)
    (same : ∀ i ∈ W, SameProfile k P q s (D i) (E i))
    (ok : check k P q s true n W D a = true) : check k P q s true n W E a = true := by
  induction n generalizing W D E with
  | zero =>
    simp [check, terminal] at ok ⊢
    exact fun i hi => (same i hi).goal.mp (ok i hi)
  | succ n ih =>
    simp only [check, ↓reduceIte, Bool.or_eq_true, terminal, List.all_eq_true,
      decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, playable_exact] at ok ⊢
    rcases ok with done | ⟨f,hf,⟨adm,play⟩,branches⟩
    · exact .inl fun i hi => (same i hi).goal.mp (done i hi)
    refine .inr ⟨f,hf,⟨adm,fun i hi => ?_⟩,fun r hr => ?_⟩
    · obtain ⟨t,ht⟩ := play i hi
      exact ⟨t,((same i hi).menu f hf t).mp ht⟩
    · obtain ⟨i,hi,leg⟩ := reachable_exact.mp hr
      have hd : r ∈ reachable k W D f :=
        reachable_exact.mpr ⟨i,hi,((same i hi).menu f hf r).mpr leg⟩
      have eq : survivors k W D f r = survivors k W E f r := by
        apply List.filter_congr
        intro j hj
        exact Bool.eq_iff_iff.mpr (by simp [BoundedSearch.replies_exact, (same j hj).menu f hf r])
      obtain ⟨row,mem,rf,col,mc,rc,hc⟩ := listed_exact.mp (branches r hd)
      apply listed_exact.mpr
      refine ⟨row,mem,rf,col,mc,rc,?_⟩
      rw [← eq]
      refine ih col.2 (fun j hj => ?_) hc
      obtain ⟨hw,hlegal⟩ := survivors_exact.mp hj
      exact profile_step (same j hw) hf hlegal

/-- Precompute occurrence-level conflict rows. Generate the candidate
    universe against an empty docket, so deletion can enable new replies. -/
def rowsFor (F : Family) (w k : Nat) (f : Filing Nat) :=
  (BoundedSearch.replies k [] f).map fun r =>
    (r, F.keys.filter fun a => decide (PairwiseConflict r (F.record w a)))

def menu (rows : List (Case Nat × List Nat)) (edits : List Nat) :=
  (rows.filter fun row => row.2.all (edits.contains ·)).map Prod.fst

def sources (F : Family) (w : Nat) (q : Scenario Nat) (s : Side) :=
  F.keys.filter fun a => decide (Supports (F.record w a) q s)

def goal (ids edits : List Nat) := ids.any fun a => decide (a ∉ edits)

theorem goal_exact {F : Family} {w : Nat} (hw : w ∈ F.worlds) (q s edits) :
    goal (sources F w q s) edits = true ↔ ParaForced (retained F w edits) q s := by
  rw [paraForced_conservative_extension _ (retained_consistent hw)]
  change _ ↔ ∃ c ∈ retained F w edits, Supports c q s
  simp only [goal, sources, List.any_eq_true, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨a,⟨ha,h⟩,left⟩
    exact ⟨_, retained_mem.mpr ⟨a,ha,left,rfl⟩, h⟩
  · rintro ⟨c,hc,h⟩
    obtain ⟨a,ha,left,rfl⟩ := retained_mem.mp hc
    exact ⟨a,⟨ha,h⟩,left⟩

theorem menu_exact {F : Family} {w : Nat} (hw : w ∈ F.worlds) (k f edits r) :
    r ∈ menu (rowsFor F w k f) edits ↔ LegalReplyBounded k (retained F w edits) f r := by
  simp only [menu, rowsFor, List.mem_map, List.mem_filter, List.all_eq_true]
  constructor
  · rintro ⟨_,⟨⟨t,ht,rfl⟩,cover⟩,rfl⟩
    obtain ⟨⟨hm,_⟩,cap⟩ := BoundedSearch.replies_exact.mp ht
    refine ⟨⟨hm,(WidthOne.cons_iff (retained_consistent hw) t).mpr ?_⟩,cap⟩
    rintro c hc conflict
    obtain ⟨a,ha,left,rfl⟩ := retained_mem.mp hc
    exact left (by simpa using cover a (List.mem_filter.mpr ⟨ha,decide_eq_true conflict⟩))
  · rintro ⟨⟨hm,ok⟩,cap⟩
    have nil : Consistent ([] : CaseBase Nat) := by
      rw [Consistent,inconsistent_iff_pairwise_conflict]; simp
    have empty : r ∈ BoundedSearch.replies k [] f :=
      BoundedSearch.replies_exact.mpr ⟨⟨hm,(WidthOne.cons_iff nil r).mpr (by simp)⟩,cap⟩
    refine ⟨_,⟨⟨r,empty,rfl⟩,?_⟩,rfl⟩
    intro a ha
    obtain ⟨hk,hconf⟩ := List.mem_filter.mp ha
    simp only [List.contains_iff_mem]
    by_cases deleted : a ∈ edits
    · exact deleted
    · exact False.elim ((WidthOne.cons_iff (retained_consistent hw) r).mp ok _
        (retained_mem.mpr ⟨a,hk,deleted,rfl⟩) (of_decide_eq_true hconf))


abbrev Table := List (List Nat × List (List (Case Nat × List Nat)))

def compile (F : Family) (k : Nat) (P : List (Filing Nat)) (q : Scenario Nat) (s : Side) : Table :=
  F.worlds.map fun w => (sources F w q s, P.map (rowsFor F w k))

def query (t : Table) (edits : List Nat) :=
  t.map fun row => (goal row.1 edits, row.2.map fun rs => menu rs edits)

def edited (F : Family) (edits : List Nat) := fun w => retained F w edits

theorem profile {F : Family} {k P q s A B}
    (eq : query (compile F k P q s) A = query (compile F k P q s) B)
    (w) (hw : w ∈ F.worlds) :
    SameProfile k P q s (edited F A w) (edited F B w) := by
  simp only [query, compile, List.map_map, List.map_inj_left, Function.comp_apply,
    Prod.mk.injEq] at eq
  obtain ⟨g,m⟩ := eq w hw
  constructor
  · unfold edited
    rw [← goal_exact hw, ← goal_exact hw, g]
  · intro f hf r
    unfold edited
    rw [← menu_exact hw, ← menu_exact hw, m f hf]

/-- The same proof object works across edits with matching indexed signatures.
    Eligibility and cost are separate checks, even for equivalent edits. -/
theorem reuse {F : Family} {k P q s A B n} (a : Advice Nat n)
    (eq : query (compile F k P q s) A = query (compile F k P q s) B)
    (ok : check k P q s true n F.worlds (edited F A) a = true) :
    check k P q s true n F.worlds (edited F B) a = true ∧
    UniformWinsWithin k n (· ∈ F.worlds) (edited F B) P q s := by
  have accepted := transport n a (profile eq) ok
  exact ⟨accepted, (search_exact ..).mp (check_sound _ _ _ _ _ _ _ _ _ accepted)⟩

#print axioms transport
#print axioms menu_exact
#print axioms goal_exact
#print axioms reuse

/-- Reusing a failed check also preserves only the checker verdict. -/
theorem verdict {F : Family} {k P q s A B n} (a : Advice Nat n)
    (eq : query (compile F k P q s) A = query (compile F k P q s) B) :
    check k P q s true n F.worlds (edited F A) a =
      check k P q s true n F.worlds (edited F B) a :=
  Bool.eq_iff_iff.mpr ⟨transport n a (profile eq), transport n a (profile eq.symm)⟩

#print axioms verdict
end PrecedentLean.RepairIndex
