import PrecedentLean.ComplexityBounds
import PrecedentLean.EmpiricalSpectrum

namespace PrecedentLean.DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver

variable {α : Type}

def oppFacts (c : Case α) := c.facts.forSide c.outcome.flip
def Pref (G : CaseBase α) (s : Side) (A B : Reason α) : Prop :=
  ∃ c ∈ G, c.outcome = s ∧ SubFactors A (oppFacts c) ∧ SubFactors c.ratio B
def IncPref (G : CaseBase α) (A B : Reason α) :=
  Pref G .plaintiff A B ∧ Pref G .defendant B A
def Preserves (G : CaseBase α) (r : Case α) :=
  ∀ A B, IncPref (r :: G) A B → IncPref G A B
def Subsumes (c r : Case α) :=
  c.outcome = r.outcome ∧ SubFactors (oppFacts r) (oppFacts c) ∧ SubFactors c.ratio r.ratio
def CanavottoLegalBounded (k : Nat) (G : CaseBase α) (f : Filing α) (r : Case α) :=
  MatchesFiling f r ∧ r.ratio.length ≤ k ∧ Preserves G r

private theorem sub_id (R : Reason α) : SubFactors R R := fun _ h ↦ h
private theorem sub_comp {A B C : Reason α} (h : SubFactors A B) (j : SubFactors B C) :
    SubFactors A C := fun x hx ↦ j x (h x hx)
private theorem memSide {X : Scenario α} {s : Side} {x : Factor α} :
    x ∈ X.forSide s ↔ x ∈ X ∧ x.side = s := by
  simp only [Scenario.forSide,List.mem_filter,beq_iff_eq]

private theorem pref_sub {G T : CaseBase α} (incl : G ⊆ T) {s A B} (h : Pref G s A B) :
    Pref T s A B := by
  obtain ⟨c,hc,rest⟩ := h
  exact ⟨c,incl hc,rest⟩

private theorem no_self (s : Side) : s ≠ s.flip := by cases s <;> decide
private theorem eq_flip {s t : Side} (ne : s ≠ t) : s = t.flip := by
  cases s <;> cases t <;> first | rfl | contradiction
private theorem flip_rev {s t : Side} (op : s = t.flip) : t = s.flip := by rw [op,Side.flip_flip]

private theorem oppositePref {G : CaseBase α} {r : Case α} {A B}
    (h : Pref (r :: G) r.outcome.flip B A) : Pref G r.outcome.flip B A := by
  obtain ⟨c,hc,side,rest⟩ := h
  rcases List.mem_cons.mp hc with rfl | hc
  · exact False.elim (no_self _ side)
  · exact ⟨c,hc,side,rest⟩

private theorem oriented (G : CaseBase α) (s : Side) (A B : Reason α) :
    (Pref G s A B ∧ Pref G s.flip B A) ↔
      (if s = .plaintiff then IncPref G A B else IncPref G B A) := by
  cases s
  · rfl
  · exact and_comm

private theorem preserve_iff_oriented (G : CaseBase α) (r : Case α) :
    Preserves G r ↔ ∀ A B, Pref (r::G) r.outcome A B →
      Pref G r.outcome.flip B A → Pref G r.outcome A B := by
  have lift (A B : Reason α) (p : Preserves G r)
      (h : if r.outcome = .plaintiff then IncPref (r::G) A B else IncPref (r::G) B A) :
      (if r.outcome = .plaintiff then IncPref G A B else IncPref G B A) := by
    by_cases e : r.outcome = .plaintiff <;> simp only [e,ite_true,ite_false] at h ⊢ <;> exact p _ _ h
  constructor
  · intro p A B same other
    have old := pref_sub (List.subset_cons_self (a := r) (l := G)) other
    exact ((oriented G _ A B).mpr (lift A B p ((oriented (r::G) _ A B).mp ⟨same,old⟩))).1
  · intro h A B inc
    cases e : r.outcome with
    | plaintiff =>
      have other : Pref G .defendant B A := by
        rw [←show r.outcome.flip = .defendant from e ▸ rfl]
        exact oppositePref (e ▸ inc.2)
      exact ⟨e ▸ h A B (e ▸ inc.1) (e ▸ other),other⟩
    | defendant =>
      have other : Pref G .plaintiff A B := by
        rw [←show r.outcome.flip = .plaintiff from e ▸ rfl]
        exact oppositePref (e ▸ inc.1)
      exact ⟨other,e ▸ h B A (e ▸ inc.2) (e ▸ other)⟩

private theorem conflict_core {r c : Case α} (h : PairwiseConflict r c) :
    SubFactors r.ratio (oppFacts c) ∧ SubFactors c.ratio (oppFacts r) := by
  exact ⟨fun x hx ↦ memSide.mpr ⟨h.2.1 x hx,(r.ratio_polarity x hx).trans h.1⟩,
    fun x hx ↦ memSide.mpr ⟨h.2.2 x hx,(c.ratio_polarity x hx).trans (flip_rev h.1)⟩⟩

theorem preserves_iff [DecidableEq α] (G : CaseBase α) (r : Case α) :
    Preserves G r ↔ (∀ c ∈ G, ¬ PairwiseConflict r c) ∨ ∃ c ∈ G, Subsumes c r := by
  rw [preserve_iff_oriented]
  constructor
  · intro h
    by_cases b : ∃ c ∈ G, PairwiseConflict r c
    · obtain ⟨c,hc,conf⟩ := b
      have core := conflict_core conf
      exact Or.inr (h _ _ ⟨r,List.mem_cons_self,rfl,sub_id _,sub_id _⟩
        ⟨c,hc,flip_rev conf.1,core.1,core.2⟩)
    · exact Or.inl (fun c hc cf ↦ b ⟨c,hc,cf⟩)
  · intro dis A B newPref old
    obtain ⟨a,ha,sa,hA,hB⟩ := newPref
    rcases List.mem_cons.mp ha with rfl | ha
    · rcases dis with safe | ⟨d,hd,ds,df,dr⟩
      · obtain ⟨c,hc,op,hf,hr⟩ := old
        exact False.elim (safe c hc ⟨flip_rev op,
          fun x hx ↦ (memSide.mp (hf x (hB x hx))).1,
          fun x hx ↦ (memSide.mp (hA x (hr x hx))).1⟩)
      · exact ⟨d,hd,ds,sub_comp hA df,sub_comp dr hB⟩
    · exact ⟨a,ha,sa,hA,hB⟩

private theorem oneSide_consistent [DecidableEq α] (s : Side) (B : CaseBase α) (sides : ∀ c ∈ B, c.outcome = s) :
    Consistent B := by
  intro bad
  obtain ⟨a,ha,b,hb,conf⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
  have eq := conf.1
  rw [sides a ha,sides b hb] at eq
  exact no_self _ eq

private theorem opposite_rows (G : CaseBase Nat) (f : Filing Nat) (s : Side) :
    rows (G.filter (fun c ↦ decide (c.outcome = s.flip))) f s = rows G f s := by
  unfold rows
  congr 2
  rw [List.filter_filter]
  apply List.filter_congr
  intro c _
  change (decide (s = c.outcome.flip ∧ SubFactors c.ratio f.scenario) &&
    decide (c.outcome = s.flip)) = decide (s = c.outcome.flip ∧ SubFactors c.ratio f.scenario)
  by_cases e : s = c.outcome.flip
  · simp only [flip_rev e,decide_true,Bool.and_true]
  · simp only [e,false_and,decide_false,Bool.false_and]

theorem safe_iff_hits (G : CaseBase Nat) (f : Filing Nat) (r : Case Nat) (hm : MatchesFiling f r) :
    (∀ c ∈ G, ¬ PairwiseConflict r c) ↔ Hits (r.ratio.map Factor.id) (rows G f r.outcome) := by
  let T := G.filter (fun c ↦ decide (c.outcome = r.outcome.flip))
  have ok : Consistent T := oneSide_consistent _ _ (fun c hc ↦ of_decide_eq_true (List.mem_filter.mp hc).2)
  rw [←opposite_rows G f r.outcome]
  have equivalence := legal_ratio_iff_hits (k := r.ratio.length) ok hm
  have compatible := WidthOne.cons_iff (r := r) ok
  constructor
  · intro h
    exact (equivalence.mp ⟨⟨hm,compatible.mpr (fun c hc ↦ h c (List.mem_filter.mp hc).1)⟩,
      Nat.le_refl _⟩).2
  · intro hits c hc conf
    have legal := equivalence.mpr ⟨Nat.le_refl _,hits⟩
    exact compatible.mp legal.1.2 c (List.mem_filter.mpr ⟨hc,decide_eq_true (flip_rev conf.1)⟩) conf

theorem canavotto_legal_iff (G : CaseBase Nat) (f : Filing Nat) (r : Case Nat) (k : Nat) :
    CanavottoLegalBounded k G f r ↔
      MatchesFiling f r ∧ r.ratio.length ≤ k ∧
      (Hits (r.ratio.map Factor.id) (rows G f r.outcome) ∨ ∃ c ∈ G, Subsumes c r) := by
  apply and_congr_right
  intro hm
  exact and_congr Iff.rfl ((preserves_iff G r).trans (or_congr (safe_iff_hits G f r hm) Iff.rfl))

private def full (f : Filing α) (s : Side) (adm : AdmissibleFiling f) : Case α where
  name := f.id
  facts := f.scenario
  ratio := f.scenario.forSide s
  outcome := s
  ratio_nonempty := adm _
  ratio_in_facts := fun _ h ↦ (memSide.mp h).1
  ratio_polarity := fun _ h ↦ (memSide.mp h).2

private theorem full_subsumed {f : Filing α} {adm s c} (conf : PairwiseConflict (full f s adm) c) :
    Subsumes c (full f s.flip adm) := by
  have rev := flip_rev conf.1
  change c.outcome = s.flip at rev
  refine ⟨rev,?_,?_⟩
  · intro x hx
    change x ∈ f.scenario.forSide s.flip.flip at hx
    rw [Side.flip_flip] at hx
    exact memSide.mpr ⟨conf.2.1 _ hx,(memSide.mp hx).2.trans conf.1⟩
  · intro x hx; exact memSide.mpr ⟨conf.2.2 _ hx,(c.ratio_polarity _ hx).trans rev⟩

/-- Unrestricted full-side reply on any history, including a history that already
contains a contrary preference. A blocker for one full ratio subsumes the other. -/
theorem full_reply [DecidableEq α] (G : CaseBase α) (f : Filing α) (adm : AdmissibleFiling f) :
    ∃ r, MatchesFiling f r ∧ Preserves G r ∧ r.ratio.length ≤ f.scenario.length := by
  have len (s : Side) : (full f s adm).ratio.length ≤ f.scenario.length := List.length_filter_le ..
  by_cases blocked : ∃ c ∈ G, PairwiseConflict (full f .plaintiff adm) c
  · obtain ⟨c,hc,conf⟩ := blocked
    exact ⟨full f .defendant adm,⟨rfl,rfl⟩,(preserves_iff ..).mpr (Or.inr ⟨c,hc,full_subsumed conf⟩),len _⟩
  · exact ⟨full f .plaintiff adm,⟨rfl,rfl⟩,(preserves_iff ..).mpr (Or.inl (fun c hc cf ↦ blocked ⟨c,hc,cf⟩)),len _⟩

private theorem inc_sub {G T : CaseBase α} (inc : G ⊆ T) {A B} (h : IncPref G A B) :
    IncPref T A B := ⟨pref_sub inc h.1,pref_sub inc h.2⟩

private theorem ghost_step {G : CaseBase α} {d r : Case α}
    (old : Preserves G d) (step : Preserves (d :: G) r) :
    Preserves G r ∧ Preserves (r :: G) d := by
  have up : r::G ⊆ r::d::G := List.cons_subset_cons _ (List.subset_cons_self _ _)
  have swap : d::r::G ⊆ r::d::G := fun x h ↦ by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  exact ⟨fun A B h ↦ old A B (step A B (inc_sub up h)),
    fun A B h ↦ inc_sub (List.subset_cons_self _ _) (old A B (step A B (inc_sub swap h)))⟩

private theorem no_capture [DecidableEq α] {G : CaseBase α} {d : Case α} {q s}
    (facts : d.facts = q) (op : d.outcome = s.flip) (old : Preserves G d) :
    ¬ ParaForced G q s := by
  rintro ⟨c,hc,supp,clear⟩
  have flip : d.outcome = c.outcome.flip := op.trans (congrArg Side.flip supp.1.symm)
  have conf : PairwiseConflict d c :=
    ⟨flip,fun x hx ↦ supp.2.2 x (memSide.mpr ⟨facts ▸ d.ratio_in_facts x hx,(d.ratio_polarity x hx).trans op⟩),
      fun x hx ↦ facts ▸ supp.2.1 x hx⟩
  rcases (preserves_iff G d).mp old with safe | ⟨b,hb,side,opp,ratio⟩
  · exact safe c hc conf
  · exact clear ⟨b,hb,flip_rev (side.trans flip),
      fun x hx ↦ (memSide.mp (opp x ((conflict_core conf).2 x hx))).1,sub_comp ratio conf.2.1⟩

def CanavottoWinsWithin (k : Nat) : Nat → List (Filing α) → CaseBase α → Scenario α → Side → Prop
  | 0,_,G,q,s => ParaForced G q s
  | n+1,P,G,q,s => ParaForced G q s ∨ ∃ f ∈ P, AdmissibleFiling f ∧
      (∃ r, CanavottoLegalBounded k G f r) ∧ ∀ r, CanavottoLegalBounded k G f r →
        CanavottoWinsWithin k n P (r::G) q s

/-- The cap admits every full-side reply in this pool. Only the initial opposing
ghost must preserve preference inconsistencies. The initial history may be inconsistent. -/
theorem canavotto_all_horizon_court_defense [DecidableEq α] (P : List (Filing α)) (k : Nat)
    (width : ∀ f ∈ P, f.scenario.length ≤ k) (G : CaseBase α) (d : Case α) (q s)
    (facts : d.facts = q) (op : d.outcome = s.flip) (safe : Preserves G d) (h : Nat) :
    ¬ CanavottoWinsWithin k h P G q s := by
  induction h generalizing G with
  | zero => exact no_capture facts op safe
  | succ h ih =>
    rintro (win | ⟨f,hf,adm,_,all⟩)
    · exact no_capture facts op safe win
    · obtain ⟨r,matchF,ok,len⟩ := full_reply (d::G) f adm
      have pair := ghost_step safe ok
      exact ih _ pair.2 (all r ⟨matchF,Nat.le_trans len (width f hf),pair.1⟩)

private theorem preserve_congr {G T : CaseBase α} (mem : ∀ c, c ∈ G ↔ c ∈ T) (r : Case α) :
    Preserves G r ↔ Preserves T r := by
  simp only [Preserves,IncPref,Pref,List.mem_cons,mem]

private theorem game_congr {G T : CaseBase α} {k n P q s} (mem : ∀ c, c ∈ G ↔ c ∈ T)
    (h : CanavottoWinsWithin k n P G q s) : CanavottoWinsWithin k n P T q s := by
  induction n generalizing G T with
  | zero => simpa only [CanavottoWinsWithin,ParaForced,Undercuts,mem] using h
  | succ n ih =>
    have legal (f : Filing α) (r : Case α) : CanavottoLegalBounded k G f r ↔ CanavottoLegalBounded k T f r :=
      and_congr Iff.rfl (and_congr Iff.rfl (preserve_congr mem r))
    rcases h with done | ⟨f,hf,adm,⟨r,hr⟩,all⟩
    · exact Or.inl (by simpa only [ParaForced,Undercuts,mem] using done)
    · exact Or.inr ⟨f,hf,adm,⟨r,(legal f r).mp hr⟩,fun t ht ↦ ih
        (fun c ↦ by simp only [List.mem_cons,mem]) (all t ((legal f t).mpr ht))⟩

theorem erase_length {β : Type} [DecidableEq β] {f : β} {L : List β} (mem : f ∈ L) :
    (L.erase f).length+1 = L.length := by
  induction L with
  | nil => cases mem
  | cons a as ih =>
    by_cases e : a = f
    · subst a; rw [List.erase_cons_head,List.length_cons]
    · rw [List.erase_cons,ite_eq_right (by simpa only [beq_iff_eq] using e)]
      exact congrArg Nat.succ (ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e)))

theorem erase_keeps {β : Type} [DecidableEq β] {g f : β} {L : List β} (ne : g ≠ f)
    (mem : g ∈ L) : g ∈ L.erase f := by
  induction L with
  | nil => cases mem
  | cons a as ih =>
    by_cases e : a = f
    · subst a; rw [List.erase_cons_head]; exact (List.mem_cons.mp mem).resolve_left ne
    · rw [List.erase_cons,ite_eq_right (by simpa only [beq_iff_eq] using e)]
      exact (List.mem_cons.mp mem).elim (fun eq ↦ eq ▸ List.mem_cons_self)
        (fun tail ↦ List.mem_cons_of_mem _ (ih tail))

private theorem norm [DecidableEq α] {G : CaseBase α} {k n P q s}
    (h : CanavottoWinsWithin k n P G q s) (L : List (Filing α))
    (seen : ∀ f ∈ P, f ∉ L → ∃ r ∈ G, MatchesFiling f r ∧ r.ratio.length ≤ k) :
    CanavottoWinsWithin k L.length P G q s := by
  have terminal {G : CaseBase α} {j : Nat} (done : ParaForced G q s) : CanavottoWinsWithin k j P G q s := by
    cases j <;> first | exact done | exact Or.inl done
  induction n generalizing G L with
  | zero => exact terminal h
  | succ n ih =>
    rcases h with done | ⟨f,hf,adm,play,next⟩
    · exact terminal done
    · by_cases fresh : f ∈ L
      · rw [←erase_length fresh]
        refine Or.inr ⟨f,hf,adm,play,fun r hr ↦ ih (next r hr) (L.erase f) ?_⟩
        intro g hg miss
        by_cases eq : g = f
        · subst g; exact ⟨r,List.mem_cons_self,hr.1,hr.2.1⟩
        · obtain ⟨d,hd,m⟩ := seen g hg (fun mem ↦ miss (erase_keeps eq mem))
          exact ⟨d,List.mem_cons_of_mem _ hd,m⟩
      · obtain ⟨r,hr,matchF,len⟩ := seen f hf fresh
        have incl : r::G ⊆ G := List.cons_subset.mpr ⟨hr,fun _ m ↦ m⟩
        have legal : CanavottoLegalBounded k G f r := ⟨matchF,len,fun _ _ inc ↦ inc_sub incl inc⟩
        exact ih (game_congr (T := G) (fun _ ↦ ⟨fun h ↦ incl h,List.mem_cons_of_mem _⟩) (next r legal)) L seen

theorem canavotto_no_refiling [DecidableEq α] {G : CaseBase α} {k h P q s}
    (win : CanavottoWinsWithin k h P G q s) : CanavottoWinsWithin k P.eraseDups.length P G q s :=
  norm win _ (fun _ mem absent ↦ False.elim (absent (List.mem_eraseDups.mpr mem)))

private def single (f : Filing α) (x : Factor α) (hit : x ∈ f.scenario) : Case α where
  name := f.id
  facts := f.scenario
  ratio := [x]
  outcome := x.side
  ratio_nonempty := List.cons_ne_nil _ _
  ratio_in_facts := fun _ h ↦ List.mem_singleton.mp h ▸ hit
  ratio_polarity := fun _ h ↦ List.mem_singleton.mp h ▸ rfl

theorem virgin_width_one_reply [DecidableEq α] (s : Side) (G : CaseBase α)
    (oneSide : ∀ c ∈ G, c.outcome = s.flip) (f : Filing α) (adm : AdmissibleFiling f) :
    ∃ r, LegalReplyBounded 1 G f r ∧ r.outcome = s.flip := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (adm s.flip)
  let r := single f x (memSide.mp hx).1
  have side : r.outcome = s.flip := (memSide.mp hx).2
  refine ⟨r,⟨⟨⟨rfl,rfl⟩,oneSide_consistent s.flip _ ?_⟩,Nat.le_refl 1⟩,side⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact side
  · exact oneSide c hc

theorem one_side_immunity [DecidableEq α] (s : Side) (G : CaseBase α)
    (oneSide : ∀ c ∈ G, c.outcome = s.flip) (k : Nat) (pos : 0 < k)
    (P : List (Filing α)) (q : Scenario α) (h : Nat) : ¬ Win k h P G q s := by
  have clear (G : CaseBase α) (sides : ∀ c ∈ G, c.outcome = s.flip) : ¬ ParaForced G q s := by
    rintro ⟨c,hc,sup,_⟩
    exact no_self s (sup.1.symm.trans (sides _ hc))
  induction h generalizing G with
  | zero => exact clear G oneSide
  | succ n ih =>
    rintro (done | ⟨f,_,adm,_,all⟩)
    · exact clear G oneSide done
    · obtain ⟨r,legal,side⟩ := virgin_width_one_reply s G oneSide f adm
      exact ih _ (fun c hc ↦ (List.mem_cons.mp hc).elim (fun e ↦ e ▸ side) (oneSide c))
        (all r ⟨legal.1,Nat.le_trans legal.2 pos⟩)

theorem virgin_immunity [DecidableEq α] (s : Side) (k : Nat) (pos : 0 < k) (P : List (Filing α))
    (q : Scenario α) (h : Nat) : ¬ Win k h P [] q s :=
  one_side_immunity s [] (fun _ h ↦ nomatch h) k pos P q h

def sideIds (f : Filing Nat) (s : Side) := (f.scenario.forSide s).map Factor.id

def canonicalEdge (f : Filing Nat) (s : Side) (E : List Nat) :=
  (sideIds f s).filter (fun i ↦ E.contains i)

private theorem side_mem (f : Filing Nat) (s : Side) (i : Nat) :
    i ∈ sideIds f s ↔ (⟨i,s⟩ : Factor Nat) ∈ f.scenario := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨m,eq⟩ := memSide.mp m
    change b = s at eq
    cases eq; exact m
  · intro m
    exact List.mem_map.mpr ⟨⟨i,s⟩,memSide.mpr ⟨m,rfl⟩,rfl⟩

private theorem edge_fixed (f : Filing Nat) (s : Side) (p : Nat → Bool) :
    canonicalEdge f s ((sideIds f s).filter p) = (sideIds f s).filter p := by
  apply List.filter_congr
  intro i hi
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,List.mem_filter,hi,true_and]

/-- Every historical row has the filing side's fixed order and multiplicity. -/
theorem row_order_necessary (G : CaseBase Nat) (f : Filing Nat) (s : Side) (H : List (List Nat))
    (e : rows G f s = sideIds f s :: H) : ∀ E ∈ H, canonicalEdge f s E = E := by
  have tail := congrArg List.tail e
  intro E he
  rw [←show (rows G f s).tail = H from tail] at he
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp he
  exact edge_fixed f s _

/-- Newest ruling first. Every step records an admissible filing, a legal width-one
ruling, its fixed outcome, and hence a consistent new prefix. -/
inductive Built (s : Side) : CaseBase Nat → Prop where
  | empty : Built s []
  | step {B f r} : Built s B → AdmissibleFiling f → LegalReplyBounded 1 B f r →
      r.outcome = s → Built s (r::B)

private theorem built_sides {s B} (b : Built s B) : ∀ c ∈ B, c.outcome = s := by
  induction b with
  | empty => exact fun _ m ↦ nomatch m
  | step h _ _ side ih =>
    intro c hc
    exact (List.mem_cons.mp hc).elim (fun e ↦ e ▸ side) (ih _)

private def largest : List Nat → Nat
  | [] => 0
  | i::is => max i (largest is)

private theorem le_largest {i : Nat} {L : List Nat} (h : i ∈ L) : i ≤ largest L := by
  induction L with
  | nil => cases h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

private def edgeFiling (f : Filing Nat) (s : Side) (x : Factor Nat) (E : List Nat) : Filing Nat :=
  ⟨String.ofList [],x :: ⟨largest (sideIds f s)+1,s⟩ ::
    ((f.scenario.forSide s).filter (fun a ↦ !E.contains a.id))⟩

private theorem edge_mem {f s x E i} (op : Factor.side x = s.flip) (hi : i ∈ sideIds f s) :
    (⟨i,s⟩ : Factor Nat) ∈ (edgeFiling f s x E).scenario ↔ i ∉ E := by
  have fresh : i ≠ largest (sideIds f s)+1 := Nat.ne_of_lt (Nat.lt_succ_of_le (le_largest hi))
  have neq : (⟨i,s⟩ : Factor Nat) ≠ x := fun h ↦ no_self s ((congrArg Factor.side h).trans op)
  have nmark : (⟨i,s⟩ : Factor Nat) ≠ ⟨largest (sideIds f s)+1,s⟩ := fun e ↦ fresh (congrArg Factor.id e)
  have m : (⟨i,s⟩ : Factor Nat) ∈ f.scenario.forSide s := memSide.mpr ⟨(side_mem ..).mp hi,rfl⟩
  simp only [edgeFiling,List.mem_cons,neq,nmark,false_or,List.mem_filter,m,true_and,
    Bool.not_eq_true',Bool.eq_false_iff]
  exact not_congr List.contains_iff_mem

private theorem edge_admissible (f : Filing Nat) (s : Side) (x : Factor Nat) (op : x.side = s.flip) (E) :
    AdmissibleFiling (edgeFiling f s x E) := by
  intro t e
  by_cases same : t = s
  · subst t
    exact List.not_mem_nil (e ▸ memSide.mpr
      ⟨List.mem_cons_of_mem _ List.mem_cons_self,(rfl : (⟨largest (sideIds f s)+1,s⟩ : Factor Nat).side = s)⟩)
  · have flip := eq_flip same
    exact List.not_mem_nil (e ▸ memSide.mpr ⟨List.mem_cons_self,op.trans flip.symm⟩)

theorem chronological_rows (f : Filing Nat) (adm : AdmissibleFiling f) (s : Side) (H : List (List Nat)) :
    ∃ G, Built s.flip G ∧ rows G f s = sideIds f s :: H.map (canonicalEdge f s) := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (adm s.flip)
  obtain ⟨mem,op⟩ := memSide.mp hx
  induction H with
  | nil => exact ⟨[],.empty,rfl⟩
  | cons E H ih =>
    obtain ⟨G,built,rowsG⟩ := ih
    let g := edgeFiling f s x E
    let c := single g x List.mem_cons_self
    have side : c.outcome = s.flip := op
    have ok : Consistent (c::G) := oneSide_consistent s.flip _ (fun d hd ↦ (List.mem_cons.mp hd).elim
      (fun e ↦ e ▸ side) (built_sides built d))
    refine ⟨c::G,.step built (edge_admissible _ _ _ op _) ⟨⟨⟨rfl,rfl⟩,ok⟩,Nat.le_refl 1⟩ side,?_⟩
    have active : s = c.outcome.flip ∧ SubFactors c.ratio f.scenario :=
      ⟨flip_rev side,fun y h ↦ List.mem_singleton.mp h ▸ mem⟩
    have gap : ((sideIds f s).filter (fun i ↦ decide ((⟨i,s⟩ : Factor Nat) ∉ c.facts))) = canonicalEdge f s E := by
      apply List.filter_congr
      intro i hi
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,List.contains_iff_mem]
      rw [show (⟨i,s⟩ : Factor Nat) ∈ c.facts ↔ i ∉ E from edge_mem op hi]
      exact Decidable.not_not
    unfold rows at rowsG ⊢
    rw [List.filter_cons]
    split
    · rw [List.map_cons,List.map_cons]
      apply congrArg (List.cons (sideIds f s))
      exact (congrArg (fun E ↦ E :: _) gap).trans (congrArg (List.cons _) (List.cons.inj rowsG).2)
    · rename_i h
      exact False.elim (h (decide_eq_true active))

theorem realizable_rows_iff (f : Filing Nat) (adm : AdmissibleFiling f) (s : Side) (H : List (List Nat)) :
    (∃ G, Built s.flip G ∧ rows G f s = sideIds f s :: H) ↔ ∀ E ∈ H, canonicalEdge f s E = E := by
  constructor
  · rintro ⟨G,_,e⟩; exact row_order_necessary G f s H e
  · intro canonical
    obtain ⟨G,h,eq⟩ := chronological_rows f adm s H
    have same : H.map (canonicalEdge f s) = H := by
      simpa using List.map_congr_left canonical
    exact ⟨G,h,eq.trans (congrArg (List.cons _) same)⟩

def IncCase (G : CaseBase α) (a b : Case α) := a ∈ G ∧ b ∈ G ∧ PairwiseConflict a b

private def sample (swapped : Bool) : Filing Nat :=
  let p : Factor Nat := ⟨0,.plaintiff⟩
  let d : Factor Nat := ⟨1,.defendant⟩
  ⟨String.ofList [],if swapped then [d,p] else [p,d]⟩

private def pcase := single (sample false) (⟨0,.plaintiff⟩ : Factor Nat) (by decide)
private def dcase := single (sample false) (⟨1,.defendant⟩ : Factor Nat) (by decide)
private def splitCourt : CaseBase Nat := [pcase,dcase]

theorem inconsistent_defense_witness :
    Inconsistent splitCourt ∧ Preserves splitCourt dcase ∧ AdmissibleFiling (sample true) ∧
    ∀ h, ¬ CanavottoWinsWithin 2 h [sample true] splitCourt dcase.facts .plaintiff := by
  have safe : Preserves splitCourt dcase := fun _ _ inc ↦ inc_sub
    (List.cons_subset.mpr ⟨List.mem_cons_of_mem _ List.mem_cons_self,fun _ h ↦ h⟩) inc
  have adm : AdmissibleFiling (sample true) := fun s ↦ by cases s <;> decide
  exact ⟨(inconsistent_iff_pairwise_conflict _).mpr ⟨pcase,List.mem_cons_self,dcase,List.mem_cons_of_mem _ List.mem_cons_self,by decide⟩,
    safe,adm,canavotto_all_horizon_court_defense _ 2 (fun f hf ↦ List.mem_singleton.mp hf ▸ Nat.le_refl _)
      _ dcase _ _ rfl rfl safe⟩

/-- Changing the order of the signed facts makes every matching case fresh.
Every ruling on this filing creates a new case pair in the inconsistent history,
even though full-width preference-preserving replies exist. -/
theorem case_pair_deadlock :
    (∃ r, CanavottoLegalBounded 2 splitCourt (sample true) r) ∧
    ¬ ∃ r, MatchesFiling (sample true) r ∧
      ∀ a b, IncCase (r::splitCourt) a b → IncCase splitCourt a b := by
  obtain ⟨r,hm,ok,sz⟩ := full_reply splitCourt (sample true) inconsistent_defense_witness.2.2.1
  refine ⟨⟨r,hm,sz,ok⟩,?_⟩
  rintro ⟨c,hf,closed⟩
  have different : c ∉ splitCourt := by
    intro mem
    have e := hf.2
    rcases List.mem_cons.mp mem with rfl | h
    · contradiction
    · obtain rfl := List.mem_singleton.mp h
      contradiction
  have subP : SubFactors c.ratio pcase.facts := by
    intro x hx
    have mem := hf.2 ▸ c.ratio_in_facts x hx
    rcases List.mem_cons.mp mem with rfl | h
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_singleton.mp h ▸ List.mem_cons_self
  cases e : c.outcome with
  | plaintiff =>
    apply different (closed c dcase ⟨List.mem_cons_self,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),e,subP,?_⟩).1
    intro x hx; rw [hf.2]; exact List.mem_singleton.mp hx ▸ List.mem_cons_self
  | defendant =>
    apply different (closed c pcase ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self,e,subP,?_⟩).1
    intro x hx; rw [hf.2]; exact List.mem_singleton.mp hx ▸ List.mem_cons_of_mem _ List.mem_cons_self

theorem reversed_edge_obstruction :
    let f : Filing Nat := ⟨String.ofList [],[⟨0,.plaintiff⟩,⟨1,.plaintiff⟩,⟨2,.defendant⟩]⟩
    AdmissibleFiling f ∧ [1,0] ⊆ sideIds f .plaintiff ∧
      ∀ G, rows G f .plaintiff ≠ sideIds f .plaintiff :: [[1,0]] := by
  dsimp only
  refine ⟨fun s ↦ by cases s <;> decide,by decide,?_⟩
  intro G eq
  have bad := row_order_necessary _ _ _ _ eq _ List.mem_cons_self
  contradiction

open UniformReadings

/-- Counterfactual label completions on fixed facts require both outcomes to admit
a nonempty ratio. This construction applies to an admissible annotated scenario. -/
def labelReadings (f : Filing Nat) (adm : AdmissibleFiling f) : ReadingFamily Side where
  readings := [.plaintiff,.defendant]
  nonempty := List.cons_ne_nil _ _
  docket s := [full f s adm]
  consistent s admitted := by
    rcases List.mem_cons.mp admitted with rfl | hd
    · exact oneSide_consistent .plaintiff _ (fun _ hc ↦ List.mem_singleton.mp hc ▸ rfl)
    · obtain rfl := List.mem_singleton.mp hd
      exact oneSide_consistent .defendant _ (fun _ hc ↦ List.mem_singleton.mp hc ▸ rfl)

theorem labels_uniform {f : Filing Nat} (adm : AdmissibleFiling f) (g : Filing Nat)
    (r : Case Nat) (k : Nat) (hm : MatchesFiling g r) :
    let F := labelReadings f adm
    (∀ i, i ∈ F.readings → EpistemicGames.After k (fun j ↦ j ∈ F.readings) F.docket g r i) ↔
      r.ratio.length ≤ k ∧ Hits (r.ratio.map Factor.id) (jointRows F g r.outcome) := by
  dsimp only
  rw [←uniform_legal_ratio_iff_hits _ hm]
  exact ⟨fun h s hs ↦ (h s hs).2,fun h s hs ↦ ⟨hs,h s hs⟩⟩

/-- The actual Chamber/Grand Chamber pair in family 001-167114 changes both
signed facts and outcome. A plaintiff ratio on the Chamber facts alone is impossible.
The final conjunct gives the uniform obligation on the two observed reading dockets. -/
theorem observed_family_obligation :
    ∃ F : ReadingFamily Side,
      (∃ a b : Case Nat, F.docket .defendant = [a] ∧ F.docket .plaintiff = [b] ∧
        a.facts = [⟨4,.defendant⟩] ∧ a.outcome = .defendant ∧
        b.facts = [⟨4,.plaintiff⟩,⟨5,.plaintiff⟩] ∧ b.outcome = .plaintiff ∧ Consistent [a,b]) ∧
      (¬ ∃ r : Case Nat, r.facts = [⟨4,.defendant⟩] ∧ r.outcome = .plaintiff) ∧
      ∀ g r k, MatchesFiling g r →
        ((∀ i, i ∈ F.readings → LegalReplyBounded k (F.docket i) g r) ↔
          r.ratio.length ≤ k ∧ Hits (r.ratio.map Factor.id) (jointRows F g r.outcome)) := by
  obtain ⟨a,b,af,ao,bf,bo,ok⟩ := EmpiricalSpectrum.family167114_opposite_consistent
  let docket : Side → CaseBase Nat := fun side ↦ match side with | .defendant => [a] | .plaintiff => [b]
  have singletonOK (r : Case Nat) : Consistent [r] :=
    oneSide_consistent r.outcome _ (fun _ hc ↦ List.mem_singleton.mp hc ▸ rfl)
  let F : ReadingFamily Side := ⟨[.plaintiff,.defendant],List.cons_ne_nil _ _,docket,
    fun s _ ↦ by cases s <;> exact singletonOK _⟩
  refine ⟨F,⟨a,b,rfl,rfl,af,ao,bf,bo,ok⟩,?_,fun _ _ _ hm ↦ uniform_legal_ratio_iff_hits _ hm⟩
  rintro ⟨r,facts,outcome⟩
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ r.ratio_nonempty
  have m := r.ratio_in_facts x hx
  rw [facts] at m
  have pol := (r.ratio_polarity x hx).trans outcome
  rw [List.mem_singleton.mp m] at pol
  contradiction

end PrecedentLean.DynamicCanavotto
