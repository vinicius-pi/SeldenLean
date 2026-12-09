import PrecedentLean.RestorationSharp
import PrecedentLean.StableRepair
import PrecedentLean.CapturePolicy

namespace PrecedentLean.StructuralDichotomies
open SharedRepair UniformReadings DynamicCanavotto
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver

/-- Active gaps for a single key, in reading order. Inactive readings add none. -/
def gapsAt (F : Family) (f : Filing Nat) (s : Side) (a : Nat) :=
  F.worlds.flatMap fun w => (rows [F.record w a] f s).tail

def StableGaps (F : Family) (f : Filing Nat) (s : Side) :=
  ∀ a ∈ F.keys, ∀ E ∈ gapsAt F f s a, ∀ H ∈ gapsAt F f s a, E = H

theorem representative_iff {F f s a E} (stable : StableGaps F f s) (key : a ∈ F.keys) :
    (gapsAt F f s a).head? = some E ↔ E ∈ gapsAt F f s a := by
  cases eq : gapsAt F f s a with
  | nil => simp
  | cons first rest =>
    simp only [List.head?_cons,Option.some.injEq]
    constructor
    · rintro rfl; exact List.mem_cons_self
    · intro h; exact stable a key first (eq ▸ List.mem_cons_self) E (eq ▸ h)

theorem stable_missed {F f r a} (hm : MatchesFiling f r) (stable : StableGaps F f r.outcome)
    (key : a ∈ F.keys) :
    a ∈ missedKeys F r ↔ ∃ E, (gapsAt F f r.outcome a).head? = some E ∧
      ¬ ∃ i ∈ E, i ∈ r.ratio.map Factor.id := by
  constructor
  · intro missed
    obtain ⟨_,w,hw,conf⟩ := mem_missed.mp missed
    have failure := (conflict_iff_missed_row hm _).mp conf
    have existsMiss : ∃ E ∈ (rows [F.record w a] f r.outcome).tail,
        ¬ ∃ i ∈ E, i ∈ r.ratio.map Factor.id := by
      by_cases ex : ∃ E ∈ (rows [F.record w a] f r.outcome).tail,
          ¬ ∃ i ∈ E, i ∈ r.ratio.map Factor.id
      · exact ex
      · exact False.elim (failure (fun E he => by
          by_cases ok : ∃ i ∈ E, i ∈ r.ratio.map Factor.id
          · exact ok
          · exact False.elim (ex ⟨E,he,ok⟩)))
    obtain ⟨E,he,no⟩ := existsMiss
    exact ⟨E,(representative_iff stable key).mpr (List.mem_flatMap.mpr ⟨w,hw,he⟩),no⟩
  · rintro ⟨E,rep,no⟩
    obtain ⟨w,hw,he⟩ := List.mem_flatMap.mp ((representative_iff stable key).mp rep)
    exact mem_missed.mpr ⟨key,w,hw,(conflict_iff_missed_row hm _).mpr (fun hit => no (hit E he))⟩

theorem undeletable_empty {F f s a} (key : a ∈ F.keys) (stable : StableGaps F f s)
    (empty : (gapsAt F f s a).head? = some []) (fixed : ¬ Eligible F s [a]) (k m) :
    ¬ SharedRepairable F f s k m := by
  intro repair
  obtain ⟨r,rfl,hm,_,elig,_⟩ := (budget_iff ..).mp repair
  have ha := (stable_missed hm stable key).mpr ⟨[],empty,by simp⟩
  exact fixed (fun b hb => List.mem_singleton.mp hb ▸ elig a ha)


/-- A missing label denotes an ID inactive in every reading. -/
def SingletonLabels (F : Family) (f : Filing Nat) (s : Side) (lab : Nat → Option Nat) :=
  ∀ a ∈ F.keys, (gapsAt F f s a).head? = (lab a).map (fun x => [x])

def singletonMiss (lab : Nat → Option Nat) (T : List Nat) (a : Nat) : Bool :=
  (lab a).any (fun x => decide (x ∉ T))

theorem singleton_missed_keys {F f r lab} (hm : MatchesFiling f r)
    (stable : StableGaps F f r.outcome) (labels : SingletonLabels F f r.outcome lab) :
    missedKeys F r = F.keys.filter (singletonMiss lab (r.ratio.map Factor.id)) := by
  apply List.filter_congr
  intro a key
  apply Bool.eq_iff_iff.mpr
  have eqv := stable_missed (a := a) hm stable key
  rw [labels a key] at eqv
  change F.worlds.any _ = true ↔ _
  have bridge : F.worlds.any (fun w => decide (PairwiseConflict r (F.record w a))) = true ↔ a ∈ missedKeys F r := by
    simp only [missedKeys,List.mem_filter,and_iff_right key]
  rw [bridge]
  cases h : lab a <;> simp [h,singletonMiss] at eqv ⊢ <;> exact eqv

private theorem cons_gain (x : Nat) (T L : List Nat) (fresh : x ∉ T) :
    L.countP (fun i => decide (i ∈ x :: T)) =
      L.count x + L.countP (fun i => decide (i ∈ T)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.countP_cons,List.count_cons,List.countP_cons,ih]
    by_cases e : a = x
    · subst a
      have eq : (x == x) = true := beq_iff_eq.mpr rfl
      simp only [decide_eq_true List.mem_cons_self,eq,ite_true,decide_eq_false fresh,
        Bool.false_eq_true,ite_false,Nat.add_zero,Nat.add_assoc,Nat.add_comm 1]
    · have ne : (a == x) = false := Bool.eq_false_iff.mpr (fun h ↦ e (beq_iff_eq.mp h))
      have same : a ∈ x :: T ↔ a ∈ T := by rw [List.mem_cons,or_iff_right e]
      simp only [ne,Bool.false_eq_true,ite_false,Nat.add_zero,same,Nat.add_assoc]

theorem distinct_coverage (T L : List Nat) (nd : T.Nodup) :
    L.countP (fun i => decide (i ∈ T)) = (T.map L.count).sum := by
  induction T with
  | nil =>
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.countP_cons_of_neg (by simp)]
      exact ih
  | cons x T ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [cons_gain _ _ _ fresh,ih tail]
    rfl

private theorem label_complement (K : List Nat) (lab : Nat → Option Nat) (T : List Nat) :
    (K.filter (singletonMiss lab T)).length +
      (K.filterMap lab).countP (fun x => decide (x ∈ T)) = (K.filterMap lab).length := by
  induction K with
  | nil => rfl
  | cons a K ih =>
    cases e : lab a with
    | none => simpa [singletonMiss,e,List.filter_cons] using ih
    | some x =>
      by_cases h : x ∈ T <;> simp_all [singletonMiss,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Distinct selected factor IDs save precisely their multiplicities among the
active keys. Legal feasibility additionally requires every undeletable key hit. -/
theorem singleton_cost {F f r lab} (hm : MatchesFiling f r)
    (stable : StableGaps F f r.outcome) (labels : SingletonLabels F f r.outcome lab)
    (T : List Nat) (nd : T.Nodup) (same : ∀ x, x ∈ T ↔ x ∈ r.ratio.map Factor.id) :
    (missedKeys F r).length + (T.map (F.keys.filterMap lab).count).sum =
      (F.keys.filterMap lab).length := by
  have changeT : F.keys.filter (singletonMiss lab T) =
      F.keys.filter (singletonMiss lab (r.ratio.map Factor.id)) := by
    apply List.filter_congr
    intro a _
    cases e : lab a <;> simp [singletonMiss,e,same]
  rw [singleton_missed_keys hm stable labels,← changeT,← distinct_coverage T _ nd]
  exact label_complement _ _ _

theorem mandatory_iff {F f r} (hm : MatchesFiling f r) (stable : StableGaps F f r.outcome) :
    Eligible F r.outcome (missedKeys F r) ↔
      ∀ a ∈ F.keys, ¬ Eligible F r.outcome [a] → ∀ E,
        (gapsAt F f r.outcome a).head? = some E → ∃ i ∈ E, i ∈ r.ratio.map Factor.id := by
  constructor
  · intro elig a ha fixed E rep
    by_cases h : ∃ i ∈ E, i ∈ r.ratio.map Factor.id
    · exact h
    · have miss := (stable_missed hm stable ha).mpr ⟨E,rep,h⟩
      exact False.elim (fixed (fun b hb => List.mem_singleton.mp hb ▸ elig a miss))
  · intro keep a miss
    have key := (mem_missed.mp miss).1
    by_cases elig : ∀ w ∈ F.worlds, (F.record w a).outcome = r.outcome.flip
    · exact ⟨key,elig⟩
    · obtain ⟨E,rep,no⟩ := (stable_missed hm stable key).mp miss
      exact False.elim (no (keep a key (fun e => elig ((e a List.mem_cons_self).2)) E rep))

/-- Among sublists of at most k weights sorted by decreasing multiplicity, the
sum of the first k dominates every alternative, including ties and short pools. -/
theorem ranked_prefix {A B : List Nat} (sub : A.Sublist B) (sorted : B.Pairwise (· ≥ ·))
    (k : Nat) (cap : A.length ≤ k) : A.sum ≤ (B.take k).sum := by
  induction B generalizing A k with
  | nil =>
    cases sub
    simp
  | cons x B ih =>
    obtain ⟨greatest,tail⟩ := List.pairwise_cons.mp sorted
    cases k with
    | zero =>
      obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero cap)
      exact Nat.le_refl 0
    | succ k =>
      cases sub with
      | cons _ sub =>
        cases A with
        | nil => exact Nat.zero_le _
        | cons y ys =>
          have lower : y ≤ x := greatest _ (sub.subset List.mem_cons_self)
          have rest := (List.Sublist.cons y (List.Sublist.refl ys)).trans sub
          exact Nat.add_le_add lower (ih rest tail k (Nat.le_of_succ_le_succ cap))
      | cons_cons _ sub =>
        exact Nat.add_le_add_left (ih sub tail k (Nat.le_of_succ_le_succ cap)) _

/-- Rank the distinct filing factors by their active occurrence multiplicities. -/
def topFactors (pool labels : List Nat) (k : Nat) :=
  (pool.mergeSort (fun i j ↦ decide (labels.count j ≤ labels.count i))).take k

/-- The competitor may repeat citations. Its coverage is compared on the active labels.
For eligible-only edits, mandatory singleton factors are fixed first by mandatory_iff. -/
theorem topFactors_optimal {pool labels T : List Nat} (nd : pool.Nodup)
    (inside : labels ⊆ pool) {k : Nat} (cap : T.length ≤ k) :
    labels.countP (fun i ↦ decide (i ∈ T)) ≤
      labels.countP (fun i ↦ decide (i ∈ topFactors pool labels k)) := by
  let cmp := fun i j ↦ decide (labels.count j ≤ labels.count i)
  let ranked := pool.mergeSort cmp
  have perm := List.mergeSort_perm pool cmp
  have unique : ranked.Nodup := perm.symm.nodup nd
  let chosen := ranked.filter (fun i ↦ T.contains i)
  have sub : chosen.Sublist ranked := List.filter_sublist
  have distinct := sub.nodup unique
  have bound := FiniteCapacity.length_bound distinct (b := T)
    (fun _ hi ↦ List.contains_iff_mem.mp (List.mem_filter.mp hi).2)
  have sort : ranked.Pairwise (fun i j ↦ labels.count i ≥ labels.count j) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (by intro i j l h g; exact decide_eq_true (Nat.le_trans (of_decide_eq_true g) (of_decide_eq_true h)))
      (by intro i j; simpa [cmp] using Nat.le_total (labels.count j) (labels.count i)) pool
    simpa [ranked,cmp] using h
  have equal := List.countP_congr (l := labels) (p := fun i ↦ decide (i ∈ T))
    (q := fun i ↦ decide (i ∈ chosen)) (by
      intro i hi
      have hr : i ∈ ranked := perm.mem_iff.mpr (inside hi)
      simp [chosen,hr])
  change _ ≤ labels.countP (fun i ↦ decide (i ∈ ranked.take k))
  rw [equal,distinct_coverage chosen labels distinct,
    distinct_coverage _ labels ((List.take_sublist k ranked).nodup unique)]
  have sum := ranked_prefix (sub.map labels.count) (List.pairwise_map.mpr sort)
    k (by simpa using Nat.le_trans bound cap)
  simpa only [topFactors,List.map_take] using sum

/-- Extensional equality of historical facts on the requested side, including inactive readings. -/
def SharedProFacts (F : Family) (s : Side) :=
  ∀ a ∈ F.keys, ∀ v ∈ F.worlds, ∀ w ∈ F.worlds, ∀ i : Nat,
    (⟨i,s⟩ : Factor Nat) ∈ (F.record v a).facts ↔ ⟨i,s⟩ ∈ (F.record w a).facts

private theorem active_gap {c : Case Nat} {f s E} (he : E ∈ (rows [c] f s).tail) :
    E = (sideIds f s).filter (fun i ↦ decide ((⟨i,s⟩ : Factor Nat) ∉ c.facts)) := by
  obtain ⟨c',hc,rfl⟩ := List.mem_map.mp he
  obtain rfl := List.mem_singleton.mp (List.mem_filter.mp hc).1
  rfl

theorem shared_gap {F f s} (shared : SharedProFacts F s) : StableGaps F f s := by
  intro a ha E he H hh
  obtain ⟨v,hv,entry⟩ := List.mem_flatMap.mp he
  obtain ⟨w,hw,other⟩ := List.mem_flatMap.mp hh
  rw [active_gap entry,active_gap other]
  apply List.filter_congr
  intro i _
  simp only [shared a ha v hv w hw i]

private def fullReading (F : Family) : ReadingFamily Nat where
  readings := F.worlds
  nonempty := F.inhabited
  docket w := F.keys.map (F.record w)
  consistent := F.consistent

private theorem full_to_zero {F : Family} {f s b} (T : List Nat) (cap : T.length ≤ b)
    (cover : Hits T (jointRows (fullReading F) f s)) : SharedRepairable F f s b 0 := by
  obtain ⟨r,side,ok⟩ := (uniform_side_reply_iff_hitting_set _ _ _ _).mpr ⟨T,cap,cover⟩
  refine ⟨r,[],side,fun _ h ↦ False.elim (List.not_mem_nil h),.nil,Nat.le_refl _,?_⟩
  intro w hw
  have clear : F.keys.filter (fun a ↦ decide (a ∉ ([] : List Nat))) = F.keys :=
    List.filter_eq_self.mpr (by simp)
  simpa only [retained,clear,fullReading] using ok w hw

/-- One head per reinstated aligned key suffices, independently of the number of readings. -/
theorem shared_restore {F f s k m} (shared : SharedProFacts F s)
    (edited : SharedRepairable F f s k m) (finite : ∃ b, SharedRepairable F f s b 0) :
    SharedRepairable F f s (k+m) 0 := by
  have good := (Restoration.restoration_iff edited).mp finite
  obtain ⟨r,D,rfl,elig,_,cost,legal⟩ := edited
  let T := r.ratio.map Factor.id
  let U := D.filterMap (fun a ↦ (gapsAt F f r.outcome a).head?.bind List.head?)
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ F.inhabited
  have old w (hw : w ∈ F.worlds) :=
    ((legal_ratio_iff_hits (retained_consistent hw) (legal w hw).1.1).mp (legal w hw)).2
  apply full_to_zero (T ++ U)
  · rw [List.length_append,List.length_map]
    exact Nat.add_le_add (legal v hv).2 (Nat.le_trans (List.length_filterMap_le ..) cost)
  · intro E he
    obtain ⟨w,hw,row⟩ := List.mem_flatMap.mp he
    apply (Restoration.augment_iff (fun a ha ↦ (elig a ha).1) old U).mpr _ w hw E row
    intro H hH
    obtain ⟨src,_⟩ := List.mem_filter.mp hH
    obtain ⟨u,hu,ha⟩ := List.mem_flatMap.mp src
    obtain ⟨a,hd,entry⟩ := List.mem_flatMap.mp ha
    have hk := (elig a hd).1
    have rep := (representative_iff (shared_gap shared) hk).mpr
      (List.mem_flatMap.mpr ⟨u,hu,entry⟩)
    cases H with
    | nil => exact False.elim (good u hu a hk entry)
    | cons x xs => exact ⟨x,List.mem_cons_self,List.mem_filterMap.mpr ⟨a,hd,by simp [rep]⟩⟩

theorem one_delete_at_one {F f s} (shared : SharedProFacts F s)
    (edited : SharedRepairable F f s 1 1) (finite : ∃ b, SharedRepairable F f s b 0) :
    SharedRepairable F f s 2 0 := shared_restore shared edited finite

/-- States may themselves be information sets. An action is playable only with a successor. -/
structure ReachGame (State Act : Type) where
  actions : List Act
  goal : State → Prop
  step : State → Act → State → Prop

def ReachGame.Wins (G : ReachGame State Act) : Nat → State → Prop
  | 0, x => G.goal x
  | n+1, x => G.goal x ∨ ∃ a ∈ G.actions, (∃ y, G.step x a y) ∧
      ∀ y, G.step x a y → G.Wins n y

private theorem more_time (G : ReachGame State Act) {x m n} (le : m ≤ n)
    (win : G.Wins m x) : G.Wins n x := by
  induction m generalizing x n with
  | zero => cases n with
    | zero => exact win
    | succ => exact .inl win
  | succ m ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ le)
    | succ n =>
      rcases win with done | ⟨a,ha,play,next⟩
      · exact .inl done
      · exact .inr ⟨a,ha,play,fun y hy ↦ ih (Nat.le_of_succ_le_succ le) (next y hy)⟩

/-- A replayable self-loop can consume a turn but cannot improve a worst-case deadline.
Every other action strictly lowers the remaining rank in every possible branch. -/
theorem stutter_contraction (G : ReachGame State Act) (rank : State → Nat)
    (replay : ∀ x, ∀ a ∈ G.actions, G.step x a x ∨ ∀ y, G.step x a y → rank y < rank x)
    {x n} (win : G.Wins n x) : G.Wins (rank x) x := by
  induction n generalizing x with
  | zero => exact more_time G (Nat.zero_le _) (show G.Wins 0 x from win)
  | succ n ih =>
    rcases win with done | ⟨a,ha,play,next⟩
    · exact more_time G (Nat.zero_le _) (show G.Wins 0 x from done)
    rcases replay x a ha with self | progress
    · exact ih (next x self)
    · cases h : rank x with
      | zero =>
        obtain ⟨y,hy⟩ := play
        exact False.elim (Nat.not_lt_zero _ (h ▸ progress y hy))
      | succ t =>
        exact .inr ⟨a,ha,play,fun y hy ↦ more_time G
          (Nat.le_of_lt_succ (by simpa only [h] using progress y hy)) (ih (next y hy))⟩

private def repeatedFiling : Filing Nat :=
  ⟨String.ofList [],[⟨0,.defendant⟩,⟨1,.plaintiff⟩]⟩

private def blockReply : Case Nat :=
  ⟨repeatedFiling.id,repeatedFiling.scenario,[⟨0,.defendant⟩],.defendant,
    by decide,by decide,by decide⟩

/-- The very same admissible filing and legal response can be played twice.
Counting historical occurrences then distinguishes the two successor dockets. -/
theorem occurrence_refiling :
    AdmissibleFiling repeatedFiling ∧ LegalReplyBounded 1 [] repeatedFiling blockReply ∧
    LegalReplyBounded 1 [blockReply] repeatedFiling blockReply ∧
    DeadlockEscapeFPT.Repairable [blockReply] repeatedFiling .plaintiff 1 1 ∧
    ¬ DeadlockEscapeFPT.Repairable [blockReply,blockReply] repeatedFiling .plaintiff 1 1 := by
  have once : LegalReplyBounded 1 [] repeatedFiling blockReply :=
    BoundedSearch.replies_exact.mp (by decide)
  have twice : LegalReplyBounded 1 [blockReply] repeatedFiling blockReply :=
    BoundedSearch.replies_exact.mp (by decide)
  refine ⟨(fun s ↦ by cases s <;> decide),once,twice,?_,?_⟩
  · exact (DeadlockEscapeFPT.repairable_iff_missed once.1.2).mpr
      ⟨[1],by decide,⟨1,by decide,by decide⟩,by decide⟩
  · intro h
    obtain ⟨T,_,_,cost⟩ := (DeadlockEscapeFPT.repairable_iff_missed twice.1.2).mp h
    change 2 ≤ 1 at cost
    contradiction

/-- A pair of public observations with pointwise equivalent surviving beliefs and
post-append menus and target bits supports the same finite-horizon strategies. -/
theorem post_probe_equivalent {ι : Type} {k P q s h} {A B : ι → Prop} {D E : ι → CaseBase Nat}
    {f g : Filing Nat} {r t : Case Nat}
    (live : ∀ i, EpistemicGames.After k A D f r i ↔ EpistemicGames.After k B E g t i)
    (profile : ∀ i, EpistemicGames.After k A D f r i →
      CapturePolicy.SameProfile k P q s (r :: D i) (t :: E i)) :
    EpistemicGames.UniformWinsWithin k h (EpistemicGames.After k A D f r)
      (fun i ↦ r :: D i) P q s ↔
    EpistemicGames.UniformWinsWithin k h (EpistemicGames.After k B E g t)
      (fun i ↦ t :: E i) P q s := CapturePolicy.profile_game_iff live profile

namespace Realization
private abbrev tagged (s : Side) (i : Nat) : Factor Nat := ⟨i,s⟩

def filing (U : List Nat) (s : Side) : Filing Nat :=
  ⟨String.ofList [], tagged s.flip 0 :: U.map (tagged s)⟩

private theorem flip_ne (s : Side) : s.flip ≠ s := by cases s <;> decide

private theorem projection (U : List Nat) (s : Side) :
    sideIds (filing U s) s = U := by
  have aux (V : List Nat) : (Scenario.forSide (V.map (tagged s)) s).map Factor.id = V := by
    induction V with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,Scenario.forSide,List.filter_cons]
      simp only [BEq.refl,ite_true,List.map_cons]
      exact congrArg (x::·) ih
  unfold sideIds filing Scenario.forSide
  simp only [List.filter_cons]
  split
  · rename_i contra; exact False.elim ((flip_ne s) (beq_iff_eq.mp contra))
  · exact aux _

private theorem fresh {x : Nat} {U : List Nat} (hx : x ∈ U) : x < U.sum + 1 := by
  induction U with
  | nil => cases hx
  | cons a L ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | tail
    · exact Nat.lt_succ_of_le (Nat.le_add_right ..)
    · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ (ih tail)) (Nat.le_add_left ..))

def history (U : List Nat) (s : Side) (opt : Option (List Nat)) : Case Nat :=
  let marker := tagged s.flip (if opt.isSome then 0 else 1)
  let E := opt.getD []
  { name := String.ofList [], outcome := s.flip, ratio := [marker]
    facts := marker :: tagged s (U.sum+1) :: (U.filter (fun i ↦ i ∉ E)).map (tagged s)
    ratio_nonempty := by intro h; cases h
    ratio_in_facts := fun _ h ↦ List.mem_singleton.mp h ▸ List.mem_cons_self
    ratio_polarity := fun _ h ↦ List.mem_singleton.mp h ▸ rfl }

private theorem clean {B : CaseBase Nat} {s} (same : ∀ c ∈ B, c.outcome = s) : Consistent B := by
  intro h
  obtain ⟨a,ha,b,hb,conf⟩ := (inconsistent_iff_pairwise_conflict _).mp h
  exact flip_ne s (((same a ha).symm.trans (conf.1.trans (congrArg Side.flip (same b hb)))).symm)

private theorem historical_built (U : List Nat) (s : Side) (V : List (Option (List Nat))) :
    Built s.flip (V.map (history U s)) := by
  induction V with
  | nil => exact .empty
  | cons E V ih =>
    let c := history U s E
    let f : Filing Nat := ⟨c.name,c.facts⟩
    have good : Consistent ((E::V).map (history U s)) := clean (s := s.flip) (by
      intro c hc; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc; rfl)
    refine .step (f := f) ih ?_ ⟨⟨⟨rfl,rfl⟩,good⟩,Nat.le_refl 1⟩ rfl
    intro t e
    have h : ∃ a ∈ f.scenario, a.side = t := by
      cases s <;> cases t <;> first
        | exact ⟨_,List.mem_cons_self,rfl⟩
        | exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩
    obtain ⟨a,ha,hs⟩ := h
    have mem : a ∈ f.scenario.forSide t := List.mem_filter.mpr ⟨ha,beq_iff_eq.mpr hs⟩
    rw [e] at mem
    exact List.not_mem_nil mem

private theorem entry (U : List Nat) (s : Side) (opt : Option (List Nat)) :
    (rows [history U s opt] (filing U s) s).tail =
      opt.toList.map (fun E ↦ U.filter (fun i ↦ E.contains i)) := by
  let c := history U s opt
  have opp : s = c.outcome.flip := (Side.flip_flip s).symm
  change (([c].filter (fun b ↦ decide (s = b.outcome.flip ∧ SubFactors b.ratio (filing U s).scenario))).map
    (fun b ↦ (sideIds (filing U s) s).filter (fun i ↦ decide (tagged s i ∉ b.facts)))) = _
  rw [projection]
  cases opt with
  | none =>
    have off : ¬ SubFactors c.ratio (filing U s).scenario := by
      intro incl
      have h := incl _ List.mem_cons_self
      change tagged s.flip 1 ∈ tagged s.flip 0 :: U.map (tagged s) at h
      rcases List.mem_cons.mp h with eq | rest
      · cases eq
      · obtain ⟨j,_,eq⟩ := List.mem_map.mp rest; exact flip_ne s (congrArg Factor.side eq).symm
    have no : ¬ (s = c.outcome.flip ∧ SubFactors c.ratio (filing U s).scenario) := fun h ↦ off h.2
    simp [no]
  | some E =>
    have on : SubFactors c.ratio (filing U s).scenario := fun _ h ↦
      List.mem_singleton.mp h ▸ List.mem_cons_self
    have yes : s = c.outcome.flip ∧ SubFactors c.ratio (filing U s).scenario := ⟨opp,on⟩
    rw [List.filter_cons_of_pos (by exact decide_eq_true yes)]
    simp only [List.filter_nil,List.map_cons,List.map_nil,Option.toList_some,List.cons.injEq,and_true]
    apply List.filter_congr
    intro i hi
    have eqv : tagged s i ∈ c.facts ↔ i ∉ E := by
      change tagged s i ∈ tagged s.flip 0 :: tagged s (U.sum+1) :: (U.filter _).map (tagged s) ↔ _
      constructor
      · intro mem
        rcases List.mem_cons.mp mem with eq | rest
        · exact False.elim (flip_ne s (congrArg Factor.side eq).symm)
        rcases List.mem_cons.mp rest with eq | tail
        · exact False.elim ((Nat.ne_of_lt (fresh hi)) (congrArg Factor.id eq))
        obtain ⟨j,hj,eq⟩ := List.mem_map.mp tail
        obtain rfl : j = i := congrArg Factor.id eq
        exact of_decide_eq_true (List.mem_filter.mp hj).2
      · intro ne
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨i,List.mem_filter.mpr ⟨hi,decide_eq_true ne⟩,rfl⟩))
    apply Bool.eq_iff_iff.mpr
    simp [eqv]

def realize (worlds keys U : List Nat) (hw : worlds ≠ []) (hk : keys.Nodup) (s : Side)
    (input : Nat → Nat → Option (List Nat)) : Family where
  worlds := worlds
  inhabited := hw
  keys := keys
  distinct := hk
  record w a := history U s (input w a)
  consistent w live := by
    let union := worlds.flatMap fun u ↦ keys.map (fun a ↦ history U s (input u a))
    have same (c : Case Nat) (hc : c ∈ union) : c.outcome = s.flip := by
      obtain ⟨_,_,member⟩ := List.mem_flatMap.mp hc
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
      rfl
    exact clean (s := s.flip) fun c hc ↦ same c (List.mem_flatMap.mpr ⟨w,live,hc⟩)

/-- A group is an optional subset of the explicitly ordered universe. Lists representing that
subset are normalized to universe order, preserving exactly their membership inside the universe. -/
theorem aligned_universality (worlds keys U : List Nat) (hw : worlds ≠ []) (hk : keys.Nodup)
    (nonempty : U ≠ []) (s : Side) (input : Nat → Nat → Option (List Nat)) :
    let F := realize worlds keys U hw hk s input
    AdmissibleFiling (filing U s) ∧
      (∀ w, Built s.flip (F.keys.map (F.record w))) ∧
      Consistent (F.worlds.flatMap (fun w ↦ F.keys.map (F.record w))) ∧
      (∀ w a, (rows [F.record w a] (filing U s) s).tail =
        (input w a).toList.map (fun E ↦ U.filter (fun i ↦ E.contains i))) := by
  intro F
  refine ⟨?_,?_,?_,fun w a ↦ entry U s (input w a)⟩
  · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
    intro t e
    have h : ∃ a ∈ (filing U s).scenario, a.side = t := by
      cases s <;> cases t <;> first
        | exact ⟨_,List.mem_cons_self,rfl⟩
        | exact ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem hx),rfl⟩
    obtain ⟨a,ha,hs⟩ := h
    have mem : a ∈ (filing U s).scenario.forSide t := List.mem_filter.mpr ⟨ha,beq_iff_eq.mpr hs⟩
    rw [e] at mem
    exact List.not_mem_nil mem
  · intro w
    simpa only [F,realize,List.map_map,Function.comp_def] using historical_built U s (keys.map (input w))
  · apply clean (s := s.flip)
    intro c hc
    obtain ⟨w,_,hw⟩ := List.mem_flatMap.mp hc
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
    rfl
end Realization
end PrecedentLean.StructuralDichotomies

namespace PrecedentLean.StructuralDichotomies.Append
open SharedRepair DynamicCanavotto ReplyObligations PrecedentGames BoundedWidthGames VerifiedSolver UniformReadings
/-- Consistency at each updated docket is the precondition for a legal history append. -/
def extend (F : ReadingFamily Nat) (c : Nat → Case Nat)
    (ok : ∀ w ∈ F.readings, Consistent (c w :: F.docket w)) : ReadingFamily Nat :=
  ⟨F.readings,F.nonempty,fun w ↦ c w :: F.docket w,ok⟩

def width (F : ReadingFamily Nat) (f : Filing Nat) (s : Side) (k : Nat) :=
  ∃ r : Case Nat, r.outcome = s ∧ ∀ w ∈ F.readings, LegalReplyBounded k (F.docket w) f r

def added (F : ReadingFamily Nat) (c : Nat → Case Nat) (f : Filing Nat) (s : Side) :=
  F.readings.flatMap (fun w ↦ (rows [c w] f s).tail)

private theorem split_rows (r : Case Nat) (G : CaseBase Nat) (f s E) :
    E ∈ rows (r :: G) f s ↔ E ∈ rows G f s ∨ E ∈ (rows [r] f s).tail := by
  unfold rows
  simp only [List.filter_cons]
  split <;> simp [or_comm,or_left_comm]

theorem extend_iff (F : ReadingFamily Nat) (c : Nat → Case Nat) (ok f s k) :
    width (extend F c ok) f s k ↔ ∃ T : List Nat, T.length ≤ k ∧
      Hits T (jointRows F f s) ∧ Hits T (added F c f s) := by
  apply (uniform_side_reply_iff_hitting_set (extend F c ok) f s k).trans
  have eqv E : E ∈ jointRows (extend F c ok) f s ↔ E ∈ jointRows F f s ∨ E ∈ added F c f s := by
    simp only [jointRows,added,extend,List.mem_flatMap,split_rows]
    constructor
    · rintro ⟨w,hw,h|h⟩
      · exact .inl ⟨w,hw,h⟩
      · exact .inr ⟨w,hw,h⟩
    · rintro (⟨w,hw,h⟩|⟨w,hw,h⟩)
      · exact ⟨w,hw,.inl h⟩
      · exact ⟨w,hw,.inr h⟩
  constructor
  · rintro ⟨T,len,h⟩
    exact ⟨T,len,fun E he ↦ h E ((eqv E).mpr (.inl he)),fun E he ↦ h E ((eqv E).mpr (.inr he))⟩
  · rintro ⟨T,len,h,j⟩
    exact ⟨T,len,fun E he ↦ ((eqv E).mp he).elim (h E) (j E)⟩

private theorem extension_lower {F c ok f s k} (h : width (extend F c ok) f s k) : width F f s k := by
  obtain ⟨T,len,old,_⟩ := (extend_iff ..).mp h
  exact (uniform_side_reply_iff_hitting_set ..).mpr ⟨T,len,old⟩

private theorem mono {F f s k b} (h : width F f s k) (le : k ≤ b) : width F f s b := by
  obtain ⟨r,side,legal⟩ := h
  exact ⟨r,side,fun w hw ↦ ⟨(legal w hw).1,Nat.le_trans (legal w hw).2 le⟩⟩

private theorem added_count (F c f s) : (added F c f s).length ≤ F.readings.length := by
  have aux (ws : List Nat) : (ws.flatMap (fun w ↦ (rows [c w] f s).tail)).length ≤ ws.length := by
    induction ws with
    | nil => exact Nat.le_refl _
    | cons w ws ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have one : ((rows [c w] f s).tail).length ≤ 1 := by
        change (([c w].filter _).map _).length ≤ 1
        rw [List.length_map]; exact List.length_filter_le ..
      rw [Nat.add_comm]
      exact Nat.add_le_add ih one
  exact aux _

private theorem pick_heads (L : List (List Nat)) (clean : [] ∉ L) :
    Hits (L.filterMap List.head?) L := by
  intro E he
  cases E with
  | nil => exact False.elim (clean he)
  | cons x xs => exact ⟨x,List.mem_cons_self,List.mem_filterMap.mpr ⟨_,he,rfl⟩⟩

theorem contested_bounds {F c ok f s t} (minimum : ∀ b, width F f s b ↔ t ≤ b) :
    (∀ b, width (extend F c ok) f s b → t ≤ b) ∧
    ((∀ b, ¬ width (extend F c ok) f s b) ↔ [] ∈ added F c f s) ∧
    ([] ∉ added F c f s → width (extend F c ok) f s (t+F.readings.length)) := by
  have base := (uniform_side_reply_iff_hitting_set F f s t).mp ((minimum t).mpr (Nat.le_refl _))
  have upper (clean : [] ∉ added F c f s) : width (extend F c ok) f s (t+F.readings.length) := by
    obtain ⟨T,len,old⟩ := base
    let U := (added F c f s).filterMap List.head?
    have gain := pick_heads _ clean
    apply (extend_iff ..).mpr
    refine ⟨T++U,?_,?_,?_⟩
    · rw [List.length_append]
      exact Nat.add_le_add len (Nat.le_trans (List.length_filterMap_le ..) (added_count ..))
    · intro E he; obtain ⟨x,hx,ht⟩ := old E he; exact ⟨x,hx,List.mem_append_left _ ht⟩
    · intro E he; obtain ⟨x,hx,ht⟩ := gain E he; exact ⟨x,hx,List.mem_append_right _ ht⟩
  refine ⟨fun b h ↦ (minimum b).mp (extension_lower h),⟨?_,?_⟩,upper⟩
  · intro fail; by_cases h : [] ∈ added F c f s
    · exact h
    · exact False.elim (fail _ (upper h))
  · intro empty b h; obtain ⟨_,_,_,hits⟩ := (extend_iff ..).mp h
    obtain ⟨_,bad,_⟩ := hits _ empty; cases bad

def Stable (F : ReadingFamily Nat) (c : Nat → Case Nat) (f : Filing Nat) (s : Side) :=
  ∀ E ∈ added F c f s, ∀ K ∈ added F c f s, E = K

theorem stable_of_shared {F c f s}
    (shared : ∀ v ∈ F.readings, ∀ w ∈ F.readings, ∀ i : Nat,
      (⟨i,s⟩ : Factor Nat) ∈ (c v).facts ↔ ⟨i,s⟩ ∈ (c w).facts) : Stable F c f s := by
  have shape {r : Case Nat} {E} (h : E ∈ (rows [r] f s).tail) :
      E = (sideIds f s).filter (fun i ↦ decide ((⟨i,s⟩ : Factor Nat) ∉ r.facts)) := by
    obtain ⟨r',hr,rfl⟩ := List.mem_map.mp h
    obtain rfl := List.mem_singleton.mp (List.mem_filter.mp hr).1; rfl
  intro E he K hk
  obtain ⟨v,hv,a⟩ := List.mem_flatMap.mp he
  obtain ⟨w,hw,b⟩ := List.mem_flatMap.mp hk
  rw [shape a,shape b]
  apply List.filter_congr
  intro i _
  simp only [shared v hv w hw i]

theorem stable_one {F c f s w} (one : F.readings = [w]) : Stable F c f s :=
  stable_of_shared (fun v hv u hu _ ↦ by rw [one] at hv hu; obtain rfl := List.mem_singleton.mp hv;
                                         obtain rfl := List.mem_singleton.mp hu; rfl)

def optimumHits (F : ReadingFamily Nat) (c : Nat → Case Nat) (f : Filing Nat) (s : Side) (t : Nat) :=
  ∃ T : List Nat, T.length ≤ t ∧ Hits T (jointRows F f s) ∧ Hits T (added F c f s)

/-- If every appended occurrence is inactive, every old optimum meets the empty list of constraints. -/
theorem stable_trichotomy {F c ok f s t} (stable : Stable F c f s)
    (minimum : ∀ b, width F f s b ↔ t ≤ b) :
    ((∀ b, width (extend F c ok) f s b ↔ t ≤ b) ↔ optimumHits F c f s t) ∧
    ((∀ b, width (extend F c ok) f s b ↔ t+1 ≤ b) ↔
       [] ∉ added F c f s ∧ ¬ optimumHits F c f s t) ∧
    ((∀ b, ¬ width (extend F c ok) f s b) ↔ [] ∈ added F c f s) := by
  have ⟨lower,inf,_⟩ := contested_bounds (c := c) (ok := ok) minimum
  have exactHit := extend_iff F c ok f s t
  have upper (clean : [] ∉ added F c f s) : width (extend F c ok) f s (t+1) := by
    obtain ⟨T,len,old⟩ := (uniform_side_reply_iff_hitting_set F f s t).mp ((minimum t).mpr (Nat.le_refl _))
    cases eq : added F c f s with
    | nil =>
      exact (extend_iff ..).mpr ⟨T,Nat.le_trans len (Nat.le_succ _),old,fun _ he ↦ by rw [eq] at he; cases he⟩
    | cons E es =>
      have mem : E ∈ added F c f s := eq ▸ List.mem_cons_self
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (fun e ↦ clean (e ▸ mem))
      refine (extend_iff ..).mpr ⟨x::T,Nat.succ_le_succ len,?_,?_⟩
      · intro K hk; obtain ⟨y,hy,hit⟩ := old K hk; exact ⟨y,hy,List.mem_cons_of_mem _ hit⟩
      · intro K hk; exact ⟨x,stable E mem K hk ▸ hx,List.mem_cons_self⟩
  refine ⟨⟨fun h ↦ exactHit.mp ((h t).mpr (Nat.le_refl _)),fun h b ↦
    ⟨lower b,fun le ↦ mono (exactHit.mpr h) le⟩⟩,⟨?_,?_⟩,inf⟩
  · intro h
    exact ⟨fun empty ↦ (inf.mpr empty) _ ((h _).mpr (Nat.le_refl _)),
      fun hit ↦ Nat.not_succ_le_self _ ((h t).mp (exactHit.mpr hit))⟩
  · rintro ⟨clean,miss⟩ b
    refine ⟨?_,fun le ↦ mono (upper clean) le⟩
    intro h
    have small := lower b h
    by_cases eq : b = t
    · subst b; exact False.elim (miss (exactHit.mp h))
    · exact Nat.lt_of_le_of_ne small (Ne.symm eq)
end PrecedentLean.StructuralDichotomies.Append
namespace PrecedentLean.StructuralDichotomies.Append
open SharedRepair DynamicCanavotto ReplyObligations PrecedentGames BoundedWidthGames VerifiedSolver UniformReadings
open SharedRepair.Restoration.Sharp
private theorem base_zero (F : Family) (f s k) :
    SharedRepairable F f s k 0 ↔ ∃ r : Case Nat, r.outcome = s ∧
      ∀ w ∈ F.worlds, LegalReplyBounded k (F.keys.map (F.record w)) f r := by
  have same w : retained F w [] = F.keys.map (F.record w) := by
    unfold retained; rw [List.filter_eq_self.mpr (by simp)]
  constructor
  · rintro ⟨r,D,hs,_,_,len,legal⟩
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    exact ⟨r,hs,by simpa only [same] using legal⟩
  · rintro ⟨r,hs,h⟩
    exact ⟨r,[],hs,(fun _ mem ↦ nomatch mem),.nil,Nat.le_refl _,by simpa only [same] using h⟩

/-- The first chronological occurrence is the new contested key. Taking its tail yields t
forced anchors on the same filing, and appending it realizes the upper endpoint t+q. -/
theorem sharp_contested (q t : Nat) (hq : 0<q) (ht : 0<t) :
    ∃ (F : ReadingFamily Nat) (f : Filing Nat) (c : Nat → Case Nat)
      (ok : ∀ w ∈ F.readings, Consistent (c w :: F.docket w)),
      F.readings.length = q ∧ AdmissibleFiling f ∧ (∀ w, (c w).outcome = .defendant) ∧
      (∀ w, Built .defendant (c w :: F.docket w)) ∧
      (∀ b, width F f .plaintiff b ↔ t ≤ b) ∧
      (∀ b, width (extend F c ok) f .plaintiff b ↔ t+q ≤ b) := by
  let H := family q t 1 hq
  let f := UniformDeletion.filing (t+q*1)
  let c := fun w ↦ H.record w 0
  have splitKeys : H.keys = 0 :: List.range' 1 (t*2) := by
    change List.range (1+t*2) = _
    rw [Nat.add_comm]
    rw [List.range_eq_range']
    rw [List.range'_succ]
  have tail (w) : retained H w [0] = (List.range' 1 (t*2)).map (H.record w) := by
    unfold retained
    rw [splitKeys,List.filter_cons_of_neg (by decide)]
    rw [List.filter_eq_self.mpr (by
      intro a ha; have bound := (List.mem_range'_1.mp ha).1
      simp only [decide_eq_true_eq,List.mem_singleton]
      exact Nat.ne_of_gt bound)]
  let F : ReadingFamily Nat := ⟨H.worlds,H.inhabited,fun w ↦ retained H w [0],fun _ hw ↦ retained_consistent hw⟩
  have dockets (w) : c w :: F.docket w = H.keys.map (H.record w) := by
    change c w :: retained H w [0] = _
    rw [tail,splitKeys]; rfl
  have ok (w) (hw : w ∈ F.readings) : Consistent (c w :: F.docket w) := dockets w ▸ H.consistent w hw
  refine ⟨F,f,c,ok,List.length_range,UniformDeletion.filing_admissible _ (Nat.lt_of_lt_of_le ht (Nat.le_add_right ..)),fun _ ↦ rfl,
    fun w ↦ dockets w ▸ chronology q t 1 w hq,?_,?_⟩
  · intro b
    constructor
    · rintro ⟨r,hs,legal⟩
      have edit : SharedRepairable H f .plaintiff b 1 :=
        ⟨r,[0],hs,fun a ha ↦ (List.mem_singleton.mp ha) ▸
          ⟨splitKeys ▸ List.mem_cons_self,fun _ _ ↦ rfl⟩,by decide,Nat.le_refl _,legal⟩
      simpa using (frontier q t 1 b 1 hq ht (Nat.le_refl _)).mp edit
    · intro bound
      let p := fun i : Nat ↦ (⟨i,.plaintiff⟩ : Factor Nat)
      let r : Case Nat := {
        name := f.id, facts := f.scenario, outcome := .plaintiff, ratio := (List.range t).map p
        ratio_nonempty := fun eq ↦ List.not_mem_nil (eq ▸ List.mem_map_of_mem (a := 0) (List.mem_range.mpr ht))
        ratio_in_facts := by
          intro x hx; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,List.mem_range.mpr
            (show j < t+q*1 from Nat.lt_of_lt_of_le (List.mem_range.mp hj) (Nat.le_add_right ..)),rfl⟩)
        ratio_polarity := by intro x hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; rfl }
      have ids : r.ratio.map Factor.id = List.range t := by
        change ((List.range t).map p).map Factor.id = _
        rw [List.map_map]; change (List.range t).map id = _; rw [List.map_id]
      have cap : r.ratio.length ≤ b := by simpa [r] using bound
      have hm : MatchesFiling f r := ⟨rfl,rfl⟩
      refine ⟨r,rfl,(legal_after_iff hm cap [0]).mpr ?_⟩
      intro a ha
      obtain ⟨key,w,hw,conf⟩ := mem_missed.mp ha
      by_cases eq : a = 0
      · exact List.mem_singleton.mpr eq
      · have small : requiredId q t 1 w a < t := by
          have hi := List.mem_range.mp key
          change a < 1 + t*2 at hi
          unfold requiredId
          split
          · exact False.elim (eq (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ‹a < 1›)))
          · apply (Nat.div_lt_iff_lt_mul (by decide : 0<1+1)).mpr
            rw [Nat.add_comm] at hi
            have pos := Nat.pos_of_ne_zero eq
            apply Nat.lt_of_succ_lt_succ
            change a - 1 + 1 < t*2 + 1
            rwa [Nat.sub_add_cancel (show 1 ≤ a from pos)]
        have miss := (Graph.endpoint_conflict hm (show r.outcome = .plaintiff from rfl)).mp conf
        exact False.elim (miss (ids ▸ List.mem_range.mpr small))
  · intro b
    have eqv : width (extend F c ok) f .plaintiff b ↔ SharedRepairable H f .plaintiff b 0 := by
      rw [base_zero]
      change (∃ r, r.outcome = .plaintiff ∧ ∀ w ∈ H.worlds, LegalReplyBounded b (c w :: F.docket w) f r) ↔ _
      simp only [dockets]
    exact eqv.trans (by simpa [f,H] using frontier q t 1 b 0 hq ht (Nat.zero_le _))
end PrecedentLean.StructuralDichotomies.Append

namespace PrecedentLean.StructuralDichotomies.Probe
open PrecedentGames BoundedWidthGames BoundedSearch EpistemicGames CapturePolicy

private abbrev P (n : Nat) : Factor Nat := ⟨n,.plaintiff⟩
private abbrev D (n : Nat) : Factor Nat := ⟨n,.defendant⟩
private def single (x : Factor Nat) (others : Scenario Nat) : Case Nat :=
  ⟨String.ofList [],x::others,[x],x.side,by simp,fun y h => (List.mem_singleton.mp h) ▸ List.mem_cons_self,
    fun y h => (List.mem_singleton.mp h) ▸ rfl⟩

private def worlds := [false,true]
def target : Filing Nat := ⟨String.ofList [],[P 0,D 0,D 1,D 2]⟩
def domino : Filing Nat := ⟨String.ofList [],[P 0,P 1,D 0,D 1,D 3]⟩
def info : Filing Nat := ⟨String.ofList [],[P 0,P 2,P 3,D 4,D 5,D 0,D 1]⟩
def docket (w : Bool) : CaseBase Nat :=
  let y := if w then D 0 else D 1
  [single (P 1) [D 0,D 1],single (P 0) [D 3],single (D 3) [P 1],
   single (P 0) [D 2],single (D 4) [P 0,P 3],single (D 5) [P 0,P 2],
   single (P 2) [D 4,y],single (P 3) [D 5,y]]

private def rule (f : Filing Nat) (x : Factor Nat) (h : x ∈ f.scenario) : Case Nat :=
  ⟨f.id,f.scenario,[x],x.side,by simp,fun _ hy => (List.mem_singleton.mp hy) ▸ h,
    fun _ hy => (List.mem_singleton.mp hy) ▸ rfl⟩

def observed (w : Bool) := if w then rule info (D 1) (by decide) else rule info (D 0) (by decide)
def progress := rule domino (P 0) (by decide)

theorem consistent_union : Consistent (docket false ++ docket true) := by
  rw [Consistent,inconsistent_iff_pairwise_conflict]
  decide

theorem unique_probes (w : Bool) :
    replies 1 (docket w) domino = [progress] ∧ replies 1 (docket w) info = [observed w] := by
  cases w <;> decide

theorem partition_inversion :
    observed false ≠ observed true ∧
    (∀ w, survivors 1 worlds docket info (observed w) = [w]) ∧
    survivors 1 worlds docket domino progress = worlds ∧
    (∀ f ∈ [domino,info,target], AdmissibleFiling f) := by
  refine ⟨by decide,fun w => by cases w <;> decide,by decide,?_⟩
  intro f hf s
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl <;> cases s <;> decide

theorem domino_two_rounds :
    ¬ UniformWinsWithin 1 1 (· ∈ worlds) docket [target] target.scenario .plaintiff ∧
    ¬ UniformWinsWithin 1 1 (· ∈ worlds) docket [domino,target] target.scenario .plaintiff ∧
    UniformWinsWithin 1 1 (· ∈ worlds) (fun i => progress :: docket i) [target] target.scenario .plaintiff ∧
    UniformWinsWithin 1 2 (· ∈ worlds) docket [domino,target] target.scenario .plaintiff := by
  simp only [←search_exact]
  decide

/-- This blocking observation survives all append-only plays, including when the next pool changes. -/
private theorem permanent_block {α ι : Type} {r : Case α} {Dk : ι → CaseBase α}
    {A : ι → Prop} {q : Scenario α} {s : Side} {w : ι}
    (live : A w) (old : r ∈ Dk w) (out : r.outcome = s.flip)
    (pro : SubFactors (q.forSide s) r.facts) (opp : SubFactors r.ratio (q.forSide s.flip))
    (k h : Nat) (pool : List (Filing α)) : ¬ UniformWinsWithin k h A Dk pool q s := by
  have unforced {B : CaseBase α} (mem : r ∈ B) : ¬ParaForced B q s := by
    rintro ⟨c,_,⟨cs,sub,against⟩,clear⟩
    refine clear ⟨r,mem,?_,?_,fun x hx => against x (opp x hx)⟩
    · rw [cs,out,Side.flip_flip]
    · intro x hx
      apply pro
      simp only [Scenario.forSide,List.mem_filter,beq_iff_eq]
      exact ⟨sub x hx,(c.ratio_polarity x hx).trans cs⟩
  induction h generalizing A Dk with
  | zero => exact fun ok => unforced old (ok _ live)
  | succ n ih =>
    rintro (stop|⟨f,_,_,play,next⟩)
    · exact unforced old (stop _ live)
    · obtain ⟨t,ht⟩ := play _ live
      have remains : After k A Dk f t w := ⟨live,ht⟩
      exact ih remains (List.mem_cons_of_mem t old) (next t ⟨w,remains⟩)

theorem identifying_loses (w : Bool) (r : Case Nat) (hr : LegalReplyBounded 1 (docket w) info r)
    (k h : Nat) (pool : List (Filing Nat)) :
    ¬ UniformWinsWithin k h (After 1 (· ∈ worlds) docket info r) (fun j => r::docket j)
       pool target.scenario .plaintiff := by
  have mem := replies_exact.mpr hr
  rw [(unique_probes w).2] at mem
  obtain rfl := List.mem_singleton.mp mem
  apply permanent_block (w := w) ⟨by cases w <;> decide,hr⟩ List.mem_cons_self
  all_goals cases w <;> decide

theorem info_blocks_reply (w : Bool) (r : Case Nat) (hr : LegalReplyBounded 1 (docket w) info r)
    {t : Case Nat} {k : Nat} (leg : LegalReplyBounded k (r :: docket w) target t) :
    t.outcome ≠ .plaintiff := by
  intro out
  have mem := replies_exact.mpr hr
  rw [(unique_probes w).2] at mem
  obtain rfl := List.mem_singleton.mp mem
  have clear := (menu_update hr.1.2).mp leg
  apply clear.2
  refine ⟨?_,?_,?_⟩
  · cases w <;> exact out
  · intro x hx
    have mem := t.ratio_in_facts x hx
    rw [leg.1.1.2] at mem
    have pol := (t.ratio_polarity x hx).trans out
    simp only [target,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · cases w <;> decide
    all_goals contradiction
  · rw [leg.1.1.2]
    cases w <;> decide
namespace Matched

inductive Stage where | safe | hazard | query deriving DecidableEq
open Stage
private def stages := [safe,hazard,query]

private def baseFacts : Stage → Scenario Nat
  | safe => [P 1,D 0,D 1]
  | hazard | query => [P 0,D 0,D 1]

private def pivot (w : Bool) : Stage → Factor Nat
  | safe | hazard => if w then D 1 else D 0
  | query => P 0

private def menu (w : Bool) (i : Stage) : WidthOne.Menu Nat := ⟨baseFacts i,[pivot w i]⟩
private abbrev Atom := WidthOne.Label Nat Stage
private abbrev Lifted := WidthLift.Id Atom
private def pre (i : Stage) : Filing Atom := WidthOne.filing (menu false) i
private def fixed (w : Bool) (i : Stage) := WidthOne.reply (menu w) i (pivot w i)
  (by cases w <;> cases i <;> decide)
private def U := stages.flatMap fun i => (pre i).scenario
private def initial (w : Bool) := WidthOne.guards (menu w) stages

def probe (n : Nat) (i : Stage) := WidthLift.filing n (pre i)
def family (n : Nat) (w : Bool) := WidthLift.docket n U (initial w)
private abbrev Rep (n : Nat) (i : Stage) (w : Bool) (r : Case Lifted) := WidthLift.Rep n (fixed w i) r

private theorem classification (n : Nat) (w : Bool) (i : Stage) (r : Case Lifted) :
    LegalReplyBounded (n+1) (family n w) (probe n i) r ↔ Rep n i w r := by
  have hi : i ∈ stages := by cases i <;> decide
  have inside : (pre i).scenario ⊆ U := fun x hx => List.mem_flatMap.mpr ⟨i,hi,hx⟩
  have anchor : WidthLift.Anchored (initial w) (pre i) := WidthLift.guarded_anchored (menu w) stages hi
  rw [family,probe,WidthLift.legal_iff inside anchor (WidthOne.guards_consistent (menu w) stages)]
  have eq : replies 1 (initial w) (pre i) = [fixed w i] := by cases w <;> cases i <;> decide
  simp only [←replies_exact,eq,List.mem_singleton]
  exact ⟨fun ⟨_,h,e⟩ => by cases e; exact h,fun h => ⟨_,h,rfl⟩⟩

private def standard (n : Nat) (i : Stage) (w : Bool) := WidthLift.ruling n (fixed w i)
private theorem standard_rep (n : Nat) (i : Stage) (w : Bool) : Rep n i w (standard n i w) :=
  ⟨rfl,rfl,rfl,.refl _⟩

private theorem xy (n : Nat) (w : Bool) {r : Case Lifted} (rep : Rep n safe w r) :
    ¬PairwiseConflict (standard n query w) r := by
  rw [WidthLift.conflict_iff (standard_rep ..) rep]
  cases w <;> decide

private theorem xz (n : Nat) (w : Bool) {r t : Case Lifted} (rep : Rep n hazard w r)
    (qt : Rep n query w t) : PairwiseConflict t r := by
  rw [WidthLift.conflict_iff qt rep]
  cases w <;> decide

def Observation {α ι : Type} (k : Nat) (W : List ι) (B : ι → CaseBase α) (p : Filing α) :=
  {r : Case α // ∃ i ∈ W, LegalReplyBounded k (B i) p r}

structure ObsBijection {α ι : Type} (k : Nat) (W : List ι) (B : ι → CaseBase α)
    (first second : Filing α) where
  forward : Observation k W B first → Observation k W B second
  backward : Observation k W B second → Observation k W B first
  left_inv : ∀ r, backward (forward r) = r
  right_inv : ∀ r, forward (backward r) = r
  survivors : ∀ r i, After k (· ∈ W) B first r.val i ↔ After k (· ∈ W) B second (forward r).val i

private theorem matched_ratio (n : Nat) (w : Bool) :
    (standard n safe w).ratio = (standard n hazard w).ratio := rfl

private def transport (n : Nat) {i j : Stage} (same : ∀ w, (standard n i w).ratio = (standard n j w).ratio)
    (r : Observation (n+1) worlds (family n) (probe n i)) :
    Observation (n+1) worlds (family n) (probe n j) := by
  let f := probe n j
  have fits : SubFactors r.val.ratio f.scenario := by
    obtain ⟨w,_,lg⟩ := r.property
    have rep := (classification ..).mp lg
    intro x hx
    have mem := rep.ratio.mem_iff.mp hx
    change x ∈ (standard n i w).ratio at mem
    rw [same w] at mem
    exact (standard n j w).ratio_in_facts x mem
  let t : Case Lifted := ⟨f.id,f.scenario,r.val.ratio,r.val.outcome,r.val.ratio_nonempty,fits,r.val.ratio_polarity⟩
  refine ⟨t,?_⟩
  obtain ⟨w,hw,lg⟩ := r.property
  have rep := (classification ..).mp lg
  have ratio : t.ratio.Perm (standard n j w).ratio := same w ▸ rep.ratio
  have out : (fixed w i).outcome = (fixed w j).outcome := by
    have x := (standard n i w).ratio_nonempty
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ x
    exact ((standard n i w).ratio_polarity a ha).symm.trans
      ((standard n j w).ratio_polarity a ((same w) ▸ ha))
  exact ⟨w,hw,(classification ..).mpr ⟨rfl,rfl,rep.outcome.trans out,ratio⟩⟩

private theorem inverse (n : Nat) {i j : Stage}
    (same : ∀ w, (standard n i w).ratio = (standard n j w).ratio)
    (r : Observation (n+1) worlds (family n) (probe n i)) :
    transport n (fun w => (same w).symm) (transport n same r) = r := by
  apply Subtype.ext
  obtain ⟨v,⟨w,_,lg⟩⟩ := r
  obtain ⟨⟨⟨hn,hf⟩,_⟩,_⟩ := lg
  cases v
  simp only at hn hf
  subst_vars
  rfl

def matched (n : Nat) : ObsBijection (n+1) worlds (family n) (probe n safe) (probe n hazard) where
  forward := transport n (matched_ratio n)
  backward := transport n (fun w => (matched_ratio n w).symm)
  left_inv := inverse n _
  right_inv := inverse n _
  survivors := by
    intro r i
    constructor
    · rintro ⟨mem,leg⟩
      have rep := (classification ..).mp leg
      exact ⟨mem,(classification ..).mpr ⟨rfl,rfl,rep.outcome,rep.ratio⟩⟩
    · rintro ⟨mem,leg⟩
      have rep := (classification ..).mp leg
      have ⟨_,_,old⟩ := r.property
      exact ⟨mem,(classification ..).mpr ⟨old.1.1.1,old.1.1.2,rep.outcome,rep.ratio⟩⟩

theorem matched_commitments (n : Nat) :
    Nonempty (ObsBijection (n+1) worlds (family n) (probe n safe) (probe n hazard)) ∧
    (∀ w, Consistent (family n w)) ∧
    (∀ w i, ∃ r, LegalReplyBounded (n+1) (family n w) (probe n i) r) ∧
    (∀ r w, LegalReplyBounded (n+1) (family n w) (probe n safe) r →
      ∃ t, LegalReplyBounded (n+1) (r :: family n w) (probe n query) t) ∧
    (∀ r w, LegalReplyBounded (n+1) (family n w) (probe n hazard) r →
      ¬ ∃ t, LegalReplyBounded (n+1) (r :: family n w) (probe n query) t) := by
  have leg w i := (classification n w i _).mpr (standard_rep n i w)
  refine ⟨⟨matched n⟩,?_,fun w i => ⟨_,leg w i⟩,?_,?_⟩
  · intro w bad
    obtain ⟨x,hx,y,hy,conf⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
    exact (leg w query).1.2 ((inconsistent_iff_pairwise_conflict _).mpr
      ⟨_,List.mem_cons_of_mem _ hx,_,List.mem_cons_of_mem _ hy,conf⟩)
  · intro r w lr
    exact ⟨_,(menu_update lr.1.2).mpr ⟨leg w query,xy n w ((classification ..).mp lr)⟩⟩
  · rintro r w lr ⟨t,lt⟩
    obtain ⟨old,clear⟩ := (menu_update lr.1.2).mp lt
    exact clear (xz n w ((classification ..).mp lr) ((classification ..).mp old))

theorem matching_identifies (n : Nat) (i : Stage) (used : i = safe ∨ i = hazard)
    (r : Case Lifted) (w v : Bool) (a : LegalReplyBounded (n+1) (family n w) (probe n i) r)
    (b : LegalReplyBounded (n+1) (family n v) (probe n i) r) : w = v := by
  have e := ((classification ..).mp a).ratio.symm.trans ((classification ..).mp b).ratio
  rcases used with rfl|rfl <;> cases w <;> cases v <;> try rfl
  all_goals
    have impossible := (List.perm_append_left_iff _).mp e
    have wrong := impossible.mem_iff.mp (List.mem_cons_self ..)
    exact False.elim ((by decide : ¬ _) wrong)

theorem probe_admissible (n : Nat) (i : Stage) : AdmissibleFiling (probe n i) := by
  intro s h
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (WidthOne.filing_admissible (menu false) i s)
  obtain ⟨inside,hs⟩ := List.mem_filter.mp hx
  let y : Factor Lifted := ⟨Sum.inl x.id,x.side⟩
  have inFile : y ∈ (probe n i).scenario :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem inside))
  have member : y ∈ (probe n i).scenario.forSide s := List.mem_filter.mpr ⟨inFile,hs⟩
  exact List.not_mem_nil (h ▸ member)

theorem common_after_safe (n : Nat) (r : Case Lifted) :
    ∃ t, ∀ w, LegalReplyBounded (n+1) (family n w) (probe n safe) r →
      LegalReplyBounded (n+1) (r :: family n w) (probe n query) t := by
  refine ⟨standard n query false,fun w lr => ?_⟩
  have eq : standard n query w = standard n query false := rfl
  rw [←eq]
  exact (menu_update lr.1.2).mpr ⟨(classification ..).mpr (standard_rep ..),xy n w ((classification ..).mp lr)⟩

end Matched
end PrecedentLean.StructuralDichotomies.Probe
