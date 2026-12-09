import PrecedentLean.SharedRepair
import PrecedentLean.UniformDeletion

namespace PrecedentLean.SharedRepair
open PrecedentGames BoundedWidthGames DeadlockEscapeFPT ReplyObligations DynamicCanavotto
private theorem keys_of_edit (val : Nat → Case Nat) (s : Side) (K : List Nat) (nd : K.Nodup)
    {j R} (e : Overrule s j (K.map val) R) :
    ∃ D : List Nat, D.Nodup ∧ D.length = j ∧
      (∀ a ∈ D, a ∈ K ∧ (val a).outcome = s.flip) ∧
      (K.filter (fun a => a ∉ D)).map val = R := by
  induction K generalizing j R with
  | nil =>
    cases e
    exact ⟨[], .nil, rfl, by simp, rfl⟩
  | cons a K ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    cases e with
    | keep _ e =>
      obtain ⟨D, dn, dl, ok, eq⟩ := ih tail e
      have ha : a ∉ D := fun h => fresh (ok a h).1
      refine ⟨D,dn,dl,?_,?_⟩
      · intro i hi
        exact ⟨List.mem_cons_of_mem _ (ok i hi).1,(ok i hi).2⟩
      · rw [List.filter_cons_of_pos (p := fun x => decide (x ∉ D)) (decide_eq_true ha),List.map_cons,eq]
    | drop _ opp e =>
      obtain ⟨D, dn, dl, ok, eq⟩ := ih tail e
      have ha : a ∉ D := fun h => fresh (ok a h).1
      refine ⟨a::D,List.nodup_cons.mpr ⟨ha,dn⟩,by simp [dl],?_,?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ⟨List.mem_cons_self,opp⟩
        · exact ⟨List.mem_cons_of_mem _ (ok i hi).1,(ok i hi).2⟩
      · rw [List.filter_cons_of_neg (by simp)]
        have same : K.filter (fun i => decide (i ∉ a :: D)) =
            K.filter (fun i => decide (i ∉ D)) := by
          apply List.filter_congr
          intro i hi; have ne : i ≠ a := fun eq => fresh (eq ▸ hi)
          simp [ne]
        rwa [same]
private theorem edit_of_keys (val : Nat → Case Nat) (s : Side) (K D : List Nat)
    (opp : ∀ a ∈ K, a ∈ D → (val a).outcome = s.flip) :
    Overrule s (K.filter (fun a => a ∈ D)).length (K.map val)
      ((K.filter (fun a => a ∉ D)).map val) := by
  induction K with
  | nil => exact .nil
  | cons a K ih =>
    have tail := ih (fun i hi => opp i (List.mem_cons_of_mem _ hi))
    by_cases h : a ∈ D
    · simpa [List.filter_cons,h] using Overrule.drop (val a) (opp a List.mem_cons_self h) tail
    · simpa [List.filter_cons,h] using Overrule.keep (val a) tail

private theorem count_keys_le (K D : List Nat) (nd : K.Nodup) :
    (K.filter (fun a => a ∈ D)).length ≤ D.length :=
  FiniteCapacity.length_bound (nd.filter _) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)


theorem one_world_iff {F : Family} {w : Nat} (single : F.worlds = [w]) (f s k m) :
    SharedRepairable F f s k m ↔ Repairable (F.keys.map (F.record w)) f s k m := by
  have hw : w ∈ F.worlds := single ▸ List.mem_singleton_self _
  constructor
  · rintro ⟨r,D,hs,eligible,_,bound,legal⟩
    have e := edit_of_keys (F.record w) s F.keys D (fun a _ ha => (eligible a ha).2 w hw)
    exact ⟨_,Nat.le_trans (count_keys_le _ _ F.distinct) bound,_,e,r,hs,legal w hw⟩
  · rintro ⟨j,bound,R,e,r,hs,legal⟩
    obtain ⟨D,nd,len,ok,eq⟩ := keys_of_edit _ _ _ F.distinct e
    refine ⟨r,D,hs,?_,nd,len ▸ bound,?_⟩
    · intro a ha
      refine ⟨(ok a ha).1,?_⟩
      intro v hv
      obtain rfl := List.mem_singleton.mp (single ▸ hv)
      exact (ok a ha).2
    · intro v hv
      obtain rfl := List.mem_singleton.mp (single ▸ hv)
      change LegalReplyBounded k ((F.keys.filter _).map _) f r
      rwa [eq]

/-- Each reading uses the same key for the singleton historical record. -/
def oneRecord (n : Nat) (pos : 0 < n) : Family where
  worlds := List.range n
  inhabited := (UniformDeletion.family n pos false).nonempty
  keys := [0]
  distinct := by simp
  record w _ := UniformDeletion.record n w
  consistent w hw := (UniformDeletion.family n pos false).consistent w hw

private theorem oneRecord_docket (n) (pos : 0 < n) (w D) :
    retained (oneRecord n pos) w D =
      (UniformDeletion.family n pos (decide (0 ∈ D))).docket w := by
  by_cases h : 0 ∈ D <;> simp [retained,oneRecord,UniformDeletion.family,h]

theorem one_record_budget (n) (pos : 0 < n) (k m) :
    SharedRepairable (oneRecord n pos) (UniformDeletion.filing n) .plaintiff k m ↔
      n ≤ k ∨ (0 < m ∧ 0 < k) := by
  constructor
  · rintro ⟨r,D,hs,_,_,cost,ok⟩
    have win : UniformDeletion.common (UniformDeletion.family n pos (decide (0 ∈ D))) n k := by
      refine ⟨r,hs,?_⟩
      intro w hw
      rw [← oneRecord_docket]
      exact ok w hw
    have threshold := (UniformDeletion.exact_common_width n pos _ k).mp win
    by_cases deleted : 0 ∈ D
    · exact Or.inr ⟨Nat.lt_of_lt_of_le (List.length_pos_of_mem deleted) cost,Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa only [deleted,decide_true,ite_true] using threshold)⟩
    · exact Or.inl (by simpa [deleted] using threshold)
  · rintro (width | ⟨budget,width⟩)
    · obtain ⟨r,hs,ok⟩ := (UniformDeletion.exact_common_width n pos false k).mpr width
      refine ⟨r,[],hs,?_,List.Pairwise.nil,Nat.zero_le _,?_⟩
      · intro a ha; cases ha
      · intro w hw
        rw [oneRecord_docket]
        exact ok w hw
    · obtain ⟨r,hs,ok⟩ := (UniformDeletion.exact_common_width n pos true k).mpr width
      refine ⟨r,[0],hs,?_,by simp,budget,?_⟩
      · intro a ha
        exact ⟨ha,fun _ _ => rfl⟩
      · intro w hw
        rw [oneRecord_docket]
        exact ok w hw


theorem cap_zero (F : Family) (f s m) : ¬ SharedRepairable F f s 0 m := by
  intro h
  obtain ⟨r,_,_,len,_⟩ := (budget_iff ..).mp h
  exact r.ratio_nonempty (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len))

theorem empty_side (F : Family) {f s k m} (empty : f.scenario.forSide s = []) :
    ¬ SharedRepairable F f s k m := by
  intro h
  obtain ⟨r,hs,hm,_,_⟩ := (budget_iff ..).mp h
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ r.ratio_nonempty
  have mem : x ∈ f.scenario.forSide s := List.mem_filter.mpr
    ⟨hm.2 ▸ r.ratio_in_facts x hx,beq_iff_eq.mpr ((r.ratio_polarity x hx).trans hs)⟩
  rw [empty] at mem
  cases mem

/-- Both readings have the same multiset. Swapping the two keys in the second
reading changes the shared width-one deletion budget. -/
def alignment (swap : Bool) : Family where
  worlds := [0,1]
  inhabited := by decide
  keys := [0,1]
  distinct := by decide
  record w a := UniformDeletion.record 2 (if swap && w == 1 then 1 - a else a)
  consistent w hw := by
    intro bad
    obtain ⟨x,hx,y,hy,conf⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    rcases List.mem_cons.mp hw with rfl | tail
    · cases conf.1
    · cases List.mem_singleton.mp tail; cases conf.1

private def unitReply (pick : Bool) : Case Nat where
  name := (UniformDeletion.filing 2).id
  facts := (UniformDeletion.filing 2).scenario
  ratio := [⟨if pick then 1 else 0,.plaintiff⟩]
  outcome := .plaintiff
  ratio_nonempty := by simp
  ratio_in_facts := by cases pick <;> decide
  ratio_polarity := fun _ hx => List.mem_singleton.mp hx ▸ rfl

private theorem unitReply_exhaustive {r : Case Nat} (out : r.outcome = .plaintiff)
    (hm : MatchesFiling (UniformDeletion.filing 2) r) (cap : r.ratio.length ≤ 1) :
    r = unitReply false ∨ r = unitReply true := by
  cases r with
  | mk name facts ratio side ne incl pol =>
    obtain ⟨rfl,rfl⟩ := hm
    cases out
    cases ratio with
    | nil => exact False.elim (ne rfl)
    | cons x xs =>
      have empty : xs = [] := by
        apply List.length_eq_zero_iff.mp
        have bound : xs.length + 1 ≤ 0 + 1 := cap
        exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_right bound)
      subst xs
      have hit := incl x List.mem_cons_self
      have sx := pol x List.mem_cons_self
      change x ∈ [⟨0,.defendant⟩,⟨0,.plaintiff⟩,⟨1,.plaintiff⟩] at hit
      rcases List.mem_cons.mp hit with rfl | hit
      · cases sx
      rcases List.mem_cons.mp hit with rfl | hit
      · exact Or.inl rfl
      obtain rfl := List.mem_singleton.mp hit
      exact Or.inr rfl

theorem alignment_width_one (swap : Bool) (m : Nat) :
    SharedRepairable (alignment swap) (UniformDeletion.filing 2) .plaintiff 1 m ↔
      (if swap then 2 else 1) ≤ m := by
  rw [budget_iff]
  have cost (pick : Bool) : (missedKeys (alignment swap) (unitReply pick)).length =
      (if swap then 2 else 1) := by cases swap <;> cases pick <;> decide
  constructor
  · rintro ⟨r,hs,hm,cap,_,bound⟩
    rcases unitReply_exhaustive hs hm cap with rfl | rfl
    · rwa [← cost false]
    · rwa [← cost true]
  · intro enough
    refine ⟨unitReply false,rfl,⟨rfl,rfl⟩,Nat.le_refl _,?_,(cost false) ▸ enough⟩
    intro a ha
    exact ⟨(mem_missed.mp ha).1,fun _ _ => rfl⟩


/-- All keys denote the very same historical case, with an empty active gap.
A nonzero width budget and one deletion per key are necessary and sufficient. -/
def duplicates (n : Nat) : Family where
  worlds := [0]
  inhabited := by decide
  keys := List.range n
  distinct := FiniteCapacity.distinct_range _
  record _ _ := UniformDeletion.record 2 3
  consistent w hw := by
    obtain rfl := List.mem_singleton.mp hw
    intro bad
    obtain ⟨x,hx,y,hy,conf⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    cases conf.1

private theorem misses_every_duplicate {r : Case Nat} (hs : r.outcome = .plaintiff)
    (hm : MatchesFiling (UniformDeletion.filing 2) r) (n : Nat) :
    missedKeys (duplicates n) r = List.range n := by
  have covered : SubFactors (UniformDeletion.filing 2).scenario
      (UniformDeletion.record 2 3).facts := by decide
  have old : SubFactors (UniformDeletion.record 2 3).ratio (UniformDeletion.filing 2).scenario := by decide
  have conf : PairwiseConflict r (UniformDeletion.record 2 3) :=
    ⟨hs,fun x hx => covered x (hm.2 ▸ r.ratio_in_facts x hx),hm.2 ▸ old⟩
  apply List.filter_eq_self.mpr
  intro a _
  change ([0] : List Nat).any (fun _ => decide (PairwiseConflict r (UniformDeletion.record 2 3))) = true
  exact List.any_eq_true.mpr ⟨0,List.mem_singleton_self _,decide_eq_true conf⟩

theorem duplicates_exact (n k m : Nat) :
    SharedRepairable (duplicates n) (UniformDeletion.filing 2) .plaintiff k m ↔
      0 < k ∧ n ≤ m := by
  rw [budget_iff]
  constructor
  · rintro ⟨r,hs,hm,cap,_,bound⟩
    rw [misses_every_duplicate hs hm,List.length_range] at bound
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ r.ratio_nonempty
    exact ⟨Nat.lt_of_lt_of_le (List.length_pos_of_mem hx) cap,bound⟩
  · rintro ⟨width,budget⟩
    refine ⟨unitReply false,rfl,⟨rfl,rfl⟩,Nat.succ_le_of_lt width,?_,?_⟩
    · intro a ha
      exact ⟨(mem_missed.mp ha).1,fun _ _ => rfl⟩
    · rwa [misses_every_duplicate rfl ⟨rfl,rfl⟩,List.length_range]


theorem alignment_same_multisets (w : Nat) (hw : w ∈ [0,1]) :
    ((alignment false).keys.map ((alignment false).record w)).Perm
      ((alignment true).keys.map ((alignment true).record w)) := by
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .refl _
  · obtain rfl := List.mem_singleton.mp hw
    exact .swap _ _ []

end PrecedentLean.SharedRepair
