import PrecedentLean.SharedRestoration
import PrecedentLean.GraphRepair

namespace PrecedentLean.SharedRepair.Restoration.Sharp
open PrecedentGames BoundedWidthGames DynamicCanavotto UniformDeletion ReplyObligations

/-- A variable key has its own block of q possible citations. Each anchor has m+1
separate keys, so a budget-m edit cannot erase its obligation. -/
def requiredId (q k m w a : Nat) :=
  if a < m then k + q*a + w else (a-m)/(m+1)

def keyCount (k m : Nat) := m + k*(m+1)

/-- Even the union of every live reading is consistent, since all historical
rulings have the same outcome. -/
theorem union_consistent (q k m : Nat) :
    Consistent ((List.range q).flatMap fun w => (List.range (keyCount k m)).map
      (fun a => record (k+q*m) (requiredId q k m w a))) := by
  intro bad
  obtain ⟨_,hx,_,hy,c⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
  obtain ⟨_,_,ha⟩ := List.mem_flatMap.mp hx
  obtain ⟨_,_,hb⟩ := List.mem_flatMap.mp hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
  cases c.1

def family (q k m : Nat) (hq : 0 < q) : Family where
  worlds := List.range q
  inhabited := fun e ↦ List.not_mem_nil (e ▸ List.mem_range.mpr hq)
  keys := List.range (keyCount k m)
  distinct := FiniteCapacity.distinct_range _
  record w a := record (k+q*m) (requiredId q k m w a)
  consistent w hw := by
    intro bad
    obtain ⟨x,hx,y,hy,c⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
    apply union_consistent q k m
    exact (inconsistent_iff_pairwise_conflict _).mpr
      ⟨x,List.mem_flatMap.mpr ⟨w,hw,hx⟩,y,List.mem_flatMap.mpr ⟨w,hw,hy⟩,c⟩

theorem chronology (q k m w) (hq : 0 < q) :
    let F := family q k m hq
    Built .defendant (F.keys.map (F.record w)) := by
  simpa only [family,List.map_map,Function.comp_def] using
    Graph.chronological (k+q*m) ((List.range (keyCount k m)).map (requiredId q k m w))

private def prefixRuling (n b : Nat) (pos : 0 < b) (small : b ≤ n) : Case Nat where
  name := (filing n).id
  facts := (filing n).scenario
  ratio := (List.range b).map (fun i ↦ ⟨i,.plaintiff⟩)
  outcome := .plaintiff
  ratio_nonempty := fun eq ↦ List.not_mem_nil (eq ▸ List.mem_map_of_mem (a := 0)
    (List.mem_range.mpr pos))
  ratio_in_facts := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_range.mpr
      (Nat.lt_of_lt_of_le (List.mem_range.mp hi) small),rfl⟩)
  ratio_polarity := by intro x hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; rfl

private theorem prefix_ids (n b pos small) :
    (prefixRuling n b pos small).ratio.map Factor.id = List.range b := by
  change (List.map _ (List.range b)).map Factor.id = _
  rw [List.map_map]; change (List.range b).map id = _; rw [List.map_id]

private theorem distinct_interval (start len : Nat) : (List.range' start len).Nodup := by
  induction len generalizing start with
  | zero => exact .nil
  | succ len ih =>
    rw [List.range'_succ]
    exact List.nodup_cons.mpr ⟨fun h ↦ Nat.not_succ_le_self _ (List.mem_range'_1.mp h).1,ih _⟩

private theorem anchor_small {k m a} (ha : a < keyCount k m) (anchor : m ≤ a) :
    (a-m)/(m+1) < k := by
  apply (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ m)).mpr
  change a-m < k*(m+1)
  unfold keyCount at ha
  omega

private theorem kept_small {q k m d w a} (hw : w < q) (ha : a < keyCount k m)
    (hd : d ≤ m) (kept : a ∉ List.range' (m-d) d) :
    requiredId q k m w a < k+q*(m-d) := by
  unfold requiredId
  split
  · rename_i variableKey
    have short : a < m-d := by
      by_cases h : a < m-d
      · exact h
      · exact False.elim (kept (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
    have bound := Nat.mul_le_mul_left q (Nat.succ_le_of_lt short)
    rw [Nat.mul_succ] at bound
    omega
  · rename_i anchor
    have h := anchor_small ha (Nat.le_of_not_gt anchor)
    omega

private theorem edit_upper (q k m d) (hq : 0 < q) (hk : 0 < k) (hd : d ≤ m) :
    SharedRepairable (family q k m hq) (filing (k+q*m)) .plaintiff (k+q*(m-d)) d := by
  let D := List.range' (m-d) d
  let b := k+q*(m-d)
  have pos : 0 < b := Nat.lt_of_lt_of_le hk (Nat.le_add_right ..)
  have small : b ≤ k+q*m := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _
  let r := prefixRuling _ _ pos small
  have ids := prefix_ids _ _ pos small
  have hm : MatchesFiling (filing (k+q*m)) r := ⟨rfl,rfl⟩
  have cap : r.ratio.length ≤ b := by
    have len := congrArg List.length ids
    simpa only [List.length_map,List.length_range] using Nat.le_of_eq len
  refine ⟨r,D,rfl,?_,distinct_interval _ _,Nat.le_of_eq List.length_range',?_⟩
  · intro a ha
    have h := (List.mem_range'_1.mp ha).2
    refine ⟨List.mem_range.mpr (show a < keyCount k m by unfold keyCount; omega),fun _ _ ↦ rfl⟩
  · apply (legal_after_iff hm cap D).mpr
    intro a ha
    obtain ⟨key,w,world,conf⟩ := mem_missed.mp ha
    by_cases h : a ∈ D
    · exact h
    · have miss := (Graph.endpoint_conflict hm (show r.outcome = .plaintiff from rfl)).mp conf
      rw [ids] at miss
      exact False.elim (miss (List.mem_range.mpr
        (kept_small (List.mem_range.mp world) (List.mem_range.mp key) hd h)))

/-- Every possible common ruling on the unedited dockets must cite every factor. -/
private theorem full_lower {q k m b} {hq : 0 < q}
    (h : SharedRepairable (family q k m hq) (filing (k+q*m)) .plaintiff b 0) :
    k+q*m ≤ b := by
  obtain ⟨r,D,side,_,_,len,ok⟩ := h
  obtain rfl : D = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp len)
  have zero : 0 ∈ (family q k m hq).worlds := List.mem_range.mpr hq
  have legal := ok 0 zero
  have required {w a} (hw : w < q) (ha : a < keyCount k m) :
      requiredId q k m w a ∈ r.ratio.map Factor.id := by
    by_cases found : requiredId q k m w a ∈ r.ratio.map Factor.id
    · exact found
    · have conf := (Graph.endpoint_conflict legal.1.1 side).mpr found
      have bad := (legal_after_iff legal.1.1 legal.2 []).mp ok
        (mem_missed.mpr ⟨List.mem_range.mpr ha,w,List.mem_range.mpr hw,conf⟩)
      cases bad
  have covers : List.range (k+q*m) ⊆ r.ratio.map Factor.id := by
    intro i hi
    have inRange := List.mem_range.mp hi
    by_cases anchor : i < k
    · let a := m+i*(m+1)
      have ha : a < keyCount k m := Nat.add_lt_add_left
        (Nat.mul_lt_mul_of_pos_right anchor (Nat.zero_lt_succ _)) _
      have h := required hq ha
      change requiredId q k m 0 a ∈ _ at h
      simpa only [requiredId,a,ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right ..)),
        Nat.add_sub_cancel_left,Nat.mul_div_cancel _ (Nat.zero_lt_succ m)] using h
    · let j := i-k
      have hj : j < q*m := by dsimp [j]; omega
      have col : j/q < m := (Nat.div_lt_iff_lt_mul hq).mpr ((Nat.mul_comm q m) ▸ hj)
      have key : j/q < keyCount k m := Nat.lt_of_lt_of_le col (Nat.le_add_right ..)
      have h := required (Nat.mod_lt j hq) key
      rw [requiredId,ite_eq_left col,Nat.add_assoc,Nat.div_add_mod] at h
      have eq : k+j = i := by dsimp [j]; omega
      rwa [eq] at h
  have bound := FiniteCapacity.length_bound (FiniteCapacity.distinct_range _) covers
  rw [List.length_range,List.length_map] at bound
  exact Nat.le_trans bound legal.2

theorem nonempty_gaps (q k m) (hq : 0 < q) (hk : 0 < k) :
    let F := family q k m hq
    ∀ w ∈ F.worlds, ∀ a ∈ F.keys,
      [] ∉ (rows [F.record w a] (filing (k+q*m)) .plaintiff).tail := by
  have full := edit_upper q k m 0 hq hk (Nat.zero_le _)
  exact (restoration_iff full).mp ⟨_,full⟩

/-- Exact frontier throughout the deletion interval, against arbitrary competing
rulings and edits. Each of the first m deletions saves exactly q width. -/
theorem frontier (q k m b d) (hq : 0 < q) (hk : 0 < k) (hd : d ≤ m) :
    SharedRepairable (family q k m hq) (filing (k+q*m)) .plaintiff b d ↔ k+q*(m-d) ≤ b := by
  constructor
  · intro edit
    have restored := restore_width edit (nonempty_gaps q k m hq hk)
    have low := full_lower restored
    change k+q*m ≤ b+(List.range q).length*d at low
    rw [List.length_range] at low
    have split := Nat.mul_add q (m-d) d
    have eq : m-d+d = m := by omega
    rw [eq] at split
    omega
  · intro width
    obtain ⟨r,D,side,elig,nd,len,ok⟩ := edit_upper q k m d hq hk hd
    exact ⟨r,D,side,elig,nd,len,fun w hw ↦ ⟨(ok w hw).1,Nat.le_trans (ok w hw).2 width⟩⟩

/-- The nominated edit uses the minimum number of keys even if the competitor
may change both the common ratio and the set of deleted occurrences. -/
theorem minimum_deletions (q k m d) (hq : 0 < q) (hk : 0 < k) :
    SharedRepairable (family q k m hq) (filing (k+q*m)) .plaintiff k d ↔ m ≤ d := by
  constructor
  · intro edit
    by_cases enough : m ≤ d
    · exact enough
    · have lt := Nat.lt_of_not_ge enough
      have small := (frontier q k m k d hq hk (Nat.le_of_lt lt)).mp edit
      have pos := Nat.mul_pos hq (Nat.sub_pos_of_lt lt)
      omega
  · intro enough
    have full := (frontier q k m k m hq hk (Nat.le_refl _)).mpr (by simp)
    obtain ⟨r,D,side,elig,nd,len,ok⟩ := full
    exact ⟨r,D,side,elig,nd,Nat.le_trans len enough,ok⟩

/-- Each anchor's m+1 distinct occurrence IDs force it to survive every permitted edit. -/
theorem anchor_survives {q k m i} (hi : i < k) (D : List Nat) (budget : D.length ≤ m) :
    ∃ a ∈ List.range (keyCount k m), a ∉ D ∧ ∀ w, requiredId q k m w a = i := by
  let start := m+i*(m+1)
  let block := List.range' start (m+1)
  have witness : ∃ a ∈ block, a ∉ D := by
    by_cases yes : ∃ a ∈ block, a ∉ D
    · exact yes
    · have incl : block ⊆ D := by
        intro a ha
        by_cases present : a ∈ D
        · exact present
        · exact False.elim (yes ⟨a,ha,present⟩)
      have count := FiniteCapacity.length_bound (distinct_interval start (m+1)) incl
      rw [List.length_range'] at count
      omega
  obtain ⟨a,ha,keep⟩ := witness
  obtain ⟨lo,high⟩ := List.mem_range'_1.mp ha
  have next := Nat.mul_le_mul_right (m+1) (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at next
  change m+i*(m+1) ≤ a at lo
  change a < m+i*(m+1)+(m+1) at high
  refine ⟨a,List.mem_range.mpr (show a < keyCount k m by unfold keyCount; omega),keep,?_⟩
  intro w
  rw [requiredId,ite_eq_right (show ¬ a < m by omega)]
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]; omega

end PrecedentLean.SharedRepair.Restoration.Sharp
