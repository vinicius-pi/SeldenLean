import PrecedentLean.SharedRepair

namespace PrecedentLean.SharedRepair.Restoration
open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver DynamicCanavotto

/-- Rows of reinstated occurrences still missed by the original citations. -/
def residual (F : Family) (f : Filing Nat) (s : Side) (D T : List Nat) :=
  (F.worlds.flatMap fun w ↦ D.flatMap fun a ↦ (rows [F.record w a] f s).tail).filter
    (fun E ↦ !(E.any T.contains))

private theorem mem_residual {F f s D T E} : E ∈ residual F f s D T ↔
    (∃ w ∈ F.worlds, ∃ a ∈ D, E ∈ (rows [F.record w a] f s).tail) ∧
    ¬ ∃ i ∈ E, i ∈ T := by
  simp [residual,List.mem_flatMap]

private theorem full_rows (F : Family) (w f s) :
    rows (F.keys.map (F.record w)) f s =
    sideIds f s :: F.keys.flatMap (fun a ↦ (rows [F.record w a] f s).tail) := by
  have clear : F.keys.filter (fun a ↦ decide (a ∉ ([] : List Nat))) = F.keys := List.filter_eq_self.mpr (by simp)
  simpa only [retained,clear] using retained_rows F w [] f s

/-- For a repaired hitter, the residual hitting problem describes exactly which
additional citations restore all obligations on the original dockets. -/
theorem augment_iff {F : Family} {f s D T} (keys : D ⊆ F.keys)
    (old : ∀ w ∈ F.worlds, Hits T (rows (retained F w D) f s)) (U : List Nat) :
    (∀ w ∈ F.worlds, Hits (T ++ U) (rows (F.keys.map (F.record w)) f s)) ↔
      Hits U (residual F f s D T) := by
  constructor
  · intro hit E hE
    obtain ⟨⟨w,hw,a,ha,row⟩,miss⟩ := mem_residual.mp hE
    have entry : E ∈ rows (F.keys.map (F.record w)) f s := by
      rw [full_rows]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a,keys ha,row⟩)
    obtain ⟨i,hi,mem⟩ := hit w hw E entry
    exact ⟨i,hi,(List.mem_append.mp mem).resolve_left (fun h ↦ miss ⟨i,hi,h⟩)⟩
  · intro extra w hw E he
    by_cases h : ∃ i ∈ E, i ∈ T
    · obtain ⟨i,hi,mem⟩ := h
      exact ⟨i,hi,List.mem_append_left _ mem⟩
    rw [full_rows] at he
    rcases List.mem_cons.mp he with rfl | he
    · exact False.elim (h (old w hw _ List.mem_cons_self))
    obtain ⟨a,ha,row⟩ := List.mem_flatMap.mp he
    by_cases del : a ∈ D
    · obtain ⟨i,hi,mem⟩ := extra E (mem_residual.mpr ⟨⟨w,hw,a,del,row⟩,h⟩)
      exact ⟨i,hi,List.mem_append_right _ mem⟩
    · apply False.elim (h (old w hw E ?_))
      rw [retained_rows]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨a,List.mem_filter.mpr ⟨ha,decide_eq_true del⟩,row⟩)

private theorem flat_bound {α β : Type} (L : List α) (g : α → List β) (b : Nat)
    (bound : ∀ a ∈ L, (g a).length ≤ b) : (L.flatMap g).length ≤ L.length*b := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm (L.length*b)]
    exact Nat.add_le_add (bound _ List.mem_cons_self) (ih (fun x hx ↦ bound x (List.mem_cons_of_mem _ hx)))

theorem residual_bound (F f s D T) :
    (residual F f s D T).length ≤ F.worlds.length * D.length := by
  apply Nat.le_trans (List.length_filter_le ..) (flat_bound _ _ _ ?_)
  intro w _
  apply Nat.le_trans (flat_bound _ _ 1 ?_) (Nat.le_of_eq (Nat.mul_one _))
  intro a _
  change (([F.record w a].filter _).map _).length ≤ 1
  rw [List.length_map]
  exact List.length_filter_le ..

private theorem heads_cover (H : List (List Nat)) (nonempty : [] ∉ H) :
    Hits (H.filterMap List.head?) H := by
  intro E he
  cases E with
  | nil => exact False.elim (nonempty he)
  | cons i E => exact ⟨i,List.mem_cons_self,List.mem_filterMap.mpr ⟨_,he,rfl⟩⟩

private theorem side_mem {i s f} :
    i ∈ sideIds f s ↔ (⟨i,s⟩ : Factor Nat) ∈ f.scenario := by
  constructor
  · intro h
    obtain ⟨⟨j,t⟩,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨old,pol⟩ := List.mem_filter.mp mem
    obtain rfl : t = s := beq_iff_eq.mp pol
    exact old
  · intro h
    exact List.mem_map.mpr ⟨⟨i,s⟩,List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩

/-- Preserve the exact old ratio as a prefix. Only residual rows need be nonempty. -/
theorem restore_ruling {F : Family} {f r k D} (keys : D ⊆ F.keys)
    (old : ∀ w ∈ F.worlds, LegalReplyBounded k (retained F w D) f r)
    (possible : [] ∉ residual F f r.outcome D (r.ratio.map Factor.id)) :
    ∃ r' : Case Nat, r'.outcome = r.outcome ∧ r.ratio <+: r'.ratio ∧
      ∀ w ∈ F.worlds, LegalReplyBounded
        (r.ratio.length + (residual F f r.outcome D (r.ratio.map Factor.id)).length)
        (F.keys.map (F.record w)) f r' := by
  let H := residual F f r.outcome D (r.ratio.map Factor.id)
  let U := H.filterMap List.head?
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ F.inhabited
  have hm := (old v hv).1.1
  have inside {i} (hi : i ∈ U) : (⟨i,r.outcome⟩ : Factor Nat) ∈ r.facts := by
    obtain ⟨E,he,head⟩ := List.mem_filterMap.mp hi
    obtain ⟨⟨w,_,a,_,entry⟩,_⟩ := mem_residual.mp he
    obtain ⟨_,_,eq⟩ := List.mem_map.mp entry
    have mem := List.mem_of_head? head
    rw [←eq] at mem
    rw [hm.2]
    exact side_mem.mp (List.mem_filter.mp mem).1
  let r' : Case Nat := { r with
    ratio := r.ratio ++ U.map (fun i ↦ ⟨i,r.outcome⟩)
    ratio_nonempty := fun e ↦ r.ratio_nonempty (List.append_eq_nil_iff.mp e).1
    ratio_in_facts := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact r.ratio_in_facts x h
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h; exact inside hi
    ratio_polarity := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact r.ratio_polarity x h
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; rfl }
  refine ⟨r',rfl,⟨_,rfl⟩,?_⟩
  intro w hw
  apply (legal_ratio_iff_hits (F.consistent w hw) (show MatchesFiling f r' from hm)).mpr
  constructor
  · change (r.ratio ++ U.map _).length ≤ r.ratio.length + H.length
    rw [List.length_append,List.length_map]
    exact Nat.add_le_add_left (List.length_filterMap_le ..) _
  · have hit := (augment_iff keys (fun u hu ↦ ((legal_ratio_iff_hits (retained_consistent hu) hm).mp
        (old u hu)).2) U).mpr (heads_cover H possible) w hw
    change Hits ((r.ratio ++ U.map (fun i ↦ (⟨i,r.outcome⟩ : Factor Nat))).map Factor.id) _
    rw [List.map_append,List.map_map]
    change Hits (r.ratio.map Factor.id ++ U.map id) _
    rwa [List.map_id]

/-- A deletion budget of m can always be replaced by q*m extra citations when all
active gaps are nonempty, where q is the number of listed readings. -/
theorem restore_width {F : Family} {f s k m} (edit : SharedRepairable F f s k m)
    (gaps : ∀ w ∈ F.worlds, ∀ a ∈ F.keys, [] ∉ (rows [F.record w a] f s).tail) :
    SharedRepairable F f s (k + F.worlds.length*m) 0 := by
  obtain ⟨r,D,rfl,elig,_,budget,old⟩ := edit
  have keys : D ⊆ F.keys := fun _ ha ↦ (elig _ ha).1
  have ne : [] ∉ residual F f r.outcome D (r.ratio.map Factor.id) := by
    intro bad
    obtain ⟨⟨w,hw,a,ha,h⟩,_⟩ := mem_residual.mp bad
    exact gaps w hw a (keys ha) h
  obtain ⟨u,side,_,ok⟩ := restore_ruling keys old ne
  refine ⟨u,[],side,?_,List.Pairwise.nil,Nat.zero_le _,?_⟩
  · intro a ha; cases ha
  intro w hw
  have legal := ok w hw
  have bound := Nat.add_le_add (old w hw).2 (Nat.le_trans (residual_bound F f r.outcome D (r.ratio.map Factor.id)) (Nat.mul_le_mul_left _ budget))
  have clear : F.keys.filter (fun a ↦ decide (a ∉ ([] : List Nat))) = F.keys := List.filter_eq_self.mpr (by simp)
  simpa only [retained,clear] using
    (show LegalReplyBounded (k + F.worlds.length*m) (F.keys.map (F.record w)) f u from
      ⟨legal.1,Nat.le_trans legal.2 bound⟩)

/-- Once some edit is feasible, an empty active gap is the only obstruction to
width-only restoration. If any cap works, the uniform bound already works. -/
theorem restoration_iff {F : Family} {f s k m} (edit : SharedRepairable F f s k m) :
    (∃ b, SharedRepairable F f s b 0) ↔
    (∀ w ∈ F.worlds, ∀ a ∈ F.keys, [] ∉ (rows [F.record w a] f s).tail) := by
  constructor
  · rintro ⟨b,r,D,side,_,_,len,ok⟩
    obtain rfl : D = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp len)
    intro w hw a ha row
    have valid := ok w hw
    have safe := (WidthOne.cons_iff (retained_consistent hw) r).mp valid.1.2 _
      (retained_mem.mpr ⟨a,ha,by simp,rfl⟩)
    have hits := (safe_iff_hits [_] _ r valid.1.1).mp
      (fun c hc ↦ List.mem_singleton.mp hc ▸ safe)
    rw [side] at hits
    obtain ⟨_,bad,_⟩ := hits [] (List.mem_cons_of_mem _ row)
    cases bad
  · intro gaps
    exact ⟨_,restore_width edit gaps⟩

end PrecedentLean.SharedRepair.Restoration
