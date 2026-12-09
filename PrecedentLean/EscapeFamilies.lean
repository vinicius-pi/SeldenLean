import PrecedentLean.DeadlockEscapeFPT

namespace PrecedentLean.EscapeFamilies
open PrecedentGames BoundedWidthGames ReplyObligations DynamicCanavotto DeadlockEscapeFPT

private def filing (U : List Nat) : Filing Nat :=
  ⟨String.ofList [],onSide .defendant 0 :: U.map (onSide .plaintiff)⟩

private theorem filing_side (U) : sideIds (filing U) .plaintiff = U := by
  induction U with
  | nil => rfl
  | cons x xs ih =>
    change x :: sideIds (filing xs) .plaintiff = x :: xs
    rw [ih]

private theorem adm {U} (nonempty : U ≠ []) : AdmissibleFiling (filing U) := by
  intro s
  cases U with
  | nil => exact False.elim (nonempty rfl)
  | cons x xs => cases s <;> intro e <;> cases e

private theorem built_consistent {G s} (h : Built s G) : Consistent G := by
  cases h with
  | empty => intro h; obtain ⟨_,e,_⟩ := (inconsistent_iff_pairwise_conflict _).mp h; cases e
  | step _ _ ok _ => exact ok.1.2

private theorem canon_missed {f s H} (inside : ∀ E ∈ H, E ⊆ sideIds f s) (T) :
    missed T (H.map (canonicalEdge f s)) = missed T H := by
  unfold missed
  rw [List.countP_map]
  apply List.countP_congr
  intro E he
  apply Bool.eq_iff_iff.mp
  change (!((canonicalEdge f s E).any (fun x ↦ T.contains x))) = (!(E.any (fun x ↦ T.contains x)))
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨x,hx,xt⟩; exact ⟨x,List.contains_iff_mem.mp (List.mem_filter.mp hx).2,xt⟩
  · rintro ⟨x,hx,xt⟩
    exact ⟨x,List.mem_filter.mpr ⟨inside E he hx,List.contains_iff_mem.mpr hx⟩,xt⟩

/-- A single chronological width-one docket realizes the entire width/deletion
profile of a row list. Canonicalizing factors inside a row preserves every query,
and the outer list retains its multiplicity. -/
theorem realize_profile (U : List Nat) (nonempty : U ≠ []) (H : List (List Nat))
    (inside : ∀ E ∈ H, E ⊆ U) :
    ∃ f G, AdmissibleFiling f ∧ sideIds f .plaintiff = U ∧ Built .defendant G ∧
      rows G f .plaintiff = U :: H.map (canonicalEdge f .plaintiff) ∧
      ∀ k m, Repairable G f .plaintiff k m ↔ ∃ T : List Nat, T.length ≤ k ∧
        (∃ i ∈ U, i ∈ T) ∧ missed T H ≤ m := by
  let f := filing U
  have side : sideIds f .plaintiff = U := filing_side U
  obtain ⟨G,built,eq⟩ := chronological_rows f (adm nonempty) .plaintiff H
  refine ⟨f,G,adm nonempty,side,built,by rw [← side]; exact eq,?_⟩
  intro k m
  rw [repairable_iff_missed (built_consistent built),eq]
  simp only [List.tail_cons,side]
  have eqCost := canon_missed (f := f) (s := .plaintiff) (H := H)
    (by rw [side]; exact inside)
  simp only [eqCost]

/-- No cap can absorb a mandatory deletion of an empty historical row. -/
theorem empty_row_profile (n : Nat) :
    ∃ f G, AdmissibleFiling f ∧ Built .defendant G ∧
      ∀ k m, Repairable G f .plaintiff k m ↔ 0 < k ∧ n ≤ m := by
  obtain ⟨f,G,a,_,built,_,profile⟩ := realize_profile [0] (by decide)
    (List.replicate n []) (by
      intro E he; obtain rfl := List.eq_of_mem_replicate he; exact List.nil_subset _)
  refine ⟨f,G,a,built,?_⟩
  intro k m
  rw [profile]
  have cost (T : List Nat) (b : Nat) : missed T (List.replicate b []) = b := by
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [List.replicate_succ]; unfold missed; rw [List.countP_cons]; exact congrArg (· + 1) ih
  constructor
  · rintro ⟨T,len,⟨_,_,mem⟩,b⟩
    exact ⟨Nat.lt_of_lt_of_le (List.length_pos_of_mem mem) len,cost T n ▸ b⟩
  · rintro ⟨pos,budget⟩
    exact ⟨[0],pos,⟨0,List.mem_cons_self,List.mem_cons_self⟩,by rw [cost]; exact budget⟩

private theorem singleton_balance (T U : List Nat) :
    U.length = (U.filter T.contains).length + missed T (U.map (fun x ↦ [x])) := by
  rw [← List.countP_eq_length_filter]
  unfold missed
  rw [List.countP_map]
  refine (List.length_eq_countP_add_countP T.contains (l := U)).trans (congrArg (U.countP T.contains + ·) ?_)
  apply List.countP_congr
  intro x _
  change (decide (¬ T.contains x = true) = true) ↔ (!(List.any [x] T.contains)) = true
  simp

private theorem residual_upper {n k a b : Nat} (sum : n = a+b) (covered : min k n ≤ a) :
    b ≤ n-k := by
  have eq : n-a = b := by rw [sum,Nat.add_sub_cancel_left]
  rw [← eq]
  by_cases small : k ≤ n
  · rw [Nat.min_eq_left small] at covered
    exact Nat.sub_le_sub_left covered n
  · rw [Nat.min_eq_right (Nat.le_of_not_ge small)] at covered
    rw [Nat.sub_eq_zero_of_le covered]; exact Nat.zero_le _

/-- On a realized docket of n distinct singleton obligations the exact joint
budget condition is k positive and k+m at least n. -/
theorem singleton_profile (n : Nat) (positive : 0 < n) :
    ∃ f G, AdmissibleFiling f ∧ Built .defendant G ∧
      ∀ k m, Repairable G f .plaintiff k m ↔ 0 < k ∧ n ≤ k+m := by
  let U := List.range n
  have has : 0 ∈ U := List.mem_range.mpr positive
  have nd : U.Nodup := FiniteCapacity.distinct_range n
  obtain ⟨f,G,a,_,built,_,profile⟩ := realize_profile U
    (fun e ↦ List.not_mem_nil (e ▸ has)) (U.map (fun x ↦ [x])) (by
      intro E he
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
      exact fun _ m ↦ List.mem_singleton.mp m ▸ hx)
  refine ⟨f,G,a,built,?_⟩
  intro k m
  rw [profile]
  have size : U.length = n := List.length_range
  constructor
  · rintro ⟨T,len,⟨_,_,mem⟩,cost⟩
    have cnt := FiniteCapacity.length_bound (nd.filter T.contains)
      (b := T) (fun _ h ↦ List.contains_iff_mem.mp (List.mem_filter.mp h).2)
    have balance := singleton_balance T U
    exact ⟨Nat.lt_of_lt_of_le (List.length_pos_of_mem mem) len,by
      rw [←size,balance]; exact Nat.add_le_add (Nat.le_trans cnt len) cost⟩
  · rintro ⟨pos,total⟩
    let T := U.take k
    have tsize : T.length = min k n := by simp [T,size]
    have someT : 0 < T.length := tsize ▸ Nat.lt_min.mpr ⟨pos,positive⟩
    obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos someT
    have cnt := FiniteCapacity.length_bound (nd.take (i := k)) (b := U.filter T.contains)
      (fun x hx ↦ List.mem_filter.mpr ⟨List.mem_of_mem_take hx,List.contains_iff_mem.mpr hx⟩)
    have balance := singleton_balance T U
    refine ⟨T,List.length_take_le ..,⟨i,List.mem_of_mem_take hi,hi⟩,?_⟩
    change T.length ≤ _ at cnt
    exact Nat.le_trans (residual_upper (size ▸ balance) (tsize ▸ cnt))
      (Nat.sub_le_iff_le_add.mpr ((Nat.add_comm k m) ▸ total))

private def center (M i : Nat) := (M+1)*i

private def star (M i : Nat) :=
  (List.range M).map (fun j ↦ [center M i,center M i + (j+1)])

private def owner (M x : Nat) := x / (M+1)

private theorem owner_center (M i) : owner M (center M i) = i := by
  simp [owner,center]

private theorem star_owner {M i E x} (he : E ∈ star M i) (hx : x ∈ E) : owner M x = i := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  have lt := List.mem_range.mp hj
  rcases List.mem_cons.mp hx with rfl | hx
  · exact owner_center ..
  · obtain rfl := List.mem_singleton.mp hx
    exact (Nat.mul_add_div (Nat.zero_lt_succ M) i (j+1)).trans (by rw [Nat.div_eq_of_lt (Nat.succ_lt_succ lt),Nat.add_zero])

private theorem zero_missed {T H} (h : ∀ E ∈ H, ∃ x ∈ E, x ∈ T) : missed T H = 0 := by
  induction H with
  | nil => rfl
  | cons E H ih =>
    obtain ⟨x,hx,xt⟩ := h E List.mem_cons_self
    have yes := List.any_eq_true.mpr ⟨x,hx,List.contains_iff_mem.mpr xt⟩
    change List.countP _ (E::H) = 0
    rw [List.countP_cons]
    change missed T H + (if (!E.any T.contains) = true then 1 else 0) = 0
    rw [yes,ih (fun e he ↦ h e (List.mem_cons_of_mem _ he))]
    rfl

private theorem whole_star {M i T} (absent : i ∉ T.map (owner M)) :
    missed T (star M i) = M := by
  have size : (star M i).length = M := by simp [star]
  apply Eq.trans _ size
  apply List.countP_eq_length.mpr
  intro E he
  change (!E.any T.contains) = true
  cases h : E.any T.contains with
  | false => rfl
  | true =>
    obtain ⟨x,hx,xt⟩ := List.any_eq_true.mp h
    exact False.elim (absent (List.mem_map.mpr ⟨x,List.contains_iff_mem.mp xt,star_owner he hx⟩))

private theorem missed_add (T A B) : missed T (A++B) = missed T A + missed T B :=
  List.countP_append

private theorem singleton_cons (T : List Nat) (x : Nat) (H : List (List Nat)) :
    missed T ([x]::H) = missed T H + (if x ∈ T then 0 else 1) := by
  unfold missed
  rw [List.countP_cons]
  change _ + (if (![x].any T.contains) = true then 1 else 0) = _
  by_cases h : x ∈ T <;> simp [h]

private theorem star_lower (M : Nat) (T I : List Nat) :
    M * missed (T.map (owner M)) (I.map (fun i ↦ [i])) ≤ missed T (I.flatMap (star M)) := by
  induction I with
  | nil => exact Nat.zero_le _
  | cons i I ih =>
    rw [List.flatMap_cons,List.map_cons,missed_add,singleton_cons,Nat.mul_add]
    split <;> rename_i h
    · simpa only [Nat.mul_zero,Nat.add_zero] using Nat.le_add_left_of_le (k := missed T (star M i)) ih
    · rw [whole_star h,Nat.mul_one,Nat.add_comm M]; exact Nat.add_le_add_right ih M

private theorem star_upper (M : Nat) (X I : List Nat) :
    missed (X.map (center M)) (I.flatMap (star M)) ≤ M * missed X (I.map (fun i ↦ [i])) := by
  induction I with
  | nil => exact Nat.zero_le _
  | cons i I ih =>
    rw [List.flatMap_cons,List.map_cons,missed_add,singleton_cons,Nat.mul_add]
    split <;> rename_i h
    · have hit : missed (X.map (center M)) (star M i) = 0 := by
        apply zero_missed
        intro E he
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
        exact ⟨_,List.mem_cons_self,List.mem_map.mpr ⟨i,h,rfl⟩⟩
      simpa only [hit,Nat.zero_add,Nat.mul_zero,Nat.add_zero] using ih
    · have sz : missed (X.map (center M)) (star M i) ≤ M := by
        exact Nat.le_trans (show missed _ _ ≤ (star M i).length from List.countP_le_length)
          (Nat.le_of_eq ((List.length_map _).trans List.length_range))
      rw [Nat.mul_one,Nat.add_comm (M * _) M]; exact Nat.add_le_add sz ih

/-- For n disjoint M-stars and positive width k, exactly M*(n-k) deletions
suffice (natural subtraction). Every width increment can save an entire star. -/
theorem star_profile (n M : Nat) (hn : 0 < n) :
    ∃ f G, AdmissibleFiling f ∧ Built .defendant G ∧
      ∀ k m, Repairable G f .plaintiff k m ↔ 0 < k ∧ M*(n-k) ≤ m := by
  let I := List.range n
  let U := List.range ((M+1)*n)
  let H := I.flatMap (star M)
  have inU {i} (hi : i ∈ I) : center M i ∈ U := by
    exact List.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (List.mem_range.mp hi) (Nat.zero_lt_succ _))
  have has := inU (i := 0) (List.mem_range.mpr hn)
  have inside : ∀ E ∈ H, E ⊆ U := by
    intro E he x hx
    obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    rcases List.mem_cons.mp hx with rfl | hx
    · exact inU hi
    · obtain rfl := List.mem_singleton.mp hx
      have lim := Nat.mul_le_mul_left (M+1) (show i+1 ≤ n from List.mem_range.mp hi)
      rw [Nat.mul_succ] at lim
      apply List.mem_range.mpr
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.succ_lt_succ (List.mem_range.mp hj)) _) lim
  obtain ⟨f,G,a,_,built,_,profile⟩ := realize_profile U (fun e ↦ List.not_mem_nil (e ▸ has)) H inside
  refine ⟨f,G,a,built,?_⟩
  intro k m
  rw [profile]
  have nd := FiniteCapacity.distinct_range n
  have size : I.length = n := List.length_range
  constructor
  · rintro ⟨T,len,⟨_,_,mem⟩,cost⟩
    let O := T.map (owner M)
    have cnt := FiniteCapacity.length_bound (nd.filter O.contains) (b := O)
      (fun _ h ↦ List.contains_iff_mem.mp (List.mem_filter.mp h).2)
    have bal := singleton_balance O I
    have os : O.length = T.length := List.length_map _
    change (I.filter O.contains).length ≤ O.length at cnt
    have low : n-k ≤ missed O (I.map (fun i ↦ [i])) := by
      have cmp := Nat.sub_le_sub_left (Nat.le_trans cnt (os ▸ len)) n
      rwa [←size,bal,Nat.add_sub_cancel_left,←bal,size] at cmp
    exact ⟨Nat.lt_of_lt_of_le (List.length_pos_of_mem mem) len,
      Nat.le_trans (Nat.mul_le_mul_left M low) (Nat.le_trans (star_lower M T I) cost)⟩
  · rintro ⟨pos,budget⟩
    let X := I.take k
    have sz : X.length = min k n := by simp [X,size]
    have count := FiniteCapacity.length_bound (nd.take (i := k)) (b := I.filter X.contains)
      (fun _ hx ↦ List.mem_filter.mpr ⟨List.mem_of_mem_take hx,List.contains_iff_mem.mpr hx⟩)
    change X.length ≤ _ at count
    have bal := singleton_balance X I
    have q := residual_upper (size ▸ bal) (sz ▸ count)
    obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (show 0 < X.length from sz ▸ Nat.lt_min.mpr ⟨pos,hn⟩)
    exact ⟨X.map (center M),by rw [List.length_map]; exact List.length_take_le ..,
      ⟨_,inU (List.mem_of_mem_take hi),List.mem_map.mpr ⟨i,hi,rfl⟩⟩,
      Nat.le_trans (star_upper M X I) (Nat.le_trans (Nat.mul_le_mul_left M q) budget)⟩

end PrecedentLean.EscapeFamilies
