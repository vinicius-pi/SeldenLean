import PrecedentLean.DeadlockEscapeFPT

namespace PrecedentLean.SharedRepair
open PrecedentGames BoundedWidthGames DeadlockEscapeFPT ReplyObligations DynamicCanavotto

/-- The key list fixes occurrence order. Distinct keys may denote equal cases.
A reading can change facts or outcome. -/
structure Family where
  worlds : List Nat
  inhabited : worlds ≠ []
  keys : List Nat
  distinct : keys.Nodup
  record : Nat → Nat → Case Nat
  consistent : ∀ w ∈ worlds, Consistent (keys.map (record w))

def retained (F : Family) (w : Nat) (D : List Nat) :=
  (F.keys.filter (fun a => a ∉ D)).map (F.record w)

def Eligible (F : Family) (s : Side) (D : List Nat) :=
  ∀ a ∈ D, a ∈ F.keys ∧ ∀ w ∈ F.worlds, (F.record w a).outcome = s.flip

def missedKeys (F : Family) (r : Case Nat) :=
  F.keys.filter (fun a => F.worlds.any (fun w => decide (PairwiseConflict r (F.record w a))))

theorem mem_missed {F r a} : a ∈ missedKeys F r ↔ a ∈ F.keys ∧
    ∃ w ∈ F.worlds, PairwiseConflict r (F.record w a) := by
  simp [missedKeys]

theorem retained_mem {F w D c} : c ∈ retained F w D ↔
    ∃ a ∈ F.keys, a ∉ D ∧ F.record w a = c := by
  simp [retained, and_assoc]

theorem retained_consistent {F w D} (hw : w ∈ F.worlds) : Consistent (retained F w D) := by
  intro bad
  have incl {c} (hc : c ∈ retained F w D) : c ∈ F.keys.map (F.record w) := by
    obtain ⟨a,ha,_,rfl⟩ := retained_mem.mp hc
    exact List.mem_map.mpr ⟨a,ha,rfl⟩
  obtain ⟨a,ha,b,hb,h⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
  exact F.consistent w hw ((inconsistent_iff_pairwise_conflict _).mpr ⟨a,incl ha,b,incl hb,h⟩)

/-- Every retained occurrence contributes exactly the same zero or one historical
row as before the deletion. The first row is the immutable filing side. -/
theorem retained_rows (F : Family) (w D f s) :
    rows (retained F w D) f s = sideIds f s ::
      (F.keys.filter (fun a => a ∉ D)).flatMap (fun a => (rows [F.record w a] f s).tail) := by
  unfold retained
  generalize F.keys.filter (fun a => decide (a ∉ D)) = L
  induction L with
  | nil => rfl
  | cons a L ih =>
    change sideIds f s :: _ = sideIds f s :: _
    congr 1
    have tail := congrArg List.tail ih
    simp only [rows,List.map_cons,List.filter_cons,List.flatMap_cons] at tail ⊢
    split <;> simp_all

theorem conflict_iff_missed_row {f r} (hm : MatchesFiling f r) (c : Case Nat) :
    PairwiseConflict r c ↔ ¬ VerifiedSolver.Hits (r.ratio.map Factor.id)
      ((rows [c] f r.outcome).tail) := by
  have immutable := (safe_iff_hits [] f r hm).mp (by simp)
  have side := immutable _ List.mem_cons_self
  have eqv := safe_iff_hits [c] f r hm
  constructor
  · intro conflict hits
    apply (eqv.mpr ?_) c List.mem_cons_self conflict
    intro E he
    exact (List.mem_cons.mp he).elim (fun eq => eq ▸ side) (hits E)
  · intro h
    by_cases conflict : PairwiseConflict r c
    · exact conflict
    · exact False.elim (h (fun E he => eqv.mp (by simpa using conflict) E
        (List.mem_cons_of_mem _ he)))

theorem legal_after_iff {F : Family} {f r k} (matchF : MatchesFiling f r)
    (width : r.ratio.length ≤ k) (D : List Nat) :
    (∀ w ∈ F.worlds, LegalReplyBounded k (retained F w D) f r) ↔ missedKeys F r ⊆ D := by
  constructor
  · intro ok a ha
    obtain ⟨hk,w,hw,conf⟩ := mem_missed.mp ha
    by_cases hd : a ∈ D
    · exact hd
    · exact False.elim ((WidthOne.cons_iff (retained_consistent hw) r).mp (ok w hw).1.2
        _ (retained_mem.mpr ⟨a,hk,hd,rfl⟩) conf)
  · intro incl w hw
    refine ⟨⟨matchF,(WidthOne.cons_iff (retained_consistent hw) r).mpr ?_⟩,width⟩
    rintro c hc conf
    obtain ⟨a,ha,nd,rfl⟩ := retained_mem.mp hc
    exact nd (incl (mem_missed.mpr ⟨ha,w,hw,conf⟩))

def SharedRepairable (F : Family) (f : Filing Nat) (s : Side) (k m : Nat) :=
  ∃ r D, r.outcome = s ∧ Eligible F s D ∧ D.Nodup ∧ D.length ≤ m ∧
    ∀ w ∈ F.worlds, LegalReplyBounded k (retained F w D) f r

theorem budget_iff (F : Family) (f s k m) :
    SharedRepairable F f s k m ↔ ∃ r : Case Nat, r.outcome = s ∧ MatchesFiling f r ∧
      r.ratio.length ≤ k ∧ Eligible F s (missedKeys F r) ∧ (missedKeys F r).length ≤ m := by
  constructor
  · rintro ⟨r,D,hs,elig,_,budget,ok⟩
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ F.inhabited
    have h := ok w hw
    have sub := (legal_after_iff h.1.1 h.2 D).mp ok
    exact ⟨r,hs,h.1.1,h.2,fun a ha => elig a (sub ha),
      Nat.le_trans (FiniteCapacity.length_bound (F.distinct.filter _) sub) budget⟩
  · rintro ⟨r,hs,hm,cap,elig,cost⟩
    exact ⟨r,missedKeys F r,hs,elig,F.distinct.filter _,cost,
      (legal_after_iff hm cap _).mpr (fun _ h => h)⟩

end PrecedentLean.SharedRepair
