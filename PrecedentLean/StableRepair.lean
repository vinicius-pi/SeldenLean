import PrecedentLean.SharedRepairDecision

namespace PrecedentLean.SharedRepair.Stable
open PrecedentGames ReplyObligations VerifiedSolver Search

/-- None denotes an ID that is inactive everywhere. Some [] denotes a forced deletion. -/
def Represents (F : Family) (f : Filing Nat) (s : Side) (row : Nat → Option (List Nat)) :=
  ∀ a ∈ F.keys, ∀ E, row a = some E ↔ ∃ w ∈ F.worlds, E ∈ (rows [F.record w a] f s).tail

def uncovered (row : Nat → Option (List Nat)) (T : List Nat) (a : Nat) :=
  match row a with
  | none => false
  | some E => !(E.any T.contains)

theorem collapse {F f r row} (stable : Represents F f r.outcome row) (hm : MatchesFiling f r) :
    missedKeys F r = F.keys.filter (uncovered row (r.ratio.map Factor.id)) := by
  apply List.filter_congr
  intro a ha
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨w,hw,conf⟩
    have bad := (conflict_iff_missed_row hm _).mp conf
    let H := (rows [F.record w a] f r.outcome).tail
    have someBad : ∃ E ∈ H, ¬ ∃ i ∈ E, i ∈ r.ratio.map Factor.id := by
      by_cases witness : ∃ E ∈ H, ¬ ∃ i ∈ E, i ∈ r.ratio.map Factor.id
      · exact witness
      · exact False.elim (bad (fun E he => by
          by_cases hit : ∃ i ∈ E, i ∈ r.ratio.map Factor.id
          · exact hit
          · exact False.elim (witness ⟨E,he,hit⟩)))
    obtain ⟨E,he,miss⟩ := someBad
    simp [uncovered,(stable a ha E).mpr ⟨w,hw,he⟩] at *
    exact miss
  · intro h
    cases eq : row a with
    | none => simp [uncovered,eq] at h
    | some E =>
      obtain ⟨w,hw,he⟩ := (stable a ha E).mp eq
      refine ⟨w,hw,(conflict_iff_missed_row hm _).mpr (fun hits => ?_)⟩
      obtain ⟨i,hi,inside⟩ := hits E he
      have yes := List.any_eq_true.mpr ⟨i,hi,List.contains_iff_mem.mpr inside⟩
      simp [uncovered,eq,yes] at h

theorem mandatory_row {F f r row a E} (stable : Represents F f r.outcome row)
    (hm : MatchesFiling f r) (ha : a ∈ F.keys) (active : row a = some E)
    (fixed : deletable F r.outcome a = false) (ok : Eligible F r.outcome (missedKeys F r)) :
    ∃ i ∈ E, i ∈ r.ratio.map Factor.id := by
  by_cases hit : ∃ i ∈ E, i ∈ r.ratio.map Factor.id
  · exact hit
  · exfalso
    have miss : a ∈ missedKeys F r := by
      rw [collapse stable hm]
      apply List.mem_filter.mpr
      refine ⟨ha,?_⟩
      simp only [uncovered,active,Bool.not_eq_true',Bool.eq_false_iff]
      intro yes
      obtain ⟨i,hi,mem⟩ := List.any_eq_true.mp yes
      exact hit ⟨i,hi,List.contains_iff_mem.mp mem⟩
    have yes : deletable F r.outcome a = true :=
      List.all_eq_true.mpr (fun w hw => decide_eq_true ((ok a miss).2 w hw))
    rw [fixed] at yes; contradiction

def singletonRows (label : Nat → Option Nat) (a : Nat) := (label a).map (fun i => [i])

def unselected (label : Nat → Option Nat) (T : List Nat) (a : Nat) :=
  (label a).any fun i => !T.contains i

theorem singleton_cost {F f r label} (stable : Represents F f r.outcome (singletonRows label))
    (hm : MatchesFiling f r) :
    (missedKeys F r).length = F.keys.countP (unselected label (r.ratio.map Factor.id)) := by
  rw [collapse stable hm,List.countP_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro a _
  cases e : label a <;> simp [uncovered,singletonRows,unselected,e]

/-- Selecting an unused factor saves exactly its active occurrence multiplicity. -/
theorem marginal (keys T : List Nat) (label : Nat → Option Nat) (i : Nat) (fresh : i ∉ T) :
    keys.countP (unselected label (i::T)) + keys.countP (fun a => decide (label a = some i)) =
    keys.countP (unselected label T) := by
  induction keys with
  | nil => rfl
  | cons a keys ih =>
    simp only [List.countP_cons]
    have cell : (if unselected label (i::T) a then 1 else 0) +
        (if decide (label a = some i) then 1 else 0) =
        (if unselected label T a then 1 else 0) := by
      cases e : label a with
      | none => simp only [unselected,e,Option.any_none,reduceCtorEq,decide_false]; rfl
      | some j =>
        unfold unselected
        rw [e]
        simp only [Option.any_some,List.contains_cons,Option.some.injEq]
        by_cases h : j = i
        · subst j
          have neg : T.contains i = false := Bool.eq_false_iff.mpr (fun v => fresh (List.contains_iff_mem.mp v))
          have self : (i == i) = true := beq_iff_eq.mpr rfl
          simp only [neg,self,Bool.true_or,decide_true]; rfl
        · have ne' : (j == i) = false := Bool.eq_false_iff.mpr (fun x => h (beq_iff_eq.mp x))
          simp only [ne',Bool.false_or,h,decide_false,Bool.false_eq_true,ite_false,Nat.add_zero]
    omega

end PrecedentLean.SharedRepair.Stable
