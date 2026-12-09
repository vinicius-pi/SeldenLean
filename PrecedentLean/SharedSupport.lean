import PrecedentLean.SharedRepair

namespace PrecedentLean.SharedRepair.Support
open DynamicCanavotto

/-- This extension also applies to initially inconsistent dockets. -/
def supported (keys : List Nat) (atKey : Nat → Case Nat) (r : Case Nat) :=
  keys.any fun a =>
    let c := atKey a
    decide (c.outcome = r.outcome ∧ SubFactors (oppFacts r) (oppFacts c) ∧ SubFactors c.ratio r.ratio)

private theorem supported_iff {keys atKey r} :
    supported keys atKey r = true ↔ ∃ c ∈ keys.map atKey, Subsumes c r := by
  simp only [supported,List.any_eq_true,decide_eq_true_eq,Subsumes,List.mem_map]
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨_,⟨a,ha,rfl⟩,h⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,h⟩
    exact ⟨a,ha,h⟩

def required (worlds keys : List Nat) (rec : Nat → Nat → Case Nat) (r : Case Nat) :=
  keys.filter fun a => worlds.any fun w =>
    !supported keys (rec w) r && decide (PairwiseConflict r (rec w a))

private theorem mem_required {worlds keys rec r a} : a ∈ required worlds keys rec r ↔
    a ∈ keys ∧ ∃ w ∈ worlds, supported keys (rec w) r = false ∧ PairwiseConflict r (rec w a) := by
  simp [required]

/-- Opposing-only deletion preserves every original subsumption witness. -/
theorem preserves_after_iff (W K : List Nat) (rec : Nat → Nat → Case Nat) (r : Case Nat)
    (D : List Nat) (eligible : ∀ a ∈ D, ∀ w ∈ W, (rec w a).outcome = r.outcome.flip) :
    (∀ w ∈ W, Preserves ((K.filter (fun a => a ∉ D)).map (rec w)) r) ↔ required W K rec r ⊆ D := by
  constructor
  · intro h a ha
    obtain ⟨key,w,hw,noSup,conf⟩ := mem_required.mp ha
    by_cases hd : a ∈ D
    · exact hd
    · rcases (preserves_iff _ _).mp (h w hw) with safe | ⟨_,mem,sup⟩
      · exact False.elim (safe _ (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨key,decide_eq_true hd⟩,rfl⟩) conf)
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
        have yes := supported_iff.mpr ⟨_,List.mem_map.mpr ⟨b,(List.mem_filter.mp hb).1,rfl⟩,sup⟩
        rw [noSup] at yes; cases yes
  · intro incl w hw
    apply (preserves_iff _ _).mpr
    cases h : supported K (rec w) r with
    | false =>
      left
      intro c hc conf
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
      obtain ⟨key,kept⟩ := List.mem_filter.mp ha
      exact of_decide_eq_true kept (incl (mem_required.mpr ⟨key,w,hw,h,conf⟩))
    | true =>
      obtain ⟨c,mem,sup⟩ := supported_iff.mp h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
      have keep : a ∉ D := by
        intro deleted
        have impossible := sup.1.symm.trans (eligible a deleted w hw)
        cases e : r.outcome <;> rw [e] at impossible <;> cases impossible
      exact .inr ⟨_,List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,decide_eq_true keep⟩,rfl⟩,sup⟩

theorem fixed_cost (W K : List Nat) (nd : K.Nodup) (rec : Nat → Nat → Case Nat) (r : Case Nat) (m : Nat) :
    (∃ D : List Nat, D.Nodup ∧ D.length ≤ m ∧
      (∀ a ∈ D, a ∈ K ∧ ∀ w ∈ W, (rec w a).outcome = r.outcome.flip) ∧
      ∀ w ∈ W, Preserves ((K.filter (fun a => a ∉ D)).map (rec w)) r) ↔
    (required W K rec r).length ≤ m ∧
      ∀ a ∈ required W K rec r, ∀ w ∈ W, (rec w a).outcome = r.outcome.flip := by
  constructor
  · rintro ⟨D,_,cost,ok,p⟩
    have sub := (preserves_after_iff W K rec r D (fun a ha => (ok a ha).2)).mp p
    exact ⟨Nat.le_trans (FiniteCapacity.length_bound (nd.filter _) sub) cost,fun a ha => (ok a (sub ha)).2⟩
  · rintro ⟨cost,ok⟩
    exact ⟨_,nd.filter _,cost,fun a ha => ⟨(mem_required.mp ha).1,ok a ha⟩,
      (preserves_after_iff W K rec r _ ok).mpr (fun _ ha => ha)⟩

end PrecedentLean.SharedRepair.Support
