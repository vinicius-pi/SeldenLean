import PrecedentLean.GraphRepair

namespace PrecedentLean.SharedRepair.Graph
open ComplexityBounds UniformDeletion

private theorem monoBits {a b : Nat} (h : a ≤ b) : natBits a ≤ natBits b := by
  have logBound : a.log2 ≤ b.log2 := by
    by_cases z : a = 0
    · subst a; exact Nat.zero_le _
    · have bp : b ≠ 0 := fun e => z (Nat.eq_zero_of_le_zero (e ▸ h))
      exact (Nat.le_log2 bp).mpr (Nat.le_trans (Nat.log2_self_le z) h)
  unfold natBits bitLen; omega

private theorem listBound {α : Type} (L : List α) (cost : α → Nat) (b : Nat)
    (bound : ∀ x ∈ L, cost x ≤ b) : listBits cost L ≤ 1+L.length*(1+b) := by
  induction L with
  | nil => simp [listBits]
  | cons x xs ih =>
    have tail := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    have head := bound _ List.mem_cons_self
    simp only [listBits,List.length_cons,Nat.succ_mul]; omega

private def L (n : Nat) := natBits n + 2
private def recordBound (n : Nat) := 8 + (n+3)*L n

private theorem recBits (n i : Nat) : caseBits natBits (record n i) ≤ recordBound n := by
  let c := record n i
  have len : c.facts.length ≤ n+2 := by
    simp only [c,record,List.length_cons,List.length_map]
    have h := List.length_filter_le (fun j => j != i) (List.range n)
    rw [List.length_range] at h; omega
  have small : ∀ x ∈ c.facts, x.id ≤ n := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | tail
    · exact Nat.zero_le _
    rcases List.mem_cons.mp tail with rfl | tail
    · exact Nat.le_refl _
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp tail
    exact Nat.le_of_lt (List.mem_range.mp (List.mem_filter.mp hj).1)
  have facts := listBound c.facts (factorBits natBits) (1+natBits n)
    (fun x hx => Nat.add_le_add_left (monoBits (small x hx)) 1)
  have grow := Nat.mul_le_mul_right (1+(1+natBits n)) len
  change 3 + listBits (factorBits natBits) c.facts + 1 + 6 ≤ _
  unfold recordBound L
  rw [show n+3 = (n+2)+1 by omega,Nat.succ_mul]
  rw [show 1+(1+natBits n) = natBits n+2 by omega] at facts grow
  have nz : 3 ≤ natBits n := by unfold natBits bitLen; omega
  omega

/-- Explicit data: two ordered dockets indexed by the same positional keys, one
common filing, and binary cap and budget. World IDs, side and layout are fixed by the format. -/
def instanceBits (n k m : Nat) (adj : Nat × Nat → Bool) :=
  let F := graphFamily n adj
  baseBits natBits (F.keys.map (F.record 0)) + baseBits natBits (F.keys.map (F.record 1)) +
    filingBits natBits (filing n) + natBits k + natBits m

theorem graph_encoding_bound (n k m : Nat) (adj : Nat × Nat → Bool) :
    instanceBits n k m adj ≤ 2*(1+(edges n adj).length*(1+recordBound n)) +
      (4+(n+1)*(2+natBits n)) + natBits k + natBits m := by
  let F := graphFamily n adj
  have docket (w : Nat) : baseBits natBits (F.keys.map (F.record w)) ≤
      1+(edges n adj).length*(1+recordBound n) := by
    apply Nat.le_trans (listBound _ _ _ (fun _ hx => ?_))
    · rw [List.length_map]; change 1+(List.range _).length*_ ≤ _; rw [List.length_range]
      exact Nat.le_refl _
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      exact recBits n _
  have factors : ∀ x ∈ (filing n).scenario, factorBits natBits x ≤ 1+natBits n := by
    intro x hx
    apply Nat.add_le_add_left (monoBits _) 1
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.zero_le _
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx; exact Nat.le_of_lt (List.mem_range.mp hj)
  have f := listBound _ _ _ factors
  have len : (filing n).scenario.length = n+1 := by simp [filing]
  rw [len,show 1+(1+natBits n) = 2+natBits n by omega] at f
  have a := docket 0
  have b := docket 1
  change baseBits _ (F.keys.map (F.record 0)) + baseBits _ (F.keys.map (F.record 1)) +
    (3 + listBits (factorBits natBits) (filing n).scenario) + _ + _ ≤ _
  omega

end PrecedentLean.SharedRepair.Graph
