/-!
Two facts about lists. Lean's core library has both, with proofs that use the axiom of choice.
Nothing else in this library needs it, so here they are without.
-/

namespace Selden

theorem length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {L M : List α}, L.Nodup → L ⊆ M → L.length ≤ M.length
  | [], _, _, _ => Nat.zero_le _
  | a :: L, M, once, sub => by
    obtain ⟨new, once⟩ := List.nodup_cons.mp once
    have rest : L ⊆ M.filter (· ≠ a) := fun x hx ↦
      List.mem_filter.mpr ⟨sub (List.mem_cons_of_mem _ hx), decide_eq_true fun e ↦ new (e ▸ hx)⟩
    have shorter : (M.filter (· ≠ a)).length < M.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨a, sub List.mem_cons_self, by simp⟩
    exact Nat.lt_of_le_of_lt (length_le_of_subset once rest) shorter

theorem nodup_range : ∀ n : Nat, (List.range n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    rw [List.range_succ]
    refine List.nodup_append.mpr ⟨nodup_range n, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
    exact List.mem_singleton.mp hb ▸ Nat.ne_of_lt (List.mem_range.mp ha)

end Selden
