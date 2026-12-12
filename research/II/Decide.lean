import research.II.Power
/-! A second executable decision procedure. It traverses the critical edges
of the original game directly, with no reliance on a candidate partition. -/
namespace PrecedentLean.Language
open PrecedentGames CapturePolicy
variable {α ι : Type} [DecidableEq α]
variable (G : Game α) (X Y : Position α ι)

def signAt (m : Nat) := search G.k G.P G.q G.s m X.W X.D
def succeeds (f : Filing α) (m : Nat) :=
  legal G X f && (obs G X f).eraseDups.all (fun r => signAt G (step G X f r) m)

theorem sign_exact (m : Nat) (v : Bool) : signAt G X m = v ↔ possible G X v m :=
  ⟨fun h => tree_complete _ _ _ _ _ _ _ _ h,fun h => check_sound _ _ _ _ _ _ _ _ _ h⟩

theorem succeeds_exact (f : Filing α) (m : Nat) :
    succeeds G X f m = true ↔ winning G X f m := by
  simp only [succeeds,winning,Bool.and_eq_true,List.all_eq_true,List.mem_eraseDups,sign_exact]

def subsumes (v : Bool) : Nat → Position α ι → Position α ι → Bool
  | 0, A, B => !(signAt G A 0 == v) || signAt G B 0 == v
  | m+1, A, B =>
    if v then
      done G B || (!done G A && G.P.all fun f =>
        !succeeds G A f m || (legal G B f && (obs G B f).eraseDups.all fun r =>
          (obs G A f).contains r && subsumes v m (step G A f r) (step G B f r)))
    else
      signAt G A (m+1) || (!done G B && G.P.all fun f =>
        !legal G B f || (legal G A f && (obs G A f).eraseDups.all fun r =>
          signAt G (step G A f r) m || ((obs G B f).contains r &&
            subsumes v m (step G A f r) (step G B f r))))

private theorem impl (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide
private theorem impl' (a b : Bool) : (a || b) = true ↔ (a = false → b = true) := by
  cases a <;> cases b <;> decide

theorem subsumes_exact (v : Bool) (m : Nat) :
    subsumes G v m X Y = true ↔ Sim G v m X Y := by
  induction m generalizing X Y with
  | zero => simp only [subsumes,Sim,impl,beq_iff_eq,sign_exact]
  | succ m ih =>
    cases v with
    | true =>
      simp only [subsumes,Sim,↓reduceIte]
      rw [Bool.or_eq_true]
      simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,List.mem_eraseDups,impl,succeeds_exact,
        List.contains_iff_mem,ih]
    | false =>
      simp only [subsumes,Sim,Bool.false_eq_true,↓reduceIte,impl',Bool.not_eq_false',Bool.and_eq_true,
        Bool.not_eq_true',List.all_eq_true,List.mem_eraseDups,List.contains_iff_mem,ih,sign_exact]

def equivalent (m : Nat) :=
  [true,false].all fun v => subsumes G v m X Y && subsumes G v m Y X

theorem certified (m : Nat) : equivalent G X Y m = true ↔ Same G X Y m := by
  simp only [equivalent,structural,List.all_eq_true,Bool.and_eq_true,subsumes_exact]
  exact ⟨fun h v => h v (by cases v <;> simp),fun h v _ => h v⟩

theorem different (m : Nat) (h : equivalent G X Y m = false) :
    ∃ p : Probe α m, separate G X Y m = some p ∧ run G X p.1 m p.2 ≠ run G Y p.1 m p.2 := by
  cases e : separate G X Y m with
  | none => exact False.elim (Bool.false_ne_true
      (h.symm.trans ((certified ..).mpr ((exact ..).mp e))))
  | some p => exact ⟨p,rfl,witness _ _ _ e⟩

#print axioms certified
#print axioms different
end PrecedentLean.Language
