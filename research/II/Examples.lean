import research.II.Edges
import research.Policy

namespace PrecedentLean.Fixtures
open CapturePolicy EpistemicGames PrecedentGames Language SharedRepair

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def p (i : Nat) : Factor Nat := ⟨i,.plaintiff⟩
def d (i : Nat) : Factor Nat := ⟨i,.defendant⟩
def pin (a b : Factor Nat) : Case Nat :=
  ⟨"",[a,b],[a],a.side,by simp,by simp [SubFactors],by simp⟩
def filing : Filing Nat := ⟨"",[p 0,p 1,d 0,d 1]⟩
def guardPair := [pin (p 0) (d 0), pin (p 0) (d 1)]
def lock := pin (d 0) (p 1)
def A : Position Nat Bool := ⟨[false,true], fun i => if i then lock :: guardPair else guardPair⟩
def B : Position Nat Bool := ⟨[false,true], fun _ => guardPair⟩
def C : Position Nat Bool := ⟨[false,true], fun _ => lock :: guardPair⟩
def game (wide : Bool) : Game Nat :=
  ⟨1,[filing],if wide then filing.scenario else [p 0,d 0,d 1],.plaintiff⟩

theorem real_change :
    Consistent (lock :: guardPair) ∧ (lock :: guardPair).Nodup ∧
    BoundedSearch.replies 1 (A.D true) filing ≠ BoundedSearch.replies 1 (B.D true) filing ∧
    done (game true) A = false ∧ possible (game true) A true 1 ∧
    done (game false) A = false ∧ possible (game false) A false 1 ∧
    legal (game false) A filing = true := by
  rw [Consistent, inconsistent_iff_pairwise_conflict]
  unfold possible
  decide

theorem merge (v : Bool) : Same (game v) A B 1 := by
  apply (Language.exact ..).mp
  cases v <;> decide

theorem outcome_insufficient :
    possible (game true) A true 1 ∧ possible (game true) C true 1 ∧
    ¬ Same (game true) A C 1 := by
  rw [← Language.exact]
  unfold possible
  decide

-- Key zero is adverse and shared. All original keys follow it in order.
def repair : Family where
  worlds := [0,1]
  inhabited := by decide
  keys := List.range 13
  distinct := FiniteCapacity.distinct_range _
  record := fun w a => (Capture.opposing :: Capture.docket (w != 0))[a]?.getD Capture.opposing
  consistent w _ := by
    rw [Consistent,inconsistent_iff_pairwise_conflict]
    cases (w != 0) <;> decide

def restored (e : List Nat) (m : Nat) (pool : List (Filing Nat) := CloudPolicy.filings) :=
  search 1 pool Capture.target .plaintiff m repair.worlds (fun w => retained repair w e)

theorem consequential :
    Eligible repair .plaintiff [0] ∧ restored [] 2 = false ∧
    restored [0] 1 = false ∧ restored [0] 2 = true ∧
    restored [0] 2 Capture.pool = false ∧
    check 1 CloudPolicy.filings Capture.target .plaintiff true 2 repair.worlds
      (fun w => retained repair w [0]) CloudPolicy.policy = true := by
  unfold Eligible
  decide

#print axioms consequential
#print axioms real_change
#print axioms merge
#print axioms outcome_insufficient
end PrecedentLean.Fixtures
