import PrecedentLean.SharedRepair

namespace PrecedentLean.SharedRepair.Search
open DeadlockEscapeFPT

inductive Action where
  | cite (factor : Nat)
  | drop (key : Nat)
deriving DecidableEq, Repr

def cites : Action → Bool | .cite _ => true | .drop _ => false
abbrev Plan := List Action
abbrev Rows := List (List Action)

def Fits (k m : Nat) (H : Rows) (P : Plan) :=
  P.countP cites ≤ k ∧ P.countP (fun a => !cites a) ≤ m ∧
    ∀ E ∈ H, ∃ a ∈ E, a ∈ P

def rest (a : Action) (H : Rows) := H.filter (fun E => a ∉ E)
def spend (k m : Nat) : Action → Nat × Nat
  | .cite _ => (k-1,m)
  | .drop _ => (k,m-1)
def allowed (k m : Nat) : Action → Bool
  | .cite _ => decide (0 < k)
  | .drop _ => decide (0 < m)

private theorem extend {k m E H a P} (ha : a ∈ E) (ok : allowed k m a = true)
    (fit : Fits (spend k m a).1 (spend k m a).2 (rest a H) P) :
    Fits k m (E::H) (a::P) := by
  obtain ⟨width,cost,hit⟩ := fit
  refine ⟨?_,?_,?_⟩
  · cases a <;> simp_all [allowed, spend, cites, List.countP_cons] <;> omega
  · cases a <;> simp_all [allowed, spend, cites] <;> omega
  · intro row h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨a,ha,List.mem_cons_self⟩
    by_cases mem : a ∈ row
    · exact ⟨a,mem,List.mem_cons_self⟩
    obtain ⟨b,hb,hP⟩ := hit row (List.mem_filter.mpr ⟨h,decide_eq_true mem⟩)
    exact ⟨b,hb,List.mem_cons_of_mem _ hP⟩

private theorem extract_action {a : Action} {P : Plan} (mem : a ∈ P) :
    ∃ Q : Plan, (∀ p : Action → Bool, P.countP p = (a::Q).countP p) ∧
      ∀ b ∈ P, b ≠ a → b ∈ Q := by
  induction P with
  | nil => cases mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | hm
    · exact ⟨xs,fun _ => rfl,fun b hb ne => (List.mem_cons.mp hb).resolve_left ne⟩
    · obtain ⟨Q,count,keep⟩ := ih hm
      refine ⟨x::Q,?_,?_⟩
      · intro p
        simp only [List.countP_cons] at count ⊢
        rw [count p]; omega
      · intro b hb ne
        exact (List.mem_cons.mp hb).elim (fun eq => eq ▸ List.mem_cons_self)
          (fun m => List.mem_cons_of_mem _ (keep b m ne))

private theorem peel {k m E H P} (fit : Fits k m (E::H) P) :
    ∃ a ∈ E, allowed k m a = true ∧
      ∃ Q, Fits (spend k m a).1 (spend k m a).2 (rest a H) Q := by
  obtain ⟨width,cost,hit⟩ := fit
  obtain ⟨a,ha,mem⟩ := hit E List.mem_cons_self
  obtain ⟨Q,count,keep⟩ := extract_action mem
  have w := count cites
  have d := count (fun a => !cites a)
  refine ⟨a,ha,?_,Q,?_,?_,?_⟩
  · cases a <;> simp_all [cites,allowed,List.countP_cons] <;> omega
  · cases a <;> simp_all [cites,spend,List.countP_cons] <;> omega
  · cases a <;> simp_all [cites,spend,List.countP_cons] <;> omega
  · intro row hr
    obtain ⟨h,absent⟩ := List.mem_filter.mp hr
    obtain ⟨b,hb,memB⟩ := hit row (List.mem_cons_of_mem _ h)
    have ne : b ≠ a := fun eq => of_decide_eq_true absent (eq ▸ hb)
    exact ⟨b,hb,keep b memB ne⟩

abbrev Result := Option Plan × Nat

/-- The node counter includes each enabled child visited up to the first answer. -/
private def visit (child : Action → Result) : List Action → Result
  | [] => (none,0)
  | a::as =>
    let (answer,n) := child a
    match answer with
    | some p => (some (a::p),n)
    | none =>
      let (answer',t) := visit child as
      (answer',n+t)

private theorem visit_some {f : Action → Result} {E P} (h : (visit f E).1 = some P) :
    ∃ a ∈ E, ∃ Q, (f a).1 = some Q ∧ P = a::Q := by
  induction E with
  | nil => cases h
  | cons a E ih =>
    cases eq : (f a).1 with
    | some Q => simp only [visit,eq,Option.some.injEq] at h; exact ⟨a,List.mem_cons_self,Q,eq,h.symm⟩
    | none =>
      obtain ⟨b,hb,Q,ans,rfl⟩ := ih (by simpa only [visit,eq] using h)
      exact ⟨b,List.mem_cons_of_mem _ hb,Q,ans,rfl⟩

private theorem visit_found {f : Action → Result} {E} (h : ∃ a ∈ E, ∃ Q, (f a).1 = some Q) :
    ∃ P, (visit f E).1 = some P := by
  induction E with
  | nil => obtain ⟨_,e,_⟩ := h; cases e
  | cons a E ih =>
    cases eq : (f a).1 with
    | some Q => exact ⟨a::Q,by simp [visit,eq]⟩
    | none =>
      obtain ⟨b,hb,Q,ok⟩ := h
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [eq] at ok; cases ok
      · obtain ⟨P,hP⟩ := ih ⟨b,hb,Q,ok⟩
        exact ⟨_,by simpa only [visit,eq] using hP⟩

def run : Nat → Nat → Nat → Rows → Result
  | _,_,_,[] => (some [],1)
  | 0,_,_,_::_ => (none,1)
  | fuel+1,k,m,E::H =>
    let (ans,n) := visit (fun a =>
      run fuel (spend k m a).1 (spend k m a).2 (rest a H)) (E.filter (allowed k m))
    (ans,1+n)

theorem sound {fuel k m H P} (ok : (run fuel k m H).1 = some P) : Fits k m H P := by
  induction fuel generalizing k m H P with
  | zero => cases H with
    | nil => cases ok; simp [Fits]
    | cons => cases ok
  | succ n ih => cases H with
    | nil => cases ok; simp [Fits]
    | cons E H =>
      obtain ⟨a,ha,Q,ans,rfl⟩ := visit_some (f := fun a =>
        run n (spend k m a).1 (spend k m a).2 (rest a H)) ok
      exact extend (List.mem_filter.mp ha).1 (List.mem_filter.mp ha).2 (ih ans)

theorem complete {fuel k m H P} (enough : k+m ≤ fuel) (fit : Fits k m H P) :
    ∃ Q, (run fuel k m H).1 = some Q := by
  induction fuel generalizing k m H P with
  | zero => cases H with
    | nil => exact ⟨[],rfl⟩
    | cons E H =>
      obtain ⟨a,_,ok,_⟩ := peel fit
      exfalso
      cases a <;> simp [allowed] at ok <;> omega
  | succ n ih => cases H with
    | nil => exact ⟨[],rfl⟩
    | cons E H =>
      obtain ⟨a,ha,ok,_,sub⟩ := peel fit
      have smaller : (spend k m a).1 + (spend k m a).2 ≤ n := by
        cases a <;> simp_all [spend,allowed] <;> omega
      exact visit_found (f := fun a => run n (spend k m a).1 (spend k m a).2 (rest a H))
        ⟨a,List.mem_filter.mpr ⟨ha,ok⟩,ih smaller sub⟩

private theorem visit_cost (f : Action → Result) (L : List Action) (b : Nat)
    (bounds : ∀ a ∈ L, (f a).2 ≤ b) : (visit f L).2 ≤ L.length*b := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons a L ih =>
    have head := bounds a List.mem_cons_self
    have tail := ih (fun x hx => bounds x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (L.length*b) b]
    cases e : (f a).1 with
    | some P => simpa only [visit,e] using Nat.le_add_right_of_le (k := L.length*b) head
    | none => simpa only [visit,e] using Nat.add_le_add head tail

theorem node_bound (b fuel k m H) (arity : ∀ E ∈ H, List.length E ≤ b) :
    (run fuel k m H).2 ≤ geomSum b fuel := by
  induction fuel generalizing k m H with
  | zero => cases H <;> exact Nat.le_refl _
  | succ n ih => cases H with
    | nil => exact Nat.le_add_right _ _
    | cons E H =>
      apply Nat.add_le_add_left _ 1
      apply Nat.le_trans (visit_cost _ _ _ (fun a _ => ih _ _ _ (fun e he =>
        arity e (List.mem_cons_of_mem _ (List.mem_filter.mp he).1))))
      exact Nat.mul_le_mul_right _ (Nat.le_trans (List.length_filter_le ..) (arity E List.mem_cons_self))

end PrecedentLean.SharedRepair.Search
