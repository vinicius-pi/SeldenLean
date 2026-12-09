import PrecedentLean.StructuralDichotomies
import PrecedentLean.ContinuationChecks
import PrecedentLean.RepairRecovery
import PrecedentLean.SharedSupport

namespace PrecedentLeanTest.UnifiedPremises
open PrecedentLean PrecedentGames BoundedWidthGames VerifiedSolver ReplyObligations
open SharedRepair StructuralDichotomies

private abbrev f := UniformDeletion.filing 2
private abbrev p (i : Nat) : Factor Nat := ⟨i,.plaintiff⟩
private def pick (i : Nat) (h : i < 2) : Case Nat where
  name := f.id
  facts := f.scenario
  outcome := .plaintiff
  ratio := [p i]
  ratio_nonempty := by intro eq; cases eq
  ratio_in_facts := fun _ h' ↦ List.mem_singleton.mp h' ▸
    List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.mpr h))
  ratio_polarity := fun _ h' ↦ List.mem_singleton.mp h' ▸ rfl
private abbrev r := pick 0 (by decide)
private abbrev g := oneRecord 2 (by decide)

/-- Two actual defendant records across readings have incompatible singleton gaps. The same
plaintiff ruling is legal after dropping their shared ID and needs restoration beforehand. -/
theorem restoration_joint :
    MatchesFiling f r ∧ r.ratio.length ≤ 1 ∧ [0] ⊆ g.keys ∧
    Eligible g .plaintiff [0] ∧
    (∀ w ∈ g.worlds, LegalReplyBounded 1 (retained g w [0]) f r) ∧
    (∀ w ∈ g.worlds, Hits [0] (rows (retained g w [0]) f .plaintiff)) ∧
    [] ∉ Restoration.residual g f .plaintiff [0] [0] ∧
    ([] ≠ Restoration.residual g f .plaintiff [0] [0]) ∧
    (∀ w ∈ g.worlds, ∀ a ∈ g.keys, ∀ E ∈ (rows [g.record w a] f .plaintiff).tail,
      E.length = 1) ∧ SharedRepairable g f .plaintiff 1 1 ∧ ¬ SharedRepairable g f .plaintiff 1 0 := by
  refine ⟨⟨rfl,rfl⟩,by decide,?_,?_,?_,?_,by decide,by decide,?_,?_,?_⟩
  · intro a h; exact List.mem_singleton.mp h ▸ List.mem_cons_self
  · intro a ha; exact List.mem_singleton.mp ha ▸ ⟨List.mem_cons_self,fun _ _ ↦ rfl⟩
  · apply (legal_after_iff (show MatchesFiling f r from ⟨rfl,rfl⟩) (Nat.le_refl 1) _).mpr
    intro a h; exact (mem_missed.mp h).1
  · intro w hw; intro E he; change E ∈ [[0,1]] at he
    obtain rfl := List.mem_singleton.mp he; exact ⟨0,by decide,by decide⟩
  · decide
  · exact (one_record_budget ..).mpr (.inr ⟨by decide,by decide⟩)
  · intro h; have bad := (one_record_budget ..).mp h; omega

/-- One globally fixed record is opposing and active in world zero and same-side in world one.
Both readings interpret precisely the same pro-plaintiff facts. -/
private def sameSide (empty : Bool) : Case Nat where
  name := String.ofList []
  facts := if empty then [p 0,p 1,p 2,⟨0,.defendant⟩] else [p 1,p 2,⟨0,.defendant⟩]
  outcome := .plaintiff
  ratio := [p 2]
  ratio_nonempty := by decide
  ratio_in_facts := by intro x h; obtain rfl := List.mem_singleton.mp h; cases empty <;> decide
  ratio_polarity := fun _ h ↦ List.mem_singleton.mp h ▸ rfl

private def mixed (empty : Bool) : Family where
  worlds := [0,1]
  inhabited := by decide
  keys := [0]
  distinct := by decide
  record w _ := if w=0 then UniformDeletion.record 2 (if empty then 3 else 0) else sameSide empty
  consistent w _ := by
    intro h
    obtain ⟨a,ha,b,hb,conf⟩ := (inconsistent_iff_pairwise_conflict _).mp h
    obtain rfl := List.mem_singleton.mp ha; obtain rfl := List.mem_singleton.mp hb
    have impossible (s : Side) : s ≠ s.flip := by cases s <;> decide
    exact impossible _ conf.1

private def lab (_ : Nat) : Option Nat := some 0

private theorem mixed_shared (b : Bool) : SharedProFacts (mixed b) .plaintiff := by
  intro a ha v hv w hw i
  obtain rfl := List.mem_singleton.mp ha
  have mem (L : Scenario Nat) : (⟨i,.plaintiff⟩ : Factor Nat) ∈ L ↔
      ⟨i,.plaintiff⟩ ∈ L.forSide .plaintiff :=
    ⟨fun h ↦ List.mem_filter.mpr ⟨h,rfl⟩,fun h ↦ (List.mem_filter.mp h).1⟩
  rw [mem,mem ((mixed b).record w 0).facts]
  simp only [mixed,List.mem_cons,List.not_mem_nil,or_false] at hv hw
  rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;> cases b <;>
    first | rfl | simp [mixed,sameSide,UniformDeletion.record,p,Scenario.forSide,
      List.range_succ,or_comm,or_assoc]

theorem mandatory_joint :
    SharedProFacts (mixed false) .plaintiff ∧ StableGaps (mixed false) f .plaintiff ∧
    Stable.Represents (mixed false) f .plaintiff (Stable.singletonRows lab) ∧
    SingletonLabels (mixed false) f .plaintiff lab ∧
    (Stable.singletonRows lab 0 = some [0]) ∧ 0 ∈ (mixed false).keys ∧
    Search.deletable (mixed false) .plaintiff 0 = false ∧
    Eligible (mixed false) .plaintiff (missedKeys (mixed false) r) ∧
    (gapsAt (mixed false) f .plaintiff 0).head? = some [0] ∧
    SharedProFacts (mixed true) .plaintiff ∧ StableGaps (mixed true) f .plaintiff ∧
    (gapsAt (mixed true) f .plaintiff 0).head? = some [] ∧
    ¬ Eligible (mixed true) .plaintiff [0] := by
  refine ⟨mixed_shared _,shared_gap (mixed_shared _),?_,?_,rfl,by decide,by decide,?_,
    by decide,mixed_shared _,shared_gap (mixed_shared _),by decide,?_⟩
  · intro a ha E; obtain rfl := List.mem_singleton.mp ha
    change some [0] = some E ↔ ∃ w ∈ [0,1], E ∈ (rows [(mixed false).record w 0] f .plaintiff).tail
    constructor
    · rintro ⟨⟩; exact ⟨0,by decide,by decide⟩
    · rintro ⟨w,hw,he⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact congrArg some (List.mem_singleton.mp he).symm
      · obtain rfl := List.mem_singleton.mp hw; cases he
  · intro a ha; obtain rfl := List.mem_singleton.mp ha; decide
  · intro a ha; change a ∈ [] at ha; cases ha
  · intro elig
    have bad := (elig 0 List.mem_cons_self).2 1 (by decide); cases bad

theorem operational_joint :
    let actions : Search.Rows := [[.cite 0],[.drop 1]]
    let plan : Search.Plan := [.cite 0,.drop 1]
    Search.Fits 1 1 actions plan ∧
      (Search.run 2 1 1 actions).1 = some plan ∧ 1+1 ≤ 2 ∧
      (∀ E ∈ actions, E.length ≤ 1) ∧
      Search.repair (duplicates 2) f .plaintiff 1 2 = some ([0,1],[0]) ∧
      Search.repair (duplicates 2) f .plaintiff 1 1 = none := by
  exact ⟨by unfold Search.Fits; decide,by decide,by decide,by decide,ContinuationChecks.emitted_repair.1,
    ContinuationChecks.emitted_repair.2.1⟩

theorem ordinary_boundaries :
    0 < 2 ∧ 1 < 2 ∧ (oneRecord 1 (by decide)).worlds = [0] ∧
    (UniformDeletion.filing 0).scenario.forSide .plaintiff = [] ∧
    0 < 1 ∧ [0,1].Nodup ∧ 2 ∉ [0,1] ∧ ([0,1] : List Nat) ≠ [] ∧
    ([0,2] : List Nat).Sublist [0,1,2] ∧ ([3,2,1] : List Nat).Pairwise (· ≥ ·) := by
  exact ⟨by decide,by decide,rfl,rfl,by decide,by decide,by decide,by decide,
    .cons_cons _ (.cons _ (.refl _)),by decide⟩

private theorem reflexiveProfile (D : CaseBase Nat) (k P q s) : CapturePolicy.SameProfile k P q s D D :=
  ⟨Iff.rfl,fun _ _ _ ↦ Iff.rfl⟩

/-- Two live readings, an actual observed width-one reply, a successful nonterminal capture
certificate, and two separate worlds supporting policy transfer. -/
theorem capture_joint :
    let W := [false,true]
    let D := StructuralDichotomies.Probe.docket
    let f := StructuralDichotomies.Probe.info
    let r := StructuralDichotomies.Probe.observed false
    let P := [StructuralDichotomies.Probe.target]
    r ∈ CapturePolicy.reachable 1 W D f ∧
    LegalReplyBounded 1 (D false) f r ∧ Consistent (r::D false) ∧
    (∀ w, w ∈ W ↔ w ∈ W) ∧
    (∀ w ∈ W, CapturePolicy.SameProfile 1 P f.scenario .plaintiff (D w) (D w)) ∧
    (∀ w, EpistemicGames.After 1 (· ∈ W) D f r w ↔ EpistemicGames.After 1 (· ∈ W) D f r w) ∧
    (∀ w, EpistemicGames.After 1 (· ∈ W) D f r w →
      CapturePolicy.SameProfile 1 P f.scenario .plaintiff (r::D w) (r::D w)) ∧
    CapturePolicy.check 1 (EpistemicGames.Capture.probe :: EpistemicGames.Capture.pool)
      EpistemicGames.Capture.target .plaintiff true 2 W EpistemicGames.Capture.docket
      (CapturePolicy.tree 1 (EpistemicGames.Capture.probe :: EpistemicGames.Capture.pool) 2 W
        EpistemicGames.Capture.docket) = true ∧
    CapturePolicy.search 1 (EpistemicGames.Capture.probe :: EpistemicGames.Capture.pool)
      EpistemicGames.Capture.target .plaintiff 2 W EpistemicGames.Capture.docket = true := by
  dsimp only
  have legal : LegalReplyBounded 1 (Probe.docket false) Probe.info (Probe.observed false) :=
    BoundedSearch.replies_exact.mp (by rw [(Probe.unique_probes false).2]; exact List.mem_cons_self)
  exact ⟨CapturePolicy.reachable_exact.mpr ⟨false,by decide,legal⟩,legal,legal.1.2,
    fun _ ↦ Iff.rfl,fun _ _ ↦ reflexiveProfile ..,fun _ ↦ Iff.rfl,fun _ _ ↦ reflexiveProfile ..,
    ContinuationChecks.capture_fixtures.2.2.1,by decide⟩

private def countdown : ReachGame Nat Bool :=
  ⟨[false,true],(· = 0),fun x a y ↦ if a then y+1=x else y=x⟩

theorem contraction_joint :
    (∀ x, ∀ a ∈ countdown.actions, countdown.step x a x ∨ ∀ y, countdown.step x a y → y < x) ∧
    countdown.Wins 1 1 ∧ ¬countdown.goal 1 ∧ countdown.step 1 false 1 := by
  refine ⟨?_,.inr ⟨true,by decide,⟨0,rfl⟩,?_⟩,(by change ¬1=0; decide),rfl⟩
  · intro x a _; cases a
    · exact .inl rfl
    · exact .inr (fun y h ↦ by change y+1=x at h; omega)
  · intro y h; change y+1=1 at h; change y=0; omega

theorem selection_joint :
    ([3,1] : List Nat).Sublist [3,2,1] ∧ ([3,2,1] : List Nat).Pairwise (· ≥ ·) ∧
    ([3,1] : List Nat).length ≤ 2 ∧ ([0,1,2] : List Nat).Nodup ∧
    ([0,1,0,1,0,2] : List Nat) ⊆ [0,1,2] ∧ ([2,2] : List Nat).length ≤ 2 ∧
    (∀ x, x ∈ ([0] : List Nat) ↔ x ∈ r.ratio.map Factor.id) ∧
    topFactors [0,1,2] [0,1,0,1,0,2] 2 = [0,1] := by
  refine ⟨.cons_cons _ (.cons _ (.refl _)),by decide,by decide,by decide,by decide,by decide,fun _ ↦ Iff.rfl,by
      unfold topFactors
      rw [List.mergeSort_of_pairwise (by decide)]
      rfl⟩

private def solo := oneRecord 1 (by decide)
private abbrev f1 := UniformDeletion.filing 1
theorem shared_restore_joint :
    SharedProFacts solo .plaintiff ∧
      SharedRepairable solo f1 .plaintiff 1 1 ∧
      (∃ b, SharedRepairable solo f1 .plaintiff b 0) ∧
      (∀ w ∈ solo.worlds, ∀ a ∈ solo.keys, [] ∉ (rows [solo.record w a] f1 .plaintiff).tail) := by
  refine ⟨?_,(one_record_budget ..).mpr (.inl (by decide)),⟨1,(one_record_budget ..).mpr (.inl (by decide))⟩,?_⟩
  · intro _ _ v hv w hw i
    obtain rfl := List.mem_singleton.mp hv; obtain rfl := List.mem_singleton.mp hw; rfl
  · decide

theorem append_joint :
    ∃ (F : UniformReadings.ReadingFamily Nat) (q : Filing Nat) (c : Nat → Case Nat)
      (ok : ∀ w ∈ F.readings, Consistent (c w :: F.docket w)),
      F.readings.length = 1 ∧ Append.Stable F c q .plaintiff ∧
      (∀ b, Append.width F q .plaintiff b ↔ 1 ≤ b) ∧
      (∀ b, Append.width (Append.extend F c ok) q .plaintiff b ↔ 2 ≤ b) := by
  obtain ⟨F,q,c,ok,size,_,_,_,base,new⟩ := Append.sharp_contested 1 1 (by decide) (by decide)
  have one : ∃ w, F.readings = [w] := by
    cases h : F.readings with
    | nil => rw [h] at size; cases size
    | cons w xs =>
      refine ⟨w,?_⟩; rw [h] at size
      have l : xs.length = 0 := by simp only [List.length_cons] at size; omega
      obtain rfl := List.length_eq_zero_iff.mp l; rfl
  obtain ⟨w,eq⟩ := one
  exact ⟨F,q,c,ok,size,Append.stable_one eq,base,new⟩
theorem strict_shared_restoration :
    SharedProFacts (alignment false) .plaintiff ∧
    SharedRepairable (alignment false) f .plaintiff 1 1 ∧
    ¬ SharedRepairable (alignment false) f .plaintiff 1 0 ∧
    SharedRepairable (alignment false) f .plaintiff 2 0 := by
  refine ⟨fun _ _ _ _ _ _ _ ↦ Iff.rfl,(alignment_width_one false 1).mpr (by decide),
    fun h ↦ (by decide : ¬ _) ((alignment_width_one false 0).mp h),?_⟩
  apply (Search.solve_exact ..).mp
  exact ⟨[.cite 0,.cite 1],by decide⟩

theorem support_cost_joint :
    let F := g
    F.keys.Nodup ∧ (∀ a ∈ [0], ∀ w ∈ F.worlds, (F.record w a).outcome = r.outcome.flip) ∧
    Support.required F.worlds F.keys F.record r = [0] := by
  exact ⟨g.distinct,fun _ _ _ _ ↦ rfl,by decide⟩

private def virgin : UniformReadings.ReadingFamily Nat where
  readings := [0]
  nonempty := by decide
  docket _ := []
  consistent _ _ := by intro bad; obtain ⟨_,h,_⟩ := (inconsistent_iff_pairwise_conflict _).mp bad; cases h

theorem finite_and_infinite_appends :
    let c := fun _ : Nat ↦ UniformDeletion.record 2 0
    let blocked := fun _ : Nat ↦ UniformDeletion.record 2 3
    (∀ b, Append.width virgin f .plaintiff b ↔ 1 ≤ b) ∧
    (∀ w ∈ virgin.readings, Consistent (c w :: virgin.docket w)) ∧
    (∀ w ∈ virgin.readings, Consistent (blocked w :: virgin.docket w)) ∧
    Append.Stable virgin c f .plaintiff ∧ Append.Stable virgin blocked f .plaintiff ∧
    Append.optimumHits virgin c f .plaintiff 1 ∧ [] ∈ Append.added virgin blocked f .plaintiff := by
  dsimp only
  have safe (i : Nat) : Consistent [UniformDeletion.record 2 i] := by
    intro bad
    obtain ⟨a,ha,b,hb,conf⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
    obtain rfl := List.mem_singleton.mp ha; obtain rfl := List.mem_singleton.mp hb; cases conf.1
  have base : Hits [0] (UniformReadings.jointRows virgin f .plaintiff) := by
    intro E he; change E ∈ [[0,1]] at he; obtain rfl := List.mem_singleton.mp he
    exact ⟨0,by decide,by decide⟩
  refine ⟨?_,fun _ _ ↦ safe _,fun _ _ ↦ safe _,Append.stable_one rfl,Append.stable_one rfl,
    ⟨[0],by decide,base,?_⟩,by decide⟩
  · intro b
    constructor
    · rintro ⟨t,_,ok⟩
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ t.ratio_nonempty
      exact Nat.le_trans (List.length_pos_of_mem hx) (ok 0 (by decide)).2
    · intro le; exact (UniformReadings.uniform_side_reply_iff_hitting_set ..).mpr ⟨[0],le,base⟩
  · intro E he; change E ∈ [[0]] at he; obtain rfl := List.mem_singleton.mp he
    exact ⟨0,by decide,by decide⟩

theorem observed_reply_joint (w : Bool) :
    LegalReplyBounded 1 (Probe.docket w) Probe.info (Probe.observed w) ∧
    ∃ k t, LegalReplyBounded k (Probe.observed w :: Probe.docket w) Probe.target t := by
  refine ⟨BoundedSearch.replies_exact.mp (by rw [(Probe.unique_probes w).2]; exact List.mem_cons_self),?_⟩
  have available : (BoundedSearch.replies 2 (Probe.observed w :: Probe.docket w) Probe.target) ≠ [] := by
    cases w <;> decide
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ available
  exact ⟨2,t,BoundedSearch.replies_exact.mp ht⟩

/-- Positive, nonempty joint parameters for the remaining arithmetic and interface premises. -/
theorem positive_controls :
    r.outcome = .plaintiff ∧ 0 ∈ [0,1] ∧
    (∀ w ∈ g.worlds, ∀ a ∈ g.keys, ∀ E ∈ (rows [g.record w a] f .plaintiff).tail,
      E.length ≤ 1) ∧
    (([0,1] : List Nat).Nodup ∧ [1,1,0] ⊆ ([0,1] : List Nat) ∧ ([1,1] : List Nat).length ≤ 2) ∧
    (0 < 2 ∧ 0 < 1 ∧ 1 ≤ 2 ∧ ([0,1] : List Nat).length ≤ 2) ∧
    virgin.readings = [0] ∧
    (∀ v ∈ virgin.readings, ∀ w ∈ virgin.readings, ∀ i : Nat,
      (⟨i,.plaintiff⟩ : Factor Nat) ∈ (UniformDeletion.record 2 v).facts ↔
      ⟨i,.plaintiff⟩ ∈ (UniformDeletion.record 2 w).facts) := by
  refine ⟨rfl,by decide,by decide,⟨by decide,?_,by decide⟩,by decide,rfl,?_⟩
  · intro i hi; simp at hi ⊢; exact hi.elim Or.inr Or.inl
  · intro v hv w hw i
    obtain rfl := List.mem_singleton.mp hv
    obtain rfl := List.mem_singleton.mp hw
    rfl

/-- An empty belief satisfies the terminal universal predicate at once. -/
example : EpistemicGames.UniformWinsWithin 0 0 (fun _ : Nat ↦ False)
    (fun _ ↦ []) [] ([] : Scenario Nat) .plaintiff := fun _ h ↦ False.elim h


/-! Concrete applications with shared inputs for the finite repair and capture fixtures. -/
example := SharedRepair.conflict_iff_missed_row restoration_joint.1 (g.record 0 0)
example := SharedRepair.legal_after_iff (F := g) restoration_joint.1 restoration_joint.2.1 [0]
example := Support.preserves_after_iff g.worlds g.keys g.record r [0] support_cost_joint.2.1
example := Support.fixed_cost g.worlds g.keys support_cost_joint.1 g.record r 1
example := Stable.collapse mandatory_joint.2.2.1 restoration_joint.1
example := Stable.singleton_cost mandatory_joint.2.2.1 restoration_joint.1
example := Search.node_bound 1 2 1 1 _ operational_joint.2.2.2.1
example := Search.solve_calls g f .plaintiff 1 1 1 positive_controls.2.2.1
example := Search.repair_sound (F := duplicates 2) (f := f) (s := .plaintiff) (k := 1) (m := 2)
    operational_joint.2.2.2.2.1
example := Graph.endpoint_conflict (i := 0) (n := 2) restoration_joint.1 positive_controls.1
example := Graph.graph_cost (n := 2) restoration_joint.1 positive_controls.1 (fun (i,j) ↦ decide (i < j))
example := Restoration.augment_iff (F := g) (f := f) (s := .plaintiff)
    restoration_joint.2.2.1 restoration_joint.2.2.2.2.2.1 [1]
example := Restoration.restore_ruling (F := g) (f := f) (r := r) (k := 1) (D := [0])
    restoration_joint.2.2.1 restoration_joint.2.2.2.2.1 restoration_joint.2.2.2.2.2.2.1
example := Restoration.restore_width shared_restore_joint.2.1 shared_restore_joint.2.2.2
example := representative_iff (E := [0]) mandatory_joint.2.1 mandatory_joint.2.2.2.2.2.1
example := stable_missed restoration_joint.1 mandatory_joint.2.1 mandatory_joint.2.2.2.2.2.1
example := singleton_missed_keys restoration_joint.1 mandatory_joint.2.1 mandatory_joint.2.2.2.1
example := StructuralDichotomies.singleton_cost restoration_joint.1 mandatory_joint.2.1
    mandatory_joint.2.2.2.1 [0] (by decide) selection_joint.2.2.2.2.2.2.1
example := mandatory_iff restoration_joint.1 mandatory_joint.2.1
example := shared_gap (f := f) mandatory_joint.1
example := stutter_contraction countdown id contraction_joint.1 contraction_joint.2.1
example := Append.stable_one (F := virgin) (c := UniformDeletion.record 2) (f := f)
    (s := .plaintiff) (w := 0) (by decide)
example := Append.stable_of_shared (F := virgin) (c := UniformDeletion.record 2) (f := f)
    (s := .plaintiff) positive_controls.2.2.2.2.2.2
example := CapturePolicy.observed_nonempty (k := 1) (W := [false,true])
    (D := Probe.docket) (f := Probe.info) capture_joint.1
example := CapturePolicy.goal_update capture_joint.2.2.1 f.scenario .plaintiff
example := CapturePolicy.menu_update (t := Probe.observed true) (f := Probe.info) (k := 1)
    capture_joint.2.2.1
example := CapturePolicy.profile_game_iff (n := 1) capture_joint.2.2.2.1 capture_joint.2.2.2.2.1
example := post_probe_equivalent (h := 1) capture_joint.2.2.2.2.2.1 capture_joint.2.2.2.2.2.2.1
example := CapturePolicy.check_sound 1 _ _ _ true 2 [false,true] _ _ capture_joint.2.2.2.2.2.2.2.1
example := CapturePolicy.tree_complete 1 _ _ _ 2 [false,true] _ true capture_joint.2.2.2.2.2.2.2.2

example : ∃ k t, LegalReplyBounded k (Probe.observed false :: Probe.docket false) Probe.target t ∧
    t.outcome ≠ .plaintiff := by
  obtain ⟨hr,k,t,leg⟩ := observed_reply_joint false
  exact ⟨k,t,leg,Probe.info_blocks_reply false _ hr leg⟩


example := Stable.mandatory_row mandatory_joint.2.2.1 restoration_joint.1
    mandatory_joint.2.2.2.2.2.1 mandatory_joint.2.2.2.2.1 mandatory_joint.2.2.2.2.2.2.1
    mandatory_joint.2.2.2.2.2.2.2.1
example := undeletable_empty (F := mixed true) (a := 0) (by decide)
    mandatory_joint.2.2.2.2.2.2.2.2.2.2.1 mandatory_joint.2.2.2.2.2.2.2.2.2.2.2.1
    mandatory_joint.2.2.2.2.2.2.2.2.2.2.2.2 1 1

end PrecedentLeanTest.UnifiedPremises
