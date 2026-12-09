namespace PrecedentLean.Hierarchy

inductive CourtLevel where
  | trial
  | appellate
  | supreme
  deriving DecidableEq, Repr

def CourtLevel.rank : CourtLevel → Nat
  | .trial     => 1
  | .appellate => 2
  | .supreme   => 3

structure Court where
  jurisdiction : String
  level        : CourtLevel
  deriving DecidableEq, Repr

/--
  Overruling authority:
  - Vertical: strictly higher rank in the same jurisdiction.
  - Horizontal authority: supreme court overruling its own prior precedent.
-/
def Court.canOverrule (higher lower : Court) : Bool :=
  higher.jurisdiction == lower.jurisdiction &&
  (decide (lower.level.rank < higher.level.rank) ||
   (higher.level == .supreme && lower.level == .supreme))

abbrev CaseId := String

/-- Precedent payload wrapped with institutional authority and explicit overruling citations. -/
structure ReportedCase (γ : Type) where
  id        : CaseId
  court     : Court
  timestamp : Nat
  overrules : List CaseId
  payload   : γ

abbrev Docket (γ : Type) := List (ReportedCase γ)

/-- `cNew` validly supersedes `cOld`. -/
def OverrulesValidly {γ : Type} (cNew cOld : ReportedCase γ) : Prop :=
  cOld.id ∈ cNew.overrules ∧
  cNew.court.canOverrule cOld.court = true ∧
  cOld.timestamp < cNew.timestamp

instance {γ : Type} (cNew cOld : ReportedCase γ) : Decidable (OverrulesValidly cNew cOld) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- True iff `c` has been validly overruled by some later, authorized case in docket `H`. -/
def IsSuperseded {γ : Type} (H : Docket γ) (c : ReportedCase γ) : Prop :=
  ∃ c' ∈ H, OverrulesValidly c' c

instance {γ : Type} (H : Docket γ) (c : ReportedCase γ) : Decidable (IsSuperseded H c) :=
  inferInstanceAs (Decidable (∃ c' ∈ H, OverrulesValidly c' c))

/-- Living (non-superseded) precedent cases in docket `H`. -/
def activeCases {γ : Type} (H : Docket γ) : Docket γ :=
  H.filter (fun c => !decide (IsSuperseded H c))

/-- Every explicit overruling citation in `cNew` resolves to a valid earlier target in `H`. -/
def ValidOverrulingActs {γ : Type} (H : Docket γ) (cNew : ReportedCase γ) : Prop :=
  ∀ targetId ∈ cNew.overrules,
    ∃ cOld ∈ H, cOld.id = targetId ∧ OverrulesValidly cNew cOld

instance {γ : Type} (H : Docket γ) (cNew : ReportedCase γ) :
    Decidable (ValidOverrulingActs H cNew) :=
  inferInstanceAs (Decidable (∀ targetId ∈ cNew.overrules, ∃ cOld ∈ H, _))

/--
  Hierarchical consistency:
  1. Every overruling citation in `H` is authorized and chronologically valid.
  2. No two active (non-superseded) precedents conflict under `Conflict`.
-/
def HierarchicalConsistent {γ : Type} (Conflict : γ → γ → Prop) (H : Docket γ) : Prop :=
  (∀ c ∈ H, ValidOverrulingActs H c) ∧
  (∀ c₁ ∈ activeCases H, ∀ c₂ ∈ activeCases H, ¬ Conflict c₁.payload c₂.payload)

instance {γ : Type} (Conflict : γ → γ → Prop) [∀ a b, Decidable (Conflict a b)]
    (H : Docket γ) : Decidable (HierarchicalConsistent Conflict H) :=
  inferInstanceAs (Decidable (_ ∧ _))

def HierarchicalPermissible {γ : Type} (Conflict : γ → γ → Prop)
    (H : Docket γ) (cNew : ReportedCase γ) : Prop :=
  HierarchicalConsistent Conflict (cNew :: H)

private theorem active_of_active_cons {γ : Type} {H : Docket γ} {cNew c : ReportedCase γ}
    (hcH : c ∈ H) (hAct : c ∈ activeCases (cNew :: H)) :
    c ∈ activeCases H ∧ ¬ OverrulesValidly cNew c := by
  have hnotSup : ¬ IsSuperseded (cNew :: H) c := by
    have hfilt := (List.mem_filter.mp hAct).2
    simpa [Bool.not_eq_true, decide_eq_false_iff_not] using hfilt
  constructor
  · apply List.mem_filter.mpr
    refine ⟨hcH, ?_⟩
    have hnotSupH : ¬ IsSuperseded H c := by
      rintro ⟨c', hc'H, hov⟩
      exact hnotSup ⟨c', List.mem_cons_of_mem cNew hc'H, hov⟩
    simpa [Bool.not_eq_true, decide_eq_false_iff_not] using hnotSupH
  · intro hov
    exact hnotSup ⟨cNew, List.mem_cons_self, hov⟩

/--
  Consistency Preservation Theorem:
  Adding a higher-court (or highest-court) decision `cNew` to a consistent docket `H`
  preserves `HierarchicalConsistent` whenever every active precedent conflicting
  with `cNew` is validly overruled by `cNew`.
-/
theorem overrule_preserves_consistency {γ : Type}
    {Conflict : γ → γ → Prop}
    (hSymm  : ∀ a b, Conflict a b → Conflict b a)
    (hIrrefl : ∀ a, ¬ Conflict a a)
    {H : Docket γ} {cNew : ReportedCase γ}
    (hCons     : HierarchicalConsistent Conflict H)
    (hValidNew : ValidOverrulingActs H cNew)
    (hCovers   : ∀ c ∈ activeCases H, Conflict cNew.payload c.payload → OverrulesValidly cNew c) :
    HierarchicalConsistent Conflict (cNew :: H) := by
  constructor
  · intro c hc targetId htid
    rcases List.mem_cons.mp hc with rfl | hcH
    · rcases hValidNew targetId htid with ⟨cOld, hcOldH, hid, hov⟩
      exact ⟨cOld, List.mem_cons_of_mem _ hcOldH, hid, hov⟩
    · rcases hCons.1 c hcH targetId htid with ⟨cOld, hcOldH, hid, hov⟩
      exact ⟨cOld, List.mem_cons_of_mem _ hcOldH, hid, hov⟩
  · intro c₁ hc₁ c₂ hc₂ hConf
    have hmem₁ := (List.mem_filter.mp hc₁).1
    have hmem₂ := (List.mem_filter.mp hc₂).1
    rcases List.mem_cons.mp hmem₁ with rfl | hc₁H
    · rcases List.mem_cons.mp hmem₂ with rfl | hc₂H
      · exact hIrrefl _ hConf
      · obtain ⟨hAct₂, hNotOv₂⟩ := active_of_active_cons hc₂H hc₂
        exact hNotOv₂ (hCovers c₂ hAct₂ hConf)
    · rcases List.mem_cons.mp hmem₂ with rfl | hc₂H
      · obtain ⟨hAct₁, hNotOv₁⟩ := active_of_active_cons hc₁H hc₁
        exact hNotOv₁ (hCovers c₁ hAct₁ (hSymm _ _ hConf))
      · obtain ⟨hAct₁, _⟩ := active_of_active_cons hc₁H hc₁
        obtain ⟨hAct₂, _⟩ := active_of_active_cons hc₂H hc₂
        exact hCons.2 c₁ hAct₁ c₂ hAct₂ hConf

/-- A chronologically newest decision cannot be superseded by any case in the prior docket. -/
theorem newest_is_active {γ : Type} {H : Docket γ} {cNew : ReportedCase γ}
    (hNewer : ∀ c ∈ H, c.timestamp < cNew.timestamp) :
    cNew ∈ activeCases (cNew :: H) := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_cons_self, ?_⟩
  have hnotSup : ¬ IsSuperseded (cNew :: H) cNew := by
    rintro ⟨c', hc', _, _, hlt⟩
    rcases List.mem_cons.mp hc' with rfl | hc'H
    · exact Nat.lt_irrefl _ hlt
    · exact Nat.lt_asymm (hNewer c' hc'H) hlt
  simpa [Bool.not_eq_true, decide_eq_false_iff_not] using hnotSup

end PrecedentLean.Hierarchy
