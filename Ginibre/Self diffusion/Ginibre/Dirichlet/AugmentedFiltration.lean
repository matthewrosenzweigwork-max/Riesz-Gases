import Ginibre.Dirichlet.ShiftMarkov
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Process.Stopping

/-! The relative completion of the natural history, finite stopped events, and
measurability tools for right-continuous paths and upper dyadic stopping times. -/

noncomputable section

namespace Ginibre.Dirichlet.AugmentedFiltration

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology NNReal ENNReal
open CadlagExtension (Paths)
open OrdinaryMarkov (eval past)

section Completion

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]

abbrev Mix (L : Kernel Z (Paths Z)) (v : ProbabilityMeasure Z) : Measure (Paths Z) :=
  (v : Measure Z).bind (fun x => L x)

instance mix_probability (L : Kernel Z (Paths Z)) [IsMarkovKernel L] (v : ProbabilityMeasure Z) :
    IsProbabilityMeasure (Mix L v) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ L.aemeasurable]
  simp

@[instance_reducible]
def completedAt (P : Measure (Paths Z)) (t : ℝ≥0) : MeasurableSpace (Paths Z) :=
  eventuallyMeasurableSpace (past (Z := Z) t) (ae P)

@[instance_reducible]
def fixedAmbient (P : Measure (Paths Z)) : MeasurableSpace (Paths Z) :=
  eventuallyMeasurableSpace (inferInstance : MeasurableSpace (Paths Z)) (ae P)

@[instance_reducible]
def universalAt (L : Kernel Z (Paths Z)) (t : ℝ≥0) : MeasurableSpace (Paths Z) :=
  ⨅ v : ProbabilityMeasure Z, completedAt (Mix L v) t

@[instance_reducible]
def universalAmbient (L : Kernel Z (Paths Z)) : MeasurableSpace (Paths Z) :=
  ⨅ v : ProbabilityMeasure Z, fixedAmbient (Mix L v)

theorem measurableSet_completedAt_iff (P : Measure (Paths Z)) (t : ℝ≥0)
    (A : Set (Paths Z)) :
    MeasurableSet[completedAt P t] A ↔
      ∃ B, MeasurableSet[past t] B ∧ A =ᵐ[P] B :=
  Iff.rfl

theorem measurableSet_fixedAmbient_iff (P : Measure (Paths Z)) (A : Set (Paths Z)) :
    MeasurableSet[fixedAmbient P] A ↔ ∃ B, MeasurableSet B ∧ A =ᵐ[P] B :=
  Iff.rfl

theorem measurableSet_universalAt_iff (L : Kernel Z (Paths Z)) (t : ℝ≥0)
    (A : Set (Paths Z)) :
    MeasurableSet[universalAt L t] A ↔
      ∀ v : ProbabilityMeasure Z, ∃ B, MeasurableSet[past t] B ∧ A =ᵐ[Mix L v] B := by
  rw [universalAt, MeasurableSpace.measurableSet_iInf]
  rfl

theorem measurableSet_universalAmbient_iff (L : Kernel Z (Paths Z)) (A : Set (Paths Z)) :
    MeasurableSet[universalAmbient L] A ↔
      ∀ v : ProbabilityMeasure Z, ∃ B, MeasurableSet B ∧ A =ᵐ[Mix L v] B := by
  rw [universalAmbient, MeasurableSpace.measurableSet_iInf]
  rfl

/-- The measurable-space instance carried by the domain of Mathlib's measure
completion is exactly the full-path completed ambient used here. -/
theorem completion_measurableSpace_eq (P : Measure (Paths Z)) :
    (inferInstance : MeasurableSpace (NullMeasurableSpace (Paths Z) P)) = fixedAmbient P :=
  rfl

theorem measurableSet_completion_iff (P : Measure (Paths Z)) (A : Set (Paths Z)) :
    @MeasurableSet (NullMeasurableSpace (Paths Z) P) inferInstance A ↔
      MeasurableSet[fixedAmbient P] A :=
  Iff.rfl

/-- Mathlib's completed law, with the ambient instance explicitly pinned. -/
abbrev completedLaw (P : Measure (Paths Z)) : @Measure (Paths Z) (fixedAmbient P) :=
  P.completion

theorem completedLaw_apply (P : Measure (Paths Z)) (A : Set (Paths Z)) :
    completedLaw P A = P A :=
  Measure.completion_apply P A

theorem setLIntegral_completedLaw_eq (P : Measure (Paths Z)) (A : Set (Paths Z))
    (f : Paths Z → ℝ≥0∞) :
    (∫⁻ w in A, f w ∂completedLaw P) = ∫⁻ w in A, f w ∂P.completion :=
  rfl

instance completedLaw_probability (P : Measure (Paths Z)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (completedLaw P) :=
  ⟨(completedLaw_apply P univ).trans measure_univ⟩

theorem past_mono : Monotone (past (Z := Z)) := by
  intro s t h
  exact iSup_le fun u => le_iSup_of_le ⟨u.val, u.property.trans h⟩ le_rfl

theorem past_le_completedAt (P : Measure (Paths Z)) (t : ℝ≥0) :
    past t ≤ completedAt P t :=
  le_eventuallyMeasurableSpace

theorem completedAt_mono (P : Measure (Paths Z)) : Monotone (completedAt P) := by
  intro s t h A hA
  obtain ⟨B, hB, hAB⟩ := (measurableSet_completedAt_iff P s A).mp hA
  exact ⟨B, past_mono h B hB, hAB⟩

theorem completedAt_le_fixedAmbient (P : Measure (Paths Z)) (t : ℝ≥0) :
    completedAt P t ≤ fixedAmbient P := by
  rintro A ⟨B, hB, hAB⟩
  exact ⟨B, OrdinaryMarkov.past_le t B hB, hAB⟩

theorem raw_le_fixedAmbient (P : Measure (Paths Z)) :
    (inferInstance : MeasurableSpace (Paths Z)) ≤ fixedAmbient P :=
  le_eventuallyMeasurableSpace

theorem raw_le_universalAmbient (L : Kernel Z (Paths Z)) :
    (inferInstance : MeasurableSpace (Paths Z)) ≤ universalAmbient L :=
  le_iInf fun v => raw_le_fixedAmbient (Mix L v)

theorem universalAmbient_le_fixedAmbient (L : Kernel Z (Paths Z)) (v : ProbabilityMeasure Z) :
    universalAmbient L ≤ fixedAmbient (Mix L v) :=
  iInf_le _ v

theorem universalAt_le_completedAt (L : Kernel Z (Paths Z)) (v : ProbabilityMeasure Z) (t : ℝ≥0) :
    universalAt L t ≤ completedAt (Mix L v) t :=
  iInf_le _ v

theorem universalAt_le_universalAmbient (L : Kernel Z (Paths Z)) (t : ℝ≥0) :
    universalAt L t ≤ universalAmbient L :=
  le_iInf fun v => (universalAt_le_completedAt L v t).trans (completedAt_le_fixedAmbient _ t)

theorem past_le_universalAt (L : Kernel Z (Paths Z)) (t : ℝ≥0) :
    past t ≤ universalAt L t :=
  le_iInf fun _ => past_le_completedAt _ t

/-- The law of a mixture on the universal ambient, obtained by trimming the
completed law of that same mixture. -/
abbrev universalLaw (L : Kernel Z (Paths Z)) (v : ProbabilityMeasure Z) :
    @Measure (Paths Z) (universalAmbient L) :=
  (completedLaw (Mix L v)).trim (universalAmbient_le_fixedAmbient L v)

theorem universalLaw_apply (L : Kernel Z (Paths Z)) (v : ProbabilityMeasure Z)
    {A : Set (Paths Z)} (hA : MeasurableSet[universalAmbient L] A) :
    universalLaw L v A = Mix L v A := by
  rw [universalLaw, trim_measurableSet_eq _ hA, completedLaw_apply]

instance universalLaw_probability (L : Kernel Z (Paths Z)) [IsMarkovKernel L]
    (v : ProbabilityMeasure Z) : IsProbabilityMeasure (universalLaw L v) :=
  ⟨(universalLaw_apply L v MeasurableSet.univ).trans measure_univ⟩

theorem setLIntegral_universalLaw_eq (L : Kernel Z (Paths Z)) (v : ProbabilityMeasure Z)
    {A : Set (Paths Z)} (hA : MeasurableSet[universalAmbient L] A) {f : Paths Z → ℝ≥0∞}
    (hf : Measurable[universalAmbient L] f) :
    (∫⁻ w in A, f w ∂universalLaw L v) = ∫⁻ w in A, f w ∂completedLaw (Mix L v) := by
  rw [universalLaw, restrict_trim _ _ hA]
  exact lintegral_trim _ hf

def mixFiltration (L : Kernel Z (Paths Z)) (v : ProbabilityMeasure Z) :
    Filtration ℝ≥0 (fixedAmbient (Mix L v)) :=
  ⟨completedAt (Mix L v), completedAt_mono _, completedAt_le_fixedAmbient _⟩

def universalFiltration (L : Kernel Z (Paths Z)) :
    Filtration ℝ≥0 (universalAmbient L) :=
  ⟨universalAt L, fun s _t h => le_iInf fun v =>
    (universalAt_le_completedAt L v s).trans (completedAt_mono _ h),
    universalAt_le_universalAmbient L⟩

@[simp]
theorem mixFiltration_apply (L : Kernel Z (Paths Z)) (v : ProbabilityMeasure Z) (t : ℝ≥0) :
    mixFiltration L v t = completedAt (Mix L v) t :=
  rfl

@[simp]
theorem universalFiltration_apply (L : Kernel Z (Paths Z)) (t : ℝ≥0) :
    universalFiltration L t = universalAt L t :=
  rfl

theorem isStoppingTime_mix_of_universal (L : Kernel Z (Paths Z)) (v : ProbabilityMeasure Z)
    {τ : Paths Z → WithTop ℝ≥0} (hτ : IsStoppingTime (universalFiltration L) τ) :
    IsStoppingTime (mixFiltration L v) τ :=
  fun t => universalAt_le_completedAt L v t _ (hτ t)

theorem isStoppingTime_universal_iff (L : Kernel Z (Paths Z))
    {τ : Paths Z → WithTop ℝ≥0} :
    IsStoppingTime (universalFiltration L) τ ↔
      ∀ v : ProbabilityMeasure Z, IsStoppingTime (mixFiltration L v) τ :=
  ⟨fun h v => isStoppingTime_mix_of_universal L v h,
    fun h t => MeasurableSpace.measurableSet_iInf.mpr fun v => h v t⟩

/-- Every subset of a full-path null set is admitted at every completed time. -/
theorem measurableSet_completedAt_of_null (P : Measure (Paths Z)) (t : ℝ≥0)
    {A : Set (Paths Z)} (hA : P A = 0) : MeasurableSet[completedAt P t] A :=
  ⟨∅, @MeasurableSet.empty _ (past t), by simpa only [eventuallyEqSet_empty] using
    (measure_eq_zero_iff_ae_notMem.mp hA)⟩

theorem iSup_past_eq :
    (⨆ t : ℝ≥0, past (Z := Z) t) = (inferInstance : MeasurableSpace (Paths Z)) := by
  apply le_antisymm (iSup_le OrdinaryMarkov.past_le)
  change MeasurableSpace.comap (Subtype.val : Paths Z → ℝ≥0 → Z) MeasurableSpace.pi ≤ _
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]
  apply iSup_le
  intro t
  have h : MeasurableSpace.comap (fun w : Paths Z => eval t w) inferInstance ≤ past t :=
    le_iSup (fun u : {u : ℝ≥0 // u ≤ t} =>
      MeasurableSpace.comap (fun w : Paths Z => eval u.val w) inferInstance) ⟨t, le_rfl⟩
  exact h.trans (le_iSup _ t)

theorem iSup_completedAt_eq (P : Measure (Paths Z)) :
    (⨆ t, completedAt P t) = fixedAmbient P := by
  apply le_antisymm (iSup_le (completedAt_le_fixedAmbient P))
  intro A hA
  obtain ⟨B, hB, hAB⟩ := (measurableSet_fixedAmbient_iff P A).mp hA
  have hb : MeasurableSet[⨆ t, completedAt P t] B :=
    ((iSup_past_eq (Z := Z)).ge.trans (iSup_mono (past_le_completedAt P))) B hB
  have hnull₁ : P (A \ B) = 0 := measure_eq_zero_iff_ae_notMem.mpr (hAB.mono fun w hw h => h.2 (hw.mp h.1))
  have hnull₂ : P (B \ A) = 0 := measure_eq_zero_iff_ae_notMem.mpr (hAB.mono fun w hw h => h.2 (hw.mpr h.1))
  have h₁ : MeasurableSet[⨆ t, completedAt P t] (A \ B) :=
    le_iSup (completedAt P) 0 _ (measurableSet_completedAt_of_null P 0 hnull₁)
  have h₂ : MeasurableSet[⨆ t, completedAt P t] (B \ A) :=
    le_iSup (completedAt P) 0 _ (measurableSet_completedAt_of_null P 0 hnull₂)
  have he : (B \ (B \ A)) ∪ (A \ B) = A := by
    ext w
    simp only [mem_union, Set.mem_sdiff]
    tauto
  exact he ▸ (hb.diff h₂).union h₁

theorem iSup_mixFiltration_eq (L : Kernel Z (Paths Z)) (v : ProbabilityMeasure Z) :
    (⨆ t, mixFiltration L v t) = fixedAmbient (Mix L v) :=
  iSup_completedAt_eq _

end Completion

section StoppedEvent

variable {Ω : Type*} {ambient ambient' : MeasurableSpace Ω}
  {F : Filtration ℝ≥0 ambient} {F' : Filtration ℝ≥0 ambient'} {τ : Ω → WithTop ℝ≥0}

/-- FOT's stopped event uses the ambient σ-field, including at an infinite stop. -/
def StoppedEvent (ambient : MeasurableSpace Ω) (f : ℝ≥0 → MeasurableSpace Ω)
    (τ : Ω → WithTop ℝ≥0) (A : Set Ω) : Prop :=
  MeasurableSet[ambient] A ∧ ∀ t : ℝ≥0, MeasurableSet[f t] (A ∩ {w | τ w ≤ ↑t})

theorem StoppedEvent.mono {A : Set Ω} (hA : StoppedEvent ambient F τ A)
    (hamb : ambient ≤ ambient') (hF : ∀ t, F t ≤ F' t) :
    StoppedEvent ambient' F' τ A :=
  ⟨hamb A hA.1, fun t => hF t _ (hA.2 t)⟩

theorem StoppedEvent.on_lt {A : Set Ω} (hA : StoppedEvent ambient F τ A)
    (hτ : IsStoppingTime F τ) (t : ℝ≥0) :
    MeasurableSet[F t] (A ∩ {w | τ w < ↑t}) := by
  have he : A ∩ {w | τ w < ↑t} = (A ∩ {w | τ w ≤ ↑t}) ∩ {w | τ w < ↑t} := by
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨ha, ht⟩ => ⟨⟨ha, ht.le⟩, ht⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [he]
  exact (hA.2 t).inter (hτ.measurableSet_lt t)

theorem StoppedEvent.finite_iSup {A : Set Ω} (hA : StoppedEvent ambient F τ A) :
    MeasurableSet[⨆ t, F t] (A ∩ {w | τ w < ⊤}) := by
  have he : A ∩ {w | τ w < ⊤} = ⋃ n : ℕ, A ∩ {w | τ w ≤ (↑(n : ℝ≥0) : WithTop ℝ≥0)} := by
    ext w
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨ha, ht⟩
      lift τ w to ℝ≥0 using ht.ne with u hu
      obtain ⟨n, hn⟩ := exists_nat_ge u
      exact ⟨n, ha, by exact_mod_cast hn⟩
    · rintro ⟨n, ha, ht⟩
      exact ⟨ha, ht.trans_lt (WithTop.coe_lt_top _)⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => le_iSup F _ _ (hA.2 n)

theorem StoppedEvent.finite_ambient {A : Set Ω} (hA : StoppedEvent ambient F τ A) :
    MeasurableSet[ambient] (A ∩ {w | τ w < ⊤}) :=
  (iSup_le F.le) _ hA.finite_iSup

theorem stoppedEvent_iff_mathlib {A : Set Ω} (hτ : IsStoppingTime F τ)
    (hF : (⨆ t, F t) = ambient) :
    StoppedEvent ambient F τ A ↔ MeasurableSet[hτ.measurableSpace] A := by
  rw [hτ.measurableSet, hF]
  rfl

end StoppedEvent

section StoppedPathEvent

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]

theorem stoppedEvent_mix_of_universal (L : Kernel Z (Paths Z)) (v : ProbabilityMeasure Z)
    {τ : Paths Z → WithTop ℝ≥0} {A : Set (Paths Z)}
    (hA : StoppedEvent (universalAmbient L) (universalFiltration L) τ A) :
    StoppedEvent (fixedAmbient (Mix L v)) (mixFiltration L v) τ A :=
  hA.mono (universalAmbient_le_fixedAmbient L v) (universalAt_le_completedAt L v)

theorem stoppedEvent_universal_iff (L : Kernel Z (Paths Z))
    {τ : Paths Z → WithTop ℝ≥0} {A : Set (Paths Z)} :
    StoppedEvent (universalAmbient L) (universalFiltration L) τ A ↔
      ∀ v : ProbabilityMeasure Z, StoppedEvent (fixedAmbient (Mix L v)) (mixFiltration L v) τ A :=
  ⟨fun h v => stoppedEvent_mix_of_universal L v h,
    fun h => ⟨MeasurableSpace.measurableSet_iInf.mpr fun v => (h v).1,
      fun t => MeasurableSpace.measurableSet_iInf.mpr fun v => (h v).2 t⟩⟩

theorem stoppedEvent_mix_iff_mathlib (L : Kernel Z (Paths Z)) (v : ProbabilityMeasure Z)
    {τ : Paths Z → WithTop ℝ≥0} (hτ : IsStoppingTime (mixFiltration L v) τ)
    (A : Set (Paths Z)) :
    StoppedEvent (fixedAmbient (Mix L v)) (mixFiltration L v) τ A ↔
      MeasurableSet[hτ.measurableSpace] A :=
  stoppedEvent_iff_mathlib hτ (iSup_mixFiltration_eq L v)

end StoppedPathEvent

section Dyadic

private def grid (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (2 : ℝ≥0)^n

/-- The first dyadic grid point strictly above the given time. -/
def upperDyadic (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  grid n (⌊(2 : ℝ≥0)^n * t⌋₊ + 1)

theorem upperDyadic_lt_le (n : ℕ) (t : ℝ≥0) :
    t < upperDyadic n t ∧ upperDyadic n t ≤ t + (1 / 2 : ℝ≥0)^n := by
  have hd : 0 < (2 : ℝ≥0)^n := by positivity
  constructor
  · rw [upperDyadic, grid, lt_div_iff₀ hd, mul_comm, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  · rw [upperDyadic, grid, div_le_iff₀ hd, Nat.cast_add, Nat.cast_one, add_mul,
      div_pow, one_pow, div_mul_cancel₀ _ hd.ne']
    have hf := Nat.floor_le (a := (2 : ℝ≥0)^n * t) bot_le
    rw [mul_comm t ((2 : ℝ≥0)^n)]
    exact add_le_add hf le_rfl

private theorem upperDyadic_le_grid_iff (n k : ℕ) (t : ℝ≥0) :
    upperDyadic n t ≤ grid n k ↔ t < grid n k := by
  have hd : 0 < (2 : ℝ≥0)^n := by positivity
  rw [upperDyadic, grid, grid, div_le_div_iff_of_pos_right hd, Nat.cast_le,
    Nat.add_one_le_iff, Nat.floor_lt (a := (2 : ℝ≥0)^n * t) bot_le, lt_div_iff₀ hd, mul_comm]

theorem upperDyadic_antitone (t : ℝ≥0) : Antitone (fun n => upperDyadic n t) := by
  apply antitone_nat_of_succ_le
  intro n
  let k := ⌊(2 : ℝ≥0)^n * t⌋₊ + 1
  have he : grid (n+1) (k*2) = upperDyadic n t := by
    change grid (n+1) (k*2) = grid n k
    simp [grid, pow_succ, mul_div_mul_right]
  rw [← he, upperDyadic_le_grid_iff]
  exact lt_of_lt_of_eq (upperDyadic_lt_le n t).1 he.symm

theorem upperDyadic_tendsto (t : ℝ≥0) : Tendsto (fun n => upperDyadic n t) atTop (𝓝 t) := by
  have h := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ≥0)) (by norm_num)
  have h' : Tendsto (fun n => t + (1/2 : ℝ≥0)^n) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t) (f := (atTop : Filter ℕ))).add h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun n => (upperDyadic_lt_le n t).1.le) (fun n => (upperDyadic_lt_le n t).2)

variable {Ω : Type*} {ambient : MeasurableSpace Ω} {F : Filtration ℝ≥0 ambient}
  {τ : Ω → WithTop ℝ≥0}

/-- Upper dyadic rounding of a stop. Infinite stops remain infinite. -/
def dyadicStop (τ : Ω → WithTop ℝ≥0) (n : ℕ) (w : Ω) : WithTop ℝ≥0 :=
  (τ w).map (upperDyadic n)

@[simp]
theorem dyadicStop_eq_top_iff (n : ℕ) (w : Ω) : dyadicStop τ n w = ⊤ ↔ τ w = ⊤ := by
  cases h : τ w with
  | top => simp [dyadicStop, h]
  | coe u =>
    rw [dyadicStop, h, WithTop.map_coe]
    simp only [WithTop.coe_ne_top]

theorem dyadicStop_finite (n : ℕ) (w : Ω) (h : τ w < ⊤) :
    τ w < dyadicStop τ n w ∧ dyadicStop τ n w < ⊤ := by
  lift τ w to ℝ≥0 using h.ne with t ht
  rw [dyadicStop, ← ht, WithTop.map_coe]
  exact ⟨WithTop.coe_lt_coe.mpr (upperDyadic_lt_le n t).1, WithTop.coe_lt_top _⟩

theorem dyadicStop_antitone (τ : Ω → WithTop ℝ≥0) : Antitone (dyadicStop τ) := by
  intro i j hij w
  cases h : τ w with
  | top => simp [dyadicStop, h]
  | coe t =>
    simp only [dyadicStop, h, WithTop.map_coe, WithTop.coe_le_coe]
    exact upperDyadic_antitone t hij

theorem dyadicStop_tendsto (τ : Ω → WithTop ℝ≥0) (w : Ω) :
    Tendsto (fun n => dyadicStop τ n w) atTop (𝓝 (τ w)) := by
  cases h : τ w with
  | top => simp [dyadicStop, h]
  | coe t =>
    simp only [dyadicStop, h, WithTop.map_coe]
    exact WithTop.continuous_coe.continuousAt.tendsto.comp (upperDyadic_tendsto t)

/-- On a finite fiber, the rounded times approach the finite stop from the
right. This is the limit used with right-continuous evaluation. -/
theorem dyadicStop_tendsto_right (w : Ω) (h : τ w < ⊤) :
    Tendsto (fun n => (dyadicStop τ n w).untopD 0) atTop (𝓝[>] (τ w).untopD 0) := by
  lift τ w to ℝ≥0 using h.ne with t ht
  simp only [dyadicStop, ← ht, WithTop.map_coe, WithTop.untopD_coe]
  exact tendsto_nhdsWithin_iff.mpr
    ⟨upperDyadic_tendsto t, Eventually.of_forall fun n => (upperDyadic_lt_le n t).1⟩

theorem dyadicStop_countable (τ : Ω → WithTop ℝ≥0) (n : ℕ) :
    (range (dyadicStop τ n)).Countable := by
  refine ((countable_range (fun k : ℕ => (grid n k : WithTop ℝ≥0))).insert ⊤).mono ?_
  rintro _ ⟨w, rfl⟩
  cases h : τ w with
  | top => exact Or.inl (by simp [dyadicStop, h])
  | coe t =>
    refine Or.inr ⟨⌊(2 : ℝ≥0)^n * t⌋₊ + 1, ?_⟩
    rw [dyadicStop, h, WithTop.map_coe]
    rfl

theorem dyadicStop_isStoppingTime (hτ : IsStoppingTime F τ) (n : ℕ) :
    IsStoppingTime F (dyadicStop τ n) := by
  intro t
  let k := ⌊(2 : ℝ≥0)^n * t⌋₊
  have hd : 0 < (2 : ℝ≥0)^n := by positivity
  have hgrid : grid n k ≤ t := by
    rw [grid, div_le_iff₀ hd, mul_comm]
    exact Nat.floor_le (a := (2 : ℝ≥0)^n * t) bot_le
  have he : {w | dyadicStop τ n w ≤ (↑t : WithTop ℝ≥0)} =
      {w | τ w < (↑(grid n k) : WithTop ℝ≥0)} := by
    ext w
    cases h : τ w with
    | top => simp only [mem_ofPred_eq, dyadicStop, h, WithTop.map_top, WithTop.not_top_le_coe, not_top_lt]
    | coe u =>
      simp only [mem_ofPred_eq, dyadicStop, h, WithTop.map_coe, WithTop.coe_le_coe, WithTop.coe_lt_coe]
      rw [← upperDyadic_le_grid_iff n k u]
      simp only [upperDyadic, grid, div_le_iff₀ hd, div_mul_cancel₀ _ hd.ne', Nat.cast_le,
        mul_comm t ((2 : ℝ≥0)^n), ← Nat.le_floor_iff (a := (2 : ℝ≥0)^n * t) bot_le]
      rfl
  rw [he]
  exact F.mono hgrid _ (hτ.measurableSet_lt _)

theorem StoppedEvent.on_dyadic_eq {A : Set Ω} (hA : StoppedEvent ambient F τ A)
    (hτ : IsStoppingTime F τ) (n : ℕ) (t : ℝ≥0) :
    MeasurableSet[F t] (A ∩ {w | dyadicStop τ n w = ↑t}) := by
  have he : A ∩ {w | dyadicStop τ n w = (↑t : WithTop ℝ≥0)} =
      (A ∩ {w | τ w ≤ ↑t}) ∩ {w | dyadicStop τ n w = ↑t} := by
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨ha, ht⟩ => ⟨⟨ha, ?_⟩, ht⟩, fun h => ⟨h.1.1,h.2⟩⟩
    have hf : τ w < ⊤ := lt_top_iff_ne_top.mpr fun h =>
      WithTop.coe_ne_top (ht.symm.trans ((dyadicStop_eq_top_iff n w).mpr h))
    exact ((dyadicStop_finite n w hf).1).le.trans_eq ht
  rw [he]
  exact (hA.2 t).inter ((dyadicStop_isStoppingTime hτ n).measurableSet_eq t)

end Dyadic

section Progressive

private theorem measurable_select {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {c : A → ℕ} (hc : Measurable c) {u : ℕ → A → B} (hu : ∀ k, Measurable (u k)) :
    Measurable (fun a => u (c a) a) := by
  intro S hS
  have he : (fun a => u (c a) a) ⁻¹' S = ⋃ k : ℕ, c ⁻¹' {k} ∩ u k ⁻¹' S := by
    ext a
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun ha => ⟨c a, rfl, ha⟩, fun ⟨k, hk, ha⟩ => hk ▸ ha⟩
  rw [he]
  exact MeasurableSet.iUnion fun k => (hc (measurableSet_singleton k)).inter (hu k hS)

variable {Ω Z : Type*} {ambient : MeasurableSpace Ω} {F : Filtration ℝ≥0 ambient}
  [TopologicalSpace Z] [PseudoMetrizableSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  {X : ℝ≥0 → Ω → Z}

/-- An adapted process with right-continuous sample paths is progressive.
At a fixed horizon the upper dyadic grid is capped at the horizon. -/
theorem progressive_of_adapted_rightContinuous (hX : Adapted F X)
    (hr : ∀ w, IsRightContinuous (fun t => X t w)) : IsProgressive F X := by
  intro t
  let _ : MeasurableSpace Ω := F t
  let f (n : ℕ) (p : Iic t × Ω) := X (min t (upperDyadic n p.1.val)) p.2
  have hm (n : ℕ) : Measurable (f n) := by
    have hcode : Measurable (fun p : Iic t × Ω =>
        ⌊(2 : ℝ≥0)^n * p.1.val⌋₊ + 1) :=
      ((measurable_const.mul (measurable_subtype_coe.comp measurable_fst)).nat_floor).add_const _
    have hx (k : ℕ) : Measurable (fun p : Iic t × Ω => X (min t (grid n k)) p.2) :=
      ((hX _).mono (F.mono (min_le_left _ _)) le_rfl).comp measurable_snd
    exact measurable_select hcode hx
  apply measurable_of_tendsto_metrizable hm
  rw [tendsto_pi_nhds]
  intro p
  by_cases he : p.1.val = t
  · simpa only [f, he, fun n => min_eq_left (upperDyadic_lt_le n t).1.le] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => X t p.2) atTop (𝓝 (X t p.2)))
  · have hp : p.1.val < t := lt_of_le_of_ne p.1.property he
    have hl : Tendsto (fun n => min t (upperDyadic n p.1.val)) atTop (𝓝[>] p.1.val) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n =>
        lt_min hp (upperDyadic_lt_le n p.1.val).1⟩
      have hconst : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
      simpa only [min_eq_right hp.le] using hconst.min (upperDyadic_tendsto p.1.val)
    exact (hr p.2 p.1.val).tendsto.comp hl

/-- Progressive evaluation is jointly measurable on the ambient path space. -/
theorem measurable_uncurry_of_progressive (hX : IsProgressive F X) :
    Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod ambient] (Function.uncurry X) := by
  let _ : MeasurableSpace Ω := ambient
  let f (n : ℕ) (p : ℝ≥0 × Ω) := X (min p.1 (n : ℝ≥0)) p.2
  have hf (n : ℕ) : Measurable (f n) := by
    let g (p : ℝ≥0 × Ω) : Iic (n : ℝ≥0) × Ω :=
      (⟨min p.1 (n : ℝ≥0), mem_Iic.mpr (min_le_right _ _)⟩, p.2)
    have ht : Measurable (fun p : ℝ≥0 × Ω => (g p).1) :=
      (measurable_fst.min measurable_const).subtype_mk
    have hw : @Measurable (ℝ≥0 × Ω) Ω inferInstance (F n) Prod.snd :=
      (measurable_snd : Measurable (Prod.snd : ℝ≥0 × Ω → Ω)).mono le_rfl (F.le n)
    have hg : @Measurable (ℝ≥0 × Ω) (Iic (n : ℝ≥0) × Ω) inferInstance
        (.prod inferInstance (F n)) g := ht.prodMk hw
    exact (hX n).comp hg
  apply measurable_of_tendsto_metrizable hf
  rw [tendsto_pi_nhds]
  intro p
  obtain ⟨n, hn⟩ := exists_nat_ge p.1
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with k hk
  have hk' : (n : ℝ≥0) ≤ (k : ℝ≥0) := by exact_mod_cast hk
  simp [f, Function.uncurry, min_eq_left (hn.trans hk')]

end Progressive

section StoppedEvaluation

variable {Ω Z : Type*} {ambient : MeasurableSpace Ω} {F : Filtration ℝ≥0 ambient}
  [MeasurableSpace Z] {X : ℝ≥0 → Ω → Z} {τ : Ω → WithTop ℝ≥0}

/-- Evaluate at the stop and a lag. The value at an infinite stop is a
placeholder. Stopped identities only use the restriction to finite stops. -/
def valueAtStop (X : ℝ≥0 → Ω → Z) (τ : Ω → WithTop ℝ≥0) (s : ℝ≥0) (w : Ω) : Z :=
  X ((τ w).untopD 0 + s) w

theorem measurableSet_valueAtStop_inter_le (hX : IsProgressive F X)
    (hτ : IsStoppingTime F τ) (t : ℝ≥0) {B : Set Z} (hB : MeasurableSet B) :
    MeasurableSet[F t] (valueAtStop X τ 0 ⁻¹' B ∩ {w | τ w ≤ ↑t}) := by
  let u (w : Ω) := (min (τ w) (↑t : WithTop ℝ≥0)).untopD 0
  have hu : Measurable[F t] u :=
    ((hτ.min_const t).measurable_of_le (fun _ => min_le_right _ _)).untopD 0
  have hle (w : Ω) : u w ≤ t := WithTop.untopD_le
    (min_le_right (τ w) (↑t : WithTop ℝ≥0))
  have hf : Measurable[F t] (fun w => X (u w) w) := by
    let _ := F t
    exact (hX t).comp ((hu.codRestrict (s := Iic t) hle).prodMk measurable_id)
  have he : valueAtStop X τ 0 ⁻¹' B ∩ {w | τ w ≤ ↑t} =
      (fun w => X (u w) w) ⁻¹' B ∩ {w | τ w ≤ ↑t} := by
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨hb, hw⟩
      exact ⟨by simpa only [u, min_eq_left hw, valueAtStop, add_zero] using hb, hw⟩
    · rintro ⟨hb, hw⟩
      exact ⟨by simpa only [u, min_eq_left hw, valueAtStop, add_zero] using hb, hw⟩
  rw [he]
  exact (hf hB).inter (hτ.measurableSet_le t)

theorem measurable_valueAtStop [TopologicalSpace Z] [PseudoMetrizableSpace Z] [BorelSpace Z]
    (hX : IsProgressive F X) (hτ : IsStoppingTime F τ) (s : ℝ≥0) :
    Measurable[ambient] (valueAtStop X τ s) := by
  let _ := ambient
  exact (measurable_uncurry_of_progressive hX).comp
    (((hτ.measurable').untopD 0 |>.add_const s).prodMk measurable_id)

theorem stoppedEvent_valueAtStop [TopologicalSpace Z] [PseudoMetrizableSpace Z] [BorelSpace Z]
    (hX : IsProgressive F X) (hτ : IsStoppingTime F τ) {B : Set Z} (hB : MeasurableSet B) :
    StoppedEvent ambient F τ (valueAtStop X τ 0 ⁻¹' B) :=
  ⟨measurable_valueAtStop hX hτ 0 hB, fun t => measurableSet_valueAtStop_inter_le hX hτ t hB⟩

end StoppedEvaluation

section PathEvaluation

variable {Z : Type*} [TopologicalSpace Z] [PseudoMetrizableSpace Z] [MeasurableSpace Z] [BorelSpace Z]

abbrev atStop (τ : Paths Z → WithTop ℝ≥0) (s : ℝ≥0) (w : Paths Z) : Z :=
  valueAtStop eval τ s w

section Ambient

variable {ambient : MeasurableSpace (Paths Z)} {F : Filtration ℝ≥0 ambient}

theorem progressive_eval (hF : ∀ t, past (Z := Z) t ≤ F t) : IsProgressive F (eval (Z := Z)) :=
  progressive_of_adapted_rightContinuous
    (fun t => Measurable.of_comap_le ((le_iSup (fun u : {u : ℝ≥0 // u ≤ t} =>
      MeasurableSpace.comap (eval (Z := Z) u.val) inferInstance) ⟨t, le_rfl⟩).trans (hF t)))
    (fun w => w.property.1)

/-- Measurability into raw path space at a stopped shift. The total version
uses time zero at an infinite stop. -/
theorem measurable_shift_atStop (hF : ∀ t, past (Z := Z) t ≤ F t)
    {τ : Paths Z → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (θ : ℝ≥0 → Paths Z → Paths Z)
    (hθ : ∀ s t w, eval s (θ t w) = eval (t+s) w) :
    @Measurable (Paths Z) (Paths Z) ambient Subtype.instMeasurableSpace
      (fun w => θ ((τ w).untopD 0) w) := by
  have h : Measurable[ambient] (fun w => (θ ((τ w).untopD 0) w).val) := by
    apply Measurable.of_eval
    intro s
    simpa only [show (fun (w : Paths Z) => (θ ((τ w).untopD 0) w).val s) =
        valueAtStop eval τ s from funext fun w => hθ s _ w] using
      measurable_valueAtStop (progressive_eval hF) hτ s
  exact h.subtype_mk

theorem measurable_cadlag_shift_atStop (hF : ∀ t, past (Z := Z) t ≤ F t)
    {τ : Paths Z → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) :
    @Measurable (Paths Z) (Paths Z) ambient Subtype.instMeasurableSpace
      (fun w => ShiftMarkov.shift ((τ w).untopD 0) w) :=
  measurable_shift_atStop hF hτ ShiftMarkov.shift (fun s t => ShiftMarkov.eval_shift t s)

end Ambient

theorem progressive_eval_mix (L : Kernel Z (Paths Z)) (v : ProbabilityMeasure Z) :
    IsProgressive (mixFiltration L v) (eval (Z := Z)) :=
  progressive_eval (past_le_completedAt (Mix L v))

theorem progressive_eval_universal (L : Kernel Z (Paths Z)) :
    IsProgressive (universalFiltration L) (eval (Z := Z)) :=
  progressive_eval (past_le_universalAt L)

end PathEvaluation

end Ginibre.Dirichlet.AugmentedFiltration
