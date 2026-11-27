import Ginibre.Fluct.CompactWiener
import Ginibre.Dyn.RootedEndpoints

/-! The centered future of the physical tag given the completed joint history. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open Ginibre.Dyn
open Ginibre.Dirichlet.DiffusionUniqueness (ev past shift measure_zero_of_polar)
open Ginibre.Dirichlet.FiltrationTransportGeneric
  (ambient completeAt completedLaw history_eval measurable_history)
open JointCovariance (JointPath rootKernel rootPath measurable_rootPath centerKernel
  centerKernel_apply tagMeasure_unitBall)
open JointCoupledIdentification (Pxy)
open RootLaw (diskWeight weightedJoint)
open SegmentLaw (centeredFuture measurable_centeredFuture)
open TaggedCore (Lab)

namespace Ginibre.Fluct

abbrev pairPast (t : ℝ≥0) := completeAt root (past (X := TaggedCore.Lab) t)
abbrev rootCompleted := completedLaw root

def JointHistory : Prop :=
  ∀ (s : ℝ≥0) (g : JointPath → ℝ), Measurable g → (∃ C : ℝ, ∀ w, ‖g w‖ ≤ C) →
    ∀ A : Set JointPath, MeasurableSet[pairPast s] A →
      (∫ w in A, g (SegmentLaw.centeredFuture s w) ∂rootCompleted) =
      ∫ w in A, (∫ v, g v ∂rootKernel (Y s w)) ∂rootCompleted

def JointHistoryL1 : Prop :=
  ∀ (s : ℝ≥0) (g : JointPath → ℝ), Measurable g → Integrable g root →
    Integrable (fun w => ∫ v, g v ∂rootKernel (Y s w)) root ∧
    ∀ A : Set JointPath, MeasurableSet[pairPast s] A →
      (∫ w in A, g (SegmentLaw.centeredFuture s w) ∂rootCompleted) =
      ∫ w in A, (∫ v, g v ∂rootKernel (Y s w)) ∂rootCompleted

private theorem measurable_ev (s : ℝ≥0) : Measurable (ev (X := Lab) s) :=
  ContinuousMap.measurable_eval s

private theorem measurable_shift (s : ℝ≥0) : Measurable (shift (X := Lab) s) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval (s + t)

private theorem past_le (s : ℝ≥0) : past (X := Lab) s ≤ ContinuousMap.measurableSpace :=
  iSup_le fun t : Iic s => (measurable_ev t.val).comap_le

private theorem rootPath_measurable_past (s : ℝ≥0) :
    Measurable[past (X := Lab) s, past (X := Lab) s] rootPath := by
  apply measurable_history
  intro t ht
  have ht' := history_eval (ev (X := Lab)) ht
  have h0 := history_eval (ev (X := Lab)) (show (0 : ℝ≥0) ≤ s from zero_le)
  exact (ht'.fst.sub h0.fst).prodMk ht'.snd

private abbrev unitWeight := diskWeight (Metric.ball (0 : ℂ) 1)
private abbrev windowLaw := weightedJoint unitWeight

private theorem unitWeight_measurable : Measurable unitWeight :=
  RootLaw.measurable_diskWeight Metric.isOpen_ball.measurableSet

private theorem unitWeight_normalized :
    ∫⁻ x, unitWeight x ∂CoupledCoordinates.tagMeasure = 1 :=
  RootLaw.lintegral_diskWeight Metric.isOpen_ball.measurableSet
    (by simp [tagMeasure_unitBall]) (by simp [tagMeasure_unitBall])

private theorem unitWeight_le_one (x : ℂ) : unitWeight x ≤ 1 := by
  by_cases hx : x ∈ Metric.ball (0 : ℂ) 1 <;> simp [unitWeight, diskWeight, tagMeasure_unitBall, hx]

private theorem unitWindow_map_rootPath : windowLaw.map rootPath = root :=
  SegmentLaw.weightedJoint_map_rootPath MarkedIdentity.ginInf_marked_competitor
    unitWeight_measurable unitWeight_normalized

private theorem window_markov (s : ℝ≥0) {A B : Set JointPath}
    (hA : MeasurableSet[past (X := Lab) s] A) (hB : MeasurableSet B) :
    windowLaw (A ∩ shift s ⁻¹' B) = ∫⁻ w in A, Pxy (w s) B ∂windowLaw := by
  obtain ⟨_, goodStarts, hgood, _, hMarkov⟩ := RootedEndpoints.ginInf_coupled_path.1
  have hfull : ∀ᵐ q ∂CoupledCoordinates.M, q ∈ goodStarts :=
    ae_iff.mpr (measure_zero_of_polar CoupledForm.coupledForm hgood.2.1)
  have hAr := past_le s A hA
  have hf : Measurable (fun w : JointPath => Pxy (w s) B) :=
    (Pxy.measurable_coe hB).comp (measurable_ev s)
  rw [← lintegral_indicator hAr,
    show windowLaw = (CoupledCoordinates.M.withDensity (unitWeight ∘ Prod.fst)).bind Pxy from rfl,
    Measure.bind_apply (hAr.inter (measurable_shift s hB)) Pxy.aemeasurable,
    Measure.lintegral_bind Pxy.aemeasurable (hf.indicator hAr).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hfull] with q hq
  rw [lintegral_indicator hAr]
  exact hMarkov q hq s A hA B hB

private theorem rooted_indicator (s : ℝ≥0) {A B : Set JointPath}
    (hA : MeasurableSet[past (X := Lab) s] A) (hB : MeasurableSet B) :
    root (A ∩ centeredFuture s ⁻¹' B) = ∫⁻ w in A, rootKernel (Y s w) B ∂root := by
  have hAr := past_le s A hA
  have hpre : rootPath ⁻¹' (A ∩ centeredFuture s ⁻¹' B) =
      rootPath ⁻¹' A ∩ shift s ⁻¹' (rootPath ⁻¹' B) := by
    ext w
    simp only [mem_preimage, mem_inter_iff, SegmentLaw.centeredFuture_rootPath]
    rfl
  have hrow : Measurable (fun w : JointPath => rootKernel (Y s w) B) :=
    (rootKernel.measurable_coe hB).comp (measurable_ev s).snd
  rw [← unitWindow_map_rootPath,
    Measure.map_apply measurable_rootPath (hAr.inter (measurable_centeredFuture s hB)), hpre,
    window_markov s (rootPath_measurable_past s hA) (measurable_rootPath hB),
    Measure.restrict_map measurable_rootPath hAr, lintegral_map hrow measurable_rootPath]
  have hdom := (RootedEndpoints.ginInf_rootLaw.2.2.2 unitWeight 1
    unitWeight_measurable unitWeight_normalized unitWeight_le_one ENNReal.one_lt_top).2 s
  have hac : windowLaw.map (ev (X := Lab) s) ≪ CoupledCoordinates.M :=
    Measure.absolutelyContinuous_of_le_smul hdom
  have hfactor : ∀ᵐ w ∂windowLaw, centerKernel (w s) = rootKernel (w s).2 :=
    ae_of_ae_map (measurable_ev s).aemeasurable
      (hac.ae_le RootedEndpoints.ginInf_jointTranslationCovariance.2.2.1)
  apply lintegral_congr_ae
  filter_upwards [ae_mono Measure.restrict_le_self hfactor] with w hw
  change Pxy (w s) (rootPath ⁻¹' B) = rootKernel (w s).2 B
  rw [← hw, centerKernel_apply, Measure.map_apply measurable_rootPath hB]

private def futureRows (s : ℝ≥0) : Kernel JointPath JointPath :=
  rootKernel.comap (Y s) (measurable_ev s).snd

private instance futureRows_markov (s : ℝ≥0) : IsMarkovKernel (futureRows s) :=
  inferInstanceAs (IsMarkovKernel (rootKernel.comap _ (measurable_ev s).snd))

private theorem restricted_future (s : ℝ≥0) {A : Set JointPath}
    (hA : MeasurableSet[past (X := Lab) s] A) :
    (root.restrict A).map (centeredFuture s) = futureRows s ∘ₘ (root.restrict A) := by
  ext B hB
  rw [Measure.map_apply (measurable_centeredFuture s) hB,
    Measure.restrict_apply ((measurable_centeredFuture s) hB), inter_comm,
    Measure.bind_apply hB (futureRows s).aemeasurable]
  exact rooted_indicator s hA hB

private theorem row_integral_measurable (s : ℝ≥0) {g : JointPath → ℝ}
    (hg : Measurable g) : Measurable (fun w => ∫ v, g v ∂rootKernel (Y s w)) :=
  (hg.stronglyMeasurable.integral_kernel (κ := futureRows s)).measurable

private theorem rootCompleted_trim :
    rootCompleted.trim (le_eventuallyMeasurableSpace :
      ContinuousMap.measurableSpace ≤ ambient root) = root := by
  ext A hA
  rw [trim_measurableSet_eq _ hA]
  exact Measure.completion_apply root A

private theorem completed_setIntegral {f : JointPath → ℝ} (hf : Measurable f)
    {A : Set JointPath} (hA : MeasurableSet A) :
    (∫ w in A, f w ∂rootCompleted) = ∫ w in A, f w ∂root := by
  exact (setIntegral_trim le_eventuallyMeasurableSpace hf.stronglyMeasurable hA).trans
    (congrArg (fun μ : Measure JointPath => ∫ w in A, f w ∂μ) rootCompleted_trim)

/-- The integrable centered future identity on every event in the completed pair past. -/
theorem ginInf_jointHistoryL1 : JointHistoryL1 := by
  intro s g hg hgi
  have hgc : Integrable (g ∘ centeredFuture s) root := by
    apply (integrable_map_measure hg.aestronglyMeasurable
      (measurable_centeredFuture s).aemeasurable).mp
    rwa [SegmentLaw.rootLaw_centeredFuture MarkedIdentity.ginInf_marked_competitor s]
  have hmixture : Integrable g (futureRows s ∘ₘ root) := by
    rw [← Measure.restrict_univ (μ := root), ← restricted_future s MeasurableSet.univ,
      Measure.restrict_univ, SegmentLaw.rootLaw_centeredFuture MarkedIdentity.ginInf_marked_competitor s]
    exact hgi
  refine ⟨?_, ?_⟩
  · have hnorm := Measure.integrable_integral_norm_of_integrable_comp hmixture
    exact hnorm.mono (row_integral_measurable s hg).aestronglyMeasurable
      (Eventually.of_forall fun w => (norm_integral_le_integral_norm g).trans (le_abs_self _))
  · intro A hA
    obtain ⟨B, hB, hAB⟩ := hA
    have hBr := past_le s B hB
    have hAB' : A =ᵐ[rootCompleted] B := hAB
    rw [setIntegral_congr_set hAB', setIntegral_congr_set hAB',
      completed_setIntegral (f := fun w => g (centeredFuture s w))
        (hg.comp (measurable_centeredFuture s)) hBr,
      completed_setIntegral (row_integral_measurable s hg) hBr]
    have hmg : Integrable g (futureRows s ∘ₘ (root.restrict B)) := by
      rw [← restricted_future s hB]
      exact (integrable_map_measure hg.aestronglyMeasurable
        (measurable_centeredFuture s).aemeasurable).mpr hgc.integrableOn
    have hprod := (Measure.integrable_compProd_snd_iff hmg.aestronglyMeasurable).mpr hmg
    calc
      _ = ∫ v, g v ∂((root.restrict B).map (centeredFuture s)) :=
        (integral_map (measurable_centeredFuture s).aemeasurable hg.aestronglyMeasurable).symm
      _ = ∫ p : JointPath × JointPath, g p.2 ∂(root.restrict B ⊗ₘ futureRows s) := by
        rw [restricted_future s hB, ← Measure.snd_compProd, Measure.snd,
          integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]
      _ = _ := Measure.integral_compProd hprod

/-- The bounded centered future identity on every event in the completed pair past. -/
theorem ginInf_jointHistory : JointHistory := by
  intro s g hg hb
  obtain ⟨C, hC⟩ := hb
  exact (ginInf_jointHistoryL1 s g hg (Integrable.of_bound hg.aestronglyMeasurable C
    (Eventually.of_forall hC))).2

end Ginibre.Fluct
