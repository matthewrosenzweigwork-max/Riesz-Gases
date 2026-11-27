import Ginibre.Dyn.RelativeDomainProjection
import Ginibre.Dyn.RootedEndpoints
import Mathlib.Probability.Kernel.CompProdEqIff

/-! The Palm environment obtained by projecting the counted rooted path law.
The results here concern the physical rows and their path laws. -/

set_option autoImplicit false

noncomputable section

namespace Ginibre.Dyn.FullEnvironmentIdentification

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

open Ginibre.ConfSpace (Conf)
open GinibrePalm (palmLaw)
open Ginibre.Dirichlet.DiffusionUniqueness (ev past)
open Ginibre.Dirichlet.DiffusionReversal
  (shift seg revSeg measurable_seg measurable_revSeg ShiftLaw)
open JointCovariance
  (JointPath rootPath measurable_rootPath rootKernel centerKernel centerKernel_apply
    tagMeasure_unitBall)
open JointCoupledIdentification (Pxy)
open CoupledCoordinates (M tagMeasure)
open RootLaw (rootLaw countedWindow weightedJoint diskWeight)
open RelativeDomainProjection (EnvPath envPath measurable_envPath envPath_rootPath envKernel K)
open TaggedCore (Lab)

def envLaw : Measure EnvPath := rootLaw.map envPath

instance envKernel_isMarkov : IsMarkovKernel envKernel :=
  Kernel.IsMarkovKernel.map rootKernel measurable_envPath

instance envLaw_isProbability : IsProbabilityMeasure envLaw where
  measure_univ := by rw [envLaw, Measure.map_apply measurable_envPath MeasurableSet.univ,
    preimage_univ, measure_univ]

/-- Evaluation is jointly Borel in the observation time and the rooted path. -/
theorem measurable_Y : Measurable (fun p : ℝ≥0 × JointPath => (p.2 p.1).2) :=
  (continuous_snd.comp (continuous_snd.eval continuous_fst)).measurable

private theorem measurable_shift {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (s : ℝ≥0) : Measurable (shift (X := X) s) :=
  (ContinuousMap.continuous_precomp
    (⟨fun t => s + t, continuous_const.add continuous_id⟩ : C(ℝ≥0, ℝ≥0))).measurable

theorem envPath_shift (s : ℝ≥0) (v : JointPath) :
    envPath (shift s v) = shift s (envPath v) :=
  ContinuousMap.ext fun _ => rfl

theorem envLaw_eq_bind : envLaw = palmLaw.bind envKernel := by
  ext A hA
  rw [envLaw, Measure.map_apply measurable_envPath hA, rootLaw,
    Measure.bind_apply (measurable_envPath hA) rootKernel.aemeasurable,
    Measure.bind_apply hA envKernel.aemeasurable]
  apply lintegral_congr
  intro η
  rw [envKernel, Kernel.map_apply _ measurable_envPath, Measure.map_apply measurable_envPath hA]

theorem envKernel_normal : ∀ᵐ η ∂palmLaw, ∀ᵐ w ∂envKernel η, w 0 = η := by
  filter_upwards [RootedEndpoints.ginInf_jointTranslationCovariance.2.2.2] with η hη
  rw [envKernel, Kernel.map_apply _ measurable_envPath]
  have he : MeasurableSet {w : EnvPath | w 0 = η} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
  apply (ae_map_iff measurable_envPath.aemeasurable he).2
  exact hη.mono fun v hv => congrArg Prod.snd hv

theorem ae_envKernel_coupled :
    ∀ᵐ q ∂M, (Pxy q).map envPath = envKernel q.2 := by
  filter_upwards [RootedEndpoints.ginInf_jointTranslationCovariance.2.2.1] with q hq
  rw [envKernel, Kernel.map_apply _ measurable_envPath, ← hq, centerKernel_apply,
    Measure.map_map measurable_envPath measurable_rootPath]
  rw [show envPath ∘ rootPath = envPath from funext envPath_rootPath]

theorem countedWindow_unit_eq_rootLaw : countedWindow (Metric.ball (0 : ℂ) 1) = rootLaw :=
  (RootedEndpoints.ginInf_rootLaw.2.1 0 1 zero_lt_one).1

theorem envLaw_marginal (s : ℝ≥0) : envLaw.map (ev s) = palmLaw := by
  have he : Measurable (ev (X := Conf) s) := ContinuousMap.measurable_eval s
  rw [envLaw, Measure.map_map he measurable_envPath]
  exact RootedEndpoints.ginInf_rootLaw.2.2.1 s

private theorem K_apply (s : ℝ≥0) (η : Conf) :
    K s η = (envKernel η).map (ev s) :=
  Kernel.map_apply _ (ContinuousMap.measurable_eval s) η

theorem envKernel_invariant (s : ℝ≥0) : palmLaw.bind (K s) = palmLaw := by
  refine Eq.trans ?_ (envLaw_marginal s)
  ext B hB
  have he : Measurable (ev (X := Conf) s) := ContinuousMap.measurable_eval s
  rw [Measure.bind_apply hB (K s).aemeasurable, Measure.map_apply he hB, envLaw_eq_bind,
    Measure.bind_apply (he hB) envKernel.aemeasurable]
  apply lintegral_congr
  intro η
  rw [K_apply, Measure.map_apply he hB]

/-- The projected environment future has the same full path law at each split time. -/
theorem envLaw_stationary (s : ℝ≥0) : envLaw.map (shift s) = envLaw := by
  have hs : shift s ∘ envPath = envPath ∘ SegmentLaw.centeredFuture s := by
    funext v
    change shift s (envPath v) = envPath (rootPath (shift s v))
    rw [envPath_rootPath, envPath_shift]
  calc
    envLaw.map (shift s) = rootLaw.map (shift s ∘ envPath) :=
      Measure.map_map (measurable_shift s) measurable_envPath
    _ = (rootLaw.map (SegmentLaw.centeredFuture s)).map envPath := by
      rw [hs, Measure.map_map measurable_envPath (SegmentLaw.measurable_centeredFuture s)]
    _ = envLaw := by
      rw [SegmentLaw.rootLaw_centeredFuture MarkedIdentity.ginInf_marked_competitor s]
      rfl

/-- Whole-future Markov property at deterministic times for the raw environment past. -/
def envMarkov : Prop :=
  ∀ (s : ℝ≥0) (A B : Set EnvPath), MeasurableSet[past s] A → MeasurableSet B →
    envLaw (A ∩ shift s ⁻¹' B) = ∫⁻ w in A, envKernel (w s) B ∂envLaw

private theorem weighted_markov (h : ℂ → ℝ≥0∞) (s : ℝ≥0)
    {A B : Set JointPath} (hA : MeasurableSet[past s] A) (hB : MeasurableSet B) :
    weightedJoint h (A ∩ shift s ⁻¹' B) =
      ∫⁻ w in A, Pxy (w s) B ∂weightedJoint h := by
  obtain ⟨_, Y, hY, _, hMark⟩ := RootedEndpoints.ginInf_coupled_path.1
  have hgood : ∀ᵐ q ∂M, q ∈ Y :=
    ae_iff.mpr (Ginibre.Dirichlet.DiffusionUniqueness.measure_zero_of_polar
      CoupledForm.coupledForm hY.2.1)
  have hAp : MeasurableSet A :=
    (iSup_le fun r : Iic s => (ContinuousMap.measurable_eval (Y := Lab) r.val).comap_le) A hA
  have hf : Measurable (fun w : JointPath => Pxy (w s) B) :=
    (Pxy.measurable_coe hB).comp (ContinuousMap.measurable_eval s)
  rw [← lintegral_indicator hAp, weightedJoint, Measure.bind_apply
    (hAp.inter (measurable_shift s hB)) Pxy.aemeasurable,
    Measure.lintegral_bind Pxy.aemeasurable (hf.indicator hAp).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hgood] with q hq
  rw [lintegral_indicator hAp]
  exact hMark q hq s A hA B hB

theorem unitWindow_map_envPath :
    (weightedJoint (diskWeight (Metric.ball (0 : ℂ) 1))).map envPath = envLaw := by
  have hB : MeasurableSet (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball.measurableSet
  have hn := RootLaw.lintegral_diskWeight hB (by simp [tagMeasure_unitBall])
    (by simp [tagMeasure_unitBall])
  rw [envLaw, ← SegmentLaw.weightedJoint_map_rootPath MarkedIdentity.ginInf_marked_competitor
    (RootLaw.measurable_diskWeight hB) hn, Measure.map_map measurable_envPath measurable_rootPath]
  rw [show envPath ∘ rootPath = envPath from funext envPath_rootPath]

/-- Domination of visited states is used on the uncentered coupled law. -/
theorem unitWindow_visited_le (s : ℝ≥0) :
    (weightedJoint (diskWeight (Metric.ball (0 : ℂ) 1))).map (fun w => w s) ≤ M := by
  have hc : ∀ x, diskWeight (Metric.ball (0 : ℂ) 1) x ≤ 1 := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : ℂ) 1 <;> simp [diskWeight, hx, tagMeasure_unitBall]
  simpa only [one_smul] using
    RootLaw.weightedJoint_eval_le MarkedIdentity.ginInf_marked_competitor hc s

theorem envMarkov_holds : envMarkov := by
  intro s A B hA hB
  let h := diskWeight (Metric.ball (0 : ℂ) 1)
  let U := weightedJoint h
  have he : Measurable (fun w : JointPath => w s) := ContinuousMap.measurable_eval s
  have hdom : U.map (fun w => w s) ≪ M :=
    Measure.absolutelyContinuous_of_le (unitWindow_visited_le s)
  have hrow : ∀ᵐ w ∂U, (Pxy (w s)).map envPath = envKernel (w s).2 :=
    ae_of_ae_map he.aemeasurable (hdom.ae_le ae_envKernel_coupled)
  have hAp : MeasurableSet A :=
    (iSup_le fun r : Iic s => (ContinuousMap.measurable_eval (Y := Conf) r.val).comap_le) A hA
  have hA₀ : MeasurableSet[past (X := Lab) s] (envPath ⁻¹' A) :=
    Ginibre.Dirichlet.FiltrationTransportGeneric.raw_pullback ev ev envPath measurable_snd
      (fun _ _ => rfl) s hA
  have hpre : envPath ⁻¹' (A ∩ shift s ⁻¹' B) =
      envPath ⁻¹' A ∩ shift s ⁻¹' (envPath ⁻¹' B) := by
    ext w
    simp only [mem_preimage, mem_inter_iff, envPath_shift]
  have hf : Measurable (fun w : EnvPath => envKernel (w s) B) :=
    (envKernel.measurable_coe hB).comp (ContinuousMap.measurable_eval s)
  rw [← unitWindow_map_envPath, Measure.map_apply measurable_envPath (hAp.inter (measurable_shift s hB)), hpre,
    weighted_markov h s hA₀ (measurable_envPath hB), Measure.restrict_map measurable_envPath hAp,
    lintegral_map hf measurable_envPath]
  apply lintegral_congr_ae
  filter_upwards [ae_mono Measure.restrict_le_self hrow] with w hw
  rw [← Measure.map_apply measurable_envPath hB, hw]
  rfl

/-- Conditioning on the initial environment restricts the mixing measure. -/
theorem envLaw_restrict_initial {C : Set Conf} (hC : MeasurableSet C) :
    envLaw.restrict (ev 0 ⁻¹' C) = (palmLaw.restrict C).bind envKernel := by
  ext A hA
  have he : Measurable (ev (X := Conf) 0) := ContinuousMap.measurable_eval 0
  rw [Measure.restrict_apply hA, envLaw_eq_bind,
    Measure.bind_apply (hA.inter (he hC)) envKernel.aemeasurable,
    Measure.bind_apply hA envKernel.aemeasurable, ← lintegral_indicator hC]
  apply lintegral_congr_ae
  filter_upwards [envKernel_normal] with η hη
  by_cases h : η ∈ C
  · rw [indicator_of_mem h]
    apply measure_congr
    filter_upwards [hη] with w hw
    simp [ev, hw, h]
  · rw [indicator_of_notMem h, ← measure_empty (μ := envKernel η)]
    apply measure_congr
    filter_upwards [hη] with w hw
    simp [ev, hw, h]

/-- For each split time and each Borel future event the shift law holds Palm-a.e. -/
theorem envShiftLaw : ShiftLaw envKernel palmLaw := by
  intro s B hB
  have hshift := measurable_shift s hB
  have hf : Measurable (fun w : EnvPath => envKernel (w s) B) :=
    (envKernel.measurable_coe hB).comp (ContinuousMap.measurable_eval s)
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (envKernel.measurable_coe hshift)
    ((Measure.measurable_lintegral hf).comp envKernel.measurable)
  intro C hC _
  have hpast : MeasurableSet[past s] (ev 0 ⁻¹' C) :=
    Ginibre.Dirichlet.FiltrationTransportGeneric.history_eval
      (ev (X := Conf)) (zero_le : (0 : ℝ≥0) ≤ s) hC
  have hMark := envMarkov_holds s _ B hpast hB
  rw [inter_comm, ← Measure.restrict_apply hshift, envLaw_restrict_initial hC,
    Measure.bind_apply hshift envKernel.aemeasurable,
    Measure.lintegral_bind envKernel.aemeasurable hf.aemeasurable] at hMark
  exact hMark

instance K_isMarkov (s : ℝ≥0) : IsMarkovKernel (K s) :=
  Kernel.IsMarkovKernel.map envKernel (ContinuousMap.measurable_eval s)

/-- At a fixed pair of times, the Chapman–Kolmogorov equation holds as an equality
of measures on a single Palm-full set of starting environments. -/
theorem envChapmanKolmogorov (s t : ℝ≥0) :
    ∀ᵐ η ∂palmLaw, (K t ∘ₖ K s) η = K (s+t) η := by
  apply Kernel.ae_eq_of_compProd_eq
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.compProd_apply_prod hA hB, Measure.compProd_apply_prod hA hB]
  have he (r : ℝ≥0) : Measurable (ev (X := Conf) r) := ContinuousMap.measurable_eval r
  apply lintegral_congr_ae
  filter_upwards [ae_mono Measure.restrict_le_self (envShiftLaw s (ev t ⁻¹' B) (he t hB))]
    with η hη
  rw [Kernel.comp_apply' _ _ _ hB, K_apply s, lintegral_map ((K t).measurable_coe hB) (he s),
    K_apply (s+t), Measure.map_apply (he (s+t)) hB]
  change ∫⁻ w, K t (w s) B ∂envKernel η = _
  simp_rw [K_apply t, Measure.map_apply (he t) hB]
  exact hη.symm

private def segmentEnvironment (T : ℝ≥0) (v : RootedReversal.Segment T) :
    C(Icc (0 : ℝ≥0) T, Conf) :=
  ⟨fun t => (v t).2, continuous_snd.comp v.continuous⟩

private theorem measurable_segmentEnvironment (T : ℝ≥0) :
    Measurable (segmentEnvironment T) :=
  (ContinuousMap.continuous_postcomp
    (⟨Prod.snd, continuous_snd⟩ : C(Lab, Conf))).measurable

/-- Reversal of the full environment segment on the closed interval `[0,T]`. -/
theorem envLaw_segment_reversal (T : ℝ≥0) :
    envLaw.map (revSeg T) = envLaw.map (seg T) := by
  have h := congrArg (Measure.map (segmentEnvironment T))
    (RootedEndpoints.ginInf_rootedPathReversal.1 T)
  rw [Measure.map_map (measurable_segmentEnvironment T)
    (RootedReversal.measurable_reverseRootSegment T),
    Measure.map_map ((measurable_segmentEnvironment T).comp
      (RootedReversal.measurable_reverseRootSegment T)) (measurable_seg T),
    Measure.map_map (measurable_segmentEnvironment T) (measurable_seg T)] at h
  rw [envLaw, Measure.map_map (measurable_revSeg T) measurable_envPath,
    Measure.map_map (measurable_seg T) measurable_envPath]
  exact h

/-- The initial and terminal environments of a path. -/
def endpointPair (T : ℝ≥0) (w : EnvPath) : Conf × Conf := (w 0, w T)

private theorem measurable_endpointPair (T : ℝ≥0) : Measurable (endpointPair T) :=
  (ContinuousMap.measurable_eval 0).prodMk (ContinuousMap.measurable_eval T)

theorem envLaw_endpointPair (T : ℝ≥0) :
    envLaw.map (endpointPair T) = palmLaw ⊗ₘ K T := by
  apply Measure.ext_prod
  intro A B hA hB
  have he : Measurable (ev (X := Conf) T) := ContinuousMap.measurable_eval T
  rw [Measure.map_apply (measurable_endpointPair T) (hA.prod hB),
    Measure.compProd_apply_prod hA hB]
  change envLaw ((ev 0 ⁻¹' A) ∩ (ev T ⁻¹' B)) = _
  rw [inter_comm, ← Measure.restrict_apply (he hB), envLaw_restrict_initial hA,
    Measure.bind_apply (he hB) envKernel.aemeasurable]
  apply lintegral_congr
  intro η
  rw [K_apply, Measure.map_apply he hB]

theorem envKernel_detailed_balance (T : ℝ≥0) :
    (palmLaw ⊗ₘ K T).map Prod.swap = palmLaw ⊗ₘ K T := by
  let ep (v : C(Icc (0 : ℝ≥0) T, Conf)) : Conf × Conf :=
    (v ⟨0, le_rfl, zero_le⟩, v ⟨T, zero_le, le_rfl⟩)
  have hep : Measurable ep :=
    (ContinuousMap.measurable_eval _).prodMk (ContinuousMap.measurable_eval _)
  have hr : ep ∘ revSeg T = Prod.swap ∘ endpointPair T := by
    funext w
    simp [ep, revSeg, endpointPair]
  have hs : ep ∘ seg T = endpointPair T := rfl
  have h := congrArg (Measure.map ep) (envLaw_segment_reversal T)
  rw [Measure.map_map hep (measurable_revSeg T), Measure.map_map hep (measurable_seg T),
    hr, hs, ← Measure.map_map measurable_swap (measurable_endpointPair T),
    envLaw_endpointPair] at h
  exact h

/-- The path clauses of D2c on the frozen counted law and its physical projection. -/
def EnvironmentPathTarget : Prop :=
  countedWindow (Metric.ball (0 : ℂ) 1) = rootLaw ∧
  IsMarkovKernel envKernel ∧ IsProbabilityMeasure envLaw ∧
  envLaw = palmLaw.bind envKernel ∧
  (∀ᵐ η ∂palmLaw, ∀ᵐ w ∂envKernel η, w 0 = η) ∧
  (∀ᵐ q ∂M, (Pxy q).map envPath = envKernel q.2) ∧
  (∀ r, palmLaw.bind (K r) = palmLaw ∧
    (palmLaw ⊗ₘ K r).map Prod.swap = palmLaw ⊗ₘ K r) ∧
  (∀ s t, ∀ᵐ η ∂palmLaw, (K t ∘ₖ K s) η = K (s+t) η) ∧
  envMarkov ∧ ShiftLaw envKernel palmLaw ∧
  (∀ s, envLaw.map (shift s) = envLaw) ∧
  (∀ T, envLaw.map (revSeg T) = envLaw.map (seg T))

theorem ginInf_environmentPath : EnvironmentPathTarget :=
  ⟨countedWindow_unit_eq_rootLaw, envKernel_isMarkov, envLaw_isProbability, envLaw_eq_bind,
    envKernel_normal, ae_envKernel_coupled,
    fun r => ⟨envKernel_invariant r, envKernel_detailed_balance r⟩,
    envChapmanKolmogorov, envMarkov_holds, envShiftLaw, envLaw_stationary, envLaw_segment_reversal⟩

/-- Bounded Borel tests for the finite-dimensional distribution formula. -/
structure BoundedBorelTest where
  toFun : Conf → ℝ
  measurable : Measurable toFun
  bounded : ∃ C : ℝ, ∀ η, ‖toFun η‖ ≤ C

private theorem memLp_test_mul (f : BoundedBorelTest) (v : RelativeForm.V) :
    MemLp (fun η => f.toFun η * v η) 2 palmLaw := by
  obtain ⟨C, hC⟩ := f.bounded
  apply (Lp.memLp v).of_le_mul (c := C)
    (f.measurable.aestronglyMeasurable.mul (Lp.stronglyMeasurable v).aestronglyMeasurable)
  refine .of_forall fun η => ?_
  change ‖f.toFun η * v η‖ ≤ C * ‖v η‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC η) (norm_nonneg _)

/-- Iterate the pinned relative semigroup over the observation time gaps. -/
def nestedValue (s : ℝ≥0) : List (ℝ≥0 × BoundedBorelTest) → RelativeForm.V
  | [] => (memLp_const (1 : ℝ)).toLp (fun _ => 1)
  | (t, f) :: tail =>
    let v := nestedValue t tail
    RelativeForm.relativeForm.semigroup (t-s)
      ((memLp_test_mul f v).toLp (fun η => f.toFun η * v η))

/-- Target finite-dimensional identity for the pinned relative semigroup, rowwise
Palm-a.e. for each finite list of time-ordered bounded Borel tests. -/
def NestedSemigroupTarget : Prop :=
  ∀ observations : List (ℝ≥0 × BoundedBorelTest),
    observations.Pairwise (fun a b => a.1 ≤ b.1) →
    (∀ᵐ η ∂palmLaw,
      (∫ w, (observations.map fun p => p.2.toFun (w p.1)).prod ∂envKernel η) =
        nestedValue 0 observations η) ∧
    (∫ w, (observations.map fun p => p.2.toFun (w p.1)).prod ∂envLaw) =
      ∫ η, nestedValue 0 observations η ∂palmLaw

end Ginibre.Dyn.FullEnvironmentIdentification
