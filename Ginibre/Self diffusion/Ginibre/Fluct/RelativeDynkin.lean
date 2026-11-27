import Ginibre.Fluct.RelativePathVersions
import Ginibre.Dirichlet.GeneratorMartingale
import Ginibre.Dirichlet.FormDomainSemigroup

/-! Generator martingales on the completed history of the rooted pair. -/

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace BigOperators
open Ginibre.Dyn
open Ginibre.ConfSpace (Conf)
open GinibrePalm (palmLaw)
open Ginibre.Dyn.RelativeForm (V RelDom relativeForm)
open Ginibre.Dirichlet.GeneratorMartingale (GeneratorPair drift eventFunctional
  eventFunctional_eq semigroup_sub_eq_integral memLp_drift ae_continuous_drift)
open Ginibre.Dirichlet.FiltrationTransportGeneric
  (ambient completedLaw fixedHistory history_eval)
open Ginibre.Dirichlet.DiffusionUniqueness (ev)
open Ginibre.Dyn.JointCovariance (JointPath)
open Ginibre.Fluct (QCPath)
open Ginibre.Fluct.DiscreteCorrector (measurePreserving_Y measurePreserving_centeredFuture
  environment_conditional)

namespace Ginibre.Fluct

local notation "value" => relativeForm.incl
local notation "E" => relativeForm.energy

abbrev RealProcess := ℝ≥0 → JointPath → ℝ

/-- Martingale tested in the completed actual pair history. -/
def PairMartingale (M : RealProcess) : Prop :=
  (∀ t, Measurable[pairPast t] (M t) ∧ Integrable (M t) rootCompleted) ∧
  ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set JointPath, MeasurableSet[pairPast s] A →
    (∫ w in A, M t w ∂rootCompleted) = ∫ w in A, M s w ∂rootCompleted

def SquareMartingale (M : RealProcess) : Prop :=
  PairMartingale M ∧ (∀ t, MemLp (M t) 2 rootCompleted) ∧
  ∀ᵐ w ∂root, M 0 w = 0 ∧ Continuous (fun t => M t w)

def timeDensity (g : Conf → ℝ) (t : ℝ≥0) (w : JointPath) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ), g (Y s.toNNReal w)

def EnvMartsQC (m : RelDom → RealProcess) : Prop :=
  (∀ j, SquareMartingale (m j)) ∧
  (∀ j : RelDom, ∀ b : V, GeneratorPair relativeForm (value j) b →
    ∃ (f : Conf → ℝ) (v : JointPath → C(ℝ≥0, ℝ)), QCPath j f v ∧
      ∀ᵐ w ∂root, ∀ t : ℝ≥0,
        m j t w = v w t - v w 0 - timeDensity b t w) ∧
  ∀ j k : RelDom, ∀ t : ℝ≥0,
    (∫ w, m j t w * m k t w ∂rootCompleted) = 2 * (t : ℝ) * E j k

namespace RelativeDynkin

open private Ginibre.Dirichlet.GeneratorMartingale.measurable_time_eval
  Ginibre.Dirichlet.GeneratorMartingale.drift_stronglyAdapted
  Ginibre.Dirichlet.GeneratorMartingale.integrable_time_prod
  Ginibre.Dirichlet.GeneratorMartingale.ae_integrable_drift_horizon
  Ginibre.Dirichlet.GeneratorMartingale.integral_sq_le
  from Ginibre.Dirichlet.GeneratorMartingale

open private Ginibre.Dirichlet.ClosedForm.solve_one_dense
  from Ginibre.Dirichlet.FormDomainSemigroup

/-- The actual joint history filtration, completed for the rooted path law. -/
abbrev history : Filtration ℝ≥0 (ambient root) :=
  fixedHistory root (ev (X := TaggedCore.Lab)) ContinuousMap.measurable_eval

private instance completedProbability :
    @IsProbabilityMeasure JointPath (ambient root) rootCompleted where
  measure_univ := by
    change root Set.univ = 1
    exact measure_univ

theorem measurePreserving_Y_completed (t : ℝ≥0) :
    @MeasurePreserving JointPath Conf (ambient root) _ (Y t) rootCompleted palmLaw := by
  have hm : @Measurable JointPath Conf (ambient root) _ (Y t) :=
    (measurePreserving_Y t).measurable.mono le_eventuallyMeasurableSpace le_rfl
  have hraw (A : Set Conf) (hA : MeasurableSet A) : root (Y t ⁻¹' A) = palmLaw A := by
    have h := congrArg (fun μ : Measure Conf => μ A) (measurePreserving_Y t).map_eq
    rw [Measure.map_apply (measurePreserving_Y t).measurable hA] at h
    exact h
  let : MeasurableSpace JointPath := ambient root
  refine ⟨hm, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA]
  exact hraw A hA

theorem Y_measurable_history {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[pairPast t] (Y s) :=
  (history_eval (ev (X := TaggedCore.Lab)) hst).snd.mono
    (fun _ h => ⟨_, h, Filter.EventuallyEq.rfl⟩) le_rfl

theorem Y_progressive : IsProgressive history Y :=
  Ginibre.Dirichlet.AugmentedFiltration.progressive_of_adapted_rightContinuous
    (fun _ => Y_measurable_history le_rfl)
    (fun w => (continuous_snd.comp w.continuous).isRightContinuous)

theorem measurable_time_Y :
    Measurable (fun p : ℝ × JointPath => Y p.1.toNNReal p.2) :=
  (continuous_snd.comp (by fun_prop : Continuous
    (fun p : ℝ × JointPath => p.2 p.1.toNNReal))).measurable

theorem measurable_time_Y_completed :
    letI : MeasurableSpace JointPath := ambient root
    Measurable (fun p : ℝ × JointPath => Y p.1.toNNReal p.2) := by
  let : MeasurableSpace JointPath := ambient root
  exact Ginibre.Dirichlet.GeneratorMartingale.measurable_time_eval Y_progressive

theorem timeDensity_memLp (b : V) (t : ℝ≥0) :
    MemLp (timeDensity b t) 2 rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  exact memLp_drift measurable_time_Y_completed
    measurePreserving_Y_completed (Lp.stronglyMeasurable b).measurable (Lp.memLp b) t

theorem timeDensity_measurable (b : V) (t : ℝ≥0) :
    Measurable[pairPast t] (timeDensity b t) := by
  let : MeasurableSpace JointPath := ambient root
  exact (Ginibre.Dirichlet.GeneratorMartingale.drift_stronglyAdapted Y_progressive
    (Lp.stronglyMeasurable b).measurable t).measurable

theorem timeDensity_ae_continuous (b : V) :
    ∀ᵐ w ∂root, Continuous (fun t => timeDensity b t w) :=
  ae_continuous_drift measurable_time_Y measurePreserving_Y
    (Lp.stronglyMeasurable b).measurable ((Lp.memLp b).integrable (by norm_num))

theorem qcPath_eval_eq {j : RelDom} {f : Conf → ℝ}
    {v : JointPath → C(ℝ≥0, ℝ)} (h : QCPath j f v) (t : ℝ≥0) :
    (fun w => v w t) =ᵐ[rootCompleted] fun w => value j (Y t w) := by
  let : MeasurableSpace JointPath := ambient root
  exact (show _ =ᵐ[rootCompleted] _ from h.2.2.1.mono fun _ hw => hw t).trans
    ((measurePreserving_Y_completed t).quasiMeasurePreserving.ae_eq_comp h.1.2.2.symm)

theorem generator_of_solve_one (x : V) :
    GeneratorPair relativeForm (value (relativeForm.solve 1 zero_lt_one x))
      (value (relativeForm.solve 1 zero_lt_one x) - x) := by
  refine ⟨_, rfl, fun j => ?_⟩
  rw [inner_sub_left]
  linarith [relativeForm.solve_spec 1 zero_lt_one x j]

theorem generator_form_dense :
    Dense {j : RelDom | ∃ b : V, GeneratorPair relativeForm (value j) b} :=
  relativeForm.solve_one_dense.mono <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, generator_of_solve_one x⟩

/-- The Dynkin expression with one all-time continuous QC value version. -/
def generatorMartingale (v : JointPath → C(ℝ≥0, ℝ)) (b : V) : RealProcess :=
  fun t w => v w t - v w 0 - timeDensity b t w


theorem timeDensity_ae_localIntegrable (b : V) :
    ∀ᵐ w ∂root, ∀ n : ℕ,
      IntegrableOn (fun r : ℝ => b (Y r.toNNReal w)) (Ioc 0 n) :=
  Ginibre.Dirichlet.GeneratorMartingale.ae_integrable_drift_horizon
    measurable_time_Y measurePreserving_Y (Lp.stronglyMeasurable b).measurable
    ((Lp.memLp b).integrable (by norm_num))

theorem timeDensity_sub_ae (b : V) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ w ∂root, timeDensity b t w - timeDensity b s w =
      ∫ r in (s : ℝ)..(t : ℝ), b (Y r.toNNReal w) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
  have ht : (s : ℝ) ≤ (t : ℝ) := hst
  filter_upwards [timeDensity_ae_localIntegrable b] with w hw
  have h₁ : IntervalIntegrable (fun r : ℝ => b (Y r.toNNReal w)) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le s.2).mpr
      ((hw n).mono_set (Ioc_subset_Ioc_right (ht.trans hn)))
  have h₂ : IntervalIntegrable (fun r : ℝ => b (Y r.toNNReal w)) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      ((hw n).mono_set (Ioc_subset_Ioc s.2 hn))
  rw [timeDensity, timeDensity, ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    add_sub_cancel_left]

/-- Integrating the actual conditional row identity in time gives the drift
pairing on an arbitrary completed joint-past event. -/
theorem timeDensity_event (b : V) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set JointPath} (hA : MeasurableSet[pairPast s] A) :
    letI : MeasurableSpace JointPath := ambient root
    (∫ w in A, timeDensity b t w - timeDensity b s w ∂rootCompleted) =
      eventFunctional (measurePreserving_Y_completed s) (history.le s A hA)
        (∫ r : ℝ in 0..((t-s : ℝ≥0) : ℝ), relativeForm.semigroup r.toNNReal b) := by
  let : MeasurableSpace JointPath := ambient root
  let a := eventFunctional (measurePreserving_Y_completed s) (history.le s A hA)
  let g : ℝ → JointPath → ℝ := fun r w => b (Y r.toNNReal w)
  have hrow (r : ℝ≥0) :
      (∫ w in A, b (Y (s+r) w) ∂rootCompleted) = a (relativeForm.semigroup r b) := by
    rw [eventFunctional_eq (measurePreserving_Y_completed s) (history.le s A hA)
      Filter.EventuallyEq.rfl]
    exact environment_conditional s r b A hA
  have ht : (s : ℝ) ≤ (t : ℝ) := hst
  have hF : Integrable (uncurry g)
      ((volume.restrict (uIoc (s : ℝ) (t : ℝ))).prod (rootCompleted.restrict A)) := by
    rw [uIoc_of_le ht]
    exact (Ginibre.Dirichlet.GeneratorMartingale.integrable_time_prod
      measurable_time_Y_completed measurePreserving_Y_completed
      (Lp.stronglyMeasurable b).measurable ((Lp.memLp b).integrable (by norm_num))
      (s : ℝ) (t : ℝ)).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have he : (∫ w in A, timeDensity b t w - timeDensity b s w ∂rootCompleted) =
      ∫ w in A, (∫ r in (s : ℝ)..(t : ℝ), g r w) ∂rootCompleted :=
    integral_congr_ae (ae_restrict_of_ae (show ∀ᵐ w ∂rootCompleted, _ from timeDensity_sub_ae b hst))
  rw [he, ← intervalIntegral_integral_swap hF]
  let k : ℝ → ℝ := fun u => ∫ w in A, g u w ∂rootCompleted
  have hShift : (∫ r : ℝ in 0..((t-s : ℝ≥0) : ℝ), k (r + (s : ℝ))) =
      ∫ r in (s : ℝ)..(t : ℝ), k r := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, NNReal.coe_sub hst, sub_add_cancel]
  change (∫ r in (s : ℝ)..(t : ℝ), k r) = a _
  rw [← hShift, ← a.intervalIntegral_comp_comm
    (f := fun r : ℝ => relativeForm.semigroup r.toNNReal b)
    (((relativeForm.semigroup_continuous b).comp continuous_real_toNNReal).intervalIntegrable
      0 ((t-s : ℝ≥0) : ℝ))]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (show 0 ≤ ((t-s : ℝ≥0) : ℝ) from (t-s).2)] at hr
  have hsub : (r + (s : ℝ)).toNNReal = s + r.toNNReal := by
    calc
      _ = r.toNNReal + (s : ℝ).toNNReal := Real.toNNReal_add hr.1 s.2
      _ = _ := by simp [add_comm]
  change (∫ w in A, b (Y (r + (s : ℝ)).toNNReal w) ∂rootCompleted) = _
  rw [hsub]
  exact hrow r.toNNReal

theorem qcPath_memLp {j : RelDom} {f : Conf → ℝ} {v : JointPath → C(ℝ≥0, ℝ)}
    (h : QCPath j f v) (t : ℝ≥0) : MemLp (fun w => v w t) 2 rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  exact ((Lp.memLp (value j)).comp_measurePreserving (measurePreserving_Y_completed t)).ae_eq
    (qcPath_eval_eq h t).symm

/-- The generator-domain Dynkin martingale in the actual completed joint
history, evaluated with any qualifying path representative. -/
theorem generator_squareMartingale {j : RelDom} {f : Conf → ℝ}
    {v : JointPath → C(ℝ≥0, ℝ)} (h : QCPath j f v) {b : V}
    (hb : GeneratorPair relativeForm (value j) b) :
    SquareMartingale (generatorMartingale v b) := by
  let : MeasurableSpace JointPath := ambient root
  have hq (r : ℝ≥0) := qcPath_memLp h r
  have hm (r : ℝ≥0) : MemLp (generatorMartingale v b r) 2 rootCompleted :=
    ((hq r).sub (hq 0)).sub (timeDensity_memLp b r)
  have hi (r : ℝ≥0) : Integrable (generatorMartingale v b r) rootCompleted :=
    (hm r).integrable (by norm_num)
  have hv (r : ℝ≥0) : Integrable (fun w => v w r) rootCompleted :=
    (hq r).integrable (by norm_num)
  have hd (r : ℝ≥0) : Integrable (timeDensity b r) rootCompleted :=
    (timeDensity_memLp b r).integrable (by norm_num)
  refine ⟨⟨fun t => ⟨((h.2.2.2 t).sub
    ((h.2.2.2 0).mono (history.mono zero_le) le_rfl)).sub (timeDensity_measurable b t), hi t⟩,
    ?_⟩, hm, ?_⟩
  · intro s t hst A hA
    let a := eventFunctional (measurePreserving_Y_completed s) (history.le s A hA)
    have he (r : ℝ≥0) : (∫ w in A, v w r ∂rootCompleted) =
        ∫ w in A, value j (Y r w) ∂rootCompleted :=
      integral_congr_ae (ae_restrict_of_ae (qcPath_eval_eq h r))
    have hc := environment_conditional s (t - s) (value j) A hA
    rw [show s + (t - s) = t by rw [add_comm, tsub_add_cancel_of_le hst]] at hc
    have hp : (∫ w in A, v w t ∂rootCompleted) - (∫ w in A, v w s ∂rootCompleted) =
        a (relativeForm.semigroup (t-s) (value j) - value j) := by
      rw [he, he, hc, map_sub]
      exact congrArg₂ (· - ·)
        (eventFunctional_eq (measurePreserving_Y_completed s) (history.le s A hA)
          Filter.EventuallyEq.rfl).symm
        (eventFunctional_eq (measurePreserving_Y_completed s) (history.le s A hA)
          Filter.EventuallyEq.rfl).symm
    rw [semigroup_sub_eq_integral relativeForm hb (t-s), ← timeDensity_event b hst hA,
      integral_sub (hd t).integrableOn (hd s).integrableOn] at hp
    have hsep (r : ℝ≥0) : (∫ w in A, generatorMartingale v b r w ∂rootCompleted) =
        (∫ w in A, v w r ∂rootCompleted) - (∫ w in A, v w 0 ∂rootCompleted) -
          ∫ w in A, timeDensity b r w ∂rootCompleted := by
      change (∫ w in A, (v w r - v w 0) - timeDensity b r w ∂rootCompleted) = _
      exact (integral_sub ((hv r).integrableOn.sub (hv 0).integrableOn)
        (hd r).integrableOn).trans (congrArg (fun x => x - ∫ w in A, timeDensity b r w ∂rootCompleted)
          (integral_sub (hv r).integrableOn (hv 0).integrableOn))
    rw [hsep, hsep]
    linarith
  · filter_upwards [timeDensity_ae_continuous b] with w hw
    exact ⟨by simp [generatorMartingale, timeDensity], ((v w).continuous.sub continuous_const).sub hw⟩


theorem timeDensity_raw_measurable (b : V) (t : ℝ≥0) :
    Measurable (timeDensity b t) := by
  have hb := (Lp.stronglyMeasurable b).measurable.comp measurable_time_Y
  rw [show timeDensity b t = (fun w => ∫ r in Ioc (0:ℝ) (t:ℝ), b (Y r.toNNReal w)) from
    funext fun w => intervalIntegral.integral_of_le (f := fun r => b (Y r.toNNReal w)) t.2]
  exact (hb.stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ioc 0 (t : ℝ)))).measurable

/-- The drift is an L² error of order t, uniformly over all real t ≥ 0. -/
theorem timeDensity_secondMoment_le (b : V) (t : ℝ≥0) :
    (∫ w, (timeDensity b t w)^2 ∂root) ≤ (t : ℝ)^2 * ‖b‖^2 := by
  let ν := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  let g : ℝ × JointPath → ℝ := fun p => b (Y p.1.toNNReal p.2)
  have hm : Measurable g := (Lp.stronglyMeasurable b).measurable.comp measurable_time_Y
  have hsq : Integrable (fun η => ‖b η‖ ^ 2) palmLaw :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp b).aestronglyMeasurable).mp (Lp.memLp b)
  have hprod : Integrable (fun p => ‖g p‖^2) (ν.prod root) :=
    Ginibre.Dirichlet.GeneratorMartingale.integrable_time_prod measurable_time_Y
      measurePreserving_Y ((Lp.stronglyMeasurable b).measurable.norm.pow_const 2) hsq 0 t
  have hmass : ν.real univ = (t : ℝ) := by
    rw [Measure.real_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioc, sub_zero]
    exact ENNReal.toReal_ofReal t.2
  have hs : (∫ η, ‖b η‖ ^ 2 ∂palmLaw) = ‖b‖ ^ 2 := by
    simpa [Real.inner_apply, Real.norm_eq_abs, sq_abs, pow_two] using
      ((L2.inner_def (𝕜 := ℝ) b b).symm.trans (real_inner_self_eq_norm_sq b))
  have hF :
      (∫ w, ∫ r, ‖g (r,w)‖^2 ∂ν ∂root) = (t : ℝ) * ‖b‖^2 := by
    rw [← integral_integral_swap hprod]
    have he (r : ℝ) : (∫ w, ‖g (r,w)‖^2 ∂root) = ‖b‖^2 := by
      change (∫ w, ‖b (Y r.toNNReal w)‖^2 ∂root) = _
      rw [← integral_map (measurePreserving_Y r.toNNReal).measurable.aemeasurable
        ((Lp.stronglyMeasurable b).measurable.norm.pow_const 2).aestronglyMeasurable,
        (measurePreserving_Y r.toNNReal).map_eq, hs]
    simp only [he, integral_const, smul_eq_mul, hmass]
  have hLp : MemLp (timeDensity b t) 2 root :=
    memLp_drift measurable_time_Y measurePreserving_Y (Lp.stronglyMeasurable b).measurable
      (Lp.memLp b) t
  calc
    _ ≤ ∫ w, (t : ℝ) * ∫ r, ‖g (r,w)‖^2 ∂ν ∂root := by
      apply integral_mono_ae hLp.integrable_sq (hprod.integral_prod_right.const_mul _)
      filter_upwards [hprod.prod_left_ae] with w hw
      have hp : MemLp (fun r => g (r,w)) 2 ν :=
        (memLp_two_iff_integrable_sq_norm
          (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr hw
      have hTime : timeDensity b t w = ∫ r, g (r,w) ∂ν :=
        intervalIntegral.integral_of_le (f := fun r => g (r,w)) t.2
      rw [hTime]
      simpa only [hmass, Real.norm_eq_abs, sq_abs] using
        Ginibre.Dirichlet.GeneratorMartingale.integral_sq_le hp
    _ = _ := by rw [integral_const_mul, hF]; ring

theorem timeDensity_stationary_increment (b : V) (s h : ℝ≥0) :
    ∀ᵐ w ∂root, timeDensity b (s+h) w - timeDensity b s w =
      timeDensity b h (SegmentLaw.centeredFuture s w) := by
  filter_upwards [timeDensity_sub_ae b (le_self_add : s ≤ s+h)] with w hw
  rw [hw]
  let g : ℝ → ℝ := fun r => b (Y r.toNNReal w)
  have hs : (∫ r in 0..(h : ℝ), g (r + (s : ℝ))) = ∫ r in (s : ℝ)..((s+h : ℝ≥0) : ℝ), g r := by
    rw [intervalIntegral.integral_comp_add_right (f := g), zero_add, NNReal.coe_add, add_comm]
  change (∫ r in (s : ℝ)..((s+h : ℝ≥0) : ℝ), g r) =
    ∫ r in 0..(h : ℝ), b (Y r.toNNReal (SegmentLaw.centeredFuture s w))
  rw [← hs]
  apply intervalIntegral.integral_congr
  intro r hr
  have hr' : 0 ≤ r := (uIcc_of_le (show (0:ℝ) ≤ (h:ℝ) from h.2) ▸ hr).1
  have hsub : (r + (s : ℝ)).toNNReal = s + r.toNNReal :=
    (Real.toNNReal_add hr' s.2).trans (by simp [add_comm])
  change b (Y (r + (s : ℝ)).toNNReal w) = b (Y (s+r.toNNReal) w)
  rw [hsub]

theorem generator_stationary_increment {j : RelDom} {f : Conf → ℝ}
    {v : JointPath → C(ℝ≥0, ℝ)} (hv : QCPath j f v) (b : V) (s h : ℝ≥0) :
    ∀ᵐ w ∂root, generatorMartingale v b (s+h) w - generatorMartingale v b s w =
      generatorMartingale v b h (SegmentLaw.centeredFuture s w) := by
  filter_upwards [hv.2.2.1, (measurePreserving_centeredFuture s).quasiMeasurePreserving.ae
    hv.2.2.1, timeDensity_stationary_increment b s h] with w hw hsw hb
  simp only [generatorMartingale, hw, hsw]
  have hy (r : ℝ≥0) : Y r (SegmentLaw.centeredFuture s w) = Y (s+r) w := rfl
  simp only [hy, add_zero]
  linarith

/-- The short-time second moment of the operator-domain residual divided by
elapsed time tends to zero. -/
theorem generator_residual_zero_energy (b : V) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ w, (timeDensity b h.toNNReal w)^2 ∂root)
      (𝓝[>] 0) (𝓝 0) := by
  have hupper : Tendsto (fun h : ℝ => h * ‖b‖^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, id_eq] using ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left
      nhdsWithin_le_nhds).mul_const (‖b‖^2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact mul_nonneg (inv_nonneg.mpr hh.le) (integral_nonneg (fun _ => sq_nonneg _))
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hb := timeDensity_secondMoment_le b h.toNNReal
    rw [Real.coe_toNNReal _ hh.le] at hb
    calc
      _ ≤ h⁻¹ * (h^2 * ‖b‖^2) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hh.le)
      _ = _ := by field_simp


/-- The event-test contract gives the Mathlib martingale on the same history. -/
theorem pairMartingale_martingale {M : RealProcess} (hM : PairMartingale M) :
    Martingale M history rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  refine ⟨fun t => (hM.1 t).1.stronglyMeasurable, fun s t hst => ?_⟩
  exact (ae_eq_condExp_of_forall_setIntegral_eq (history.le s) (hM.1 t).2
    (fun _ _ _ => (hM.1 s).2.integrableOn)
    (fun A hA _ => (hM.2 s t hst A hA).symm)
    (hM.1 s).1.stronglyMeasurable.aestronglyMeasurable).symm

/-- A square-integrable completed-past observable is orthogonal to a later
square-integrable martingale increment. -/
theorem past_mul_martingale_increment {M : RealProcess} (hM : SquareMartingale M)
    {s t : ℝ≥0} (hst : s ≤ t) {F : JointPath → ℝ}
    (hF : Measurable[pairPast s] F) (hL : MemLp F 2 rootCompleted) :
    (∫ w, F w * (M t w - M s w) ∂rootCompleted) = 0 := by
  let : MeasurableSpace JointPath := ambient root
  let dM := M t - M s
  have hdi : Integrable dM rootCompleted := (hM.1.1 t).2.sub (hM.1.1 s).2
  have hI : Integrable (F * dM) rootCompleted :=
    hL.integrable_mul ((hM.2.1 t).sub (hM.2.1 s))
  have hCE : rootCompleted[dM | history s] =ᵐ[rootCompleted] 0 := by
    apply EventuallyEq.symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (history.le s) hdi
      (fun _ _ _ => (integrable_zero _ _ _).integrableOn) ?_
      stronglyMeasurable_zero.aestronglyMeasurable
    intro A hA _
    change (∫ w in A, (0 : ℝ) ∂rootCompleted) =
      ∫ w in A, (M t w - M s w) ∂rootCompleted
    rw [integral_sub (hM.1.1 t).2.integrableOn (hM.1.1 s).2.integrableOn, hM.1.2 s t hst A hA,
      sub_self]
    simp
  have hpull := condExp_mul_of_stronglyMeasurable_left hF.stronglyMeasurable hI hdi
  change (∫ w, (F * dM) w ∂rootCompleted) = 0
  rw [← integral_condExp (history.le s)]
  apply integral_eq_zero_of_ae
  filter_upwards [hpull, hCE] with w hw hh
  change rootCompleted[F * dM | pairPast s] w = 0
  change rootCompleted[dM | pairPast s] w = 0 at hh
  rw [hw, Pi.mul_apply, hh, mul_zero]

private theorem rootCompleted_trim :
    rootCompleted.trim (le_eventuallyMeasurableSpace :
      ContinuousMap.measurableSpace ≤ ambient root) = root := by
  ext A hA
  rw [trim_measurableSet_eq _ hA]
  exact Measure.completion_apply root A

theorem integral_completed_eq {g : JointPath → ℝ} (hg : Measurable g) :
    (∫ w, g w ∂rootCompleted) = ∫ w, g w ∂root :=
  (integral_trim le_eventuallyMeasurableSpace hg.stronglyMeasurable).trans
    (congrArg (fun μ : Measure JointPath => ∫ w, g w ∂μ) rootCompleted_trim)

theorem generator_raw_measurable {v : JointPath → C(ℝ≥0, ℝ)} (hv : Measurable v)
    (b : V) (t : ℝ≥0) : Measurable (generatorMartingale v b t) :=
  (((ContinuousMap.measurable_eval t).comp hv).sub
    ((ContinuousMap.measurable_eval 0).comp hv)).sub (timeDensity_raw_measurable b t)

theorem generator_raw_memLp {j : RelDom} {f : Conf → ℝ}
    {v : JointPath → C(ℝ≥0, ℝ)} (h : QCPath j f v) (b : V) (t : ℝ≥0) :
    MemLp (generatorMartingale v b t) 2 root := by
  have hq (r : ℝ≥0) : MemLp (fun w => v w r) 2 root :=
    ((Lp.memLp (value j)).comp_measurePreserving (measurePreserving_Y r)).ae_eq
      (show _ =ᵐ[root] _ from (qcPath_eval_eq h r).symm)
  exact ((hq t).sub (hq 0)).sub (memLp_drift measurable_time_Y measurePreserving_Y
    (Lp.stronglyMeasurable b).measurable (Lp.memLp b) t)

/-- Stationarity makes the scalar martingale second moment additive in time. -/
theorem generator_secondMoment_add {j : RelDom} {f : Conf → ℝ}
    {v : JointPath → C(ℝ≥0, ℝ)} (h : QCPath j f v) {b : V}
    (hb : GeneratorPair relativeForm (value j) b) (s t : ℝ≥0) :
    (∫ w, (generatorMartingale v b (s+t) w)^2 ∂root) =
      (∫ w, (generatorMartingale v b s w)^2 ∂root) +
        ∫ w, (generatorMartingale v b t w)^2 ∂root := by
  let M := generatorMartingale v b
  have hM := generator_squareMartingale h hb
  have hm := generator_raw_measurable h.2.1 b
  have hp := generator_raw_memLp h b
  have hcross : (∫ w, M s w * (M (s+t) w - M s w) ∂root) = 0 :=
    (integral_completed_eq ((hm s).mul ((hm (s+t)).sub (hm s)))).symm.trans
      (past_mul_martingale_increment hM le_self_add (hM.1.1 s).1 (hM.2.1 s))
  have hinc : (∫ w, (M (s+t) w - M s w)^2 ∂root) = ∫ w, (M t w)^2 ∂root := by
    calc
      _ = ∫ w, (M t (SegmentLaw.centeredFuture s w))^2 ∂root :=
        integral_congr_ae ((generator_stationary_increment h b s t).mono
          fun _ hw => congrArg (· ^ 2) hw)
      _ = _ := by
        rw [← integral_map (measurePreserving_centeredFuture s).measurable.aemeasurable
          ((hm t).pow_const 2).aestronglyMeasurable, (measurePreserving_centeredFuture s).map_eq]
  have hsum (w : JointPath) : (M (s+t) w)^2 =
      ((M s w)^2 + (M (s+t) w - M s w)^2) + 2 * (M s w * (M (s+t) w - M s w)) := by ring
  change (∫ w, (M (s+t) w)^2 ∂root) = _
  simp_rw [hsum]
  have h1 : Integrable (fun w => (M s w)^2) root := (hp s).integrable_sq
  have h2 : Integrable (fun w => (M (s+t) w - M s w)^2) root :=
    ((hp (s+t)).sub (hp s)).integrable_sq
  have h3 : Integrable (fun w => M s w * (M (s+t) w - M s w)) root :=
    (hp s).integrable_mul ((hp (s+t)).sub (hp s))
  calc
    _ = ((∫ w, (M s w)^2 ∂root) + ∫ w, (M (s+t) w - M s w)^2 ∂root) +
        2 * ∫ w, M s w * (M (s+t) w - M s w) ∂root := by
      exact (integral_add (h1.add h2) (h3.const_mul 2)).trans
        (congrArg₂ (· + ·) (integral_add h1 h2) (integral_const_mul 2 _))
    _ = _ := by rw [hinc, hcross]; ring

theorem norm_toLp_sq {g : JointPath → ℝ} (h : MemLp g 2 root) :
    ‖h.toLp g‖^2 = ∫ w, (g w)^2 ∂root := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (h.coeFn_toLp.mono fun _ hw => by
    simp only [Real.inner_apply, hw, pow_two])

theorem qcPath_secondMoment_increment {j : RelDom} {f : Conf → ℝ}
    {v : JointPath → C(ℝ≥0, ℝ)} (hq : QCPath j f v) {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ w, (v w t - v w s)^2 ∂root) = 2 * RelativePathVersions.loss (t-s) (value j) := by
  refine (integral_congr_ae ?_).trans (RelativePathVersions.square_increment _ _ _ hst)
  filter_upwards [show _ =ᵐ[root] _ from qcPath_eval_eq hq t,
    show _ =ᵐ[root] _ from qcPath_eval_eq hq s] with w ht hs
  simp only [ht, hs]

/-- The normalized second moment at short times converges to twice the
relative energy. -/
theorem generator_secondMoment_secant {j : RelDom} {f : Conf → ℝ}
    {v : JointPath → C(ℝ≥0, ℝ)} (hq : QCPath j f v) (b : V) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ w, (generatorMartingale v b h.toNNReal w)^2 ∂root)
      (𝓝[>] 0) (𝓝 (2 * E j j)) := by
  let F (t : ℝ≥0) : JointPath → ℝ := fun w => v w t - v w 0
  let B (t : ℝ≥0) := timeDensity b t
  have hF (t : ℝ≥0) : MemLp (F t) 2 root :=
    (show MemLp (fun w => v w t) 2 root from
      ((Lp.memLp (value j)).comp_measurePreserving (measurePreserving_Y t)).ae_eq
        (show _ =ᵐ[root] _ from (qcPath_eval_eq hq t).symm)).sub
    (((Lp.memLp (value j)).comp_measurePreserving (measurePreserving_Y 0)).ae_eq
      (show _ =ᵐ[root] _ from (qcPath_eval_eq hq 0).symm))
  have hB (t : ℝ≥0) : MemLp (B t) 2 root :=
    memLp_drift measurable_time_Y measurePreserving_Y (Lp.stronglyMeasurable b).measurable
      (Lp.memLp b) t
  let p (h : ℝ) := (√(h⁻¹)) • (hF h.toNNReal).toLp (F h.toNNReal)
  let q (h : ℝ) := (√(h⁻¹)) • (hB h.toNNReal).toLp (B h.toNNReal)
  have hq0 : Tendsto (fun h => ‖q h‖^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine (generator_residual_zero_energy b).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp only [q, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (inv_nonneg.mpr hh.le), norm_toLp_sq, B]
  have hp0 : Tendsto (fun h => ‖p h‖^2) (𝓝[>] (0:ℝ)) (𝓝 (2 * E j j)) := by
    refine ((Ginibre.Dirichlet.LocalHuntContinuity.bilinear_secant relativeForm j j).const_mul
      2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp only [p, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (inv_nonneg.mpr hh.le), norm_toLp_sq, F,
      qcPath_secondMoment_increment hq (zero_le (a := h.toNNReal)), tsub_zero,
      RelativePathVersions.loss]
    rw [real_inner_comm]
    ring
  have hsqrt {u : ℝ → Lp ℝ 2 root} {r : ℝ}
      (hu : Tendsto (fun h => ‖u h‖^2) (𝓝[>] (0:ℝ)) (𝓝 r)) :
      Tendsto (fun h => ‖u h‖) (𝓝[>] (0:ℝ)) (𝓝 (√r)) :=
    ((Real.continuous_sqrt.tendsto r).comp hu).congr fun h => Real.sqrt_sq (norm_nonneg _)
  have hq' := hsqrt hq0
  rw [Real.sqrt_zero] at hq'
  have hp' := hsqrt hp0
  have hm : Tendsto (fun h => ‖p h - q h‖) (𝓝[>] (0:ℝ)) (𝓝 (√(2 * E j j))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using hp'.sub hq')
      (by simpa only [add_zero] using hp'.add hq') ?_ ?_
    · refine Eventually.of_forall fun h => sub_le_iff_le_add.mpr ?_
      simpa only [sub_add_cancel] using norm_add_le (p h - q h) (q h)
    · exact Eventually.of_forall fun h => norm_sub_le _ _
  have hE : 0 ≤ 2 * E j j := by have := relativeForm.nonneg j; positivity
  refine (show Tendsto (fun h => ‖p h - q h‖^2) _ (𝓝 (2 * E j j)) by
    simpa only [Real.sq_sqrt hE] using hm.pow 2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hsub : (hF h.toNNReal).toLp (F h.toNNReal) - (hB h.toNNReal).toLp (B h.toNNReal) =
      (generator_raw_memLp hq b h.toNNReal).toLp (generatorMartingale v b h.toNNReal) :=
    (MemLp.toLp_sub _ _).symm
  simp only [p, q, ← smul_sub, hsub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (inv_nonneg.mpr hh.le), norm_toLp_sq]

/-- The exact generator-domain martingale isometry, obtained by stationary
subdivision and the short-time secant. -/
theorem generator_secondMoment {j : RelDom} {f : Conf → ℝ}
    {v : JointPath → C(ℝ≥0, ℝ)} (h : QCPath j f v) {b : V}
    (hb : GeneratorPair relativeForm (value j) b) (t : ℝ≥0) :
    (∫ w, (generatorMartingale v b t w)^2 ∂rootCompleted) = 2 * (t : ℝ) * E j j := by
  rw [integral_completed_eq ((generator_raw_measurable h.2.1 b t).pow_const 2)]
  let F (u : ℝ≥0) := ∫ w, (generatorMartingale v b u w)^2 ∂root
  have hzero : F 0 = 0 := by simp [F, generatorMartingale, timeDensity]
  by_cases ht : t = 0
  · change F t = _
    simp [ht, hzero]
  have ht' : 0 < t := pos_iff_ne_zero.mpr ht
  let a (n : ℕ) : ℝ≥0 := t / (n+1)
  have ha_pos (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have ha : Tendsto (fun n : ℕ => (a n : ℝ)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => ha_pos n⟩
    have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)
    simpa only [mul_zero, a, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one, mul_one_div] using hlim
  have hn (u : ℝ≥0) (n : ℕ) : F (n • u) = (n : ℝ) * F u := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      have hadd : F (n • u + u) = F (n • u) + F u :=
        generator_secondMoment_add h hb (n • u) u
      rw [succ_nsmul, hadd, ih, Nat.cast_succ]
      ring
  have hsame (n : ℕ) : (a n : ℝ)⁻¹ * F (a n) = F t / (t : ℝ) := by
    have hn' : (n+1 : ℕ) • a n = t := by
      rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      dsimp [a]
      field_simp
    have hFt := hn (a n) (n+1)
    rw [hn'] at hFt
    rw [hFt, Nat.cast_add, Nat.cast_one]
    have ha' : (a n : ℝ) = (t : ℝ) / ((n : ℝ)+1) := by simp [a]
    rw [ha']
    have hden : ((n : ℝ)+1) ≠ 0 := by positivity
    have htne : (t : ℝ) ≠ 0 := ne_of_gt ht'
    field_simp
  have hs := (generator_secondMoment_secant h b).comp ha
  have hs' : Tendsto (fun _ : ℕ => F t / (t : ℝ)) atTop (𝓝 (2 * E j j)) := by
    apply hs.congr
    intro n
    simpa only [Function.comp_apply, Real.toNNReal_coe, F] using hsame n
  have he := tendsto_nhds_unique hs' tendsto_const_nhds
  change F t = _
  calc
    F t = (F t / (t : ℝ)) * (t : ℝ) := (div_mul_cancel₀ _ (show (t : ℝ) ≠ 0 from ne_of_gt ht')).symm
    _ = _ := by rw [← he]; ring

/-- Resolvent vectors approximate each relative form vector in the pinned
form norm, with their generator pairs carried by the sequence. -/
theorem exists_generator_approximation (j : RelDom) :
    ∃ (u : ℕ → RelDom) (b : ℕ → V), Tendsto u atTop (𝓝 j) ∧
      ∀ n, GeneratorPair relativeForm (value (u n)) (b n) := by
  have hd := Metric.dense_iff.mp generator_form_dense
  have hp (n : ℕ) : 0 < (1 / ((n:ℝ)+1)) := by positivity
  choose u hu hb using fun n => hd j _ (hp n)
  choose b hb using hb
  refine ⟨u, b, ?_, hb⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (show ‖u n-j‖ < _ by
      simpa only [Metric.mem_ball, dist_eq_norm] using hu n).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

set_option maxHeartbeats 800000 in
theorem timeDensity_add_ae (b c : V) (t : ℝ≥0) :
    timeDensity (b+c : V) t =ᵐ[root] timeDensity b t + timeDensity c t := by
  let ν := volume.restrict (Ioc (0:ℝ) (t:ℝ))
  let g (a : V) (r : ℝ) (w : JointPath) := a (Y r.toNNReal w)
  have hm (a : V) : Measurable (uncurry (g a)) :=
    (Lp.stronglyMeasurable a).measurable.comp measurable_time_Y
  have he : ∀ᵐ w ∂root, ∀ᵐ r ∂ν, g (b+c) r w = g b r w + g c r w := by
    apply (Measure.ae_ae_comm (μ := ν) (ν := root)
      (p := fun r w => g (b+c) r w = g b r w + g c r w)
      (measurableSet_eq_fun (hm _) ((hm _).add (hm _)))).mp
    refine Eventually.of_forall fun r => ?_
    have ha : ∀ᵐ η ∂palmLaw, (b+c : V) η = b η + c η := Lp.coeFn_add b c
    exact (measurePreserving_Y r.toNNReal).quasiMeasurePreserving.ae ha
  obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
  filter_upwards [he, timeDensity_ae_localIntegrable b, timeDensity_ae_localIntegrable c] with w hw hb hc
  have hi (a : V) : timeDensity a t w = ∫ r, g a r w ∂ν :=
    intervalIntegral.integral_of_le (f := fun r => g a r w) t.2
  change timeDensity (b+c : V) t w = timeDensity b t w + timeDensity c t w
  rw [hi, hi, hi]
  exact (integral_congr_ae hw).trans
    (integral_add ((hb n).mono_set (Ioc_subset_Ioc_right hn))
      ((hc n).mono_set (Ioc_subset_Ioc_right hn)))

theorem generator_add_pair {j k : RelDom} {b c : V}
    (hb : GeneratorPair relativeForm (value j) b)
    (hc : GeneratorPair relativeForm (value k) c) :
    GeneratorPair relativeForm (value (j+k)) (b+c) := by
  obtain ⟨j', hj, hE⟩ := hb
  obtain ⟨k', hk, hF⟩ := hc
  have hj' : j' = j := relativeForm.injective hj
  have hk' : k' = k := relativeForm.injective hk
  subst j'
  subst k'
  refine ⟨j+k, rfl, fun l => ?_⟩
  simp only [map_add, LinearMap.add_apply, hE, hF, inner_add_left, neg_add_rev]
  ring

set_option maxHeartbeats 800000 in
/-- Bilinear generator-domain isometry with the two pinned QC versions. -/
theorem generator_covariance {j k : RelDom} {f g : Conf → ℝ}
    {v u : JointPath → C(ℝ≥0, ℝ)} (hv : QCPath j f v) (hu : QCPath k g u)
    {b c : V} (hb : GeneratorPair relativeForm (value j) b)
    (hc : GeneratorPair relativeForm (value k) c) (t : ℝ≥0) :
    (∫ w, generatorMartingale v b t w * generatorMartingale u c t w ∂rootCompleted) =
      2 * (t : ℝ) * E j k := by
  obtain ⟨a, p, hp⟩ := ginInf_H7Version (j+k)
  let : MeasurableSpace JointPath := ambient root
  let M := generatorMartingale v b t
  let N := generatorMartingale u c t
  have ha (r : ℝ≥0) : ∀ᵐ w ∂rootCompleted, p w r = v w r + u w r := by
    have he : ∀ᵐ w ∂rootCompleted,
        value (j+k) (Y r w) = value j (Y r w) + value k (Y r w) := by
      rw [map_add]
      exact (measurePreserving_Y_completed r).quasiMeasurePreserving.ae (Lp.coeFn_add _ _)
    filter_upwards [qcPath_eval_eq hp r, qcPath_eval_eq hv r, qcPath_eval_eq hu r, he]
      with w hw hvw huw hew
    rw [hw, hvw, huw, hew]
  have hadd : ∀ᵐ w ∂rootCompleted, generatorMartingale p (b+c) t w = M w + N w := by
    filter_upwards [ha t, ha 0, show _ =ᵐ[rootCompleted] _ from timeDensity_add_ae b c t]
      with w h₁ h₀ hd
    change timeDensity (b+c : V) t w = timeDensity b t w + timeDensity c t w at hd
    simp only [M, N, generatorMartingale, h₁, h₀, hd]
    ring
  have hsum := generator_secondMoment hp (generator_add_pair hb hc) t
  rw [show (∫ w, (generatorMartingale p (b+c) t w)^2 ∂rootCompleted) =
    (∫ w, (M w+N w)^2 ∂rootCompleted) from
      integral_congr_ae (hadd.mono fun _ hw => congrArg (·^2) hw)] at hsum
  have hM : MemLp M 2 rootCompleted := (generator_squareMartingale hv hb).2.1 t
  have hN : MemLp N 2 rootCompleted := (generator_squareMartingale hu hc).2.1 t
  have hexp : (∫ w, (M w+N w)^2 ∂rootCompleted) =
      ((∫ w, (M w)^2 ∂rootCompleted) + ∫ w, (N w)^2 ∂rootCompleted) +
        2 * ∫ w, M w * N w ∂rootCompleted := by
    have he (w : JointPath) : (M w+N w)^2 = ((M w)^2+(N w)^2)+2*(M w*N w) := by ring
    simp_rw [he]
    exact (integral_add (hM.integrable_sq.add hN.integrable_sq)
      ((hM.integrable_mul hN).const_mul 2)).trans
      (congrArg₂ (· + ·) (integral_add hM.integrable_sq hN.integrable_sq) (integral_const_mul 2 _))
  rw [hexp, show (∫ w, (M w)^2 ∂rootCompleted) = _ from generator_secondMoment hv hb t,
    show (∫ w, (N w)^2 ∂rootCompleted) = _ from generator_secondMoment hu hc t] at hsum
  simp only [map_add, LinearMap.add_apply, relativeForm.energy_symm k j] at hsum
  change (∫ w, M w * N w ∂rootCompleted) = _
  linarith

theorem qcPath_secondMoment_increment_le {j : RelDom} {f : Conf → ℝ}
    {v : JointPath → C(ℝ≥0, ℝ)} (hq : QCPath j f v) {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ w, (v w t - v w s)^2 ∂root) ≤ 2 * ((t : ℝ) - (s : ℝ)) * E j j := by
  rw [qcPath_secondMoment_increment hq hst]
  have h := DyadicSurvival.semigroup_loss_le relativeForm (t-s) j
  rw [NNReal.coe_sub hst] at h
  exact (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (2:ℝ))).trans_eq (by ring)

/-- A deterministic mesh quadratic sum for a real process. -/
def meshSquare (N : RealProcess) (r : ℕ → ℝ≥0) (n : ℕ) (w : JointPath) : ℝ :=
  ∑ k ∈ Finset.range n, (N (r (k+1)) w - N (r k) w)^2

theorem timeDensity_increment_secondMoment_le (b : V) {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ w, (timeDensity b t w - timeDensity b s w)^2 ∂root) ≤
      ((t : ℝ) - (s : ℝ))^2 * ‖b‖^2 := by
  have hs : ∀ᵐ w ∂root, timeDensity b t w - timeDensity b s w =
      timeDensity b (t-s) (SegmentLaw.centeredFuture s w) := by
    simpa only [add_tsub_cancel_of_le hst] using timeDensity_stationary_increment b s (t-s)
  calc
    _ = ∫ w, (timeDensity b (t-s) (SegmentLaw.centeredFuture s w))^2 ∂root :=
      integral_congr_ae (hs.mono fun _ hw => congrArg (· ^ 2) hw)
    _ = ∫ w, (timeDensity b (t-s) w)^2 ∂root := by
      rw [← integral_map (measurePreserving_centeredFuture s).measurable.aemeasurable
        ((timeDensity_raw_measurable b (t-s)).pow_const 2).aestronglyMeasurable,
        (measurePreserving_centeredFuture s).map_eq]
    _ ≤ _ := by
      simpa only [NNReal.coe_sub hst] using timeDensity_secondMoment_le b (t-s)

/-- A finite deterministic mesh of width at most `δ` has drift quadratic
sum of expectation at most `δ` times the interval length times `‖b‖²`. -/
theorem timeDensity_meshSquare_le (b : V) {r : ℕ → ℝ≥0} {n : ℕ} {δ : ℝ}
    (hmono : Monotone r) (hwidth : ∀ k < n, (r (k+1) : ℝ) - (r k : ℝ) ≤ δ) :
    (∫ w, meshSquare (timeDensity b) r n w ∂root) ≤
      δ * ((r n : ℝ) - (r 0 : ℝ)) * ‖b‖^2 := by
  have hLp (t : ℝ≥0) : MemLp (timeDensity b t) 2 root :=
    memLp_drift measurable_time_Y measurePreserving_Y (Lp.stronglyMeasurable b).measurable
      (Lp.memLp b) t
  unfold meshSquare
  have hInt (k : ℕ) : Integrable (fun w =>
      (timeDensity b (r (k+1)) w - timeDensity b (r k) w)^2) root :=
    ((hLp (r (k+1))).sub (hLp (r k))).integrable_sq
  rw [integral_finsetSum _ (fun k _ => hInt k)]
  have hsum (n : ℕ) :
      (∑ k ∈ Finset.range n, δ * ((r (k+1) : ℝ) - (r k : ℝ)) * ‖b‖^2) =
        δ * ((r n : ℝ) - (r 0 : ℝ)) * ‖b‖^2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [← hsum]
  apply Finset.sum_le_sum
  intro k hk
  have hstep : r k ≤ r (k+1) := hmono (Nat.le_succ k)
  have hnonneg : 0 ≤ (r (k+1) : ℝ) - (r k : ℝ) := sub_nonneg.mpr hstep
  exact (timeDensity_increment_secondMoment_le b hstep).trans
    (mul_le_mul_of_nonneg_right (by
      simpa only [pow_two, mul_comm δ] using
        mul_le_mul_of_nonneg_left (hwidth k (Finset.mem_range.mp hk)) hnonneg) (sq_nonneg _))

/-- The required residual uses the same QC path and martingale as the
decomposition, at all deterministic times and on arbitrary vanishing meshes. -/
def ZeroEnergyResidual (v : JointPath → C(ℝ≥0, ℝ)) (M : RealProcess) : Prop :=
  let N : RealProcess := fun t w => v w t - v w 0 - M t w
  (∀ s t : ℝ≥0, ∀ᵐ w ∂root, N (s+t) w - N s w = N t (SegmentLaw.centeredFuture s w)) ∧
  Tendsto (fun h : ℝ => h⁻¹ * ∫ w, (N h.toNNReal w)^2 ∂root) (𝓝[>] 0) (𝓝 0) ∧
  ∀ (T : ℝ≥0) (r : ℕ → ℕ → ℝ≥0) (n : ℕ → ℕ) (δ : ℕ → ℝ),
    (∀ i, Monotone (r i) ∧ r i 0 = 0 ∧ r i (n i) = T ∧
      ∀ k < n i, (r i (k+1) : ℝ) - (r i k : ℝ) ≤ δ i) →
    Tendsto δ atTop (𝓝 0) →
    InProb root atTop (fun i => meshSquare N (r i) (n i)) 0


/-- The zero-energy residual, including vanishing quadratic sums on arbitrary
deterministic meshes, for the generator representation. -/
theorem generator_zeroEnergyResidual (v : JointPath → C(ℝ≥0, ℝ)) (b : V) :
    ZeroEnergyResidual v (generatorMartingale v b) := by
  have he : (fun t w => v w t - v w 0 - generatorMartingale v b t w) = timeDensity b := by
    funext t w
    simp only [generatorMartingale, sub_sub_cancel]
  unfold ZeroEnergyResidual
  rw [he]
  refine ⟨timeDensity_stationary_increment b, generator_residual_zero_energy b, ?_⟩
  intro T r n δ hr hδ ε hε
  have hlim : Tendsto (fun i => ENNReal.ofReal (δ i * (T : ℝ) * ‖b‖^2 / ε)) atTop (𝓝 0) := by
    have h := (hδ.mul_const ((T:ℝ) * ‖b‖^2 / ε))
    simpa only [zero_mul, ENNReal.ofReal_zero, Function.comp_def, mul_assoc, mul_div_assoc] using
      (ENNReal.continuous_ofReal.tendsto _).comp h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun _ => zero_le
  · refine Eventually.of_forall fun i => ?_
    let G := meshSquare (timeDensity b) (r i) (n i)
    have hG (w : JointPath) : 0 ≤ G w := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hm : Measurable G :=
      Finset.measurable_sum _ fun k _ =>
        ((timeDensity_raw_measurable b _).sub (timeDensity_raw_measurable b _)).pow_const 2
    have hp (t : ℝ≥0) : MemLp (timeDensity b t) 2 root :=
      memLp_drift measurable_time_Y measurePreserving_Y (Lp.stronglyMeasurable b).measurable
        (Lp.memLp b) t
    have hi : Integrable G root := integrable_finsetSum _ fun k _ =>
      ((hp (r i (k+1))).sub (hp (r i k))).integrable_sq
    obtain ⟨hmr, h0, hT, hW⟩ := hr i
    have hbound := timeDensity_meshSquare_le b hmr hW
    rw [h0, hT] at hbound
    simp only [NNReal.coe_zero, sub_zero] at hbound
    change root {w | ε < |G w - 0|} ≤ _
    simp only [sub_zero, abs_of_nonneg (hG _)]
    rw [ENNReal.ofReal_div_of_pos hε,
      ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)]
    calc
      _ ≤ ENNReal.ofReal ε * root {w | ENNReal.ofReal ε ≤ ENNReal.ofReal (G w)} := by
        rw [mul_comm]
        gcongr
        exact fun hw => ENNReal.ofReal_le_ofReal (le_of_lt hw)
      _ ≤ ∫⁻ w, ENNReal.ofReal (G w) ∂root := mul_meas_ge_le_lintegral hm.ennreal_ofReal _
      _ ≤ _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hG)]
        exact ENNReal.ofReal_le_ofReal hbound

/-- The full-domain Dynkin construction with the zero-energy residual. -/
def EnvMartsQCWithResidual : Prop :=
  ∃ m : RelDom → RealProcess, EnvMartsQC m ∧
    ∀ j : RelDom, ∃ (f : Conf → ℝ) (v : JointPath → C(ℝ≥0, ℝ)),
      QCPath j f v ∧ ZeroEnergyResidual v (m j)

/-- Fixed-time rooted L² class of the generator expression. -/
def generatorLp {j : RelDom} {f : Conf → ℝ} {v : JointPath → C(ℝ≥0, ℝ)}
    (h : QCPath j f v) (b : V) (t : ℝ≥0) : Lp ℝ 2 root :=
  (generator_raw_memLp h b t).toLp (generatorMartingale v b t)

theorem generatorLp_covariance {j k : RelDom} {f g : Conf → ℝ}
    {v u : JointPath → C(ℝ≥0, ℝ)} (hv : QCPath j f v) (hu : QCPath k g u)
    {b c : V} (hb : GeneratorPair relativeForm (value j) b)
    (hc : GeneratorPair relativeForm (value k) c) (t : ℝ≥0) :
    inner ℝ (generatorLp hv b t) (generatorLp hu c t) = 2 * (t : ℝ) * E j k := by
  calc
    _ = ∫ w, generatorMartingale v b t w * generatorMartingale u c t w ∂root := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(generator_raw_memLp hv b t).coeFn_toLp,
        (generator_raw_memLp hu c t).coeFn_toLp] with w hw hz
      change inner ℝ ((generator_raw_memLp hv b t).toLp _ w)
        ((generator_raw_memLp hu c t).toLp _ w) = _
      simp only [Real.inner_apply, hw, hz]
    _ = ∫ w, generatorMartingale v b t w * generatorMartingale u c t w ∂rootCompleted :=
      (integral_completed_eq
        ((generator_raw_measurable hv.2.1 b t).mul (generator_raw_measurable hu.2.1 c t))).symm
    _ = _ := generator_covariance hv hu hb hc t

/-- The generator isometry bounds the fixed-time approximation error in the
literal relative graph norm. -/
theorem generatorLp_dist_le {j k : RelDom} {f g : Conf → ℝ}
    {v u : JointPath → C(ℝ≥0, ℝ)} (hv : QCPath j f v) (hu : QCPath k g u)
    {b c : V} (hb : GeneratorPair relativeForm (value j) b)
    (hc : GeneratorPair relativeForm (value k) c) (t : ℝ≥0) :
    dist (generatorLp hv b t) (generatorLp hu c t) ≤ √(2 * (t : ℝ)) * dist j k := by
  have hpos : 0 ≤ 2 * (t : ℝ) := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [dist_eq_norm, dist_eq_norm, mul_pow, Real.sq_sqrt hpos]
  have he : ‖generatorLp hv b t - generatorLp hu c t‖^2 = 2 * (t : ℝ) * E (j-k) (j-k) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      generatorLp_covariance hv hv hb hb, generatorLp_covariance hv hu hb hc,
      generatorLp_covariance hu hv hc hb, generatorLp_covariance hu hu hc hc]
    simp only [map_sub, LinearMap.sub_apply]
    ring
  rw [he, relativeForm.graph_norm_sq]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hpos

/-- For any generator approximation in the form norm, its fixed-time rooted
L² martingales converge. -/
theorem generatorLp_tendsto {j : RelDom} {u : ℕ → RelDom} {b : ℕ → V}
    {f : ℕ → Conf → ℝ} {v : ℕ → JointPath → C(ℝ≥0, ℝ)}
    (hv : ∀ n, QCPath (u n) (f n) (v n))
    (hb : ∀ n, GeneratorPair relativeForm (value (u n)) (b n))
    (hu : Tendsto u atTop (𝓝 j)) (t : ℝ≥0) :
    ∃ m : Lp ℝ 2 root, Tendsto (fun n => generatorLp (hv n) (b n) t) atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr ?_)
  intro ε hε
  let C := √(2 * (t : ℝ))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hpos : 0 < ε / (C+1) := div_pos hε (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq _ hpos
  refine ⟨N, fun m hm n hn => ?_⟩
  have hdist := hN m hm n hn
  have hsp : C * dist (u m) (u n) < ε := by
    calc
      _ ≤ (C+1) * dist (u m) (u n) := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < _ := by
        have h := (lt_div_iff₀ (show 0 < C+1 by positivity)).mp hdist
        simpa only [mul_comm] using h
  exact (generatorLp_dist_le (hv m) (hv n) (hb m) (hb n) t).trans_lt hsp

/-- A graph-norm approximation with chosen QC representatives of each
operator-domain value. -/
structure GeneratorApprox (j : RelDom) where
  vec : ℕ → RelDom
  gen : ℕ → V
  state : ℕ → Conf → ℝ
  path : ℕ → JointPath → C(ℝ≥0, ℝ)
  tendsto_vec : Tendsto vec atTop (𝓝 j)
  pair : ∀ n, GeneratorPair relativeForm (value (vec n)) (gen n)
  qc : ∀ n, QCPath (vec n) (state n) (path n)

theorem generatorApprox_nonempty (j : RelDom) : Nonempty (GeneratorApprox j) := by
  obtain ⟨u, b, hu, hb⟩ := exists_generator_approximation j
  choose f v hv using fun n => ginInf_H7Version (u n)
  exact ⟨⟨u,b,f,v,hu,hb,hv⟩⟩

def GeneratorApprox.lp {j : RelDom} (a : GeneratorApprox j) (t : ℝ≥0) (n : ℕ) : Lp ℝ 2 root :=
  generatorLp (a.qc n) (a.gen n) t

theorem GeneratorApprox.lp_tendsto {j : RelDom} (a : GeneratorApprox j) (t : ℝ≥0) :
    ∃ m : Lp ℝ 2 root, Tendsto (a.lp t) atTop (𝓝 m) :=
  generatorLp_tendsto a.qc a.pair a.tendsto_vec t

theorem generatorApprox_limit_eq {j : RelDom} {a b : GeneratorApprox j}
    {t : ℝ≥0} {u v : Lp ℝ 2 root}
    (ha : Tendsto (a.lp t) atTop (𝓝 u)) (hb : Tendsto (b.lp t) atTop (𝓝 v)) :
    u = v := by
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  have h := (a.tendsto_vec.dist b.tendsto_vec).const_mul (√(2 * (t : ℝ)))
  simp only [dist_self, mul_zero] at h
  exact le_of_tendsto_of_tendsto' (ha.dist hb) h fun n =>
    generatorLp_dist_le (a.qc n) (b.qc n) (a.pair n) (b.pair n) t

/-- Each form vector determines a unique fixed-time rooted L² limit, uniform
over the choice of the form approximation and QC versions in the sequence. -/
theorem exists_unique_formMartingaleLp (j : RelDom) (t : ℝ≥0) :
    ∃! m : Lp ℝ 2 root, ∀ a : GeneratorApprox j, Tendsto (a.lp t) atTop (𝓝 m) := by
  obtain ⟨a⟩ := generatorApprox_nonempty j
  obtain ⟨m, hm⟩ := a.lp_tendsto t
  refine ⟨m, fun b => ?_, fun u hu => tendsto_nhds_unique (hu a) hm⟩
  obtain ⟨m', hm'⟩ := b.lp_tendsto t
  rw [generatorApprox_limit_eq hm hm']
  exact hm'

/-- The unique fixed-time L² martingale vector for the whole form domain. -/
def formMartingaleLp (j : RelDom) (t : ℝ≥0) : Lp ℝ 2 root :=
  (exists_unique_formMartingaleLp j t).exists.choose

theorem tendsto_formMartingaleLp {j : RelDom} (a : GeneratorApprox j) (t : ℝ≥0) :
    Tendsto (a.lp t) atTop (𝓝 (formMartingaleLp j t)) :=
  (exists_unique_formMartingaleLp j t).exists.choose_spec a

theorem formMartingaleLp_generator {j : RelDom} {f : Conf → ℝ}
    {v : JointPath → C(ℝ≥0, ℝ)} (hv : QCPath j f v)
    {b : V} (hb : GeneratorPair relativeForm (value j) b) (t : ℝ≥0) :
    formMartingaleLp j t = generatorLp hv b t := by
  let a : GeneratorApprox j :=
    ⟨fun _ => j, fun _ => b, fun _ => f, fun _ => v, tendsto_const_nhds, fun _ => hb, fun _ => hv⟩
  exact tendsto_nhds_unique (tendsto_formMartingaleLp a t) tendsto_const_nhds

/-- Exact covariance of the canonical fixed-time L² vectors on the full
relative form domain. -/
theorem formMartingaleLp_covariance (j k : RelDom) (t : ℝ≥0) :
    inner ℝ (formMartingaleLp j t) (formMartingaleLp k t) = 2 * (t : ℝ) * E j k := by
  obtain ⟨a⟩ := generatorApprox_nonempty j
  obtain ⟨b⟩ := generatorApprox_nonempty k
  have hL := (tendsto_formMartingaleLp a t).inner (𝕜 := ℝ) (tendsto_formMartingaleLp b t)
  have hV := (relativeForm.incl.continuous.tendsto _).comp a.tendsto_vec
  have hW := (relativeForm.incl.continuous.tendsto _).comp b.tendsto_vec
  have hR := ((a.tendsto_vec.inner (𝕜 := ℝ) b.tendsto_vec).sub (hV.inner (𝕜 := ℝ) hW)).const_mul (2*(t:ℝ))
  have hE (u v : RelDom) : E u v = inner ℝ u v - inner ℝ (value u) (value v) := by
    rw [relativeForm.graph_inner u v]
    ring
  simp only [Function.comp_apply, ← hE] at hR
  refine tendsto_nhds_unique hL (hR.congr fun n => ?_)
  exact (generatorLp_covariance (a.qc n) (b.qc n) (a.pair n) (b.pair n) t).symm

private theorem id_preserving_completion :
    @MeasurePreserving JointPath JointPath (ambient root) ContinuousMap.measurableSpace
      id rootCompleted root := by
  have hid : @Measurable JointPath JointPath (ambient root) ContinuousMap.measurableSpace id :=
    measurable_id.mono le_eventuallyMeasurableSpace le_rfl
  refine @MeasurePreserving.mk JointPath JointPath (ambient root)
    ContinuousMap.measurableSpace id rootCompleted root hid ?_
  ext A hA
  exact @Measure.map_apply _ _ (ambient root) ContinuousMap.measurableSpace rootCompleted id hid A hA

/-- The raw and completed rooted L² spaces are compared by the identity map
on paths. -/
def completeLp : Lp ℝ 2 root →ₗᵢ[ℝ] Lp ℝ 2 rootCompleted := by
  exact @Lp.compMeasurePreservingₗᵢ JointPath ℝ (ambient root) 2 rootCompleted _
    JointPath ContinuousMap.measurableSpace root ℝ _ _ _ _ id id_preserving_completion

theorem completeLp_ae (p : Lp ℝ 2 root) :
    completeLp p =ᵐ[rootCompleted] ⇑p := by
  exact @Lp.coeFn_compMeasurePreserving JointPath ℝ (ambient root) 2 rootCompleted _
    JointPath ContinuousMap.measurableSpace root id p id_preserving_completion

private theorem aestronglyMeasurable_complete_formMartingaleLp (j : RelDom) (t : ℝ≥0) :
    AEStronglyMeasurable[pairPast t] (completeLp (formMartingaleLp j t)) rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  obtain ⟨a⟩ := generatorApprox_nonempty j
  have hl := (completeLp.continuous.tendsto _).comp (tendsto_formMartingaleLp a t)
  refine (isClosed_aestronglyMeasurable (p := 2) (history.le t)).mem_of_tendsto hl ?_
  refine Eventually.of_forall fun n => ?_
  have hrep : completeLp (a.lp t n) =ᵐ[rootCompleted] generatorMartingale (a.path n) (a.gen n) t :=
    (completeLp_ae _).trans (show _ =ᵐ[rootCompleted] _ from
      (generator_raw_memLp (a.qc n) (a.gen n) t).coeFn_toLp)
  have hm := ((generator_squareMartingale (a.qc n) (a.pair n)).1.1 t).1.stronglyMeasurable
  exact hm.aestronglyMeasurable.congr hrep.symm

/-- The fixed-time vectors have compatible representatives in the completed
pair history. This gives the event-test martingale without a path regularity
assertion for this particular choice. -/
theorem exists_pairMartingale_formMartingaleLp :
    ∃ m : RelDom → RealProcess, (∀ j, PairMartingale (m j)) ∧
      (∀ j t, MemLp (m j t) 2 rootCompleted) ∧
      ∀ j t, (m j t) =ᵐ[root] ⇑(formMartingaleLp j t) := by
  let : MeasurableSpace JointPath := ambient root
  let u := fun (j : RelDom) (t : ℝ≥0) => completeLp (formMartingaleLp j t)
  let h := aestronglyMeasurable_complete_formMartingaleLp
  let m : RelDom → RealProcess := fun j t => (h j t).mk (u j t)
  have hm (j : RelDom) (t : ℝ≥0) : (⇑(u j t)) =ᵐ[rootCompleted] m j t := (h j t).ae_eq_mk
  have hL (j : RelDom) (t : ℝ≥0) : MemLp (m j t) 2 rootCompleted :=
    (Lp.memLp _).ae_eq (hm j t)
  refine ⟨m, ?_, hL, fun j t => (hm j t).symm.trans (completeLp_ae _)⟩
  intro j
  refine ⟨fun t => ⟨(h j t).stronglyMeasurable_mk.measurable,
      (hL j t).integrable (by norm_num)⟩, ?_⟩
  intro s t hst A hA
  obtain ⟨a⟩ := generatorApprox_nonempty j
  let F := eventFunctional (MeasurePreserving.id rootCompleted) (history.le s A hA)
  have hlo (r : ℝ≥0) :
      Tendsto (fun n => F (completeLp (a.lp r n))) atTop (𝓝 (F (u j r))) :=
    (F.continuous.tendsto _).comp
      ((completeLp.continuous.tendsto _).comp (tendsto_formMartingaleLp a r))
  have he (r : ℝ≥0) (n : ℕ) :
      F (completeLp (a.lp r n)) = ∫ w in A, generatorMartingale (a.path n) (a.gen n) r w ∂rootCompleted := by
    have hAe : completeLp (a.lp r n) =ᵐ[rootCompleted] generatorMartingale (a.path n) (a.gen n) r :=
      (completeLp_ae _).trans (show _ =ᵐ[rootCompleted] _ from
        (generator_raw_memLp (a.qc n) (a.gen n) r).coeFn_toLp)
    exact eventFunctional_eq (MeasurePreserving.id rootCompleted) (history.le s A hA) hAe
  have hsame (n : ℕ) : F (completeLp (a.lp t n)) = F (completeLp (a.lp s n)) :=
    (he t n).trans <| ((generator_squareMartingale (a.qc n) (a.pair n)).1.2 s t hst A hA)
      |>.trans (he s n).symm
  have eq := tendsto_nhds_unique (hlo t) ((hlo s).congr fun n => (hsame n).symm)
  exact (eventFunctional_eq (MeasurePreserving.id rootCompleted) (history.le s A hA)
    (hm j t)).symm.trans (eq.trans
      (eventFunctional_eq (MeasurePreserving.id rootCompleted) (history.le s A hA) (hm j s)))

/-- Patch the continuous generator trajectory on a Borel null hull of the
exceptional set for local drift integrability. -/
theorem exists_generatorContinuous {v : JointPath → C(ℝ≥0, ℝ)} (hv : Measurable v) (b : V) :
    ∃ p : JointPath → C(ℝ≥0, ℝ), Measurable p ∧
      ∀ᵐ w ∂root, ∀ t, p w t = generatorMartingale v b t w := by
  classical
  let G := {w : JointPath | Continuous (fun t => generatorMartingale v b t w)}
  have hG : root Gᶜ = 0 := measure_eq_zero_iff_ae_notMem.mpr <|
    (timeDensity_ae_continuous b).mono fun w hw hn =>
      hn (((v w).continuous.sub continuous_const).sub hw)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null hG
  let p (w : JointPath) : C(ℝ≥0, ℝ) :=
    if hw : w ∈ N then 0 else ⟨fun t => generatorMartingale v b t w, by
      by_contra hb
      exact hw (hN hb)⟩
  refine ⟨p, ContinuousMap.measurable_iff_eval.mpr fun t => ?_, ?_⟩
  · convert ((generator_raw_measurable hv b t).indicator hNm.compl) using 1
    funext w
    by_cases hw : w ∈ N <;> simp [p, hw]
  · exact (measure_eq_zero_iff_ae_notMem.mp hN0).mono fun w hw t => by simp [p, hw]

open private Ginibre.Fluct.RelativePathVersions.intervalPoint
  Ginibre.Fluct.RelativePathVersions.intervalGridMax
  Ginibre.Fluct.RelativePathVersions.lintegral_sq_eq_iSup
  Ginibre.Fluct.RelativePathVersions.finPeak_eq
  Ginibre.Fluct.RelativePathVersions.gridMax_measurable
  Ginibre.Fluct.RelativePathVersions.peak_memLp
  from Ginibre.Fluct.RelativePathVersions

/-- The discrete Doob bound on every dyadic grid gives a continuous
maximal bound for Borel continuous versions of rooted square martingales. -/
theorem continuous_martingale_maximal {M : RealProcess} (hM : SquareMartingale M)
    {v : JointPath → C(ℝ≥0, ℝ)} (hv : Measurable v)
    (he : ∀ᵐ w ∂root, ∀ t, v w t = M t w) (T : ℝ≥0) :
    MemLp (IntervalSup v 0 T) 2 root ∧
      (∫ w, (IntervalSup v 0 T w)^2 ∂root) ≤ 4 * ∫ w, (M T w)^2 ∂rootCompleted := by
  let B := 4 * ∫ w, (M T w)^2 ∂rootCompleted
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  have hgrid (n : ℕ) :
      (∫⁻ w, ENNReal.ofReal ((Ginibre.Fluct.RelativePathVersions.intervalGridMax v 0 T n w)^2) ∂root) ≤
        ENNReal.ofReal B := by
    let m := 2^n
    let q (k : ℕ) : ℝ≥0 :=
      Ginibre.Fluct.RelativePathVersions.intervalPoint 0 T n ⟨min k m, Nat.lt_succ_iff.mpr (min_le_right _ _)⟩
    have hq : Monotone q := by
      intro i j hij
      change 0 + (T-0) * (((min i m : ℕ) : ℝ≥0) / (m : ℝ≥0)) ≤
        0 + (T-0) * (((min j m : ℕ) : ℝ≥0) / (m : ℝ≥0))
      gcongr
    have hqT : q m = T := by simp [q, m, Ginibre.Fluct.RelativePathVersions.intervalPoint]
    let : MeasurableSpace JointPath := ambient root
    let U : ℕ → JointPath → ℝ := fun k => M (q k)
    let F : Filtration ℕ (ambient root) :=
      ⟨fun k => history (q k), fun _ _ hij => history.mono (hq hij), fun k => history.le (q k)⟩
    have hU : Martingale U F rootCompleted := by
      have hh := pairMartingale_martingale hM.1
      exact ⟨fun k => hh.stronglyAdapted (q k), fun _ _ hij => hh.condExp_ae_eq (hq hij)⟩
    have hLp (k : ℕ) : MemLp (U k) 2 rootCompleted := hM.2.1 _
    have hp := RelativePathVersions.peak_L2 hU hLp m
    have heq : Ginibre.Fluct.RelativePathVersions.intervalGridMax v 0 T n =ᵐ[rootCompleted]
        RelativePathVersions.peak U m := by
      filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from he] with w hw
      rw [← Ginibre.Fluct.RelativePathVersions.finPeak_eq]
      apply congrArg (iSup (ι := Fin (m+1)))
      funext k
      change |v w (Ginibre.Fluct.RelativePathVersions.intervalPoint 0 T n k)| = |M (q k.val) w|
      rw [hw]
      congr 2
      exact congrArg (Ginibre.Fluct.RelativePathVersions.intervalPoint 0 T n)
        (Fin.ext (min_eq_left (Nat.lt_succ_iff.mp k.2)).symm)
    have hi : Integrable (fun w => (Ginibre.Fluct.RelativePathVersions.intervalGridMax v 0 T n w)^2)
        rootCompleted := by
      apply ((Ginibre.Fluct.RelativePathVersions.peak_memLp U hLp m).integrable_sq).congr
      exact heq.symm.mono fun _ hw => congrArg (·^2) hw
    have hg : @Measurable JointPath ℝ ContinuousMap.measurableSpace _
        (Ginibre.Fluct.RelativePathVersions.intervalGridMax v 0 T n) :=
      Ginibre.Fluct.RelativePathVersions.gridMax_measurable hv 0 T n
    have hc : (∫ w, (Ginibre.Fluct.RelativePathVersions.intervalGridMax v 0 T n w)^2 ∂rootCompleted) =
        ∫ w, (RelativePathVersions.peak U m w)^2 ∂rootCompleted :=
      integral_congr_ae (heq.mono fun _ hw => congrArg (·^2) hw)
    have hlin :
        (∫⁻ w, ENNReal.ofReal ((Ginibre.Fluct.RelativePathVersions.intervalGridMax v 0 T n w)^2) ∂root) =
          ∫⁻ w, ENNReal.ofReal ((Ginibre.Fluct.RelativePathVersions.intervalGridMax v 0 T n w)^2)
            ∂rootCompleted := by
      exact (congrArg (fun μ : @Measure JointPath ContinuousMap.measurableSpace =>
        ∫⁻ w, ENNReal.ofReal ((Ginibre.Fluct.RelativePathVersions.intervalGridMax v 0 T n w)^2) ∂μ)
        rootCompleted_trim.symm).trans
        (lintegral_trim le_eventuallyMeasurableSpace (hg.pow_const 2).ennreal_ofReal)
    rw [hlin, ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
      hc]
    apply ENNReal.ofReal_le_ofReal
    simpa only [B, U, hqT] using hp
  have hbound : (∫⁻ w, ENNReal.ofReal ((IntervalSup v 0 T w)^2) ∂root) ≤ ENNReal.ofReal B := by
    rw [Ginibre.Fluct.RelativePathVersions.lintegral_sq_eq_iSup hv zero_le]
    exact iSup_le hgrid
  have hms := RelativePathVersions.measurable_intervalSup hv 0 T
  have hin : Integrable (fun w => (IntervalSup v 0 T w)^2) root := by
    refine ⟨(hms.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hms.aestronglyMeasurable).mpr hin, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hin (Eventually.of_forall fun _ => sq_nonneg _)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hbound

theorem SquareMartingale.sub {M N : RealProcess} (hM : SquareMartingale M)
    (hN : SquareMartingale N) : SquareMartingale (fun t w => M t w - N t w) := by
  let : MeasurableSpace JointPath := ambient root
  refine ⟨⟨fun t => ⟨((hM.1.1 t).1.sub (hN.1.1 t).1),
    (hM.1.1 t).2.sub (hN.1.1 t).2⟩, ?_⟩, fun t => (hM.2.1 t).sub (hN.2.1 t), ?_⟩
  · intro s t hst A hA
    rw [integral_sub (hM.1.1 t).2.integrableOn (hN.1.1 t).2.integrableOn,
      integral_sub (hM.1.1 s).2.integrableOn (hN.1.1 s).2.integrableOn,
      hM.1.2 s t hst A hA, hN.1.2 s t hst A hA]
  · filter_upwards [hM.2.2, hN.2.2] with w hm hn
    exact ⟨by rw [hm.1, hn.1, sub_zero], hm.2.sub hn.2⟩

/-- The generator approximation has a uniform squared maximal error on
each compact time interval, bounded by the exact difference energy. -/
theorem generator_maximal_difference {j k : RelDom} {f g : Conf → ℝ}
    {v u : JointPath → C(ℝ≥0, ℝ)} (hv : QCPath j f v) (hu : QCPath k g u)
    {b c : V} (hb : GeneratorPair relativeForm (value j) b)
    (hc : GeneratorPair relativeForm (value k) c)
    {p q : JointPath → C(ℝ≥0, ℝ)} (hp : Measurable p) (hq : Measurable q)
    (hpv : ∀ᵐ w ∂root, ∀ t, p w t = generatorMartingale v b t w)
    (hqu : ∀ᵐ w ∂root, ∀ t, q w t = generatorMartingale u c t w) (T : ℝ≥0) :
    (∫ w, (IntervalSup (fun z => p z - q z) 0 T w)^2 ∂root) ≤
      8 * (T : ℝ) * E (j-k) (j-k) := by
  have hm := SquareMartingale.sub (generator_squareMartingale hv hb) (generator_squareMartingale hu hc)
  have he : ∀ᵐ w ∂root, ∀ t, (p w - q w) t =
      generatorMartingale v b t w - generatorMartingale u c t w := by
    filter_upwards [hpv, hqu] with w hw hw'
    intro t
    exact congrArg₂ (· - ·) (hw t) (hw' t)
  have h := (continuous_martingale_maximal hm (hp.sub hq) he T).2
  let : MeasurableSpace JointPath := ambient root
  let M := generatorMartingale v b T
  let N := generatorMartingale u c T
  have hM := (generator_squareMartingale hv hb).2.1 T
  have hN := (generator_squareMartingale hu hc).2.1 T
  have hsq : (∫ w, (M w-N w)^2 ∂rootCompleted) =
      ((∫ w, (M w)^2 ∂rootCompleted) + ∫ w, (N w)^2 ∂rootCompleted) -
        2 * ∫ w, M w * N w ∂rootCompleted := by
    have hpow (w : JointPath) : (M w-N w)^2 = ((M w)^2+(N w)^2)-2*(M w*N w) := by ring
    simp_rw [hpow]
    exact (integral_sub (hM.integrable_sq.add hN.integrable_sq)
      ((hM.integrable_mul hN).const_mul 2)).trans
      (congrArg₂ (· - ·) (integral_add hM.integrable_sq hN.integrable_sq) (integral_const_mul 2 _))
  have hh1 : (∫ w, (M w)^2 ∂rootCompleted) = 2 * (T : ℝ) * E j j := generator_secondMoment hv hb T
  have hh2 : (∫ w, (N w)^2 ∂rootCompleted) = 2 * (T : ℝ) * E k k := generator_secondMoment hu hc T
  have hh3 : (∫ w, M w * N w ∂rootCompleted) = 2 * (T : ℝ) * E j k := generator_covariance hv hu hb hc T
  exact h.trans_eq (by
    change 4 * (∫ w, (M w-N w)^2 ∂rootCompleted) = _
    rw [hsq, hh1, hh2, hh3]
    simp only [map_sub, LinearMap.sub_apply, relativeForm.energy_symm k j]
    ring)

private theorem meas_history_of_ae_eq {g f : JointPath → ℝ} {t : ℝ≥0}
    (hg : Measurable[pairPast t] g) (he : f =ᵐ[root] g) :
    Measurable[pairPast t] f := by
  intro A hA
  obtain ⟨B, hB, hAB⟩ := hg hA
  refine ⟨B, hB, ?_⟩
  filter_upwards [he, hAB] with w hw hz
  change (f w ∈ A) = (w ∈ B)
  rw [hw]
  exact hz

private theorem square_of_continuous_rep {M : RealProcess} (hM : PairMartingale M)
    (hL : ∀ t, MemLp (M t) 2 rootCompleted)
    {p : JointPath → C(ℝ≥0, ℝ)}
    (he : ∀ t, (fun w => p w t) =ᵐ[root] M t)
    (hz : ∀ᵐ w ∂root, p w 0 = 0) :
    SquareMartingale (fun t w => p w t) := by
  let : MeasurableSpace JointPath := ambient root
  have hLp (t : ℝ≥0) : MemLp (fun w => p w t) 2 rootCompleted :=
    (hL t).ae_eq (show _ =ᵐ[rootCompleted] _ from (he t).symm)
  refine ⟨⟨fun t => ⟨meas_history_of_ae_eq (hM.1 t).1 (he t), (hLp t).integrable (by norm_num)⟩, ?_⟩,
    hLp, hz.mono fun w hw => ⟨hw, (p w).continuous⟩⟩
  intro s t hst A hA
  exact (integral_congr_ae (ae_restrict_of_ae (show _ =ᵐ[rootCompleted] _ from he t))).trans
    ((hM.2 s t hst A hA).trans
      (integral_congr_ae (ae_restrict_of_ae (show _ =ᵐ[rootCompleted] _ from he s))).symm)

private theorem formMartingaleLp_zero (j : RelDom) : formMartingaleLp j 0 = 0 := by
  have he := formMartingaleLp_covariance j j 0
  rw [real_inner_self_eq_norm_sq] at he
  simp only [NNReal.coe_zero, mul_zero, zero_mul] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)

private theorem exists_fast_approx (j : RelDom) :
    ∃ a : GeneratorApprox j, ∀ n, ‖a.vec n - j‖ ≤ ((1/2:ℝ)^n)^2 := by
  let r := fun n : ℕ => (1/2:ℝ)^n
  have hpos (n : ℕ) : 0 < (r n)^2 := by dsimp [r]; positivity
  choose u hu hgen using fun n => Metric.dense_iff.mp generator_form_dense j _ (hpos n)
  choose b hb using hgen
  choose f v hv using fun n => ginInf_H7Version (u n)
  have hle (n : ℕ) : ‖u n - j‖ ≤ (r n)^2 :=
    (show ‖u n - j‖ < (r n)^2 by simpa only [Metric.mem_ball, dist_eq_norm] using hu n).le
  have ht : Tendsto u atTop (𝓝 j) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hle
      (by simpa only [zero_pow (by decide : (2:ℕ) ≠ 0), r] using
        (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
          (by norm_num)).tendsto_atTop_zero.pow 2)
  exact ⟨⟨u,b,f,v,ht,hb,hv⟩, hle⟩

private theorem fast_approx_difference {j : RelDom} {a : GeneratorApprox j}
    (ha : ∀ n, ‖a.vec n - j‖ ≤ ((1/2:ℝ)^n)^2) (n : ℕ) :
    ‖a.vec (n+1) - a.vec n‖ ≤ 2*((1/2:ℝ)^n)^2 := by
  have h := norm_sub_le (a.vec (n+1)-j) (a.vec n-j)
  rw [sub_sub_sub_cancel_right] at h
  have hs := ha (n+1)
  rw [show (1/2:ℝ)^(n+1) = (1/2:ℝ)^n * (1/2) from pow_succ _ _] at hs
  nlinarith [h, ha n, hs, sq_nonneg ((1/2:ℝ)^n)]

open private Ginibre.Fluct.RelativePathVersions.bdd_intervalValues
  from Ginibre.Fluct.RelativePathVersions

private theorem exists_ae_continuous_limit (p : ℕ → JointPath → C(ℝ≥0,ℝ))
    (hp : ∀ n, Measurable (p n))
    (he : ∀ᵐ w ∂root, ∀ a : ℕ, ∀ᶠ n in atTop,
      IntervalSup (fun z => p (n+1) z - p n z) 0 a w ≤ (1/2:ℝ)^n) :
    ∃ v : JointPath → C(ℝ≥0,ℝ),
      Measurable v ∧ ∀ᵐ w ∂root, ∀ t, Tendsto (fun n => p n w t) atTop (𝓝 (v w t)) := by
  classical
  let U := {w : JointPath | ∀ a : ℕ, ∀ᶠ n in atTop,
    IntervalSup (fun z => p (n+1) z - p n z) 0 a w ≤ (1/2:ℝ)^n}
  have hU0 : root Uᶜ = 0 := measure_eq_zero_iff_ae_notMem.mpr (he.mono fun _ hw hn => hn hw)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null hU0
  let d (w : JointPath) (n : ℕ) (t : ℝ≥0) := p (n+1) w t - p n w t
  let F (w : JointPath) (t : ℝ≥0) := p 0 w t + ∑' n, d w n t
  have hsum := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  have hdom (w : JointPath) (hw : w ∈ U) (a : ℕ) :
      ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ≥0) a, ‖d w n t‖ ≤ (1/2:ℝ)^n := by
    filter_upwards [hw a] with n hn
    intro t ht
    have hv := le_csSup (Ginibre.Fluct.RelativePathVersions.bdd_intervalValues
      (p (n+1) w - p n w) 0 a)
      (mem_image_of_mem (fun r : ℝ≥0 => |(p (n+1) w - p n w) r|) ht)
    exact (show ‖d w n t‖ ≤ IntervalSup (fun z => p (n+1) z-p n z) 0 a w from hv).trans hn
  have hcont (w : JointPath) (hw : w ∈ U) : Continuous (F w) := by
    refine (p 0 w).continuous.add (continuous_iff_continuousAt.mpr fun t => ?_)
    obtain ⟨a : ℕ, ha⟩ := exists_nat_gt t
    have hu := tendstoUniformlyOn_tsum_nat_eventually hsum (hdom w hw a)
    have hc := hu.continuousOn (Frequently.of_forall fun n =>
      (continuous_finsetSum _ fun i _ => ((p (i+1) w).continuous.sub (p i w).continuous)).continuousOn)
    have hmem : Icc (0:ℝ≥0) a ∈ 𝓝 t := by
      have eq : Icc (0:ℝ≥0) a = Iic (a:ℝ≥0) := by ext x; simp
      rw [eq]
      exact Iic_mem_nhds ha
    exact hc.continuousAt hmem
  let v (w : JointPath) : C(ℝ≥0,ℝ) :=
    if hw : w ∈ N then 0 else ⟨F w, hcont w (by by_contra hn; exact hw (hN hn))⟩
  refine ⟨v, ContinuousMap.measurable_iff_eval.mpr fun t => ?_, ?_⟩
  · have hF : Measurable (fun w => F w t) :=
      ((ContinuousMap.measurable_eval t).comp (hp 0)).add
        (Measurable.tsum fun n => ((ContinuousMap.measurable_eval t).comp (hp (n+1))).sub
          ((ContinuousMap.measurable_eval t).comp (hp n)))
    convert hF.indicator hNm.compl using 1
    funext w
    by_cases hw : w ∈ N <;> simp [v, hw]
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN0] with w hw
    intro t
    have hwu : w ∈ U := by by_contra hn; exact hw (hN hn)
    obtain ⟨a : ℕ, ha⟩ := exists_nat_gt t
    have ht := (tendstoUniformlyOn_tsum_nat_eventually hsum (hdom w hwu a)).tendsto_at
      (show t ∈ Icc (0:ℝ≥0) a from ⟨zero_le, ha.le⟩)
    have htel (n : ℕ) : p 0 w t + ∑ i ∈ Finset.range n, d w i t = p n w t := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; simp [d]
    have h := ht.const_add (p 0 w t)
    have hv : v w t = F w t := by simp [v, hw]
    rw [hv]
    simpa only [F, htel] using h

/-- A continuous square-integrable martingale realization of the fixed-time
vectors in the completed joint history. -/
def FormMartingaleRealization : Prop :=
  ∃ m : RelDom → RealProcess, (∀ j, SquareMartingale (m j)) ∧
    ∀ (j : RelDom) (t : ℝ≥0), (m j t) =ᵐ[root] ⇑(formMartingaleLp j t)

/-- The uniquely pinned fixed-time martingales can be realized on continuous
paths with the completed pair history. -/
theorem ginInf_formMartingaleRealization : FormMartingaleRealization := by
  classical
  obtain ⟨m, hm, hL, he⟩ := exists_pairMartingale_formMartingaleLp
  suffices h : ∀ j : RelDom, ∃ v : JointPath → C(ℝ≥0, ℝ), ∀ t,
      (fun w => v w t) =ᵐ[root] ⇑(formMartingaleLp j t) by
    choose v hv using h
    refine ⟨fun j t w => v j w t, ?_, hv⟩
    intro j
    refine square_of_continuous_rep (hm j) (hL j) (fun t => (hv j t).trans (he j t).symm) ?_
    have hz := hv j 0
    rw [formMartingaleLp_zero] at hz
    exact hz.trans (Lp.coeFn_zero ℝ 2 root)
  intro j
  obtain ⟨a, ha⟩ := exists_fast_approx j
  choose p hp hpr using fun n => exists_generatorContinuous (a.qc n).2.1 (a.gen n)
  have hmax (N n : ℕ) :
      ∫ w, (IntervalSup (fun z => p (n+1) z - p n z) 0 N w)^2 ∂root ≤
        (32 * (N : ℝ)) * (((1/2:ℝ)^n)^2)^2 := by
    have h := generator_maximal_difference (a.qc (n+1)) (a.qc n) (a.pair (n+1)) (a.pair n)
      (hp (n+1)) (hp n) (hpr (n+1)) (hpr n) N
    let u := a.vec (n+1) - a.vec n
    have hform : E u u ≤ ‖u‖^2 := by
      rw [relativeForm.graph_norm_sq]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hdist := pow_le_pow_left₀ (norm_nonneg _) (fast_approx_difference ha n) 2
    refine h.trans ?_
    change 8 * (N : ℝ) * E u u ≤ _
    calc
      _ ≤ 8 * (N : ℝ) * (2*((1/2:ℝ)^n)^2)^2 :=
        mul_le_mul_of_nonneg_left (hform.trans hdist) (by positivity)
      _ = _ := by ring
  have hgood : ∀ᵐ w ∂root, ∀ N : ℕ, ∀ᶠ n in atTop,
      IntervalSup (fun z => p (n+1) z - p n z) 0 N w ≤ (1/2:ℝ)^n := by
    apply ae_all_iff.mpr
    intro N
    let R (n : ℕ) := (1/2:ℝ)^n
    let G (n : ℕ) := IntervalSup (fun z => p (n+1) z - p n z) 0 N
    let A (n : ℕ) := {w | R n < G n w}
    let C : ℝ := 32 * N
    have hbound (n : ℕ) : root (A n) ≤ ENNReal.ofReal (C * (R n)^2) := by
      have hpos : 0 < R n := by dsimp [R]; positivity
      have hi := (continuous_martingale_maximal
        (SquareMartingale.sub (generator_squareMartingale (a.qc (n+1)) (a.pair (n+1)))
          (generator_squareMartingale (a.qc n) (a.pair n)))
        ((hp (n+1)).sub (hp n))
        (by
          filter_upwards [hpr (n+1), hpr n] with w hw hz
          intro t
          exact congrArg₂ (· - ·) (hw t) (hz t)) N).1.integrable_sq
      have hg := RelativePathVersions.measurable_intervalSup ((hp (n+1)).sub (hp n))
        (0:ℝ≥0) N
      have hdiv : ENNReal.ofReal (C * (R n)^2) =
          ENNReal.ofReal (C * ((R n)^2)^2) / ENNReal.ofReal ((R n)^2) := by
        rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hpos)]
        congr 1
        field_simp
      rw [hdiv, ENNReal.le_div_iff_mul_le
        (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      calc
        _ ≤ ENNReal.ofReal ((R n)^2) * root {w | ENNReal.ofReal ((R n)^2) ≤
            ENNReal.ofReal ((G n w)^2)} := by
          refine mul_le_mul_of_nonneg_left (measure_mono ?_) zero_le
          intro w hw
          have hlt : R n < G n w := hw
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hpos.le hlt.le 2)
        _ ≤ ∫⁻ w, ENNReal.ofReal ((G n w)^2) ∂root :=
          mul_meas_ge_le_lintegral (hg.pow_const 2).ennreal_ofReal _
        _ ≤ _ := by
          have hi' : Integrable (fun w => (G n w)^2) root := hi
          exact (ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall fun _ => sq_nonneg _)).symm.le.trans
            (ENNReal.ofReal_le_ofReal (hmax N n))
    have hsum : Summable (fun n => C*(R n)^2) := by
      simp_rw [R, ← pow_mul, Nat.mul_comm _ 2, pow_mul]
      exact (summable_geometric_of_lt_one (show 0 ≤ (1/2:ℝ)^2 by positivity)
        (show (1/2:ℝ)^2 < 1 by norm_num)).mul_left C
    have hfinite : (∑' n, root (A n)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by dsimp [C]; positivity) hsum]
      exact ENNReal.ofReal_ne_top
    exact (ae_eventually_notMem hfinite).mono fun _ hw => hw.mono fun _ hn => le_of_not_gt hn
  obtain ⟨v, _, hv⟩ := exists_ae_continuous_limit p hp hgood
  refine ⟨v, fun t => ?_⟩
  obtain ⟨seq, hseq, hlim⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (tendsto_formMartingaleLp a t)).exists_seq_tendsto_ae
  have hre : ∀ᵐ w ∂root, ∀ n, a.lp t n w = p n w t :=
    ae_all_iff.mpr fun n =>
      ((generator_raw_memLp (a.qc n) (a.gen n) t).coeFn_toLp).trans
        ((hpr n).mono fun _ hw => (hw t).symm)
  filter_upwards [hlim, hv, hre] with w hwt hwv hwr
  exact tendsto_nhds_unique ((hwv t).comp hseq.tendsto_atTop)
    (hwt.congr (fun n => hwr (seq n)))

/-- The frozen environment-martingale contract on the completed physical
pair history, with the same family for all form vectors and all times. -/
theorem envMartsQC_of_rep {m : RelDom → RealProcess} (hm : ∀ j, SquareMartingale (m j))
    (hr : ∀ j t, m j t =ᵐ[root] ⇑(formMartingaleLp j t)) : EnvMartsQC m := by
  refine ⟨hm, ?_, ?_⟩
  · intro j b hb
    obtain ⟨f,v,hv⟩ := ginInf_H7Version j
    refine ⟨f, v, hv, ?_⟩
    have hf (t : ℝ≥0) : m j t =ᵐ[root] generatorMartingale v b t :=
      (hr j t).trans ((formMartingaleLp_generator hv hb t).symm ▸
        (generator_raw_memLp hv b t).coeFn_toLp)
    obtain ⟨S,hSc,hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    let : Countable S := hSc.to_subtype
    have hcount : ∀ᵐ w ∂root, ∀ t : S, m j t w = generatorMartingale v b t w :=
      ae_all_iff.mpr fun t => hf t
    filter_upwards [hcount, (hm j).2.2, (generator_squareMartingale hv hb).2.2] with w hw hm' hg
    have heq : EqOn (fun t => m j t w) (fun t => generatorMartingale v b t w) S :=
      fun t ht => hw ⟨t,ht⟩
    exact fun t => (heq.closure hm'.2 hg.2) (hSd t)
  · intro j k t
    have hraw : (∫ w, formMartingaleLp j t w * formMartingaleLp k t w ∂root) =
        2 * (t : ℝ) * E j k := by
      have h := formMartingaleLp_covariance j k t
      rw [L2.inner_def] at h
      simpa only [Real.inner_apply, mul_comm] using h
    let : MeasurableSpace JointPath := ambient root
    calc
      _ = ∫ w, formMartingaleLp j t w * formMartingaleLp k t w ∂rootCompleted :=
        integral_congr_ae (show _ =ᵐ[rootCompleted] _ from
          ((hr j t).mul (hr k t)))
      _ = _ :=
        (integral_completed_eq
          (g := fun w => formMartingaleLp j t w * formMartingaleLp k t w)
          ((Lp.stronglyMeasurable (formMartingaleLp j t)).measurable.mul
            (Lp.stronglyMeasurable (formMartingaleLp k t)).measurable)).trans hraw

private def shiftPathLp (t : ℝ≥0) : Lp ℝ 2 root →ₗᵢ[ℝ] Lp ℝ 2 root :=
  Lp.compMeasurePreservingₗᵢ ℝ (SegmentLaw.centeredFuture t) (measurePreserving_centeredFuture t)

private theorem shiftPathLp_ae (t : ℝ≥0) (p : Lp ℝ 2 root) :
    shiftPathLp t p =ᵐ[root] fun w => p (SegmentLaw.centeredFuture t w) :=
  Lp.coeFn_compMeasurePreserving p (measurePreserving_centeredFuture t)

/-- The fixed-time form martingales have stationary increments in rooted L². -/
theorem formMartingaleLp_stationary (j : RelDom) (s t : ℝ≥0) :
    formMartingaleLp j (s+t) - formMartingaleLp j s = shiftPathLp s (formMartingaleLp j t) := by
  obtain ⟨a⟩ := generatorApprox_nonempty j
  have h1 := (tendsto_formMartingaleLp a (s+t)).sub (tendsto_formMartingaleLp a s)
  have h2 := ((shiftPathLp s).continuous.tendsto _).comp (tendsto_formMartingaleLp a t)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  change shiftPathLp s (a.lp t n) = a.lp (s+t) n - a.lp s n
  apply Lp.ext
  have hRep (r : ℝ≥0) : a.lp r n =ᵐ[root] generatorMartingale (a.path n) (a.gen n) r :=
    (generator_raw_memLp (a.qc n) (a.gen n) r).coeFn_toLp
  filter_upwards [shiftPathLp_ae s (a.lp t n), Lp.coeFn_sub (a.lp (s+t) n) (a.lp s n),
    (measurePreserving_centeredFuture s).quasiMeasurePreserving.ae_eq_comp (hRep t),
    hRep (s+t), hRep s, generator_stationary_increment (a.qc n) (a.gen n) s t]
    with w hw hh h₁ h₂ h₃ hg
  simp only [Function.comp_apply] at h₁
  rw [hw, hh, h₁, Pi.sub_apply, h₂, h₃, hg]

/-- This stationary-increment identity also holds for every version of the
realized martingale with the specified fixed-time classes. -/
theorem martingale_stationary_of_rep {j : RelDom} {M : RealProcess}
    (hm : ∀ t, M t =ᵐ[root] ⇑(formMartingaleLp j t)) (s t : ℝ≥0) :
    ∀ᵐ w ∂root, M (s+t) w - M s w = M t (SegmentLaw.centeredFuture s w) := by
  have h := Lp.coeFn_sub (formMartingaleLp j (s+t)) (formMartingaleLp j s)
  rw [formMartingaleLp_stationary] at h
  filter_upwards [hm (s+t), hm s,
    (measurePreserving_centeredFuture s).quasiMeasurePreserving.ae_eq_comp (hm t),
    h, shiftPathLp_ae s (formMartingaleLp j t)] with w h₁ h₂ h₃ h₄ h₅
  exact (congrArg₂ (· - ·) h₁ h₂).trans (h₄.symm.trans (h₅.trans h₃.symm))

private def relativeEvalLp (t : ℝ≥0) : V →ₗᵢ[ℝ] Lp ℝ 2 root :=
  Lp.compMeasurePreservingₗᵢ ℝ (Y t) (measurePreserving_Y t)

private theorem relativeEvalLp_ae (t : ℝ≥0) (x : V) :
    relativeEvalLp t x =ᵐ[root] fun w => x (Y t w) :=
  Lp.coeFn_compMeasurePreserving x (measurePreserving_Y t)

private def relIncLp (j : RelDom) (t : ℝ≥0) : Lp ℝ 2 root :=
  relativeEvalLp t (value j) - relativeEvalLp 0 (value j)

private theorem relIncLp_ae {j : RelDom} {f : Conf → ℝ} {v : JointPath → C(ℝ≥0,ℝ)}
    (hv : QCPath j f v) (t : ℝ≥0) :
    relIncLp j t =ᵐ[root] fun w => v w t - v w 0 := by
  refine (Lp.coeFn_sub _ _).trans ?_
  exact ((relativeEvalLp_ae t (value j)).trans (qcPath_eval_eq hv t).symm).sub
    ((relativeEvalLp_ae 0 (value j)).trans (qcPath_eval_eq hv 0).symm)

private theorem norm_sq_eq_integral_of_ae {p : Lp ℝ 2 root} {g : JointPath → ℝ}
    (h : p =ᵐ[root] g) : ‖p‖^2 = ∫ w, (g w)^2 ∂root := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (h.mono fun _ hw => by simp only [Real.inner_apply, hw, pow_two])

private theorem relIncLp_le (j : RelDom) (t : ℝ≥0) : ‖relIncLp j t‖ ≤ √(2*(t:ℝ)) * ‖j‖ := by
  obtain ⟨f,v,hv⟩ := ginInf_H7Version j
  have hp : 0 ≤ 2 * (t:ℝ) := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hp, norm_sq_eq_integral_of_ae (relIncLp_ae hv t),
    relativeForm.graph_norm_sq]
  have h := qcPath_secondMoment_increment_le hv (zero_le (a := t))
  simp only [NNReal.coe_zero, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hp)

private theorem formMartingaleLp_dist_le (j k : RelDom) (t : ℝ≥0) :
    dist (formMartingaleLp j t) (formMartingaleLp k t) ≤ √(2*(t:ℝ)) * dist j k := by
  obtain ⟨a⟩ := generatorApprox_nonempty j
  obtain ⟨b⟩ := generatorApprox_nonempty k
  apply le_of_tendsto_of_tendsto' ((tendsto_formMartingaleLp a t).dist (tendsto_formMartingaleLp b t))
    ((a.tendsto_vec.dist b.tendsto_vec).const_mul _)
  intro n
  exact generatorLp_dist_le (a.qc n) (b.qc n) (a.pair n) (b.pair n) t

/-- The zero-energy candidate in the fixed-time L² model. -/
def formResidualLp (j : RelDom) (t : ℝ≥0) : Lp ℝ 2 root :=
  relIncLp j t - formMartingaleLp j t

theorem formResidualLp_ae {j : RelDom} {f : Conf → ℝ} {v : JointPath → C(ℝ≥0,ℝ)}
    (hv : QCPath j f v) {M : RealProcess} (hm : ∀ t, M t =ᵐ[root] ⇑(formMartingaleLp j t)) (t : ℝ≥0) :
    formResidualLp j t =ᵐ[root] fun w => v w t - v w 0 - M t w :=
  (Lp.coeFn_sub _ _).trans ((relIncLp_ae hv t).sub (hm t).symm)

private theorem formResidualLp_dist_le (j k : RelDom) (t : ℝ≥0) :
    ‖formResidualLp j t - formResidualLp k t‖ ≤ 2 * √(2*(t:ℝ)) * ‖j-k‖ := by
  have h₁ := relIncLp_le (j-k) t
  have h₂ := formMartingaleLp_dist_le j k t
  have hrel : relIncLp j t - relIncLp k t = relIncLp (j-k) t := by
    unfold relIncLp
    simp only [map_sub]
    abel
  calc
    _ = ‖(relIncLp j t - relIncLp k t) - (formMartingaleLp j t - formMartingaleLp k t)‖ := by
      congr 1
      unfold formResidualLp
      abel
    _ ≤ _ := by
      have h := norm_sub_le (relIncLp j t - relIncLp k t)
        (formMartingaleLp j t - formMartingaleLp k t)
      rw [hrel] at h
      rw [dist_eq_norm, dist_eq_norm] at h₂
      rw [hrel]
      exact h.trans (by linarith)

private theorem formResidualLp_generator {j : RelDom} {b : V}
    (hb : GeneratorPair relativeForm (value j) b) (t : ℝ≥0) :
    ‖formResidualLp j t‖^2 = ∫ w, (timeDensity b t w)^2 ∂root := by
  obtain ⟨f,v,hv⟩ := ginInf_H7Version j
  have hm (r : ℝ≥0) : generatorMartingale v b r =ᵐ[root] ⇑(formMartingaleLp j r) := by
    rw [formMartingaleLp_generator hv hb r]
    exact (generator_raw_memLp hv b r).coeFn_toLp.symm
  refine norm_sq_eq_integral_of_ae ((formResidualLp_ae hv hm t).trans ?_)
  exact Eventually.of_forall fun w => sub_sub_cancel _ _

/-- Graph-norm approximation removes the generator-domain restriction in the
zero-energy estimate for the fixed-time residual classes. -/
theorem formResidualLp_zero_energy (j : RelDom) :
    Tendsto (fun h : ℝ => h⁻¹ * ‖formResidualLp j h.toNNReal‖^2) (𝓝[>] 0) (𝓝 0) := by
  let z (u : RelDom) (h : ℝ) := √(h⁻¹) • formResidualLp u h.toNNReal
  have he (u : RelDom) (h : ℝ) (hh : 0 < h) :
      ‖z u h‖^2 = h⁻¹ * ‖formResidualLp u h.toNNReal‖^2 := by
    simp only [z, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (inv_nonneg.mpr hh.le)]
  have hz : Tendsto (fun h => ‖z j h‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k,hk,hgen⟩ := (Metric.dense_iff.mp generator_form_dense) j (ε/8) (by positivity)
    obtain ⟨b,hb⟩ := hgen
    have hd : ‖j-k‖ < ε/8 := by
      rwa [norm_sub_rev, ← dist_eq_norm]
    have hlim : Tendsto (fun h : ℝ => ‖z k h‖) (𝓝[>] 0) (𝓝 0) := by
      have hv : Tendsto (fun h : ℝ => ‖z k h‖^2) (𝓝[>] 0) (𝓝 0) :=
        (generator_residual_zero_energy b).congr' (by
          filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
          rw [he k h hh, formResidualLp_generator hb])
      simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto (0:ℝ)).comp hv
    filter_upwards [((Metric.tendsto_nhds.mp hlim) (ε/2) (by positivity)),self_mem_nhdsWithin]
      with h hsmall (hh : 0 < h)
    have hh' : √(h⁻¹) * √(2*h) = √2 := by
      rw [← Real.sqrt_mul (inv_nonneg.mpr hh.le)]
      congr 1
      field_simp
    have hdiff : ‖z j h - z k h‖ ≤ 4 * ‖j-k‖ := by
      have H := mul_le_mul_of_nonneg_left (formResidualLp_dist_le j k h.toNNReal)
        (Real.sqrt_nonneg (h⁻¹))
      rw [Real.coe_toNNReal _ hh.le] at H
      have hprod : √(h⁻¹) * (2 * √(2*h) * ‖j-k‖) = 2 * √2 * ‖j-k‖ := by
        calc
          _ = 2 * (√(h⁻¹) * √(2*h)) * ‖j-k‖ := by ring
          _ = _ := by rw [hh']
      rw [hprod] at H
      have hsq2 : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
      have hnonneg := Real.sqrt_nonneg (2:ℝ)
      have hs : 2 * √(2:ℝ) ≤ 4 := by nlinarith
      have he' : ‖z j h - z k h‖ =
          √(h⁻¹) * ‖formResidualLp j h.toNNReal - formResidualLp k h.toNNReal‖ := by
        simp only [z, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [he']
      exact H.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    have hsmall' : ‖z k h‖ < ε/2 := by simpa using hsmall
    have hnorm := norm_add_le (z j h-z k h) (z k h)
    rw [sub_add_cancel] at hnorm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    linarith
  have hz' : Tendsto (fun h : ℝ => ‖z j h‖^2) (𝓝[>] 0) (𝓝 0) := by simpa using hz.pow 2
  exact hz'.congr' (by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact he j h hh)

private theorem residual_stationary {j : RelDom} {f : Conf → ℝ} {v : JointPath → C(ℝ≥0,ℝ)}
    (hv : QCPath j f v) {M : RealProcess} (hm : ∀ t, M t =ᵐ[root] ⇑(formMartingaleLp j t))
    (s t : ℝ≥0) :
    let N : RealProcess := fun t w => v w t - v w 0 - M t w
    ∀ᵐ w ∂root, N (s+t) w - N s w = N t (SegmentLaw.centeredFuture s w) := by
  filter_upwards [hv.2.2.1, (measurePreserving_centeredFuture s).quasiMeasurePreserving.ae hv.2.2.1,
    martingale_stationary_of_rep hm s t] with w hw hsw hM
  simp only [hw, hsw]
  have hy (r : ℝ≥0) : Y r (SegmentLaw.centeredFuture s w) = Y (s+r) w := rfl
  simp only [hy, add_zero]
  linarith

private theorem meshSquare_inProb_of_zero_energy {N : RealProcess}
    (hp : ∀ t, MemLp (N t) 2 root)
    (hs : ∀ s t : ℝ≥0, ∀ᵐ w ∂root, N (s+t) w - N s w = N t (SegmentLaw.centeredFuture s w))
    (hz : Tendsto (fun h : ℝ => h⁻¹ * ∫ w, (N h.toNNReal w)^2 ∂root) (𝓝[>] 0) (𝓝 0))
    (T : ℝ≥0) (r : ℕ → ℕ → ℝ≥0) (n : ℕ → ℕ) (δ : ℕ → ℝ)
    (hr : ∀ i, Monotone (r i) ∧ r i 0 = 0 ∧ r i (n i) = T ∧
      ∀ k < n i, (r i (k+1) : ℝ) - (r i k : ℝ) ≤ δ i)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    InProb root atTop (fun i => meshSquare N (r i) (n i)) 0 := by
  let G i := meshSquare N (r i) (n i)
  have hG0 (i : ℕ) (w : JointPath) : 0 ≤ G i w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpI (i k : ℕ) : Integrable (fun w => (N (r i (k+1)) w - N (r i k) w)^2) root :=
    ((hp (r i (k+1))).sub (hp (r i k))).integrable_sq
  have hi (i : ℕ) : Integrable (G i) root := integrable_finsetSum _ fun k _ => hpI i k
  have hE0 : Tendsto (fun i => ∫ w, G i w ∂root) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let c := ε / ((T : ℝ)+1)
    have hc : 0 < c := by dsimp [c]; positivity
    have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h⁻¹ * ∫ w, (N h.toNNReal w)^2 ∂root < c :=
      hz.eventually (gt_mem_nhds hc)
    obtain ⟨d,hd,hD⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
    filter_upwards [hδ.eventually (gt_mem_nhds hd)] with i hδi
    obtain ⟨hRi,h0,hT,hW⟩ := hr i
    have hstep (k : ℕ) (hk : k < n i) :
        (∫ w, (N (r i (k+1)) w - N (r i k) w)^2 ∂root) ≤
          c * ((r i (k+1) : ℝ) - (r i k : ℝ)) := by
      let s := r i k
      let t := r i (k+1)
      have hst : s ≤ t := hRi (Nat.le_succ k)
      by_cases he : s = t
      · simp [s,t] at he
        simp [he]
      have hstrict : s < t := lt_of_le_of_ne hst he
      have hdiff : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hstrict
      have hpos := hD (show (t:ℝ) - (s:ℝ) ∈ Ioo 0 d from ⟨hdiff,(hW _ hk).trans_lt hδi⟩)
      have hN : ((t:ℝ)-(s:ℝ)).toNNReal = t-s := by
        rw [← NNReal.coe_sub hst, Real.toNNReal_coe]
      have hsplit : ∀ᵐ w ∂root, N t w-N s w = N (t-s) (SegmentLaw.centeredFuture s w) := by
        simpa only [add_tsub_cancel_of_le hst] using hs s (t-s)
      change (∫ w, (N t w - N s w)^2 ∂root) ≤ _
      calc
        _ = ∫ w, (N (t-s) (SegmentLaw.centeredFuture s w))^2 ∂root :=
          integral_congr_ae (hsplit.mono fun _ hw => congrArg (·^2) hw)
        _ = ∫ w, (N (t-s) w)^2 ∂root := by
          let g := fun w => (N (t-s) w)^2
          change (∫ w, g (SegmentLaw.centeredFuture s w) ∂root) = ∫ w, g w ∂root
          have hg : AEStronglyMeasurable g (root.map (SegmentLaw.centeredFuture s)) := by
            rw [(measurePreserving_centeredFuture s).map_eq]
            exact (hp (t-s)).integrable_sq.aestronglyMeasurable
          exact (integral_map (measurePreserving_centeredFuture s).measurable.aemeasurable hg).symm.trans
            (congrArg (fun μ : Measure JointPath => ∫ w, g w ∂μ)
              (measurePreserving_centeredFuture s).map_eq)
        _ ≤ _ := by
          change ((t : ℝ) - (s : ℝ))⁻¹ * (∫ w, (N (((t:ℝ)-(s:ℝ)).toNNReal) w)^2 ∂root) < c at hpos
          rw [hN] at hpos
          exact (lt_of_lt_of_eq ((inv_mul_lt_iff₀ hdiff).mp hpos) (mul_comm _ _)).le
    have hsum (k : ℕ) :
        (∑ a ∈ Finset.range k, c*((r i (a+1) : ℝ)-(r i a : ℝ))) =
          c*((r i k : ℝ)-(r i 0 : ℝ)) := by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    have hbound : (∫ w, G i w ∂root) ≤ c*(T:ℝ) := by
      have hInt : (∫ w, G i w ∂root) =
          ∑ k ∈ Finset.range (n i), ∫ w, (N (r i (k+1)) w - N (r i k) w)^2 ∂root :=
        integral_finsetSum _ fun k _ => hpI i k
      rw [hInt]
      exact (Finset.sum_le_sum (fun k hk => hstep k (Finset.mem_range.mp hk))).trans_eq
        (by rw [hsum, h0, hT, NNReal.coe_zero, sub_zero])
    have hcε : c * (T:ℝ) < ε := by
      dsimp [c]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have hi0 : 0 ≤ ∫ w, G i w ∂root := integral_nonneg (hG0 i)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hi0]
    exact hbound.trans_lt hcε
  intro ε hε
  have hL : Tendsto (fun i => ENNReal.ofReal ((∫ w, G i w ∂root)/ε)) atTop (𝓝 0) := by
    simpa only [zero_div, ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto _).comp (hE0.div_const ε)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL
  · exact Eventually.of_forall fun _ => zero_le
  · refine Eventually.of_forall fun i => ?_
    change root {w | ε < |G i w - 0|} ≤ _
    simp only [sub_zero, abs_of_nonneg (hG0 i _)]
    rw [ENNReal.ofReal_div_of_pos hε,
      ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)]
    calc
      _ ≤ ENNReal.ofReal ε * root {w | ENNReal.ofReal ε ≤ ENNReal.ofReal (G i w)} := by
        rw [mul_comm]
        gcongr
        exact fun hw => ENNReal.ofReal_le_ofReal (le_of_lt hw)
      _ ≤ ∫⁻ w, ENNReal.ofReal (G i w) ∂root :=
        mul_meas_ge_le_lintegral₀ (hi i).aestronglyMeasurable.aemeasurable.ennreal_ofReal _
      _ = _ := (ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hG0 i))).symm

/-- All-form stationary zero-energy residual for the pinned martingale
realization, with vanishing quadratic sums on any deterministic mesh. -/
theorem zeroEnergyResidual_of_rep {j : RelDom} {f : Conf → ℝ}
    {v : JointPath → C(ℝ≥0, ℝ)} (hv : QCPath j f v) {M : RealProcess}
    (hm : ∀ t, M t =ᵐ[root] ⇑(formMartingaleLp j t)) :
    ZeroEnergyResidual v M := by
  let N : RealProcess := fun t w => v w t - v w 0 - M t w
  have hp (t : ℝ≥0) : MemLp (N t) 2 root := (Lp.memLp _).ae_eq (formResidualLp_ae hv hm t)
  have hs := residual_stationary hv hm
  have hz : Tendsto (fun h : ℝ => h⁻¹ * ∫ w, (N h.toNNReal w)^2 ∂root) (𝓝[>] 0) (𝓝 0) :=
    (formResidualLp_zero_energy j).congr (fun h =>
      congrArg (h⁻¹ * ·) (norm_sq_eq_integral_of_ae (formResidualLp_ae hv hm h.toNNReal)))
  exact ⟨hs, hz, fun T r n δ => meshSquare_inProb_of_zero_energy hp hs hz T r n δ⟩


theorem ginInf_envMartsQCWithResidual : EnvMartsQCWithResidual := by
  obtain ⟨m, hm, hr⟩ := ginInf_formMartingaleRealization
  refine ⟨m, envMartsQC_of_rep hm hr, ?_⟩
  intro j
  obtain ⟨f,v,hv⟩ := ginInf_H7Version j
  exact ⟨f, v, hv, zeroEnergyResidual_of_rep hv (hr j)⟩

theorem ginInf_envMartsQC : ∃ m : RelDom → RealProcess, EnvMartsQC m :=
  let ⟨m, hm, _⟩ := ginInf_envMartsQCWithResidual
  ⟨m, hm⟩

end RelativeDynkin
end Ginibre.Fluct
