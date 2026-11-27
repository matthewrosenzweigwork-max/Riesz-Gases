import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! High-rate scalar Laplace uniqueness through the moments of two finite measures. -/

noncomputable section

namespace Ginibre.Dirichlet.ScalarLaplaceUniqueness

open Set Filter MeasureTheory ContinuousMap
open scoped ENNReal NNReal Topology unitInterval

private theorem measure_eq_of_power_moments {μ ν : Measure I}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ x : I, (x : ℝ) ^ n ∂μ) = ∫ x : I, (x : ℝ) ^ n ∂ν) :
    μ = ν := by
  let L (m : Measure I) [IsFiniteMeasure m] : C(I, ℝ) →L[ℝ] ℝ :=
    L1.integralCLM.comp (ContinuousMap.toLp 1 m ℝ)
  have hL (m : Measure I) [IsFiniteMeasure m] (f : C(I, ℝ)) :
      L m f = ∫ x, f x ∂m := by
    change L1.integralCLM (ContinuousMap.toLp 1 m ℝ f) = _
    rw [← L1.integral_eq, L1.integral_eq_integral]
    apply integral_congr_ae
    exact ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) m f
  have hp (p : Polynomial ℝ) :
      (∫ x : I, p.eval (x : ℝ) ∂μ) = ∫ x : I, p.eval (x : ℝ) ∂ν := by
    simp_rw [Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum, integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n _
      rw [integral_const_mul, integral_const_mul, h n]
    all_goals
      intro n _
      exact (continuous_const.mul (show Continuous (fun x : I => (x : ℝ) ^ n) from
        continuous_subtype_val.pow n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : ∀ f : C(I, ℝ), L μ f = L ν f := by
    intro f
    have hf : f ∈ closure (polynomialFunctions I : Set C(I, ℝ)) := by
      change f ∈ ((polynomialFunctions I).topologicalClosure : Set C(I, ℝ))
      rw [polynomialFunctions_closure_eq_top']
      trivial
    refine closure_minimal ?_ (isClosed_eq (L μ).continuous (L ν).continuous) hf
    intro g hg
    rw [polynomialFunctions_coe] at hg
    obtain ⟨p, rfl⟩ := hg
    rw [mem_ofPred_eq, hL, hL]
    exact hp p
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  change (∫ x, f.toContinuousMap x ∂μ) = ∫ x, f.toContinuousMap x ∂ν
  simpa only [hL] using he f.toContinuousMap

private def compactify (t : ℝ) : I :=
  ⟨Real.exp (-max t 0), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right t 0))⟩

private theorem measurable_compactify : Measurable compactify := by
  refine Continuous.measurable ?_
  exact (Real.continuous_exp.comp (continuous_id.max continuous_const).neg).subtype_mk _

private def restore (x : I) : ℝ := -Real.log x

private theorem measurable_restore : Measurable restore :=
  (Real.measurable_log.comp measurable_subtype_coe).neg

private theorem restore_compactify {t : ℝ} (ht : 0 ≤ t) : restore (compactify t) = t := by
  simp [restore, compactify, max_eq_left ht]

private abbrev timeMeasure : Measure ℝ := volume.restrict (Ici 0)

private def partMeasure (v : ℝ → ℝ) : Measure ℝ :=
  timeMeasure.withDensity (fun t => ENNReal.ofReal (Real.exp (-(2 : ℝ) * t) * max (v t) 0))

private theorem ae_nonneg_time : ∀ᵐ t ∂timeMeasure, 0 ≤ t :=
  ae_restrict_mem measurableSet_Ici

private theorem integrable_exp_mul_of_bounded {v : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hv : ContinuousOn v (Ici 0)) {C : ℝ} (hC : ∀ t ≥ 0, ‖v t‖ ≤ C) :
    Integrable (fun t => Real.exp (-a * t) * v t) timeMeasure := by
  have he : IntegrableOn (fun t => Real.exp (-a * t)) (Ici (0 : ℝ)) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0)
  refine (he.mul_const C).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ici
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hv
  · filter_upwards [ae_nonneg_time] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hC t ht) (Real.exp_pos _).le

private theorem continuousOn_posPart {v : ℝ → ℝ} (hv : ContinuousOn v (Ici 0)) :
    ContinuousOn (fun t => max (v t) 0) (Ici 0) :=
  (continuous_id.max continuous_const).comp_continuousOn hv

private theorem partMeasure_finite {v : ℝ → ℝ} (hv : ContinuousOn v (Ici 0)) {C : ℝ}
    (hC : ∀ t ≥ 0, ‖v t‖ ≤ C) : IsFiniteMeasure (partMeasure v) := by
  apply isFiniteMeasure_withDensity
  have hi := integrable_exp_mul_of_bounded (by norm_num : 0 < (2 : ℝ))
    (continuousOn_posPart hv) (fun t ht => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (le_trans (le_abs_self _) (hC t ht))
        ((norm_nonneg _).trans (hC t ht)))
  exact (Integrable.lintegral_lt_top hi).ne

private theorem moment_partMeasure {v : ℝ → ℝ} (hv : ContinuousOn v (Ici 0)) (n : ℕ) :
    (∫ x : I, (x : ℝ) ^ n ∂(partMeasure v).map compactify) =
      ∫ t, Real.exp (-((2 : ℝ) + n) * t) * max (v t) 0 ∂timeMeasure := by
  have htest : Continuous (fun x : I => (x : ℝ) ^ n) := continuous_subtype_val.pow n
  rw [integral_map measurable_compactify.aemeasurable htest.aestronglyMeasurable]
  have hd : AEMeasurable
      (fun t => ENNReal.ofReal (Real.exp (-(2 : ℝ) * t) * max (v t) 0)) timeMeasure :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_posPart hv)).aemeasurable measurableSet_Ici |>.ennreal_ofReal
  rw [partMeasure, integral_withDensity_eq_integral_toReal_smul₀ hd
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_nonneg_time] with t ht
  change (ENNReal.ofReal (Real.exp (-(2 : ℝ) * t) * max (v t) 0)).toReal *
    (Real.exp (-max t 0)) ^ n = _
  rw [ENNReal.toReal_ofReal (by positivity), max_eq_left ht, ← Real.exp_nat_mul]
  rw [mul_right_comm, ← Real.exp_add]
  congr 2
  ring

private theorem map_restore (v : ℝ → ℝ) :
    ((partMeasure v).map compactify).map restore = partMeasure v := by
  rw [Measure.map_map measurable_restore measurable_compactify]
  have h : ∀ᵐ t ∂partMeasure v, 0 ≤ t :=
    (withDensity_absolutelyContinuous timeMeasure _).ae_le ae_nonneg_time
  calc
    _ = (partMeasure v).map id := Measure.map_congr (h.mono fun t ht => restore_compactify ht)
    _ = _ := Measure.map_id

/-- Bounded continuous functions on the closed nonnegative half-line are
determined, including at zero, by their Laplace integrals at the rates 2+n. -/
theorem eqOn_of_laplace_eq_at_nat_add_two {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    {C : ℝ} (hC : ∀ t ≥ 0, ‖f t‖ ≤ C ∧ ‖g t‖ ≤ C)
    (h : ∀ n : ℕ, (∫ t in Ioi (0 : ℝ), Real.exp (-((2 : ℝ) + n) * t) * f t) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-((2 : ℝ) + n) * t) * g t) :
    EqOn f g (Ici 0) := by
  let v := f - g
  have hv : ContinuousOn v (Ici 0) := hf.sub hg
  have hbd (t : ℝ) (ht : 0 ≤ t) : ‖v t‖ ≤ C + C :=
    (norm_sub_le _ _).trans (add_le_add (hC t ht).1 (hC t ht).2)
  let : IsFiniteMeasure (partMeasure v) := partMeasure_finite hv hbd
  let : IsFiniteMeasure (partMeasure (-v)) :=
    partMeasure_finite hv.neg fun t ht => by simpa only [Pi.neg_apply, norm_neg] using hbd t ht
  have hpow (n : ℕ) :
      (∫ t, Real.exp (-((2 : ℝ) + n) * t) * max (v t) 0 ∂timeMeasure) =
        ∫ t, Real.exp (-((2 : ℝ) + n) * t) * max ((-v) t) 0 ∂timeMeasure := by
    let a : ℝ := 2 + n
    have ha : 0 < a := by positivity
    have hip := integrable_exp_mul_of_bounded ha (continuousOn_posPart hv)
      (fun t ht => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans (hbd t ht)) ((norm_nonneg _).trans (hbd t ht)))
    have hin := integrable_exp_mul_of_bounded ha (continuousOn_posPart hv.neg)
      (fun t ht => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        refine max_le ?_ ((norm_nonneg _).trans (hbd t ht))
        exact (le_abs_self _).trans (by simpa only [Pi.neg_apply, abs_neg, Real.norm_eq_abs] using hbd t ht))
    apply sub_eq_zero.mp
    change (∫ t, Real.exp (-a * t) * max (v t) 0 ∂timeMeasure) -
      (∫ t, Real.exp (-a * t) * max ((-v) t) 0 ∂timeMeasure) = 0
    rw [← integral_sub hip hin]
    have he (t : ℝ) : max (v t) 0 - max ((-v) t) 0 = f t - g t := by
      change max (v t) 0 - max (-(v t)) 0 = v t
      rcases le_total 0 (v t) with ht | ht
      · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), sub_zero]
      · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_sub, neg_neg]
    simp_rw [← mul_sub, he, mul_sub]
    rw [integral_sub (integrable_exp_mul_of_bounded ha hf fun t ht => (hC t ht).1)
      (integrable_exp_mul_of_bounded ha hg fun t ht => (hC t ht).2)]
    simpa only [timeMeasure, integral_Ici_eq_integral_Ioi, sub_eq_zero, a] using h n
  have hm : (partMeasure v).map compactify = (partMeasure (-v)).map compactify := by
    apply measure_eq_of_power_moments
    intro n
    rw [moment_partMeasure hv, moment_partMeasure hv.neg]
    exact hpow n
  have hparts : partMeasure v = partMeasure (-v) := by
    simpa only [map_restore] using congrArg (Measure.map restore) hm
  have hmeas (u : ℝ → ℝ) (hu : ContinuousOn u (Ici 0)) :
      AEMeasurable (fun t => ENNReal.ofReal (Real.exp (-(2 : ℝ) * t) * max (u t) 0))
        timeMeasure :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_posPart hu)).aemeasurable measurableSet_Ici |>.ennreal_ofReal
  have hpartsAE := (withDensity_eq_iff_of_sigmaFinite (hmeas v hv) (hmeas (-v) hv.neg)).mp hparts
  have hAE : f =ᵐ[timeMeasure] g := by
    filter_upwards [hpartsAE] with t ht
    have he := congrArg ENNReal.toReal ht
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at he
    have he' := mul_left_cancel₀ (Real.exp_pos (-(2 : ℝ) * t)).ne' he
    change max (v t) 0 = max (-(v t)) 0 at he'
    have hz : v t = 0 := by
      rcases le_total 0 (v t) with hh | hh
      · simpa only [max_eq_left hh, max_eq_right (neg_nonpos.mpr hh)] using he'
      · have hn : 0 = -(v t) := by
          simpa only [max_eq_right hh, max_eq_left (neg_nonneg.mpr hh)] using he'
        linarith
    exact sub_eq_zero.mp hz
  apply Measure.eqOn_of_ae_eq hAE hf hg
  rw [interior_Ici, closure_Ioi]

/-- The same uniqueness statement for functions bundled on nonnegative times. -/
theorem eq_of_laplace_eq_at_nat_add_two (f g : BoundedContinuousFunction ℝ≥0 ℝ)
    (h : ∀ n : ℕ, (∫ t in Ioi (0 : ℝ), Real.exp (-((2 : ℝ) + n) * t) * f t.toNNReal) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-((2 : ℝ) + n) * t) * g t.toNNReal) :
    f = g := by
  ext t
  have hfg := eqOn_of_laplace_eq_at_nat_add_two
    (f.continuous.comp continuous_real_toNNReal).continuousOn
    (g.continuous.comp continuous_real_toNNReal).continuousOn
    (C := max ‖f‖ ‖g‖)
    (fun r _ => ⟨(f.norm_coe_le_norm r.toNNReal).trans (le_max_left _ _),
      (g.norm_coe_le_norm r.toNNReal).trans (le_max_right _ _)⟩) h
  simpa using hfg (show (t : ℝ) ∈ Ici (0 : ℝ) from t.2)

end Ginibre.Dirichlet.ScalarLaplaceUniqueness
