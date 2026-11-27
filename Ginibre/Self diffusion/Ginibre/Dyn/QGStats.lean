import Ginibre.Dyn.PoleTail
import Ginibre.Limit.Tight
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Finite unmarked Ginibre statistics for the exterior cutoffs in R1 and RR2. -/

namespace Ginibre.Dyn.QGStats

open MeasureTheory Set Metric Filter ComplexConjugate
open Ginibre.ConfSpace Ginibre.Finite GinibreLimit
open Ginibre.Dyn.Force Ginibre.Dyn.PoleTail Ginibre.Dyn.FiniteOrbit
open scoped ENNReal

noncomputable section

/-- The exterior of the open radius-`R` disk, including its boundary. -/
def exterior (R : ℝ) (ξ : Conf) : Conf :=
  CompactCaps.restrict ξ (ball 0 R)ᶜ measurableSet_ball.compl

theorem measurable_exterior (R : ℝ) : Measurable (exterior R) := by
  apply measurable_iff_toMeasure.mpr
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simpa only [exterior, CompactCaps.restrict, Measure.restrict_apply hB] using
    measurable_count (hB.inter measurableSet_ball.compl)

private theorem finite_ofTuple {N : ℕ} (x : Fin N → ℂ) : (ofTuple x).toMeasure univ < ⊤ := by
  rw [ofTuple_toMeasure, conf_apply_eq_card x MeasurableSet.univ]
  exact ENNReal.natCast_lt_top _

private theorem ae_finite_gin (N : ℕ) :
    ∀ᵐ ξ ∂(gin N : Measure Conf), ξ.toMeasure univ < ⊤ := by
  rw [gin_toMeasure, ae_map_iff (measurable_ofTuple N).aemeasurable
    (measurableSet_lt (measurable_count MeasurableSet.univ) measurable_const)]
  exact Eventually.of_forall finite_ofTuple

private theorem measurableSet_finite :
    MeasurableSet {ξ : Conf | ξ.toMeasure univ < ⊤} :=
  measurableSet_lt (measurable_count MeasurableSet.univ) measurable_const

/-- Exterior reciprocal sum on finite configurations, extended by zero elsewhere. -/
def poleSum (T : ℝ) (a : ℕ) (ξ : Conf) : ℂ :=
  if ξ.toMeasure univ < ⊤ then statistic (outerIntegrand T a) ξ else 0

theorem measurable_poleSum (T : ℝ) (a : ℕ) : Measurable (poleSum T a) := by
  apply Measurable.ite measurableSet_finite _ measurable_const
  exact ((measurable_outerIntegrand T a).stronglyMeasurable.integral_kernel
    (κ := Campbell.confKernel)).measurable

private theorem poleSum_ofTuple (T : ℝ) (a : ℕ) {N : ℕ} (x : Fin N → ℂ) :
    poleSum T a (ofTuple x) = outerPole T a x := by
  rw [poleSum, ite_eq_left (finite_ofTuple x), statistic_outerIntegrand_ofTuple]

private theorem poleSum_memLp_gin (N : ℕ) {T : ℝ} (hT : 0 < T) {a : ℕ} (ha : 0 < a) :
    MemLp (poleSum T a) 2 (gin N : Measure Conf) := by
  have hf := outerPole_memLp 0 N hT ha
  rw [shiftedFiniteLaw_zero] at hf
  rw [gin_toMeasure, memLp_map_measure_iff (measurable_poleSum T a).aestronglyMeasurable
    (measurable_ofTuple N).aemeasurable]
  simpa only [Function.comp_def, poleSum_ofTuple] using hf

/-- R1. Both second moments under the unmarked configuration law, uniformly in the size. -/
theorem qg_outerPole_moments_unmarked (N : ℕ) {T : ℝ} (hT : 0 < T) :
    (∫ ξ, ‖poleSum T 1 ξ‖ ^ 2 ∂(gin N : Measure Conf)) ≤ T⁻¹ ^ 2 + T ^ 2 ∧
    (∫ ξ, ‖poleSum T 2 ξ‖ ^ 2 ∂(gin N : Measure Conf)) ≤ T⁻¹ ^ 2 := by
  have he (a : ℕ) :
      (∫ ξ, ‖poleSum T a ξ‖ ^ 2 ∂(gin N : Measure Conf)) =
        ∫ x, ‖outerPole T a x‖ ^ 2 ∂finLaw N := by
    rw [gin_toMeasure, integral_map (measurable_ofTuple N).aemeasurable
      ((measurable_poleSum T a).norm.pow_const 2).aestronglyMeasurable]
    simp_rw [poleSum_ofTuple]
  rw [he, he]
  exact ⟨outerPole_secondMoment_finLaw_one_le N hT,
    shiftedFiniteLaw_zero N ▸ outerPole_secondMoment_two_le 0 N hT⟩

private theorem lintegral_poleSum_le (N : ℕ) {T : ℝ} (hT : 0 < T) {a : ℕ} (ha : 0 < a)
    {C : ℝ} (hC : (∫ ξ, ‖poleSum T a ξ‖ ^ 2 ∂(gin N : Measure Conf)) ≤ C) :
    (∫⁻ ξ, ENNReal.ofReal ‖poleSum T a ξ‖ ∂(gin N : Measure Conf)) ≤
      ENNReal.ofReal (Real.sqrt C) := by
  let μ := (gin N : Measure Conf)
  have hf : MemLp (fun ξ => ‖poleSum T a ξ‖) 2 μ := (poleSum_memLp_gin N hT ha).norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := fun ξ => ‖poleSum T a ξ‖)
    (g := fun _ => (1 : ℝ)) (show Real.HolderConjugate 2 2 by
      rw [Real.holderConjugate_iff]
      norm_num) (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ => zero_le_one)
    (by simpa using hf) (memLp_const 1)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, mul_one, one_pow, integral_const, smul_eq_mul,
    Measure.real, measure_univ, ENNReal.toReal_one, Real.sqrt_one] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrable (by norm_num))
    (Eventually.of_forall fun _ => norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (h.trans (Real.sqrt_le_sqrt hC))

private theorem lintegral_count_le (N : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    (∫⁻ ξ, ξ.toMeasure B ∂(gin N : Measure Conf)) ≤
      ENNReal.ofReal Real.pi⁻¹ * (volume : Measure ℂ) B := by
  rw [lintegral_count_gin N hB, ← setLIntegral_const]
  exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (Kfin_diag_re_le N z)

private theorem lintegral_stat_le (N : ℕ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ξ, ∫⁻ z, f z ∂ξ.toMeasure ∂(gin N : Measure Conf)) ≤
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z, f z := by
  rw [← Measure.lintegral_bind measurable_toMeasure.aemeasurable hf.aemeasurable,
    ← smul_eq_mul, ← lintegral_smul_measure]
  apply lintegral_mono' _ le_rfl
  refine Measure.le_iff.mpr fun B hB => ?_
  rw [Measure.bind_apply hB measurable_toMeasure.aemeasurable, Measure.smul_apply, smul_eq_mul]
  exact lintegral_count_le N hB

private def tailRadial (T : ℝ) : ℝ → ℝ := (Ioi T).indicator (fun y => (y ^ 3)⁻¹)

private theorem radial_weighted {T : ℝ} (hT : 0 < T) (y : ℝ) :
    y * tailRadial T y = (Ioi T).indicator (fun t : ℝ => t ^ (-2 : ℝ)) y := by
  by_cases hy : y ∈ Ioi T
  · have hp : 0 < y := hT.trans hy
    rw [tailRadial, indicator_of_mem hy, indicator_of_mem hy,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp.le, Real.rpow_natCast]
    field_simp [hp.ne']
  · rw [tailRadial, indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]

private theorem tailRadial_nonneg (T y : ℝ) (hT : 0 < T) : 0 ≤ tailRadial T y := by
  by_cases hy : y ∈ Ioi T
  · rw [tailRadial, indicator_of_mem hy]
    have : 0 < y := hT.trans hy
    positivity
  · rw [tailRadial, indicator_of_notMem hy]

/-- Absolute cubic weight on the strict exterior of radius `T`. -/
def tailWeight (T : ℝ) (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (tailRadial T ‖z‖)

theorem measurable_tailWeight (T : ℝ) : Measurable (tailWeight T) :=
  (((measurable_id.pow_const (3 : ℕ)).inv.indicator measurableSet_Ioi).comp
    continuous_norm.measurable).ennreal_ofReal

private theorem lintegral_tailWeight {T : ℝ} (hT : 0 < T) :
    (∫⁻ z : ℂ, tailWeight T z) = ENNReal.ofReal (2 * Real.pi / T) := by
  have hi : Integrable (fun z : ℂ => tailRadial T ‖z‖) := by
    rw [integrable_fun_norm_addHaar volume (f := tailRadial T)]
    simp only [Complex.finrank_real_complex, show 2 - 1 = 1 by decide, pow_one, smul_eq_mul, radial_weighted hT]
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hT.le)]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) hT
  have he : (∫ z : ℂ, tailRadial T ‖z‖) = 2 * Real.pi / T := by
    rw [integral_fun_norm_addHaar volume (tailRadial T)]
    simp only [Complex.finrank_real_complex, show 2 - 1 = 1 by decide, pow_one, smul_eq_mul, radial_weighted hT]
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hT.le),
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT, Measure.real,
      Complex.volume_ball, ENNReal.toReal_mul]
    norm_num [Real.rpow_neg hT.le]
    ring
  unfold tailWeight
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => tailRadial_nonneg T ‖z‖ hT)]
  exact congrArg ENNReal.ofReal he

/-- Near shell with the endpoints required by R1. -/
def nearAnnulus (R : ℝ) : Set ℂ := closedBall 0 (2 * R) \ ball 0 R

/-- RR2 excludes the inner circle and all radii below the enlarged open-ball boundary
from the permitted exterior configuration. -/
def thinAnnulus (R : ℝ) (k : ℕ) : Set ℂ := ball 0 (R + 1 / (k : ℝ)) \ ball 0 R

private theorem volume_ball_sub_ball {R S : ℝ} (hR : 0 ≤ R) (hRS : R ≤ S) :
    (volume : Measure ℂ) (ball 0 S \ ball 0 R) = ENNReal.ofReal (Real.pi * (S ^ 2 - R ^ 2)) := by
  rw [measure_sdiff (ball_subset_ball hRS) measurableSet_ball.nullMeasurableSet
    (isBounded_ball.measure_lt_top.ne)]
  simp only [Complex.volume_ball]
  have hS := hR.trans hRS
  rw [← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_pow hS,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_sub _ (mul_nonneg (sq_nonneg R) Real.pi_pos.le)]
  congr 1
  ring

private theorem volume_nearAnnulus {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure ℂ) (nearAnnulus R) = ENNReal.ofReal (Real.pi * (3 * R ^ 2)) := by
  have h2 : R ≤ 2 * R := by linarith
  rw [nearAnnulus, measure_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall h2))
    measurableSet_ball.nullMeasurableSet (isBounded_ball.measure_lt_top.ne),
    Complex.volume_closedBall, Complex.volume_ball]
  rw [← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_pow (hR.trans h2),
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_sub _ (mul_nonneg (sq_nonneg R) Real.pi_pos.le)]
  congr 1
  ring

private theorem tail_sum_bound (N : ℕ) {T : ℝ} (hT : 0 < T) :
    (∫⁻ ξ, ∫⁻ z, tailWeight T z ∂ξ.toMeasure ∂(gin N : Measure Conf)) ≤
      ENNReal.ofReal (2 / T) := by
  refine (lintegral_stat_le N (measurable_tailWeight T)).trans_eq ?_
  rw [lintegral_tailWeight hT, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- Exterior control on finite configurations. Infinite configurations take the value
`⊤`, so they are excluded from every finite cutoff. -/
def H (R : ℝ) (ξ : Conf) : ℝ≥0∞ :=
  if ξ.toMeasure univ < ⊤ then
    ξ.toMeasure (nearAnnulus R) + (∫⁻ z, tailWeight (2 * R) z ∂ξ.toMeasure) +
      ENNReal.ofReal ‖poleSum (2 * R) 1 ξ‖ + ENNReal.ofReal ‖poleSum (2 * R) 2 ξ‖
  else ⊤

theorem H_of_finite (R : ℝ) {ξ : Conf} (hξ : ξ.toMeasure univ < ⊤) :
    H R ξ = ξ.toMeasure (nearAnnulus R) + (∫⁻ z, tailWeight (2 * R) z ∂ξ.toMeasure) +
      ENNReal.ofReal ‖poleSum (2 * R) 1 ξ‖ + ENNReal.ofReal ‖poleSum (2 * R) 2 ξ‖ :=
  ite_eq_left hξ

theorem measurable_H (R : ℝ) : Measurable (H R) := by
  apply Measurable.ite measurableSet_finite _ measurable_const
  exact (((measurable_count (isClosed_closedBall.measurableSet.diff measurableSet_ball)).add
    ((Measure.measurable_lintegral (measurable_tailWeight (2 * R))).comp measurable_toMeasure)).add
    (measurable_poleSum (2 * R) 1).norm.ennreal_ofReal).add
    (measurable_poleSum (2 * R) 2).norm.ennreal_ofReal

/-- The explicit R1 expectation bound, with `T = 2 * R`. -/
def cutoffConstant (R : ℝ) : ℝ :=
  3 * R ^ 2 + 3 / (2 * R) + Real.sqrt ((2 * R)⁻¹ ^ 2 + (2 * R) ^ 2)

private theorem lintegral_H_le (N : ℕ) {R : ℝ} (hR : 0 < R) :
    (∫⁻ ξ, H R ξ ∂(gin N : Measure Conf)) ≤ ENNReal.ofReal (cutoffConstant R) := by
  let T := 2 * R
  have hT : 0 < T := by dsimp [T]; positivity
  let c (ξ : Conf) := ξ.toMeasure (nearAnnulus R)
  let t (ξ : Conf) := ∫⁻ z, tailWeight T z ∂ξ.toMeasure
  let s (a : ℕ) (ξ : Conf) := ENNReal.ofReal ‖poleSum T a ξ‖
  have hc : Measurable c := measurable_count (isClosed_closedBall.measurableSet.diff measurableSet_ball)
  have ht : Measurable t := (Measure.measurable_lintegral (measurable_tailWeight T)).comp measurable_toMeasure
  have hs (a : ℕ) : Measurable (s a) := (measurable_poleSum T a).norm.ennreal_ofReal
  have he : H R =ᵐ[(gin N : Measure Conf)] fun ξ => c ξ + t ξ + s 1 ξ + s 2 ξ :=
    (ae_finite_gin N).mono fun ξ hξ => ite_eq_left hξ
  have hnear := lintegral_count_le N (B := nearAnnulus R)
    (isClosed_closedBall.measurableSet.diff measurableSet_ball)
  rw [volume_nearAnnulus hR.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
    ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul] at hnear
  have h1 := lintegral_poleSum_le N hT (by decide : 0 < (1 : ℕ))
    (qg_outerPole_moments_unmarked N hT).1
  have h2 := lintegral_poleSum_le N hT (by decide : 0 < (2 : ℕ))
    (qg_outerPole_moments_unmarked N hT).2
  rw [Real.sqrt_sq (inv_nonneg.mpr hT.le)] at h2
  let μ := (gin N : Measure Conf)
  have hadd :
      (∫⁻ ξ, c ξ + t ξ + s 1 ξ + s 2 ξ ∂μ) =
        (∫⁻ ξ, c ξ ∂μ) + (∫⁻ ξ, t ξ ∂μ) + (∫⁻ ξ, s 1 ξ ∂μ) + (∫⁻ ξ, s 2 ξ ∂μ) := by
    calc
      _ = (∫⁻ ξ, c ξ + t ξ + s 1 ξ ∂μ) + (∫⁻ ξ, s 2 ξ ∂μ) :=
        lintegral_add_left ((hc.add ht).add (hs 1)) (s 2)
      _ = ((∫⁻ ξ, c ξ + t ξ ∂μ) + (∫⁻ ξ, s 1 ξ ∂μ)) + (∫⁻ ξ, s 2 ξ ∂μ) :=
        congrArg (· + (∫⁻ ξ, s 2 ξ ∂μ)) (lintegral_add_left (hc.add ht) (s 1))
      _ = _ := by
        have hct : (∫⁻ ξ, c ξ + t ξ ∂μ) = (∫⁻ ξ, c ξ ∂μ) + (∫⁻ ξ, t ξ ∂μ) :=
          lintegral_add_left hc t
        rw [hct]
  rw [lintegral_congr_ae he, hadd]
  refine (add_le_add (add_le_add (add_le_add hnear (tail_sum_bound N hT)) h1) h2).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold cutoffConstant
  change 3 * R ^ 2 + 2 / T + Real.sqrt (T⁻¹ ^ 2 + T ^ 2) + T⁻¹ =
    3 * R ^ 2 + 3 / T + Real.sqrt (T⁻¹ ^ 2 + T ^ 2)
  ring

/-- Keep a configuration precisely when both RR2 tests hold on this exterior. -/
def good (R : ℝ) (k : ℕ) : Set Conf :=
  {ζ | H R ζ ≤ (k : ℝ≥0∞) ∧ ζ.toMeasure (thinAnnulus R k) = 0}

theorem measurableSet_good (R : ℝ) (k : ℕ) : MeasurableSet (good R k) :=
  (measurableSet_le (measurable_H R) measurable_const).inter
    (measurableSet_eq_fun (measurable_count (measurableSet_ball.diff measurableSet_ball)) measurable_const)

theorem good_mono {R : ℝ} {k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) : good R k ⊆ good R l := by
  have hsub : thinAnnulus R l ⊆ thinAnnulus R k := by
    have hle : 1 / (l : ℝ) ≤ 1 / (k : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast hkl)
    exact sdiff_subset_sdiff_left (ball_subset_ball (add_le_add_right hle R))
  intro ζ hζ
  exact ⟨hζ.1.trans (by exact_mod_cast hkl),
    le_antisymm ((measure_mono hsub).trans_eq hζ.2) bot_le⟩

theorem H_exterior_of_finite {R : ℝ} (hR : 0 < R) {ξ : Conf}
    (hξ : ξ.toMeasure univ < ⊤) : H R (exterior R ξ) = H R ξ := by
  have he : (exterior R ξ).toMeasure = ξ.toMeasure.restrict (ball 0 R)ᶜ := rfl
  have hf : (exterior R ξ).toMeasure univ < ⊤ :=
    (Measure.restrict_le_self (μ := ξ.toMeasure) (s := (ball (0 : ℂ) R)ᶜ) univ).trans_lt hξ
  have hp (a : ℕ) : poleSum (2 * R) a (exterior R ξ) = poleSum (2 * R) a ξ := by
    rw [poleSum, ite_eq_left hf, poleSum, ite_eq_left hξ, statistic, statistic, he]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hz' : ‖z‖ < R := by simpa [mem_ball, dist_zero_right] using hz
    have hn : z ∉ {w : ℂ | 2 * R < ‖w‖} := by
      change ¬ 2 * R < ‖z‖
      linarith
    exact indicator_of_notMem hn _
  have hm : MeasurableSet (nearAnnulus R) := isClosed_closedBall.measurableSet.diff measurableSet_ball
  have hsub : nearAnnulus R ⊆ (ball (0 : ℂ) R)ᶜ := sdiff_subset_compl _ _
  have ht : (∫⁻ z in (ball (0 : ℂ) R)ᶜ, tailWeight (2 * R) z ∂ξ.toMeasure) =
      ∫⁻ z, tailWeight (2 * R) z ∂ξ.toMeasure := by
    rw [← lintegral_indicator measurableSet_ball.compl]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ (ball (0 : ℂ) R)ᶜ
    · rw [indicator_of_mem hz]
    · have hz' : ‖z‖ < R := by simpa [mem_ball, dist_zero_right] using hz
      have hn : ‖z‖ ∉ Ioi (2 * R) := by
        change ¬ 2 * R < ‖z‖
        linarith
      rw [indicator_of_notMem hz, tailWeight, tailRadial, indicator_of_notMem hn, ENNReal.ofReal_zero]
  rw [H_of_finite R hf, H_of_finite R hξ, hp, hp, he, Measure.restrict_apply hm, inter_eq_left.mpr hsub, ht]

/-- R1 expectation bound on the exterior of the actual finite law. -/
theorem qg_H_expectation_le (N : ℕ) {R : ℝ} (hR : 0 < R) :
    (∫⁻ ξ, H R (exterior R ξ) ∂(gin N : Measure Conf)) ≤ ENNReal.ofReal (cutoffConstant R) := by
  have he : H R ∘ exterior R =ᵐ[(gin N : Measure Conf)] H R :=
    (ae_finite_gin N).mono fun ξ hξ => H_exterior_of_finite hR hξ
  exact (lintegral_congr_ae he).le.trans (lintegral_H_le N hR)

/-- R1 Markov bound on the exterior of the actual finite law. -/
theorem qg_cutoff_bad_le (N : ℕ) {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 0 < k) :
    (gin N : Measure Conf) {ξ | (k : ℝ≥0∞) < H R (exterior R ξ)} ≤
      ENNReal.ofReal (cutoffConstant R / (k : ℝ)) := by
  have hb := meas_ge_le_lintegral_div (μ := (gin N : Measure Conf))
    ((measurable_H R).comp (measurable_exterior R)).aemeasurable
    (show (k : ℝ≥0∞) ≠ 0 by exact_mod_cast hk.ne') (ENNReal.natCast_ne_top k)
  have hsub : {ξ : Conf | (k : ℝ≥0∞) < H R (exterior R ξ)} ⊆
      {ξ | (k : ℝ≥0∞) ≤ (H R ∘ exterior R) ξ} := by
    intro ξ hξ
    simp only [mem_ofPred_eq, Function.comp_apply] at hξ ⊢
    exact le_of_lt hξ
  refine (measure_mono hsub).trans (hb.trans ?_)
  refine (ENNReal.div_le_div_right (qg_H_expectation_le N hR) (k : ℝ≥0∞)).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by exact_mod_cast hk)]

/-- RR2. At least one occurrence in the thin shell has probability at most its intensity bound. -/
theorem qg_thinAnnulus_bad_le (N : ℕ) {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    (gin N : Measure Conf) {ξ | 1 ≤ ξ.toMeasure (thinAnnulus R k)} ≤
      ENNReal.ofReal (2 * R / (k : ℝ) + ((k : ℝ)⁻¹) ^ 2) := by
  have hm : MeasurableSet (thinAnnulus R k) := measurableSet_ball.diff measurableSet_ball
  have h := mul_meas_ge_le_lintegral (μ := (gin N : Measure Conf)) (measurable_count hm) 1
  rw [one_mul] at h
  refine h.trans ((lintegral_count_le N hm).trans_eq ?_)
  have hh : R ≤ R + 1 / (k : ℝ) := le_add_of_nonneg_right (by positivity)
  rw [thinAnnulus, volume_ball_sub_ball hR hh,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
  congr 1
  ring

private theorem exterior_thin_count (R : ℝ) (k : ℕ) (ξ : Conf) :
    (exterior R ξ).toMeasure (thinAnnulus R k) = ξ.toMeasure (thinAnnulus R k) := by
  change (ξ.toMeasure.restrict (ball (0 : ℂ) R)ᶜ) (thinAnnulus R k) = _
  have hm : MeasurableSet (thinAnnulus R k) := measurableSet_ball.diff measurableSet_ball
  have hsub : thinAnnulus R k ⊆ (ball (0 : ℂ) R)ᶜ := sdiff_subset_compl _ _
  rw [Measure.restrict_apply hm, inter_eq_left.mpr hsub]

/-- RR2. Borel good cutoffs increase, and their exterior pullback misses at most the
sum of the Markov and thin-shell bounds for every finite size. -/
theorem qg_good_mono_defect (N : ℕ) {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 0 < k) :
    MeasurableSet (good R k) ∧ good R k ⊆ good R (k + 1) ∧
    (gin N : Measure Conf) (exterior R ⁻¹' (good R k)ᶜ) ≤
      ENNReal.ofReal ((cutoffConstant R + 2 * R) / (k : ℝ) + ((k : ℝ)⁻¹) ^ 2) := by
  refine ⟨measurableSet_good R k, good_mono hk (Nat.le_succ k), ?_⟩
  let A := {ξ : Conf | (k : ℝ≥0∞) < H R (exterior R ξ)}
  let B := {ξ : Conf | 1 ≤ ξ.toMeasure (thinAnnulus R k)}
  have hsub : exterior R ⁻¹' (good R k)ᶜ ⊆ A ∪ B := by
    intro ξ hξ
    change ¬ (H R (exterior R ξ) ≤ (k : ℝ≥0∞) ∧
      (exterior R ξ).toMeasure (thinAnnulus R k) = 0) at hξ
    by_cases hH : H R (exterior R ξ) ≤ (k : ℝ≥0∞)
    · right
      have hn : ξ.toMeasure (thinAnnulus R k) ≠ 0 := fun hz => hξ ⟨hH, (exterior_thin_count R k ξ).trans hz⟩
      obtain ⟨n, hn'⟩ := ξ.count_nat (thinAnnulus R k) (measurableSet_ball.diff measurableSet_ball)
        (isBounded_ball.subset sdiff_subset)
      change 1 ≤ ξ.toMeasure (thinAnnulus R k)
      rw [hn']
      exact_mod_cast Nat.pos_of_ne_zero (fun hz => hn (by simp [hn', hz]))
    · exact Or.inl (lt_of_not_ge hH)
  refine ((measure_mono hsub).trans (measure_union_le A B)).trans ?_
  refine (add_le_add (qg_cutoff_bad_le N hR hk) (qg_thinAnnulus_bad_le N hR.le k)).trans_eq ?_
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [← ENNReal.ofReal_add (by unfold cutoffConstant; positivity) (by positivity)]
  congr 1
  ring

end

end Ginibre.Dyn.QGStats
