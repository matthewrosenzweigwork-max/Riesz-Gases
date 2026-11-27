import Ginibre.Static.DS0
import Ginibre.Core.CoreSum

/-! Approximation of the Gaussian trial by smooth local sector trials in the three graph norms. -/

namespace Ginibre.Static.GaussMem

open Filter MeasureTheory Set Metric
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core GinibrePalm
open Ginibre.Static.DS0
open scoped ENNReal Topology ContDiff CompactlySupported

noncomputable section

private theorem continuous_gradient_of_contDiff {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp (hf.continuous_fderiv (by simp))

private theorem compactSupport_gradient {f : ℂ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (gradient f) :=
  (hf.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ ℂ).symm)

private theorem sum_mem_Csector {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (fun η : Conf => ∫ z, f z ∂η.toMeasure) ∈ Csector := by
  let fc : C_c(ℂ, ℝ) := ⟨⟨f, hf.continuous⟩, hc⟩
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball (0 : ℂ)
  refine ⟨measurable_stat fc, ⟨R, ?_⟩, ?_⟩
  · intro η ξ h
    have hzero : ∀ z ∉ ball (0 : ℂ) R, f z = 0 := fun z hz =>
      by
        by_contra hn
        exact hz (hR (subset_tsupport _ hn))
    change (∫ z, f z ∂η.toMeasure) = ∫ z, f z ∂ξ.toMeasure
    calc
      _ = ∫ z in ball (0 : ℂ) R, f z ∂η.toMeasure :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
      _ = ∫ z in ball (0 : ℂ) R, f z ∂ξ.toMeasure := by rw [h]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hzero
  · intro n
    have he : (fun x : Fin n → ℂ => ∫ z, f z ∂(ofTuple x).toMeasure) = fun x => ∑ i, f (x i) :=
      funext fun x => stat_ofTuple x fc
    rw [he]
    exact ContDiff.sum fun j _ => hf.comp (contDiff_apply ℝ ℂ j)

private theorem grad_sum {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (p : Conf × ℂ) :
    GinInst.kin.grad (fun η : Conf => ∫ z, f z ∂η.toMeasure) p = gradient f p.2 := by
  let fc : C_c(ℂ, ℝ) := ⟨⟨f, hf.continuous⟩, hc⟩
  have he : (fun h : ℂ => ∫ z, f z ∂(GinInst.kin.move p h).toMeasure) =
      fun h => (eraseAt p.1 p.2).stat fc + f (p.2 + h) := by
    funext h
    change (∫ z, f z ∂((eraseAt p.1 p.2).toMeasure + Measure.dirac (p.2 + h))) =
      (∫ z, f z ∂(eraseAt p.1 p.2).toMeasure) + f (p.2 + h)
    rw [integral_add_measure (f := f) (hf.continuous.integrable_of_hasCompactSupport hc)
      (hf.continuous.integrable_of_hasCompactSupport hc), integral_dirac' _ _ hf.continuous.stronglyMeasurable]
  have hbase : HasFDerivAt f (fderiv ℝ f p.2) (p.2 + (0 : ℂ)) := by
    simpa using (hf.differentiable (by simp) p.2).hasFDerivAt
  have h := (hbase.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).const_add p.2)).const_add
    ((eraseAt p.1 p.2).stat fc)
  rw [Kinematics.grad, he]
  exact (hasGradientAt_iff_hasFDerivAt.2 (by simpa [gradient, Function.comp_def] using h)).gradient

private theorem D_sum {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (η : Conf) :
    GinInst.kin.D (fun ξ => ∫ z, f z ∂ξ.toMeasure) η = ∫ z, gradient f z ∂η.toMeasure := by
  rw [CoreSum.D_eq_tsum_grad_Csector (sum_mem_Csector hf hc)]
  simp_rw [grad_sum hf hc]
  have hint := (continuous_gradient_of_contDiff hf).integrable_of_hasCompactSupport
    (μ := η.toMeasure) (compactSupport_gradient hc)
  rw [toMeasure_eq_sum] at hint ⊢
  rw [integral_sum_measure hint]
  simp_rw [integral_dirac' _ _ (continuous_gradient_of_contDiff hf).stronglyMeasurable]

private theorem gaussF_contDiff : ContDiff ℝ ∞ gaussF := by
  have h : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  exact Complex.reCLM.contDiff.mul (ContDiff.exp h.neg)

private theorem gradient_gaussF (z : ℂ) : gradient gaussF z = gaussH z := by
  have h := (Complex.reCLM.hasFDerivAt (x := z)).mul
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.neg.exp)
  apply (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
  refine h.congr_fderiv ?_
  ext a
  rw [InnerProductSpace.toDual_apply_apply, Complex.inner]
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, Pi.neg_apply, Complex.reCLM_apply,
    innerSL_apply_apply, Complex.inner, gaussH]
  rw [norm_sq_eq_re_im, pow_two z]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private def radius (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

private def realBump : ContDiffBump (0 : ℝ) := ⟨1, 4, by norm_num, by norm_num⟩

/-- The cutoff profile depends only on the squared radius. -/
private def base (z : ℂ) : ℝ := realBump (‖z‖ ^ 2)

private def bump (n : ℕ) (z : ℂ) : ℝ := base ((radius n)⁻¹ • z)

private theorem base_contDiff : ContDiff ℝ ∞ base :=
  realBump.contDiff.comp (contDiff_norm_sq ℝ)

private theorem base_zero {z : ℂ} (hz : 2 ≤ ‖z‖) : base z = 0 := by
  apply realBump.zero_of_le_dist
  change (4 : ℝ) ≤ dist (‖z‖ ^ 2) 0
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (‖z‖ - 2)]

private theorem scaled_norm (n : ℕ) (z : ℂ) : ‖(radius n)⁻¹ • z‖ = ‖z‖ / radius n := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (radius_pos n).le),
    div_eq_mul_inv, mul_comm]

private theorem bump_contDiff (n : ℕ) : ContDiff ℝ ∞ (bump n) :=
  base_contDiff.comp (((radius n)⁻¹ • ContinuousLinearMap.id ℝ ℂ).contDiff)

private theorem bump_compact (n : ℕ) : HasCompactSupport (bump n) := by
  apply HasCompactSupport.intro (isCompact_closedBall 0 (2 * radius n))
  intro z hz
  apply base_zero
  rw [scaled_norm, le_div_iff₀ (radius_pos n)]
  exact le_of_not_ge (by simpa [mem_closedBall, dist_zero_right] using hz)

private theorem base_compact : HasCompactSupport base :=
  HasCompactSupport.intro (isCompact_closedBall 0 2) fun z hz =>
    base_zero (le_of_not_ge (by simpa [mem_closedBall, dist_zero_right] using hz))

private theorem bump_nonneg (n : ℕ) (z : ℂ) : 0 ≤ bump n z := realBump.nonneg

private theorem bump_le_one (n : ℕ) (z : ℂ) : bump n z ≤ 1 := realBump.le_one

private theorem bump_eq_one {n : ℕ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (radius n)) :
    bump n z = 1 := by
  apply realBump.one_of_mem_closedBall
  change ‖(radius n)⁻¹ • z‖ ^ 2 ∈ closedBall (0 : ℝ) 1
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h : ‖(radius n)⁻¹ • z‖ ≤ 1 := by
    rw [scaled_norm, div_le_one (radius_pos n)]
    simpa [mem_closedBall, dist_zero_right] using hz
  simpa using pow_le_pow_left₀ (norm_nonneg _) h 2

private def cutoffF (n : ℕ) (z : ℂ) : ℝ := bump n z * gaussF z

private def cutoffH (n : ℕ) : ℂ → ℂ := gradient (cutoffF n)

private theorem cutoffF_contDiff (n : ℕ) : ContDiff ℝ ∞ (cutoffF n) :=
  (bump_contDiff n).mul gaussF_contDiff

private theorem cutoffF_compact (n : ℕ) : HasCompactSupport (cutoffF n) :=
  (bump_compact n).mul_right

private theorem cutoffH_continuous (n : ℕ) : Continuous (cutoffH n) :=
  continuous_gradient_of_contDiff (cutoffF_contDiff n)

private theorem cutoffF_eventually (z : ℂ) :
    ∀ᶠ n in atTop, cutoffF n z = gaussF z := by
  obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
  filter_upwards [eventually_ge_atTop m] with n hn
  have hz : z ∈ closedBall (0 : ℂ) (radius n) := by
    rw [mem_closedBall, dist_zero_right]
    change ‖z‖ ≤ (n : ℝ) + 1
    exact hm.le.trans (by exact_mod_cast Nat.le_succ_of_le hn)
  simp [cutoffF, bump_eq_one hz]

private theorem cutoffH_eventually (z : ℂ) :
    ∀ᶠ n in atTop, cutoffH n z = gaussH z := by
  obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
  filter_upwards [eventually_ge_atTop m] with n hn
  have hz : z ∈ ball (0 : ℂ) (radius n) := by
    rw [mem_ball, dist_zero_right]
    change ‖z‖ < (n : ℝ) + 1
    exact hm.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
  have he : cutoffF n =ᶠ[𝓝 z] gaussF := by
    filter_upwards [closedBall_mem_nhds_of_mem hz] with y hy
    simp [cutoffF, bump_eq_one hy]
  rw [cutoffH, he.gradient_eq, gradient_gaussF]

private theorem fderiv_bump_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n z, ‖fderiv ℝ (bump n) z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (base_contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (base_compact.fderiv ℝ)
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun n z => ?_⟩
  let A : ℂ →L[ℝ] ℂ := (radius n)⁻¹ • ContinuousLinearMap.id ℝ ℂ
  have he : bump n = base ∘ A := rfl
  rw [he, ((base_contDiff.differentiable (by simp) (A z)).hasFDerivAt.comp z A.hasFDerivAt).fderiv]
  have hr : 1 ≤ radius n := by unfold radius; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hA : ‖A‖ ≤ 1 := by
    simpa [A, norm_smul, abs_of_nonneg (by linarith : 0 ≤ radius n)] using inv_le_one_of_one_le₀ hr
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (hC _) hA (norm_nonneg _) ((norm_nonneg _).trans (hC 0))).trans_eq (mul_one C))

private def weight (C : ℝ) (z : ℂ) : ℝ :=
  (C + 2) * (radT 0 1 z + radT 1 1 z)

private theorem continuous_weight (C : ℝ) : Continuous (weight C) := by
  unfold weight radT
  fun_prop

private theorem integrable_weight (C : ℝ) : Integrable (weight C) := by
  exact ((integrable_radial 0 (by norm_num : (0:ℝ) < 1)).add
    (integrable_radial 1 (by norm_num : (0:ℝ) < 1))).const_mul _

private theorem integrable_weight_sq (C : ℝ) : Integrable (fun z => weight C z ^ 2) := by
  have h := ((integrable_radial 0 (by norm_num : (0:ℝ) < 2)).add
    ((integrable_radial 1 (by norm_num : (0:ℝ) < 2)).const_mul 2)).add
      (integrable_radial 2 (by norm_num : (0:ℝ) < 2))
  apply (h.const_mul ((C + 2) ^ 2)).congr (Eventually.of_forall fun z => ?_)
  simp only [weight, radT, Nat.mul_zero, Nat.mul_one, Nat.reduceMul, pow_zero, one_mul,
    Pi.add_apply, neg_mul]
  rw [show -(2 * ‖z‖ ^ 2) = -‖z‖ ^ 2 + -‖z‖ ^ 2 by ring, Real.exp_add]
  ring

private theorem gaussF_norm_le (z : ℂ) : ‖gaussF z‖ ≤ radT 0 1 z + radT 1 1 z := by
  have h : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
  rw [gaussF, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc |z.re| * Real.exp (-‖z‖ ^ 2) ≤ (1 + ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm z).trans h) (Real.exp_nonneg _)
    _ = _ := by simp [radT, add_mul]

private theorem gaussH_norm_le (z : ℂ) : ‖gaussH z‖ ≤ 2 * (radT 0 1 z + radT 1 1 z) := by
  refine (norm_gaussH_le z).trans ?_
  simp only [radT, Nat.mul_zero, Nat.mul_one, pow_zero, one_mul, neg_mul]
  nlinarith [Real.exp_nonneg (-‖z‖ ^ 2)]

private theorem cutoffF_norm_le {C : ℝ} (hC : 0 ≤ C) (n : ℕ) (z : ℂ) :
    ‖cutoffF n z‖ ≤ weight C z := by
  have hbase := (gaussF_norm_le z)
  simp only [cutoffF, norm_mul, Real.norm_eq_abs, abs_of_nonneg (bump_nonneg n z)]
  rw [← Real.norm_eq_abs]
  exact ((mul_le_of_le_one_left (norm_nonneg _) (bump_le_one n z)).trans hbase).trans
    (le_mul_of_one_le_left (by unfold radT; positivity) (by linarith))

private theorem cutoffH_norm_le {C : ℝ}
    (hb : ∀ n z, ‖fderiv ℝ (bump n) z‖ ≤ C) (n : ℕ) (z : ℂ) :
    ‖cutoffH n z‖ ≤ weight C z := by
  have hder := ((bump_contDiff n).differentiable (by simp) z).hasFDerivAt.mul
    (gaussF_contDiff.differentiable (by simp) z).hasFDerivAt
  have hG : ‖fderiv ℝ gaussF z‖ = ‖gaussH z‖ := by
    rw [← gradient_gaussF z, gradient]
    exact ((InnerProductSpace.toDual ℝ ℂ).symm.norm_map _).symm
  have hdF : HasFDerivAt (cutoffF n) _ z := hder
  rw [cutoffH, gradient, (InnerProductSpace.toDual ℝ ℂ).symm.norm_map, hdF.fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hG, Real.norm_eq_abs, abs_of_nonneg (bump_nonneg n z)]
  have h1 : bump n z * ‖gaussH z‖ ≤ ‖gaussH z‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (bump_le_one n z)
  have h2 : ‖gaussF z‖ * ‖fderiv ℝ (bump n) z‖ ≤ (radT 0 1 z + radT 1 1 z) * C :=
    mul_le_mul (gaussF_norm_le z) (hb n z) (norm_nonneg _) (by unfold radT; positivity)
  unfold weight
  rw [add_comm C 2, add_mul, mul_comm C]
  exact add_le_add (h1.trans (gaussH_norm_le z)) (by simpa only [Real.norm_eq_abs] using h2)

/-- The nonnegative second moment of a configuration sum splits into one diagonal and one
ordered pair term. -/
private theorem square_mass_eq {K : ℂ → ℝ≥0∞} (hK : Measurable K) (η : Conf) :
    (∫⁻ z, K z ∂η.toMeasure) ^ 2 =
      (∑' ι : Fin 2 ↪ Occ η, K ((ι 0).1) * K ((ι 1).1)) + ∫⁻ z, K z ^ 2 ∂η.toMeasure := by
  let P : (Fin 2 → ℂ) → ℝ≥0∞ := fun q => K (q 0) * K (q 1)
  have hP : Measurable P := (hK.comp (measurable_pi_apply 0)).mul (hK.comp (measurable_pi_apply 1))
  have hpair :
      (∑' ι : Fin 2 ↪ Occ η, P (tuple η ι)) =
        ∫⁻ x, K x * (∫⁻ z, K z ∂(eraseAt η x).toMeasure) ∂η.toMeasure := by
    have hm : Measurable (fun y : (Fin 2 → ℂ) × Conf => P y.1) := hP.comp measurable_fst
    rw [← lintegral_campbellKernel 2 η hm, PalmCorollary.lintegral_campbellKernel_succ_snoc 1 η hm]
    refine lintegral_congr fun x => ?_
    let ξ := eraseAt η x
    have hM : Measurable (fun y : (Fin 1 → ℂ) × Conf => P (Fin.snoc y.1 x)) :=
      hP.comp (PalmCorollary.measurable_snocPair.comp
        (measurable_const.prodMk measurable_fst))
    rw [lintegral_campbellKernel 1 ξ hM, lintegral_eq_tsum_occ, ← ENNReal.tsum_mul_left,
      ← (embOneEquiv ξ).tsum_eq]
    refine tsum_congr fun ι => ?_
    change K ((Fin.snoc (tuple ξ ι) x : Fin 2 → ℂ) 0) *
      K ((Fin.snoc (tuple ξ ι) x : Fin 2 → ℂ) 1) = K x * K ((ι 0).1)
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last, mul_comm]
    rfl
  change _ = (∑' ι : Fin 2 ↪ Occ η, P (tuple η ι)) + _
  rw [hpair, pow_two, ← lintegral_mul_const _ hK, ← lintegral_add_right _ (hK.pow_const 2)]
  apply lintegral_congr_ae
  have hae : ∀ᵐ x ∂η.toMeasure, 0 < η.toMeasure {x} := ae_iff.2 (measure_compl_atoms η)
  filter_upwards [hae] with x hx
  have h1 : 1 ≤ η.toMeasure {x} := by
    rw [← mult_cast] at hx ⊢
    have hm : 0 < mult η x := by exact_mod_cast hx
    exact_mod_cast hm
  have he : (∫⁻ z, K z ∂η.toMeasure) =
      (∫⁻ z, K z ∂(eraseAt η x).toMeasure) + K x := by
    conv_lhs => rw [eraseAt_add η x h1]
    rw [lintegral_add_measure, lintegral_dirac]
  rw [he, mul_add, pow_two]

private theorem palm_square_mass_lt_top {K : ℂ → ℝ≥0∞} (hK : Measurable K)
    (h1 : (∫⁻ z, K z) < ⊤) (h2 : (∫⁻ z, K z ^ 2) < ⊤) :
    (∫⁻ η, (∫⁻ z, K z ∂η.toMeasure) ^ 2 ∂palmLaw) < ⊤ := by
  simp_rw [square_mass_eq hK]
  let P : (Fin 2 → ℂ) → ℝ≥0∞ := fun q => K (q 0) * K (q 1)
  have hP : Measurable P := (hK.comp (measurable_pi_apply 0)).mul (hK.comp (measurable_pi_apply 1))
  change (∫⁻ η, (∑' ι : Fin 2 ↪ Occ η, P (tuple η ι)) + ∫⁻ z, K z ^ 2 ∂η.toMeasure ∂palmLaw) < ⊤
  rw [lintegral_add_right _ (measurable_lintegral_conf (hK.pow_const 2)),
    PalmCorollary.lintegral_palmLaw_ordered 2 hP, lintegral_palmLaw_sum (hK.pow_const 2)]
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · calc
      _ ≤ ∫⁻ q, P q * ENNReal.ofReal (Real.pi⁻¹ ^ 2) :=
        lintegral_mono fun q => by gcongr; exact PalmCorollary.rootedDensity_le 2 q
      _ = ((∫⁻ z, K z) * (∫⁻ z, K z)) * ENNReal.ofReal (Real.pi⁻¹ ^ 2) := by
        rw [lintegral_mul_const _ hP]
        congr 1
        exact ((volume_preserving_finTwoArrow ℂ).lintegral_comp_emb
          MeasurableEquiv.finTwoArrow.measurableEmbedding (fun p : ℂ × ℂ => K p.1 * K p.2)).trans
            (lintegral_prod_mul hK.aemeasurable hK.aemeasurable)
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top h1 h1) ENNReal.ofReal_lt_top
  · calc
      _ ≤ ∫⁻ z, K z ^ 2 * ENNReal.ofReal (1 / Real.pi) :=
        lintegral_mono fun z => mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (resInt_le z)) (by positivity)
      _ < ⊤ := by
        rw [lintegral_mul_const _ (hK.pow_const 2)]
        exact ENNReal.mul_lt_top h2 ENNReal.ofReal_lt_top

private def mass (C : ℝ) (η : Conf) : ℝ := (∫⁻ z, ‖weight C z‖ₑ ∂η.toMeasure).toReal

private theorem weight_moments (C : ℝ) :
    (∫⁻ z, ‖weight C z‖ₑ) < ⊤ ∧ (∫⁻ z, ‖weight C z‖ₑ ^ 2) < ⊤ := by
  refine ⟨(integrable_weight C).2, ?_⟩
  have he (z : ℂ) : ‖weight C z‖ₑ ^ (2 : ℕ) = ENNReal.ofReal (weight C z ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  simp_rw [he]
  exact (integrable_weight_sq C).lintegral_lt_top

private theorem weight_count_bounds (C : ℝ) :
    MemLp (mass C) 2 palmLaw ∧ (∀ᵐ η ∂palmLaw, Integrable (weight C) η.toMeasure) := by
  let A := fun η : Conf => ∫⁻ z, ‖weight C z‖ₑ ∂η.toMeasure
  have hm : Measurable A := measurable_lintegral_conf (continuous_weight C).enorm.measurable
  obtain ⟨h1, h2⟩ := weight_moments C
  have hsq := palm_square_mass_lt_top (continuous_weight C).enorm.measurable h1 h2
  have hfin : ∀ᵐ η ∂palmLaw, A η ≠ ⊤ := by
    filter_upwards [ae_lt_top (hm.pow_const (2 : ℕ)) hsq.ne] with η hη htop
    change A η ^ (2 : ℕ) < ⊤ at hη
    simp [htop] at hη
  refine And.intro ?_ (hfin.mono fun η hz => ⟨(continuous_weight C).aestronglyMeasurable, hz.lt_top⟩)
  have hmeas : AEStronglyMeasurable (mass C) palmLaw := hm.ennreal_toReal.aestronglyMeasurable
  change eLpNorm (mass C) 2 palmLaw < ⊤
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) hmeas]
  have he : (∫⁻ η, ‖mass C η‖ₑ ^ (2 : ℝ) ∂palmLaw) = ∫⁻ η, A η ^ (2 : ℕ) ∂palmLaw := by
    apply lintegral_congr_ae
    filter_upwards [hfin] with η hz
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ofReal_norm]
    simp [mass, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, A, ENNReal.ofReal_toReal hz]
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, he]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hsq.ne

private theorem weight_mark_bound (C : ℝ) :
    MemLp (fun p : Conf × ℂ => weight C p.2) 2 GinInst.νs := by
  have hm : AEStronglyMeasurable (fun p : Conf × ℂ => weight C p.2) GinInst.νs :=
    ((continuous_weight C).measurable.comp measurable_snd).aestronglyMeasurable
  change eLpNorm (fun p : Conf × ℂ => weight C p.2) 2 GinInst.νs < ⊤
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) hm]
  apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
  rw [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num]
  simp_rw [ENNReal.rpow_natCast]
  rw [lintegral_νs_mark ((continuous_weight C).enorm.measurable.pow_const 2)]
  apply ne_of_lt
  calc
    _ ≤ ∫⁻ z, ‖weight C z‖ₑ ^ 2 * ENNReal.ofReal (1 / Real.pi) :=
      lintegral_mono fun z => mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (resInt_le z)) (by positivity)
    _ < ⊤ := by
      rw [lintegral_mul_const _ ((continuous_weight C).enorm.measurable.pow_const 2)]
      exact ENNReal.mul_lt_top (weight_moments C).2 ENNReal.ofReal_lt_top

private theorem tendsto_toLp_of_bound {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {F : ℕ → α → E} {W : α → ℝ}
    (hf : MemLp f 2 μ) (hF : ∀ n, MemLp (F n) 2 μ) (hW : MemLp W 2 μ)
    (hFW : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ ‖W x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)) := by
  have hW2 : (∫⁻ x, ‖W x‖ₑ ^ (2 : ℕ) ∂μ) < ⊤ := by
    have he (x : α) : ‖W x‖ₑ ^ (2 : ℕ) = ENNReal.ofReal (‖W x‖ ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [he]
    exact ((memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).1 hW).lintegral_lt_top
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x - f x‖ₑ ^ (2 : ℕ) ≤ 4 * ‖W x‖ₑ ^ (2 : ℕ) := by
    filter_upwards [ae_all_iff.2 hFW, hlim] with x hx ht
    have hfx : ‖f x‖ ≤ ‖W x‖ := le_of_tendsto_of_tendsto' ht.norm tendsto_const_nhds hx
    have hnorm := (norm_sub_le (F n x) (f x)).trans (add_le_add (hx n) hfx)
    have hnorm' : ‖F n x - f x‖ₑ ≤ 2 * ‖W x‖ₑ := by
      simp only [← ofReal_norm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc
      _ ≤ (2 * ‖W x‖ₑ) ^ (2 : ℕ) := pow_le_pow_left' hnorm' 2
      _ = _ := by ring
  have hlim0 : ∀ᵐ x ∂μ, Tendsto (fun n => ‖F n x - f x‖ₑ ^ (2 : ℕ)) atTop (𝓝 0) := by
    filter_upwards [hlim] with x hx
    have hz : Tendsto (fun n => ‖F n x - f x‖ₑ) atTop (𝓝 0) := by
      simpa using (hx.sub (tendsto_const_nhds (x := f x))).enorm
    have ht := (ENNReal.continuous_rpow_const (y := 2).tendsto 0).comp hz
    simpa [Function.comp_def, ENNReal.rpow_two] using ht
  have hI : Tendsto (fun n => ∫⁻ x, ‖F n x - f x‖ₑ ^ (2 : ℕ) ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence' (μ := μ) (f := fun _ => 0)
      (fun x => 4 * ‖W x‖ₑ ^ (2 : ℕ)) (fun n => (((hF n).aestronglyMeasurable.sub hf.aestronglyMeasurable).enorm.pow_const (2 : ℕ)))
      hbound (by rw [lintegral_const_mul' _ _ (by norm_num)]; exact
        (ENNReal.mul_lt_top (by norm_num) hW2).ne) hlim0
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF f hf]
  have he (n : ℕ) : eLpNorm (F n - f) 2 μ =
      (∫⁻ x, ‖F n x - f x‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)
      ((hF n).aestronglyMeasurable.sub hf.aestronglyMeasurable)]
    simp
  simp_rw [he]
  have h := (ENNReal.continuous_rpow_const (y := 1 / 2).tendsto 0).comp hI
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ))] using h

private theorem countLp_converges {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] {C : ℝ}
    {f : ℂ → E} {F : ℕ → ℂ → E} (hFc : ∀ n, Continuous (F n))
    (hFW : ∀ n z, ‖F n z‖ ≤ weight C z)
    (hlim : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (f z)))
    (hf : MemLp (fun η : Conf => ∫ z, f z ∂η.toMeasure) 2 palmLaw) :
    ∃ hF : ∀ n, MemLp (fun η : Conf => ∫ z, F n z ∂η.toMeasure) 2 palmLaw,
      Tendsto (fun n => (hF n).toLp (fun η : Conf => ∫ z, F n z ∂η.toMeasure)) atTop
        (𝓝 (hf.toLp (fun η : Conf => ∫ z, f z ∂η.toMeasure))) := by
  obtain ⟨hW, hWi⟩ := weight_count_bounds C
  have hFW' (n : ℕ) : ∀ᵐ η ∂palmLaw, ‖∫ z, F n z ∂η.toMeasure‖ ≤ ‖mass C η‖ := by
    filter_upwards [hWi] with η hη
    have hW0 : ∀ z, 0 ≤ weight C z := fun z => (norm_nonneg (F 0 z)).trans (hFW 0 z)
    calc
      _ ≤ ∫ z, weight C z ∂η.toMeasure :=
        norm_integral_le_of_norm_le hη (Eventually.of_forall (hFW n))
      _ = _ := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hW0) hη.1, Real.norm_eq_abs,
          mass, abs_of_nonneg ENNReal.toReal_nonneg]
        congr 1
        exact lintegral_congr fun z => by rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hW0 z)]
  have hF (n : ℕ) : MemLp (fun η : Conf => ∫ z, F n z ∂η.toMeasure) 2 palmLaw :=
    hW.of_le ((hFc n).stronglyMeasurable.integral_kernel (κ := confKernel)).aestronglyMeasurable (hFW' n)
  refine ⟨hF, tendsto_toLp_of_bound hf hF hW hFW' ?_⟩
  filter_upwards [hWi] with η hη
  exact tendsto_integral_of_dominated_convergence (weight C)
    (fun n => (hFc n).aestronglyMeasurable) hη (fun n => Eventually.of_forall (hFW n))
    (Eventually.of_forall hlim)

private def cutTrial (n : ℕ) : Trial Conf (Conf × ℂ) :=
  ⟨fun η => ∫ z, cutoffF n z ∂η.toMeasure, fun η => ∫ z, cutoffH n z ∂η.toMeasure,
    fun p => cutoffH n p.2⟩

private theorem cutTrial_mem (n : ℕ) : cutTrial n ∈ GinInst.kin.trials Csector := by
  refine ⟨_, sum_mem_Csector (cutoffF_contDiff n) (cutoffF_compact n), ?_⟩
  unfold cutTrial Kinematics.trialOf
  congr 1
  · exact funext (D_sum (cutoffF_contDiff n) (cutoffF_compact n))
  · exact funext (grad_sum (cutoffF_contDiff n) (cutoffF_compact n))

/-- The Gaussian value and derivative triple belongs to the closed relaxed physical sector graph
for any witnesses of its two unmarked L² conditions. -/
theorem gaussTrial_mem_relaxedGraph (hv : MemLp gaussTrial.val 2 palmLaw)
    (hD : MemLp gaussTrial.D 2 palmLaw) :
    gaussTrial.toH3 (ν := palmLaw) (νs := GinInst.νs) ⟨hv, hD, gauss_grad_memLp⟩ ∈
      relaxedGraph palmLaw GinInst.νs (trialGraph palmLaw GinInst.νs (GinInst.kin.trials Csector)) := by
  obtain ⟨C, hC, hB⟩ := fderiv_bump_bound
  have hF (z : ℂ) : Tendsto (fun n => cutoffF n z) atTop (𝓝 (gaussF z)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoffF_eventually z] with n hn using hn.symm
  have hH (z : ℂ) : Tendsto (fun n => cutoffH n z) atTop (𝓝 (gaussH z)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoffH_eventually z] with n hn using hn.symm
  obtain ⟨hV, hvlim⟩ := countLp_converges (fun n => (cutoffF_contDiff n).continuous)
    (cutoffF_norm_le hC) hF hv
  obtain ⟨hT, hdlim⟩ := countLp_converges cutoffH_continuous (cutoffH_norm_le hB) hH hD
  let M := fun p : Conf × ℂ => weight C p.2
  have hMW (n : ℕ) : ∀ᵐ p ∂GinInst.νs, ‖(cutTrial n).grad p‖ ≤ ‖M p‖ :=
    Eventually.of_forall fun p => (cutoffH_norm_le hB n p.2).trans (Real.le_norm_self _)
  have hG (n : ℕ) : MemLp (cutTrial n).grad 2 GinInst.νs :=
    (weight_mark_bound C).of_le (((cutoffH_continuous n).measurable.comp measurable_snd).aestronglyMeasurable)
      (hMW n)
  have hglim := tendsto_toLp_of_bound gauss_grad_memLp hG (weight_mark_bound C) hMW
    (Eventually.of_forall fun p : Conf × ℂ => hH p.2)
  let S := trialGraph palmLaw GinInst.νs (GinInst.kin.trials Csector)
  have hlim : Tendsto (fun n => (cutTrial n).toH3 ⟨hV n, hT n, hG n⟩) atTop
      (𝓝 (gaussTrial.toH3 ⟨hv, hD, gauss_grad_memLp⟩)) :=
    hvlim.prodMk_nhds (hdlim.prodMk_nhds hglim)
  apply (Submodule.isClosed_topologicalClosure (Submodule.span ℝ S)).mem_of_tendsto hlim
  exact Eventually.of_forall fun n =>
    subset_closure (Submodule.subset_span (toH3_mem_trialGraph (cutTrial_mem n) ⟨hV n, hT n, hG n⟩))

end

end Ginibre.Static.GaussMem
