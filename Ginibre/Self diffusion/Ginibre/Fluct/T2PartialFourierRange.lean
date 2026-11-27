import Ginibre.Fluct.T2CorePins
import Ginibre.Fluct.T2PartialFourierGraph
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Approximation in the inverse direction of the coupled partial Fourier graph. -/

noncomputable section

namespace Ginibre.Fluct.T2

open MeasureTheory Set Filter Topology FourierTransform
open scoped ContDiff ENNReal Topology FourierTransform LineDeriv RealInnerProductSpace
open Ginibre.ConfSpace (Conf)
open Ginibre.Dyn Ginibre.Fluct.T2.Core

private local instance : tag.IsAddHaarMeasure :=
  Measure.IsAddHaarMeasure.smul volume
    (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 / Real.pi)))
    ENNReal.ofReal_ne_top

private def cutoffBump : ContDiffBump (0 : ℂ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private def cutoffDilation (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem cutoffDilation_pos (n : ℕ) : 0 < cutoffDilation n := by
  unfold cutoffDilation
  positivity

private theorem cutoffDilation_le_one (n : ℕ) : cutoffDilation n ≤ 1 := by
  unfold cutoffDilation
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

private def spatialCutoff (a : SchwartzMap ℂ ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  cutoffBump (cutoffDilation n • x) • a x

private theorem spatialCutoff_smooth (a : SchwartzMap ℂ ℂ) (n : ℕ) :
    ContDiff ℝ ∞ (spatialCutoff a n) :=
  (cutoffBump.contDiff.comp (contDiff_id.const_smul (cutoffDilation n))).smul (a.smooth ⊤)

private theorem spatialCutoff_support (a : SchwartzMap ℂ ℂ) (n : ℕ) :
    HasCompactSupport (spatialCutoff a n) :=
  (cutoffBump.hasCompactSupport.comp_smul (cutoffDilation_pos n).ne').smul_right

/-- Compactly supported smooth truncations of a scalar Schwartz tag factor. -/
def t2SpatialSchwartzCutoff (a : SchwartzMap ℂ ℂ) (n : ℕ) : SchwartzMap ℂ ℂ :=
  (spatialCutoff_support a n).toSchwartzMap (spatialCutoff_smooth a n)

theorem t2SpatialSchwartzCutoff_hasCompactSupport (a : SchwartzMap ℂ ℂ) (n : ℕ) :
    HasCompactSupport (⇑(t2SpatialSchwartzCutoff a n)) :=
  spatialCutoff_support a n

private theorem norm_fderiv_cutoffBump_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, ‖fderiv ℝ (⇑cutoffBump) x‖ ≤ C := by
  let f := fderiv ℝ (⇑cutoffBump)
  have hs : HasCompactSupport f := cutoffBump.hasCompactSupport.fderiv (𝕜 := ℝ)
  have hf : Continuous f :=
    (cutoffBump.contDiff (n := 1)).continuous_fderiv (by norm_num)
  obtain ⟨C, hC⟩ := hs.isCompact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · change ‖f x‖ ≤ max C 0
    rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

private theorem spatialCutoff_eventually_germ (a : SchwartzMap ℂ ℂ) (x : ℂ) :
    ∀ᶠ n : ℕ in atTop, (⇑(t2SpatialSchwartzCutoff a n)) =ᶠ[𝓝 x] a := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hb : cutoffDilation n • x ∈ Metric.ball (0 : ℂ) cutoffBump.rIn := by
    have hn' : ‖x‖ < (n : ℝ) + 1 := by
      exact hN.trans_le ((Nat.cast_le.mpr hn).trans (by linarith))
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (cutoffDilation_pos n).le]
    change ((n : ℝ) + 1)⁻¹ * ‖x‖ < 1
    rw [← div_eq_inv_mul]
    exact (div_lt_one (by positivity)).mpr hn'
  have hc : Continuous (fun y : ℂ => cutoffDilation n • y) :=
    (cutoffDilation n • ContinuousLinearMap.id ℝ ℂ).continuous
  have ht := (cutoffBump.eventuallyEq_one_of_mem_ball hb).filter_mono (hc.tendsto x)
  filter_upwards [ht] with y hy
  change cutoffBump (cutoffDilation n • y) = 1 at hy
  change cutoffBump (cutoffDilation n • y) • a y = a y
  rw [hy, one_smul]

private theorem spatialCutoff_deriv (a : SchwartzMap ℂ ℂ) (n : ℕ) (x v : ℂ) :
    (∂_{v} (t2SpatialSchwartzCutoff a n)) x =
      cutoffBump (cutoffDilation n • x) • (∂_{v} a) x +
      (cutoffDilation n * fderiv ℝ (⇑cutoffBump) (cutoffDilation n • x) v) • a x := by
  let L : ℂ →L[ℝ] ℂ := cutoffDilation n • ContinuousLinearMap.id ℝ ℂ
  have hb : HasFDerivAt (fun y : ℂ => cutoffBump (cutoffDilation n • y))
      ((fderiv ℝ (⇑cutoffBump) (cutoffDilation n • x)).comp L) x :=
    ((cutoffBump.contDiff (n := 1)).differentiable (by norm_num) _
      |>.hasFDerivAt).comp x L.hasFDerivAt
  have hh := hb.smul (a.hasFDerivAt x)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (spatialCutoff a n) x v = _
  change HasFDerivAt (spatialCutoff a n) _ x at hh
  rw [hh.fderiv]
  simp [L, smul_eq_mul]

open private tendsto_toLp_of_real_dominated from Ginibre.Dyn.CoupledCoreDensity

/-- The physical cutoff converges in the tag value norm and in every fixed
directional derivative norm. -/
theorem t2SpatialSchwartzCutoff_tendsto (a : SchwartzMap ℂ ℂ) (v : ℂ) :
    Tendsto (fun n => (t2SpatialSchwartzCutoff a n).toLp 2 tag) atTop (𝓝 (a.toLp 2 tag)) ∧
    Tendsto (fun n => (∂_{v} (t2SpatialSchwartzCutoff a n)).toLp 2 tag)
      atTop (𝓝 ((∂_{v} a).toLp 2 tag)) := by
  constructor
  · apply Ginibre.Static.tendsto_toLp_of_dominated
      (fun n => (t2SpatialSchwartzCutoff a n).memLp 2 tag) (a.memLp 2 tag)
      ((a.memLp 2 tag).const_smul (2 : ℝ))
    · intro n
      exact Eventually.of_forall fun x => by
        change ‖cutoffBump (cutoffDilation n • x) • a x - a x‖ ≤ ‖(2 : ℝ) • a x‖
        calc
          _ ≤ ‖cutoffBump (cutoffDilation n • x) • a x‖ + ‖a x‖ := norm_sub_le _ _
          _ ≤ ‖(2 : ℝ) • a x‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg cutoffBump.nonneg, Real.norm_ofNat]
            nlinarith [mul_le_mul_of_nonneg_right (cutoffBump.le_one (x := cutoffDilation n • x)) (norm_nonneg (a x))]
    · exact Eventually.of_forall fun x => tendsto_const_nhds.congr' <|
        (spatialCutoff_eventually_germ a x).mono fun n hn => hn.eq_of_nhds.symm
  · obtain ⟨C, hC, hB⟩ := norm_fderiv_cutoffBump_bounded
    let d := ∂_{v} a
    let K := C * ‖v‖
    have hK : 0 ≤ K := mul_nonneg hC (norm_nonneg v)
    have hm : MemLp (fun x => (2 : ℝ) * ‖d x‖ + K * ‖a x‖) 2 tag := by
      exact (((d.memLp 2 tag).norm.const_smul (2 : ℝ)).add ((a.memLp 2 tag).norm.const_smul K))
    have h := tendsto_toLp_of_real_dominated
      (F := fun n => ⇑(∂_{v} (t2SpatialSchwartzCutoff a n) : SchwartzMap ℂ ℂ)) (f := d)
      (m := fun x => (2 : ℝ) * ‖d x‖ + K * ‖a x‖)
      (fun n => (∂_{v} (t2SpatialSchwartzCutoff a n)).memLp 2 tag) (d.memLp 2 tag) hm
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        change ‖(∂_{v} (t2SpatialSchwartzCutoff a n)) x - d x‖ ≤ _
        rw [spatialCutoff_deriv]
        have h₁ : ‖cutoffBump (cutoffDilation n • x) • d x‖ ≤ ‖d x‖ := by
          rw [norm_smul, Real.norm_of_nonneg cutoffBump.nonneg]
          exact mul_le_of_le_one_left (norm_nonneg _) (cutoffBump.le_one (x := cutoffDilation n • x))
        have h₂ : ‖(cutoffDilation n * fderiv ℝ (⇑cutoffBump) (cutoffDilation n • x) v) • a x‖
            ≤ K * ‖a x‖ := by
          rw [norm_smul, norm_mul, Real.norm_of_nonneg (cutoffDilation_pos n).le]
          gcongr
          calc
            _ ≤ 1 * ‖fderiv ℝ (⇑cutoffBump) (cutoffDilation n • x) v‖ := by
              gcongr
              exact cutoffDilation_le_one n
            _ ≤ K := by
              rw [one_mul]
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
        calc
          _ ≤ ‖cutoffBump (cutoffDilation n • x) • d x +
              (cutoffDilation n * fderiv ℝ (⇑cutoffBump) (cutoffDilation n • x) v) • a x‖ +
                ‖d x‖ := norm_sub_le _ _
          _ ≤ (‖d x‖ + K * ‖a x‖) + ‖d x‖ :=
            add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) le_rfl
          _ = (2 : ℝ) * ‖d x‖ + K * ‖a x‖ := by ring)
      (Eventually.of_forall fun x => tendsto_const_nhds.congr' <|
        (spatialCutoff_eventually_germ a x).mono fun n hn => by
          change (∂_{v} a) x = (∂_{v} (t2SpatialSchwartzCutoff a n)) x
          rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
          exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hn.fderiv_eq.symm)
    exact h


private def freqWeight (x : ℂ) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

private theorem freqWeight_pos (x : ℂ) : 0 < freqWeight x :=
  Real.sqrt_pos.2 (by positivity)

private theorem freqWeight_ge_one (x : ℂ) : 1 ≤ freqWeight x :=
  (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg ‖x‖])

private theorem freqWeight_ge_norm (x : ℂ) : ‖x‖ ≤ freqWeight x :=
  (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)

private theorem freqWeight_smooth : ContDiff ℝ ∞ freqWeight :=
  (contDiff_const.add (contDiff_norm_sq ℂ)).sqrt (fun _ => by positivity)

private theorem freqWeight_le (x : ℂ) : freqWeight x ≤ 1 + |x.re| + |x.im| := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  have hx : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hx, ← sq_abs x.re, ← sq_abs x.im]
  nlinarith [abs_nonneg x.re, abs_nonneg x.im,
    mul_nonneg (abs_nonneg x.re) (abs_nonneg x.im)]

private theorem angularCoord_growth (v : ℂ) :
    (fun ξ : ℂ => (inner ℝ ξ v : ℂ)).HasTemperateGrowth :=
  (Complex.ofRealCLM.comp ((innerSL ℝ).flip v)).hasTemperateGrowth

private def coordSchwartz (v : ℂ) : SchwartzMap ℂ ℂ →L[ℂ] SchwartzMap ℂ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ : ℂ => (inner ℝ ξ v : ℂ))

private theorem coordSchwartz_apply (v : ℂ) (a : SchwartzMap ℂ ℂ) (ξ : ℂ) :
    coordSchwartz v a ξ = (inner ℝ ξ v : ℂ) * a ξ := by
  exact (SchwartzMap.smulLeftCLM_apply_apply (angularCoord_growth v) a ξ).trans (smul_eq_mul _ _)

private theorem inner_one_tag (x : ℂ) : inner ℝ x (1 : ℂ) = x.re := by
  simp [Complex.inner]

private theorem inner_I_tag (x : ℂ) : inner ℝ x Complex.I = x.im := by
  simp [Complex.inner, Complex.mul_re]

private theorem schwartz_weight_memLp (a : SchwartzMap ℂ ℂ) :
    MemLp (fun x => freqWeight x • a x) 2 tag := by
  have h : MemLp (fun x => ‖a x‖ + ‖coordSchwartz 1 a x‖ + ‖coordSchwartz Complex.I a x‖) 2 tag :=
    ((a.memLp 2 tag).norm.add ((coordSchwartz 1 a).memLp 2 tag).norm).add
      ((coordSchwartz Complex.I a).memLp 2 tag).norm
  apply h.mono' (freqWeight_smooth.continuous.smul a.continuous).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  change ‖freqWeight x • a x‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (freqWeight_pos x).le,
    coordSchwartz_apply, coordSchwartz_apply, inner_one_tag, inner_I_tag]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (1 + |x.re| + |x.im|) * ‖a x‖ :=
      mul_le_mul_of_nonneg_right (freqWeight_le x) (norm_nonneg _)
    _ = _ := by ring

private def weightSchwartz (a : SchwartzMap ℂ ℂ) : Lp ℂ 2 tag :=
  (schwartz_weight_memLp a).toLp _

private theorem weightSchwartz_ae (a : SchwartzMap ℂ ℂ) :
    ⇑(weightSchwartz a) =ᵐ[tag] fun x => freqWeight x • a x :=
  (schwartz_weight_memLp a).coeFn_toLp

private theorem weightSchwartz_sub (a b : SchwartzMap ℂ ℂ) :
    weightSchwartz (a - b) = weightSchwartz a - weightSchwartz b := by
  apply Lp.ext
  filter_upwards [weightSchwartz_ae (a - b), weightSchwartz_ae a, weightSchwartz_ae b,
    Lp.coeFn_sub (weightSchwartz a) (weightSchwartz b)] with x h h₁ h₂ hs
  rw [h, hs, Pi.sub_apply, h₁, h₂, sub_apply, smul_sub]

private theorem weightSchwartz_norm (a : SchwartzMap ℂ ℂ) :
    ‖weightSchwartz a‖ ≤ ‖a.toLp 2 tag‖ +
      ‖(coordSchwartz 1 a).toLp 2 tag‖ + ‖(coordSchwartz Complex.I a).toLp 2 tag‖ := by
  let p := (a.memLp 2 tag).norm.toLp (fun x => ‖a x‖)
  let q := ((coordSchwartz 1 a).memLp 2 tag).norm.toLp (fun x => ‖coordSchwartz 1 a x‖)
  let r := ((coordSchwartz Complex.I a).memLp 2 tag).norm.toLp
    (fun x => ‖coordSchwartz Complex.I a x‖)
  have hb : ‖weightSchwartz a‖ ≤ ‖p + q + r‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [weightSchwartz_ae a, Lp.coeFn_add (p + q) r, Lp.coeFn_add p q,
      (a.memLp 2 tag).norm.coeFn_toLp, ((coordSchwartz 1 a).memLp 2 tag).norm.coeFn_toLp,
      ((coordSchwartz Complex.I a).memLp 2 tag).norm.coeFn_toLp] with x ha h h' hp hq hr
    change p x = _ at hp
    change q x = _ at hq
    change r x = _ at hr
    rw [ha, h, Pi.add_apply, h', Pi.add_apply, hp, hq, hr, Real.norm_of_nonneg (by positivity),
      norm_smul, Real.norm_of_nonneg (freqWeight_pos x).le, coordSchwartz_apply,
      coordSchwartz_apply, inner_one_tag, inner_I_tag]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (1 + |x.re| + |x.im|) * ‖a x‖ :=
        mul_le_mul_of_nonneg_right (freqWeight_le x) (norm_nonneg _)
      _ = _ := by ring
  have hNorm (b : SchwartzMap ℂ ℂ) :
      ‖((b.memLp 2 tag).norm.toLp fun x => ‖b x‖)‖ = ‖b.toLp 2 tag‖ := by
    change ‖((b.memLp 2 tag).norm.toLp fun x => ‖b x‖)‖ =
      ‖(b.memLp 2 tag).toLp (⇑b)‖
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ b.continuous.aestronglyMeasurable]
  exact hb.trans ((norm_add_le _ _).trans (by
    grw [norm_add_le p q]
    simpa only [p, q, r, hNorm] using
      (le_refl (‖a.toLp 2 tag‖ + ‖(coordSchwartz 1 a).toLp 2 tag‖ +
        ‖(coordSchwartz Complex.I a).toLp 2 tag‖))))

open private negFourier_lineDeriv from Ginibre.Fluct.T2PartialFourierGraph

private theorem coord_fourier (v : ℂ) (a : SchwartzMap ℂ ℂ) :
    coordSchwartz v (𝓕 a) = (Complex.I * (2 * Real.pi : ℂ))⁻¹ • 𝓕 (∂_{v} a) := by
  ext x
  rw [coordSchwartz_apply, smul_apply]
  have h := negFourier_lineDeriv a x v
  rw [negFourier_eq_fourier, negFourier_eq_fourier] at h
  rw [h, show inner ℝ (angular x) v = (2 * Real.pi) * inner ℝ x v from
    real_inner_smul_left _ _ _]
  push_cast
  simp only [smul_eq_mul]
  have hc : (Complex.I * (2 * Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  calc
    _ = ((Complex.I * (2 * Real.pi : ℂ))⁻¹ * (Complex.I * (2 * Real.pi : ℂ))) *
      (inner ℝ x v : ℂ) * 𝓕 a x := by rw [inv_mul_cancel₀ hc, one_mul]
    _ = _ := by ring

private theorem tagSchwartz_toLp_smul (c : ℂ) (a : SchwartzMap ℂ ℂ) :
    (c • a).toLp 2 tag = c • a.toLp 2 tag :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 tag).map_smul c a

private theorem tagSchwartz_toLp_sub (a b : SchwartzMap ℂ ℂ) :
    (a - b).toLp 2 tag = a.toLp 2 tag - b.toLp 2 tag :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 tag).map_sub a b

/-- Fourier images of the spatial cutoffs converge with the full first-order
frequency weight. -/
theorem t2WeightedFourierCutoff_tendsto (a : SchwartzMap ℂ ℂ) :
    Tendsto (fun n => weightSchwartz (𝓕 (t2SpatialSchwartzCutoff a n)))
      atTop (𝓝 (weightSchwartz (𝓕 a))) := by
  have hV := (tagPlancherel ℂ).continuous.tendsto _ |>.comp
    (t2SpatialSchwartzCutoff_tendsto a 1).1
  simp only [Function.comp_def, tagPlancherel_toLp, SchwartzMap.fourierTransformCLM_apply] at hV
  have hD (v : ℂ) := (tagPlancherel ℂ).continuous.tendsto _ |>.comp
    (t2SpatialSchwartzCutoff_tendsto a v).2
  have hcoord (v : ℂ) :
      Tendsto (fun n => (coordSchwartz v (𝓕 (t2SpatialSchwartzCutoff a n))).toLp 2 tag)
        atTop (𝓝 ((coordSchwartz v (𝓕 a)).toLp 2 tag)) := by
    simp only [Function.comp_def, tagPlancherel_toLp, SchwartzMap.fourierTransformCLM_apply] at hD
    simpa only [coord_fourier, tagSchwartz_toLp_smul] using
      (hD v).const_smul ((Complex.I * (2 * Real.pi : ℂ))⁻¹)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb := (((tendsto_iff_norm_sub_tendsto_zero.mp hV).add
    (tendsto_iff_norm_sub_tendsto_zero.mp (hcoord 1))).add
    (tendsto_iff_norm_sub_tendsto_zero.mp (hcoord Complex.I)))
  rw [zero_add, zero_add] at hb
  apply squeeze_zero (fun _ => norm_nonneg _) ?_ hb
  intro n
  rw [← weightSchwartz_sub]
  simpa only [tagSchwartz_toLp_sub, map_sub] using
    weightSchwartz_norm (𝓕 (t2SpatialSchwartzCutoff a n) - 𝓕 a)


private theorem normalizedScalar_memLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r : ℂ → ℝ) (hr : Continuous r) (hb : ∀ x, |r x| ≤ 1)
    (f : Lp E 2 tag) :
    MemLp (fun x => r x • f x) 2 tag := by
  refine (Lp.memLp f).of_le_mul (c := 1) (hr.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)) ?_
  exact Eventually.of_forall fun x => by
    change ‖r x • f x‖ ≤ 1 * ‖f x‖
    rw [one_mul, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

private def normalizedScalarCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℂ → ℝ) (hr : Continuous r) (hb : ∀ x, |r x| ≤ 1) :
    Lp E 2 tag →L[ℝ] Lp E 2 tag :=
  LinearMap.mkContinuous
    { toFun := fun f => (normalizedScalar_memLp r hr hb f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(normalizedScalar_memLp r hr hb (f + g)).coeFn_toLp,
          (normalizedScalar_memLp r hr hb f).coeFn_toLp,
          (normalizedScalar_memLp r hr hb g).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((normalizedScalar_memLp r hr hb f).toLp _)
            ((normalizedScalar_memLp r hr hb g).toLp _)] with x h h₁ h₂ hf hg
        rw [h, hg, Pi.add_apply, h₁, h₂, hf, Pi.add_apply, smul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(normalizedScalar_memLp r hr hb (c • f)).coeFn_toLp,
          (normalizedScalar_memLp r hr hb f).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((normalizedScalar_memLp r hr hb f).toLp _)] with x h h₁ hf hs
        rw [RingHom.id_apply, h, hs, Pi.smul_apply, h₁, hf, Pi.smul_apply, smul_comm (r x) c] }
    1 fun f => by
      rw [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(normalizedScalar_memLp r hr hb f).coeFn_toLp] with x hx
      change ‖((normalizedScalar_memLp r hr hb f).toLp _) x‖ ≤ ‖f x‖
      rw [hx, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

private theorem normalizedScalarCLM_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℂ → ℝ) (hr : Continuous r) (hb : ∀ x, |r x| ≤ 1) (f : Lp E 2 tag) :
    ⇑(normalizedScalarCLM r hr hb f) =ᵐ[tag] fun x => r x • f x :=
  (normalizedScalar_memLp r hr hb f).coeFn_toLp

private local instance : NormedAddCommGroup CD := WithLp.instProdNormedAddCommGroup 2 D D
private local instance : NormedSpace ℝ CD := WithLp.instProdNormedSpace 2 ℝ D D
private local instance : NormedSpace ℝ (Lp CD 2 tag) := Lp.instNormedSpace

private def withTagLp {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace ℝ A] [NormedSpace ℝ B] (L : A →L[ℝ] B) : Lp A 2 tag →L[ℝ] Lp B 2 tag :=
  ContinuousLinearMap.compLpL (𝕜 := ℝ) (𝕜' := ℝ) 2 tag L

private theorem withTagLp_ae {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace ℝ A] [NormedSpace ℝ B] (L : A →L[ℝ] B) (u : Lp A 2 tag) :
    ⇑(withTagLp L u) =ᵐ[tag] fun ξ => L (u ξ) :=
  ContinuousLinearMap.coeFn_compLpL (𝕜 := ℝ) (𝕜' := ℝ) L u

private def unweightZero : Lp CD 2 tag →L[ℝ] Lp CD 2 tag :=
  normalizedScalarCLM (fun ξ => (freqWeight ξ)⁻¹)
    (freqWeight_smooth.continuous.inv₀ (fun ξ => (freqWeight_pos ξ).ne'))
    (fun ξ => by
      rw [abs_of_nonneg (inv_nonneg.mpr (freqWeight_pos ξ).le)]
      exact inv_le_one_of_one_le₀ (freqWeight_ge_one ξ))

private def unweightRe : Lp CD 2 tag →L[ℝ] Lp CD 2 tag :=
  normalizedScalarCLM (fun ξ => ξ.re / freqWeight ξ)
    (Complex.continuous_re.div freqWeight_smooth.continuous (fun ξ => (freqWeight_pos ξ).ne'))
    (fun ξ => by
      rw [abs_div, abs_of_pos (freqWeight_pos ξ)]
      exact (div_le_one (freqWeight_pos ξ)).mpr ((Complex.abs_re_le_norm ξ).trans (freqWeight_ge_norm ξ)))

private def unweightIm : Lp CD 2 tag →L[ℝ] Lp CD 2 tag :=
  normalizedScalarCLM (fun ξ => ξ.im / freqWeight ξ)
    (Complex.continuous_im.div freqWeight_smooth.continuous (fun ξ => (freqWeight_pos ξ).ne'))
    (fun ξ => by
      rw [abs_div, abs_of_pos (freqWeight_pos ξ)]
      exact (div_le_one (freqWeight_pos ξ)).mpr ((Complex.abs_im_le_norm ξ).trans (freqWeight_ge_norm ξ)))

open private packLp inclC_add inclC_smul continuous_inclC commonLp occLp tagLp
  shiftCLM shiftCLM_apply splitInclC splitPackLp gradRe gradIm
  fourierRange_iff_slots packedFourier
  residualDomain residualDomain_ae scaleDomain complexTagFactor complexTagFactor_apply tensorMode
  tagLp_ae packLp_ae t2Tensor_tag
  from Ginibre.Fluct.T2PartialFourierGraph

private def inclFieldCLM : CD →L[ℝ] CV where
  toFun := inclC
  map_add' := inclC_add
  map_smul' := inclC_smul
  cont := continuous_inclC

private def commonFieldCLM : CD →L[ℝ] Lp Grad 2 ν :=
  (packLp ν).comp
    ((common.comp (WithLp.fstL 2 ℝ D D)).prod (common.comp (WithLp.sndL 2 ℝ D D)))

private def occFieldCLM : CD →L[ℝ] Lp Grad 2 νs :=
  (packLp νs).comp
    ((occ.comp (WithLp.fstL 2 ℝ D D)).prod (occ.comp (WithLp.sndL 2 ℝ D D)))

private def shiftedFieldCLM (k : ℂ) : CD →L[ℝ] Lp Grad 2 ν :=
  (((shiftCLM k).compLpL 2 ν).restrictScalars ℝ).comp inclFieldCLM

private def normalizedTriple : Lp CD 2 tag →L[ℝ] T2FourierTriples :=
  ((withTagLp inclFieldCLM).comp unweightZero).prod
    (((2 * Real.pi) • ((withTagLp (shiftedFieldCLM 1)).comp unweightRe +
      (withTagLp (shiftedFieldCLM Complex.I)).comp unweightIm) -
      (withTagLp commonFieldCLM).comp unweightZero).prod
      ((withTagLp occFieldCLM).comp unweightZero))

private theorem shiftCLM_angular (ξ f : ℂ) :
    shiftCLM (angular ξ) f =
      (2 * Real.pi) • (ξ.re • shiftCLM 1 f + ξ.im • shiftCLM Complex.I f) := by
  simp only [shiftCLM_apply]
  ext j
  fin_cases j <;>
    simp [freqShift, angular, Complex.real_smul] <;> ring

private theorem shiftedFieldCLM_angular (ξ : ℂ) (u : CD) :
    shiftedFieldCLM (angular ξ) u =
      (2 * Real.pi) • (ξ.re • shiftedFieldCLM 1 u + ξ.im • shiftedFieldCLM Complex.I u) := by
  apply Lp.ext
  let f := inclC u
  let a := (shiftCLM 1).compLpL 2 ν f
  let b := (shiftCLM Complex.I).compLpL 2 ν f
  let g := ξ.re • a + ξ.im • b
  change ⇑((shiftCLM (angular ξ)).compLpL 2 ν f) =ᵐ[ν] ⇑((2 * Real.pi) • g)
  filter_upwards [(shiftCLM (angular ξ)).coeFn_compLpL f, (shiftCLM 1).coeFn_compLpL f,
    (shiftCLM Complex.I).coeFn_compLpL f, Lp.coeFn_smul (2 * Real.pi) g,
    Lp.coeFn_add (ξ.re • a) (ξ.im • b), Lp.coeFn_smul ξ.re a, Lp.coeFn_smul ξ.im b]
    with x hx ha hb h₀ h₁ h₂ h₃
  change a x = _ at ha
  change b x = _ at hb
  rw [hx, h₀, Pi.smul_apply, h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, Pi.smul_apply, ha, hb]
  exact shiftCLM_angular ξ (f x)

private theorem normalizedTriple_sections (u : Lp CD 2 tag) :
    ∀ᵐ ξ ∂tag,
      (normalizedTriple u).1 ξ = inclC ((freqWeight ξ)⁻¹ • u ξ) ∧
      (normalizedTriple u).2.1 ξ = tagLp (angular ξ) ((freqWeight ξ)⁻¹ • u ξ) ∧
      (normalizedTriple u).2.2 ξ = occLp ((freqWeight ξ)⁻¹ • u ξ) := by
  let x := unweightZero u
  let y := unweightRe u
  let z := unweightIm u
  let a := withTagLp (shiftedFieldCLM 1) y
  let b := withTagLp (shiftedFieldCLM Complex.I) z
  let c := (withTagLp commonFieldCLM) x
  change ∀ᵐ ξ ∂tag, (withTagLp inclFieldCLM x) ξ = _ ∧
    (((2 * Real.pi) • (a + b)) - c) ξ = _ ∧ (withTagLp occFieldCLM x) ξ = _
  have hx : ⇑x =ᵐ[tag] fun ξ => (freqWeight ξ)⁻¹ • u ξ := normalizedScalarCLM_ae _ _ _ _
  have hy : ⇑y =ᵐ[tag] fun ξ => (ξ.re / freqWeight ξ) • u ξ := normalizedScalarCLM_ae _ _ _ _
  have hz : ⇑z =ᵐ[tag] fun ξ => (ξ.im / freqWeight ξ) • u ξ := normalizedScalarCLM_ae _ _ _ _
  filter_upwards [hx, hy, hz, withTagLp_ae inclFieldCLM x, withTagLp_ae occFieldCLM x,
    withTagLp_ae (shiftedFieldCLM 1) y, withTagLp_ae (shiftedFieldCLM Complex.I) z,
    withTagLp_ae commonFieldCLM x, Lp.coeFn_sub ((2 * Real.pi) • (a + b)) c,
    Lp.coeFn_smul (2 * Real.pi) (a + b), Lp.coeFn_add a b]
    with ξ h₀ h₁ h₂ hf ho ha hb hc hs hm hp
  change a ξ = _ at ha
  change b ξ = _ at hb
  change c ξ = _ at hc
  refine ⟨by rw [hf, h₀]; rfl, ?_, by rw [ho, h₀]; rfl⟩
  rw [hs, Pi.sub_apply, hm, Pi.smul_apply, hp, Pi.add_apply, ha, hb, hc, h₀, h₁, h₂]
  change _ = shiftedFieldCLM (angular ξ) ((freqWeight ξ)⁻¹ • u ξ) -
    commonFieldCLM ((freqWeight ξ)⁻¹ • u ξ)
  simp only [shiftedFieldCLM_angular, map_smul, smul_add, smul_smul, div_eq_mul_inv]
  have hcoeff (r : ℝ) : (2 * Real.pi) * (r * (freqWeight ξ)⁻¹) =
      (freqWeight ξ)⁻¹ * ((2 * Real.pi) * r) := by ring
  rw [hcoeff ξ.re, hcoeff ξ.im]


private def CompactTagSchwartz := {a : SchwartzMap ℂ ℂ // HasCompactSupport (⇑a)}

private def weightedCoreTag (a : CompactTagSchwartz) : Lp ℂ 2 tag :=
  weightSchwartz (𝓕 a.val)

/-- Fourier transforms of compactly supported smooth tag factors are dense in
the norm that controls the value and both frequency multipliers. -/
theorem t2WeightCoreTag_dense : DenseRange weightedCoreTag := by
  have hc (a : CompactTagSchwartz) : a.val.toLp 2 tag ∈ closure (range weightedCoreTag) := by
    let f : ℂ → ℂ := fun x => (freqWeight x)⁻¹ • a.val x
    have hs : HasCompactSupport f := by
      change HasCompactSupport ((fun x => (freqWeight x)⁻¹) • (⇑a.val))
      exact a.property.smul_left
    have hd : ContDiff ℝ ∞ f :=
      (freqWeight_smooth.inv (fun x => (freqWeight_pos x).ne')).smul (a.val.smooth ⊤)
    let s := hs.toSchwartzMap hd
    have he : weightSchwartz s = a.val.toLp 2 tag := by
      apply Lp.ext
      filter_upwards [weightSchwartz_ae s, a.val.coeFn_toLp 2 tag] with x hx hy
      rw [hx, hy]
      change freqWeight x • ((freqWeight x)⁻¹ • a.val x) = _
      rw [smul_smul, mul_inv_cancel₀ (freqWeight_pos x).ne', one_smul]
    let b : SchwartzMap ℂ ℂ := 𝓕⁻ s
    have hb : 𝓕 b = s := FourierTransform.fourier_fourierInv_eq s
    have ht := t2WeightedFourierCutoff_tendsto b
    rw [hb, he] at ht
    exact isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun n =>
      subset_closure ⟨⟨t2SpatialSchwartzCutoff b n, t2SpatialSchwartzCutoff_hasCompactSupport b n⟩,
        rfl⟩)
  have hs (a : SchwartzMap ℂ ℂ) : a.toLp 2 tag ∈ closure (range weightedCoreTag) :=
    isClosed_closure.mem_of_tendsto (t2SpatialSchwartzCutoff_tendsto a 1).1
      (Eventually.of_forall fun n =>
        hc ⟨t2SpatialSchwartzCutoff a n, t2SpatialSchwartzCutoff_hasCompactSupport a n⟩)
  intro f
  have h := SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (μ := tag)
    (p := 2) ENNReal.ofNat_ne_top f
  exact closure_minimal (Set.range_subset_iff.mpr hs) isClosed_closure h

private def domainScalarCLM (v : D) : ℂ →L[ℝ] CD :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ D D).symm.toContinuousLinearMap.comp
    (((ContinuousLinearMap.toSpanSingleton ℝ v).comp Complex.reCLM).prod
      ((ContinuousLinearMap.toSpanSingleton ℝ v).comp Complex.imCLM))

private theorem domainScalarCLM_apply (v : D) (c : ℂ) :
    domainScalarCLM v c = scaleDomain v c := rfl

private def domainTensorCLM (v : D) : Lp ℂ 2 tag →L[ℝ] Lp CD 2 tag :=
  withTagLp (domainScalarCLM v)

private theorem domainTensorCLM_ae (v : D) (a : Lp ℂ 2 tag) :
    ⇑(domainTensorCLM v a) =ᵐ[tag] fun ξ => scaleDomain v (a ξ) :=
  withTagLp_ae (domainScalarCLM v) a

private theorem domainScalar_smul_real (v : D) (r : ℝ) (c : ℂ) :
    scaleDomain v (r • c) = r • scaleDomain v c :=
  (domainScalarCLM v).map_smul r c

private theorem domainScalar_norm (v : D) (c : ℂ) :
    ‖scaleDomain v c‖ = ‖c‖ * ‖v‖ := by
  have h : ‖scaleDomain v c‖ ^ 2 = (‖c‖ * ‖v‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow]
    change ‖c.re • v‖ ^ 2 + ‖c.im • v‖ ^ 2 = _
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs, ← add_mul, Complex.sq_norm, Complex.normSq_apply]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h

private theorem continuous_domainTensor_factor (a : Lp ℂ 2 tag) :
    Continuous (fun v : D => domainTensorCLM v a) := by
  let L : D →ₗ[ℝ] Lp CD 2 tag :=
    { toFun := fun v => domainTensorCLM v a
      map_add' := fun v w => by
        apply Lp.ext
        filter_upwards [domainTensorCLM_ae (v+w) a, domainTensorCLM_ae v a,
          domainTensorCLM_ae w a, Lp.coeFn_add (domainTensorCLM v a) (domainTensorCLM w a)]
          with ξ h hv hw ha
        rw [h, ha, Pi.add_apply, hv, hw]
        apply (WithLp.prodContinuousLinearEquiv 2 ℝ D D).injective
        change ((a ξ).re • (v+w), (a ξ).im • (v+w)) =
          ((a ξ).re • v + (a ξ).re • w, (a ξ).im • v + (a ξ).im • w)
        simp only [smul_add]
      map_smul' := fun r v => by
        apply Lp.ext
        filter_upwards [domainTensorCLM_ae (r • v) a, domainTensorCLM_ae v a,
          Lp.coeFn_smul r (domainTensorCLM v a)] with ξ h hv ha
        rw [RingHom.id_apply, h, ha, Pi.smul_apply, hv]
        apply (WithLp.prodContinuousLinearEquiv 2 ℝ D D).injective
        change ((a ξ).re • (r • v), (a ξ).im • (r • v)) =
          (r • ((a ξ).re • v), r • ((a ξ).im • v))
        rw [smul_comm (a ξ).re r, smul_comm (a ξ).im r] }
  exact (L.mkContinuous ‖a‖ (fun v => by
    rw [mul_comm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [domainTensorCLM_ae v a] with ξ hξ
    change ‖domainTensorCLM v a ξ‖ ≤ _
    rw [hξ, domainScalar_norm, mul_comm])).continuous

private theorem normalizedTensor_sections (v : D) (a : SchwartzMap ℂ ℂ) :
    ∀ᵐ ξ ∂tag,
      let u := scaleDomain v (a ξ)
      let p := normalizedTriple (domainTensorCLM v (weightSchwartz a))
      p.1 ξ = inclC u ∧ p.2.1 ξ = tagLp (angular ξ) u ∧ p.2.2 ξ = occLp u := by
  filter_upwards [normalizedTriple_sections (domainTensorCLM v (weightSchwartz a)),
    domainTensorCLM_ae v (weightSchwartz a), weightSchwartz_ae a] with ξ h hu ha
  have hscale : (freqWeight ξ)⁻¹ • domainTensorCLM v (weightSchwartz a) ξ =
      scaleDomain v (a ξ) := by
    rw [hu, ha, ← domainScalar_smul_real, smul_smul, inv_mul_cancel₀ (freqWeight_pos ξ).ne', one_smul]
  simpa only [hscale] using h

private theorem normalizedCoreTensor_eq (φ : ℂ → ℝ) (g : Conf → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hg : g ∈ CoupledCore.residualD0)
    (imaginary : Bool) :
    normalizedTriple (domainTensorCLM (residualDomain g hg)
      (weightSchwartz (𝓕 (complexTagFactor φ hφ hc imaginary)))) =
      t2TransformedCoreTensor φ g hφ hc hg imaginary := by
  let v := residualDomain g hg
  let a := complexTagFactor φ hφ hc imaginary
  let u := t2TensorField φ g hφ hc hg imaginary
  let p := t2TransformedCoreTensor φ g hφ hc hg imaginary
  let q := normalizedTriple (domainTensorCLM v (weightSchwartz (𝓕 a)))
  obtain ⟨_, h⟩ := t2Tensor_value_occ φ g hφ hc hg imaginary
  have ht := t2Tensor_tag φ g hφ hc hg imaginary
  have hq := (normalizedTensor_sections v (𝓕 a)).mono fun ξ hξ => by
    rw [← negFourier_eq_fourier] at hξ
    exact hξ
  refine Prod.ext (Lp.ext ?_) (Prod.ext (Lp.ext ?_) (Lp.ext ?_))
  · filter_upwards [h, hq] with ξ hx hy
    exact hy.1.trans hx.1.symm
  · filter_upwards [ht, hq] with ξ hx hy
    apply Lp.ext
    rw [hy.2.1]
    exact (tagLp_ae _ _).trans (Filter.EventuallyEq.symm hx)
  · filter_upwards [h, hq] with ξ hx hy
    apply Lp.ext
    rw [hy.2.2]
    exact (packLp_ae νs _ _).trans (Filter.EventuallyEq.symm hx.2)


open private unweight from Ginibre.Dyn.RelativeForm

private abbrev FibreSlots := CV × Lp Grad 2 ν × Lp Grad 2 νs

private def recoverWeighted (part : ℂ →L[ℝ] ℝ) (gradPart : Grad →L[ℝ] ℂ) :
    FibreSlots →L[ℝ] RelativeForm.Weighted :=
  unweight.symm.toContinuousLinearMap.comp
    (((part.compLpL 2 ν).comp (ContinuousLinearMap.fst ℝ CV (Lp Grad 2 ν × Lp Grad 2 νs))).prod
      ((((gradPart.compLpL 2 ν).prodMap (gradPart.compLpL 2 νs))).comp
        (ContinuousLinearMap.snd ℝ CV (Lp Grad 2 ν × Lp Grad 2 νs))))

private def recoverDomainPair :
    FibreSlots →L[ℝ] WithLp 2 (RelativeForm.Weighted × RelativeForm.Weighted) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ RelativeForm.Weighted RelativeForm.Weighted).symm.toContinuousLinearMap.comp
      ((recoverWeighted Complex.reCLM gradRe).prod (recoverWeighted Complex.imCLM gradIm))

private theorem norm_recoverDomainPair (u : CD) :
    ‖recoverDomainPair (inclC u, commonLp u, occLp u)‖ = ‖u‖ := by
  have he : recoverDomainPair (inclC u, commonLp u, occLp u) =
      WithLp.toLp 2 (u.ofLp.1.val, u.ofLp.2.val) := by
    change WithLp.toLp 2
      (unweight.symm (Complex.reCLM.compLpL 2 ν (inclC u),
        gradRe.compLpL 2 ν (commonLp u), gradRe.compLpL 2 νs (occLp u)),
       unweight.symm (Complex.imCLM.compLpL 2 ν (inclC u),
        gradIm.compLpL 2 ν (commonLp u), gradIm.compLpL 2 νs (occLp u))) = _
    rw [(splitInclC u).1, (splitInclC u).2]
    unfold commonLp occLp
    rw [(splitPackLp ν _ _).1, (splitPackLp ν _ _).2,
      (splitPackLp νs _ _).1, (splitPackLp νs _ _).2]
    change WithLp.toLp 2 (unweight.symm (unweight u.ofLp.1.val),
      unweight.symm (unweight u.ofLp.2.val)) = _
    rw [unweight.symm_apply_apply, unweight.symm_apply_apply]
  rw [he]
  calc
    ‖WithLp.toLp 2 (u.ofLp.1.val, u.ofLp.2.val)‖ =
        Real.sqrt (‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2) := by rw [WithLp.prod_norm_eq_of_L2]; rfl
    _ = ‖u‖ := (WithLp.prod_norm_eq_of_L2 u).symm

private theorem shiftedSlot_norm (ξ : ℂ) (u : CD) :
    ‖shiftedFieldCLM (angular ξ) u‖ ≤ (2 * Real.pi * ‖ξ‖) * ‖inclC u‖ := by
  have hk : ‖shiftCLM (angular ξ)‖ ≤ 2 * Real.pi * ‖ξ‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro f
    rw [shiftCLM_apply, norm_freqShift, angular, norm_smul, Real.norm_of_nonneg (by positivity)]
  change ‖(shiftCLM (angular ξ)).compLpL 2 ν (inclC u)‖ ≤ _
  exact (((shiftCLM (angular ξ)).compLpL 2 ν).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.norm_compLpL_le (shiftCLM (angular ξ))).trans hk) (norm_nonneg _))

private theorem domainNorm_le_slots (ξ : ℂ) (u : CD) (R : ℝ)
    (hR : ‖ξ‖ ≤ R) :
    ‖u‖ ≤ (‖recoverDomainPair‖ * (1 + 2 * Real.pi * R)) *
      (‖inclC u‖ + ‖tagLp (angular ξ) u‖ + ‖occLp u‖) := by
  have hn : 0 ≤ R := (norm_nonneg ξ).trans hR
  have hcommon : ‖commonLp u‖ ≤ (2 * Real.pi * R) * ‖inclC u‖ + ‖tagLp (angular ξ) u‖ := by
    have he : commonLp u = shiftedFieldCLM (angular ξ) u - tagLp (angular ξ) u := by
      let A := (shiftCLM (angular ξ)).compLpL 2 ν (inclC u)
      change commonLp u = A - (A - commonLp u)
      rw [sub_sub_cancel]
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add
      ((shiftedSlot_norm ξ u).trans (by gcongr)) le_rfl)
  rw [← norm_recoverDomainPair u]
  apply (recoverDomainPair.le_opNorm _).trans
  rw [mul_assoc]
  gcongr
  have hprod : ‖(inclC u, commonLp u, occLp u)‖ ≤ ‖inclC u‖ + ‖commonLp u‖ + ‖occLp u‖ := by
    simp only [Prod.norm_def, max_le_iff]
    constructor
    · linarith [norm_nonneg (commonLp u), norm_nonneg (occLp u)]
    · constructor <;> linarith [norm_nonneg (inclC u), norm_nonneg (commonLp u), norm_nonneg (occLp u)]
  refine hprod.trans ?_
  nlinarith [mul_nonneg (show 0 ≤ 2 * Real.pi * R by positivity) (norm_nonneg (tagLp (angular ξ) u)),
    mul_nonneg (show 0 ≤ 2 * Real.pi * R by positivity) (norm_nonneg (occLp u))]

private theorem normalizedTriple_of_slots_memLp (p : T2FourierTriples) (v : ℂ → CD)
    (hm : MemLp (fun ξ => freqWeight ξ • v ξ) 2 tag)
    (hslots : ∀ᵐ ξ ∂tag, p.1 ξ = inclC (v ξ) ∧
      p.2.1 ξ = tagLp (angular ξ) (v ξ) ∧ p.2.2 ξ = occLp (v ξ)) :
    normalizedTriple (hm.toLp _) = p := by
  let w : Lp CD 2 tag := hm.toLp _
  have hsections : ∀ᵐ ξ ∂tag,
      (normalizedTriple w).1 ξ = p.1 ξ ∧
      (normalizedTriple w).2.1 ξ = p.2.1 ξ ∧ (normalizedTriple w).2.2 ξ = p.2.2 ξ := by
    filter_upwards [normalizedTriple_sections w, hm.coeFn_toLp, hslots] with ξ h₁ h₂ h₃
    change w ξ = freqWeight ξ • v ξ at h₂
    have heq : (freqWeight ξ)⁻¹ • w ξ = v ξ :=
      (congrArg (fun x : CD => (freqWeight ξ)⁻¹ • x) h₂).trans
        (inv_smul_smul₀ (freqWeight_pos ξ).ne' (v ξ))
    rw [heq] at h₁
    exact ⟨h₁.1.trans h₃.1.symm, h₁.2.1.trans h₃.2.1.symm, h₁.2.2.trans h₃.2.2.symm⟩
  have hf : (normalizedTriple w).1 = p.1 :=
    Lp.ext (hsections.mono fun _ h => h.1)
  have hb : (normalizedTriple w).2.1 = p.2.1 :=
    Lp.ext (hsections.mono fun _ h => h.2.1)
  have hz : (normalizedTriple w).2.2 = p.2.2 :=
    Lp.ext (hsections.mono fun _ h => h.2.2)
  exact Prod.ext hf (Prod.ext hb hz)

/-- A bounded-frequency triple in the contract has a preimage under a bounded
linear map on an ordinary Bochner L² space of relative-domain vectors. -/
theorem t2BoundedFourierRange_lift (p : T2FourierTriples)
    (hp : FourierRange p.1 p.2.1 p.2.2) (hb : T2FourierBoundedSupport p) :
    p ∈ range normalizedTriple := by
  obtain ⟨n, hsn⟩ := hb
  obtain ⟨u, hu, he⟩ := (fourierRange_iff_slots _ _ _).mp hp
  let S : Set ℂ := Metric.ball 0 (n : ℝ)
  let v := S.indicator u
  have hv : AEStronglyMeasurable v tag := hu.indicator Metric.isOpen_ball.measurableSet
  have hslots : ∀ᵐ ξ ∂tag, p.1 ξ = inclC (v ξ) ∧
      p.2.1 ξ = tagLp (angular ξ) (v ξ) ∧ p.2.2 ξ = occLp (v ξ) := by
    filter_upwards [he, hsn] with ξ hξ h
    by_cases hmem : ξ ∈ S
    · simpa [v, hmem] using hξ
    · obtain ⟨h₁, h₂, h₃⟩ := h hmem
      have hp0 {A : Type} [MeasurableSpace A] (m : Measure A) : packLp m (0,0) = 0 :=
        map_zero (packLp m)
      simp [v, hmem, h₁, h₂, h₃, inclC, tagLp, commonLp, occLp, hp0]
  let Q := (1 + 2 * (n : ℝ)) * (‖recoverDomainPair‖ * (1 + 2 * Real.pi * n))
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hs : MemLp (fun ξ => ‖p.1 ξ‖ + ‖p.2.1 ξ‖ + ‖p.2.2 ξ‖) 2 tag :=
    (((Lp.memLp p.1).norm.add (Lp.memLp p.2.1).norm).add (Lp.memLp p.2.2).norm)
  have hm : MemLp (fun ξ => freqWeight ξ • v ξ) 2 tag := by
    apply hs.of_le_mul (freqWeight_smooth.continuous.aestronglyMeasurable.smul hv)
    filter_upwards [hslots] with ξ hξ
    change ‖freqWeight ξ • v ξ‖ ≤ Q * ‖‖p.1 ξ‖ + ‖p.2.1 ξ‖ + ‖p.2.2 ξ‖‖
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hmem : ξ ∈ S
    · have hnorm : ‖ξ‖ ≤ n := by
        exact (show ‖ξ‖ < (n : ℝ) by simpa [S, Metric.mem_ball, dist_zero_right] using hmem).le
      have hw : freqWeight ξ ≤ 1 + 2 * (n : ℝ) := by
        linarith [freqWeight_le ξ, Complex.abs_re_le_norm ξ, Complex.abs_im_le_norm ξ]
      rw [norm_smul, Real.norm_of_nonneg (freqWeight_pos ξ).le]
      have hd := domainNorm_le_slots ξ (v ξ) n hnorm
      rw [← hξ.1, ← hξ.2.1, ← hξ.2.2] at hd
      exact (mul_le_mul_of_nonneg_right hw (norm_nonneg (v ξ))).trans
        ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by dsimp [Q]; ring))
    · have hz : v ξ = 0 := by simp [v, hmem]
      rw [hz, smul_zero, norm_zero]
      positivity
  exact ⟨hm.toLp _, normalizedTriple_of_slots_memLp p v hm hslots⟩


private def closedFourierCore : Submodule ℝ T2FourierTriples :=
  (Submodule.map packedFourier (CoupledCore.xyGraph.prod CoupledCore.xyGraph)).topologicalClosure

private theorem closedFourierCore_set :
    (closedFourierCore : Set T2FourierTriples) = closure t2FourierCoreTriples := by
  rw [closedFourierCore, Submodule.topologicalClosure_coe, Submodule.map_coe]
  rfl

private theorem transformedTensor_mem_closedCore (φ : ℂ → ℝ) (g : Conf → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hg : g ∈ CoupledCore.residualD0)
    (imaginary : Bool) :
    t2TransformedCoreTensor φ g hφ hc hg imaginary ∈ closedFourierCore := by
  change _ ∈ (closedFourierCore : Set T2FourierTriples)
  rw [closedFourierCore_set]
  apply subset_closure
  let q := CoupledCore.xyGraphMap
    ⟨fun p : TaggedCore.Lab => φ p.1 * g p.2, CoupledCore.tensor_mem_xyD0 hφ hc hg⟩
  have hq : q ∈ CoupledCore.xyGraph := ⟨_, rfl⟩
  cases imaginary
  · exact ⟨(q, 0), ⟨hq, CoupledCore.xyGraph.zero_mem⟩, rfl⟩
  · exact ⟨(0, q), ⟨CoupledCore.xyGraph.zero_mem, hq⟩, rfl⟩

private theorem weightSchwartz_add (a b : SchwartzMap ℂ ℂ) :
    weightSchwartz (a + b) = weightSchwartz a + weightSchwartz b := by
  apply Lp.ext
  filter_upwards [weightSchwartz_ae (a + b), weightSchwartz_ae a, weightSchwartz_ae b,
    Lp.coeFn_add (weightSchwartz a) (weightSchwartz b)] with x h h₁ h₂ ha
  rw [h, ha, Pi.add_apply, h₁, h₂, add_apply, smul_add]

private theorem compact_postcomp_tag {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : CompactTagSchwartz) (L : ℂ →L[ℝ] F) :
    HasCompactSupport (⇑(a.val.postcompCLM L)) := by
  apply a.property.mono'
  intro x hx
  apply subset_tsupport (⇑a.val)
  change a.val x ≠ 0
  intro he
  exact hx (by simp [SchwartzMap.postcompCLM_apply, he])

private theorem compact_tag_re_im (a : CompactTagSchwartz) :
    let ar := a.val.postcompCLM Complex.reCLM
    let ai := a.val.postcompCLM Complex.imCLM
    complexTagFactor (⇑ar) (ar.smooth ⊤) (compact_postcomp_tag a Complex.reCLM) false +
      complexTagFactor (⇑ai) (ai.smooth ⊤) (compact_postcomp_tag a Complex.imCLM) true =
        a.val := by
  dsimp only
  ext x
  rw [add_apply, complexTagFactor_apply, complexTagFactor_apply]
  simp only [tensorMode, Bool.false_eq_true, ite_false, one_mul, ite_true,
    SchwartzMap.postcompCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  rw [mul_comm Complex.I, Complex.re_add_im]

private theorem normalized_realTensor_mem_closedCore (φ : ℂ → ℝ) (g : Conf → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hg : g ∈ CoupledCore.residualD0)
    (imaginary : Bool) :
    normalizedTriple (domainTensorCLM (residualDomain g hg)
      (weightSchwartz (𝓕 (complexTagFactor φ hφ hc imaginary)))) ∈ closedFourierCore :=
  (normalizedCoreTensor_eq φ g hφ hc hg imaginary).symm ▸
    transformedTensor_mem_closedCore φ g hφ hc hg imaginary

private theorem complexCompactTensor_mem_closedCore (g : Conf → ℝ)
    (hg : g ∈ CoupledCore.residualD0) (a : CompactTagSchwartz) :
    normalizedTriple (domainTensorCLM (residualDomain g hg) (weightedCoreTag a))
      ∈ closedFourierCore := by
  let ar := a.val.postcompCLM Complex.reCLM
  let ai := a.val.postcompCLM Complex.imCLM
  let hr := compact_postcomp_tag a Complex.reCLM
  let hi := compact_postcomp_tag a Complex.imCLM
  let r := complexTagFactor (⇑ar) (ar.smooth ⊤) hr false
  let i := complexTagFactor (⇑ai) (ai.smooth ⊤) hi true
  have he : r + i = a.val := compact_tag_re_im a
  have hf : 𝓕 (r + i) = 𝓕 r + 𝓕 i := (SchwartzMap.fourierTransformCLM ℂ).map_add _ _
  have hval : weightedCoreTag a = weightSchwartz (𝓕 r) + weightSchwartz (𝓕 i) := by
    change weightSchwartz (𝓕 a.val) = _
    rw [← he, hf, weightSchwartz_add]
  rw [hval, map_add, map_add]
  exact closedFourierCore.add_mem
    (normalized_realTensor_mem_closedCore (⇑ar) g (ar.smooth ⊤) hr hg false)
    (normalized_realTensor_mem_closedCore (⇑ai) g (ai.smooth ⊤) hi hg true)

private theorem residualDomain_dense :
    DenseRange (fun g : CoupledCore.residualD0 => residualDomain g.1 g.2) := by
  apply RelativeForm.denseRange_coreEmbed.mono
  rintro _ ⟨x, rfl⟩
  have hx : x.val ∈ Ginibre.Static.coreGraph ν νs Ginibre.Core.kinD Ginibre.Core.Csector :=
    x.property
  obtain ⟨_, ⟨g, hg, rfl⟩, hf, hb, hz⟩ := hx
  have h := Ginibre.Core.kinD_trial_ae_eq g
  have hv : (⇑x.val.1) =ᵐ[ν] g := hf
  have hk : (⇑x.val.2.1) =ᵐ[ν] GinInst.kin.D g := Filter.EventuallyEq.trans hb h.2.1
  have hl : (⇑x.val.2.2) =ᵐ[νs] GinInst.kin.grad g := Filter.EventuallyEq.trans hz h.2.2
  have hy : g ∈ CoupledCore.residualD0 :=
    ⟨hg, (Lp.memLp x.val.1).ae_eq hv, (Lp.memLp x.val.2.1).ae_eq hk,
      (Lp.memLp x.val.2.2).ae_eq hl⟩
  refine ⟨⟨g, hy⟩, Subtype.ext (unweight.injective ?_)⟩
  change RelativeForm.tripleCLM (residualDomain g hy) = RelativeForm.tripleCLM (RelativeForm.coreEmbed x)
  rw [RelativeForm.triple_coreEmbed]
  have hraw := residualDomain_ae g hy
  exact Prod.ext (Lp.ext (Filter.EventuallyEq.trans hraw.1 (Filter.EventuallyEq.symm hv)))
    (Prod.ext (Lp.ext (Filter.EventuallyEq.trans hraw.2.1 (Filter.EventuallyEq.symm hk)))
      (Lp.ext (Filter.EventuallyEq.trans hraw.2.2 (Filter.EventuallyEq.symm hl))))

private theorem domainTensor_mem_closedCore (v : D) (f : Lp ℂ 2 tag) :
    normalizedTriple (domainTensorCLM v f) ∈ closedFourierCore := by
  have hc : IsClosed (closedFourierCore : Set T2FourierTriples) :=
    Submodule.isClosed_topologicalClosure _
  have hraw (g : CoupledCore.residualD0) :
      normalizedTriple (domainTensorCLM (residualDomain g.1 g.2) f) ∈ closedFourierCore := by
    have hcont := normalizedTriple.continuous.comp (domainTensorCLM (residualDomain g.1 g.2)).continuous
    have hset : IsClosed ((normalizedTriple ∘ domainTensorCLM (residualDomain g.1 g.2)) ⁻¹'
        (closedFourierCore : Set T2FourierTriples)) := hc.preimage hcont
    have hsub : range weightedCoreTag ⊆ (normalizedTriple ∘ domainTensorCLM (residualDomain g.1 g.2)) ⁻¹'
        (closedFourierCore : Set T2FourierTriples) := by
      rintro _ ⟨a, rfl⟩
      exact complexCompactTensor_mem_closedCore g.1 g.2 a
    exact closure_minimal hsub hset (t2WeightCoreTag_dense f)
  have hset : IsClosed ((fun v : D => normalizedTriple (domainTensorCLM v f)) ⁻¹'
      (closedFourierCore : Set T2FourierTriples)) :=
    hc.preimage (normalizedTriple.continuous.comp (continuous_domainTensor_factor f))
  have hsub : range (fun g : CoupledCore.residualD0 => residualDomain g.1 g.2) ⊆
      ((fun v : D => normalizedTriple (domainTensorCLM v f)) ⁻¹'
        (closedFourierCore : Set T2FourierTriples)) := by
    rintro _ ⟨a, rfl⟩
    exact hraw a
  exact closure_minimal hsub hset (residualDomain_dense v)

/-- The full normalized Bochner space maps into the closed Fourier image of
the actual coupled core. -/
theorem t2NormalizedFourierRange_core :
    range normalizedTriple ⊆ closure t2FourierCoreTriples := by
  rintro _ ⟨u, rfl⟩
  rw [← closedFourierCore_set]
  have hclosed : IsClosed (normalizedTriple ⁻¹' (closedFourierCore : Set T2FourierTriples)) :=
    (Submodule.isClosed_topologicalClosure
      (Submodule.map packedFourier (CoupledCore.xyGraph.prod CoupledCore.xyGraph))).preimage
        normalizedTriple.continuous
  refine Lp.induction ENNReal.ofNat_ne_top (fun u => normalizedTriple u ∈ closedFourierCore)
    ?_ ?_ hclosed u
  · intro b s hs hfin
    rw [Lp.simpleFunc.coe_indicatorConst]
    let a : Lp ℂ 2 tag := indicatorConstLp 2 hs hfin.ne 1
    let c : Lp ℂ 2 tag := indicatorConstLp 2 hs hfin.ne Complex.I
    let x := domainTensorCLM b.ofLp.1 a
    let y := domainTensorCLM b.ofLp.2 c
    have he : indicatorConstLp 2 hs hfin.ne b = x + y := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := tag) (hs := hs) (hμs := hfin.ne) (c := b),
        indicatorConstLp_coeFn (p := 2) (μ := tag) (hs := hs) (hμs := hfin.ne) (c := (1 : ℂ)),
        indicatorConstLp_coeFn (p := 2) (μ := tag) (hs := hs) (hμs := hfin.ne) (c := Complex.I),
        domainTensorCLM_ae b.ofLp.1 a, domainTensorCLM_ae b.ofLp.2 c, Lp.coeFn_add x y]
        with ξ h₁ h₂ h₃ hx hy hxy
      change a ξ = _ at h₂
      change c ξ = _ at h₃
      change x ξ = _ at hx
      change y ξ = _ at hy
      rw [h₁, hxy, Pi.add_apply, hx, hy, h₂, h₃]
      by_cases hξ : ξ ∈ s
      · simp only [indicator_of_mem hξ]
        apply (WithLp.prodContinuousLinearEquiv 2 ℝ D D).injective
        change b.ofLp = ((1 : ℂ).re • b.ofLp.1 + Complex.I.re • b.ofLp.2,
          (1 : ℂ).im • b.ofLp.1 + Complex.I.im • b.ofLp.2)
        simp
        rfl
      · simp only [indicator_of_notMem hξ, ← domainScalarCLM_apply, map_zero, add_zero]
    rw [he, map_add]
    exact closedFourierCore.add_mem (domainTensor_mem_closedCore _ _) (domainTensor_mem_closedCore _ _)
  · intro f g _ _ _ hf hg
    rw [map_add]
    exact closedFourierCore.add_mem hf hg

theorem t2FourierLocalApproximation : T2FourierLocalApproximationOpen :=
  fun p hp hb => t2NormalizedFourierRange_core (t2BoundedFourierRange_lift p hp hb)

theorem t2PartialFourierGraph : F1PartialFourierGraphOpen :=
  t2FourierGraph_iff_local.mpr t2FourierLocalApproximation

theorem t2FourierCoreComparison : T2FourierCoreComparisonOpen :=
  t2FourierGraph_iff_coreComparison.mp t2PartialFourierGraph

/-- F1 for the concrete partial Fourier transforms on the three coupled slots. -/
theorem t2PartialFourierClosure : F1PartialFourierClosure fourierData :=
  t2FourierClosure_iff_local.mpr t2FourierLocalApproximation

end Ginibre.Fluct.T2
