import Ginibre.Fluct.PalmGapLimit
import Ginibre.Fluct.PalmP2

/-! Finite Palm projection and variance identities for the intrinsic gap. -/

noncomputable section

namespace Ginibre.Fluct.Palm

open Filter MeasureTheory Set
open scoped ENNReal Topology ComplexConjugate

open Ginibre.Dyn.FiniteOrbit (orbitalMatrix shiftedFiniteLaw)
open Ginibre.ConfSpace (Conf ofTuple)

private theorem lpComplex_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (v : Lp ℂ 2 μ) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  have he (x : α) : inner ℂ (v x) (v x) = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  simp_rw [he, integral_complex_ofReal, RCLike.re_eq_complex_re, Complex.ofReal_re]

/-- The square root of the Gaussian Radon–Nikodym density relative to area. -/
def palmGaussianHalfWeight {N : ℕ} (x : Fin N → ℂ) : ℝ :=
  Real.exp (-(∑ i, ‖x i‖ ^ 2) / 2)

private theorem halfWeight_pos {N : ℕ} (x : Fin N → ℂ) :
    0 < palmGaussianHalfWeight x := Real.exp_pos _

private theorem halfWeight_sq {N : ℕ} (x : Fin N → ℂ) :
    palmGaussianHalfWeight x ^ 2 = Real.exp (-∑ i, ‖x i‖ ^ 2) := by
  rw [palmGaussianHalfWeight, pow_two, ← Real.exp_add]
  congr 1
  ring

private theorem continuous_halfWeight (N : ℕ) :
    Continuous (palmGaussianHalfWeight (N := N)) := by
  unfold palmGaussianHalfWeight
  fun_prop

private theorem measurable_halfWeightDensity (N : ℕ) :
    Measurable (fun x : Fin N → ℂ => ENNReal.ofReal (palmGaussianHalfWeight x ^ 2)) :=
  ((continuous_halfWeight N).measurable.pow_const 2).ennreal_ofReal

private theorem gaussianReference_eq_halfWeight (N : ℕ) :
    palmGaussianReference N =
      volume.withDensity (fun x => ENNReal.ofReal (palmGaussianHalfWeight x ^ 2)) := by
  simp only [palmGaussianReference, halfWeight_sq]

private theorem ae_gaussianReference_iff {N : ℕ} {p : (Fin N → ℂ) → Prop} :
    (∀ᵐ x ∂palmGaussianReference N, p x) ↔ ∀ᵐ x : Fin N → ℂ ∂volume, p x := by
  rw [gaussianReference_eq_halfWeight, ae_withDensity_iff (measurable_halfWeightDensity N)]
  exact eventually_congr (Eventually.of_forall fun x => imp_iff_right
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (halfWeight_pos x))).ne')

private theorem memLp_gaussian_iff_area {N : ℕ} {f : (Fin N → ℂ) → ℂ}
    (hf : AEStronglyMeasurable f (volume : Measure (Fin N → ℂ))) :
    MemLp f 2 (palmGaussianReference N) ↔
      MemLp (fun x => (palmGaussianHalfWeight x : ℂ) * f x) 2 volume := by
  have hm := measurable_halfWeightDensity N
  have hfg : AEStronglyMeasurable f (palmGaussianReference N) :=
    hf.mono_ac (gaussianReference_eq_halfWeight N ▸ withDensity_absolutelyContinuous _ _)
  have hfa : AEStronglyMeasurable (fun x => (palmGaussianHalfWeight x : ℂ) * f x)
      (volume : Measure (Fin N → ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_halfWeight N)).aestronglyMeasurable.mul hf
  rw [memLp_two_iff_integrable_sq_norm hfg, memLp_two_iff_integrable_sq_norm hfa,
    gaussianReference_eq_halfWeight, integrable_withDensity_iff_integrable_smul' hm (by simp)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (halfWeight_pos _).le, mul_pow]

private def halfWeightToArea {N : ℕ} (v : Lp ℂ 2 (palmGaussianReference N)) :
    Lp ℂ 2 (volume : Measure (Fin N → ℂ)) :=
  ((memLp_gaussian_iff_area (Lp.stronglyMeasurable v).aestronglyMeasurable).mp (Lp.memLp v)).toLp _

private theorem halfWeightToArea_ae {N : ℕ} (v : Lp ℂ 2 (palmGaussianReference N)) :
    ∀ᵐ x : Fin N → ℂ ∂volume, halfWeightToArea v x = (palmGaussianHalfWeight x : ℂ) * v x :=
  MemLp.coeFn_toLp _

private theorem halfWeightToArea_norm {N : ℕ} (v : Lp ℂ 2 (palmGaussianReference N)) :
    ‖halfWeightToArea v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [lpComplex_norm_sq, lpComplex_norm_sq]
  let F : (Fin N → ℂ) → ℝ := fun x => ‖v x‖ ^ 2
  change _ = ∫ x, F x ∂palmGaussianReference N
  rw [gaussianReference_eq_halfWeight,
    integral_withDensity_eq_integral_toReal_smul (measurable_halfWeightDensity N) (by simp)]
  apply integral_congr_ae
  filter_upwards [halfWeightToArea_ae v] with x hx
  rw [hx, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (halfWeight_pos _).le,
    ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

/-- Multiplication by the square root of the Gaussian density gives a complex
linear isometric equivalence between the product Gaussian and area realizations.
The inverse divides by the same strictly positive weight. -/
def palmGaussianToArea (N : ℕ) : Lp ℂ 2 (palmGaussianReference N) ≃ₗᵢ[ℂ]
    Lp ℂ 2 (volume : Measure (Fin N → ℂ)) := by
  let T : Lp ℂ 2 (palmGaussianReference N) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin N → ℂ)) :=
    { toFun := halfWeightToArea
      map_add' := by
        intro u v
        apply Lp.ext
        have huv := ae_gaussianReference_iff.mp (Lp.coeFn_add u v)
        filter_upwards [halfWeightToArea_ae (u + v), halfWeightToArea_ae u, halfWeightToArea_ae v,
          Lp.coeFn_add (halfWeightToArea u) (halfWeightToArea v), huv] with x h₁ h₂ h₃ h₄ h₅
        simp only [h₁, h₂, h₃, h₄, h₅, Pi.add_apply, mul_add]
      map_smul' := by
        intro a u
        apply Lp.ext
        have hu := ae_gaussianReference_iff.mp (Lp.coeFn_smul a u)
        filter_upwards [halfWeightToArea_ae (a • u), halfWeightToArea_ae u,
          Lp.coeFn_smul a (halfWeightToArea u), hu] with x h₁ h₂ h₃ h₄
        simp only [h₁, h₂, h₃, h₄, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
      norm_map' := halfWeightToArea_norm }
  refine LinearIsometryEquiv.ofSurjective T ?_
  intro w
  let f : (Fin N → ℂ) → ℂ := fun x => w x / (palmGaussianHalfWeight x : ℂ)
  have hf : AEStronglyMeasurable f (volume : Measure (Fin N → ℂ)) := by
    rw [show f = (fun x => w x * (palmGaussianHalfWeight x : ℂ)⁻¹) from by
      funext x
      exact div_eq_mul_inv ..]
    have hm : Continuous (fun x => (palmGaussianHalfWeight x : ℂ)⁻¹) :=
      (Complex.continuous_ofReal.comp (continuous_halfWeight N)).inv₀
        (fun x => Complex.ofReal_ne_zero.mpr (halfWeight_pos x).ne')
    exact (Lp.stronglyMeasurable w).aestronglyMeasurable.mul hm.aestronglyMeasurable
  have hpoint (x : Fin N → ℂ) : (palmGaussianHalfWeight x : ℂ) * f x = w x := by
    unfold f
    field_simp [Complex.ofReal_ne_zero.mpr (halfWeight_pos x).ne']
  have hmem : MemLp f 2 (palmGaussianReference N) := (memLp_gaussian_iff_area hf).mpr
    (MemLp.ae_eq (Eventually.of_forall fun x => (hpoint x).symm) (Lp.memLp w))
  refine ⟨hmem.toLp f, Lp.ext ?_⟩
  have hv := ae_gaussianReference_iff.mp (MemLp.coeFn_toLp hmem)
  filter_upwards [halfWeightToArea_ae (hmem.toLp f), hv] with x hx hfx
  change halfWeightToArea (hmem.toLp f) x = w x
  rw [hx, hfx, hpoint]

/-- The area realization is represented pointwise a.e. by multiplication by the
square root of the density. -/
theorem palmGaussianToArea_ae {N : ℕ} (v : Lp ℂ 2 (palmGaussianReference N)) :
    ∀ᵐ x : Fin N → ℂ ∂volume,
      palmGaussianToArea N v x = (palmGaussianHalfWeight x : ℂ) * v x := by
  exact halfWeightToArea_ae v

open private det_area_eq_gaussian_mul from Ginibre.Fluct.PalmGapResidual

/-- The normalized finite Palm ground waves use the same normalization under
the Gaussian-to-area change of carrier. -/
theorem palmGroundArea_eq_halfWeight (N : ℕ) (x : Fin N → ℂ) :
    palmGroundArea N x = (palmGaussianHalfWeight x : ℂ) * palmHolomorphicGround N x := by
  unfold palmGroundArea palmHolomorphicGround
  rw [det_area_eq_gaussian_mul, mul_div_assoc]
  congr 2
  rw [← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2
  simp_rw [neg_div]
  rw [Finset.sum_neg_distrib, Finset.sum_div]

/-- A Gaussian centered ground test becomes the area centered ground test a.e. -/
theorem palmGaussianToArea_groundTest {N : ℕ} {f : (Fin N → ℂ) → ℝ} {c : ℝ}
    {u : Lp ℂ 2 (palmGaussianReference N)}
    (hu : (u : (Fin N → ℂ) → ℂ) =ᵐ[palmGaussianReference N] palmGaussianGroundTest f c) :
    (palmGaussianToArea N u : (Fin N → ℂ) → ℂ) =ᵐ[volume]
      (fun x => ((f x - c : ℝ) : ℂ) * palmGroundArea N x) := by
  filter_upwards [palmGaussianToArea_ae u, ae_gaussianReference_iff.mp hu] with x hx h
  rw [hx, h, palmGroundArea_eq_halfWeight, palmGaussianGroundTest]
  ring

/-- Squared norm of a centered area wave is the centered square expectation
under the labelled finite Palm probability. -/
theorem palmAreaWave_norm_sq {N : ℕ} {f : (Fin N → ℂ) → ℝ} {c : ℝ}
    {u : Lp ℂ 2 (volume : Measure (Fin N → ℂ))}
    (hu : (u : (Fin N → ℂ) → ℂ) =ᵐ[volume] (fun x => ((f x - c : ℝ) : ℂ) * palmGroundArea N x)) :
    ‖u‖ ^ 2 = ∫ x, (f x - c) ^ 2 ∂shiftedFiniteLaw 1 N := by
  rw [lpComplex_norm_sq, integral_shiftedFiniteLaw_eq_groundArea]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [hx, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]

/-- Squared norm of a Gaussian ground test with the same finite-law centering. -/
theorem palmGaussianWave_norm_sq {N : ℕ} {f : (Fin N → ℂ) → ℝ} {c : ℝ}
    {u : Lp ℂ 2 (palmGaussianReference N)}
    (hu : (u : (Fin N → ℂ) → ℂ) =ᵐ[palmGaussianReference N] palmGaussianGroundTest f c) :
    ‖u‖ ^ 2 = ∫ x, (f x - c) ^ 2 ∂shiftedFiniteLaw 1 N := by
  rw [← (palmGaussianToArea N).norm_map u]
  exact palmAreaWave_norm_sq (palmGaussianToArea_groundTest hu)


/-! ## Finite low holes in the probability carrier -/

open GinibrePalmRot (rotIso)
open Ginibre.Finite (phi)
open private palmLowHoleDet_rot from Ginibre.Fluct.PalmGap
open private continuous_palmGroundArea from Ginibre.Fluct.PalmGapLimit

private def tupleRotation {N : ℕ} (a : Circle) (x : Fin N → ℂ) : Fin N → ℂ :=
  fun i => rotIso a (x i)

private theorem tupleRotation_area {N : ℕ} (a : Circle) :
    MeasurePreserving (tupleRotation (N := N) a) volume volume :=
  volume_preserving_pi (fun _ => (rotation a).measurePreserving)

private theorem palmGroundArea_norm_rotation {N : ℕ} (a : Circle) (x : Fin N → ℂ) :
    ‖palmGroundArea N (tupleRotation a x)‖ = ‖palmGroundArea N x‖ := by
  simp only [palmGroundArea, ← palmLowHoleDet_ground]
  change ‖palmLowHoleDet 0 (fun i => rotIso a (x i)) / _‖ = _
  rw [palmLowHoleDet_rot]
  simp [norm_pow]

/-- Simultaneous rotation of the labelled particles preserves the finite Palm law. -/
theorem measurePreserving_palmFinite_rotation (N : ℕ) (a : Circle) :
    MeasurePreserving (tupleRotation (N := N) a) (shiftedFiniteLaw 1 N) (shiftedFiniteLaw 1 N) := by
  let R := tupleRotation (N := N) a
  let w : (Fin N → ℂ) → ℝ≥0∞ := fun x => ENNReal.ofReal (‖palmGroundArea N x‖ ^ 2)
  have hR : MeasurePreserving R volume volume := tupleRotation_area a
  refine ⟨hR.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hR.measurable hA, shiftedFiniteLaw_eq_palmGroundArea,
    withDensity_apply _ (hR.measurable hA), withDensity_apply _ hA,
    ← lintegral_indicator (hR.measurable hA), ← lintegral_indicator hA]
  change ∫⁻ x, (R ⁻¹' A).indicator w x = ∫⁻ x, A.indicator w x
  have hw : Measurable w :=
    ((continuous_palmGroundArea N).norm.measurable.pow_const 2).ennreal_ofReal
  rw [← hR.lintegral_comp (hw.indicator hA)]
  apply lintegral_congr
  intro x
  by_cases hx : R x ∈ A
  · rw [Set.indicator_of_mem (show x ∈ R ⁻¹' A from hx), Set.indicator_of_mem hx]
    change ENNReal.ofReal (‖palmGroundArea N x‖ ^ 2) =
      ENNReal.ofReal (‖palmGroundArea N (tupleRotation a x)‖ ^ 2)
    rw [palmGroundArea_norm_rotation]
  · rw [Set.indicator_of_notMem (show x ∉ R ⁻¹' A from hx), Set.indicator_of_notMem hx]

/-- The finite Palm holomorphic low-hole wave divided by the ground wave.
The quotient is assigned its ordinary Lean value at a zero of the determinant. -/
def palmLowHoleRatio {N : ℕ} (m : Fin (N + 1)) (x : Fin N → ℂ) : ℂ :=
  palmLowHoleDet m x / palmLowHoleDet 0 x

private theorem continuous_lowHoleDet {N : ℕ} (m : Fin (N + 1)) : Continuous (palmLowHoleDet m) := by
  unfold palmLowHoleDet
  apply Continuous.matrix_det
  refine continuous_matrix fun i j => ?_
  have h : Continuous (phi (m.succAbove j).val) := by unfold phi; fun_prop
  exact h.comp (continuous_apply i)

private theorem measurable_lowHoleRatio {N : ℕ} (m : Fin (N + 1)) :
    Measurable (palmLowHoleRatio m) :=
  (continuous_lowHoleDet m).measurable.div (continuous_lowHoleDet 0).measurable

private theorem ae_lowHoleDet_ground_ne_zero (N : ℕ) :
    ∀ᵐ x : Fin N → ℂ ∂volume, palmLowHoleDet 0 x ≠ 0 := by
  filter_upwards [palmGroundArea_ae_ne_zero N] with x hx
  intro h
  rw [palmLowHoleDet_ground] at h
  exact hx (by simp [palmGroundArea, h])

private theorem ground_weight (N : ℕ) (x : Fin N → ℂ) :
    ‖palmGroundArea N x‖ ^ 2 = (N.factorial : ℝ)⁻¹ * ‖palmLowHoleDet 0 x‖ ^ 2 := by
  rw [palmLowHoleDet_ground, palmGroundArea, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Exact low-hole pairing in the finite Palm probability. -/
theorem integral_palmLowHoleRatio_pair {N : ℕ} (m l : Fin (N + 1)) :
    (∫ x, palmLowHoleRatio m x * conj (palmLowHoleRatio l x) ∂shiftedFiniteLaw 1 N) =
      if m = l then 1 else 0 := by
  classical
  let F : (Fin N → ℂ) → ℂ := fun x => palmLowHoleRatio m x * conj (palmLowHoleRatio l x)
  have hm : Measurable (fun x : Fin N → ℂ => ENNReal.ofReal (‖palmGroundArea N x‖ ^ 2)) :=
    ((continuous_palmGroundArea N).norm.measurable.pow_const 2).ennreal_ofReal
  change (∫ x, F x ∂shiftedFiniteLaw 1 N) = _
  rw [shiftedFiniteLaw_eq_palmGroundArea, integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  have he : (fun x : Fin N → ℂ => (ENNReal.ofReal (‖palmGroundArea N x‖ ^ 2)).toReal • F x)
      =ᵐ[volume] (fun x => (N.factorial : ℂ)⁻¹ * (palmLowHoleDet m x * star (palmLowHoleDet l x))) := by
    filter_upwards [ae_lowHoleDet_ground_ne_zero N] with x hx
    rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, ground_weight,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [F, palmLowHoleRatio, map_div₀, Complex.star_def]
    field_simp [hx, (map_ne_zero (starRingEnd ℂ)).2 hx]
  rw [integral_congr_ae he, integral_const_mul, integral_palmLowHoleDet_pair]
  have hN : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  by_cases h : m = l <;> simp [h, hN]

private theorem memLp_lowHoleRatio {N : ℕ} (m : Fin (N + 1)) :
    MemLp (palmLowHoleRatio m) 2 (shiftedFiniteLaw 1 N) := by
  have hm : Measurable (fun x : Fin N → ℂ => ENNReal.ofReal (‖palmGroundArea N x‖ ^ 2)) :=
    ((continuous_palmGroundArea N).norm.measurable.pow_const 2).ennreal_ofReal
  rw [memLp_two_iff_integrable_sq_norm (measurable_lowHoleRatio m).aestronglyMeasurable,
    shiftedFiniteLaw_eq_palmGroundArea, integrable_withDensity_iff_integrable_smul' hm (by simp)]
  have h := ((integrable_palmLowHoleDet_pair m m).norm).const_mul ((N.factorial : ℝ)⁻¹)
  refine h.congr ?_
  filter_upwards [ae_lowHoleDet_ground_ne_zero N] with x hx
  change (N.factorial : ℝ)⁻¹ * ‖palmLowHoleDet m x * star (palmLowHoleDet m x)‖ =
      (ENNReal.ofReal (‖palmGroundArea N x‖ ^ 2)).toReal • ‖palmLowHoleRatio m x‖ ^ 2
  rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, ground_weight, palmLowHoleRatio,
    norm_mul, norm_star, norm_div, div_pow, pow_two ‖palmLowHoleDet m x‖]
  field_simp [norm_ne_zero_iff.mpr hx]

/-- Low holes are unit vectors in the labelled finite Palm probability. -/
def palmLowHoleRatioLp {N : ℕ} (m : Fin (N + 1)) : Lp ℂ 2 (shiftedFiniteLaw 1 N) :=
  (memLp_lowHoleRatio m).toLp _

private theorem palmLowHoleRatioLp_ae {N : ℕ} (m : Fin (N + 1)) :
    (palmLowHoleRatioLp m : (Fin N → ℂ) → ℂ) =ᵐ[shiftedFiniteLaw 1 N] palmLowHoleRatio m :=
  MemLp.coeFn_toLp _

theorem palmLowHoleRatio_orthonormal (N : ℕ) :
    Orthonormal ℂ (palmLowHoleRatioLp (N := N)) := by
  classical
  rw [orthonormal_iff_ite]
  intro m l
  rw [L2.inner_def]
  simp only [eq_comm (a := m)]
  rw [← integral_palmLowHoleRatio_pair l m]
  apply integral_congr_ae
  filter_upwards [palmLowHoleRatioLp_ae m, palmLowHoleRatioLp_ae l] with x hm hl
  rw [hm, hl]
  rfl


/-- Rotation pullback in the labelled finite Palm probability. -/
def palmFiniteRotate (N : ℕ) (a : Circle) :
    Lp ℂ 2 (shiftedFiniteLaw 1 N) →ₗᵢ[ℂ] Lp ℂ 2 (shiftedFiniteLaw 1 N) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_palmFinite_rotation N a)

private theorem star_pow_circle (a : Circle) (k : ℤ) :
    star ((a : ℂ) ^ k) = (a : ℂ) ^ (-k) := by
  change (starRingEnd ℂ) ((a : ℂ) ^ k) = _
  rw [map_zpow₀]
  change conj (a : ℂ) ^ k = _
  rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow, zpow_neg]

theorem palmFiniteRotate_lowHole {N : ℕ} (a : Circle) (m : Fin (N + 1)) :
    palmFiniteRotate N a (palmLowHoleRatioLp m) =
      ((a : ℂ) ^ (-(m.val : ℤ))) • palmLowHoleRatioLp m := by
  let h := measurePreserving_palmFinite_rotation N a
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (palmLowHoleRatioLp m) h,
    h.quasiMeasurePreserving.ae_eq_comp (palmLowHoleRatioLp_ae m),
    Lp.coeFn_smul ((a : ℂ) ^ (-(m.val : ℤ))) (palmLowHoleRatioLp m),
    palmLowHoleRatioLp_ae m] with x hx hrot hs hm
  change _ = _ at hrot
  exact hx.trans (hrot.trans (by
    rw [hs]
    change palmLowHoleRatio m (tupleRotation a x) = _ * palmLowHoleRatioLp m x
    rw [hm]
    exact palmLowHole_ratio_rotation m a x))

theorem palmFiniteRotate_star_lowHole {N : ℕ} (a : Circle) (m : Fin (N + 1)) :
    palmFiniteRotate N a (star (palmLowHoleRatioLp m)) =
      ((a : ℂ) ^ (m.val : ℤ)) • star (palmLowHoleRatioLp m) := by
  let h := measurePreserving_palmFinite_rotation N a
  let v : Lp ℂ 2 (shiftedFiniteLaw 1 N) := palmLowHoleRatioLp m
  have hrot := Lp.coeFn_compMeasurePreserving v h
  have h₀ := Lp.coeFn_smul ((a : ℂ) ^ (-(m.val : ℤ))) v
  have he : ∀ᵐ x ∂shiftedFiniteLaw 1 N,
      v (tupleRotation a x) = ((a : ℂ) ^ (-(m.val : ℤ))) * v x := by
    filter_upwards [hrot, h₀] with x hx hs
    have hv := congrArg (fun w : Lp ℂ 2 (shiftedFiniteLaw 1 N) => w x)
      (palmFiniteRotate_lowHole a m)
    exact hx.symm.trans (hv.trans hs)
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (star v) h,
    h.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star v), Lp.coeFn_star v, he,
    Lp.coeFn_smul ((a : ℂ) ^ (m.val : ℤ)) (star v)] with x hx hrot hstar hxe hs
  change (Lp.compMeasurePreserving (tupleRotation a) h (star v)) x = _
  rw [hx, hs]
  change (star v) (tupleRotation a x) = _ * (star v) x
  change (star v) (tupleRotation a x) = star (v (tupleRotation a x)) at hrot
  rw [hrot, hxe, star_mul, star_pow_circle, neg_neg]
  change star (v x) * _ = _ * (star v) x
  rw [show (star v) x = star (v x) from hstar, mul_comm]

private theorem circle_zpow_distinguishes {j k : ℤ} (h : j ≠ k) :
    ∃ a : Circle, (a : ℂ) ^ j ≠ (a : ℂ) ^ k := by
  let d : ℤ := j - k
  have hd : d ≠ 0 := sub_ne_zero.mpr h
  have hc : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  let a := Circle.exp (Real.pi / (d : ℝ))
  have he : (a : ℂ) ^ d = -1 := by
    rw [Circle.coe_exp, ← Complex.exp_int_mul]
    rw [show (d : ℂ) * (↑(Real.pi / (d : ℝ)) * Complex.I) =
        (Real.pi : ℂ) * Complex.I by push_cast; field_simp, Complex.exp_pi_mul_I]
  refine ⟨a, fun heq => ?_⟩
  rw [show d = j - k from rfl, zpow_sub₀ (Circle.coe_ne_zero a), heq,
    div_self (zpow_ne_zero _ (Circle.coe_ne_zero a))] at he
  norm_num at he

private theorem inner_zero_of_palmFiniteRotate_eigen {N : ℕ}
    {v w : Lp ℂ 2 (shiftedFiniteLaw 1 N)} {j k : ℤ} (hjk : j ≠ k)
    (hv : ∀ a : Circle, palmFiniteRotate N a v = (a : ℂ) ^ j • v)
    (hw : ∀ a : Circle, palmFiniteRotate N a w = (a : ℂ) ^ k • w) :
    inner ℂ v w = 0 := by
  obtain ⟨a, ha⟩ := circle_zpow_distinguishes hjk
  have h := (palmFiniteRotate N a).inner_map_map v w
  rw [hv a, hw a, inner_smul_left, inner_smul_right] at h
  change star ((a : ℂ) ^ j) * ((a : ℂ) ^ k * inner ℂ v w) = _ at h
  rw [star_pow_circle, zpow_neg] at h
  have hnon : (a : ℂ) ^ j ≠ 0 := zpow_ne_zero _ (Circle.coe_ne_zero a)
  have he : (a : ℂ) ^ k * inner ℂ v w = (a : ℂ) ^ j * inner ℂ v w := by
    have he := congrArg (fun z : ℂ => (a : ℂ) ^ j * z) h
    simpa only [← mul_assoc, mul_inv_cancel₀ hnon, one_mul] using he
  have hz : ((a : ℂ) ^ k - (a : ℂ) ^ j) * inner ℂ v w = 0 := by
    rw [sub_mul, he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ha.symm)

private theorem inner_star_palmLp {N : ℕ} (v w : Lp ℂ 2 (shiftedFiniteLaw 1 N)) :
    inner ℂ (star v) (star w) = conj (inner ℂ v w) := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star v, Lp.coeFn_star w] with x hx hy
  change (star v) x = star (v x) at hx
  change star w x = star (w x) at hy
  rw [hx, hy]
  change conj (w x) * conj (conj (v x)) = conj (w x * conj (v x))
  rw [map_mul]

/-- Bessel's inequality applied jointly to the negative and positive low holes.
For a real test the two sets of coefficients have the same squared mass. -/
theorem palmLowHole_half_norm_sq {N : ℕ} (w : Lp ℂ 2 (shiftedFiniteLaw 1 N))
    (hw : star w = w) :
    (∑ m : Fin N, ‖inner ℂ (palmLowHoleRatioLp m.succ) w‖ ^ 2) ≤ ‖w‖ ^ 2 / 2 := by
  classical
  let v : Fin N → Lp ℂ 2 (shiftedFiniteLaw 1 N) := fun m => palmLowHoleRatioLp m.succ
  have hv : Orthonormal ℂ v := (palmLowHoleRatio_orthonormal N).comp Fin.succ (Fin.succ_injective N)
  have hvstar : Orthonormal ℂ (fun m => star (v m)) := by
    rw [orthonormal_iff_ite] at hv ⊢
    intro m l
    rw [inner_star_palmLp, hv]
    split <;> simp
  have hz (m l : Fin N) : inner ℂ (v m) (star (v l)) = 0 :=
    inner_zero_of_palmFiniteRotate_eigen (j := -(m.succ.val : ℤ)) (k := (l.succ.val : ℤ))
      (by simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; omega)
      (fun a => palmFiniteRotate_lowHole a m.succ) (fun a => palmFiniteRotate_star_lowHole a l.succ)
  have horth : Orthonormal ℂ (Sum.elim v (fun m => star (v m))) := by
    rw [orthonormal_iff_ite] at hv hvstar ⊢
    intro m l
    cases m <;> cases l
    · simpa using hv _ _
    · simpa using hz _ _
    · simp only [Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ite_false]
      exact inner_eq_zero_symm.mp (hz _ _)
    · simpa using hvstar _ _
  have hb := horth.sum_inner_products_le (s := Finset.univ) w
  rw [Fintype.sum_sum_type] at hb
  simp only [Sum.elim_inl, Sum.elim_inr] at hb
  have hpair (m : Fin N) : ‖inner ℂ (star (v m)) w‖ = ‖inner ℂ (v m) w‖ := by
    conv_lhs => rw [← hw]
    rw [inner_star_palmLp, Complex.norm_conj]
  simp_rw [hpair] at hb
  change (∑ m, _) ≤ _
  linarith only [hb]


open private exists_rotation_separating from Ginibre.Fluct.PalmReflectionDensity

private theorem inner_palmFiniteRotate_of_eigen {N : ℕ}
    {v w : Lp ℂ 2 (shiftedFiniteLaw 1 N)} (a : Circle) (j : ℤ)
    (hv : palmFiniteRotate N a v = (a : ℂ) ^ j • v) :
    inner ℂ v (palmFiniteRotate N a w) = (a : ℂ) ^ j * inner ℂ v w := by
  have h := (palmFiniteRotate N a).inner_map_map v w
  rw [hv, inner_smul_left] at h
  change star ((a : ℂ) ^ j) * inner ℂ v (palmFiniteRotate N a w) = _ at h
  rw [star_pow_circle, zpow_neg] at h
  have he := congrArg (fun z : ℂ => (a : ℂ) ^ j * z) h
  simpa only [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ (Circle.coe_ne_zero a)), one_mul] using he

private theorem inner_lowHole_zero_of_firstHarmonic {N : ℕ}
    {w : Lp ℂ 2 (shiftedFiniteLaw 1 N)}
    (hw : ∀ a : Circle, palmFiniteRotate N a w + palmFiniteRotate N a⁻¹ w =
      ((2 * (a : ℂ).re : ℝ) : ℂ) • w)
    {m : Fin (N + 1)} (hm : m.val ≠ 1) :
    inner ℂ (palmLowHoleRatioLp m) w = 0 := by
  let j : ℤ := -(m.val : ℤ)
  have hj : j.natAbs ≠ 1 := by simpa [j] using hm
  obtain ⟨a, ha⟩ := exists_rotation_separating j hj
  have he := congrArg (inner ℂ (palmLowHoleRatioLp m)) (hw a)
  rw [inner_add_right, inner_smul_right,
    inner_palmFiniteRotate_of_eigen a j (palmFiniteRotate_lowHole a m),
    inner_palmFiniteRotate_of_eigen a⁻¹ j (palmFiniteRotate_lowHole a⁻¹ m),
    Circle.coe_inv, inv_zpow, ← add_mul] at he
  have hc : ((a : ℂ) ^ j)⁻¹ = star ((a : ℂ) ^ j) :=
    ((star_pow_circle a j).trans (zpow_neg (a : ℂ) j)).symm
  rw [hc] at he
  have hne : (a : ℂ) ^ j + star ((a : ℂ) ^ j) ≠ ((2 * (a : ℂ).re : ℝ) : ℂ) := by
    intro eq
    apply ha
    have re := congrArg Complex.re eq
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.ofReal_re] at re
    linarith
  have hzero := sub_eq_zero.mpr he
  rwa [← sub_mul, mul_eq_zero, or_iff_right (sub_ne_zero.mpr hne)] at hzero

/-- A first angular harmonic has exactly the single possible low-hole
coefficient of index 1. The first-harmonic condition is the two-sided rotation
identity in the finite probability carrier. -/
theorem palmLowHole_single_norm_sq {n : ℕ}
    (w : Lp ℂ 2 (shiftedFiniteLaw 1 (n + 1)))
    (hw : ∀ a : Circle, palmFiniteRotate (n + 1) a w + palmFiniteRotate (n + 1) a⁻¹ w =
      ((2 * (a : ℂ).re : ℝ) : ℂ) • w) :
    (∑ m : Fin (n + 2), ‖inner ℂ (palmLowHoleRatioLp m) w‖ ^ 2) =
      ‖inner ℂ (palmLowHoleRatioLp (1 : Fin (n + 2))) w‖ ^ 2 := by
  refine Finset.sum_eq_single 1 (fun m _ hm => ?_) (by simp)
  rw [inner_lowHole_zero_of_firstHarmonic hw (fun h => hm (Fin.ext (by simpa using h))),
    norm_zero, zero_pow (by decide)]

/-- The finite single-hole coefficient is precisely the pairing with the raw
reciprocal sum, with conjugation dictated by the convention for the complex
inner product. -/
theorem palmLowHole_one_inner {n : ℕ} (w : Lp ℂ 2 (shiftedFiniteLaw 1 (n + 1))) :
    inner ℂ w (palmLowHoleRatioLp (1 : Fin (n + 2))) =
      ∫ x, (∑ i : Fin (n + 1), (x i)⁻¹) * conj (w x) ∂shiftedFiniteLaw 1 (n + 1) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have hae : ∀ᵐ x ∂shiftedFiniteLaw 1 (n + 1), palmLowHoleDet 0 x ≠ 0 := by
    rw [shiftedFiniteLaw_eq_palmGroundArea]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_lowHoleDet_ground_ne_zero _)
  filter_upwards [palmLowHoleRatioLp_ae (1 : Fin (n + 2)), hae,
    shiftedFiniteLaw_ae_coordinates_ne_zero (n + 1)] with x hx hne hcoord
  rw [hx]
  change (palmLowHoleDet 1 x / palmLowHoleDet 0 x) * conj (w x) = _
  rw [palmLowHole_one_eq_stat_mul x hcoord, mul_div_cancel_right₀ _ hne]

/-- The ground coefficient of the finite Palm wave is its mean. -/
theorem palmLowHole_ground_inner {N : ℕ} (w : Lp ℂ 2 (shiftedFiniteLaw 1 N)) :
    inner ℂ (palmLowHoleRatioLp (0 : Fin (N + 1))) w = ∫ x, w x ∂shiftedFiniteLaw 1 N := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have hae : ∀ᵐ x ∂shiftedFiniteLaw 1 N, palmLowHoleDet 0 x ≠ 0 := by
    rw [shiftedFiniteLaw_eq_palmGroundArea]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_lowHoleDet_ground_ne_zero _)
  filter_upwards [palmLowHoleRatioLp_ae (0 : Fin (N + 1)), hae] with x hx hne
  rw [hx, palmLowHoleRatio, div_self hne]
  change w x * conj (1 : ℂ) = w x
  simp


/-! ## Orthogonal splitting in the area carrier -/

open private memLp_palmNormalizedSlater from Ginibre.Fluct.PalmGapLimit
open scoped InnerProductSpace

def palmLowOrbitals {N : ℕ} (m : Fin (N + 1)) : Fin N ↪o ℕ :=
  (Fin.succAboveOrderEmb m).trans (Fin.valOrderEmb (N + 1))

private theorem palmLowOrbitals_injective (N : ℕ) : Function.Injective (palmLowOrbitals (N := N)) := by
  intro m l h
  have he : Set.range (Fin.succAboveOrderEmb m) = Set.range (Fin.succAboveOrderEmb l) := by
    ext j
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i, Fin.ext ?_⟩
      exact (DFunLike.congr_fun h i).symm
    · rintro ⟨i, rfl⟩
      refine ⟨i, Fin.ext ?_⟩
      exact DFunLike.congr_fun h i
  rw [Fin.range_succAboveOrderEmb, Fin.range_succAboveOrderEmb] at he
  exact Set.singleton_injective (compl_injective he)

/-- Every increasing list of N orbitals inside 0 through N has a unique omission. -/
theorem exists_palmLowOrbitals {N : ℕ} (k : Fin N ↪o ℕ) (hk : ∀ i, k i ≤ N) :
    ∃ m : Fin (N + 1), k = palmLowOrbitals m := by
  classical
  let e : Fin N ↪o Fin (N + 1) :=
    OrderEmbedding.ofStrictMono (fun i => ⟨k i, by have := hk i; omega⟩)
      (fun i j hij => k.strictMono hij)
  let s : Finset (Fin (N + 1)) := Finset.univ.map e.toEmbedding
  have hs : s.card = N := by simp [s]
  have hc : sᶜ.card = 1 := by rw [Finset.card_compl, hs, Fintype.card_fin]; omega
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hc
  have hr : Set.range e = Set.range (Fin.succAboveOrderEmb m) := by
    rw [Fin.range_succAboveOrderEmb]
    ext j
    have hj : j ∈ s ↔ j ∈ Set.range e := by simp [s, Set.mem_range]
    have hmem := Finset.ext_iff.mp hm j
    simp only [Finset.mem_compl, Finset.mem_singleton] at hmem
    simp [← hj, ← hmem]
  have he := OrderEmbedding.range_inj_of_wellFoundedLT.mp hr
  exact ⟨m, congrArg (fun e : Fin N ↪o Fin (N + 1) => e.trans (Fin.valOrderEmb _)) he⟩

/-- The area-normalized low-hole Slater wave. -/
def palmLowHoleAreaLp {N : ℕ} (m : Fin (N + 1)) : Lp ℂ 2 (volume : Measure (Fin N → ℂ)) :=
  palmNormalizedSlaterLp (palmLowOrbitals m)

theorem palmLowHoleArea_orthonormal (N : ℕ) :
    Orthonormal ℂ (palmLowHoleAreaLp (N := N)) :=
  (palmNormalizedSlater_orthonormal N).comp _ (palmLowOrbitals_injective N)

private theorem palmLowHoleAreaLp_ae {N : ℕ} (m : Fin (N + 1)) :
    (palmLowHoleAreaLp m : (Fin N → ℂ) → ℂ) =ᵐ[volume]
      (fun x => palmLowHoleDet m x / (Real.sqrt (N.factorial : ℝ) : ℂ)) :=
  MemLp.coeFn_toLp (memLp_palmNormalizedSlater (palmLowOrbitals m))

/-- Pairing with an area low wave is the same coefficient as pairing with its
ratio in the finite Palm probability carrier. -/
theorem palmLowHoleArea_inner_eq_ratio {N : ℕ} (m : Fin (N + 1))
    {F : (Fin N → ℂ) → ℂ} {w : Lp ℂ 2 (shiftedFiniteLaw 1 N)}
    {u : Lp ℂ 2 (volume : Measure (Fin N → ℂ))}
    (hw : (w : (Fin N → ℂ) → ℂ) =ᵐ[shiftedFiniteLaw 1 N] F)
    (hu : (u : (Fin N → ℂ) → ℂ) =ᵐ[volume] (fun x => F x * palmGroundArea N x)) :
    inner ℂ (palmLowHoleAreaLp m) u = inner ℂ (palmLowHoleRatioLp m) w := by
  let D : (Fin N → ℂ) → ℝ≥0∞ := fun x => ENNReal.ofReal (‖palmGroundArea N x‖ ^ 2)
  have hD : Measurable D :=
    ((continuous_palmGroundArea N).norm.measurable.pow_const 2).ennreal_ofReal
  have hright : inner ℂ (palmLowHoleRatioLp m) w =
      ∫ x, F x * conj (palmLowHoleRatio m x) ∂shiftedFiniteLaw 1 N := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw, palmLowHoleRatioLp_ae m] with x hx hm
    rw [hx, hm]
    rfl
  rw [hright, shiftedFiniteLaw_eq_palmGroundArea,
    integral_withDensity_eq_integral_toReal_smul hD (by simp [D]), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, palmLowHoleAreaLp_ae m, ae_lowHoleDet_ground_ne_zero N] with x hx hm hg
  rw [hx, hm]
  change _ = (D x).toReal • (F x * _)
  rw [show (D x).toReal = ‖palmGroundArea N x‖ ^ 2 by
    exact ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, ground_weight,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  change (F x * palmGroundArea N x) * conj (palmLowHoleDet m x / _) = _
  rw [palmGroundArea, ← palmLowHoleDet_ground, palmLowHoleRatio, map_div₀, map_div₀,
    Complex.conj_ofReal]
  have hN : (Real.sqrt (N.factorial : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
  have hN2 : (Real.sqrt (N.factorial : ℝ) : ℂ) ^ 2 = (N.factorial : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (N.factorial : ℝ) by positivity)
  rw [← hN2]
  field_simp [hg, (map_ne_zero (starRingEnd ℂ)).2 hg, hN]

/-- The finite dimensional area sector of determinants occupying 0 through N. -/
def palmAreaLowSpace (N : ℕ) : Submodule ℂ (Lp ℂ 2 (volume : Measure (Fin N → ℂ))) :=
  Submodule.span ℂ (Set.range (palmLowHoleAreaLp (N := N)))

instance palmAreaLowSpace_finiteDimensional (N : ℕ) : FiniteDimensional ℂ (palmAreaLowSpace N) :=
  FiniteDimensional.span_of_finite _ (Set.finite_range _)

instance palmAreaLowSpace_complete (N : ℕ) : CompleteSpace (palmAreaLowSpace N) :=
  FiniteDimensional.complete ℂ (palmAreaLowSpace N)

private theorem norm_sq_starProjection_span_orthonormal {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] (v : ι → H) (hv : Orthonormal ℂ v)
    (G : Submodule ℂ H) [G.HasOrthogonalProjection] (hG : G = Submodule.span ℂ (Set.range v))
    (u : H) :
    ‖G.starProjection u‖ ^ 2 = ∑ i, ‖inner ℂ (v i) u‖ ^ 2 := by
  classical
  let a : ι → ℂ := fun i => inner ℂ (v i) u
  let p : H := ∑ i, a i • v i
  have hp : p ∈ G := by
    rw [hG]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hperp : u - p ∈ Gᗮ := by
    rw [hG, Submodule.mem_orthogonal]
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      rw [inner_sub_right, hv.inner_right_fintype a i]
      exact sub_self _
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, zero_add]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  rw [Submodule.eq_starProjection_of_mem_orthogonal hp hperp, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  change RCLike.re (inner ℂ (∑ i, a i • v i) (∑ i, a i • v i)) = _
  rw [hv.inner_sum]
  simp only [map_sum, RCLike.re_eq_complex_re, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, a]

theorem palmAreaLow_projection_norm_sq {N : ℕ} (u : Lp ℂ 2 (volume : Measure (Fin N → ℂ))) :
    ‖(palmAreaLowSpace N).starProjection u‖ ^ 2 =
      ∑ m : Fin (N + 1), ‖inner ℂ (palmLowHoleAreaLp m) u‖ ^ 2 :=
  norm_sq_starProjection_span_orthonormal _ (palmLowHoleArea_orthonormal N)
    (palmAreaLowSpace N) rfl u


open private palmHighSlater_span_eq from Ginibre.Fluct.PalmGapLimit

theorem palmAreaLow_isOrtho_high (n : ℕ) :
    palmAreaLowSpace (n + 1) ⟂ palmAreaHighSpace (n + 1) := by
  classical
  change Submodule.span ℂ (Set.range (palmLowHoleAreaLp (N := n + 1))) ≤
    (palmAreaHighSpace (n + 1))ᗮ
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, rfl⟩
  rw [palmHighSlater_span_eq, Submodule.orthogonal_closure, SetLike.mem_coe,
    Submodule.mem_orthogonal]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨k, i, hi⟩, rfl⟩ := hv
    change inner ℂ (palmNormalizedSlaterLp k) (palmNormalizedSlaterLp (palmLowOrbitals m)) = 0
    have hne : k ≠ palmLowOrbitals m := by
      intro h
      rw [h] at hi
      have hval := (m.succAbove i).isLt
      change n + 1 < (m.succAbove i).val at hi
      omega
    exact (orthonormal_iff_ite.mp (palmNormalizedSlater_orthonormal (n + 1)) k
      (palmLowOrbitals m)).trans (ite_eq_right hne)
  | zero => simp
  | add v w _ _ hv hw => rw [inner_add_left, hv, hw, zero_add]
  | smul c v _ hv => rw [inner_smul_left, hv, mul_zero]

/-- The closed area span of Slater waves with increasing orbital lists. -/
def palmAreaSlaterSpace (N : ℕ) : Submodule ℂ (Lp ℂ 2 (volume : Measure (Fin N → ℂ))) :=
  (Submodule.span ℂ
    (Set.range fun k : Fin N ↪o ℕ => palmNormalizedSlaterLp (k : Fin N → ℕ))).topologicalClosure

instance palmAreaSlaterSpace_complete (N : ℕ) : CompleteSpace (palmAreaSlaterSpace N) :=
  (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe

/-- The partition of increasing Slater indices at orbital N induces the
orthogonal low–high decomposition of the area Slater space. -/
theorem palmAreaSlaterSpace_eq_sup (n : ℕ) :
    palmAreaSlaterSpace (n + 1) = palmAreaLowSpace (n + 1) ⊔ palmAreaHighSpace (n + 1) := by
  rw [sup_comm]
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ _
      (Submodule.isClosed_sup_finiteDimensional _ _ (Submodule.isClosed_topologicalClosure _))
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    by_cases h : ∃ i, n + 1 < k i
    · apply Submodule.mem_sup_left
      show _ ∈ palmAreaHighSpace (n + 1)
      rw [palmHighSlater_span_eq]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨k, h⟩, rfl⟩)
    · obtain ⟨m, rfl⟩ := exists_palmLowOrbitals k (fun i => le_of_not_gt (fun hi => h ⟨i, hi⟩))
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨m, rfl⟩)
  · apply sup_le
    · rw [palmHighSlater_span_eq]
      apply Submodule.topologicalClosure_mono
      apply Submodule.span_mono
      rintro _ ⟨⟨k, _⟩, rfl⟩
      exact ⟨k, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨m, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨palmLowOrbitals m, rfl⟩)

private theorem starProjection_eq_add_of_isOrtho {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {G L U : Submodule ℂ H}
    [G.HasOrthogonalProjection] [L.HasOrthogonalProjection] [U.HasOrthogonalProjection]
    (hG : G = L ⊔ U) (h : L ⟂ U) (u : H) :
    G.starProjection u = L.starProjection u + U.starProjection u := by
  have hL := L.starProjection_apply_mem u
  have hU := U.starProjection_apply_mem u
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · rw [hG]
    exact Submodule.add_mem_sup hL hU
  · rw [hG, Submodule.mem_orthogonal]
    intro y hy
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
    have h₁ := L.starProjection_inner_eq_zero u v hv
    have h₂ := U.starProjection_inner_eq_zero u w hw
    have h₁' : inner ℂ v (u - L.starProjection u) = 0 := by
      rw [← inner_conj_symm, h₁, map_zero]
    have h₂' : inner ℂ w (u - U.starProjection u) = 0 := by
      rw [← inner_conj_symm, h₂, map_zero]
    rw [inner_sub_right] at h₁' h₂'
    have h₃ := h.inner_eq hv hU
    have h₄ := h.symm.inner_eq hw hL
    rw [inner_add_left, inner_sub_right, inner_sub_right, inner_add_right, inner_add_right]
    linear_combination h₁' + h₂' - h₃ - h₄

/-- Exact Pythagoras for the area Slater projection and its low and high
parts. The Gaussian holomorphic projection needs a separate identification
with this area Slater projection. -/
theorem palmAreaSlater_variance_decomposition {n : ℕ}
    (u : Lp ℂ 2 (volume : Measure (Fin (n + 1) → ℂ))) :
    ‖u‖ ^ 2 = ‖u - (palmAreaSlaterSpace (n + 1)).starProjection u‖ ^ 2 +
      (∑ m : Fin (n + 2), ‖inner ℂ (palmLowHoleAreaLp m) u‖ ^ 2) +
      ‖(palmAreaHighSpace (n + 1)).starProjection u‖ ^ 2 := by
  have hsplit := starProjection_eq_add_of_isOrtho (palmAreaSlaterSpace_eq_sup n)
    (palmAreaLow_isOrtho_high n) u
  have hnorm := (palmAreaSlaterSpace (n + 1)).norm_sq_eq_add_norm_sq_starProjection u
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    ((palmAreaLow_isOrtho_high n).inner_eq
      ((palmAreaLowSpace (n + 1)).starProjection_apply_mem u)
      ((palmAreaHighSpace (n + 1)).starProjection_apply_mem u))
  rw [← sq, ← sq, ← sq, palmAreaLow_projection_norm_sq] at hpy
  rw [Submodule.starProjection_orthogonal, sub_apply,
    ContinuousLinearMap.id_apply, hsplit, hpy] at hnorm
  rw [hsplit]
  linarith only [hnorm]


/-! ## Finite assembly of (4.7) and (4.8)

The finite variance inequalities below combine the exact area Pythagoras, the
reflected low-hole bound and the proved high-orbital estimate. Two analytic
inputs remain open and are stated as named propositions: the projection
estimate `PalmGaussianGroundProjection` from GAP3 and the identification of
the holomorphic Gaussian projection of an alternating ground test with the
area Slater projection. These propositions are not hypotheses of any of the four
P5 endpoints. They appear only in the conditional reduction theorems. -/

/-- Open bridge: for a ground test, the area Slater residual is at most the
Gaussian holomorphic residual. The holomorphic projection of an alternating
ground test is an alternating vector in the Bargmann space, so it lies in the
closed Slater span after multiplication by the half weight. -/
def PalmGaussianSlaterBridge : Prop :=
  ∀ (n : ℕ) (f : Conf → ℝ) (c : ℝ) (v : Lp ℂ 2 (palmGaussianReference (n + 1))),
    (v : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[palmGaussianReference (n + 1)]
      palmGaussianGroundTest (fun x => f (ofTuple x)) c →
    ‖palmGaussianToArea (n + 1) v -
        (palmAreaSlaterSpace (n + 1)).starProjection (palmGaussianToArea (n + 1) v)‖ ≤
      ‖v - (palmProductHolomorphicSpace (n + 1)).starProjection v‖

private theorem gaussian_preimage_groundTest {n : ℕ} {f : Conf → ℝ} {c : ℝ}
    {u : Lp ℂ 2 (volume : Measure (Fin (n + 1) → ℂ))}
    (hu : (u : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[volume]
      (fun x => ((f (ofTuple x) - c : ℝ) : ℂ) * palmGroundArea (n + 1) x)) :
    (((palmGaussianToArea (n + 1)).symm u : Lp ℂ 2 (palmGaussianReference (n + 1))) :
        (Fin (n + 1) → ℂ) → ℂ) =ᵐ[palmGaussianReference (n + 1)]
      palmGaussianGroundTest (fun x => f (ofTuple x)) c := by
  apply ae_gaussianReference_iff.mpr
  have h := palmGaussianToArea_ae ((palmGaussianToArea (n + 1)).symm u)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  filter_upwards [h, hu] with x hx hux
  rw [hux, palmGroundArea_eq_halfWeight] at hx
  have hne : (palmGaussianHalfWeight x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (halfWeight_pos x).ne'
  rw [palmGaussianGroundTest]
  apply mul_left_cancel₀ hne
  rw [← hx]
  ring

private theorem star_realWave {N : ℕ} {F : (Fin N → ℂ) → ℝ}
    {w : Lp ℂ 2 (shiftedFiniteLaw 1 N)}
    (hw : (w : (Fin N → ℂ) → ℂ) =ᵐ[shiftedFiniteLaw 1 N] (fun x => ((F x : ℝ) : ℂ))) :
    star w = w := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star w, hw] with x hx h
  change (star w) x = star (w x) at hx
  rw [hx, h]
  exact Complex.conj_ofReal _

private theorem realWave_norm_sq {N : ℕ} {F : (Fin N → ℂ) → ℝ}
    {w : Lp ℂ 2 (shiftedFiniteLaw 1 N)}
    (hw : (w : (Fin N → ℂ) → ℂ) =ᵐ[shiftedFiniteLaw 1 N] (fun x => ((F x : ℝ) : ℂ))) :
    ‖w‖ ^ 2 = ∫ x, F x ^ 2 ∂shiftedFiniteLaw 1 N := by
  rw [lpComplex_norm_sq]
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The low-hole coefficients of the finite Palm wave and of the area wave agree
and the low sum is the Palm-carrier sum. -/
private theorem low_sum_eq {n : ℕ} {F : (Fin (n + 1) → ℂ) → ℝ} {c : ℝ}
    {w : Lp ℂ 2 (shiftedFiniteLaw 1 (n + 1))}
    {u : Lp ℂ 2 (volume : Measure (Fin (n + 1) → ℂ))}
    (hw : (w : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[shiftedFiniteLaw 1 (n + 1)]
      (fun x => ((F x - c : ℝ) : ℂ)))
    (hu : (u : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[volume]
      (fun x => ((F x - c : ℝ) : ℂ) * palmGroundArea (n + 1) x)) :
    (∑ m : Fin (n + 2), ‖inner ℂ (palmLowHoleAreaLp m) u‖ ^ 2) =
      ∑ m : Fin (n + 2), ‖inner ℂ (palmLowHoleRatioLp m) w‖ ^ 2 := by
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [palmLowHoleArea_inner_eq_ratio m hw hu]

/-- Finite form of (4.7)+(4.8) in the area carrier, without the analytic
projection input: the centered finite Palm variance is at most twice the
area nonholomorphic residual plus twice the high-orbital mass. -/
theorem palmFiniteVariance_le_area_parts {n : ℕ} (F : (Fin (n + 1) → ℂ) → ℝ)
    (hFi : Integrable F (shiftedFiniteLaw 1 (n + 1)))
    (w : Lp ℂ 2 (shiftedFiniteLaw 1 (n + 1)))
    (u : Lp ℂ 2 (volume : Measure (Fin (n + 1) → ℂ)))
    (hw : (w : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[shiftedFiniteLaw 1 (n + 1)]
      (fun x => ((F x - ∫ y, F y ∂shiftedFiniteLaw 1 (n + 1) : ℝ) : ℂ)))
    (hu : (u : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[volume]
      (fun x => ((F x - ∫ y, F y ∂shiftedFiniteLaw 1 (n + 1) : ℝ) : ℂ) *
        palmGroundArea (n + 1) x)) :
    (∫ x, (F x - ∫ y, F y ∂shiftedFiniteLaw 1 (n + 1)) ^ 2 ∂shiftedFiniteLaw 1 (n + 1)) ≤
      2 * ‖u - (palmAreaSlaterSpace (n + 1)).starProjection u‖ ^ 2 +
        2 * ‖(palmAreaHighSpace (n + 1)).starProjection u‖ ^ 2 := by
  set c := ∫ y, F y ∂shiftedFiniteLaw 1 (n + 1)
  have hdec := palmAreaSlater_variance_decomposition u
  have hu2 : ‖u‖ ^ 2 = ∫ x, (F x - c) ^ 2 ∂shiftedFiniteLaw 1 (n + 1) := palmAreaWave_norm_sq hu
  have hw2 : ‖w‖ ^ 2 = ∫ x, (F x - c) ^ 2 ∂shiftedFiniteLaw 1 (n + 1) := realWave_norm_sq hw
  rw [low_sum_eq hw hu, Fin.sum_univ_succ] at hdec
  have h0 : inner ℂ (palmLowHoleRatioLp (0 : Fin (n + 2))) w = 0 := by
    rw [palmLowHole_ground_inner, integral_congr_ae hw, integral_complex_ofReal,
      integral_sub hFi (integrable_const c), integral_const]
    simp [c]
  have hhalf := palmLowHole_half_norm_sq w (star_realWave hw)
  rw [h0, norm_zero, zero_pow (by decide), zero_add] at hdec
  nlinarith only [hdec, hhalf, hu2, hw2]

/-- Finite single-hole form of (4.9) in the area carrier, without the analytic
projection input. The coefficient is the raw finite reciprocal pairing. The
first-harmonic condition is the two-sided rotation identity of the Palm wave. -/
theorem palmFiniteHole_le_area_parts {n : ℕ} (F : (Fin (n + 1) → ℂ) → ℝ) (c : ℝ)
    (w : Lp ℂ 2 (shiftedFiniteLaw 1 (n + 1)))
    (u : Lp ℂ 2 (volume : Measure (Fin (n + 1) → ℂ)))
    (hw : (w : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[shiftedFiniteLaw 1 (n + 1)]
      (fun x => ((F x - c : ℝ) : ℂ)))
    (hu : (u : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[volume]
      (fun x => ((F x - c : ℝ) : ℂ) * palmGroundArea (n + 1) x))
    (hharm : ∀ a : Circle, palmFiniteRotate (n + 1) a w + palmFiniteRotate (n + 1) a⁻¹ w =
      ((2 * (a : ℂ).re : ℝ) : ℂ) • w) :
    (∫ x, (F x - c) ^ 2 ∂shiftedFiniteLaw 1 (n + 1)) ≤
      ‖u - (palmAreaSlaterSpace (n + 1)).starProjection u‖ ^ 2 +
        ‖∫ x, (∑ i : Fin (n + 1), (x i)⁻¹) * ((F x - c : ℝ) : ℂ)
          ∂shiftedFiniteLaw 1 (n + 1)‖ ^ 2 +
        ‖(palmAreaHighSpace (n + 1)).starProjection u‖ ^ 2 := by
  have hdec := palmAreaSlater_variance_decomposition u
  have hu2 := palmAreaWave_norm_sq hu
  rw [low_sum_eq hw hu, palmLowHole_single_norm_sq w hharm] at hdec
  have hcoef : ‖inner ℂ (palmLowHoleRatioLp (1 : Fin (n + 2))) w‖ =
      ‖∫ x, (∑ i : Fin (n + 1), (x i)⁻¹) * ((F x - c : ℝ) : ℂ) ∂shiftedFiniteLaw 1 (n + 1)‖ := by
    rw [← inner_conj_symm, Complex.norm_conj, palmLowHole_one_inner]
    congr 1
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [hx, Complex.conj_ofReal]
  rw [hcoef] at hdec
  linarith only [hdec, hu2]

/-- Finite (4.7)+(4.8): conditional on the two open analytic inputs, the
finite centered Palm variance of a C¹ local statistic is bounded by twice the
Gaussian slot energy plus twice the exact high-orbital error. -/
theorem palmFiniteVariance_le_of_projection (hproj : PalmGaussianGroundProjection)
    (hbridge : PalmGaussianSlaterBridge) {n : ℕ} {B : Set ℂ} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) (f : Conf → ℝ)
    (hC1 : ContDiff ℝ 1 (fun x : Fin (n + 1) → ℂ => f (ofTuple x)))
    (hFi : Integrable (fun x => f (ofTuple x)) (shiftedFiniteLaw 1 (n + 1)))
    (hdbar : ∀ i, MemLp (palmGaussianGroundDbar (fun x => f (ofTuple x))
      (∫ y, f (ofTuple y) ∂shiftedFiniteLaw 1 (n + 1)) i) 2 (palmGaussianReference (n + 1)))
    (hlocal : ∀ x : Fin (n + 1) → ℂ, ∀ i : Fin (n + 1), x i ∉ B →
      f (ofTuple x) = f (ofTuple (x ∘ i.succAbove)))
    (hdel : Integrable (palmWindowDeletionSquare B f) (shiftedFiniteLaw 1 (n + 1)))
    (w : Lp ℂ 2 (shiftedFiniteLaw 1 (n + 1)))
    (u : Lp ℂ 2 (volume : Measure (Fin (n + 1) → ℂ)))
    (hw : (w : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[shiftedFiniteLaw 1 (n + 1)]
      (fun x => ((f (ofTuple x) - ∫ y, f (ofTuple y) ∂shiftedFiniteLaw 1 (n + 1) : ℝ) : ℂ)))
    (hu : (u : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[volume]
      (fun x => ((f (ofTuple x) - ∫ y, f (ofTuple y) ∂shiftedFiniteLaw 1 (n + 1) : ℝ) : ℂ) *
        palmGroundArea (n + 1) x)) :
    (∫ x, (f (ofTuple x) - ∫ y, f (ofTuple y) ∂shiftedFiniteLaw 1 (n + 1)) ^ 2
        ∂shiftedFiniteLaw 1 (n + 1)) ≤
      2 * ∑ i : Fin (n + 1), ∫ x, ‖palmGaussianGroundDbar (fun x => f (ofTuple x))
          (∫ y, f (ofTuple y) ∂shiftedFiniteLaw 1 (n + 1)) i x‖ ^ 2
          ∂palmGaussianReference (n + 1) +
        2 * (palmOrbitalTailMass B (n + 1) *
          ∫ x, palmWindowDeletionSquare B f x ∂shiftedFiniteLaw 1 (n + 1)) := by
  set c := ∫ y, f (ofTuple y) ∂shiftedFiniteLaw 1 (n + 1)
  have hparts := palmFiniteVariance_le_area_parts (fun x => f (ofTuple x)) hFi w u hw hu
  let v := (palmGaussianToArea (n + 1)).symm u
  have hv := gaussian_preimage_groundTest hu
  have hbr := hbridge n f c v hv
  rw [show palmGaussianToArea (n + 1) v = u from
    LinearIsometryEquiv.apply_symm_apply _ _] at hbr
  have hpr := hproj (n + 1) (fun x => f (ofTuple x)) c hC1 v hv hdbar
  have hhigh := palmHighOccupationEstimate n B hB hb f c hlocal hdel u hu
  have hbr2 := pow_le_pow_left₀ (norm_nonneg _) hbr 2
  linarith only [hparts, hbr2, hpr, hhigh]

/-- Finite single-hole (4.9), conditional on the two open analytic inputs. -/
theorem palmFiniteHole_le_of_projection (hproj : PalmGaussianGroundProjection)
    (hbridge : PalmGaussianSlaterBridge) {n : ℕ} {B : Set ℂ} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) (f : Conf → ℝ) (c : ℝ)
    (hC1 : ContDiff ℝ 1 (fun x : Fin (n + 1) → ℂ => f (ofTuple x)))
    (hdbar : ∀ i, MemLp (palmGaussianGroundDbar (fun x => f (ofTuple x)) c i) 2
      (palmGaussianReference (n + 1)))
    (hlocal : ∀ x : Fin (n + 1) → ℂ, ∀ i : Fin (n + 1), x i ∉ B →
      f (ofTuple x) = f (ofTuple (x ∘ i.succAbove)))
    (hdel : Integrable (palmWindowDeletionSquare B f) (shiftedFiniteLaw 1 (n + 1)))
    (w : Lp ℂ 2 (shiftedFiniteLaw 1 (n + 1)))
    (u : Lp ℂ 2 (volume : Measure (Fin (n + 1) → ℂ)))
    (hw : (w : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[shiftedFiniteLaw 1 (n + 1)]
      (fun x => ((f (ofTuple x) - c : ℝ) : ℂ)))
    (hu : (u : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[volume]
      (fun x => ((f (ofTuple x) - c : ℝ) : ℂ) * palmGroundArea (n + 1) x))
    (hharm : ∀ a : Circle, palmFiniteRotate (n + 1) a w + palmFiniteRotate (n + 1) a⁻¹ w =
      ((2 * (a : ℂ).re : ℝ) : ℂ) • w) :
    (∫ x, (f (ofTuple x) - c) ^ 2 ∂shiftedFiniteLaw 1 (n + 1)) ≤
      ∑ i : Fin (n + 1), ∫ x, ‖palmGaussianGroundDbar (fun x => f (ofTuple x)) c i x‖ ^ 2
          ∂palmGaussianReference (n + 1) +
        ‖∫ x, (∑ i : Fin (n + 1), (x i)⁻¹) * ((f (ofTuple x) - c : ℝ) : ℂ)
          ∂shiftedFiniteLaw 1 (n + 1)‖ ^ 2 +
        palmOrbitalTailMass B (n + 1) *
          ∫ x, palmWindowDeletionSquare B f x ∂shiftedFiniteLaw 1 (n + 1) := by
  have hparts := palmFiniteHole_le_area_parts (fun x => f (ofTuple x)) c w u hw hu hharm
  let v := (palmGaussianToArea (n + 1)).symm u
  have hv := gaussian_preimage_groundTest hu
  have hbr := hbridge n f c v hv
  rw [show palmGaussianToArea (n + 1) v = u from
    LinearIsometryEquiv.apply_symm_apply _ _] at hbr
  have hpr := hproj (n + 1) (fun x => f (ofTuple x)) c hC1 v hv hdbar
  have hhigh := palmHighOccupationEstimate n B hB hb f c hlocal hdel u hu
  have hbr2 := pow_le_pow_left₀ (norm_nonneg _) hbr 2
  linarith only [hparts, hbr2, hpr, hhigh]

/-! ## The finite families and the remaining limit transfer -/

/-- The finite (4.7)+(4.8) variance bound for every positive particle count. -/
def PalmFiniteIntrinsicFamily : Prop :=
  ∀ (n : ℕ) (B : Set ℂ), MeasurableSet B → Bornology.IsBounded B → ∀ (f : Conf → ℝ),
    ContDiff ℝ 1 (fun x : Fin (n + 1) → ℂ => f (ofTuple x)) →
    Integrable (fun x => f (ofTuple x)) (shiftedFiniteLaw 1 (n + 1)) →
    (∀ i, MemLp (palmGaussianGroundDbar (fun x => f (ofTuple x))
      (∫ y, f (ofTuple y) ∂shiftedFiniteLaw 1 (n + 1)) i) 2 (palmGaussianReference (n + 1))) →
    (∀ x : Fin (n + 1) → ℂ, ∀ i : Fin (n + 1), x i ∉ B →
      f (ofTuple x) = f (ofTuple (x ∘ i.succAbove))) →
    Integrable (palmWindowDeletionSquare B f) (shiftedFiniteLaw 1 (n + 1)) →
    ∀ (w : Lp ℂ 2 (shiftedFiniteLaw 1 (n + 1)))
      (u : Lp ℂ 2 (volume : Measure (Fin (n + 1) → ℂ))),
    (w : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[shiftedFiniteLaw 1 (n + 1)]
      (fun x => ((f (ofTuple x) - ∫ y, f (ofTuple y) ∂shiftedFiniteLaw 1 (n + 1) : ℝ) : ℂ)) →
    (u : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[volume]
      (fun x => ((f (ofTuple x) - ∫ y, f (ofTuple y) ∂shiftedFiniteLaw 1 (n + 1) : ℝ) : ℂ) *
        palmGroundArea (n + 1) x) →
    (∫ x, (f (ofTuple x) - ∫ y, f (ofTuple y) ∂shiftedFiniteLaw 1 (n + 1)) ^ 2
        ∂shiftedFiniteLaw 1 (n + 1)) ≤
      2 * ∑ i : Fin (n + 1), ∫ x, ‖palmGaussianGroundDbar (fun x => f (ofTuple x))
          (∫ y, f (ofTuple y) ∂shiftedFiniteLaw 1 (n + 1)) i x‖ ^ 2
          ∂palmGaussianReference (n + 1) +
        2 * (palmOrbitalTailMass B (n + 1) *
          ∫ x, palmWindowDeletionSquare B f x ∂shiftedFiniteLaw 1 (n + 1))

/-- The finite single-hole (4.9) bound for every positive particle count. -/
def PalmFiniteHoleFamily : Prop :=
  ∀ (n : ℕ) (B : Set ℂ), MeasurableSet B → Bornology.IsBounded B → ∀ (f : Conf → ℝ) (c : ℝ),
    ContDiff ℝ 1 (fun x : Fin (n + 1) → ℂ => f (ofTuple x)) →
    (∀ i, MemLp (palmGaussianGroundDbar (fun x => f (ofTuple x)) c i) 2
      (palmGaussianReference (n + 1))) →
    (∀ x : Fin (n + 1) → ℂ, ∀ i : Fin (n + 1), x i ∉ B →
      f (ofTuple x) = f (ofTuple (x ∘ i.succAbove))) →
    Integrable (palmWindowDeletionSquare B f) (shiftedFiniteLaw 1 (n + 1)) →
    ∀ (w : Lp ℂ 2 (shiftedFiniteLaw 1 (n + 1)))
      (u : Lp ℂ 2 (volume : Measure (Fin (n + 1) → ℂ))),
    (w : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[shiftedFiniteLaw 1 (n + 1)]
      (fun x => ((f (ofTuple x) - c : ℝ) : ℂ)) →
    (u : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[volume]
      (fun x => ((f (ofTuple x) - c : ℝ) : ℂ) * palmGroundArea (n + 1) x) →
    (∀ a : Circle, palmFiniteRotate (n + 1) a w + palmFiniteRotate (n + 1) a⁻¹ w =
      ((2 * (a : ℂ).re : ℝ) : ℂ) • w) →
    (∫ x, (f (ofTuple x) - c) ^ 2 ∂shiftedFiniteLaw 1 (n + 1)) ≤
      ∑ i : Fin (n + 1), ∫ x, ‖palmGaussianGroundDbar (fun x => f (ofTuple x)) c i x‖ ^ 2
          ∂palmGaussianReference (n + 1) +
        ‖∫ x, (∑ i : Fin (n + 1), (x i)⁻¹) * ((f (ofTuple x) - c : ℝ) : ℂ)
          ∂shiftedFiniteLaw 1 (n + 1)‖ ^ 2 +
        palmOrbitalTailMass B (n + 1) *
          ∫ x, palmWindowDeletionSquare B f x ∂shiftedFiniteLaw 1 (n + 1)

theorem palmFiniteIntrinsicFamily_of_projection (hproj : PalmGaussianGroundProjection)
    (hbridge : PalmGaussianSlaterBridge) : PalmFiniteIntrinsicFamily :=
  fun _ _ hB hb f hC1 hFi hdbar hlocal hdel w u hw hu =>
    palmFiniteVariance_le_of_projection hproj hbridge hB hb f hC1 hFi hdbar hlocal hdel w u hw hu

theorem palmFiniteHoleFamily_of_projection (hproj : PalmGaussianGroundProjection)
    (hbridge : PalmGaussianSlaterBridge) : PalmFiniteHoleFamily :=
  fun _ _ hB hb f c hC1 hdbar hlocal hdel w u hw hu hharm =>
    palmFiniteHole_le_of_projection hproj hbridge hB hb f c hC1 hdbar hlocal hdel w u hw hu hharm

/-- Open limit transfer: the finite families pass to the compact Palm
estimate and the Gaussian first-mode hole bound. Its proof needs the compact
factorial graph and first-harmonic cutoffs, the occurrence-energy limit
identified with `(1/4)·` the slot gradient sum (`palmDbar_ground_sum_energy`),
the vanishing high error (`tendsto_palmDeletion_error`), the local variance
limits, and the full pole-pairing limit identified with the pinned force. -/
def PalmFiniteToPalmTransfer : Prop :=
  PalmFiniteIntrinsicFamily → PalmFiniteHoleFamily →
    P5CompactIntrinsic ∧ P5GaussianHarmonicHoleBound




theorem p5Targets_of_palmAssemblyOpen (hproj : PalmGaussianGroundProjection)
    (hbridge : PalmGaussianSlaterBridge) (htransfer : PalmFiniteToPalmTransfer) :
    P5Intrinsic ∧ P5Dipole ∧ P5ForceSupport ∧ FixedSpace :=
  p5Targets_iff_compact_and_gaussian.mpr
    (htransfer (palmFiniteIntrinsicFamily_of_projection hproj hbridge)
      (palmFiniteHoleFamily_of_projection hproj hbridge))

open private ofTuple_comp_perm from Ginibre.Fluct.PalmGapLimit

/-! ## Bargmann totality: entire Gaussian L² functions are orthogonal to every
vector orthogonal to the holomorphic monomials. -/

/-- The product Gaussian weight of `palmGaussianReference`. -/
private def gW {N : ℕ} (x : Fin N → ℂ) : ℝ := Real.exp (-∑ i, ‖x i‖ ^ 2)

private theorem gW_pos {N : ℕ} (x : Fin N → ℂ) : 0 < gW x := Real.exp_pos _

private theorem measurable_gWd (N : ℕ) :
    Measurable (fun x : Fin N → ℂ => ENNReal.ofReal (gW x)) := by
  unfold gW; fun_prop

private theorem gaussRef_eq (N : ℕ) :
    palmGaussianReference N = volume.withDensity (fun x => ENNReal.ofReal (gW x)) := rfl

private theorem integral_gauss {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin N → ℂ) → E) :
    ∫ x, g x ∂palmGaussianReference N = ∫ x, gW x • g x := by
  rw [gaussRef_eq, integral_withDensity_eq_integral_toReal_smul (measurable_gWd N)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gW_pos _).le]

private theorem integrable_gauss_iff {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin N → ℂ) → E} :
    Integrable g (palmGaussianReference N) ↔ Integrable (fun x => gW x • g x) volume := by
  rw [gaussRef_eq, integrable_withDensity_iff_integrable_smul' (measurable_gWd N)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gW_pos _).le]

private theorem integrable_expQuad_one {s : ℝ} (hs : 0 < s) (b : ℝ) :
    Integrable (fun z : ℂ => Real.exp (-s * ‖z‖ ^ 2 + b * ‖z‖)) := by
  have h0 : Integrable (fun z : ℂ => Real.exp (-(s / 2) * ‖z‖ ^ 2)) := by
    have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := ((s / 2 : ℝ) : ℂ))
      (by simp only [Complex.ofReal_re]; linarith) 0 0
    refine this.norm.congr (ae_of_all _ fun z => ?_)
    simp only [inner_zero_left, Complex.norm_exp]
    congr 1
    simp [← Complex.ofReal_pow]
  refine (h0.const_mul (Real.exp (b ^ 2 / (2 * s)))).mono' (by fun_prop)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hkey : b ^ 2 / (2 * s) + -(s / 2) * ‖z‖ ^ 2 - (-s * ‖z‖ ^ 2 + b * ‖z‖) =
      (s * ‖z‖ - b) ^ 2 / (2 * s) := by
    field_simp; ring
  have : 0 ≤ (s * ‖z‖ - b) ^ 2 / (2 * s) := by positivity
  linarith

/-- Integrability of the Gaussian–exponential envelopes on the product space. -/
private theorem integrable_expQuad {N : ℕ} {s : ℝ} (hs : 0 < s) (b : ℝ) :
    Integrable (fun x : Fin N → ℂ =>
      Real.exp (-s * ∑ i, ‖x i‖ ^ 2 + b * ∑ i, ‖x i‖)) := by
  have h := Integrable.fintype_prod (ι := Fin N) (f := fun _ z => Real.exp (-s * ‖z‖ ^ 2 + b * ‖z‖))
    (μ := fun _ => (volume : Measure ℂ)) (fun _ => integrable_expQuad_one hs b)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only
  rw [← Real.exp_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- Envelope integrability against the Gaussian reference, for quadratic rate `q < 1`. -/
private theorem integrable_gauss_env {N : ℕ} {q : ℝ} (hq : q < 1) (b : ℝ) :
    Integrable (fun x : Fin N → ℂ => Real.exp (q * ∑ i, ‖x i‖ ^ 2 + b * ∑ i, ‖x i‖))
      (palmGaussianReference N) := by
  rw [integrable_gauss_iff]
  refine (integrable_expQuad (N := N) (s := 1 - q) (by linarith) b).congr
    (ae_of_all _ fun x => ?_)
  simp only [gW, smul_eq_mul, ← Real.exp_add]
  congr 1; ring


/-- A volume-preserving map fixing the Gaussian weight preserves the Gaussian reference. -/
private theorem measurePreserving_gauss {N : ℕ} {T : (Fin N → ℂ) → (Fin N → ℂ)}
    (hT : MeasurePreserving T volume volume) (hw : ∀ x, gW (T x) = gW x) :
    MeasurePreserving T (palmGaussianReference N) (palmGaussianReference N) := by
  refine ⟨hT.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hT.measurable hA, gaussRef_eq, withDensity_apply _ (hT.measurable hA),
    withDensity_apply _ hA, ← lintegral_indicator (hT.measurable hA), ← lintegral_indicator hA,
    ← hT.lintegral_comp ((measurable_gWd N).indicator hA)]
  apply lintegral_congr
  intro x
  by_cases hx : T x ∈ A
  · rw [Set.indicator_of_mem (show x ∈ T ⁻¹' A from hx), Set.indicator_of_mem hx, hw]
  · rw [Set.indicator_of_notMem (show x ∉ T ⁻¹' A from hx), Set.indicator_of_notMem hx]

private instance isFiniteMeasure_gauss (N : ℕ) : IsFiniteMeasure (palmGaussianReference N) := by
  rw [gaussRef_eq]
  refine isFiniteMeasure_withDensity_ofReal ?_
  have h := integrable_expQuad (N := N) (s := 1) one_pos 0
  refine (h.congr (ae_of_all _ fun x => ?_)).hasFiniteIntegral
  simp [gW]

/-- Simultaneous rotation of all coordinates by the angle `θ`. -/
private def rotAll {N : ℕ} (θ : ℝ) (x : Fin N → ℂ) : Fin N → ℂ := circleMap 0 1 θ • x

private theorem rotAll_mp {N : ℕ} (θ : ℝ) :
    MeasurePreserving (rotAll (N := N) θ) (palmGaussianReference N) (palmGaussianReference N) := by
  have hv : MeasurePreserving (rotAll (N := N) θ) volume volume := by
    have h := volume_preserving_pi (ι := Fin N)
      (fun _ => (rotation (Circle.exp θ)).measurePreserving)
    convert h using 1
    funext x i
    simp [rotAll, rotation_apply, circleMap, Circle.coe_exp]
  refine measurePreserving_gauss hv fun x => ?_
  simp only [gW, rotAll, Pi.smul_apply, smul_eq_mul, norm_mul, norm_circleMap_zero, abs_one,
    one_mul]

/-- The mean value property for the Gaussian reference: an integrable entire
function integrates to its value at the origin times the total mass. -/
private theorem integral_gauss_entire {N : ℕ} {F : (Fin N → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (hi : Integrable F (palmGaussianReference N)) :
    ∫ x, F x ∂palmGaussianReference N = (∫ _x, (1 : ℂ) ∂palmGaussianReference N) * F 0 := by
  set γ := palmGaussianReference N
  set μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have hFc : Continuous F := hF.continuous
  have hrot (θ : ℝ) : ∫ x, F (rotAll θ x) ∂γ = ∫ x, F x ∂γ := by
    rw [← integral_map (rotAll_mp θ).measurable.aemeasurable
      (by rw [(rotAll_mp θ).map_eq]; exact hFc.aestronglyMeasurable), (rotAll_mp θ).map_eq]
  have hcont : Continuous (fun p : ℝ × (Fin N → ℂ) => F (rotAll p.1 p.2)) := by
    unfold rotAll
    exact hFc.comp ((continuous_circleMap 0 1).comp continuous_fst |>.smul continuous_snd)
  have hint : Integrable (fun p : ℝ × (Fin N → ℂ) => F (rotAll p.1 p.2)) (μ.prod γ) := by
    rw [integrable_prod_iff hcont.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun θ => ?_, ?_⟩
    · exact ((rotAll_mp θ).integrable_comp hFc.aestronglyMeasurable).mpr hi
    · have hc (θ : ℝ) : ∫ x, ‖F (rotAll θ x)‖ ∂γ = ∫ x, ‖F x‖ ∂γ := by
        have h := integral_map (μ := γ) (rotAll_mp θ).measurable.aemeasurable
          (f := fun x => ‖F x‖)
          (by rw [(rotAll_mp θ).map_eq]; exact hFc.norm.aestronglyMeasurable)
        rw [(rotAll_mp θ).map_eq] at h
        exact h.symm
      simp_rw [hc]
      have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
      exact integrable_const _
  have hswap := integral_integral_swap (f := fun θ x => F (rotAll θ x)) hint
  have hinner (x : Fin N → ℂ) : ∫ θ, F (rotAll θ x) ∂μ = (2 * Real.pi : ℝ) • F 0 := by
    have hG : Differentiable ℂ (fun w : ℂ => F (w • x)) :=
      hF.comp ((differentiable_id.smul_const x))
    have hmv := (hG.diffContOnCl (s := Metric.ball (0 : ℂ) |1|)).circleAverage
    rw [Real.circleAverage_def, zero_smul] at hmv
    rw [intervalIntegral.integral_of_le (by positivity)] at hmv
    have h2 : (2 * Real.pi) ≠ 0 := by positivity
    calc ∫ θ, F (rotAll θ x) ∂μ = (2 * Real.pi) • ((2 * Real.pi)⁻¹ •
        ∫ θ in Ioc 0 (2 * Real.pi), F (circleMap 0 1 θ • x)) := by
          rw [smul_smul, mul_inv_cancel₀ h2, one_smul]; rfl
      _ = (2 * Real.pi : ℝ) • F 0 := by rw [hmv]
  simp_rw [hinner, hrot] at hswap
  rw [integral_const, integral_smul_const] at hswap
  rw [integral_const, smul_eq_mul, mul_comm, ← smul_smul] at hswap
  have hμ : μ.real univ = 2 * Real.pi := by simp [μ, Real.pi_pos.le]
  rw [hμ] at hswap
  have h2 : (2 * Real.pi) ≠ 0 := by positivity
  rw [smul_right_injective ℂ h2 hswap, integral_const, Complex.real_smul, Complex.real_smul,
    mul_one]

/-- Square integrability from a Gaussian–exponential envelope. -/
private theorem memLp_gauss_of_le {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    {h : (Fin N → ℂ) → E}
    (hm : AEStronglyMeasurable h (palmGaussianReference N)) {C q b : ℝ} (hq : q < 1 / 2)
    (hb : ∀ z, ‖h z‖ ≤ C * Real.exp (q * ∑ i, ‖z i‖ ^ 2 + b * ∑ i, ‖z i‖)) :
    MemLp h 2 (palmGaussianReference N) := by
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ((integrable_gauss_env (N := N) (q := 2 * q) (by linarith) (2 * b)).const_mul
    (C ^ 2)).mono' (hm.norm.pow 2) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h0 : 0 ≤ ‖h z‖ := norm_nonneg _
  calc ‖h z‖ ^ 2 ≤ (C * Real.exp (q * ∑ i, ‖z i‖ ^ 2 + b * ∑ i, ‖z i‖)) ^ 2 :=
        pow_le_pow_left₀ h0 (hb z) 2
    _ = C ^ 2 * Real.exp (2 * q * ∑ i, ‖z i‖ ^ 2 + 2 * b * ∑ i, ‖z i‖) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- Norm of a complex exponential of a linear form. -/
private theorem norm_cexp_linear_le {N : ℕ} (a z : Fin N → ℂ) :
    ‖Complex.exp (∑ i, a i * z i)‖ ≤ Real.exp (‖a‖ * ∑ i, ‖z i‖) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc (∑ i, a i * z i).re ≤ ‖∑ i, a i * z i‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ‖a i * z i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖a‖ * ‖z i‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) (norm_nonneg _)
    _ = ‖a‖ * ∑ i, ‖z i‖ := by rw [Finset.mul_sum]

private theorem memLp_cexp_linear {N : ℕ} (a : Fin N → ℂ) :
    MemLp (fun z : Fin N → ℂ => Complex.exp (∑ i, a i * z i)) 2 (palmGaussianReference N) :=
  memLp_gauss_of_le (Continuous.aestronglyMeasurable (by fun_prop)) (C := 1) (q := 0) (b := ‖a‖) (by norm_num) fun z => by
    simpa using norm_cexp_linear_le a z

private theorem memLp_cexp_conjLinear {N : ℕ} (a : Fin N → ℂ) :
    MemLp (fun z : Fin N → ℂ => Complex.exp (∑ i, conj (z i) * a i)) 2
      (palmGaussianReference N) := by
  have hc : Continuous (fun z : Fin N → ℂ => Complex.exp (∑ i, conj (z i) * a i)) := by
    have := Complex.continuous_conj
    fun_prop
  refine memLp_gauss_of_le hc.aestronglyMeasurable (C := 1) (q := 0) (b := ‖a‖) (by norm_num)
    fun z => ?_
  have h := norm_cexp_linear_le a (fun i => conj (z i))
  simp only [Complex.norm_conj] at h
  simpa [mul_comm] using h

private theorem ofReal_gW {N : ℕ} (x : Fin N → ℂ) :
    ((gW x : ℝ) : ℂ) = Complex.exp (-∑ i, x i * conj (x i)) := by
  rw [gW, Complex.ofReal_exp]
  congr 1
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

/-- The reproducing formula of the Bargmann kernel for entire functions that are
square integrable against the Gaussian reference. -/
private theorem integral_gauss_reproduce {N : ℕ} {g : (Fin N → ℂ) → ℂ}
    (hg : Differentiable ℂ g) (hg2 : MemLp g 2 (palmGaussianReference N)) (w : Fin N → ℂ) :
    ∫ z, g z * Complex.exp (∑ i, conj (z i) * w i) ∂palmGaussianReference N =
      (∫ _x, (1 : ℂ) ∂palmGaussianReference N) * g w := by
  set K : (Fin N → ℂ) → ℂ := fun z => Complex.exp (∑ i, conj (z i) * w i)
  set F : (Fin N → ℂ) → ℂ := fun ζ => g (ζ + w) * Complex.exp (-∑ i, ζ i * conj (w i))
  have hgK : Integrable (fun z => g z * K z) (palmGaussianReference N) :=
    hg2.integrable_mul (memLp_cexp_conjLinear w)
  have hpt (ζ : Fin N → ℂ) :
      gW (ζ + w) • (g (ζ + w) * K (ζ + w)) = gW ζ • F ζ := by
    simp only [Complex.real_smul, ofReal_gW, K, F]
    have : Complex.exp (-∑ i, (ζ + w) i * conj ((ζ + w) i)) *
        Complex.exp (∑ i, conj ((ζ + w) i) * w i) =
        Complex.exp (-∑ i, ζ i * conj (ζ i)) * Complex.exp (-∑ i, ζ i * conj (w i)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, map_add]
      ring
    calc _ = g (ζ + w) * (Complex.exp (-∑ i, (ζ + w) i * conj ((ζ + w) i)) *
        Complex.exp (∑ i, conj ((ζ + w) i) * w i)) := by ring
      _ = _ := by rw [this]; ring
  have hFint : Integrable F (palmGaussianReference N) := by
    rw [integrable_gauss_iff]
    have h1 := (integrable_gauss_iff.mp hgK).comp_add_right w
    exact h1.congr (ae_of_all _ fun ζ => hpt ζ)
  have hFd : Differentiable ℂ F := by
    have h1 : Differentiable ℂ (fun ζ : Fin N → ℂ => g (ζ + w)) :=
      hg.comp (differentiable_id.add_const w)
    have h2 : Differentiable ℂ (fun ζ : Fin N → ℂ => -∑ i, ζ i * conj (w i)) := by
      fun_prop
    exact h1.mul h2.cexp
  calc ∫ z, g z * K z ∂palmGaussianReference N
      = ∫ ζ, gW (ζ + w) • (g (ζ + w) * K (ζ + w)) := by
        rw [integral_gauss]
        exact (integral_add_right_eq_self (fun z => gW z • (g z * K z)) w).symm
    _ = ∫ ζ, gW ζ • F ζ := by simp_rw [hpt]
    _ = ∫ ζ, F ζ ∂palmGaussianReference N := (integral_gauss F).symm
    _ = _ := by
        rw [integral_gauss_entire hFd hFint]
        simp [F]

/-- Holomorphic monomial in `N` variables. -/
private def monoN {N : ℕ} (α : Fin N → ℕ) (z : Fin N → ℂ) : ℂ := ∏ i, z i ^ α i

private theorem continuous_monoN {N : ℕ} (α : Fin N → ℕ) : Continuous (monoN α) := by
  unfold monoN; fun_prop

private theorem memLp_monoN {N : ℕ} (α : Fin N → ℕ) :
    MemLp (monoN α) 2 (palmGaussianReference N) := by
  refine memLp_gauss_of_le (continuous_monoN α).aestronglyMeasurable
    (C := ∏ i, ((α i).factorial : ℝ)) (q := 0) (b := 1) (by norm_num) fun z => ?_
  simp only [zero_mul, zero_add, one_mul, Real.exp_sum, monoN, norm_prod, norm_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  have h := Real.pow_div_factorial_le_exp (‖z i‖) (norm_nonneg (z i)) (α i)
  have hf : (0 : ℝ) < (α i).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hf] at h
  linarith

/-- Envelope of the exponential of a linear form, as a real L² function. -/
private theorem memLp_exp_env {N : ℕ} (b : ℝ) :
    MemLp (fun z : Fin N → ℂ => Real.exp (b * ∑ i, ‖z i‖)) 2 (palmGaussianReference N) :=
  memLp_gauss_of_le (Continuous.aestronglyMeasurable (by fun_prop)) (C := 1) (q := 0) (b := b)
    (by norm_num) fun z => by simp

/-- A square-integrable function orthogonal to every holomorphic monomial is
orthogonal to every exponential of a linear form. -/
private theorem integral_cexp_eq_zero_of_mono {N : ℕ} {ψ : (Fin N → ℂ) → ℂ}
    (hψ : MemLp ψ 2 (palmGaussianReference N))
    (h : ∀ α : Fin N → ℕ, ∫ z, conj (ψ z) * monoN α z ∂palmGaussianReference N = 0)
    (a : Fin N → ℂ) :
    ∫ z, conj (ψ z) * Complex.exp (∑ i, a i * z i) ∂palmGaussianReference N = 0 := by
  classical
  set γ := palmGaussianReference N
  let P : ℕ → (Fin N → ℂ) → ℂ := fun M z =>
    ∏ i, ∑ p ∈ Finset.range M, (a i * z i) ^ p / (p.factorial : ℂ)
  have hcψ : AEStronglyMeasurable (fun z => conj (ψ z)) γ :=
    Complex.continuous_conj.comp_aestronglyMeasurable hψ.aestronglyMeasurable
  have hP (M : ℕ) : ∫ z, conj (ψ z) * P M z ∂γ = 0 := by
    have hexp (z : Fin N → ℂ) : P M z = ∑ α ∈ Fintype.piFinset (fun _ : Fin N => Finset.range M),
        (∏ i, a i ^ α i / ((α i).factorial : ℂ)) * monoN α z := by
      simp only [P, Finset.prod_univ_sum, monoN]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow]; ring
    simp_rw [hexp, Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun α _ => ?_
      simp_rw [mul_left_comm (conj (ψ _))]
      rw [integral_const_mul, h α, mul_zero]
    · intro α _
      have hi : Integrable (fun z => conj (ψ z) * monoN α z) γ := by
        have := (hψ.star).integrable_mul (memLp_monoN α)
        exact this
      exact (hi.const_mul (∏ i, a i ^ α i / ((α i).factorial : ℂ))).congr
        (ae_of_all _ fun z => by simp only; ring)
  have henv : Integrable (fun z => ‖ψ z‖ * Real.exp (‖a‖ * ∑ i, ‖z i‖)) γ :=
    hψ.norm.integrable_mul (memLp_exp_env ‖a‖)
  have hlim := tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (F := fun M z => conj (ψ z) * P M z)
    (f := fun z => conj (ψ z) * Complex.exp (∑ i, a i * z i)) _
    (Eventually.of_forall fun M => hcψ.mul (Continuous.aestronglyMeasurable (by
      simp only [P]; fun_prop)))
    (Eventually.of_forall fun M => ae_of_all _ fun z => ?_) henv
    (ae_of_all _ fun z => ?_)
  · simp_rw [hP] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · rw [norm_mul, Complex.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simp only [P, norm_prod, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    calc ‖∑ p ∈ Finset.range M, (a i * z i) ^ p / (p.factorial : ℂ)‖
        ≤ ∑ p ∈ Finset.range M, ‖a i * z i‖ ^ p / (p.factorial : ℝ) := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
          rw [norm_div, norm_pow, Complex.norm_natCast]
      _ ≤ Real.exp ‖a i * z i‖ := Real.sum_le_exp_of_nonneg (norm_nonneg _) M
      _ ≤ Real.exp (‖a‖ * ‖z i‖) := by
          rw [norm_mul]
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) (norm_nonneg _))
  · refine Tendsto.const_mul _ ?_
    rw [Complex.exp_sum]
    refine tendsto_finsetProd _ fun i _ => ?_
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (a i * z i)).tendsto_sum_nat

/-- The Gaussian quadratic envelope is square integrable below rate one half. -/
private theorem memLp_quad_env {N : ℕ} {q : ℝ} (hq : q < 1 / 2) :
    MemLp (fun z : Fin N → ℂ => Real.exp (q * ∑ i, ‖z i‖ ^ 2)) 2 (palmGaussianReference N) :=
  memLp_gauss_of_le (Continuous.aestronglyMeasurable (by fun_prop)) (C := 1) (q := q) (b := 0)
    hq fun z => by simp

/-- Fubini for the reproducing kernel against a dilation. -/
private theorem integral_dilate_eq {N : ℕ} {ψ g : (Fin N → ℂ) → ℂ}
    (hψ : MemLp ψ 2 (palmGaussianReference N)) (hg : Differentiable ℂ g)
    (hg2 : MemLp g 2 (palmGaussianReference N)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∫ _x, (1 : ℂ) ∂palmGaussianReference N) *
        ∫ z, conj (ψ z) * g (t • z) ∂palmGaussianReference N =
      ∫ u, g u * ∫ z, conj (ψ z) * Complex.exp (∑ i, (t * conj (u i)) * z i)
        ∂palmGaussianReference N ∂palmGaussianReference N := by
  set γ := palmGaussianReference N
  set m := ∫ _x, (1 : ℂ) ∂γ
  set f : (Fin N → ℂ) → (Fin N → ℂ) → ℂ := fun z u =>
    conj (ψ z) * (g u * Complex.exp (∑ i, conj (u i) * (t • z) i))
  have hcψ : AEStronglyMeasurable (fun z => conj (ψ z)) γ :=
    Complex.continuous_conj.comp_aestronglyMeasurable hψ.aestronglyMeasurable
  have hint : Integrable (Function.uncurry f) (γ.prod γ) := by
    have h1 : Integrable (fun z => ‖ψ z‖ * Real.exp (t / 2 * ∑ i, ‖z i‖ ^ 2)) γ :=
      hψ.norm.integrable_mul (memLp_quad_env (by linarith))
    have h2 : Integrable (fun u => ‖g u‖ * Real.exp (t / 2 * ∑ i, ‖u i‖ ^ 2)) γ :=
      hg2.norm.integrable_mul (memLp_quad_env (by linarith))
    refine (h1.mul_prod h2).mono' ?_ (ae_of_all _ fun p => ?_)
    · have hc : Continuous (fun p : (Fin N → ℂ) × (Fin N → ℂ) =>
          g p.2 * Complex.exp (∑ i, conj (p.2 i) * (t • p.1) i)) := by
        have := hg.continuous
        have := Complex.continuous_conj
        fun_prop
      exact hcψ.comp_fst.mul hc.aestronglyMeasurable
    · obtain ⟨z, u⟩ := p
      simp only [Function.uncurry, f, norm_mul, Complex.norm_conj, Complex.norm_exp]
      have hre : (∑ i, conj (u i) * (t • z) i).re ≤
          t / 2 * ∑ i, ‖z i‖ ^ 2 + t / 2 * ∑ i, ‖u i‖ ^ 2 := by
        calc (∑ i, conj (u i) * (t • z) i).re ≤ ‖∑ i, conj (u i) * (t • z) i‖ :=
              Complex.re_le_norm _
          _ ≤ ∑ i, ‖conj (u i) * (t • z) i‖ := norm_sum_le _ _
          _ ≤ ∑ i, (t / 2 * ‖z i‖ ^ 2 + t / 2 * ‖u i‖ ^ 2) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [norm_mul, Complex.norm_conj, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht0]
              nlinarith [sq_nonneg (‖z i‖ - ‖u i‖), norm_nonneg (z i), norm_nonneg (u i)]
          _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      have he := Real.exp_le_exp.mpr hre
      rw [Real.exp_add] at he
      have h0 := norm_nonneg (ψ z)
      have h0' := norm_nonneg (g u)
      calc ‖ψ z‖ * (‖g u‖ * Real.exp (∑ i, conj (u i) * (t • z) i).re)
          ≤ ‖ψ z‖ * (‖g u‖ * (Real.exp (t / 2 * ∑ i, ‖z i‖ ^ 2) *
              Real.exp (t / 2 * ∑ i, ‖u i‖ ^ 2))) := by gcongr
        _ = _ := by ring
  have hlhs : m * ∫ z, conj (ψ z) * g (t • z) ∂γ = ∫ z, ∫ u, f z u ∂γ ∂γ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [f]
    rw [integral_const_mul, integral_gauss_reproduce hg hg2]
    ring
  rw [hlhs, integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [f]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Pi.smul_apply, Complex.real_smul]
  have : (∑ i, conj (u i) * ((t : ℂ) * z i)) = ∑ i, (t : ℂ) * conj (u i) * z i :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  ring

/-- Dilated Gaussian weight used after the change of variables `u = t • z`. -/
private def dilW {N : ℕ} (t : ℝ) (u : Fin N → ℂ) : ℝ := Real.exp (-(t⁻¹) ^ 2 * ∑ i, ‖u i‖ ^ 2)

private theorem dilW_smul {N : ℕ} {t : ℝ} (ht : t ≠ 0) (z : Fin N → ℂ) :
    dilW t (t • z) = gW z := by
  simp only [dilW, gW, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  rw [← Finset.mul_sum, ← mul_assoc]
  have : (t⁻¹) ^ 2 * t ^ 2 = 1 := by field_simp
  linear_combination (-(∑ i, ‖z i‖ ^ 2)) * this

private theorem dilW_le {N : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (u : Fin N → ℂ) :
    dilW t u ≤ gW u := by
  unfold dilW gW
  apply Real.exp_le_exp.mpr
  have h1 : 1 ≤ (t⁻¹) ^ 2 := one_le_pow₀ (one_le_inv₀ ht0 |>.mpr ht1)
  have h2 : 0 ≤ ∑ i, ‖u i‖ ^ 2 := by positivity
  nlinarith

/-- Change of variables for a dilated square norm. -/
private theorem integral_dilate_norm_sq {N : ℕ} {g : (Fin N → ℂ) → ℂ} {t : ℝ} (ht : t ≠ 0) :
    ∫ z, ‖g (t • z)‖ ^ 2 ∂palmGaussianReference N =
      |(t ^ Module.finrank ℝ (Fin N → ℂ))⁻¹| * ∫ u, dilW t u * ‖g u‖ ^ 2 := by
  rw [integral_gauss, ← smul_eq_mul (a := |_|), ← Measure.integral_comp_smul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [smul_eq_mul, dilW_smul ht]

private theorem integrable_gauss_norm_sq {N : ℕ} {g : (Fin N → ℂ) → ℂ}
    (hg2 : MemLp g 2 (palmGaussianReference N)) :
    Integrable (fun u => gW u * ‖g u‖ ^ 2) := by
  have h := integrable_gauss_iff.mp
    ((memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).mp hg2)
  simpa only [smul_eq_mul] using h

/-- Dilations of an entire Gaussian-L² function remain in L². -/
private theorem memLp_dilate {N : ℕ} {g : (Fin N → ℂ) → ℂ} (hg : Continuous g)
    (hg2 : MemLp g 2 (palmGaussianReference N)) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    MemLp (fun z => g (t • z)) 2 (palmGaussianReference N) := by
  have hm : AEStronglyMeasurable (fun z => g (t • z)) (palmGaussianReference N) :=
    (hg.comp (continuous_const_smul t)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm, integrable_gauss_iff]
  have hk : Integrable (fun u => dilW t u * ‖g u‖ ^ 2) := by
    refine (integrable_gauss_norm_sq hg2).mono' (by unfold dilW; fun_prop)
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (by unfold dilW; positivity)]
    exact mul_le_mul_of_nonneg_right (dilW_le ht0 ht1 u) (by positivity)
  refine (hk.comp_smul ht0.ne').congr (ae_of_all _ fun z => ?_)
  simp only [smul_eq_mul, dilW_smul ht0.ne']

/-- The dilated square norms converge to the square norm as the dilation tends to one. -/
private theorem tendsto_dilate_norm_sq {N : ℕ} {g : (Fin N → ℂ) → ℂ} (hg : Continuous g)
    (hg2 : MemLp g 2 (palmGaussianReference N)) :
    Tendsto (fun t : ℝ => ∫ z, ‖g (t • z)‖ ^ 2 ∂palmGaussianReference N) (𝓝[<] 1)
      (𝓝 (∫ z, ‖g z‖ ^ 2 ∂palmGaussianReference N)) := by
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have heq : (fun t : ℝ => ∫ z, ‖g (t • z)‖ ^ 2 ∂palmGaussianReference N) =ᶠ[𝓝[<] 1]
      fun t => |(t ^ Module.finrank ℝ (Fin N → ℂ))⁻¹| * ∫ u, dilW t u * ‖g u‖ ^ 2 :=
    hev.mono fun t ht => integral_dilate_norm_sq ht.1.ne'
  rw [tendsto_congr' heq, integral_gauss]
  have hlim : ∫ z, gW z • ‖g z‖ ^ 2 = |((1 : ℝ) ^ Module.finrank ℝ (Fin N → ℂ))⁻¹| *
      ∫ u, gW u * ‖g u‖ ^ 2 := by simp
  rw [hlim]
  refine Tendsto.mul ?_ ?_
  · have hc : ContinuousAt (fun t : ℝ => |(t ^ Module.finrank ℝ (Fin N → ℂ))⁻¹|) 1 :=
      ((continuousAt_id.pow _).inv₀ (by simp)).abs
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  · refine tendsto_integral_filter_of_dominated_convergence (fun u => gW u * ‖g u‖ ^ 2)
      (Eventually.of_forall fun t => Continuous.aestronglyMeasurable (by
        have := hg; unfold dilW; fun_prop)) ?_ (integrable_gauss_norm_sq hg2)
      (ae_of_all _ fun u => ?_)
    · filter_upwards [hev] with t ht
      refine ae_of_all _ fun u => ?_
      rw [Real.norm_of_nonneg (by unfold dilW; positivity)]
      exact mul_le_mul_of_nonneg_right (dilW_le ht.1 ht.2.le u) (by positivity)
    · have hc : ContinuousAt (fun t : ℝ => dilW t u) 1 := by
        unfold dilW
        exact (((continuousAt_id.inv₀ one_ne_zero).pow 2).neg.mul continuousAt_const).rexp
      have h1 : dilW 1 u = gW u := by simp [dilW, gW]
      rw [← h1]
      exact (hc.tendsto.mono_left nhdsWithin_le_nhds).mul_const _

private theorem gauss_mass_eq (N : ℕ) :
    (∫ _x, (1 : ℂ) ∂palmGaussianReference N) = ((∫ x, gW (N := N) x : ℝ) : ℂ) := by
  rw [integral_gauss, ← integral_complex_ofReal]
  simp [Complex.real_smul]

private theorem gauss_mass_ne_zero (N : ℕ) : (∫ _x, (1 : ℂ) ∂palmGaussianReference N) ≠ 0 := by
  rw [gauss_mass_eq, Complex.ofReal_ne_zero]
  refine (integral_exp_pos ?_).ne'
  simpa [gW] using integrable_expQuad (N := N) (s := 1) one_pos 0

private theorem gauss_mass_conj (N : ℕ) :
    conj (∫ _x, (1 : ℂ) ∂palmGaussianReference N) = ∫ _x, (1 : ℂ) ∂palmGaussianReference N := by
  rw [gauss_mass_eq, Complex.conj_ofReal]

/-- Conjugated reproducing formula. -/
private theorem integral_kernel_conj {N : ℕ} {h : (Fin N → ℂ) → ℂ} (hh : Differentiable ℂ h)
    (hh2 : MemLp h 2 (palmGaussianReference N)) (t : ℝ) (u : Fin N → ℂ) :
    ∫ z, conj (h z) * Complex.exp (∑ i, (t * conj (u i)) * z i) ∂palmGaussianReference N =
      (∫ _x, (1 : ℂ) ∂palmGaussianReference N) * conj (h (t • u)) := by
  have hr := integral_gauss_reproduce hh hh2 (t • u)
  have hc := congrArg conj hr
  rw [← integral_conj, map_mul, gauss_mass_conj] at hc
  rw [← hc]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [map_mul, ← Complex.exp_conj, map_sum, Pi.smul_apply, Complex.real_smul,
    Complex.conj_conj, Complex.conj_ofReal]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Bargmann totality.** A Gaussian-L² function orthogonal to every
holomorphic monomial is orthogonal to every entire Gaussian-L² function. -/
private theorem integral_entire_eq_zero_of_mono {N : ℕ} {ψ g : (Fin N → ℂ) → ℂ}
    (hψ : MemLp ψ 2 (palmGaussianReference N))
    (h : ∀ α : Fin N → ℕ, ∫ z, conj (ψ z) * monoN α z ∂palmGaussianReference N = 0)
    (hg : Differentiable ℂ g) (hg2 : MemLp g 2 (palmGaussianReference N)) :
    ∫ z, conj (ψ z) * g z ∂palmGaussianReference N = 0 := by
  set γ := palmGaussianReference N
  set m := ∫ _x, (1 : ℂ) ∂γ
  have hm : m ≠ 0 := gauss_mass_ne_zero N
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hgt (t : ℝ) : Differentiable ℂ (fun z => g (t • z)) := by
    have : (fun z : Fin N → ℂ => g (t • z)) = fun z => g ((t : ℂ) • z) := by
      funext z; congr 1
    rw [this]
    exact hg.comp (by fun_prop : Differentiable ℂ (fun z : Fin N → ℂ => (t : ℂ) • z))
  -- orthogonality to the dilations
  have hzero (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ∫ z, conj (ψ z) * g (t • z) ∂γ = 0 := by
    have hD := integral_dilate_eq hψ hg hg2 ht.1.le ht.2
    have hJ (u : Fin N → ℂ) : ∫ z, conj (ψ z) * Complex.exp (∑ i, (t * conj (u i)) * z i) ∂γ
        = 0 := integral_cexp_eq_zero_of_mono hψ h (fun i => t * conj (u i))
    have hR : (∫ u, g u * ∫ z, conj (ψ z) * Complex.exp (∑ i, (t * conj (u i)) * z i) ∂γ ∂γ)
        = 0 := integral_eq_zero_of_ae (ae_of_all _ fun u => by simp only [hJ u, mul_zero]; rfl)
    rw [hR] at hD
    exact (mul_eq_zero.mp hD).resolve_left hm
  -- the two kernel identities
  have hΦ (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) {k : (Fin N → ℂ) → ℂ} (hk : Differentiable ℂ k)
      (hk2 : MemLp k 2 γ) :
      ∫ z, conj (k z) * g (t • z) ∂γ = ∫ u, g u * conj (k (t • u)) ∂γ := by
    have hD := integral_dilate_eq hk2 hg hg2 ht.1.le ht.2
    have hR : (∫ u, g u * ∫ z, conj (k z) * Complex.exp (∑ i, (t * conj (u i)) * z i) ∂γ ∂γ)
        = m * ∫ u, g u * conj (k (t • u)) ∂γ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp only
      rw [integral_kernel_conj hk hk2]
      ring
    rw [hR] at hD
    exact mul_left_cancel₀ hm hD
  have hgt2 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : MemLp (fun z => g (t • z)) 2 γ :=
    memLp_dilate hg.continuous hg2 ht.1 ht.2.le
  set Φ : ℝ → ℂ := fun s => ∫ u, g u * conj (g (s • u)) ∂γ
  have hnorm_t (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ∫ z, ‖g (t • z)‖ ^ 2 ∂γ = (Φ (t * t)).re := by
    have h1 := hΦ t ht (hgt t) (hgt2 t ht)
    simp only [smul_smul] at h1
    show _ = (∫ u, g u * conj (g ((t * t) • u)) ∂γ).re
    rw [← h1]
    have he : (fun z => conj (g (t • z)) * g (t • z)) =
        fun z => ((‖g (t • z)‖ ^ 2 : ℝ) : ℂ) := by
      funext z; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [he, integral_complex_ofReal, Complex.ofReal_re]
  have hΦlim : Tendsto (fun s => (Φ s).re) (𝓝[<] 1) (𝓝 (∫ z, ‖g z‖ ^ 2 ∂γ)) := by
    have hs : Tendsto Real.sqrt (𝓝[<] (1 : ℝ)) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := (Real.continuous_sqrt.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
        simpa using this
      · filter_upwards [hev] with s hs
        exact (Real.sqrt_lt' one_pos).mpr (by simpa using hs.2)
    have h1 := (tendsto_dilate_norm_sq hg.continuous hg2).comp hs
    refine h1.congr' ?_
    filter_upwards [hev] with s hs
    have hst : Real.sqrt s ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.sqrt_pos.mpr hs.1, (Real.sqrt_lt' one_pos).mpr (by simpa using hs.2)⟩
    simp only [Function.comp_apply]
    rw [hnorm_t _ hst, Real.mul_self_sqrt hs.1.le]
  -- the dilations converge in L²
  have hF : Tendsto (fun t : ℝ => ∫ z, ‖g (t • z) - g z‖ ^ 2 ∂γ) (𝓝[<] 1) (𝓝 0) := by
    have hlim := ((tendsto_dilate_norm_sq hg.continuous hg2).add_const
      (∫ z, ‖g z‖ ^ 2 ∂γ)).sub (hΦlim.const_mul 2)
    rw [show (∫ z, ‖g z‖ ^ 2 ∂γ) + ∫ z, ‖g z‖ ^ 2 ∂γ - 2 * ∫ z, ‖g z‖ ^ 2 ∂γ = 0 by ring]
      at hlim
    apply hlim.congr'
    filter_upwards [hev] with t ht
    have hcross : ∫ z, conj (g z) * g (t • z) ∂γ = Φ t := hΦ t ht hg hg2
    have hi1 : Integrable (fun z => ‖g (t • z)‖ ^ 2) γ :=
      (memLp_two_iff_integrable_sq_norm (hgt2 t ht).aestronglyMeasurable).mp (hgt2 t ht)
    have hi2 : Integrable (fun z => ‖g z‖ ^ 2) γ :=
      (memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).mp hg2
    have hi3 : Integrable (fun z => conj (g z) * g (t • z)) γ :=
      (hg2.star).integrable_mul (hgt2 t ht)
    have hre : ∫ z, (conj (g z) * g (t • z)).re ∂γ = (Φ t).re := by
      have h := integral_re hi3
      simp only [RCLike.re_to_complex] at h
      rw [h, hcross]
    have hi12 : Integrable (fun a => ‖g (t • a)‖ ^ 2 + ‖g a‖ ^ 2) γ := hi1.add hi2
    have hi4 : Integrable (fun a => 2 * (conj (g a) * g (t • a)).re) γ := hi3.re.const_mul 2
    rw [← hre, ← integral_add hi1 hi2, ← integral_const_mul, ← integral_sub hi12 hi4]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub,
      mul_comm (conj (g z))]
  -- conclusion by Cauchy–Schwarz
  set Ψ : Lp ℂ 2 γ := hψ.toLp ψ
  have hbound : ∀ᶠ t in 𝓝[<] (1 : ℝ), ‖∫ z, conj (ψ z) * g z ∂γ‖ ≤
      ‖Ψ‖ * Real.sqrt (∫ z, ‖g (t • z) - g z‖ ^ 2 ∂γ) := by
    filter_upwards [hev] with t ht
    set D : Lp ℂ 2 γ := (hgt2 t ht).toLp _ - hg2.toLp g
    have hDae : (D : (Fin N → ℂ) → ℂ) =ᵐ[γ] fun z => g (t • z) - g z := by
      filter_upwards [Lp.coeFn_sub ((hgt2 t ht).toLp _) (hg2.toLp g),
        (hgt2 t ht).coeFn_toLp, hg2.coeFn_toLp] with z h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hinner : inner ℂ Ψ D = -∫ z, conj (ψ z) * g z ∂γ := by
      rw [L2.inner_def]
      have hi1 : Integrable (fun z => conj (ψ z) * g (t • z)) γ :=
        (hψ.star).integrable_mul (hgt2 t ht)
      have hi2 : Integrable (fun z => conj (ψ z) * g z) γ := (hψ.star).integrable_mul hg2
      rw [integral_congr_ae (g := fun z => conj (ψ z) * g (t • z) - conj (ψ z) * g z),
        integral_sub hi1 hi2, hzero t ht, zero_sub]
      filter_upwards [hDae, hψ.coeFn_toLp] with z h1 h2
      rw [h1, h2, RCLike.inner_apply]
      ring
    have hDn : ‖D‖ = Real.sqrt (∫ z, ‖g (t • z) - g z‖ ^ 2 ∂γ) := by
      rw [← Real.sqrt_sq (norm_nonneg D), lpComplex_norm_sq]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hDae] with z hz
      rw [hz]
    rw [← hDn, ← norm_neg, ← hinner]
    exact norm_inner_le_norm Ψ D
  have hlim : Tendsto (fun t : ℝ => ‖Ψ‖ * Real.sqrt (∫ z, ‖g (t • z) - g z‖ ^ 2 ∂γ)) (𝓝[<] 1)
      (𝓝 0) := by
    simpa using (hF.sqrt).const_mul ‖Ψ‖
  exact norm_le_zero_iff.mp (ge_of_tendsto hlim hbound)

/-! ## Antisymmetrization in the area carrier -/

private theorem perm_mp {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun x : Fin N → ℂ => x ∘ σ) volume volume := by
  convert volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℂ) σ.symm using 1
  funext x
  ext i
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

/-- Relabelling of the particles as an isometry of the area carrier. -/
private def permArea {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Lp ℂ 2 (volume : Measure (Fin N → ℂ)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin N → ℂ)) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : Fin N → ℂ => x ∘ σ) (perm_mp σ)

private theorem permArea_ae {N : ℕ} (σ : Equiv.Perm (Fin N))
    (u : Lp ℂ 2 (volume : Measure (Fin N → ℂ))) {F : (Fin N → ℂ) → ℂ}
    (hu : (u : (Fin N → ℂ) → ℂ) =ᵐ[volume] F) :
    (permArea σ u : (Fin N → ℂ) → ℂ) =ᵐ[volume] fun x => F (x ∘ σ) := by
  have h1 : (permArea σ u : (Fin N → ℂ) → ℂ) =ᵐ[volume] (u : (Fin N → ℂ) → ℂ) ∘ (· ∘ σ) :=
    Lp.coeFn_compMeasurePreserving u (perm_mp σ)
  have h2 : (u : (Fin N → ℂ) → ℂ) ∘ (· ∘ σ) =ᵐ[volume] F ∘ (· ∘ σ) :=
    hu.comp_tendsto (perm_mp σ).quasiMeasurePreserving.tendsto_ae
  exact h1.trans h2

private theorem permArea_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N))
    (u : Lp ℂ 2 (volume : Measure (Fin N → ℂ))) :
    permArea σ (permArea τ u) = permArea (σ * τ) u := by
  apply Lp.ext
  have h1 := permArea_ae σ (permArea τ u) (permArea_ae τ u (Filter.EventuallyEq.refl _ _))
  have h2 := permArea_ae (σ * τ) u (Filter.EventuallyEq.refl _ _)
  refine h1.trans (h2.trans (ae_of_all _ fun x => ?_)).symm
  rfl

private theorem permArea_one {N : ℕ} (u : Lp ℂ 2 (volume : Measure (Fin N → ℂ))) :
    permArea 1 u = u := by
  apply Lp.ext
  refine (permArea_ae 1 u (Filter.EventuallyEq.refl _ _)).trans (ae_of_all _ fun x => ?_)
  rfl

private theorem inner_permArea {N : ℕ} (σ : Equiv.Perm (Fin N))
    (u v : Lp ℂ 2 (volume : Measure (Fin N → ℂ))) :
    inner ℂ (permArea σ u) v = inner ℂ u (permArea σ⁻¹ v) := by
  conv_lhs => rw [← permArea_one v, ← mul_inv_cancel σ, ← permArea_mul]
  exact (permArea σ).inner_map_map _ _

private theorem sign_mul_self_complex {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp

/-- The antisymmetrizer of the area carrier. -/
private def altArea (N : ℕ) :
    Lp ℂ 2 (volume : Measure (Fin N → ℂ)) →L[ℂ] Lp ℂ 2 (volume : Measure (Fin N → ℂ)) :=
  ((N.factorial : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin N),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) • (permArea σ).toContinuousLinearMap

private theorem altArea_apply {N : ℕ} (u : Lp ℂ 2 (volume : Measure (Fin N → ℂ))) :
    altArea N u = ((N.factorial : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • permArea σ u := by
  simp [altArea]

private theorem altArea_ae {N : ℕ} (u : Lp ℂ 2 (volume : Measure (Fin N → ℂ)))
    {F : (Fin N → ℂ) → ℂ} (hu : (u : (Fin N → ℂ) → ℂ) =ᵐ[volume] F) :
    (altArea N u : (Fin N → ℂ) → ℂ) =ᵐ[volume] fun x => ((N.factorial : ℂ)⁻¹) *
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * F (x ∘ σ) := by
  rw [altArea_apply]
  refine (Lp.coeFn_smul _ _).trans ?_
  have hsum : (↑(∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) • permArea σ u) :
      (Fin N → ℂ) → ℂ) =ᵐ[volume] fun x => ∑ σ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * F (x ∘ σ) := by
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    have hall : ∀ᵐ x ∂(volume : Measure (Fin N → ℂ)), ∀ σ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) • permArea σ u : Lp ℂ 2 volume) x =
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * F (x ∘ σ) := by
      rw [ae_all_iff]
      intro σ
      filter_upwards [Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) (permArea σ u),
        permArea_ae σ u hu] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [hall] with x hx
    exact Finset.sum_congr rfl fun σ _ => hx σ
  filter_upwards [hsum] with x hx
  rw [Pi.smul_apply, hx, smul_eq_mul]

private theorem inner_altArea {N : ℕ} (u v : Lp ℂ 2 (volume : Measure (Fin N → ℂ))) :
    inner ℂ (altArea N u) v = inner ℂ u (altArea N v) := by
  rw [altArea_apply, altArea_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum]
  simp only [inner_smul_left, inner_smul_right, inner_permArea, map_inv₀, map_natCast,
    map_intCast]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => by
    simp [Equiv.Perm.sign_inv]

/-- An almost-everywhere alternating vector is fixed by the antisymmetrizer. -/
private theorem altArea_eq_self {N : ℕ} (u : Lp ℂ 2 (volume : Measure (Fin N → ℂ)))
    {F : (Fin N → ℂ) → ℂ} (hu : (u : (Fin N → ℂ) → ℂ) =ᵐ[volume] F)
    (hF : ∀ (σ : Equiv.Perm (Fin N)) x, F (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * F x) :
    altArea N u = u := by
  apply Lp.ext
  filter_upwards [altArea_ae u hu, hu] with x h1 h2
  rw [h1, h2]
  simp_rw [hF, ← mul_assoc, sign_mul_self_complex, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  field_simp


private theorem palmNormalizedSlater_perm {N : ℕ} (k : Fin N → ℕ) (σ : Equiv.Perm (Fin N))
    (x : Fin N → ℂ) :
    palmNormalizedSlater k (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * palmNormalizedSlater k x := by
  have h : palmSlaterMatrix k (x ∘ σ) = (palmSlaterMatrix k x).submatrix σ id := by
    ext i j; rfl
  unfold palmNormalizedSlater
  rw [h, Matrix.det_permute, mul_div_assoc]

/-- The antisymmetrizer fixes the closed Slater span. -/
private theorem altArea_slater {N : ℕ} {s : Lp ℂ 2 (volume : Measure (Fin N → ℂ))}
    (hs : s ∈ palmAreaSlaterSpace N) : altArea N s = s := by
  set T := altArea N - ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (Fin N → ℂ)))
  have hle : palmAreaSlaterSpace N ≤ LinearMap.ker (T : Lp ℂ 2 (volume : Measure (Fin N → ℂ))
      →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Fin N → ℂ))) := by
    apply Submodule.topologicalClosure_minimal _ _ (T.isClosed_ker)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change T _ = 0
    simp only [T, sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    exact altArea_eq_self _ (memLp_palmNormalizedSlater _).coeFn_toLp
      fun σ x => palmNormalizedSlater_perm _ σ x
  have h := hle hs
  change T s = 0 at h
  simpa [T, sub_eq_zero] using h

private theorem halfWeight_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℂ) :
    palmGaussianHalfWeight (x ∘ σ) = palmGaussianHalfWeight x := by
  unfold palmGaussianHalfWeight
  congr 3
  exact Equiv.sum_comp σ (fun i => ‖x i‖ ^ 2)

private theorem halfWeight_eq_prod {N : ℕ} (x : Fin N → ℂ) :
    ((palmGaussianHalfWeight x : ℝ) : ℂ) = ∏ j, ((Real.exp (-‖x j‖ ^ 2 / 2) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_prod, ← Real.exp_sum, palmGaussianHalfWeight]
  congr 2
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  simp [neg_div]

/-- Half weight times a monomial determinant is a multiple of a normalized Slater wave. -/
private theorem halfWeight_mul_det_eq {N : ℕ} (k : Fin N → ℕ) (x : Fin N → ℂ) :
    ((palmGaussianHalfWeight x : ℝ) : ℂ) * (Matrix.of fun j i => x j ^ k i).det =
      ((Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ) /
        (∏ i, (((Real.sqrt Real.pi)⁻¹ / Real.sqrt ((k i).factorial) : ℝ) : ℂ)) *
        palmNormalizedSlater k x := by
  have hc : (∏ i, (((Real.sqrt Real.pi)⁻¹ / Real.sqrt ((k i).factorial) : ℝ) : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    have : 0 < Real.sqrt ((k i).factorial) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos _)
    have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    exact_mod_cast (by positivity : (0 : ℝ) < (Real.sqrt Real.pi)⁻¹ / Real.sqrt ((k i).factorial)).ne'
  have hN : ((Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos N)).ne'
  have hmat : palmSlaterMatrix k x = Matrix.of fun j i =>
      ((Real.exp (-‖x j‖ ^ 2 / 2) : ℝ) : ℂ) *
        ((((Real.sqrt Real.pi)⁻¹ / Real.sqrt ((k i).factorial) : ℝ) : ℂ) * x j ^ k i) := by
    ext j i
    simp only [palmSlaterMatrix, Matrix.of_apply, phi]
    push_cast; ring
  have hdet : (palmSlaterMatrix k x).det = ((palmGaussianHalfWeight x : ℝ) : ℂ) *
      ((∏ i, (((Real.sqrt Real.pi)⁻¹ / Real.sqrt ((k i).factorial) : ℝ) : ℂ)) *
        (Matrix.of fun j i => x j ^ k i).det) := by
    rw [hmat]
    rw [show (Matrix.of fun j i => ((Real.exp (-‖x j‖ ^ 2 / 2) : ℝ) : ℂ) *
        ((((Real.sqrt Real.pi)⁻¹ / Real.sqrt ((k i).factorial) : ℝ) : ℂ) * x j ^ k i)) =
        Matrix.of fun j i => ((Real.exp (-‖x j‖ ^ 2 / 2) : ℝ) : ℂ) *
          (Matrix.of fun j i => (((Real.sqrt Real.pi)⁻¹ / Real.sqrt ((k i).factorial) : ℝ) : ℂ) *
            x j ^ k i) j i from rfl, Matrix.det_mul_column, halfWeight_eq_prod]
    congr 1
    rw [show (Matrix.of fun j i => (((Real.sqrt Real.pi)⁻¹ / Real.sqrt ((k i).factorial) : ℝ) : ℂ) *
            x j ^ k i) = Matrix.of fun j i =>
          (((Real.sqrt Real.pi)⁻¹ / Real.sqrt ((k i).factorial) : ℝ) : ℂ) *
            (Matrix.of fun j i => x j ^ k i) j i from rfl, Matrix.det_mul_row]
  unfold palmNormalizedSlater
  rw [hdet]
  have key : ∀ a b P S : ℂ, P ≠ 0 → S ≠ 0 → a * b = S / P * (a * (P * b) / S) := by
    intro a b P S hP hS; field_simp
  exact key _ _ _ _ hc hN

/-- The antisymmetrization of a Gaussian-weighted monomial lies in the Slater span. -/
private theorem altArea_mono_mem {N : ℕ} (α : Fin N → ℕ)
    {a : Lp ℂ 2 (volume : Measure (Fin N → ℂ))}
    (ha : (a : (Fin N → ℂ) → ℂ) =ᵐ[volume]
      fun x => ((palmGaussianHalfWeight x : ℝ) : ℂ) * monoN α x) :
    altArea N a ∈ palmAreaSlaterSpace N := by
  classical
  have hae := altArea_ae a ha
  have hpt (x : Fin N → ℂ) : (∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (((palmGaussianHalfWeight (x ∘ σ) : ℝ) : ℂ) * monoN α (x ∘ σ))) =
      ((palmGaussianHalfWeight x : ℝ) : ℂ) * (Matrix.of fun j i => x j ^ α i).det := by
    rw [Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [halfWeight_perm]
    simp only [monoN, Function.comp_apply, Matrix.of_apply]
    ring
  by_cases hα : Function.Injective α
  · set s := Finset.univ.image α
    have hs : s.card = N := by
      rw [Finset.card_image_of_injective _ hα, Finset.card_univ, Fintype.card_fin]
    set k := s.orderEmbOfFin hs
    have hmem (i : Fin N) : α i ∈ Set.range k := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem α (Finset.mem_univ i))
    choose τf hτf using hmem
    have hτinj : Function.Injective τf := fun i j h => hα (by rw [← hτf i, ← hτf j, h])
    set τ := Equiv.ofBijective τf (Finite.injective_iff_bijective.mp hτinj)
    have hdet (x : Fin N → ℂ) : (Matrix.of fun j i => x j ^ α i).det =
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * (Matrix.of fun j i => x j ^ (k : Fin N → ℕ) i).det := by
      rw [← Matrix.det_permute']
      congr 1
      ext j i
      simp only [Matrix.submatrix_apply, Matrix.of_apply, id, τ, Equiv.ofBijective_apply, hτf]
    set C := ((Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ) /
        (∏ i, (((Real.sqrt Real.pi)⁻¹ / Real.sqrt (((k : Fin N → ℕ) i).factorial) : ℝ) : ℂ))
    have heq : altArea N a = (((N.factorial : ℂ)⁻¹) * ((Equiv.Perm.sign τ : ℤ) : ℂ) * C) •
        palmNormalizedSlaterLp (k : Fin N → ℕ) := by
      apply Lp.ext
      filter_upwards [hae, Lp.coeFn_smul (((N.factorial : ℂ)⁻¹) * ((Equiv.Perm.sign τ : ℤ) : ℂ) * C)
        (palmNormalizedSlaterLp (k : Fin N → ℕ)),
        (memLp_palmNormalizedSlater (k : Fin N → ℕ)).coeFn_toLp] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul]
      rw [show (palmNormalizedSlaterLp (k : Fin N → ℕ) : (Fin N → ℂ) → ℂ) x =
        palmNormalizedSlater (k : Fin N → ℕ) x from h3, hpt, hdet]
      have := halfWeight_mul_det_eq (k : Fin N → ℕ) x
      change _ = C * _ at this
      linear_combination ((N.factorial : ℂ)⁻¹ * ((Equiv.Perm.sign τ : ℤ) : ℂ)) * this
    rw [heq]
    exact Submodule.smul_mem _ _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩))
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, α i = α j ∧ i ≠ j := by
      simp only [Function.Injective, not_forall] at hα
      obtain ⟨i, j, h, hne⟩ := hα
      exact ⟨i, j, h, hne⟩
    have hz : altArea N a = 0 := by
      apply Lp.ext
      filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume : Measure (Fin N → ℂ))] with x h1 h2
      rw [h1, h2, hpt, Matrix.det_zero_of_column_eq hne (fun l => by simp [hij]), mul_zero,
        mul_zero, Pi.zero_apply]
    rw [hz]
    exact Submodule.zero_mem _

private theorem palmGroundArea_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℂ) :
    palmGroundArea N (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * palmGroundArea N x := by
  have hmat : orbitalMatrix 1 N (x ∘ σ) = (orbitalMatrix 1 N x).submatrix σ id := by
    ext i j; rfl
  unfold palmGroundArea
  rw [hmat, Matrix.det_permute, mul_div_assoc]

/-- **The Gaussian–Slater bridge.** For an alternating ground test, the area
Slater residual is at most the Gaussian holomorphic residual. -/
theorem palmGaussianSlaterBridge_holds : PalmGaussianSlaterBridge := by
  intro n f c v hv
  set A := palmGaussianToArea (n + 1)
  set S := palmAreaSlaterSpace (n + 1)
  set H := palmProductHolomorphicSpace (n + 1)
  set u := A v
  have hu := palmGaussianToArea_groundTest hv
  -- the area wave is alternating
  have hualt : altArea (n + 1) u = u := by
    refine altArea_eq_self u hu fun σ x => ?_
    rw [palmGroundArea_perm, ofTuple_comp_perm]
    ring
  set ψa := u - S.starProjection u
  have hψaS : ψa ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal u
  have hψalt : altArea (n + 1) ψa = ψa := by
    simp only [ψa, map_sub, hualt, altArea_slater (S.starProjection_apply_mem u)]
  set ψ := A.symm ψa
  -- orthogonality to the holomorphic monomials
  have hmono (α : Fin (n + 1) → ℕ) : ∫ z, conj ((ψ : (Fin (n + 1) → ℂ) → ℂ) z) * monoN α z ∂palmGaussianReference (n + 1) = 0 := by
    set m : Lp ℂ 2 (palmGaussianReference (n + 1)) := (memLp_monoN α).toLp _
    have ha : ((A m : Lp ℂ 2 (volume : Measure (Fin (n + 1) → ℂ))) : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[volume]
        fun x => ((palmGaussianHalfWeight x : ℝ) : ℂ) * monoN α x := by
      filter_upwards [palmGaussianToArea_ae m,
        ae_gaussianReference_iff.mp (memLp_monoN α).coeFn_toLp] with x h1 h2
      rw [h1, h2]
    have hin : inner ℂ ψa (A m) = 0 := by
      rw [← hψalt, inner_altArea]
      exact Submodule.inner_left_of_mem_orthogonal (altArea_mono_mem α ha) hψaS
    have hin2 : inner ℂ ψ m = 0 := by
      rw [← A.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      exact hin
    rw [L2.inner_def] at hin2
    rw [← hin2]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_monoN α).coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply]
    ring
  -- orthogonality to the holomorphic sector
  have hH : ∀ h ∈ H, inner ℂ ψ h = 0 := by
    intro h hh
    have hle : H ≤ (ℂ ∙ ψ)ᗮ := by
      apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
      apply Submodule.span_le.mpr
      rintro x ⟨g, hg, hxg⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, L2.inner_def]
      have hg2 : MemLp g 2 (palmGaussianReference (n + 1)) := (Lp.memLp x).ae_eq hxg
      rw [← integral_entire_eq_zero_of_mono (Lp.memLp ψ) hmono hg hg2]
      refine integral_congr_ae ?_
      filter_upwards [hxg] with z hz
      rw [hz, RCLike.inner_apply]
      ring
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hh)
  -- Pythagoras
  have hv : v = ψ + A.symm (S.starProjection u) := by
    rw [← map_add, sub_add_cancel]
    exact (A.symm_apply_apply v).symm
  have hdecomp : v - H.starProjection v = ψ + (A.symm (S.starProjection u) - H.starProjection v) := by
    rw [sub_eq_iff_eq_add]
    conv_lhs => rw [hv]
    abel
  have horth : inner ℂ ψ (A.symm (S.starProjection u) - H.starProjection v) = 0 := by
    rw [inner_sub_right, hH _ (H.starProjection_apply_mem v), sub_zero,
      ← A.inner_map_map, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    exact Submodule.inner_left_of_mem_orthogonal (S.starProjection_apply_mem u) hψaS
  have hsq : ‖v - H.starProjection v‖ ^ 2 =
      ‖ψ‖ ^ 2 + ‖A.symm (S.starProjection u) - H.starProjection v‖ ^ 2 := by
    rw [hdecomp, @norm_add_sq ℂ, horth]
    simp
  have hψn : ‖ψ‖ = ‖u - S.starProjection u‖ := A.symm.norm_map ψa
  rw [← hψn]
  have h2 : ‖ψ‖ ^ 2 ≤ ‖v - H.starProjection v‖ ^ 2 := by
    rw [hsq]; nlinarith [sq_nonneg ‖A.symm (S.starProjection u) - H.starProjection v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2


/-! ## Reductions after the bridge -/

/-- The finite (4.7)+(4.8) family from the projection estimate alone. -/
theorem palmFiniteIntrinsicFamily_of_groundProjection (hproj : PalmGaussianGroundProjection) :
    PalmFiniteIntrinsicFamily :=
  palmFiniteIntrinsicFamily_of_projection hproj palmGaussianSlaterBridge_holds

/-- The finite single-hole (4.9) family from the projection estimate alone. -/
theorem palmFiniteHoleFamily_of_groundProjection (hproj : PalmGaussianGroundProjection) :
    PalmFiniteHoleFamily :=
  palmFiniteHoleFamily_of_projection hproj palmGaussianSlaterBridge_holds

/-- Reduction of the four P5 targets to the projection estimate and the limit
transfer; the Slater bridge is proved. This is a reduction theorem only. -/
theorem p5Targets_of_projection_transfer (hproj : PalmGaussianGroundProjection)
    (htransfer : PalmFiniteToPalmTransfer) :
    P5Intrinsic ∧ P5Dipole ∧ P5ForceSupport ∧ FixedSpace :=
  p5Targets_of_palmAssemblyOpen hproj palmGaussianSlaterBridge_holds htransfer

open Ginibre.ConfSpace (measurable_ofTuple)
open GinibrePalm (palmLaw)
open Ginibre.Dyn.RelativeForm (RelDom relativeForm occDer forceLp)
open private deletionSlot_aemeasurable deletionSquare_count_bound deletionSlot_nonneg
  from Ginibre.Fluct.PalmGapLimit

/-! ## Splitting the finite-to-Palm transfer -/

/-- The finite occurrence (gradient) energy of a statistic on `n + 1` labelled points. -/
def palmFiniteGradEnergy (F : Conf → ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin (n + 1), ∫ x, ‖gradient (fun z => F (ofTuple (Function.update x i z))) (x i)‖ ^ 2
    ∂shiftedFiniteLaw 1 (n + 1)

/-- A measurable local statistic with polynomial window-count growth whose
labelled finite restrictions satisfy the regularity hypotheses of the finite
families. The gradient obeys the same count bound. -/
structure PalmLocalTupleStat (F : Conf → ℝ) (B : Set ℂ) (C : ℝ) (d : ℕ) : Prop where
  measurableSet : MeasurableSet B
  isBounded : Bornology.IsBounded B
  measurable : Measurable F
  local_eq : ∀ ξ η : Conf, ξ.toMeasure.restrict B = η.toMeasure.restrict B → F ξ = F η
  const_nonneg : 0 ≤ C
  count_bound : ∀ ξ, |F ξ| ≤ C * (1 + (ξ.toMeasure B).toReal) ^ d
  contDiff : ∀ n : ℕ, ContDiff ℝ 1 (fun x : Fin (n + 1) → ℂ => F (ofTuple x))
  gradient_bound : ∀ (n : ℕ) (x : Fin (n + 1) → ℂ) (i : Fin (n + 1)),
    ‖gradient (fun z => F (ofTuple (Function.update x i z))) (x i)‖ ≤
      C * (1 + ((ofTuple x).toMeasure B).toReal) ^ d
  dbar_memLp : ∀ (n : ℕ) (c : ℝ) (i : Fin (n + 1)),
    MemLp (palmGaussianGroundDbar (fun x => F (ofTuple x)) c i) 2 (palmGaussianReference (n + 1))
  deletion_local : ∀ (n : ℕ) (x : Fin (n + 1) → ℂ) (i : Fin (n + 1)), x i ∉ B →
    F (ofTuple x) = F (ofTuple (x ∘ i.succAbove))

/-- (a) Every compact factorial span vector has a local tuple representative
with a uniform count bound. -/
def PalmCompactLocalRepresentation : Prop :=
  ∀ u ∈ (Submodule.span ℝ compactFactorialVectors : Set RelDom),
    ∃ (F : Conf → ℝ) (B : Set ℂ) (C : ℝ) (d : ℕ),
      PalmLocalTupleStat F B C d ∧ relativeForm.incl u =ᵐ[palmLaw] F

/-- (b) Occurrence-energy limit on compact factorial tests: the finite gradient
energies of a local tuple representative converge to the squared occurrence
derivative. -/
def PalmLocalOccurrenceEnergyLimit : Prop :=
  ∀ v ∈ (Submodule.span ℝ compactFactorialVectors : Set RelDom),
    ∀ (F : Conf → ℝ) (B : Set ℂ) (C : ℝ) (d : ℕ),
    PalmLocalTupleStat F B C d → relativeForm.incl v =ᵐ[palmLaw] F →
      Tendsto (fun n => palmFiniteGradEnergy F n) atTop (𝓝 (‖occDer v‖ ^ 2))

/-- (c) Full pole-pairing limit on compact factorial tests: the finite reciprocal
pairings of a local tuple representative converge, in squared modulus, to the pinned force pairings.
This contains the inner-disk and circle adapters, the radius limit and the
interchange of limits. -/
def PalmPolePairingLimit : Prop :=
  ∀ v ∈ (Submodule.span ℝ compactFactorialVectors : Set RelDom),
    ∀ (F : Conf → ℝ) (B : Set ℂ) (C : ℝ) (d : ℕ),
    PalmLocalTupleStat F B C d → relativeForm.incl v =ᵐ[palmLaw] F →
      Tendsto (fun n => ‖∫ x, (∑ i : Fin (n + 1), (x i)⁻¹) * ((F (ofTuple x) : ℝ) : ℂ)
          ∂shiftedFiniteLaw 1 (n + 1)‖ ^ 2) atTop
        (𝓝 (inner ℝ (forceLp 1) (relativeForm.incl v) ^ 2 +
          inner ℝ (forceLp Complex.I) (relativeForm.incl v) ^ 2))

/-- (d) Local first-mode approximation: every first-mode Gaussian span vector is
a graph-norm limit of compact factorial span vectors with local tuple
representatives whose labelled restrictions satisfy the first-harmonic rotation
identity. -/
def PalmFirstModeLocalApproximation : Prop :=
  ∀ u ∈ (Submodule.span ℝ palmFirstModeGaussianVectors : Set RelDom),
    ∃ v : ℕ → RelDom, Tendsto v atTop (𝓝 u) ∧ ∀ m,
      v m ∈ (Submodule.span ℝ compactFactorialVectors : Set RelDom) ∧
      ∃ (F : Conf → ℝ) (B : Set ℂ) (C : ℝ) (d : ℕ),
      PalmLocalTupleStat F B C d ∧ relativeForm.incl (v m) =ᵐ[palmLaw] F ∧
      ∀ (n : ℕ) (a : Circle) (x : Fin (n + 1) → ℂ),
        F (ofTuple (fun i => rotIso a (x i))) + F (ofTuple (fun i => rotIso a⁻¹ (x i))) =
          2 * (a : ℂ).re * F (ofTuple x)

/-! ### Proved parts of the transfer -/

private theorem tuple_count_le {n : ℕ} {B : Set ℂ} (hB : MeasurableSet B)
    (x : Fin (n + 1) → ℂ) : ((ofTuple x).toMeasure B).toReal ≤ (n + 1 : ℝ) := by
  classical
  rw [Ginibre.ConfSpace.ofTuple_toMeasure, Ginibre.ConfSpace.conf_apply_eq_card x hB,
    ENNReal.toReal_natCast]
  have hx : (Finset.univ.filter (fun i : Fin (n + 1) => x i ∈ B)).card ≤ n + 1 := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1))) (fun i => x i ∈ B)
  exact_mod_cast hx

namespace PalmLocalTupleStat

variable {F : Conf → ℝ} {B : Set ℂ} {C : ℝ} {d : ℕ}

theorem tuple_bound (h : PalmLocalTupleStat F B C d) (n : ℕ) (x : Fin (n + 1) → ℂ) :
    |F (ofTuple x)| ≤ C * (1 + (n + 1 : ℝ)) ^ d := by
  refine (h.count_bound _).trans ?_
  have := tuple_count_le h.measurableSet x
  have := h.const_nonneg
  gcongr

theorem measurable_tuple (h : PalmLocalTupleStat F B C d) (n : ℕ) :
    Measurable (fun x : Fin (n + 1) → ℂ => F (ofTuple x)) :=
  h.measurable.comp (measurable_ofTuple _)

theorem integrable_tuple (h : PalmLocalTupleStat F B C d) (n : ℕ) :
    Integrable (fun x : Fin (n + 1) → ℂ => F (ofTuple x)) (shiftedFiniteLaw 1 (n + 1)) :=
  memLp_one_iff_integrable.mp (MemLp.of_bound (h.measurable_tuple n).aestronglyMeasurable _
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h.tuple_bound n x))

theorem memLp_wave (h : PalmLocalTupleStat F B C d) (n : ℕ) (c : ℝ) :
    MemLp (fun x : Fin (n + 1) → ℂ => ((F (ofTuple x) - c : ℝ) : ℂ)) 2
      (shiftedFiniteLaw 1 (n + 1)) := by
  refine MemLp.of_bound (Complex.continuous_ofReal.measurable.comp
    ((h.measurable_tuple n).sub_const c)).aestronglyMeasurable (C * (1 + (n + 1 : ℝ)) ^ d + |c|)
    (ae_of_all _ fun x => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (abs_sub _ _).trans (by linarith [h.tuple_bound n x])

private theorem memLp_groundArea (N : ℕ) : MemLp (palmGroundArea N) 2 volume :=
  memLp_palmNormalizedSlater (fun j : Fin N => 1 + j.val)

theorem memLp_areaWave (h : PalmLocalTupleStat F B C d) (n : ℕ) (c : ℝ) :
    MemLp (fun x : Fin (n + 1) → ℂ => ((F (ofTuple x) - c : ℝ) : ℂ) * palmGroundArea (n + 1) x) 2
      volume := by
  have hm : AEStronglyMeasurable (fun x : Fin (n + 1) → ℂ =>
      ((F (ofTuple x) - c : ℝ) : ℂ) * palmGroundArea (n + 1) x) volume :=
    (Complex.continuous_ofReal.measurable.comp ((h.measurable_tuple n).sub_const c)).aestronglyMeasurable.mul
      (memLp_groundArea (n + 1)).aestronglyMeasurable
  refine (memLp_groundArea (n + 1)).of_le_mul hm (c := C * (1 + (n + 1 : ℝ)) ^ d + |c|)
    (ae_of_all _ fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact (abs_sub _ _).trans (by linarith [h.tuple_bound n x])

theorem integrable_deletion (h : PalmLocalTupleStat F B C d) (n : ℕ) :
    Integrable (palmWindowDeletionSquare B F) (shiftedFiniteLaw 1 (n + 1)) := by
  have hmeas : AEStronglyMeasurable (palmWindowDeletionSquare B F) (shiftedFiniteLaw 1 (n + 1)) := by
    change AEStronglyMeasurable (fun x => ∑ i : Fin (n + 1), palmWindowDeletionSlot B F i x) _
    rw [← Finset.sum_fn]
    exact Finset.aestronglyMeasurable_sum _ fun i _ =>
      (deletionSlot_aemeasurable h.measurableSet (h.measurable.comp (measurable_ofTuple _)).aemeasurable
        (h.measurable.comp (measurable_ofTuple _)).aemeasurable i).aestronglyMeasurable
  refine (integrable_const (4 * C ^ 2 * (1 + (n + 1 : ℝ)) ^ (2 * d + 1))).mono' hmeas
    (ae_of_all _ fun x => ?_)
  have hnn : 0 ≤ palmWindowDeletionSquare B F x := Finset.sum_nonneg
    fun i _ => deletionSlot_nonneg (B := B) (f := F) i x
  rw [Real.norm_of_nonneg hnn]
  refine (deletionSquare_count_bound h.measurableSet h.const_nonneg d h.count_bound x).trans ?_
  have := tuple_count_le h.measurableSet x
  have := h.const_nonneg
  gcongr

end PalmLocalTupleStat

/-- Centered second moment on a probability space. -/
private theorem integral_centered_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {G : α → ℝ} (hG : MemLp G 2 μ) :
    ∫ x, (G x - ∫ y, G y ∂μ) ^ 2 ∂μ = ∫ x, G x ^ 2 ∂μ - (∫ y, G y ∂μ) ^ 2 := by
  have hi : Integrable G μ := hG.integrable one_le_two
  have hi2 : Integrable (fun x => G x ^ 2) μ := hG.integrable_sq
  set m := ∫ y, G y ∂μ
  have : (fun x => (G x - m) ^ 2) = fun x => G x ^ 2 - 2 * m * G x + m ^ 2 := by
    funext x; ring
  have hi3 : Integrable (fun x => G x ^ 2 - 2 * m * G x) μ := hi2.sub (hi.const_mul _)
  rw [this, integral_add hi3 (integrable_const _), integral_sub hi2 (hi.const_mul _),
    integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul]
  ring

/-- The real Palm L² norm of a vector with a square-integrable representative. -/
private theorem palm_norm_sq_of_ae {f : Lp ℝ 2 palmLaw} {G : Conf → ℝ}
    (hf : (f : Conf → ℝ) =ᵐ[palmLaw] G) : ‖f‖ ^ 2 = ∫ ξ, G ξ ^ 2 ∂palmLaw := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf] with ξ h
  rw [h, real_inner_eq_re_inner, RCLike.inner_apply]
  simp [sq]

private theorem palm_centered_norm_sq {f : Lp ℝ 2 palmLaw} {G : Conf → ℝ}
    (hf : (f : Conf → ℝ) =ᵐ[palmLaw] G) :
    ‖f - Lp.const 2 palmLaw (∫ η, f η ∂palmLaw)‖ ^ 2 =
      ∫ ξ, G ξ ^ 2 ∂palmLaw - (∫ ξ, G ξ ∂palmLaw) ^ 2 := by
  have hG : MemLp G 2 palmLaw := (Lp.memLp f).ae_eq hf
  have hm : ∫ η, f η ∂palmLaw = ∫ η, G η ∂palmLaw := integral_congr_ae hf
  rw [palm_norm_sq_of_ae (G := fun ξ => G ξ - ∫ η, G η ∂palmLaw), integral_centered_sq hG]
  filter_upwards [Lp.coeFn_sub f (Lp.const 2 palmLaw (∫ η, f η ∂palmLaw)), hf,
    Lp.coeFn_const (p := 2) (μ := palmLaw) (∫ η, f η ∂palmLaw)] with ξ h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, hm]
  rfl

namespace PalmLocalTupleStat

variable {F : Conf → ℝ} {B : Set ℂ} {C : ℝ} {d : ℕ}

theorem memLp_tuple (h : PalmLocalTupleStat F B C d) (n : ℕ) :
    MemLp (fun x : Fin (n + 1) → ℂ => F (ofTuple x)) 2 (shiftedFiniteLaw 1 (n + 1)) :=
  MemLp.of_bound (h.measurable_tuple n).aestronglyMeasurable _
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h.tuple_bound n x)

/-- The finite slot energy of a local tuple statistic is one quarter of its
finite gradient energy. -/
theorem dbar_energy (h : PalmLocalTupleStat F B C d) (n : ℕ) (c : ℝ) :
    (∑ i : Fin (n + 1), ∫ x, ‖palmGaussianGroundDbar (fun x => F (ofTuple x)) c i x‖ ^ 2
      ∂palmGaussianReference (n + 1)) = (1 / 4 : ℝ) * palmFiniteGradEnergy F n := by
  have := palmDbar_ground_sum_energy (fun x : Fin (n + 1) → ℂ => F (ofTuple x))
    ((h.contDiff n).differentiable one_ne_zero) c
  simpa only [palmGaussianGroundDbar, palmGaussianGroundTest, palmFiniteGradEnergy] using this

/-- Finite (4.7)+(4.8) bound for a local tuple statistic, from the finite family. -/
theorem finite_intrinsic (h : PalmLocalTupleStat F B C d) (hfam : PalmFiniteIntrinsicFamily)
    (n : ℕ) :
    (∫ x, (F (ofTuple x) - ∫ y, F (ofTuple y) ∂shiftedFiniteLaw 1 (n + 1)) ^ 2
        ∂shiftedFiniteLaw 1 (n + 1)) ≤
      (1 / 2 : ℝ) * palmFiniteGradEnergy F n +
        2 * (palmOrbitalTailMass B (n + 1) *
          ∫ x, palmWindowDeletionSquare B F x ∂shiftedFiniteLaw 1 (n + 1)) := by
  set c := ∫ y, F (ofTuple y) ∂shiftedFiniteLaw 1 (n + 1)
  have hb := hfam n B h.measurableSet h.isBounded F (h.contDiff n) (h.integrable_tuple n)
    (h.dbar_memLp n c) (h.deletion_local n) (h.integrable_deletion n)
    ((h.memLp_wave n c).toLp _) ((h.memLp_areaWave n c).toLp _)
    (h.memLp_wave n c).coeFn_toLp (h.memLp_areaWave n c).coeFn_toLp
  rw [h.dbar_energy n c] at hb
  linarith

/-- The centered finite variances converge to the Palm variance. -/
theorem variance_tendsto (h : PalmLocalTupleStat F B C d) :
    Tendsto (fun n : ℕ => ∫ x, (F (ofTuple x) - ∫ y, F (ofTuple y) ∂shiftedFiniteLaw 1 (n + 1)) ^ 2
        ∂shiftedFiniteLaw 1 (n + 1)) atTop
      (𝓝 ((∫ ξ, F ξ ^ 2 ∂palmLaw) - (∫ ξ, F ξ ∂palmLaw) ^ 2)) := by
  have hv := (palmLocalRealVariance_tendsto h.measurableSet h.isBounded h.measurable h.local_eq
    h.const_nonneg d h.count_bound).comp (tendsto_add_atTop_nat 1)
  refine hv.congr fun n => ?_
  simp only [Function.comp_apply]
  exact (integral_centered_sq (h.memLp_tuple n)).symm

/-- The finite second moments converge to the Palm second moment. -/
theorem sq_tendsto (h : PalmLocalTupleStat F B C d) :
    Tendsto (fun n : ℕ => ∫ x, F (ofTuple x) ^ 2 ∂shiftedFiniteLaw 1 (n + 1)) atTop
      (𝓝 (∫ ξ, F ξ ^ 2 ∂palmLaw)) := by
  have h2 := palmLocalRealIntegral_tendsto h.measurableSet h.isBounded (f := fun ξ => F ξ ^ 2)
    (h.measurable.pow_const _) (fun ξ η he => by rw [h.local_eq ξ η he]) (C := C ^ 2)
    (sq_nonneg C) (d * 2) (by
      intro ξ
      have hh := pow_le_pow_left₀ (abs_nonneg _) (h.count_bound ξ) 2
      simpa only [sq_abs, mul_pow, pow_mul, abs_of_nonneg (sq_nonneg (F ξ))] using hh)
  exact h2.comp (tendsto_add_atTop_nat 1)

/-- The (4.8) error vanishes along the finite sequence. -/
theorem error_tendsto (h : PalmLocalTupleStat F B C d) :
    Tendsto (fun n => palmOrbitalTailMass B (n + 1) *
      ∫ x, palmWindowDeletionSquare B F x ∂shiftedFiniteLaw 1 (n + 1)) atTop (𝓝 0) :=
  tendsto_palmDeletion_error h.measurableSet h.isBounded h.measurable h.const_nonneg d
    h.count_bound

/-- The finite rotation identity of a first-harmonic tuple statistic, in L². -/
theorem finite_rotation (h : PalmLocalTupleStat F B C d) (n : ℕ)
    (hrot : ∀ (a : Circle) (x : Fin (n + 1) → ℂ),
      F (ofTuple (fun i => rotIso a (x i))) + F (ofTuple (fun i => rotIso a⁻¹ (x i))) =
        2 * (a : ℂ).re * F (ofTuple x))
    (a : Circle) :
    palmFiniteRotate (n + 1) a ((h.memLp_wave n 0).toLp _) +
        palmFiniteRotate (n + 1) a⁻¹ ((h.memLp_wave n 0).toLp _) =
      ((2 * (a : ℂ).re : ℝ) : ℂ) • (h.memLp_wave n 0).toLp _ := by
  set w := (h.memLp_wave n 0).toLp _
  have hw := (h.memLp_wave n 0).coeFn_toLp
  have hrw (b : Circle) : (palmFiniteRotate (n + 1) b w : (Fin (n + 1) → ℂ) → ℂ)
      =ᵐ[shiftedFiniteLaw 1 (n + 1)]
        fun x => ((F (ofTuple (fun i => rotIso b (x i))) - 0 : ℝ) : ℂ) := by
    have h1 := Lp.coeFn_compMeasurePreserving w (measurePreserving_palmFinite_rotation (n + 1) b)
    have h2 := hw.comp_tendsto
      (measurePreserving_palmFinite_rotation (n + 1) b).quasiMeasurePreserving.tendsto_ae
    exact h1.trans h2
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (palmFiniteRotate (n + 1) a w) (palmFiniteRotate (n + 1) a⁻¹ w),
    hrw a, hrw a⁻¹, Lp.coeFn_smul (((2 * (a : ℂ).re : ℝ) : ℂ)) w, hw] with x h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, h3, h4, Pi.smul_apply, h5, smul_eq_mul, sub_zero, sub_zero,
    sub_zero, ← Complex.ofReal_add, hrot a x, ← Complex.ofReal_mul]

/-- Finite single-hole (4.9) bound for a first-harmonic local tuple statistic. -/
theorem finite_hole (h : PalmLocalTupleStat F B C d) (hfam : PalmFiniteHoleFamily) (n : ℕ)
    (hrot : ∀ (a : Circle) (x : Fin (n + 1) → ℂ),
      F (ofTuple (fun i => rotIso a (x i))) + F (ofTuple (fun i => rotIso a⁻¹ (x i))) =
        2 * (a : ℂ).re * F (ofTuple x)) :
    (∫ x, F (ofTuple x) ^ 2 ∂shiftedFiniteLaw 1 (n + 1)) ≤
      (1 / 4 : ℝ) * palmFiniteGradEnergy F n +
        ‖∫ x, (∑ i : Fin (n + 1), (x i)⁻¹) * ((F (ofTuple x) : ℝ) : ℂ)
          ∂shiftedFiniteLaw 1 (n + 1)‖ ^ 2 +
        palmOrbitalTailMass B (n + 1) *
          ∫ x, palmWindowDeletionSquare B F x ∂shiftedFiniteLaw 1 (n + 1) := by
  have hb := hfam n B h.measurableSet h.isBounded F 0 (h.contDiff n) (h.dbar_memLp n 0)
    (h.deletion_local n) (h.integrable_deletion n)
    ((h.memLp_wave n 0).toLp _) ((h.memLp_areaWave n 0).toLp _)
    (h.memLp_wave n 0).coeFn_toLp (h.memLp_areaWave n 0).coeFn_toLp
    (h.finite_rotation n hrot)
  rw [h.dbar_energy n 0] at hb
  simpa only [sub_zero] using hb

end PalmLocalTupleStat

/-- The compact intrinsic estimate from the finite family and the two open
limit inputs (local representation, occurrence-energy limit). The variance and
error limits are proved. -/
theorem p5CompactIntrinsic_of_split (hfam : PalmFiniteIntrinsicFamily)
    (hrep : PalmCompactLocalRepresentation) (hen : PalmLocalOccurrenceEnergyLimit) :
    P5CompactIntrinsic := by
  intro u hu
  obtain ⟨F, B, C, d, h, hv⟩ := hrep u hu
  rw [palm_centered_norm_sq hv]
  have hlim := ((hen u hu F B C d h hv).const_mul (1 / 2 : ℝ)).add (h.error_tendsto.const_mul 2)
  rw [mul_zero, add_zero] at hlim
  exact le_of_tendsto_of_tendsto' h.variance_tendsto hlim (h.finite_intrinsic hfam)

/-- The Gaussian first-mode hole bound from the finite family and the three
open limit inputs (local approximation, occurrence-energy limit, pole pairing). -/
theorem p5GaussianHarmonicHoleBound_of_split (hfam : PalmFiniteHoleFamily)
    (happ : PalmFirstModeLocalApproximation) (hen : PalmLocalOccurrenceEnergyLimit)
    (hpole : PalmPolePairingLimit) : P5GaussianHarmonicHoleBound := by
  intro u hu
  obtain ⟨v, hvlim, hrep⟩ := happ u hu
  let Φ : RelDom → ℝ := fun w => (1 / 2 : ℝ) * ‖occDer w‖ ^ 2 -
    (2 * ‖relativeForm.incl w‖ ^ 2 - 2 * ((inner ℝ (forceLp 1) (relativeForm.incl w)) ^ 2 +
      (inner ℝ (forceLp Complex.I) (relativeForm.incl w)) ^ 2))
  have hΦ : Continuous Φ := by
    refine ((occDer.continuous.norm.pow 2).const_mul _).sub ?_
    refine ((relativeForm.incl.continuous.norm.pow 2).const_mul _).sub ?_
    exact (((continuous_const.inner relativeForm.incl.continuous).pow 2).add
      ((continuous_const.inner relativeForm.incl.continuous).pow 2)).const_mul _
  have hm (m : ℕ) : 0 ≤ Φ (v m) := by
    obtain ⟨hvm, F, B, C, d, h, hval, hrot⟩ := hrep m
    have hsq := h.sq_tendsto
    rw [← palm_norm_sq_of_ae hval] at hsq
    have hlim := (((hen (v m) hvm F B C d h hval).const_mul (1 / 4 : ℝ)).add
      (hpole (v m) hvm F B C d h hval)).add h.error_tendsto
    rw [add_zero] at hlim
    have hle := le_of_tendsto_of_tendsto' hsq hlim fun n => h.finite_hole hfam n (hrot n)
    simp only [Φ]
    linarith
  have hlimΦ := (hΦ.tendsto u).comp hvlim
  have := ge_of_tendsto hlimΦ (Eventually.of_forall hm)
  simp only [Φ] at this
  linarith

/-- Reduction of the transfer to the four open inputs (a)–(d). -/
theorem palmFiniteToPalmTransfer_of_split (hrep : PalmCompactLocalRepresentation)
    (hen : PalmLocalOccurrenceEnergyLimit) (hpole : PalmPolePairingLimit)
    (happ : PalmFirstModeLocalApproximation) : PalmFiniteToPalmTransfer :=
  fun hfam hhole => ⟨p5CompactIntrinsic_of_split hfam hrep hen,
    p5GaussianHarmonicHoleBound_of_split hhole happ hen hpole⟩


/-- Reduction of the four P5 targets to the projection estimate and the four
open limit inputs (a)–(d) of the split transfer. This is a reduction theorem only. -/
theorem p5Targets_of_projection_split (hproj : PalmGaussianGroundProjection)
    (hrep : PalmCompactLocalRepresentation) (hen : PalmLocalOccurrenceEnergyLimit)
    (hpole : PalmPolePairingLimit) (happ : PalmFirstModeLocalApproximation) :
    P5Intrinsic ∧ P5Dipole ∧ P5ForceSupport ∧ FixedSpace :=
  p5Targets_of_projection_transfer hproj (palmFiniteToPalmTransfer_of_split hrep hen hpole happ)

open private palmGaussianArea_isFinite from Ginibre.Fluct.PalmGapLimit
open private exists_tuple_bump spatialCut contDiff_spatialCut spatialCut_eq_one spatialCut_eq_zero
  norm_fderiv_spatialCut_le from Ginibre.Fluct.PalmGaussianMembership
open private palmDbar_mul from Ginibre.Fluct.PalmGapResidual
open private monoFun mono eval_mono single_smul_mono create_mono palmDbar_eval_mono palmDbar_add
  palmDbar_smul from Ginibre.Fluct.PalmGapEstimates

/-! ## The projection estimate (4.7) -/

/-! ### One-variable conjugated creation identity -/

private theorem conj_eval_contDiff (x : PalmGaussianPolynomial) :
    ContDiff ℝ 1 (fun w => conj (palmPolynomialEval x w)) :=
  Complex.conjCLE.contDiff.comp (palmPolynomialEval_contDiff x)

/-- Conjugated creation: `conj (create x) = z * conj x - ∂̄ (conj x)`. -/
private theorem conj_eval_create (x : PalmGaussianPolynomial) (z : ℂ) :
    conj (palmPolynomialEval (palmPolynomialCreate x) z) =
      z * conj (palmPolynomialEval x z) - palmDbar (fun w => conj (palmPolynomialEval x w)) z := by
  induction x using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero, Pi.zero_apply, mul_zero, zero_sub]
    simp [palmDbar]
  | add a b ha hb =>
    have hfa := (conj_eval_contDiff a).differentiable one_ne_zero z
    have hfb := (conj_eval_contDiff b).differentiable one_ne_zero z
    have hsum : (fun w => conj (palmPolynomialEval (a + b) w)) =
        (fun w => conj (palmPolynomialEval a w)) + fun w => conj (palmPolynomialEval b w) := by
      funext w; simp
    rw [map_add, map_add, Pi.add_apply, map_add, ha, hb, hsum, palmDbar_add hfa hfb, map_add,
      Pi.add_apply, map_add]
    ring
  | single a c =>
    obtain ⟨p, q⟩ := a
    have hc : (fun w => conj (palmPolynomialEval (Finsupp.single (p, q) c) w)) =
        (conj c) • monoFun q p := by
      funext w
      rw [single_smul_mono, map_smul, eval_mono]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, monoFun, map_pow, Complex.conj_conj]
      ring
    have hd : DifferentiableAt ℝ (monoFun q p) z :=
      ((differentiableAt_id.pow q).mul (Complex.conjCLE.differentiableAt.pow p))
    have hz := congrFun hc z
    simp only [Pi.smul_apply, smul_eq_mul] at hz
    rw [hz, hc, palmDbar_smul _ hd, palmDbar_eval_mono, single_smul_mono, map_smul, map_smul,
      create_mono, map_sub, map_smul, eval_mono, eval_mono]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_mul, map_sub, monoFun, map_pow,
      Complex.conj_conj, map_natCast]
    rcases p with _ | p
    · simp
      ring
    · simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

/-- The normalized one-variable ladder function. -/
private def ladderFun (a : ℕ × ℕ) (z : ℂ) : ℂ :=
  (((Real.sqrt (Real.pi * a.1.factorial * a.2.factorial))⁻¹ : ℝ) : ℂ) *
    palmPolynomialEval (palmGaussianLadder a.1 a.2) z

private theorem ladderFun_ae (a : ℕ × ℕ) :
    (palmGaussianOrthonormalVector a : ℂ → ℂ) =ᵐ[palmGaussianArea] ladderFun a := by
  unfold palmGaussianOrthonormalVector
  filter_upwards [Lp.coeFn_smul (((Real.sqrt (Real.pi * a.1.factorial * a.2.factorial))⁻¹ : ℝ) : ℂ)
    (palmPolynomialLp (palmGaussianLadder a.1 a.2)), palmPolynomialLp_ae_eval
      (palmGaussianLadder a.1 a.2)] with z h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  rfl

private theorem ladderFun_contDiff (a : ℕ × ℕ) : ContDiff ℝ 1 (ladderFun a) :=
  contDiff_const.mul (palmPolynomialEval_contDiff _)

private theorem ladder_mass_pos' (a : ℕ × ℕ) :
    0 < Real.pi * (a.1.factorial : ℝ) * (a.2.factorial : ℝ) :=
  mul_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- Conjugated creation for the normalized ladder. -/
private theorem conj_ladder_create (p q : ℕ) (z : ℂ) :
    z * conj (ladderFun (p, q) z) - palmDbar (fun w => conj (ladderFun (p, q) w)) z =
      (Real.sqrt (q + 1) : ℂ) * conj (ladderFun (p, q + 1) z) := by
  set L := palmGaussianLadder p q
  set r : ℝ := (Real.sqrt (Real.pi * p.factorial * q.factorial))⁻¹
  have hfun : (fun w => conj (ladderFun (p, q) w)) =
      (r : ℂ) • fun w => conj (palmPolynomialEval L w) := by
    funext w
    simp [ladderFun, r, L, map_mul, Complex.conj_ofReal]
  have h1 := ladder_mass_pos' (p, q)
  simp only at h1
  have hkey : r = Real.sqrt (q + 1) *
      (Real.sqrt (Real.pi * p.factorial * (q + 1).factorial))⁻¹ := by
    have hfac : Real.pi * p.factorial * ((q + 1).factorial : ℝ) =
        (q + 1) * (Real.pi * p.factorial * q.factorial) := by
      push_cast [Nat.factorial_succ]; ring
    rw [hfac, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ q + 1), mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < q + 1)).ne', one_mul]
  calc z * conj (ladderFun (p, q) z) - palmDbar (fun w => conj (ladderFun (p, q) w)) z
      = (r : ℂ) * (z * conj (palmPolynomialEval L z) -
          palmDbar (fun w => conj (palmPolynomialEval L w)) z) := by
        rw [hfun, palmDbar_smul _ ((conj_eval_contDiff _).differentiable one_ne_zero z)]
        simp only [ladderFun, map_mul, Complex.conj_ofReal, r, L]
        ring
    _ = (r : ℂ) * conj (palmPolynomialEval (palmPolynomialCreate L) z) := by
        rw [conj_eval_create]
    _ = _ := by
        rw [hkey, show palmPolynomialCreate L = palmGaussianLadder p (q + 1) from rfl]
        simp only [ladderFun, map_mul, Complex.conj_ofReal]
        push_cast
        ring

/-! ### Totality of the polynomials in `z` and `conj z` -/

/-- Mixed monomial in `N` variables. -/
private def monoZZ {N : ℕ} (P Q : Fin N → ℕ) (z : Fin N → ℂ) : ℂ :=
  ∏ i, z i ^ P i * conj (z i) ^ Q i

private theorem continuous_monoZZ {N : ℕ} (P Q : Fin N → ℕ) : Continuous (monoZZ P Q) := by
  unfold monoZZ
  have := Complex.continuous_conj
  fun_prop

private theorem memLp_monoZZ {N : ℕ} (P Q : Fin N → ℕ) :
    MemLp (monoZZ P Q) 2 (palmGaussianReference N) := by
  refine memLp_gauss_of_le (continuous_monoZZ P Q).aestronglyMeasurable
    (C := ∏ i, ((P i + Q i).factorial : ℝ)) (q := 0) (b := 1) (by norm_num) fun z => ?_
  simp only [zero_mul, zero_add, one_mul, Real.exp_sum, monoZZ, norm_prod, norm_mul, norm_pow,
    Complex.norm_conj, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  have h := Real.pow_div_factorial_le_exp (‖z i‖) (norm_nonneg (z i)) (P i + Q i)
  have hf : (0 : ℝ) < (P i + Q i).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hf, pow_add] at h
  linarith

/-- Orthogonality to all mixed monomials gives orthogonality to every exponential
of a real-linear form written in `z` and `conj z`. -/
private theorem integral_cexp_eq_zero_of_monoZZ {N : ℕ} {ψ : (Fin N → ℂ) → ℂ}
    (hψ : MemLp ψ 2 (palmGaussianReference N))
    (h : ∀ P Q : Fin N → ℕ, ∫ z, conj (ψ z) * monoZZ P Q z ∂palmGaussianReference N = 0)
    (a b : Fin N → ℂ) :
    ∫ z, conj (ψ z) * Complex.exp (∑ i, (a i * z i + b i * conj (z i)))
      ∂palmGaussianReference N = 0 := by
  classical
  set γ := palmGaussianReference N
  let S : ℕ → (Fin N → ℂ) → Fin N → ℂ := fun M z i =>
    ∑ p ∈ Finset.range M, (a i * z i) ^ p / (p.factorial : ℂ)
  let T : ℕ → (Fin N → ℂ) → Fin N → ℂ := fun M z i =>
    ∑ q ∈ Finset.range M, (b i * conj (z i)) ^ q / (q.factorial : ℂ)
  let R : ℕ → (Fin N → ℂ) → ℂ := fun M z => ∏ i, (S M z i * T M z i)
  have hcψ : AEStronglyMeasurable (fun z => conj (ψ z)) γ :=
    Complex.continuous_conj.comp_aestronglyMeasurable hψ.aestronglyMeasurable
  have hR (M : ℕ) : ∫ z, conj (ψ z) * R M z ∂γ = 0 := by
    have hexp (z : Fin N → ℂ) : R M z =
        ∑ P ∈ Fintype.piFinset (fun _ : Fin N => Finset.range M),
          ∑ Q ∈ Fintype.piFinset (fun _ : Fin N => Finset.range M),
            ((∏ i, a i ^ P i / ((P i).factorial : ℂ)) * ∏ i, b i ^ Q i / ((Q i).factorial : ℂ)) *
              monoZZ P Q z := by
      simp only [R, S, T, Finset.prod_mul_distrib, Finset.prod_univ_sum, Finset.sum_mul_sum,
        monoZZ]
      refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
      simp only [mul_pow, div_eq_mul_inv, Finset.prod_mul_distrib]
      ring
    simp_rw [hexp, Finset.mul_sum]
    have hi (P Q : Fin N → ℕ) : Integrable (fun z => conj (ψ z) * monoZZ P Q z) γ :=
      (hψ.star).integrable_mul (memLp_monoZZ P Q)
    rw [integral_finsetSum _ fun P _ => integrable_finsetSum _ fun Q _ =>
      ((hi P Q).const_mul ((∏ i, a i ^ P i / ((P i).factorial : ℂ)) *
        ∏ i, b i ^ Q i / ((Q i).factorial : ℂ))).congr (ae_of_all _ fun z => by simp only; ring)]
    refine Finset.sum_eq_zero fun P _ => ?_
    rw [integral_finsetSum _ fun Q _ =>
      ((hi P Q).const_mul ((∏ i, a i ^ P i / ((P i).factorial : ℂ)) *
        ∏ i, b i ^ Q i / ((Q i).factorial : ℂ))).congr (ae_of_all _ fun z => by simp only; ring)]
    refine Finset.sum_eq_zero fun Q _ => ?_
    simp_rw [mul_left_comm (conj (ψ _))]
    rw [integral_const_mul, h P Q, mul_zero]
  have henv : Integrable (fun z => ‖ψ z‖ * Real.exp ((‖a‖ + ‖b‖) * ∑ i, ‖z i‖)) γ :=
    hψ.norm.integrable_mul (memLp_exp_env (‖a‖ + ‖b‖))
  have hlim := tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (F := fun M z => conj (ψ z) * R M z)
    (f := fun z => conj (ψ z) * Complex.exp (∑ i, (a i * z i + b i * conj (z i)))) _
    (Eventually.of_forall fun M => hcψ.mul (Continuous.aestronglyMeasurable (by
      have := Complex.continuous_conj
      simp only [R, S, T]; fun_prop)))
    (Eventually.of_forall fun M => ae_of_all _ fun z => ?_) henv
    (ae_of_all _ fun z => ?_)
  · simp_rw [hR] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · rw [norm_mul, Complex.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simp only [R, norm_prod, add_mul, Finset.mul_sum, Real.exp_sum, Real.exp_add]
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    rw [norm_mul]
    have key (c w : ℂ) (hc : ‖c‖ ≤ ‖a‖ + ‖b‖ ∨ True) (M : ℕ) :
        ‖∑ p ∈ Finset.range M, (c * w) ^ p / (p.factorial : ℂ)‖ ≤ Real.exp (‖c‖ * ‖w‖) := by
      refine (norm_sum_le _ _).trans ?_
      refine (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)).trans
        (Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ ‖c‖ * ‖w‖) M)
      rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast]
    have hS := key (a i) (z i) (Or.inr trivial) M
    have hT := key (b i) (conj (z i)) (Or.inr trivial) M
    rw [Complex.norm_conj] at hT
    have ha : Real.exp (‖a i‖ * ‖z i‖) ≤ Real.exp (‖a‖ * ‖z i‖) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) (norm_nonneg _))
    have hb : Real.exp (‖b i‖ * ‖z i‖) ≤ Real.exp (‖b‖ * ‖z i‖) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm b i) (norm_nonneg _))
    exact mul_le_mul (hS.trans ha) (hT.trans hb) (norm_nonneg _) (Real.exp_pos _).le
  · refine Tendsto.const_mul _ ?_
    simp only [Complex.exp_sum, Complex.exp_add]
    refine tendsto_finsetProd _ fun i _ => ?_
    rw [Complex.exp_eq_exp_ℂ]
    exact ((NormedSpace.expSeries_div_hasSum_exp (a i * z i)).tendsto_sum_nat).mul
      ((NormedSpace.expSeries_div_hasSum_exp (b i * conj (z i))).tendsto_sum_nat)

/-- Uniqueness for characteristic functions of a real integrable density. -/
private theorem ae_zero_of_charFun {N : ℕ} {μ : Measure (Fin N → ℂ)} [IsFiniteMeasure μ]
    {r : (Fin N → ℂ) → ℝ} (hr : Integrable r μ)
    (h : ∀ L : StrongDual ℝ (Fin N → ℂ),
      ∫ x, (r x : ℂ) * Complex.exp (L x * Complex.I) ∂μ = 0) :
    r =ᵐ[μ] 0 := by
  set r' := hr.aestronglyMeasurable.mk r
  have hrr : r =ᵐ[μ] r' := hr.aestronglyMeasurable.ae_eq_mk
  have hm : Measurable r' := hr.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hr' : Integrable r' μ := hr.congr hrr
  have h' (L : StrongDual ℝ (Fin N → ℂ)) :
      ∫ x, (r' x : ℂ) * Complex.exp (L x * Complex.I) ∂μ = 0 := by
    rw [← h L]
    refine integral_congr_ae ?_
    filter_upwards [hrr] with x hx
    rw [hx]
  set μp := μ.withDensity fun x => ENNReal.ofReal (r' x)
  set μm := μ.withDensity fun x => ENNReal.ofReal (-r' x)
  have : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hr'.2
  have : IsFiniteMeasure μm := isFiniteMeasure_withDensity_ofReal hr'.neg.2
  have hmp : Measurable fun x => ENNReal.ofReal (r' x) := hm.ennreal_ofReal
  have hmm : Measurable fun x => ENNReal.ofReal (-r' x) := hm.neg.ennreal_ofReal
  have hint (L : StrongDual ℝ (Fin N → ℂ)) (g : (Fin N → ℂ) → ℝ) (hg : Measurable g)
      (hgle : ∀ x, |g x| ≤ |r' x|) :
      Integrable (fun x => (ENNReal.ofReal (g x)).toReal • Complex.exp (L x * Complex.I)) μ := by
    have hc : Continuous fun x => Complex.exp (L x * Complex.I) := by
      have := L.continuous; fun_prop
    refine hr'.norm.mono' (hg.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.smul
      hc.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, ENNReal.toReal_ofReal',
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hgle x)) (abs_nonneg _)
  have hch : charFunDual μp = charFunDual μm := by
    funext L
    rw [charFunDual_apply, charFunDual_apply,
      integral_withDensity_eq_integral_toReal_smul hmp (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hmm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← sub_eq_zero, ← integral_sub (hint L r' hm fun x => le_rfl)
        (hint L (fun x => -r' x) hm.neg fun x => by rw [abs_neg])]
    rw [← h' L]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal', Complex.real_smul, ← sub_mul, ← Complex.ofReal_sub,
      max_zero_sub_max_neg_zero_eq_self]
  have heq := Measure.ext_of_charFunDual hch
  rw [withDensity_eq_iff hmp.aemeasurable hmm.aemeasurable
    ((lintegral_mono fun x => Real.ofReal_le_enorm (r' x)).trans_lt hr'.2).ne] at heq
  filter_upwards [heq, hrr] with x hx hxr
  rw [hxr, Pi.zero_apply]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : ENNReal.ofReal (r' x) = 0 := ENNReal.ofReal_eq_zero.mpr hlt.le
    have h2 : ENNReal.ofReal (-r' x) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero]; linarith
    exact h2 (hx ▸ h1)
  · have h1 : ENNReal.ofReal (-r' x) = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
    have h2 : ENNReal.ofReal (r' x) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero]; linarith
    exact h2 (hx.symm ▸ h1)

/-- A real-linear functional on `ℂ^N` written in `z` and `conj z`. -/
private theorem dual_eq_sum {N : ℕ} (L : StrongDual ℝ (Fin N → ℂ)) (z : Fin N → ℂ) :
    (L z : ℂ) * Complex.I = ∑ i, ((Complex.I * L (Pi.single i 1) + L (Pi.single i Complex.I)) / 2 *
      z i + (Complex.I * L (Pi.single i 1) - L (Pi.single i Complex.I)) / 2 * conj (z i)) := by
  classical
  have hz : z = ∑ i, Pi.single i (z i) := (Finset.univ_sum_single z).symm
  have hsingle (i : Fin N) (w : ℂ) :
      Pi.single i w = w.re • (Pi.single i (1 : ℂ) : Fin N → ℂ) +
        w.im • (Pi.single i Complex.I : Fin N → ℂ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp only [Pi.single_eq_same, Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_one]
      linear_combination -(Complex.re_add_im w)
    · simp [hj]
  conv_lhs => rw [hz, map_sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsingle i (z i), map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  push_cast
  rw [Complex.re_eq_add_conj, Complex.im_eq_sub_conj]
  field_simp
  ring

/-- **Totality of the mixed monomials** in the Gaussian reference. -/
private theorem ae_zero_of_monoZZ {N : ℕ} {ψ : (Fin N → ℂ) → ℂ}
    (hψ : MemLp ψ 2 (palmGaussianReference N))
    (h : ∀ P Q : Fin N → ℕ, ∫ z, conj (ψ z) * monoZZ P Q z ∂palmGaussianReference N = 0) :
    ψ =ᵐ[palmGaussianReference N] 0 := by
  set γ := palmGaussianReference N
  have hL (L : StrongDual ℝ (Fin N → ℂ)) :
      ∫ z, conj (ψ z) * Complex.exp (L z * Complex.I) ∂γ = 0 := by
    simp_rw [dual_eq_sum L]
    exact integral_cexp_eq_zero_of_monoZZ hψ h _ _
  set ρ : (Fin N → ℂ) → ℂ := fun z => conj (ψ z)
  have hρ : Integrable ρ γ := (hψ.star.integrable one_le_two)
  have hconj (L : StrongDual ℝ (Fin N → ℂ)) :
      ∫ z, conj (ρ z) * Complex.exp (L z * Complex.I) ∂γ = 0 := by
    have h1 := hL (-L)
    have h2 := congrArg conj h1
    rw [← integral_conj, map_zero] at h2
    rw [← h2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [ρ, map_mul, ← Complex.exp_conj, neg_apply, Complex.ofReal_neg,
      map_neg, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  have hcexp (L : StrongDual ℝ (Fin N → ℂ)) :
      Integrable (fun z => Complex.exp (L z * Complex.I)) γ := by
    have : Continuous fun z => Complex.exp (L z * Complex.I) := by
      have := L.continuous; fun_prop
    refine (integrable_const (1 : ℝ)).mono' this.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hmul {g : (Fin N → ℂ) → ℂ} (hg : Integrable g γ) (L : StrongDual ℝ (Fin N → ℂ)) :
      Integrable (fun z => g z * Complex.exp (L z * Complex.I)) γ := by
    refine hg.norm.mono' (hg.aestronglyMeasurable.mul (hcexp L).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hρc : Integrable (fun z => conj (ρ z)) γ := (hψ.star.star).integrable one_le_two
  have hre : (fun z => (ρ z).re) =ᵐ[γ] 0 := by
    refine ae_zero_of_charFun hρ.re fun L => ?_
    have he : (fun z => ((ρ z).re : ℂ) * Complex.exp (L z * Complex.I)) =
        fun z => (ρ z * Complex.exp (L z * Complex.I) +
          conj (ρ z) * Complex.exp (L z * Complex.I)) / 2 := by
      funext z; rw [Complex.re_eq_add_conj]; ring
    rw [he, integral_div, integral_add (hmul hρ L) (hmul hρc L), hL L, hconj L]
    simp
  have him : (fun z => (ρ z).im) =ᵐ[γ] 0 := by
    refine ae_zero_of_charFun hρ.im fun L => ?_
    have he : (fun z => ((ρ z).im : ℂ) * Complex.exp (L z * Complex.I)) =
        fun z => (ρ z * Complex.exp (L z * Complex.I) -
          conj (ρ z) * Complex.exp (L z * Complex.I)) / (2 * Complex.I) := by
      funext z; rw [Complex.im_eq_sub_conj]; ring
    rw [he, integral_div, integral_sub (hmul hρ L) (hmul hρc L), hL L, hconj L]
    simp
  filter_upwards [hre, him] with z h1 h2
  have : ρ z = 0 := Complex.ext (by simpa using h1) (by simpa using h2)
  simpa [ρ] using this

/-! ### The tensor ladder basis -/

private theorem memLp_ladderFun (a : ℕ × ℕ) : MemLp (ladderFun a) 2 palmGaussianArea :=
  (Lp.memLp (palmGaussianOrthonormalVector a)).ae_eq (ladderFun_ae a)

private theorem integral_ladderFun_pair (a b : ℕ × ℕ) :
    ∫ w, conj (ladderFun a w) * ladderFun b w ∂palmGaussianArea = if a = b then 1 else 0 := by
  rw [← orthonormal_iff_ite.mp palmGaussianOrthonormal_orthonormal a b, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ladderFun_ae a, ladderFun_ae b] with w h1 h2
  rw [h1, h2, RCLike.inner_apply]
  ring

/-- Tensor products of normalized one-variable ladders. -/
private def ladderN {N : ℕ} (a : Fin N → ℕ × ℕ) (z : Fin N → ℂ) : ℂ :=
  ∏ i, ladderFun (a i) (z i)

private theorem continuous_ladderN {N : ℕ} (a : Fin N → ℕ × ℕ) : Continuous (ladderN a) :=
  continuous_finsetProd _ fun i _ => (ladderFun_contDiff (a i)).continuous.comp (continuous_apply i)

private theorem memLp_ladderN {N : ℕ} (a : Fin N → ℕ × ℕ) :
    MemLp (ladderN a) 2 (palmGaussianReference N) := by
  have : IsFiniteMeasure palmGaussianArea := palmGaussianArea_isFinite
  rw [memLp_two_iff_integrable_sq_norm (continuous_ladderN a).aestronglyMeasurable,
    palmGaussianReference_eq_pi]
  have h := Integrable.fintype_prod (f := fun i w => ‖ladderFun (a i) w‖ ^ 2)
    (μ := fun _ => palmGaussianArea) fun i =>
      (memLp_two_iff_integrable_sq_norm (memLp_ladderFun (a i)).aestronglyMeasurable).mp
        (memLp_ladderFun (a i))
  refine h.congr (ae_of_all _ fun z => ?_)
  simp only [ladderN, norm_prod, Finset.prod_pow]

private theorem integral_ladderN_pair {N : ℕ} (a b : Fin N → ℕ × ℕ) :
    ∫ z, conj (ladderN a z) * ladderN b z ∂palmGaussianReference N = if a = b then 1 else 0 := by
  have : IsFiniteMeasure palmGaussianArea := palmGaussianArea_isFinite
  rw [palmGaussianReference_eq_pi]
  have he : (fun z : Fin N → ℂ => conj (ladderN a z) * ladderN b z) =
      fun z => ∏ i, (conj (ladderFun (a i) (z i)) * ladderFun (b i) (z i)) := by
    funext z
    simp only [ladderN, map_prod, Finset.prod_mul_distrib]
  rw [he, integral_fintype_prod_eq_prod (f := fun i w => conj (ladderFun (a i) w) *
    ladderFun (b i) w)]
  simp_rw [integral_ladderFun_pair]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [ite_eq_right_iff.mpr fun h => absurd h hab]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h => absurd h hi)

private def ladderNLp {N : ℕ} (a : Fin N → ℕ × ℕ) : Lp ℂ 2 (palmGaussianReference N) :=
  (memLp_ladderN a).toLp _

private theorem inner_ladderNLp {N : ℕ} (a : Fin N → ℕ × ℕ) (v : Lp ℂ 2 (palmGaussianReference N)) :
    inner ℂ (ladderNLp a) v = ∫ z, conj (ladderN a z) * v z ∂palmGaussianReference N := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_ladderN a).coeFn_toLp] with z h
  rw [ladderNLp, h, RCLike.inner_apply]
  ring

private theorem ladderNLp_orthonormal (N : ℕ) : Orthonormal ℂ (ladderNLp (N := N)) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [inner_ladderNLp, ← integral_ladderN_pair a b]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_ladderN b).coeFn_toLp] with z h
  rw [ladderNLp, h]

/-- One-variable monomials are finite combinations of normalized ladders. -/
private theorem exists_mono_ladder (p q : ℕ) : ∃ (T : Finset (ℕ × ℕ)) (d : ℕ × ℕ → ℂ),
    ∀ w : ℂ, w ^ p * conj w ^ q = ∑ b ∈ T, d b * ladderFun b w := by
  have hmem : mono p q ∈ Submodule.span ℂ
      (Set.range fun a : ℕ × ℕ => palmGaussianLadder a.1 a.2) := by
    rw [palmGaussianLadder_span]; trivial
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hmem
  refine ⟨c.support, fun b => c b * (Real.sqrt (Real.pi * b.1.factorial * b.2.factorial) : ℂ),
    fun w => ?_⟩
  calc w ^ p * conj w ^ q = palmPolynomialEval (mono p q) w := by rw [eval_mono]
    _ = palmPolynomialEval (c.sum fun i a => a • palmGaussianLadder i.1 i.2) w := by rw [hc]
    _ = ∑ b ∈ c.support, c b * palmPolynomialEval (palmGaussianLadder b.1 b.2) w := by
        rw [Finsupp.sum, map_sum, Finset.sum_apply]
        simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    _ = _ := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have hpos := Real.sqrt_pos.mpr (ladder_mass_pos' b)
        have hne : ((Real.sqrt (Real.pi * b.1.factorial * b.2.factorial) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast hpos.ne'
        simp only [ladderFun]
        push_cast
        field_simp

private theorem exists_monoZZ_ladder {N : ℕ} (P Q : Fin N → ℕ) :
    ∃ (S : Finset (Fin N → ℕ × ℕ)) (d : (Fin N → ℕ × ℕ) → ℂ),
      ∀ z, monoZZ P Q z = ∑ a ∈ S, d a * ladderN a z := by
  classical
  choose T d hd using fun i => exists_mono_ladder (P i) (Q i)
  refine ⟨Fintype.piFinset T, fun a => ∏ i, d i (a i), fun z => ?_⟩
  simp only [monoZZ, hd, Finset.prod_univ_sum, ladderN, ← Finset.prod_mul_distrib]

/-- The tensor ladder vectors are total. -/
private theorem ladderNLp_total {N : ℕ} (v : Lp ℂ 2 (palmGaussianReference N))
    (hv : ∀ a, inner ℂ (ladderNLp a) v = 0) : v = 0 := by
  have hψ := Lp.memLp v
  have h : ∀ P Q : Fin N → ℕ, ∫ z, conj (v z) * monoZZ P Q z ∂palmGaussianReference N = 0 := by
    intro P Q
    obtain ⟨S, d, hS⟩ := exists_monoZZ_ladder P Q
    simp_rw [hS, Finset.mul_sum]
    have hi (a : Fin N → ℕ × ℕ) : Integrable (fun z => conj (v z) * ladderN a z)
        (palmGaussianReference N) := (hψ.star).integrable_mul (memLp_ladderN a)
    rw [integral_finsetSum _ fun a _ => ((hi a).const_mul (d a)).congr
      (ae_of_all _ fun z => by simp only; ring)]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp_rw [mul_left_comm (conj (v _))]
    rw [integral_const_mul]
    have h1 := hv a
    rw [inner_ladderNLp] at h1
    have h2 := congrArg conj h1
    rw [← integral_conj, map_zero] at h2
    rw [show (∫ z, conj (v z) * ladderN a z ∂palmGaussianReference N) = 0 by
      rw [← h2]; refine integral_congr_ae (ae_of_all _ fun z => ?_); simp [mul_comm],
      mul_zero]
  have := ae_zero_of_monoZZ hψ h
  exact Lp.ext (this.trans (Lp.coeFn_zero _ _ _).symm)

/-- The tensor ladder Hilbert basis of the finite Gaussian product. -/
private def ladderBasis (N : ℕ) :
    HilbertBasis (Fin N → ℕ × ℕ) ℂ (Lp ℂ 2 (palmGaussianReference N)) :=
  HilbertBasis.mk (ladderNLp_orthonormal N) (by
    rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro x hx
    exact ladderNLp_total x fun a =>
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self (f := ladderNLp) a)) hx)

private theorem ladderBasis_apply {N : ℕ} (a : Fin N → ℕ × ℕ) : ladderBasis N a = ladderNLp a := by
  simp [ladderBasis]


/-! ### Integration by parts against the ladder -/

private theorem ladder_ibp {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ) (p q : ℕ) :
    ∫ w, conj (ladderFun (p, q) w) * palmDbar φ w ∂palmGaussianArea =
      (Real.sqrt (q + 1) : ℂ) * ∫ w, conj (ladderFun (p, q + 1) w) * φ w ∂palmGaussianArea := by
  have hg : ContDiff ℝ 1 (fun w => conj (ladderFun (p, q) w)) :=
    Complex.conjCLE.contDiff.comp (ladderFun_contDiff _)
  have h := palmDbar_gaussian_ibp_compact hφ hg hK
  calc ∫ w, conj (ladderFun (p, q) w) * palmDbar φ w ∂palmGaussianArea
      = ∫ w, palmDbar φ w * conj (ladderFun (p, q) w) ∂palmGaussianArea := by
        simp_rw [mul_comm (conj _)]
    _ = _ := h
    _ = ∫ w, φ w * ((Real.sqrt (q + 1) : ℂ) * conj (ladderFun (p, q + 1) w)) ∂palmGaussianArea := by
        simp_rw [conj_ladder_create]
    _ = _ := by
        rw [← integral_const_mul]
        simp_rw [mul_left_comm (φ _), mul_comm (φ _)]

/-- Slot Wirtinger derivative of a function of `N` complex variables. -/
private def dslot {N : ℕ} (φ : (Fin N → ℂ) → ℂ) (i : Fin N) (z : Fin N → ℂ) : ℂ :=
  palmDbar (fun w => φ (Function.update z i w)) (z i)

private theorem dslot_eq {N : ℕ} {φ : (Fin N → ℂ) → ℂ} (hφ : Differentiable ℝ φ) (i : Fin N)
    (z : Fin N → ℂ) :
    dslot φ i z = (fderiv ℝ φ z (Pi.single i 1) +
      Complex.I * fderiv ℝ φ z (Pi.single i Complex.I)) / 2 := by
  classical
  have h : HasFDerivAt (fun w => φ (Function.update z i w))
      ((fderiv ℝ φ z).comp (.pi (Pi.single i (.id ℝ ℂ)))) (z i) := by
    have h1 := hasFDerivAt_update (𝕜 := ℝ) (i := i) z (z i)
    have h2 := (hφ z).hasFDerivAt
    have h3 := (Function.update_eq_self i z).symm ▸ h2
    have h4 := h3.comp (z i) h1
    rw [Function.update_eq_self] at h4
    exact h4
  unfold dslot palmDbar
  rw [h.fderiv]
  have hs (v : ℂ) : (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℂ)) v :
      Fin N → ℂ) = Pi.single i v := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp only [ContinuousLinearMap.comp_apply, hs]

private theorem dslot_continuous {N : ℕ} {φ : (Fin N → ℂ) → ℂ} (hφ : ContDiff ℝ 1 φ)
    (i : Fin N) : Continuous (dslot φ i) := by
  have hd := hφ.continuous_fderiv one_ne_zero
  have he : dslot φ i = fun z => (fderiv ℝ φ z (Pi.single i 1) +
      Complex.I * fderiv ℝ φ z (Pi.single i Complex.I)) / 2 :=
    funext (dslot_eq (hφ.differentiable one_ne_zero) i)
  rw [he]
  exact ((hd.clm_apply continuous_const).add
    (continuous_const.mul (hd.clm_apply continuous_const))).div_const _

private theorem dslot_hasCompactSupport {N : ℕ} {φ : (Fin N → ℂ) → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hK : HasCompactSupport φ) (i : Fin N) : HasCompactSupport (dslot φ i) := by
  refine (hK.fderiv (𝕜 := ℝ)).mono' fun z hz => subset_tsupport _ ?_
  intro h0
  apply hz
  rw [dslot_eq (hφ.differentiable one_ne_zero), h0]
  simp

private theorem insertNth_isometry {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℂ) :
    Isometry (fun w : ℂ => (Fin.insertNth i w y : Fin (n + 1) → ℂ)) := by
  refine Isometry.of_dist_eq fun w w' => le_antisymm ?_ ?_
  · refine (dist_pi_le_iff dist_nonneg).mpr fun j => ?_
    induction j using Fin.succAboveCases i with
    | x => simp
    | p k => simp
  · have := dist_le_pi_dist (Fin.insertNth i w y : Fin (n + 1) → ℂ) (Fin.insertNth i w' y) i
    simp only [Fin.insertNth_apply_same] at this
    exact this

private theorem ladderN_insertNth {n : ℕ} (a : Fin (n + 1) → ℕ × ℕ) (i : Fin (n + 1)) (w : ℂ)
    (y : Fin n → ℂ) :
    ladderN a (Fin.insertNth i w y) =
      ladderFun (a i) w * ∏ j, ladderFun (a (i.succAbove j)) (y j) := by
  simp only [ladderN]
  rw [Fin.prod_univ_succAbove _ i]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private theorem contDiff_insertNth_slot {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℂ) :
    ContDiff ℝ 1 (fun w : ℂ => (Fin.insertNth i w y : Fin (n + 1) → ℂ)) := by
  classical
  have : (fun w : ℂ => (Fin.insertNth i w y : Fin (n + 1) → ℂ)) =
      Function.update (Fin.insertNth i (0 : ℂ) y : Fin (n + 1) → ℂ) i := by
    funext w; simp
  rw [this]
  exact contDiff_update 1 _ i

/-- Integration by parts in one slot against the tensor ladder. -/
private theorem ladderN_ibp {n : ℕ} {φ : (Fin (n + 1) → ℂ) → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hK : HasCompactSupport φ) (a : Fin (n + 1) → ℕ × ℕ) (i : Fin (n + 1)) :
    ∫ z, conj (ladderN a z) * dslot φ i z ∂palmGaussianReference (n + 1) =
      (Real.sqrt ((a i).2 + 1) : ℂ) *
        ∫ z, conj (ladderN (Function.update a i ((a i).1, (a i).2 + 1)) z) * φ z
          ∂palmGaussianReference (n + 1) := by
  classical
  have : IsFiniteMeasure palmGaussianArea := palmGaussianArea_isFinite
  set a' := Function.update a i ((a i).1, (a i).2 + 1)
  set ν := Measure.pi fun _ : Fin n => palmGaussianArea
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => palmGaussianArea) i
  have htr (F : (Fin (n + 1) → ℂ) → ℂ)
      (hF : Integrable F (Measure.pi fun _ : Fin (n + 1) => palmGaussianArea)) :
      ∫ z, F z ∂(Measure.pi fun _ : Fin (n + 1) => palmGaussianArea) =
        ∫ y, ∫ w, F (Fin.insertNth i w y) ∂palmGaussianArea ∂ν := by
    rw [← hmp.symm.integral_comp' F]
    have hi : Integrable (F ∘ (MeasurableEquiv.piFinSuccAbove (fun _ => ℂ) i).symm)
        (palmGaussianArea.prod ν) :=
      (hmp.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hF
    have h2 := integral_prod_symm _ hi
    simp only [Function.comp_apply] at h2
    rw [h2]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    rfl
  have hint (b : Fin (n + 1) → ℕ × ℕ) {G : (Fin (n + 1) → ℂ) → ℂ} (hG : Continuous G)
      (hGK : HasCompactSupport G) :
      Integrable (fun z => conj (ladderN b z) * G z)
        (Measure.pi fun _ : Fin (n + 1) => palmGaussianArea) :=
    ((Complex.continuous_conj.comp (continuous_ladderN b)).mul hG).integrable_of_hasCompactSupport
      hGK.mul_left
  rw [palmGaussianReference_eq_pi, htr _ (hint a (dslot_continuous hφ i)
    (dslot_hasCompactSupport hφ hK i)), htr _ (hint a' hφ.continuous hK), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  set φy : ℂ → ℂ := fun w => φ (Fin.insertNth i w y)
  have hφy : ContDiff ℝ 1 φy := hφ.comp (contDiff_insertNth_slot i y)
  have hKy : HasCompactSupport φy :=
    hK.comp_isClosedEmbedding (insertNth_isometry i y).isClosedEmbedding
  have hR' : ∏ j, ladderFun (a' (i.succAbove j)) (y j) =
      ∏ j, ladderFun (a (i.succAbove j)) (y j) :=
    Finset.prod_congr rfl fun j _ => by
      simp only [a', Function.update_of_ne (Fin.succAbove_ne i j)]
  have hd (w : ℂ) : dslot φ i (Fin.insertNth i w y) = palmDbar φy w := by
    simp only [dslot, Fin.update_insertNth, Fin.insertNth_apply_same, φy]
  have ha' : a' i = ((a i).1, (a i).2 + 1) := by simp [a']
  simp_rw [ladderN_insertNth, hR', hd, ha', map_mul]
  set C := conj (∏ j, ladderFun (a (i.succAbove j)) (y j))
  have hL := ladder_ibp hφy hKy (a i).1 (a i).2
  have e1 : ∫ w, conj (ladderFun (a i) w) * C * palmDbar φy w ∂palmGaussianArea =
      C * ∫ w, conj (ladderFun (a i) w) * palmDbar φy w ∂palmGaussianArea := by
    rw [← integral_const_mul]; congr 1; funext w; ring
  have e2 : ∫ w, conj (ladderFun ((a i).1, (a i).2 + 1) w) * C * φ (Fin.insertNth i w y)
      ∂palmGaussianArea =
      C * ∫ w, conj (ladderFun ((a i).1, (a i).2 + 1) w) * φy w ∂palmGaussianArea := by
    rw [← integral_const_mul]; congr 1; funext w; simp only [φy]; ring
  rw [e1, e2, show a i = ((a i).1, (a i).2) from rfl, hL]
  push_cast
  ring

/-! ### The projection estimate on compactly supported tests -/

private theorem ladderFun_hol (p : ℕ) :
    ladderFun (p, 0) = fun w => (((Real.sqrt (Real.pi * p.factorial * (0 : ℕ).factorial))⁻¹ : ℝ) : ℂ)
      * w ^ p := by
  funext w
  simp only [ladderFun]
  rw [show palmGaussianLadder p 0 = mono p 0 from rfl, eval_mono]
  simp [monoFun]

private theorem ladderNLp_mem_hol {N : ℕ} (a : Fin N → ℕ × ℕ) (ha : ∀ j, (a j).2 = 0) :
    ladderNLp a ∈ palmProductHolomorphicSpace N := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨ladderN a, ?_, (memLp_ladderN a).coeFn_toLp⟩
  have he : ladderN a = fun z => ∏ i, ladderFun (a i) (z i) := rfl
  have hfun (i : Fin N) : ladderFun (a i) = fun w => (((Real.sqrt (Real.pi * (a i).1.factorial *
      (0 : ℕ).factorial))⁻¹ : ℝ) : ℂ) * w ^ (a i).1 := by
    rw [← ladderFun_hol, show a i = ((a i).1, 0) from Prod.ext rfl (ha i)]
  rw [he]
  simp_rw [hfun]
  fun_prop

/-- The projection estimate (4.7) for compactly supported C¹ tests. -/
private theorem projection_bound_compact {n : ℕ} {φ : (Fin (n + 1) → ℂ) → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ)
    (Φ : Lp ℂ 2 (palmGaussianReference (n + 1)))
    (hΦ : (Φ : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[palmGaussianReference (n + 1)] φ)
    (D : Fin (n + 1) → Lp ℂ 2 (palmGaussianReference (n + 1)))
    (hD : ∀ i, (D i : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[palmGaussianReference (n + 1)] dslot φ i) :
    ‖Φ - (palmProductHolomorphicSpace (n + 1)).starProjection Φ‖ ^ 2 ≤ ∑ i, ‖D i‖ ^ 2 := by
  classical
  set b := ladderBasis (n + 1)
  set Z : Set (Fin (n + 1) → ℕ × ℕ) := {a | ∀ j, (a j).2 = 0}
  set K0 := (Submodule.span ℂ (b '' Z)).topologicalClosure
  have : CompleteSpace K0 := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set u' := Φ - K0.starProjection Φ
  have huperp : u' ∈ K0ᗮ := Submodule.sub_starProjection_mem_orthogonal Φ
  have hbZ (a) (ha : a ∈ Z) : b a ∈ K0 :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  have hbperp (a) (ha : a ∉ Z) : ∀ x ∈ K0, inner ℂ (b a) x = 0 := by
    have hle : K0 ≤ (ℂ ∙ b a)ᗮ := by
      apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
      apply Submodule.span_le.mpr
      rintro _ ⟨a', ha', rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right,
        orthonormal_iff_ite.mp b.orthonormal]
      exact ite_eq_right_iff.mpr fun h => by subst h; exact absurd ha' ha
    intro x hx
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hx)
  -- coefficient of a vector with a function representative
  have hcoef (a) (v : Lp ℂ 2 (palmGaussianReference (n + 1))) (g : (Fin (n + 1) → ℂ) → ℂ)
      (hv : (v : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[palmGaussianReference (n + 1)] g) :
      inner ℂ (b a) v = ∫ z, conj (ladderN a z) * g z ∂palmGaussianReference (n + 1) := by
    rw [ladderBasis_apply, inner_ladderNLp]
    refine integral_congr_ae ?_
    filter_upwards [hv] with z hz
    rw [hz]
  let s : Set (Fin (n + 1) → ℕ × ℕ) := {a | ∃ j, (a j).2 ≠ 0}
  let pick : (Fin (n + 1) → ℕ × ℕ) → Fin (n + 1) := fun a =>
    if h : ∃ j, (a j).2 ≠ 0 then h.choose else 0
  have hpick (a) (ha : a ∈ s) : (a (pick a)).2 ≠ 0 := by
    have ha' : ∃ j, (a j).2 ≠ 0 := ha
    show (a (if h : ∃ j, (a j).2 ≠ 0 then h.choose else 0)).2 ≠ 0
    rw [dite_eq_left_of_eq_true (eq_true ha')]
    exact ha'.choose_spec
  let drop : (Fin (n + 1) → ℕ × ℕ) → Fin (n + 1) → ℕ × ℕ := fun a =>
    Function.update a (pick a) ((a (pick a)).1, (a (pick a)).2 - 1)
  have hmain := palmNorm_sq_le_sum_of_shifted_coefficients b u' D s pick drop ?_ ?_ ?_
  · refine le_trans ?_ hmain
    have hle : ‖Φ - (palmProductHolomorphicSpace (n + 1)).starProjection Φ‖ ≤ ‖u'‖ := by
      rw [Submodule.starProjection_minimal]
      have hmem : K0.starProjection Φ ∈ palmProductHolomorphicSpace (n + 1) := by
        have hK0 : K0 ≤ palmProductHolomorphicSpace (n + 1) := by
          apply Submodule.topologicalClosure_minimal _ _
            (Submodule.isClosed_topologicalClosure _)
          apply Submodule.span_le.mpr
          rintro _ ⟨a, ha, rfl⟩
          rw [ladderBasis_apply]
          exact ladderNLp_mem_hol a ha
        exact hK0 (K0.starProjection_apply_mem Φ)
      exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩
        (⟨K0.starProjection Φ, hmem⟩ : palmProductHolomorphicSpace (n + 1))
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  · intro a ha
    have haZ : a ∈ Z := fun j => by
      by_contra h
      exact ha ⟨j, h⟩
    exact Submodule.inner_right_of_mem_orthogonal (hbZ a haZ) huperp
  · intro j a ha a' ha' he
    obtain ⟨has, hpa⟩ := ha
    obtain ⟨has', hpa'⟩ := ha'
    have h1 := hpick a has
    have h2 := hpick a' has'
    rw [hpa] at h1
    rw [hpa'] at h2
    simp only [drop, hpa, hpa'] at he
    funext k
    by_cases hk : k = j
    · subst hk
      have := congrFun he k
      simp only [Function.update_self, Prod.mk.injEq] at this
      exact Prod.ext this.1 (by omega)
    · have := congrFun he k
      simpa only [Function.update_of_ne hk] using this
  · intro a ha
    have hj := hpick a ha
    have haZ : a ∉ Z := fun h => hj (h (pick a))
    have hu : inner ℂ (b a) u' = inner ℂ (b a) Φ := by
      rw [inner_sub_right, hbperp a haZ _ (K0.starProjection_apply_mem Φ), sub_zero]
    have hdj : drop a (pick a) = ((a (pick a)).1, (a (pick a)).2 - 1) := Function.update_self ..
    have hup : Function.update (drop a) (pick a) (((drop a) (pick a)).1,
        ((drop a) (pick a)).2 + 1) = a := by
      rw [hdj]
      simp only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj)]
      funext k
      by_cases hk : k = pick a
      · rw [hk, Function.update_self]
      · rw [Function.update_of_ne hk]
        simp only [drop, Function.update_of_ne hk]
    have hD' : inner ℂ (b (drop a)) (D (pick a)) =
        (Real.sqrt ((a (pick a)).2 : ℝ) : ℂ) * inner ℂ (b a) Φ := by
      rw [hcoef _ _ _ (hD (pick a)), ladderN_ibp hφ hK, hup, hcoef a Φ φ hΦ, hdj]
      congr 3
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hj)]
      push_cast
      ring
    rw [hu, hD', norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _)]
    have h1 : (1 : ℝ) ≤ (a (pick a)).2 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
    nlinarith [sq_nonneg ‖inner ℂ (b a) Φ‖]

/-! ### Cutoff extension to the ground tests -/

private theorem norm_dslot_real_le {N : ℕ} {χ : (Fin N → ℂ) → ℝ} (hχ : Differentiable ℝ χ)
    (i : Fin N) (x : Fin N → ℂ) :
    ‖dslot (fun y => (χ y : ℂ)) i x‖ ≤ ‖fderiv ℝ χ x‖ := by
  have hd : Differentiable ℝ (fun y => (χ y : ℂ)) := Complex.ofRealCLM.differentiable.comp hχ
  rw [dslot_eq hd]
  have hf : fderiv ℝ (fun y => (χ y : ℂ)) x = Complex.ofRealCLM.comp (fderiv ℝ χ x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x (hχ x).hasFDerivAt).fderiv
  rw [hf]
  have hs (v : ℂ) (hv : ‖v‖ = 1) : ‖fderiv ℝ χ x (Pi.single i v)‖ ≤ ‖fderiv ℝ χ x‖ := by
    refine ((fderiv ℝ χ x).le_opNorm _).trans ?_
    rw [Pi.norm_single, hv, mul_one]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, norm_div,
    Complex.norm_ofNat]
  calc ‖(↑(fderiv ℝ χ x (Pi.single i 1)) : ℂ) + Complex.I * ↑(fderiv ℝ χ x (Pi.single i Complex.I))‖ / 2
      ≤ (‖fderiv ℝ χ x‖ + ‖fderiv ℝ χ x‖) / 2 := by
        gcongr
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real]; exact hs 1 (by simp)
        · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; exact hs _ (by simp)
    _ = ‖fderiv ℝ χ x‖ := by ring

private theorem contDiff_palmHolomorphicGround (N : ℕ) :
    ContDiff ℝ 1 (palmHolomorphicGround N) := by
  unfold palmHolomorphicGround
  simp only [Matrix.det_apply', Matrix.of_apply]
  fun_prop

/-- Lp convergence from convergence of the square integrals of the differences. -/
private theorem tendsto_Lp_of_integral {N : ℕ} {A : ℕ → Lp ℂ 2 (palmGaussianReference N)}
    {A₀ : Lp ℂ 2 (palmGaussianReference N)} {a : ℕ → (Fin N → ℂ) → ℂ} {a₀ : (Fin N → ℂ) → ℂ}
    (hA : ∀ m, (A m : (Fin N → ℂ) → ℂ) =ᵐ[palmGaussianReference N] a m)
    (hA₀ : (A₀ : (Fin N → ℂ) → ℂ) =ᵐ[palmGaussianReference N] a₀)
    (h : Tendsto (fun m => ∫ x, ‖a m x - a₀ x‖ ^ 2 ∂palmGaussianReference N) atTop (𝓝 0)) :
    Tendsto A atTop (𝓝 A₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he (m : ℕ) : ‖A m - A₀‖ = Real.sqrt (∫ x, ‖a m x - a₀ x‖ ^ 2 ∂palmGaussianReference N) := by
    rw [← Real.sqrt_sq (norm_nonneg _), lpComplex_norm_sq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (A m) A₀, hA m, hA₀] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  simp_rw [he]
  simpa using h.sqrt

/-- **The projection estimate (4.7).** -/
theorem palmGaussianGroundProjection_holds : PalmGaussianGroundProjection := by
  intro N f c hf u hu hdbar
  rcases N with _ | n
  · have hmem : u ∈ palmProductHolomorphicSpace 0 := by
      apply Submodule.le_topologicalClosure
      apply Submodule.subset_span
      refine ⟨fun _ => palmGaussianGroundTest f c 0, differentiable_const _, ?_⟩
      filter_upwards [hu] with x hx
      rw [hx, Subsingleton.elim x 0]
    rw [Submodule.starProjection_eq_self_iff.mpr hmem, sub_self, norm_zero]
    simp
  set g := palmGaussianGroundTest f c
  have hg : ContDiff ℝ 1 g := by
    have h1 : ContDiff ℝ 1 (fun x => ((f x - c : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hf.sub contDiff_const)
    exact h1.mul (contDiff_palmHolomorphicGround _)
  have hg2 : MemLp g 2 (palmGaussianReference (n + 1)) := (Lp.memLp u).ae_eq hu
  have hdg (i : Fin (n + 1)) : MemLp (dslot g i) 2 (palmGaussianReference (n + 1)) := hdbar i
  obtain ⟨β, hβ, hI, h1, h0, B, hB, hβd⟩ := exists_tuple_bump (n + 1)
  let χ : ℕ → (Fin (n + 1) → ℂ) → ℝ := fun m => spatialCut β m
  have hχ (m : ℕ) : ContDiff ℝ 1 (χ m) := (contDiff_spatialCut hβ m).of_le (by simp)
  let χC : ℕ → (Fin (n + 1) → ℂ) → ℂ := fun m x => (χ m x : ℂ)
  have hχC (m : ℕ) : ContDiff ℝ 1 (χC m) := Complex.ofRealCLM.contDiff.comp (hχ m)
  let φ : ℕ → (Fin (n + 1) → ℂ) → ℂ := fun m x => χC m x * g x
  have hφ (m : ℕ) : ContDiff ℝ 1 (φ m) := (hχC m).mul hg
  have hφK (m : ℕ) : HasCompactSupport (φ m) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin (n + 1) → ℂ) (2 * ((m : ℝ) + 1)))
      fun x hx => ?_
    have hx' : 2 * ((m : ℝ) + 1) ≤ ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le
    simp [φ, χC, χ, spatialCut_eq_zero h0 hx']
  have hχ01 (m : ℕ) (x : Fin (n + 1) → ℂ) : χ m x ∈ Set.Icc (0 : ℝ) 1 := hI _
  have hχ1 (x : Fin (n + 1) → ℂ) : ∀ᶠ m in atTop, χ m x = 1 := by
    obtain ⟨M, hM⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop M] with m hm
    exact spatialCut_eq_one h1 (by
      have : (M : ℝ) ≤ m := by exact_mod_cast hm
      linarith)
  have hdχ0 (x : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : ∀ᶠ m in atTop, dslot (χC m) i x = 0 := by
    obtain ⟨M, hM⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop M] with m hm
    have hfd : fderiv ℝ (χ m) x = 0 := by
      have hev : χ m =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        have hball : Metric.ball (0 : Fin (n + 1) → ℂ) ((m : ℝ) + 1) ∈ 𝓝 x :=
          Metric.isOpen_ball.mem_nhds (by
            rw [Metric.mem_ball, dist_zero_right]
            have : (M : ℝ) ≤ m := by exact_mod_cast hm
            linarith)
        filter_upwards [hball] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        exact spatialCut_eq_one h1 hy.le
      rw [hev.fderiv_eq]
      simp
    have := norm_dslot_real_le ((hχ m).differentiable one_ne_zero) i x
    rw [hfd, norm_zero] at this
    exact norm_le_zero_iff.mp this
  have hdφ (m : ℕ) (i : Fin (n + 1)) (x : Fin (n + 1) → ℂ) :
      dslot (φ m) i x = dslot (χC m) i x * g x + χC m x * dslot g i x := by
    have hu1 : DifferentiableAt ℝ (fun w => χC m (Function.update x i w)) (x i) :=
      ((hχC m).differentiable one_ne_zero _).comp _
        ((hasFDerivAt_update (𝕜 := ℝ) x (x i)).differentiableAt)
    have hu2 : DifferentiableAt ℝ (fun w => g (Function.update x i w)) (x i) :=
      (hg.differentiable one_ne_zero _).comp _
        ((hasFDerivAt_update (𝕜 := ℝ) x (x i)).differentiableAt)
    unfold dslot
    rw [show (fun w => φ m (Function.update x i w)) =
      fun w => χC m (Function.update x i w) * g (Function.update x i w) from rfl,
      palmDbar_mul hu1 hu2, Function.update_eq_self]
  have hmeasK (m : ℕ) : IsFiniteMeasureOnCompacts (palmGaussianReference (n + 1)) := inferInstance
  have hΦm (m : ℕ) : MemLp (φ m) 2 (palmGaussianReference (n + 1)) :=
    (hφ m).continuous.memLp_of_hasCompactSupport (hφK m)
  have hDm (m : ℕ) (i : Fin (n + 1)) : MemLp (dslot (φ m) i) 2 (palmGaussianReference (n + 1)) :=
    (dslot_continuous (hφ m) i).memLp_of_hasCompactSupport (dslot_hasCompactSupport (hφ m) (hφK m) i)
  have hbound (m : ℕ) := projection_bound_compact (hφ m) (hφK m) ((hΦm m).toLp _)
    (hΦm m).coeFn_toLp (fun i => (hDm m i).toLp _) fun i => (hDm m i).coeFn_toLp
  -- convergence of the tests
  have hg2i : Integrable (fun x => ‖g x‖ ^ 2) (palmGaussianReference (n + 1)) :=
    (memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).mp hg2
  have hconvΦ : Tendsto (fun m => (hΦm m).toLp (φ m)) atTop (𝓝 u) := by
    refine tendsto_Lp_of_integral (fun m => (hΦm m).coeFn_toLp) hu ?_
    have hlim := tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ ^ 2)
      (F := fun m x => ‖φ m x - g x‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun m => (((hφ m).continuous.sub hg.continuous).norm.pow 2).aestronglyMeasurable) hg2i
      (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · simpa using hlim
    · rw [Real.norm_of_nonneg (by positivity)]
      have h01 := hχ01 m x
      have : ‖φ m x - g x‖ = |χ m x - 1| * ‖g x‖ := by
        simp only [φ, χC]
        rw [show (χ m x : ℂ) * g x - g x = ((χ m x - 1 : ℝ) : ℂ) * g x by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [this, mul_pow]
      have : |χ m x - 1| ^ 2 ≤ 1 := by
        rw [sq_abs]; nlinarith [h01.1, h01.2]
      nlinarith [sq_nonneg ‖g x‖]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχ1 x] with m hm
      simp [φ, χC, hm]
  have hconvD (i : Fin (n + 1)) :
      Tendsto (fun m => (hDm m i).toLp (dslot (φ m) i)) atTop (𝓝 ((hdg i).toLp _)) := by
    refine tendsto_Lp_of_integral (fun m => (hDm m i).coeFn_toLp) (hdg i).coeFn_toLp ?_
    have hdgi : Integrable (fun x => ‖dslot g i x‖ ^ 2) (palmGaussianReference (n + 1)) :=
      (memLp_two_iff_integrable_sq_norm (hdg i).aestronglyMeasurable).mp (hdg i)
    have hlim := tendsto_integral_of_dominated_convergence
      (fun x => 2 * (B ^ 2 * ‖g x‖ ^ 2) + 2 * ‖dslot g i x‖ ^ 2)
      (F := fun m x => ‖dslot (φ m) i x - dslot g i x‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun m => (((dslot_continuous (hφ m) i).sub (dslot_continuous hg i)).norm.pow 2).aestronglyMeasurable)
      (((hg2i.const_mul _).const_mul _).add (hdgi.const_mul _))
      (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · simpa using hlim
    · rw [Real.norm_of_nonneg (by positivity), hdφ]
      have h01 := hχ01 m x
      have hb1 : ‖dslot (χC m) i x‖ ≤ B :=
        (norm_dslot_real_le ((hχ m).differentiable one_ne_zero) i x).trans
          (norm_fderiv_spatialCut_le hβ hB hβd m x)
      have heq : dslot (χC m) i x * g x + χC m x * dslot g i x - dslot g i x =
          dslot (χC m) i x * g x + ((χ m x - 1 : ℝ) : ℂ) * dslot g i x := by
        simp only [χC]; push_cast; ring
      rw [heq]
      have hA : ‖dslot (χC m) i x * g x‖ ≤ B * ‖g x‖ := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)
      have hC : ‖((χ m x - 1 : ℝ) : ℂ) * dslot g i x‖ ≤ ‖dslot g i x‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have : |χ m x - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h01.1, h01.2]
        exact (mul_le_mul_of_nonneg_right this (norm_nonneg _)).trans_eq (one_mul _)
      have htri := norm_add_le (dslot (χC m) i x * g x) (((χ m x - 1 : ℝ) : ℂ) * dslot g i x)
      have hBg : 0 ≤ B * ‖g x‖ := mul_nonneg hB (norm_nonneg _)
      nlinarith [sq_nonneg (B * ‖g x‖ - ‖dslot g i x‖), norm_nonneg (dslot (χC m) i x * g x +
        ((χ m x - 1 : ℝ) : ℂ) * dslot g i x), norm_nonneg (dslot g i x)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχ1 x, hdχ0 x i] with m hm hm'
      simp [hdφ, hm, hm', χC]
  -- passing to the limit
  set P := (palmProductHolomorphicSpace (n + 1)).starProjection
  have hL : Tendsto (fun m => ‖(hΦm m).toLp (φ m) - P ((hΦm m).toLp (φ m))‖ ^ 2) atTop
      (𝓝 (‖u - P u‖ ^ 2)) :=
    ((hconvΦ.sub (P.continuous.tendsto u |>.comp hconvΦ)).norm).pow 2
  have hR : Tendsto (fun m => ∑ i, ‖(hDm m i).toLp (dslot (φ m) i)‖ ^ 2) atTop
      (𝓝 (∑ i, ‖(hdg i).toLp (dslot g i)‖ ^ 2)) :=
    tendsto_finsetSum _ fun i _ => ((hconvD i).norm).pow 2
  have hfin := le_of_tendsto_of_tendsto' hL hR hbound
  refine hfin.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [lpComplex_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [(hdg i).coeFn_toLp] with x hx
  rw [hx]
  rfl


/-! ## Exports -/

/-- The finite (4.7)+(4.8) family, unconditionally. -/
theorem palmFiniteIntrinsicFamily_holds : PalmFiniteIntrinsicFamily :=
  palmFiniteIntrinsicFamily_of_groundProjection palmGaussianGroundProjection_holds

/-- The finite single-hole (4.9) family, unconditionally. -/
theorem palmFiniteHoleFamily_holds : PalmFiniteHoleFamily :=
  palmFiniteHoleFamily_of_groundProjection palmGaussianGroundProjection_holds

/-- Reduction of the four P5 targets to the four open limit inputs (a)–(d) of the
split finite-to-Palm transfer. Both finite analytic inputs are proved. This is a
reduction theorem only. -/
theorem p5Targets_of_split (hrep : PalmCompactLocalRepresentation)
    (hen : PalmLocalOccurrenceEnergyLimit) (hpole : PalmPolePairingLimit)
    (happ : PalmFirstModeLocalApproximation) :
    P5Intrinsic ∧ P5Dipole ∧ P5ForceSupport ∧ FixedSpace :=
  p5Targets_of_projection_split palmGaussianGroundProjection_holds hrep hen hpole happ


/-! # FL3-PALM-GAP5C3: the four open limit inputs and the unconditional P5 targets

(a) `palmCompactLocalRepresentation_holds`, (c) `palmPolePairingLimit_holds` and
(d) `palmFirstModeLocalApproximation_holds` prove the open propositions as stated.
(b) is proved for the canonical compact factorial representatives
(`palmCanonicalOccurrenceEnergyLimit`); the literal form is reduced to
`PalmLocalTupleIdentification`. The canonical representatives give the
unconditional transfer `palmFiniteToPalmTransfer_holds` and the four P5 targets
`p5Targets_holds`. -/

/-! ## Compact factorial local representatives -/

section CompactRep

open scoped ContDiff

/-- The slot gradient of a differentiable tuple function, through its Fréchet derivative. -/
theorem palmSlotGradient_eq {N : ℕ} {Φ : (Fin N → ℂ) → ℝ} {x : Fin N → ℂ}
    (hΦ : DifferentiableAt ℝ Φ x) (i : Fin N) :
    gradient (fun z => Φ (Function.update x i z)) (x i) =
      (InnerProductSpace.toDual ℝ ℂ).symm
        ((fderiv ℝ Φ x).comp (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℂ)))) := by
  classical
  have h1 := hasFDerivAt_update (𝕜 := ℝ) (i := i) x (x i)
  have h3 : HasFDerivAt Φ (fderiv ℝ Φ x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact hΦ.hasFDerivAt
  have h4 := h3.comp (x i) h1
  unfold gradient
  rw [show (fun z => Φ (Function.update x i z)) = Φ ∘ Function.update x i from rfl, h4.fderiv]

theorem palmSlotGradient_norm_le {N : ℕ} {Φ : (Fin N → ℂ) → ℝ} {x : Fin N → ℂ}
    (hΦ : DifferentiableAt ℝ Φ x) (i : Fin N) :
    ‖gradient (fun z => Φ (Function.update x i z)) (x i)‖ ≤ ‖fderiv ℝ Φ x‖ := by
  classical
  rw [palmSlotGradient_eq hΦ i, LinearIsometryEquiv.norm_map]
  refine ((fderiv ℝ Φ x).opNorm_comp_le _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have hs : (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℂ)) v :
      Fin N → ℂ) = Pi.single i v := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hs, Pi.norm_single, one_mul]

/-- Reading a tuple through an embedding. -/
def palmTupleRead {k N : ℕ} (a : Fin k ↪ Fin N) : (Fin N → ℂ) →L[ℝ] (Fin k → ℂ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (a j)

theorem palmTupleRead_norm_le {k N : ℕ} (a : Fin k ↪ Fin N) : ‖palmTupleRead a‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun j => ?_
  exact norm_le_pi_norm y (a j)

open Classical in
/-- Number of embeddings whose image lies in a given window. -/
theorem palm_card_emb_window_le {k N : ℕ} (x : Fin N → ℂ) (B : Set ℂ) :
    (Finset.univ.filter (fun a : Fin k ↪ Fin N => ∀ l, x (a l) ∈ B)).card ≤
      (Finset.univ.filter (fun j : Fin N => x j ∈ B)).card ^ k := by
  classical
  let J := Finset.univ.filter (fun j : Fin N => x j ∈ B)
  have h := Finset.card_le_card_of_injOn (fun a : Fin k ↪ Fin N => (⇑a : Fin k → Fin N))
    (s := Finset.univ.filter (fun a : Fin k ↪ Fin N => ∀ l, x (a l) ∈ B))
    (t := Fintype.piFinset fun _ : Fin k => J) (fun a ha => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and] at ha
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro l
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ha l) (fun a _ b _ hab => DFunLike.coe_injective hab)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- Uniform data of a smooth compactly supported kernel. -/
theorem palm_kernel_data {k : ℕ} {f : (Fin k → ℂ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧ (∀ x, ‖f x‖ ≤ M) ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ M) ∧
      ∀ x : Fin k → ℂ, (∃ j, x j ∉ Metric.ball (0 : ℂ) R) → x ∉ tsupport f := by
  obtain ⟨R0, hR0⟩ := hc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M0, hM0⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨M1, hM1⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  refine ⟨max R0 0 + 1, max (max M0 M1) 0, by positivity, le_max_right _ _,
    fun x => (hM0 x).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun x => (hM1 x).trans ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩
  rintro x ⟨j, hj⟩ hx
  apply hj
  have hxR : ‖x‖ ≤ R0 := by simpa using hR0 hx
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_le_of_lt ((norm_le_pi_norm x j).trans (hxR.trans (le_max_left _ _))) (lt_add_one _)

open Classical in
theorem palm_ofTuple_count {N : ℕ} {B : Set ℂ} (hB : MeasurableSet B) (x : Fin N → ℂ) :
    ((ofTuple x).toMeasure B).toReal = (Finset.univ.filter (fun j : Fin N => x j ∈ B)).card := by
  classical
  rw [Ginibre.ConfSpace.ofTuple_toMeasure, Ginibre.ConfSpace.conf_apply_eq_card x hB,
    ENNReal.toReal_natCast]

/-- The labelled kernel sum of a compact kernel. -/
def palmKernelSum {k N : ℕ} (f : (Fin k → ℂ) → ℝ) (x : Fin N → ℂ) : ℝ :=
  ∑ a : Fin k ↪ Fin N, f (x ∘ a)

theorem hasFDerivAt_palmKernelSum {k N : ℕ} {f : (Fin k → ℂ) → ℝ} (hf : Differentiable ℝ f)
    (x : Fin N → ℂ) :
    HasFDerivAt (palmKernelSum f)
      (∑ a : Fin k ↪ Fin N, (fderiv ℝ f (x ∘ a)).comp (palmTupleRead a)) x := by
  have hd (a : Fin k ↪ Fin N) : HasFDerivAt (fun y : Fin N → ℂ => f (palmTupleRead a y))
      ((fderiv ℝ f (palmTupleRead a x)).comp (palmTupleRead a)) x :=
    (hf (palmTupleRead a x)).hasFDerivAt.comp x (palmTupleRead a).hasFDerivAt
  exact HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => hd a

theorem palmKernelSum_bounds {k N : ℕ} {f : (Fin k → ℂ) → ℝ} (hf : Differentiable ℝ f)
    {B : Set ℂ} (hB : MeasurableSet B) {M : ℝ} (hM0 : ∀ x, ‖f x‖ ≤ M)
    (hM1 : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    (hs : ∀ x : Fin k → ℂ, (∃ j, x j ∉ B) → x ∉ tsupport f) (x : Fin N → ℂ) :
    ‖palmKernelSum f x‖ ≤ M * ((ofTuple x).toMeasure B).toReal ^ k ∧
      ‖fderiv ℝ (palmKernelSum f) x‖ ≤ M * ((ofTuple x).toMeasure B).toReal ^ k := by
  classical
  rw [palm_ofTuple_count hB]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hM0 0)
  let S := Finset.univ.filter (fun a : Fin k ↪ Fin N => ∀ l, x (a l) ∈ B)
  have hcard : (S.card : ℝ) ≤ ((Finset.univ.filter (fun j : Fin N => x j ∈ B)).card : ℝ) ^ k := by
    exact_mod_cast palm_card_emb_window_le x B
  have hout (a : Fin k ↪ Fin N) (ha : a ∉ S) : x ∘ a ∉ tsupport f := by
    apply hs
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at ha
    exact ha
  have hsum (g : (Fin k ↪ Fin N) → ℝ) (hgM : ∀ a, g a ≤ M)
      (hgz : ∀ a ∉ S, g a = 0) : ∑ a, g a ≤ M * (S.card : ℝ) := by
    calc ∑ a, g a ≤ ∑ a : Fin k ↪ Fin N, (if (∀ l, x (a l) ∈ B) then M else 0) := by
          refine Finset.sum_le_sum fun a _ => ?_
          split_ifs with h
          · exact hgM a
          · exact (hgz a (by simpa [S] using h)).le
      _ = M * S.card := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  constructor
  · refine (norm_sum_le _ _).trans ?_
    refine (hsum (fun a => ‖f (x ∘ a)‖) (fun a => hM0 _) ?_).trans
      (mul_le_mul_of_nonneg_left hcard hM)
    intro a ha
    rw [image_eq_zero_of_notMem_tsupport (hout a ha), norm_zero]
  · rw [(hasFDerivAt_palmKernelSum hf x).fderiv]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun (a : Fin k ↪ Fin N) _ => ((fderiv ℝ f (x ∘ a)).opNorm_comp_le _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (palmTupleRead_norm_le a))).trans ?_
    refine (hsum (fun a => ‖fderiv ℝ f (x ∘ a)‖) (fun a => hM1 _) ?_).trans
      (mul_le_mul_of_nonneg_left hcard hM)
    intro a ha
    have h0 : fderiv ℝ f (x ∘ a) = 0 := by
      by_contra hne
      exact hout a ha (support_fderiv_subset ℝ (Function.mem_support.mpr hne))
    rw [h0, norm_zero]

/-- Window restriction of a tuple configuration after deleting a point outside the window. -/
theorem palm_restrict_delete {n : ℕ} {B : Set ℂ} (hB : MeasurableSet B) (x : Fin (n + 1) → ℂ)
    (i : Fin (n + 1)) (hi : x i ∉ B) :
    (ofTuple x).toMeasure.restrict B = (ofTuple (x ∘ i.succAbove)).toMeasure.restrict B := by
  rw [Ginibre.ConfSpace.ofTuple_toMeasure, Ginibre.ConfSpace.ofTuple_toMeasure]
  unfold Ginibre.Finite.conf
  rw [Fin.sum_univ_succAbove _ i, Measure.restrict_add]
  have h0 : (Measure.dirac (x i)).restrict B = 0 := by
    classical
    rw [MeasureTheory.restrict_dirac' hB]
    simp [hi]
  rw [h0, zero_add]
  rfl


/-- A measurable statistic local in a centred ball, with polynomial window-count
growth of its value and of the Fréchet derivative of all its labelled tuple
restrictions. -/
structure PalmBallTupleStat (F : Conf → ℝ) (R C : ℝ) (d : ℕ) : Prop where
  measurable : Measurable F
  local_eq : ∀ ξ η : Conf, ξ.toMeasure.restrict (Metric.ball 0 R) =
    η.toMeasure.restrict (Metric.ball 0 R) → F ξ = F η
  const_nonneg : 0 ≤ C
  count_bound : ∀ ξ, |F ξ| ≤ C * (1 + (ξ.toMeasure (Metric.ball 0 R)).toReal) ^ d
  contDiff : ∀ N : ℕ, ContDiff ℝ 1 (fun x : Fin N → ℂ => F (ofTuple x))
  fderiv_bound : ∀ (N : ℕ) (x : Fin N → ℂ),
    ‖fderiv ℝ (fun x : Fin N → ℂ => F (ofTuple x)) x‖ ≤
      C * (1 + ((ofTuple x).toMeasure (Metric.ball 0 R)).toReal) ^ d

theorem palm_memLp_holomorphicGround (N : ℕ) :
    MemLp (palmHolomorphicGround N) 2 (palmGaussianReference N) := by
  have hc : Continuous (palmHolomorphicGround N) := (contDiff_palmHolomorphicGround N).continuous
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
    ⟨(hc.norm.pow 2).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have he : (fun x => ‖‖palmHolomorphicGround N x‖ ^ 2‖ₑ) =
      fun x => ENNReal.ofReal (‖palmHolomorphicGround N x‖ ^ 2) := by
    funext x
    rw [Real.enorm_eq_ofReal (sq_nonneg _)]
  rw [he, palmHolomorphicGround_square_mass]
  exact ENNReal.one_lt_top

theorem PalmBallTupleStat.toLocal {F : Conf → ℝ} {R C : ℝ} {d : ℕ}
    (h : PalmBallTupleStat F R C d) : PalmLocalTupleStat F (Metric.ball 0 R) C d where
  measurableSet := measurableSet_ball
  isBounded := Metric.isBounded_ball
  measurable := h.measurable
  local_eq := h.local_eq
  const_nonneg := h.const_nonneg
  count_bound := h.count_bound
  contDiff n := h.contDiff (n + 1)
  gradient_bound n x i :=
    (palmSlotGradient_norm_le (((h.contDiff (n + 1)).differentiable one_ne_zero) x) i).trans
      (h.fderiv_bound (n + 1) x)
  dbar_memLp n c i := by
    let Φ := fun x : Fin (n + 1) → ℂ => F (ofTuple x)
    have hΦ : ContDiff ℝ 1 Φ := h.contDiff (n + 1)
    have hT : ContDiff ℝ 1 (palmGaussianGroundTest Φ c) := by
      unfold palmGaussianGroundTest
      exact (Complex.ofRealCLM.contDiff.comp (hΦ.sub contDiff_const)).mul
        (contDiff_palmHolomorphicGround (n + 1))
    have hcont : Continuous (palmGaussianGroundDbar Φ c i) := dslot_continuous hT i
    let K := C * (1 + (n + 1 : ℝ)) ^ d
    refine (palm_memLp_holomorphicGround (n + 1)).of_le_mul (c := K / 2)
      hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hr : Differentiable ℝ (fun z : ℂ => Function.update x i z) := by
      apply differentiable_pi.mpr
      intro j
      by_cases hj : j = i <;> simp [Function.update, hj]
    have hC' : Differentiable ℂ (fun z : ℂ => Function.update x i z) := by
      apply differentiable_pi.mpr
      intro j
      by_cases hj : j = i <;> simp [Function.update, hj]
    have hF : DifferentiableAt ℝ (fun z => Φ (Function.update x i z) - c) (x i) :=
      ((hΦ.differentiable one_ne_zero).comp hr (x i)).sub_const c
    have hG : DifferentiableAt ℂ (fun z => palmHolomorphicGround (n + 1) (Function.update x i z))
        (x i) := ((palmHolomorphicGround_differentiable (n + 1)).comp hC') (x i)
    have hsq := palmDbar_real_mul_holomorphic_norm_sq hF hG
    have hgrad : gradient (fun z => Φ (Function.update x i z) - c) (x i) =
        gradient (fun z => Φ (Function.update x i z)) (x i) := by
      unfold gradient
      rw [fderiv_sub_const]
    rw [hgrad, Function.update_eq_self] at hsq
    have hgb : ‖gradient (fun z => Φ (Function.update x i z)) (x i)‖ ≤ K := by
      refine (palmSlotGradient_norm_le ((hΦ.differentiable one_ne_zero) x) i).trans
        ((h.fderiv_bound (n + 1) x).trans ?_)
      have := tuple_count_le (measurableSet_ball : MeasurableSet (Metric.ball (0 : ℂ) R)) x
      have := h.const_nonneg
      show _ ≤ C * (1 + (n + 1 : ℝ)) ^ d
      gcongr
    have hK : 0 ≤ K := (norm_nonneg _).trans hgb
    change ‖palmDbar (fun z => ((Φ (Function.update x i z) - c : ℝ) : ℂ) *
      palmHolomorphicGround (n + 1) (Function.update x i z)) (x i)‖ ≤ _
    have h1 : ‖palmDbar (fun z => ((Φ (Function.update x i z) - c : ℝ) : ℂ) *
        palmHolomorphicGround (n + 1) (Function.update x i z)) (x i)‖ ^ 2 ≤
        (K / 2 * ‖palmHolomorphicGround (n + 1) x‖) ^ 2 := by
      rw [hsq]
      have := pow_le_pow_left₀ (norm_nonneg _) hgb 2
      nlinarith [sq_nonneg ‖palmHolomorphicGround (n + 1) x‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1
  deletion_local n x i hi := h.local_eq _ _ (palm_restrict_delete measurableSet_ball x i hi)

theorem palmBallTupleStat_zero : PalmBallTupleStat 0 1 0 0 where
  measurable := measurable_const
  local_eq _ _ _ := rfl
  const_nonneg := le_rfl
  count_bound _ := by simp
  contDiff _ := contDiff_const
  fderiv_bound _ _ := by simp

private theorem ball_count_mono {ξ : Conf} {R R' : ℝ} (h : R ≤ R') :
    (ξ.toMeasure (Metric.ball 0 R)).toReal ≤ (ξ.toMeasure (Metric.ball 0 R')).toReal :=
  ENNReal.toReal_mono (ξ.lt_top_of_bounded Metric.isBounded_ball).ne
    (measure_mono (Metric.ball_subset_ball h))

private theorem pow_count_mono {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') {d d' : ℕ} (hd : d ≤ d') :
    (1 + t) ^ d ≤ (1 + t') ^ d' :=
  (pow_le_pow_left₀ (by linarith) (by linarith) d).trans
    (pow_le_pow_right₀ (by linarith) hd)

private theorem restrict_ball_mono {ξ η : Conf} {R R' : ℝ} (h : R ≤ R')
    (he : ξ.toMeasure.restrict (Metric.ball 0 R') = η.toMeasure.restrict (Metric.ball 0 R')) :
    ξ.toMeasure.restrict (Metric.ball 0 R) = η.toMeasure.restrict (Metric.ball 0 R) := by
  rw [← Measure.restrict_restrict_of_subset (Metric.ball_subset_ball h) (μ := ξ.toMeasure), he,
    Measure.restrict_restrict_of_subset (Metric.ball_subset_ball h)]

theorem PalmBallTupleStat.add {F G : Conf → ℝ} {R C R' C' : ℝ} {d d' : ℕ}
    (hF : PalmBallTupleStat F R C d) (hG : PalmBallTupleStat G R' C' d') :
    PalmBallTupleStat (F + G) (max R R') (C + C') (max d d') where
  measurable := hF.measurable.add hG.measurable
  local_eq ξ η he := by
    simp only [Pi.add_apply]
    rw [hF.local_eq ξ η (restrict_ball_mono (le_max_left _ _) he),
      hG.local_eq ξ η (restrict_ball_mono (le_max_right _ _) he)]
  const_nonneg := add_nonneg hF.const_nonneg hG.const_nonneg
  count_bound ξ := by
    have h1 := hF.count_bound ξ
    have h2 := hG.count_bound ξ
    have hp1 := pow_count_mono ENNReal.toReal_nonneg (ball_count_mono (ξ := ξ) (le_max_left R R'))
      (le_max_left d d')
    have hp2 := pow_count_mono ENNReal.toReal_nonneg (ball_count_mono (ξ := ξ) (le_max_right R R'))
      (le_max_right d d')
    have := hF.const_nonneg
    have := hG.const_nonneg
    simp only [Pi.add_apply]
    refine (abs_add_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hp1 hF.const_nonneg,
      mul_le_mul_of_nonneg_left hp2 hG.const_nonneg]
  contDiff N := (hF.contDiff N).add (hG.contDiff N)
  fderiv_bound N x := by
    have hd : fderiv ℝ (fun x : Fin N → ℂ => (F + G) (ofTuple x)) x =
        fderiv ℝ (fun x : Fin N → ℂ => F (ofTuple x)) x +
          fderiv ℝ (fun x : Fin N → ℂ => G (ofTuple x)) x :=
      fderiv_add (((hF.contDiff N).differentiable one_ne_zero) x)
        (((hG.contDiff N).differentiable one_ne_zero) x)
    rw [hd]
    have hp1 := pow_count_mono ENNReal.toReal_nonneg
      (ball_count_mono (ξ := ofTuple x) (le_max_left R R')) (le_max_left d d')
    have hp2 := pow_count_mono ENNReal.toReal_nonneg
      (ball_count_mono (ξ := ofTuple x) (le_max_right R R')) (le_max_right d d')
    refine (norm_add_le _ _).trans ?_
    nlinarith [hF.fderiv_bound N x, hG.fderiv_bound N x,
      mul_le_mul_of_nonneg_left hp1 hF.const_nonneg,
      mul_le_mul_of_nonneg_left hp2 hG.const_nonneg]

theorem PalmBallTupleStat.smul {F : Conf → ℝ} {R C : ℝ} {d : ℕ}
    (hF : PalmBallTupleStat F R C d) (c : ℝ) : PalmBallTupleStat (c • F) R (|c| * C) d where
  measurable := hF.measurable.const_smul c
  local_eq ξ η he := by simp only [Pi.smul_apply]; rw [hF.local_eq ξ η he]
  const_nonneg := mul_nonneg (abs_nonneg c) hF.const_nonneg
  count_bound ξ := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF.count_bound ξ) (abs_nonneg c)
  contDiff N := (hF.contDiff N).const_smul c
  fderiv_bound N x := by
    have hd : fderiv ℝ (fun x : Fin N → ℂ => (c • F) (ofTuple x)) x =
        c • fderiv ℝ (fun x : Fin N → ℂ => F (ofTuple x)) x :=
      fderiv_const_smul (((hF.contDiff N).differentiable one_ne_zero) x) c
    rw [hd, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF.fderiv_bound N x) (abs_nonneg c)

theorem palmBallTupleStat_compactFactorial {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ R M : ℝ, PalmBallTupleStat (compactFactorialStatistic f) R M k := by
  obtain ⟨R, M, hR, hM, hM0, hM1, hs⟩ := palm_kernel_data hf hc
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  have hs' : ∀ x : Fin k → ℂ, (∃ j, x j ∉ Metric.ball (0 : ℂ) R) → f x = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport (hs x hx)
  have hloc : ∀ ξ η : Conf, ξ.toMeasure.restrict (Metric.ball 0 R) =
      η.toMeasure.restrict (Metric.ball 0 R) →
      compactFactorialStatistic f ξ = compactFactorialStatistic f η :=
    fun ξ η he => compactFactorial_eq_of_restrict hs' he
  have htup (N : ℕ) : (fun x : Fin N → ℂ => compactFactorialStatistic f (ofTuple x)) =
      palmKernelSum f := funext fun x => compactFactorial_ofTuple f x
  have hcd (N : ℕ) : ContDiff ℝ 1 (fun x : Fin N → ℂ => compactFactorialStatistic f (ofTuple x)) := by
    rw [htup]
    unfold palmKernelSum
    exact (ContDiff.sum fun a _ => hf.comp (palmTupleRead a).contDiff).of_le (by simp)
  have hmono (t : ℝ) (ht : 0 ≤ t) : M * t ^ k ≤ M * (1 + t) ^ k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht (by linarith) k) hM
  refine ⟨R, M, (compactFactorial_mem_Csector hf hc).1, hloc, hM, fun ξ => ?_, hcd,
    fun N x => ?_⟩
  · obtain ⟨n, w, hw⟩ := Ginibre.Core.exists_tuple_restrict ξ 0 R
    have hrw : ξ.toMeasure.restrict (Metric.ball 0 R) =
        (ofTuple w).toMeasure.restrict (Metric.ball 0 R) := by
      rw [Ginibre.ConfSpace.ofTuple_toMeasure, ← hw, Measure.restrict_restrict_of_subset subset_rfl]
    have hcount : ξ.toMeasure (Metric.ball 0 R) = (ofTuple w).toMeasure (Metric.ball 0 R) := by
      rw [← Measure.restrict_apply_self, hrw, Measure.restrict_apply_self]
    rw [hloc _ _ hrw, compactFactorial_ofTuple, hcount, ← Real.norm_eq_abs]
    exact ((palmKernelSum_bounds hdf measurableSet_ball hM0 hM1 hs w).1).trans
      (hmono _ ENNReal.toReal_nonneg)
  · rw [htup]
    exact ((palmKernelSum_bounds hdf measurableSet_ball hM0 hM1 hs x).2).trans
      (hmono _ ENNReal.toReal_nonneg)

/-- The span of compact factorial statistics whose kernels satisfy a property. -/
def palmCompactFactorialSpanOf (P : ∀ k : ℕ, ((Fin k → ℂ) → ℝ) → Prop) :
    Submodule ℝ (Conf → ℝ) :=
  Submodule.span ℝ {g | ∃ (k : ℕ) (f : (Fin k → ℂ) → ℝ), P k f ∧ ContDiff ℝ ∞ f ∧
    HasCompactSupport f ∧ g = compactFactorialStatistic f}

theorem palmBallTupleStat_of_mem_span {P : ∀ k : ℕ, ((Fin k → ℂ) → ℝ) → Prop} {F : Conf → ℝ}
    (hF : F ∈ palmCompactFactorialSpanOf P) : ∃ R C d, PalmBallTupleStat F R C d := by
  induction hF using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k, f, -, hf, hc, rfl⟩ := hg
    obtain ⟨R, M, h⟩ := palmBallTupleStat_compactFactorial hf hc
    exact ⟨R, M, k, h⟩
  | zero => exact ⟨1, 0, 0, palmBallTupleStat_zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨R, C, d, hx⟩ := hx
    obtain ⟨R', C', d', hy⟩ := hy
    exact ⟨_, _, _, hx.add hy⟩
  | smul c x _ hx =>
    obtain ⟨R, C, d, hx⟩ := hx
    exact ⟨_, _, _, hx.smul c⟩

theorem palmCompactFactorialSpanOf_le_Csector (P : ∀ k : ℕ, ((Fin k → ℂ) → ℝ) → Prop) :
    palmCompactFactorialSpanOf P ≤ Ginibre.Core.CsectorSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k, f, -, hf, hc, rfl⟩
  exact compactFactorial_mem_Csector hf hc

end CompactRep


/-! ## Canonical representatives and the occurrence-energy limit -/

section CanonEnergy

open private move_restrict_eq_tuple grad_eq_zero_outside mem_window_of_tuple
  from Ginibre.Core.CoreSum

open scoped ContDiff

theorem palm_kinGrad_add {G H : Conf → ℝ} (hG : G ∈ Ginibre.Core.Csector)
    (hH : H ∈ Ginibre.Core.Csector) (p : Conf × ℂ) :
    GinInst.kin.grad (G + H) p = GinInst.kin.grad G p + GinInst.kin.grad H p := by
  have h1 := hasGradientAt_iff_hasFDerivAt.mp
    (Ginibre.Static.Kinematics.hasGradientAt_grad (Ginibre.Core.guard_kin_Csector hG) p)
  have h2 := hasGradientAt_iff_hasFDerivAt.mp
    (Ginibre.Static.Kinematics.hasGradientAt_grad (Ginibre.Core.guard_kin_Csector hH) p)
  have h3 : HasGradientAt (fun h => (G + H) (GinInst.kin.move p h))
      (GinInst.kin.grad G p + GinInst.kin.grad H p) 0 := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact h1.add h2
  exact h3.gradient

theorem palm_kinGrad_smul {G : Conf → ℝ} (hG : G ∈ Ginibre.Core.Csector) (c : ℝ)
    (p : Conf × ℂ) : GinInst.kin.grad (c • G) p = c • GinInst.kin.grad G p := by
  have h1 := hasGradientAt_iff_hasFDerivAt.mp
    (Ginibre.Static.Kinematics.hasGradientAt_grad (Ginibre.Core.guard_kin_Csector hG) p)
  have h3 : HasGradientAt (fun h => (c • G) (GinInst.kin.move p h))
      (c • GinInst.kin.grad G p) 0 := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact h1.const_smul c
  exact h3.gradient

theorem palm_kinGrad_zero (p : Conf × ℂ) : GinInst.kin.grad (0 : Conf → ℝ) p = 0 := by
  have h3 : HasGradientAt (fun h => (0 : Conf → ℝ) (GinInst.kin.move p h)) 0 0 := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hasFDerivAt_const 0 0
  exact h3.gradient

/-- The occurrence derivative of a compact factorial vector is the particle
gradient of its statistic. -/
theorem palm_occDer_compactFactorial {u : RelDom} {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hu : relativeForm.incl u =ᵐ[palmLaw] compactFactorialStatistic f) :
    (occDer u : Conf × ℂ → ℂ) =ᵐ[GinInst.νs] GinInst.kin.grad (compactFactorialStatistic f) := by
  let h := compactFactorialMembership k f hf hc
  let hL : Ginibre.Static.IsL2 palmLaw GinInst.νs
      (GinInst.kin.trialOf (compactFactorialStatistic f)) := ⟨h.1.2.1, h.2, h.1.2.2⟩
  have huv : u = sectorVector h.1.1 hL := by
    apply relativeForm.injective
    apply Lp.ext
    exact hu.trans (value_sectorVector_ae h.1.1 hL).symm
  have ht := triple_sectorVector h.1.1 hL
  subst huv
  have hz : occDer (sectorVector h.1.1 hL) = hL.2.2.toLp _ := congrArg (fun z => z.2.2) ht
  rw [hz]
  exact hL.2.2.coeFn_toLp

/-- Every vector of the span of a family of compact factorial vectors has a
canonical representative in the corresponding statistic span, with the
occurrence derivative given by the particle gradient. -/
theorem palm_exists_canon {P : ∀ k : ℕ, ((Fin k → ℂ) → ℝ) → Prop} {S : Set RelDom}
    (hS : ∀ u ∈ S, ∃ (k : ℕ) (f : (Fin k → ℂ) → ℝ), P k f ∧ ContDiff ℝ ∞ f ∧
      HasCompactSupport f ∧ relativeForm.incl u =ᵐ[palmLaw] compactFactorialStatistic f)
    {u : RelDom} (hu : u ∈ Submodule.span ℝ S) :
    ∃ G ∈ palmCompactFactorialSpanOf P, relativeForm.incl u =ᵐ[palmLaw] G ∧
      (occDer u : Conf × ℂ → ℂ) =ᵐ[GinInst.νs] GinInst.kin.grad G := by
  have hCs := palmCompactFactorialSpanOf_le_Csector P
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨k, f, hP, hf, hc, hval⟩ := hS v hv
    refine ⟨compactFactorialStatistic f, Submodule.subset_span ⟨k, f, hP, hf, hc, rfl⟩, hval, ?_⟩
    exact palm_occDer_compactFactorial hf hc hval
  | zero =>
    refine ⟨0, Submodule.zero_mem _, ?_, ?_⟩
    · rw [map_zero]
      exact Lp.coeFn_zero _ _ _
    · rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 GinInst.νs] with q hq
      rw [hq, palm_kinGrad_zero]
      rfl
  | add x y _ _ hx hy =>
    obtain ⟨G, hG, hGv, hGo⟩ := hx
    obtain ⟨H, hH, hHv, hHo⟩ := hy
    refine ⟨G + H, Submodule.add_mem _ hG hH, ?_, ?_⟩
    · rw [map_add]
      filter_upwards [Lp.coeFn_add (relativeForm.incl x) (relativeForm.incl y), hGv, hHv]
        with η h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Pi.add_apply]
    · rw [map_add]
      filter_upwards [Lp.coeFn_add (occDer x) (occDer y), hGo, hHo] with q h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, palm_kinGrad_add (hCs hG) (hCs hH)]
  | smul c x _ hx =>
    obtain ⟨G, hG, hGv, hGo⟩ := hx
    refine ⟨c • G, Submodule.smul_mem _ c hG, ?_, ?_⟩
    · rw [map_smul]
      filter_upwards [Lp.coeFn_smul c (relativeForm.incl x), hGv] with η h1 h2
      rw [h1, Pi.smul_apply, h2, Pi.smul_apply]
    · rw [map_smul]
      filter_upwards [Lp.coeFn_smul c (occDer x), hGo] with q h1 h2
      rw [h1, Pi.smul_apply, h2, palm_kinGrad_smul (hCs hG)]

/-- (a) Every compact factorial span vector has a local tuple representative. -/
theorem palmCompactLocalRepresentation_holds : PalmCompactLocalRepresentation := by
  intro u hu
  obtain ⟨G, hG, hval, -⟩ := palm_exists_canon (P := fun _ _ => True)
    (S := compactFactorialVectors)
    (fun v hv => by
      obtain ⟨k, f, hf, hc, hv⟩ := hv
      exact ⟨k, f, trivial, hf, hc, hv⟩) hu
  obtain ⟨R, C, d, h⟩ := palmBallTupleStat_of_mem_span hG
  exact ⟨G, _, C, d, h.toLocal, hval⟩



private theorem tuple_count_le_ball {n : ℕ} {R : ℝ} (x : Fin (n + 1) → ℂ) :
    ((ofTuple x).toMeasure (Metric.ball 0 R)).toReal ≤ (n + 1 : ℝ) := by
  classical
  rw [Ginibre.ConfSpace.ofTuple_toMeasure, Ginibre.ConfSpace.conf_apply_eq_card x measurableSet_ball,
    ENNReal.toReal_natCast]
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- A particle move of a tuple configuration is the moved tuple. -/
theorem palm_kin_move_ofTuple {N : ℕ} (x : Fin N → ℂ) (i : Fin N) (h : ℂ) :
    GinInst.kin.move (ofTuple x, x i) h = ofTuple (x + Pi.single i h) := by
  apply Ginibre.ConfSpace.Conf.ext
  have hw : (ofTuple x).toMeasure.restrict univ = Ginibre.Finite.conf x := by
    rw [Measure.restrict_univ, Ginibre.ConfSpace.ofTuple_toMeasure]
  have := move_restrict_eq_tuple hw i h
  rwa [Measure.restrict_univ, Measure.restrict_univ] at this

theorem palm_gradient_translate_eq {N : ℕ} {Φ : (Fin N → ℂ) → ℝ} {x : Fin N → ℂ}
    (hΦ : DifferentiableAt ℝ Φ x) (i : Fin N) :
    gradient (fun h : ℂ => Φ (x + Pi.single i h)) 0 =
      gradient (fun z => Φ (Function.update x i z)) (x i) := by
  classical
  rw [palmSlotGradient_eq hΦ i]
  let L : ℂ →L[ℝ] (Fin N → ℂ) := ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℂ))
  have hs (v : ℂ) : (L v : Fin N → ℂ) = Pi.single i v := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [L]
    · simp [L, hj]
  have hfun : (fun h : ℂ => x + Pi.single i h) = fun h => x + L h := funext fun h => by rw [hs]
  have hin : HasFDerivAt (fun h : ℂ => x + Pi.single i h) L 0 := by
    rw [hfun]; exact L.hasFDerivAt.const_add x
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ x) (x + Pi.single i 0) := by
    simpa using hΦ.hasFDerivAt
  unfold gradient
  rw [show (fun h => Φ (x + Pi.single i h)) = Φ ∘ (fun h => x + Pi.single i h) from rfl,
    (hΦ'.comp 0 hin).fderiv]

/-- The occurrence energy density of a statistic. -/
def palmOccEnergyDensity (G : Conf → ℝ) (η : Conf) : ℝ :=
  ∫ z, ‖GinInst.kin.grad G (η, z)‖ ^ 2 ∂η.toMeasure

private theorem integral_conf_eq_sum {N : ℕ} (w : Fin N → ℂ) (g : ℂ → ℝ) :
    ∫ z, g z ∂Ginibre.Finite.conf w = ∑ j, g (w j) := by
  unfold Ginibre.Finite.conf
  rw [integral_finsetSum_measure]
  · simp [integral_dirac]
  · exact fun _ _ => integrable_dirac (by simp)

theorem palmOccEnergyDensity_ofTuple {G : Conf → ℝ} {N : ℕ}
    (hd : Differentiable ℝ (fun x : Fin N → ℂ => G (ofTuple x))) (x : Fin N → ℂ) :
    palmOccEnergyDensity G (ofTuple x) =
      ∑ i, ‖gradient (fun z => G (ofTuple (Function.update x i z))) (x i)‖ ^ 2 := by
  unfold palmOccEnergyDensity
  rw [Ginibre.ConfSpace.ofTuple_toMeasure, integral_conf_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  unfold Ginibre.Static.Kinematics.grad
  simp_rw [palm_kin_move_ofTuple]
  exact palm_gradient_translate_eq (Φ := fun x : Fin N → ℂ => G (ofTuple x)) (hd x) i

theorem palmOccEnergyDensity_chart {G : Conf → ℝ} {R C : ℝ} {d : ℕ}
    (hb : PalmBallTupleStat G R C d) {η : Conf} {n : ℕ} {w : Fin n → ℂ}
    (hw : η.toMeasure.restrict (Metric.ball 0 (R + 1)) = Ginibre.Finite.conf w) :
    palmOccEnergyDensity G η =
      ∑ j, ‖gradient (fun z => G (ofTuple (Function.update w j z))) (w j)‖ ^ 2 := by
  have hl : Ginibre.Core.IsLocal R G := hb.local_eq
  let B := Metric.ball (0 : ℂ) (R + 1)
  have hatom : ∀ᵐ z ∂η.toMeasure, 0 < η.toMeasure {z} :=
    ae_iff.2 (Ginibre.ConfSpace.Campbell.measure_compl_atoms η)
  have hae : (fun z => ‖GinInst.kin.grad G (η, z)‖ ^ 2) =ᵐ[η.toMeasure]
      B.indicator (fun z => ‖GinInst.kin.grad G (η, z)‖ ^ 2) := by
    filter_upwards [hatom] with z hz
    by_cases hzB : z ∈ B
    · rw [indicator_of_mem hzB]
    · rw [indicator_of_notMem hzB]
      have h1 : 1 ≤ η.toMeasure {z} := by
        obtain ⟨m, hm⟩ := η.count_nat {z} (measurableSet_singleton z) Bornology.isBounded_singleton
        rw [hm] at hz ⊢
        exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hz : 0 < m)
      rw [grad_eq_zero_outside hl η h1 hzB, norm_zero]
      norm_num
  unfold palmOccEnergyDensity
  rw [integral_congr_ae hae, integral_indicator measurableSet_ball, hw, integral_conf_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  unfold Ginibre.Static.Kinematics.grad
  have he : (fun h : ℂ => G (GinInst.kin.move (η, w j) h)) =
      fun h => G (ofTuple (w + Pi.single j h)) := by
    funext h
    apply hl
    have hr := congrArg (fun μ : Measure ℂ => μ.restrict (Metric.ball 0 R))
      (move_restrict_eq_tuple hw j h)
    simpa only [Measure.restrict_restrict_of_subset
      (Metric.ball_subset_ball (by linarith : R ≤ R + 1))] using hr
  rw [he]
  exact palm_gradient_translate_eq (Φ := fun x : Fin n → ℂ => G (ofTuple x))
    (((hb.contDiff n).differentiable one_ne_zero) w) j

theorem PalmBallTupleStat.slotGradient_le {G : Conf → ℝ} {R C : ℝ} {d : ℕ}
    (hb : PalmBallTupleStat G R C d) {N : ℕ} (x : Fin N → ℂ) (i : Fin N) :
    ‖gradient (fun z => G (ofTuple (Function.update x i z))) (x i)‖ ≤
      C * (1 + ((ofTuple x).toMeasure (Metric.ball 0 R)).toReal) ^ d :=
  (palmSlotGradient_norm_le (Φ := fun x : Fin N → ℂ => G (ofTuple x))
    (((hb.contDiff N).differentiable one_ne_zero) x) i).trans (hb.fderiv_bound N x)

theorem palmOccEnergyDensity_measurable {G : Conf → ℝ} (hG : G ∈ Ginibre.Core.Csector) :
    Measurable (palmOccEnergyDensity G) := by
  have hgm : Measurable (GinInst.kin.grad G) := Ginibre.Dyn.UnmarkedCore.particleGrad_measurable hG
  have h := StronglyMeasurable.integral_kernel_prod_right (κ := Ginibre.ConfSpace.Campbell.confKernel)
    (f := fun η z => ‖GinInst.kin.grad G (η, z)‖ ^ 2)
    ((hgm.norm.pow_const 2).stronglyMeasurable)
  have he : (fun η => ∫ z, ‖GinInst.kin.grad G (η, z)‖ ^ 2 ∂Ginibre.ConfSpace.Campbell.confKernel η) =
      palmOccEnergyDensity G := by
    funext η
    rw [Ginibre.ConfSpace.Campbell.confKernel_apply]
    rfl
  rw [← he]
  exact h.measurable

theorem palmOccEnergyDensity_local {G : Conf → ℝ} {R C : ℝ} {d : ℕ}
    (hb : PalmBallTupleStat G R C d) :
    (∀ ξ η : Conf, ξ.toMeasure.restrict (Metric.ball 0 (R + 1)) =
      η.toMeasure.restrict (Metric.ball 0 (R + 1)) →
        palmOccEnergyDensity G ξ = palmOccEnergyDensity G η) ∧
    ∀ ξ, |palmOccEnergyDensity G ξ| ≤
      C ^ 2 * (1 + (ξ.toMeasure (Metric.ball 0 (R + 1))).toReal) ^ (2 * d + 1) := by
  classical
  constructor
  · intro ξ η he
    obtain ⟨n, w, hw⟩ := Ginibre.Core.exists_tuple_restrict ξ 0 (R + 1)
    rw [palmOccEnergyDensity_chart hb hw, palmOccEnergyDensity_chart hb (he ▸ hw)]
  · intro ξ
    obtain ⟨n, w, hw⟩ := Ginibre.Core.exists_tuple_restrict ξ 0 (R + 1)
    rw [palmOccEnergyDensity_chart hb hw]
    have hn : (ξ.toMeasure (Metric.ball 0 (R + 1))).toReal = n := by
      rw [← Measure.restrict_apply_self, hw, Ginibre.ConfSpace.conf_apply_eq_card w measurableSet_ball,
        ENNReal.toReal_natCast]
      have hall : (Finset.univ.filter fun j : Fin n => w j ∈ Metric.ball (0 : ℂ) (R + 1)) =
          Finset.univ := Finset.filter_true_of_mem fun j _ => mem_window_of_tuple hw j
      rw [hall, Finset.card_univ, Fintype.card_fin]
    have hcw : ((ofTuple w).toMeasure (Metric.ball 0 R)).toReal ≤ n := by
      rw [Ginibre.ConfSpace.ofTuple_toMeasure, Ginibre.ConfSpace.conf_apply_eq_card w measurableSet_ball,
        ENNReal.toReal_natCast]
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    rw [hn]
    have hC := hb.const_nonneg
    have hterm (j : Fin n) :
        ‖gradient (fun z => G (ofTuple (Function.update w j z))) (w j)‖ ^ 2 ≤
          C ^ 2 * (1 + (n : ℝ)) ^ (2 * d) := by
      have h1 := (hb.slotGradient_le w j).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by positivity : (0 : ℝ) ≤ 1 + ((ofTuple w).toMeasure (Metric.ball 0 R)).toReal)
          (by linarith : 1 + ((ofTuple w).toMeasure (Metric.ball 0 R)).toReal ≤ 1 + (n : ℝ)) d) hC)
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow, ← pow_mul, mul_comm d 2] at this
      exact this
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc ∑ j, ‖gradient (fun z => G (ofTuple (Function.update w j z))) (w j)‖ ^ 2
        ≤ ∑ _j : Fin n, C ^ 2 * (1 + (n : ℝ)) ^ (2 * d) := Finset.sum_le_sum fun j _ => hterm j
      _ = (n : ℝ) * (C ^ 2 * (1 + (n : ℝ)) ^ (2 * d)) := by simp
      _ ≤ (1 + n) * (C ^ 2 * (1 + (n : ℝ)) ^ (2 * d)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

theorem palm_slotGradient_continuous {N : ℕ} {Φ : (Fin N → ℂ) → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (i : Fin N) : Continuous fun x => gradient (fun z => Φ (Function.update x i z)) (x i) := by
  have he : (fun x => gradient (fun z => Φ (Function.update x i z)) (x i)) = fun x =>
      (InnerProductSpace.toDual ℝ ℂ).symm
        ((fderiv ℝ Φ x).comp (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℂ)))) :=
    funext fun x => palmSlotGradient_eq ((hΦ.differentiable one_ne_zero) x) i
  rw [he]
  exact (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
    ((hΦ.continuous_fderiv one_ne_zero).clm_comp continuous_const)

/-- (b) for canonical representatives: the finite gradient energies converge to
the squared occurrence derivative. -/
theorem palm_gradEnergy_tendsto {u : RelDom} {G : Conf → ℝ} {R C : ℝ} {d : ℕ}
    (hG : G ∈ Ginibre.Core.Csector) (hb : PalmBallTupleStat G R C d)
    (hocc : (occDer u : Conf × ℂ → ℂ) =ᵐ[GinInst.νs] GinInst.kin.grad G) :
    Tendsto (fun n => palmFiniteGradEnergy G n) atTop (𝓝 (‖occDer u‖ ^ 2)) := by
  obtain ⟨hloc, hbd⟩ := palmOccEnergyDensity_local hb
  have hlim := palmLocalRealIntegral_tendsto measurableSet_ball Metric.isBounded_ball
    (palmOccEnergyDensity_measurable hG) hloc (sq_nonneg C) (2 * d + 1) hbd
  have hfin (n : ℕ) : palmFiniteGradEnergy G n =
      ∫ x, palmOccEnergyDensity G (ofTuple x) ∂shiftedFiniteLaw 1 (n + 1) := by
    have hcd := hb.contDiff (n + 1)
    simp_rw [palmOccEnergyDensity_ofTuple (hcd.differentiable one_ne_zero)]
    unfold palmFiniteGradEnergy
    rw [integral_finsetSum]
    intro i _
    refine (integrable_const ((C * (1 + (n + 1 : ℝ)) ^ d) ^ 2)).mono'
      ((palm_slotGradient_continuous hcd i).norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((hb.slotGradient_le x i).trans ?_) 2
    have := tuple_count_le_ball (R := R) x
    have := hb.const_nonneg
    gcongr
  have hmem : MemLp (GinInst.kin.grad G) 2 GinInst.νs := (Lp.memLp (occDer u)).ae_eq hocc
  have hint : Integrable (fun q => ‖GinInst.kin.grad G q‖ ^ 2) GinInst.νs :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  have hae : (fun q => ‖(occDer u : Conf × ℂ → ℂ) q‖ ^ 2) =ᵐ[GinInst.νs]
      fun q => ‖GinInst.kin.grad G q‖ ^ 2 := hocc.mono fun q hq => by simp only [hq]
  have hpalm : (∫ η, palmOccEnergyDensity G η ∂palmLaw) = ‖occDer u‖ ^ 2 := by
    have hν : GinInst.νs = palmLaw.compProd Ginibre.ConfSpace.Campbell.confKernel := rfl
    rw [lpComplex_norm_sq, integral_congr_ae hae, hν, Measure.integral_compProd (hν ▸ hint)]
    simp only [Ginibre.ConfSpace.Campbell.confKernel_apply]
    rfl
  rw [← hpalm]
  exact (hlim.comp (tendsto_add_atTop_nat 1)).congr fun n => (hfin n).symm

end CanonEnergy


/-! ## The pole pairing limit -/

section PolePairing

open Ginibre.Dyn.Force (statistic poleIntegrand poleCutoff poleCutoffLp)
open private projection_moments entry integrable_diag_entry integrable_entry
  from Ginibre.Dyn.PoleTail
open private mem_window_of_tuple from Ginibre.Core.CoreSum

theorem palm_phi_norm_sq (k : ℕ) (z : ℂ) :
    ‖phi k z‖ ^ 2 = Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) * (‖z‖ ^ 2) ^ k / k.factorial := by
  unfold phi
  rw [norm_mul, Complex.norm_real, norm_pow, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, mul_pow,
    Real.sq_sqrt (by positivity), inv_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_nat_mul,
    ← pow_mul, ← pow_mul]
  have : ((2 : ℕ) : ℝ) * (-‖z‖ ^ 2 / 2) = -‖z‖ ^ 2 := by push_cast; ring
  rw [this, mul_comm 2 k]
  ring

/-- The one-point density of the shifted finite ensemble vanishes quadratically
at the pinned origin. -/
theorem palm_oneDensity_le (N : ℕ) (z : ℂ) :
    ∑ j : Fin N, ‖phi (1 + j.val) z‖ ^ 2 ≤ ‖z‖ ^ 2 / Real.pi := by
  set t := ‖z‖ ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  have hterm (j : ℕ) : ‖phi (1 + j) z‖ ^ 2 ≤
      Real.pi⁻¹ * Real.exp (-t) * t * (t ^ j / j.factorial) := by
    rw [palm_phi_norm_sq, ← ht]
    have hf : (j.factorial : ℝ) ≤ (1 + j).factorial := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hj : (0 : ℝ) < j.factorial := by positivity
    have h1 : t ^ (1 + j) / ((1 + j).factorial : ℝ) ≤ t * (t ^ j / j.factorial) := by
      rw [pow_add, pow_one, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hj hf) ht0
    have hp : 0 ≤ Real.pi⁻¹ * Real.exp (-t) := by positivity
    calc Real.pi⁻¹ * Real.exp (-t) * t ^ (1 + j) / ((1 + j).factorial : ℝ)
        = Real.pi⁻¹ * Real.exp (-t) * (t ^ (1 + j) / ((1 + j).factorial : ℝ)) := by ring
      _ ≤ Real.pi⁻¹ * Real.exp (-t) * (t * (t ^ j / j.factorial)) :=
          mul_le_mul_of_nonneg_left h1 hp
      _ = _ := by ring
  calc ∑ j : Fin N, ‖phi (1 + j.val) z‖ ^ 2
      ≤ ∑ j : Fin N, Real.pi⁻¹ * Real.exp (-t) * t * (t ^ j.val / j.val.factorial) :=
        Finset.sum_le_sum fun j _ => hterm j.val
    _ = Real.pi⁻¹ * Real.exp (-t) * t * ∑ j ∈ Finset.range N, t ^ j / j.factorial := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => t ^ j / (j.factorial : ℝ))]
    _ ≤ Real.pi⁻¹ * Real.exp (-t) * t * Real.exp t :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg ht0 N) (by positivity)
    _ = t / Real.pi := by
        rw [mul_assoc (Real.pi⁻¹ * Real.exp (-t)), mul_comm t, ← mul_assoc, mul_assoc Real.pi⁻¹,
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, div_eq_inv_mul]

private theorem palmAnnulus_norm_le {ε r : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) (z : ℂ) :
    ‖palmLocalPoleAnnulus ε r z‖ ≤ ε⁻¹ ∧
      ‖palmLocalPoleAnnulus ε r z‖ * ‖z‖ ≤ (Metric.ball (0 : ℂ) r).indicator 1 z := by
  unfold palmLocalPoleAnnulus poleIntegrand
  by_cases hR : z ∈ Metric.ball (0 : ℂ) r
  · by_cases hr' : z ∈ Metric.ball (0 : ℂ) ε
    · simp [hR, hr', inv_nonneg.mpr hε.le]
    · have hzr : ε ≤ ‖z‖ := by
        apply le_of_not_gt
        intro hh
        apply hr'
        simpa [Metric.mem_ball, dist_zero_right] using hh
      have hz0 : ‖z‖ ≠ 0 := (lt_of_lt_of_le hε hzr).ne'
      simp only [Set.indicator_of_mem hR, Set.indicator_of_notMem hr', sub_zero, norm_inv,
        Pi.one_apply]
      exact ⟨inv_anti₀ hε hzr, by rw [inv_mul_cancel₀ hz0]⟩
  · have hr' : z ∉ Metric.ball (0 : ℂ) ε := fun hz => hR (Metric.ball_subset_ball hεr hz)
    simp [hR, hr', inv_nonneg.mpr hε.le]

private theorem integral_ball_indicator (r : ℝ) (hr : 0 ≤ r) (c : ℝ) :
    ∫ z : ℂ, (Metric.ball (0 : ℂ) r).indicator (fun _ => c) z = c * (Real.pi * r ^ 2) := by
  rw [integral_indicator_const _ measurableSet_ball, measureReal_def, Complex.volume_ball, smul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
  simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

/-- Uniform finite second moment of an inner pole annulus near the pinned point. -/
theorem palm_finite_innerAnnulus_sq_le (N : ℕ) {ε r : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) :
    (∫ x, ‖∑ j : Fin N, palmLocalPoleAnnulus ε r (x j)‖ ^ 2 ∂shiftedFiniteLaw 1 N) ≤
      r ^ 2 + r ^ 6 := by
  set f := palmLocalPoleAnnulus ε r
  have hr : 0 < r := lt_of_lt_of_le hε hεr
  have hfm : Measurable f :=
    (Ginibre.Dyn.Force.measurable_poleIntegrand r).sub (Ginibre.Dyn.Force.measurable_poleIntegrand ε)
  have hb : ∀ z, ‖f z‖ ≤ ε⁻¹ := fun z => (palmAnnulus_norm_le hε hεr z).1
  obtain ⟨hmean, -, hvar⟩ := projection_moments 1 N hfm hb
  have hball_int (c : ℝ) : Integrable (fun z : ℂ => (Metric.ball (0 : ℂ) r).indicator (fun _ => c) z) :=
    (integrableOn_const (C := c) (measure_ball_lt_top (μ := volume)).ne).integrable_indicator
      measurableSet_ball
  -- diagonal part
  have hdiag : (∑ j : Fin N, ∫ z, ‖f z * phi (1 + j.val) z‖ ^ 2) ≤ r ^ 2 := by
    rw [← integral_finsetSum _ fun j _ => integrable_diag_entry hfm hb _]
    calc (∫ z, ∑ j : Fin N, ‖f z * phi (1 + j.val) z‖ ^ 2)
        ≤ ∫ z : ℂ, (Metric.ball (0 : ℂ) r).indicator (fun _ => Real.pi⁻¹) z := by
          refine integral_mono (integrable_finsetSum _ fun j _ => integrable_diag_entry hfm hb _)
            (hball_int _) fun z => ?_
          simp only [norm_mul, mul_pow]
          rw [← Finset.mul_sum]
          have h1 := palm_oneDensity_le N z
          have h2 := (palmAnnulus_norm_le hε hεr z).2
          have h3 : ‖f z‖ ^ 2 * ‖z‖ ^ 2 ≤ (Metric.ball (0 : ℂ) r).indicator 1 z := by
            have h0 : 0 ≤ ‖f z‖ * ‖z‖ := by positivity
            have hi : (Metric.ball (0 : ℂ) r).indicator (1 : ℂ → ℝ) z ≤ 1 := by
              by_cases hz : z ∈ Metric.ball (0 : ℂ) r <;> simp [hz]
            nlinarith
          calc ‖f z‖ ^ 2 * ∑ j : Fin N, ‖phi (1 + j.val) z‖ ^ 2
              ≤ ‖f z‖ ^ 2 * (‖z‖ ^ 2 / Real.pi) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
            _ = Real.pi⁻¹ * (‖f z‖ ^ 2 * ‖z‖ ^ 2) := by ring
            _ ≤ Real.pi⁻¹ * (Metric.ball (0 : ℂ) r).indicator 1 z :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = _ := by
                by_cases hz : z ∈ Metric.ball (0 : ℂ) r <;> simp [hz]
      _ = r ^ 2 := by
          rw [integral_ball_indicator r hr.le]
          field_simp
  -- mean part
  have hmean_le : ‖∫ x, ∑ j : Fin N, f (x j) ∂shiftedFiniteLaw 1 N‖ ≤ r ^ 3 := by
    rw [hmean, ← integral_finsetSum _ fun j _ => integrable_entry hfm hb _ _]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc (∫ z, ‖∑ j : Fin N, entry f (1 + j.val) (1 + j.val) z‖)
        ≤ ∫ z : ℂ, (Metric.ball (0 : ℂ) r).indicator (fun _ => r * Real.pi⁻¹) z := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hball_int _)
            (ae_of_all _ fun z => ?_)
          have he : ∑ j : Fin N, entry f (1 + j.val) (1 + j.val) z =
              f z * ((∑ j : Fin N, ‖phi (1 + j.val) z‖ ^ 2 : ℝ) : ℂ) := by
            simp only [entry, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              Complex.ofReal_sum, Finset.mul_sum]
          change ‖∑ j : Fin N, entry f (1 + j.val) (1 + j.val) z‖ ≤ _
          rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          have h1 := palm_oneDensity_le N z
          have h2 := (palmAnnulus_norm_le hε hεr z).2
          by_cases hz : z ∈ Metric.ball (0 : ℂ) r
          · rw [indicator_of_mem hz]
            rw [indicator_of_mem hz, Pi.one_apply] at h2
            have hzr : ‖z‖ ≤ r := by
              have := Metric.mem_ball.mp hz
              rw [dist_zero_right] at this
              exact this.le
            calc ‖f z‖ * ∑ j : Fin N, ‖phi (1 + j.val) z‖ ^ 2
                ≤ ‖f z‖ * (‖z‖ ^ 2 / Real.pi) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
              _ = (‖f z‖ * ‖z‖) * ‖z‖ * Real.pi⁻¹ := by ring
              _ ≤ 1 * r * Real.pi⁻¹ := by gcongr
              _ = _ := by ring
          · rw [indicator_of_notMem hz]
            rw [indicator_of_notMem hz] at h2
            have hf0 : ‖f z‖ * ‖z‖ = 0 := le_antisymm h2 (by positivity)
            have hz0 : ‖f z‖ = 0 := by
              by_contra hne
              have hz' : ‖z‖ = 0 := (mul_eq_zero.mp hf0).resolve_left hne
              apply hz
              rw [norm_eq_zero.mp hz']
              exact Metric.mem_ball_self hr
            rw [hz0, zero_mul]
      _ = r ^ 3 := by
          rw [integral_ball_indicator r hr.le]
          field_simp
  have hm2 := pow_le_pow_left₀ (norm_nonneg _) hmean_le 2
  rw [← pow_mul] at hm2
  norm_num at hm2
  have hd : 0 ≤ ∑ j : Fin N, ∑ k : Fin N, ‖∫ z, entry f (1 + j.val) (1 + k.val) z‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith


private theorem integral_conf_sum_c {N : ℕ} (w : Fin N → ℂ) (g : ℂ → ℂ) :
    ∫ z, g z ∂Ginibre.Finite.conf w = ∑ j, g (w j) := by
  unfold Ginibre.Finite.conf
  rw [integral_finsetSum_measure]
  · simp [integral_dirac]
  · exact fun _ _ => integrable_dirac (by simp)

theorem palm_chart_count {η : Conf} {r : ℝ} {n : ℕ} {w : Fin n → ℂ}
    (hw : η.toMeasure.restrict (Metric.ball 0 r) = Ginibre.Finite.conf w) :
    (η.toMeasure (Metric.ball 0 r)).toReal = n := by
  classical
  rw [← Measure.restrict_apply_self, hw, Ginibre.ConfSpace.conf_apply_eq_card w measurableSet_ball,
    ENNReal.toReal_natCast]
  have hall : (Finset.univ.filter fun j : Fin n => w j ∈ Metric.ball (0 : ℂ) r) =
      Finset.univ := Finset.filter_true_of_mem fun j _ => mem_window_of_tuple hw j
  rw [hall, Finset.card_univ, Fintype.card_fin]

/-- A statistic of a function vanishing off a centred ball is the finite sum over
a chart of the ball. -/
theorem palm_statistic_chart {g : ℂ → ℂ} {r : ℝ}
    (hs : ∀ z ∉ Metric.ball (0 : ℂ) r, g z = 0) {η : Conf} {n : ℕ} {w : Fin n → ℂ}
    (hw : η.toMeasure.restrict (Metric.ball 0 r) = Ginibre.Finite.conf w) :
    statistic g η = ∑ j, g (w j) := by
  unfold statistic
  have he : g = (Metric.ball (0 : ℂ) r).indicator g := by
    funext z
    by_cases hz : z ∈ Metric.ball (0 : ℂ) r
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, hs z hz]
  rw [he, integral_indicator measurableSet_ball, hw, integral_conf_sum_c]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← he]

theorem palm_poleIntegrand_vanish {r : ℝ} (z : ℂ) (hz : z ∉ Metric.ball (0 : ℂ) r) :
    poleIntegrand r z = 0 := by
  simp [poleIntegrand, hz]

theorem palm_annulus_vanish {ε r : ℝ} (hεr : ε ≤ r) (z : ℂ) (hz : z ∉ Metric.ball (0 : ℂ) r) :
    palmLocalPoleAnnulus ε r z = 0 := by
  have hz' : z ∉ Metric.ball (0 : ℂ) ε := fun h => hz (Metric.ball_subset_ball hεr h)
  simp [palmLocalPoleAnnulus, palm_poleIntegrand_vanish z hz, palm_poleIntegrand_vanish z hz']

/-- A measurable statistic with polynomial window-count growth is Palm integrable. -/
theorem palm_integrable_of_count_bound {F : Conf → ℝ} (hm : Measurable F) {B : Set ℂ}
    (hB : MeasurableSet B) (hb : Bornology.IsBounded B) {C : ℝ} (hC : 0 ≤ C) {d : ℕ}
    (h : ∀ ξ, |F ξ| ≤ C * (1 + (ξ.toMeasure B).toReal) ^ d) : Integrable F palmLaw := by
  refine (((integrable_const 1).add (integrable_palm_count_pow d hB hb)).const_mul
    (C * 2 ^ d)).mono' hm.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_eq_abs]
  refine (h ξ).trans ?_
  set t := (ξ.toMeasure B).toReal
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  have hkey : (1 + t) ^ d ≤ 2 ^ d * (1 + t ^ d) := by
    rcases le_total t 1 with h1 | h1
    · calc (1 + t) ^ d ≤ 2 ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
        _ ≤ 2 ^ d * (1 + t ^ d) := le_mul_of_one_le_right (by positivity)
            (by linarith [pow_nonneg ht d])
    · calc (1 + t) ^ d ≤ (2 * t) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
        _ = 2 ^ d * t ^ d := mul_pow _ _ _
        _ ≤ 2 ^ d * (1 + t ^ d) := by gcongr; linarith
  calc C * (1 + t) ^ d ≤ C * (2 ^ d * (1 + t ^ d)) := mul_le_mul_of_nonneg_left hkey hC
    _ = C * 2 ^ d * (1 + t ^ d) := by ring

/-- Shrinking inner radii. -/
def palmInnerRadius (r : ℝ) (m : ℕ) : ℝ := r / ((m : ℝ) + 2)

theorem palmInnerRadius_pos {r : ℝ} (hr : 0 < r) (m : ℕ) : 0 < palmInnerRadius r m := by
  unfold palmInnerRadius; positivity

theorem palmInnerRadius_le {r : ℝ} (hr : 0 < r) (m : ℕ) : palmInnerRadius r m ≤ r := by
  unfold palmInnerRadius
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem palm_eventually_annulus_eq {r : ℝ} (z : ℂ) :
    ∀ᶠ m in atTop, palmLocalPoleAnnulus (palmInnerRadius r m) r z = poleIntegrand r z := by
  by_cases hz : z = 0
  · refine Eventually.of_forall fun m => ?_
    subst hz
    simp [palmLocalPoleAnnulus, poleIntegrand]
  · have ht : Tendsto (palmInnerRadius r) atTop (𝓝 0) := by
      unfold palmInnerRadius
      have h := tendsto_const_nhds (x := r) |>.div_atTop
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      exact h
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    filter_upwards [ht.eventually (gt_mem_nhds hpos)] with m hm
    have hz' : z ∉ Metric.ball (0 : ℂ) (palmInnerRadius r m) := by
      rw [Metric.mem_ball, dist_zero_right, not_lt]
      exact hm.le
    simp [palmLocalPoleAnnulus, palm_poleIntegrand_vanish z hz']

/-- Finite inner pole second moment, uniformly in the particle number. -/
theorem palm_finite_innerPole (N : ℕ) {r : ℝ} (hr : 0 < r) :
    MemLp (fun x : Fin N → ℂ => ∑ j, poleIntegrand r (x j)) 2 (shiftedFiniteLaw 1 N) ∧
      (∫ x, ‖∑ j : Fin N, poleIntegrand r (x j)‖ ^ 2 ∂shiftedFiniteLaw 1 N) ≤ r ^ 2 + r ^ 6 := by
  let a (m : ℕ) (x : Fin N → ℂ) : ℂ := ∑ j, palmLocalPoleAnnulus (palmInnerRadius r m) r (x j)
  let g (x : Fin N → ℂ) : ℂ := ∑ j, poleIntegrand r (x j)
  have hgm : Measurable g := Finset.measurable_sum _ fun j _ =>
    (Ginibre.Dyn.Force.measurable_poleIntegrand r).comp (measurable_pi_apply j)
  have ham (m : ℕ) : Measurable (a m) := Finset.measurable_sum _ fun j _ =>
    ((Ginibre.Dyn.Force.measurable_poleIntegrand r).sub
      (Ginibre.Dyn.Force.measurable_poleIntegrand _)).comp (measurable_pi_apply j)
  have hev (x : Fin N → ℂ) : ∀ᶠ m in atTop, a m x = g x := by
    have h := (Filter.eventually_all (ι := Fin N)).2 fun j => palm_eventually_annulus_eq (r := r) (x j)
    filter_upwards [h] with m hm
    exact Finset.sum_congr rfl fun j _ => hm j
  have hbound (m : ℕ) : (∫⁻ x, ENNReal.ofReal (‖a m x‖ ^ 2) ∂shiftedFiniteLaw 1 N) ≤
      ENNReal.ofReal (r ^ 2 + r ^ 6) := by
    have hε := palmInnerRadius_pos hr m
    have hεr := palmInnerRadius_le hr m
    have hfm : Measurable (palmLocalPoleAnnulus (palmInnerRadius r m) r) :=
      (Ginibre.Dyn.Force.measurable_poleIntegrand r).sub (Ginibre.Dyn.Force.measurable_poleIntegrand _)
    obtain ⟨-, hi, -⟩ := projection_moments 1 N hfm (fun z => (palmAnnulus_norm_le hε hεr z).1)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (palm_finite_innerAnnulus_sq_le N hε hεr)
  have hfatou : (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂shiftedFiniteLaw 1 N) ≤
      ENNReal.ofReal (r ^ 2 + r ^ 6) := by
    calc (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂shiftedFiniteLaw 1 N)
        = ∫⁻ x, liminf (fun m => ENNReal.ofReal (‖a m x‖ ^ 2)) atTop ∂shiftedFiniteLaw 1 N := by
          refine lintegral_congr fun x => ?_
          symm
          apply Tendsto.liminf_eq
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev x] with m hm
          rw [hm]
      _ ≤ liminf (fun m => ∫⁻ x, ENNReal.ofReal (‖a m x‖ ^ 2) ∂shiftedFiniteLaw 1 N) atTop :=
          lintegral_liminf_le fun m => ((ham m).norm.pow_const 2).ennreal_ofReal
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hbound)
  have hlt : (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂shiftedFiniteLaw 1 N) < ⊤ :=
    hfatou.trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable (fun x => ‖g x‖ ^ 2) (shiftedFiniteLaw 1 N) := by
    refine ⟨(hgm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simpa only [Real.enorm_eq_ofReal (sq_nonneg _)] using hlt
  refine ⟨(memLp_two_iff_integrable_sq_norm hgm.aestronglyMeasurable).2 hint, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
  rwa [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (by positivity)] at h

/-- The Palm second moment of the strict pole cutoff at a small radius. -/
theorem palm_poleCutoff_norm_sq_le {r : ℝ} (hr : 0 < r) :
    ‖poleCutoffLp r‖ ^ 2 ≤ r ^ 2 + r ^ 6 := by
  classical
  -- Palm annulus bound
  have hann (m : ℕ) : (∫ η, ‖statistic (palmLocalPoleAnnulus (palmInnerRadius r m) r) η‖ ^ 2
      ∂palmLaw) ≤ r ^ 2 + r ^ 6 := by
    set ε := palmInnerRadius r m
    have hε := palmInnerRadius_pos hr m
    have hεr := palmInnerRadius_le hr m
    let f := palmLocalPoleAnnulus ε r
    have hfm : Measurable f :=
      (Ginibre.Dyn.Force.measurable_poleIntegrand r).sub (Ginibre.Dyn.Force.measurable_poleIntegrand _)
    have hs : ∀ z ∉ Metric.ball (0 : ℂ) r, f z = 0 := fun z hz => palm_annulus_vanish hεr z hz
    have hmeas : Measurable fun η => ‖statistic f η‖ ^ 2 :=
      (Ginibre.Dyn.FiniteIBP.measurable_statistic hfm).norm.pow_const 2
    have hloc : ∀ ξ η : Conf, ξ.toMeasure.restrict (Metric.ball 0 r) =
        η.toMeasure.restrict (Metric.ball 0 r) → ‖statistic f ξ‖ ^ 2 = ‖statistic f η‖ ^ 2 := by
      intro ξ η he
      obtain ⟨n, w, hw⟩ := Ginibre.Core.exists_tuple_restrict ξ 0 r
      rw [palm_statistic_chart hs hw, palm_statistic_chart hs (he ▸ hw)]
    have hbd : ∀ ξ : Conf, |‖statistic f ξ‖ ^ 2| ≤
        ε⁻¹ ^ 2 * (1 + (ξ.toMeasure (Metric.ball 0 r)).toReal) ^ 2 := by
      intro ξ
      obtain ⟨n, w, hw⟩ := Ginibre.Core.exists_tuple_restrict ξ 0 r
      have hn := palm_chart_count hw
      rw [palm_statistic_chart hs hw, abs_of_nonneg (sq_nonneg _), hn]
      have hsum : ‖∑ j, f (w j)‖ ≤ ε⁻¹ * n := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j, ‖f (w j)‖ ≤ ∑ _j : Fin n, ε⁻¹ :=
              Finset.sum_le_sum fun j _ => (palmAnnulus_norm_le hε hεr _).1
          _ = ε⁻¹ * n := by simp [mul_comm]
      have h0 : 0 ≤ ε⁻¹ * (n : ℝ) := by positivity
      calc ‖∑ j, f (w j)‖ ^ 2 ≤ (ε⁻¹ * n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
        _ ≤ ε⁻¹ ^ 2 * (1 + (n : ℝ)) ^ 2 := by
          rw [mul_pow]
          gcongr
          linarith
    have hlim := palmLocalRealIntegral_tendsto measurableSet_ball Metric.isBounded_ball hmeas hloc
      (sq_nonneg ε⁻¹) 2 hbd
    refine le_of_tendsto' hlim fun N => ?_
    simp only [Ginibre.Dyn.FiniteIBP.statistic_ofTuple]
    exact palm_finite_innerAnnulus_sq_le N hε hεr
  -- Fatou
  have hpm : Measurable (poleCutoff r) := Ginibre.Dyn.Force.measurable_poleCutoff r
  have hev (η : Conf) : ∀ᶠ m in atTop,
      statistic (palmLocalPoleAnnulus (palmInnerRadius r m) r) η = poleCutoff r η := by
    obtain ⟨n, w, hw⟩ := Ginibre.Core.exists_tuple_restrict η 0 r
    have h := (Filter.eventually_all (ι := Fin n)).2 fun j => palm_eventually_annulus_eq (r := r) (w j)
    filter_upwards [h] with m hm
    rw [palm_statistic_chart (fun z hz => palm_annulus_vanish (palmInnerRadius_le hr m) z hz) hw]
    change _ = statistic (poleIntegrand r) η
    rw [palm_statistic_chart (fun z hz => palm_poleIntegrand_vanish z hz) hw]
    exact Finset.sum_congr rfl fun j _ => hm j
  have hint (m : ℕ) : Integrable
      (fun η => ‖statistic (palmLocalPoleAnnulus (palmInnerRadius r m) r) η‖ ^ 2) palmLaw := by
    set ε := palmInnerRadius r m
    have hε := palmInnerRadius_pos hr m
    have hεr := palmInnerRadius_le hr m
    have hfm : Measurable (palmLocalPoleAnnulus ε r) :=
      (Ginibre.Dyn.Force.measurable_poleIntegrand r).sub (Ginibre.Dyn.Force.measurable_poleIntegrand _)
    refine palm_integrable_of_count_bound
      ((Ginibre.Dyn.FiniteIBP.measurable_statistic hfm).norm.pow_const 2)
      (measurableSet_ball : MeasurableSet (Metric.ball (0 : ℂ) r)) Metric.isBounded_ball
      (sq_nonneg ε⁻¹) (d := 2) fun ξ => ?_
    obtain ⟨n, w, hw⟩ := Ginibre.Core.exists_tuple_restrict ξ 0 r
    rw [palm_statistic_chart (fun z hz => palm_annulus_vanish hεr z hz) hw,
      abs_of_nonneg (sq_nonneg _), palm_chart_count hw]
    have hsum : ‖∑ j, palmLocalPoleAnnulus ε r (w j)‖ ≤ ε⁻¹ * n := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j, ‖palmLocalPoleAnnulus ε r (w j)‖ ≤ ∑ _j : Fin n, ε⁻¹ :=
            Finset.sum_le_sum fun j _ => (palmAnnulus_norm_le hε hεr _).1
        _ = ε⁻¹ * n := by simp [mul_comm]
    calc ‖∑ j, palmLocalPoleAnnulus ε r (w j)‖ ^ 2 ≤ (ε⁻¹ * n) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hsum 2
      _ ≤ ε⁻¹ ^ 2 * (1 + (n : ℝ)) ^ 2 := by
          rw [mul_pow]
          gcongr
          linarith
  have hbound (m : ℕ) : (∫⁻ η, ENNReal.ofReal
      (‖statistic (palmLocalPoleAnnulus (palmInnerRadius r m) r) η‖ ^ 2) ∂palmLaw) ≤
      ENNReal.ofReal (r ^ 2 + r ^ 6) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint m) (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hann m)
  have hfatou : (∫⁻ η, ENNReal.ofReal (‖poleCutoff r η‖ ^ 2) ∂palmLaw) ≤
      ENNReal.ofReal (r ^ 2 + r ^ 6) := by
    calc (∫⁻ η, ENNReal.ofReal (‖poleCutoff r η‖ ^ 2) ∂palmLaw)
        = ∫⁻ η, liminf (fun m => ENNReal.ofReal
            (‖statistic (palmLocalPoleAnnulus (palmInnerRadius r m) r) η‖ ^ 2)) atTop ∂palmLaw := by
          refine lintegral_congr fun η => ?_
          symm
          apply Tendsto.liminf_eq
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev η] with m hm
          rw [hm]
      _ ≤ liminf (fun m => ∫⁻ η, ENNReal.ofReal
            (‖statistic (palmLocalPoleAnnulus (palmInnerRadius r m) r) η‖ ^ 2) ∂palmLaw) atTop :=
          lintegral_liminf_le fun m => ((Ginibre.Dyn.FiniteIBP.measurable_statistic
            ((Ginibre.Dyn.Force.measurable_poleIntegrand r).sub
              (Ginibre.Dyn.Force.measurable_poleIntegrand _))).norm.pow_const 2).ennreal_ofReal
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hbound)
  have hpi : Integrable (fun η => ‖poleCutoff r η‖ ^ 2) palmLaw :=
    (memLp_two_iff_integrable_sq_norm hpm.aestronglyMeasurable).1 (Ginibre.Dyn.Force.pole_memLp r)
  rw [lpComplex_norm_sq]
  have hae : (fun η => ‖(poleCutoffLp r : Conf → ℂ) η‖ ^ 2) =ᵐ[palmLaw]
      fun η => ‖poleCutoff r η‖ ^ 2 :=
    (Ginibre.Dyn.Force.pole_memLp r).coeFn_toLp.mono fun η h => by
      change ‖((Ginibre.Dyn.Force.pole_memLp r).toLp (poleCutoff r) : Conf → ℂ) η‖ ^ 2 = _
      rw [h]
  rw [integral_congr_ae hae]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
  rwa [← ofReal_integral_eq_lintegral_ofReal hpi (ae_of_all _ fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (by positivity)] at h

theorem palm_poleCutoff_split {r R : ℝ} (hrR : r ≤ R) (η : Conf) :
    poleCutoff R η = statistic (palmLocalPoleAnnulus r R) η + poleCutoff r η := by
  obtain ⟨n, w, hw⟩ := Ginibre.Core.exists_tuple_restrict η 0 R
  change statistic (poleIntegrand R) η = _ + statistic (poleIntegrand r) η
  rw [palm_statistic_chart (fun z hz => palm_poleIntegrand_vanish z hz) hw,
    palm_statistic_chart (fun z hz => palm_annulus_vanish hrR z hz) hw,
    palm_statistic_chart (r := R) (fun z hz => palm_poleIntegrand_vanish z
      (fun h => hz (Metric.ball_subset_ball hrR h))) hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [palmLocalPoleAnnulus]

theorem palm_inv_split {r R : ℝ} {z : ℂ} (hz : ‖z‖ ≠ R) :
    z⁻¹ = palmLocalPoleAnnulus r R z + poleIntegrand r z +
      Ginibre.Dyn.PoleTail.outerIntegrand R 1 z := by
  unfold palmLocalPoleAnnulus Ginibre.Dyn.PoleTail.outerIntegrand
  rcases lt_or_gt_of_ne hz with h | h
  · have h1 : z ∈ Metric.ball (0 : ℂ) R := by simpa [Metric.mem_ball, dist_zero_right] using h
    have h2 : z ∉ {w : ℂ | R < ‖w‖} := by simp [not_lt.mpr h.le]
    simp [poleIntegrand, h1, h2]
  · have h1 : z ∉ Metric.ball (0 : ℂ) R := by
      simp [Metric.mem_ball, dist_zero_right, not_lt.mpr h.le]
    have h2 : z ∈ {w : ℂ | R < ‖w‖} := h
    simp [poleIntegrand, h1, h2]

theorem palm_ae_off_sphere (N : ℕ) {R : ℝ} :
    ∀ᵐ x ∂shiftedFiniteLaw 1 N, ∀ j : Fin N, ‖x j‖ ≠ R := by
  have hac : shiftedFiniteLaw 1 N ≪ volume :=
    (withDensity_absolutelyContinuous _ _).smul_left _
  refine hac.ae_le (ae_all_iff.2 fun j => ?_)
  have hs : (volume : Measure ℂ) (Metric.sphere 0 R) = 0 := Measure.addHaar_sphere volume 0 R
  have hpre := Measure.pi_eval_preimage_null (fun _ : Fin N => (volume : Measure ℂ)) (i := j) hs
  rw [← MeasureTheory.volume_pi] at hpre
  refine measure_mono_null (fun x hx => ?_) hpre
  have hx' : ‖x j‖ = R := by simpa using hx
  simp [hx']

/-- Uniform finite-to-Palm convergence of the reciprocal pairing of a local
tuple statistic, with the exact pinned pole limit. -/
theorem palm_polePairing_tendsto {F : Conf → ℝ} {B : Set ℂ} {C : ℝ} {d : ℕ}
    (h : PalmLocalTupleStat F B C d) (hF2 : MemLp F 2 palmLaw) :
    Tendsto (fun n : ℕ => ∫ x, (∑ i : Fin (n + 1), (x i)⁻¹) * ((F (ofTuple x) : ℝ) : ℂ)
      ∂shiftedFiniteLaw 1 (n + 1)) atTop
      (𝓝 (∫ η, (Ginibre.Dyn.Force2.S : Conf → ℂ) η * ((F η : ℝ) : ℂ) ∂palmLaw)) := by
  classical
  let Fc (n : ℕ) (x : Fin (n + 1) → ℂ) : ℂ := ((F (ofTuple x) : ℝ) : ℂ)
  have hFc (n : ℕ) : MemLp (Fc n) 2 (shiftedFiniteLaw 1 (n + 1)) := by
    simpa [Fc] using h.memLp_wave n 0
  have hFcb (n : ℕ) (x : Fin (n + 1) → ℂ) : ‖Fc n x‖ ≤ C * (1 + (n + 1 : ℝ)) ^ d := by
    simp only [Fc, Complex.norm_real, Real.norm_eq_abs]
    exact h.tuple_bound n x
  have hFcm (n : ℕ) : Measurable (Fc n) :=
    Complex.continuous_ofReal.measurable.comp (h.measurable_tuple n)
  have hF2c : MemLp (fun η => ((F η : ℝ) : ℂ)) 2 palmLaw := by
    exact Complex.ofRealCLM.comp_memLp' hF2
  -- uniform bound on second moments
  have hsqn (n : ℕ) : (∫ x, ‖Fc n x‖ ^ 2 ∂shiftedFiniteLaw 1 (n + 1)) =
      ∫ x, F (ofTuple x) ^ 2 ∂shiftedFiniteLaw 1 (n + 1) := by
    simp [Fc]
  obtain ⟨M0, hM0⟩ := h.sq_tendsto.bddAbove_range
  let P2 := ∫ η, ‖((F η : ℝ) : ℂ)‖ ^ 2 ∂palmLaw
  have hP2 : 0 ≤ P2 := integral_nonneg fun _ => sq_nonneg _
  let M := |M0| + P2 + 1
  have hMpos : 0 < M := by positivity
  have hMn (n : ℕ) : (∫ x, ‖Fc n x‖ ^ 2 ∂shiftedFiniteLaw 1 (n + 1)) ≤ M := by
    rw [hsqn]
    have := hM0 ⟨n, rfl⟩
    linarith [le_abs_self M0]
  have hMp : P2 ≤ M := by linarith [abs_nonneg M0]
  -- the five error bounds
  have hI (n : ℕ) {r : ℝ} (hr : 0 < r) :
      ‖∫ x, (∑ j, poleIntegrand r (x j)) * Fc n x ∂shiftedFiniteLaw 1 (n + 1)‖ ^ 2 ≤
        (r ^ 2 + r ^ 6) * M := by
    obtain ⟨hX, hX2⟩ := palm_finite_innerPole (n + 1) hr
    have hcs := palmWindowCoefficient_sq_le hX (hFc n)
    have he : (fun x => (∑ j, poleIntegrand r (x j)) * conj (Fc n x)) =
        fun x => (∑ j, poleIntegrand r (x j)) * Fc n x := by
      funext x; simp [Fc, Complex.conj_ofReal]
    rw [he] at hcs
    refine hcs.trans ?_
    rw [mul_comm (r ^ 2 + r ^ 6)]
    exact mul_le_mul (hMn n) hX2 (integral_nonneg fun _ => sq_nonneg _) hMpos.le
  have hO (n : ℕ) {R : ℝ} (hR : 0 < R) :
      ‖∫ x, Fc n x * Ginibre.Dyn.PoleTail.outerPole R 1 x ∂shiftedFiniteLaw 1 (n + 1)‖ ^ 2 ≤
        (Real.exp (-(R ^ 2)) + Real.sqrt 2 / R) * M :=
    (palmOuterPole_pairing_sq_le hR (hFc n)).trans
      (mul_le_mul_of_nonneg_left (hMn n) (by positivity))
  have hPi {r : ℝ} (hr : 0 < r) :
      ‖∫ η, poleCutoff r η * ((F η : ℝ) : ℂ) ∂palmLaw‖ ^ 2 ≤ (r ^ 2 + r ^ 6) * M := by
    have hcs := palmWindowCoefficient_sq_le (Ginibre.Dyn.Force.pole_memLp r) hF2c
    have he : (fun η => poleCutoff r η * conj ((F η : ℝ) : ℂ)) =
        fun η => poleCutoff r η * ((F η : ℝ) : ℂ) := by
      funext η; simp [Complex.conj_ofReal]
    rw [he] at hcs
    have hn : (∫ η, ‖poleCutoff r η‖ ^ 2 ∂palmLaw) = ‖poleCutoffLp r‖ ^ 2 := by
      rw [lpComplex_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [(Ginibre.Dyn.Force.pole_memLp r).coeFn_toLp] with η hη
      change _ = ‖((Ginibre.Dyn.Force.pole_memLp r).toLp (poleCutoff r) : Conf → ℂ) η‖ ^ 2
      rw [hη]
    rw [hn] at hcs
    refine hcs.trans ?_
    rw [mul_comm (r ^ 2 + r ^ 6)]
    exact mul_le_mul hMp (palm_poleCutoff_norm_sq_le hr) (sq_nonneg _) hMpos.le
  have hPo (R : ℝ) :
      ‖∫ η, ((Ginibre.Dyn.Force2.S : Conf → ℂ) η - poleCutoff R η) * ((F η : ℝ) : ℂ) ∂palmLaw‖ ^ 2
        ≤ ‖Ginibre.Dyn.Force2.S - poleCutoffLp R‖ ^ 2 * M := by
    have hD : MemLp (fun η => (Ginibre.Dyn.Force2.S : Conf → ℂ) η - poleCutoff R η) 2 palmLaw :=
      (Lp.memLp _).sub (Ginibre.Dyn.Force.pole_memLp R)
    have hcs := palmWindowCoefficient_sq_le hD hF2c
    have he : (fun η => ((Ginibre.Dyn.Force2.S : Conf → ℂ) η - poleCutoff R η) *
        conj ((F η : ℝ) : ℂ)) = fun η => ((Ginibre.Dyn.Force2.S : Conf → ℂ) η - poleCutoff R η) *
          ((F η : ℝ) : ℂ) := by
      funext η; simp [Complex.conj_ofReal]
    rw [he] at hcs
    have hn : (∫ η, ‖(Ginibre.Dyn.Force2.S : Conf → ℂ) η - poleCutoff R η‖ ^ 2 ∂palmLaw) =
        ‖Ginibre.Dyn.Force2.S - poleCutoffLp R‖ ^ 2 := by
      rw [lpComplex_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [(Ginibre.Dyn.Force.pole_memLp R).coeFn_toLp,
        Lp.coeFn_sub Ginibre.Dyn.Force2.S (poleCutoffLp R)] with η hη hs
      rw [hs, Pi.sub_apply]
      change _ = ‖_ - ((Ginibre.Dyn.Force.pole_memLp R).toLp (poleCutoff R) : Conf → ℂ) η‖ ^ 2
      rw [hη]
    rw [hn] at hcs
    refine hcs.trans ?_
    rw [mul_comm (‖Ginibre.Dyn.Force2.S - poleCutoffLp R‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right hMp (sq_nonneg _)
  -- annulus limit
  have hA {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
      Tendsto (fun n : ℕ => ∫ x, Fc n x * ∑ i : Fin (n + 1), palmLocalPoleAnnulus r R (x i)
        ∂shiftedFiniteLaw 1 (n + 1)) atTop
        (𝓝 (∫ η, ((F η : ℝ) : ℂ) * statistic (palmLocalPoleAnnulus r R) η ∂palmLaw)) := by
    let B' := B ∪ Metric.ball (0 : ℂ) R
    have hB' : MeasurableSet B' := h.measurableSet.union measurableSet_ball
    have hb' : Bornology.IsBounded B' := h.isBounded.union Metric.isBounded_ball
    have hloc' : ∀ ξ η : Conf, ξ.toMeasure.restrict B' = η.toMeasure.restrict B' →
        ((F ξ : ℝ) : ℂ) = ((F η : ℝ) : ℂ) := by
      intro ξ η he
      rw [h.local_eq ξ η (by
        rw [← Measure.restrict_restrict_of_subset subset_union_left (μ := ξ.toMeasure), he,
          Measure.restrict_restrict_of_subset subset_union_left])]
    have hbd' : ∀ ξ : Conf, ‖((F ξ : ℝ) : ℂ)‖ ≤ C * (1 + (ξ.toMeasure B').toReal) ^ d := by
      intro ξ
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine (h.count_bound ξ).trans ?_
      have hm : (ξ.toMeasure B).toReal ≤ (ξ.toMeasure B').toReal :=
        ENNReal.toReal_mono (ξ.lt_top_of_bounded hb').ne (measure_mono subset_union_left)
      have := h.const_nonneg
      gcongr
    have hl := palmAnnulus_pairing_tendsto hB' hb'
      (Complex.continuous_ofReal.measurable.comp h.measurable) hloc' h.const_nonneg d hbd' hr hrR
      subset_union_right
    exact hl.comp (tendsto_add_atTop_nat 1)
  -- finite decomposition
  have hdec (n : ℕ) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
      (∫ x, (∑ i : Fin (n + 1), (x i)⁻¹) * Fc n x ∂shiftedFiniteLaw 1 (n + 1)) =
        (∫ x, Fc n x * ∑ i : Fin (n + 1), palmLocalPoleAnnulus r R (x i)
          ∂shiftedFiniteLaw 1 (n + 1)) +
        (∫ x, (∑ j, poleIntegrand r (x j)) * Fc n x ∂shiftedFiniteLaw 1 (n + 1)) +
        (∫ x, Fc n x * Ginibre.Dyn.PoleTail.outerPole R 1 x ∂shiftedFiniteLaw 1 (n + 1)) := by
    have hR : 0 < R := lt_of_lt_of_le hr hrR
    have hae : (fun x : Fin (n + 1) → ℂ => (∑ i : Fin (n + 1), (x i)⁻¹) * Fc n x) =ᵐ[shiftedFiniteLaw 1 (n + 1)]
        fun x => Fc n x * (∑ i : Fin (n + 1), palmLocalPoleAnnulus r R (x i)) +
          (∑ j, poleIntegrand r (x j)) * Fc n x + Fc n x * Ginibre.Dyn.PoleTail.outerPole R 1 x := by
      filter_upwards [palm_ae_off_sphere (n + 1) (R := R)] with x hx
      rw [Finset.sum_congr rfl (fun i _ => palm_inv_split (r := r) (hx i))]
      unfold Ginibre.Dyn.PoleTail.outerPole
      simp only [Finset.sum_add_distrib]
      ring
    let K := C * (1 + (n + 1 : ℝ)) ^ d
    have hbF : ∀ᵐ x ∂shiftedFiniteLaw 1 (n + 1), ‖Fc n x‖ ≤ K := ae_of_all _ (hFcb n)
    have hamb : Measurable (fun x : Fin (n + 1) → ℂ =>
        ∑ i : Fin (n + 1), palmLocalPoleAnnulus r R (x i)) :=
      Finset.measurable_sum _ fun i _ => ((Ginibre.Dyn.Force.measurable_poleIntegrand R).sub
        (Ginibre.Dyn.Force.measurable_poleIntegrand r)).comp (measurable_pi_apply i)
    have iA : Integrable (fun x : Fin (n + 1) → ℂ =>
        Fc n x * ∑ i : Fin (n + 1), palmLocalPoleAnnulus r R (x i)) (shiftedFiniteLaw 1 (n + 1)) := by
      refine Integrable.bdd_mul ?_ (hFcm n).aestronglyMeasurable hbF
      refine (integrable_const ((n + 1 : ℝ) * r⁻¹)).mono' hamb.aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin (n + 1), ‖palmLocalPoleAnnulus r R (x i)‖ ≤ ∑ _i : Fin (n + 1), r⁻¹ :=
            Finset.sum_le_sum fun i _ => (palmAnnulus_norm_le hr hrR _).1
        _ = _ := by simp
    have iI : Integrable (fun x : Fin (n + 1) → ℂ => (∑ j, poleIntegrand r (x j)) * Fc n x)
        (shiftedFiniteLaw 1 (n + 1)) :=
      ((palm_finite_innerPole (n + 1) hr).1.integrable one_le_two).mul_bdd
        (hFcm n).aestronglyMeasurable hbF
    have iO : Integrable (fun x : Fin (n + 1) → ℂ => Fc n x * Ginibre.Dyn.PoleTail.outerPole R 1 x)
        (shiftedFiniteLaw 1 (n + 1)) :=
      ((Ginibre.Dyn.PoleTail.outerPole_memLp 1 (n + 1) hR one_pos).integrable one_le_two).bdd_mul
        (hFcm n).aestronglyMeasurable hbF
    have iAI : Integrable (fun x : Fin (n + 1) → ℂ =>
        Fc n x * (∑ i : Fin (n + 1), palmLocalPoleAnnulus r R (x i)) +
          (∑ j, poleIntegrand r (x j)) * Fc n x) (shiftedFiniteLaw 1 (n + 1)) := iA.add iI
    rw [integral_congr_ae hae, integral_add iAI iO, integral_add iA iI]
  -- Palm decomposition
  have hpalm {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
      (∫ η, (Ginibre.Dyn.Force2.S : Conf → ℂ) η * ((F η : ℝ) : ℂ) ∂palmLaw) =
        (∫ η, ((F η : ℝ) : ℂ) * statistic (palmLocalPoleAnnulus r R) η ∂palmLaw) +
        (∫ η, poleCutoff r η * ((F η : ℝ) : ℂ) ∂palmLaw) +
        (∫ η, ((Ginibre.Dyn.Force2.S : Conf → ℂ) η - poleCutoff R η) * ((F η : ℝ) : ℂ) ∂palmLaw) := by
    have hstat : MemLp (statistic (palmLocalPoleAnnulus r R)) 2 palmLaw := by
      have he : statistic (palmLocalPoleAnnulus r R) = fun η => poleCutoff R η - poleCutoff r η := by
        funext η
        rw [palm_poleCutoff_split hrR η]
        ring
      rw [he]
      exact (Ginibre.Dyn.Force.pole_memLp R).sub (Ginibre.Dyn.Force.pole_memLp r)
    have i1 : Integrable (fun η => ((F η : ℝ) : ℂ) * statistic (palmLocalPoleAnnulus r R) η)
        palmLaw := hF2c.integrable_mul hstat
    have i2 : Integrable (fun η => poleCutoff r η * ((F η : ℝ) : ℂ)) palmLaw :=
      (Ginibre.Dyn.Force.pole_memLp r).integrable_mul hF2c
    have i3 : Integrable (fun η => ((Ginibre.Dyn.Force2.S : Conf → ℂ) η - poleCutoff R η) *
        ((F η : ℝ) : ℂ)) palmLaw :=
      ((Lp.memLp Ginibre.Dyn.Force2.S).sub (Ginibre.Dyn.Force.pole_memLp R)).integrable_mul hF2c
    have i12 : Integrable (fun η => ((F η : ℝ) : ℂ) * statistic (palmLocalPoleAnnulus r R) η +
        poleCutoff r η * ((F η : ℝ) : ℂ)) palmLaw := i1.add i2
    rw [← integral_add i1 i2, ← integral_add i12 i3]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    simp only
    rw [palm_poleCutoff_split hrR η]
    ring
  -- assembly
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set e := δ / 5 with he
  have he0 : 0 < e := by positivity
  have key {z : ℂ} {c : ℝ} (hz : ‖z‖ ^ 2 ≤ c) (hc : c < e ^ 2) : ‖z‖ < e :=
    (pow_lt_pow_iff_left₀ (norm_nonneg z) he0.le two_ne_zero).mp (hz.trans_lt hc)
  have hr_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (r ^ 2 + r ^ 6) * M < e ^ 2 := by
    have hc : Tendsto (fun r : ℝ => (r ^ 2 + r ^ 6) * M) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun r : ℝ => (r ^ 2 + r ^ 6) * M) := by fun_prop
      simpa using hcont.tendsto (0 : ℝ)
    exact (hc.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by positivity))
  obtain ⟨r, hr1, hr0⟩ := (hr_ev.and self_mem_nhdsWithin).exists
  have hr0' : 0 < r := hr0
  have hR1 : Tendsto (fun R : ℝ => (Real.exp (-(R ^ 2)) + Real.sqrt 2 / R) * M) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => Real.exp (-(R ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
    have h2 : Tendsto (fun R : ℝ => Real.sqrt 2 / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (h1.add h2).mul_const M
  have hR2 : Tendsto (fun R : ℝ => ‖Ginibre.Dyn.Force2.S - poleCutoffLp R‖ ^ 2 * M) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R => ‖Ginibre.Dyn.Force2.S - poleCutoffLp R‖) atTop (𝓝 0) := by
      have := tendsto_iff_norm_sub_tendsto_zero.mp Ginibre.Dyn.Force2.tendsto_poleCutoffLp
      simpa [norm_sub_rev] using this
    simpa using (h0.pow 2).mul_const M
  obtain ⟨R, hR1', hR2', hRr⟩ := ((hR1.eventually (gt_mem_nhds (pow_pos he0 2))).and
    ((hR2.eventually (gt_mem_nhds (pow_pos he0 2))).and (eventually_ge_atTop r))).exists
  have hR0 : 0 < R := lt_of_lt_of_le hr0' hRr
  obtain ⟨n0, hn0⟩ := Metric.tendsto_atTop.mp (hA hr0' hRr) e he0
  refine ⟨n0, fun n hn => ?_⟩
  have b1 := hn0 n hn
  rw [dist_eq_norm] at b1
  have b2 := key (hI n hr0') hr1
  have b3 := key (hO n hR0) hR1'
  have b4 := key (hPi hr0') hr1
  have b5 := key (hPo R) hR2'
  change dist (∫ x, (∑ i : Fin (n + 1), (x i)⁻¹) * Fc n x ∂shiftedFiniteLaw 1 (n + 1)) _ < δ
  rw [dist_eq_norm, hdec n hr0' hRr, hpalm hr0' hRr]
  set a1 := ∫ x, Fc n x * ∑ i : Fin (n + 1), palmLocalPoleAnnulus r R (x i) ∂shiftedFiniteLaw 1 (n + 1)
  set a2 := ∫ x, (∑ j, poleIntegrand r (x j)) * Fc n x ∂shiftedFiniteLaw 1 (n + 1)
  set a3 := ∫ x, Fc n x * Ginibre.Dyn.PoleTail.outerPole R 1 x ∂shiftedFiniteLaw 1 (n + 1)
  set p1 := ∫ η, ((F η : ℝ) : ℂ) * statistic (palmLocalPoleAnnulus r R) η ∂palmLaw
  set p2 := ∫ η, poleCutoff r η * ((F η : ℝ) : ℂ) ∂palmLaw
  set p3 := ∫ η, ((Ginibre.Dyn.Force2.S : Conf → ℂ) η - poleCutoff R η) * ((F η : ℝ) : ℂ) ∂palmLaw
  have hsplit : a1 + a2 + a3 - (p1 + p2 + p3) = (a1 - p1) + a2 + a3 - p2 - p3 := by ring
  rw [hsplit]
  have t1 := norm_sub_le ((a1 - p1) + a2 + a3 - p2) p3
  have t2 := norm_sub_le ((a1 - p1) + a2 + a3) p2
  have t3 := norm_add_le ((a1 - p1) + a2) a3
  have t4 := norm_add_le (a1 - p1) a2
  linarith

/-- The real pairing of a directional pinned force with a real Palm vector. -/
theorem palm_force_inner_eq {e : ℂ} {g : Lp ℝ 2 palmLaw} {G : Conf → ℝ}
    (hg : (g : Conf → ℝ) =ᵐ[palmLaw] G) :
    inner ℝ (forceLp e) g = ∫ η, Ginibre.Dyn.Force2.bDir e η * G η ∂palmLaw := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(Ginibre.Dyn.Force2.bDir_memLp e).coeFn_toLp, hg] with η hη hG
  change forceLp e η = Ginibre.Dyn.Force2.bDir e η at hη
  simp [hη, hG, RCLike.inner_apply, mul_comm]

theorem palm_bDir_one (η : Conf) :
    Ginibre.Dyn.Force2.bDir 1 η = -((Ginibre.Dyn.Force2.S : Conf → ℂ) η).re := by
  simp [Ginibre.Dyn.Force2.bDir, Ginibre.Dyn.Force.forceDirOfLp, Ginibre.Dyn.Force.forceOfLp,
    Complex.inner]

theorem palm_bDir_I (η : Conf) :
    Ginibre.Dyn.Force2.bDir Complex.I η = ((Ginibre.Dyn.Force2.S : Conf → ℂ) η).im := by
  simp [Ginibre.Dyn.Force2.bDir, Ginibre.Dyn.Force.forceDirOfLp, Ginibre.Dyn.Force.forceOfLp,
    Complex.inner]

/-- (c) The full pole-pairing limit on compact factorial tests. -/
theorem palmPolePairingLimit_holds : PalmPolePairingLimit := by
  intro v _ F B C d h hval
  have hF2 : MemLp F 2 palmLaw := (Lp.memLp (relativeForm.incl v)).ae_eq hval
  have hlim := palm_polePairing_tendsto h hF2
  have hsq := ((continuous_norm.tendsto _).comp hlim).pow 2
  set Sv : Conf → ℂ := (Ginibre.Dyn.Force2.S : Conf → ℂ)
  have hF2c : MemLp (fun η => ((F η : ℝ) : ℂ)) 2 palmLaw := Complex.ofRealCLM.comp_memLp' hF2
  have hint : Integrable (fun η => Sv η * ((F η : ℝ) : ℂ)) palmLaw :=
    (Lp.memLp Ginibre.Dyn.Force2.S).integrable_mul hF2c
  have hre : (∫ η, Sv η * ((F η : ℝ) : ℂ) ∂palmLaw).re = ∫ η, (Sv η).re * F η ∂palmLaw := by
    have := integral_re hint
    simp only [RCLike.re_to_complex] at this
    rw [← this]
    simp
  have him : (∫ η, Sv η * ((F η : ℝ) : ℂ) ∂palmLaw).im = ∫ η, (Sv η).im * F η ∂palmLaw := by
    have := integral_im hint
    simp only [RCLike.im_to_complex] at this
    rw [← this]
    simp
  have heq : inner ℝ (forceLp 1) (relativeForm.incl v) ^ 2 +
      inner ℝ (forceLp Complex.I) (relativeForm.incl v) ^ 2 =
      ‖∫ η, Sv η * ((F η : ℝ) : ℂ) ∂palmLaw‖ ^ 2 := by
    rw [palm_force_inner_eq hval, palm_force_inner_eq hval, Complex.sq_norm, Complex.normSq_apply,
      hre, him]
    simp only [palm_bDir_one, palm_bDir_I, neg_mul, integral_neg]
    ring
  rw [heq]
  exact hsq

end PolePairing


/-! ## Rotation-exact compact approximation of first-mode Gaussian trials -/

section FirstModeApprox

open scoped ContDiff
open Ginibre.ConfSpace.Campbell (Occ tuple)
open private cutoff_shell_decay cutoff_norm_sq_decay compactFactorialVector_sub
  compactFactorialVector_value_ae legRate tupleGaussianExponent tupleGaussianPolynomial
  temperate_gaussian_polynomial temperate_gaussian_exponent pow_weighted_gaussian_bounded
  from Ginibre.Fluct.PalmGaussianMembership

/-- The exact kernel first-harmonic identity. -/
def PalmRotKernel (k : ℕ) (h : (Fin k → ℂ) → ℝ) : Prop :=
  ∀ (a : Circle) (x : Fin k → ℂ),
    h (fun j => (a : ℂ) * x j) + h (fun j => ((a⁻¹ : Circle) : ℂ) * x j) = 2 * (a : ℂ).re * h x

/-- The radial profile of the rotation-invariant bump. -/
def palmRadialProfile (t : ℝ) : ℝ := Real.smoothTransition ((4 - t) / 3)

/-- A rotation-invariant product bump on tuples. -/
def palmRadialBump (k : ℕ) (x : Fin k → ℂ) : ℝ := ∏ j, palmRadialProfile (‖x j‖ ^ 2)

theorem contDiff_palmRadialBump (k : ℕ) : ContDiff ℝ ∞ (palmRadialBump k) := by
  unfold palmRadialBump palmRadialProfile
  refine contDiff_prod fun j _ => ?_
  refine Real.smoothTransition.contDiff.comp ?_
  refine ((contDiff_const.sub ?_).div_const 3)
  exact (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ j)

theorem palmRadialBump_mem (k : ℕ) (x : Fin k → ℂ) : palmRadialBump k x ∈ Icc (0 : ℝ) 1 := by
  unfold palmRadialBump
  constructor
  · exact Finset.prod_nonneg fun j _ => Real.smoothTransition.nonneg _
  · exact Finset.prod_le_one₀ (fun j _ => Real.smoothTransition.nonneg _)
      fun j _ => Real.smoothTransition.le_one _

theorem palmRadialBump_eq_one {k : ℕ} {x : Fin k → ℂ} (hx : ‖x‖ ≤ 1) : palmRadialBump k x = 1 := by
  unfold palmRadialBump
  refine Finset.prod_eq_one fun j _ => ?_
  unfold palmRadialProfile
  apply Real.smoothTransition.one_of_one_le
  have h1 : ‖x j‖ ≤ 1 := (norm_le_pi_norm x j).trans hx
  have h2 : ‖x j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x j)]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
  linarith

theorem palmRadialBump_eq_zero {k : ℕ} {x : Fin k → ℂ} (hx : 2 ≤ ‖x‖) : palmRadialBump k x = 0 := by
  unfold palmRadialBump
  have hj : ∃ j, 2 ≤ ‖x j‖ := by
    by_contra hne
    simp only [not_exists, not_le] at hne
    have := (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 2)).2 hne
    linarith
  obtain ⟨j, hj⟩ := hj
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  unfold palmRadialProfile
  apply Real.smoothTransition.zero_of_nonpos
  have h2 : 4 ≤ ‖x j‖ ^ 2 := by nlinarith
  apply div_nonpos_of_nonpos_of_nonneg <;> linarith

theorem palmRadialBump_rot {k : ℕ} (a : Circle) (x : Fin k → ℂ) :
    palmRadialBump k (fun j => (a : ℂ) * x j) = palmRadialBump k x := by
  unfold palmRadialBump
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [norm_mul, Circle.norm_coe, one_mul]

theorem palmRadialBump_fderiv_bound (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖fderiv ℝ (palmRadialBump k) x‖ ≤ B := by
  have hc : HasCompactSupport (palmRadialBump k) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Fin k → ℂ) 2)
      (fun x hx => palmRadialBump_eq_zero (le_of_not_ge (by simpa only [Metric.mem_closedBall,
        dist_zero_right] using hx)))
  obtain ⟨M, hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    ((contDiff_palmRadialBump k).continuous_fderiv (by simp))
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

/-- The radial spatial cutoff preserves the kernel rotation identity. -/
theorem palmRotKernel_cutoff {k : ℕ} {f : (Fin k → ℂ) → ℝ} (hf : PalmRotKernel k f) (n : ℕ) :
    PalmRotKernel k (fun x => spatialCut (palmRadialBump k) n x * f x) := by
  intro a x
  have hb (c : Circle) : spatialCut (palmRadialBump k) n (fun j => (c : ℂ) * x j) =
      spatialCut (palmRadialBump k) n x := by
    unfold spatialCut
    have he : ((n : ℝ) + 1)⁻¹ • (fun j => (c : ℂ) * x j) =
        fun j => (c : ℂ) * ((((n : ℝ) + 1)⁻¹ • x) j) := by
      funext j
      simp only [Pi.smul_apply, Complex.real_smul]
      ring
    rw [he, palmRadialBump_rot]
  simp only
  rw [hb a, hb a⁻¹, ← mul_add, hf a x]
  ring

set_option maxHeartbeats 1200000 in
/-- A smooth kernel with Gaussian decay is the form-norm limit of its radial
compact cutoffs, whose limit is represented by the ordered sum. -/
theorem palm_cutoff_tendsto_of_gaussian_decay {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C)
    (hf' : ∀ x, ‖f x‖ + ‖fderiv ℝ f x‖ ≤ C * Real.exp (-d * ‖x‖ ^ 2))
    (hsum : ∀ᵐ η ∂palmLaw, Summable (fun i : Fin k ↪ Occ η => ‖f (tuple η i)‖)) :
    ∃ (hfn : ∀ n : ℕ, ContDiff ℝ ∞ (fun x => spatialCut (palmRadialBump k) n x * f x))
      (hc : ∀ n : ℕ, HasCompactSupport (fun x => spatialCut (palmRadialBump k) n x * f x)),
      ∃ v : RelDom, (∀ᵐ η ∂palmLaw, relativeForm.incl v η = ∑' i : Fin k ↪ Occ η, f (tuple η i)) ∧
        Tendsto (fun n => compactFactorialVector (hfn n) (hc n)) atTop (𝓝 v) := by
  let b := palmRadialBump k
  have hb : ContDiff ℝ ∞ b := contDiff_palmRadialBump k
  have hI : ∀ x, b x ∈ Icc 0 1 := palmRadialBump_mem k
  have h1 : ∀ x : Fin k → ℂ, ‖x‖ ≤ 1 → b x = 1 := fun x hx => palmRadialBump_eq_one hx
  have h0 : ∀ x : Fin k → ℂ, 2 ≤ ‖x‖ → b x = 0 := fun x hx => palmRadialBump_eq_zero hx
  obtain ⟨B, hB, hb'⟩ := palmRadialBump_fderiv_bound k
  let fn (n : ℕ) (x : Fin k → ℂ) := spatialCut b n x * f x
  have hfn (n : ℕ) : ContDiff ℝ ∞ (fn n) := (contDiff_spatialCut hb n).mul hf
  have hzero (n : ℕ) (x : Fin k → ℂ) (hx : 2*((n : ℝ)+1) ≤ ‖x‖) : fn n x = 0 := by
    simp [fn, spatialCut_eq_zero h0 hx]
  have hc (n : ℕ) : HasCompactSupport (fn n) :=
    HasCompactSupport.intro (isCompact_closedBall 0 (2*((n : ℝ)+1)))
      (fun x hx => hzero n x (le_of_not_ge (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)))
  refine ⟨hfn, hc, ?_⟩
  let u (n : ℕ) := compactFactorialVector (hfn n) (hc n)
  let H := (2+2*B)*C
  have hH : 0 ≤ H := by unfold H; positivity
  obtain ⟨t, ht, hm⟩ := cutoff_norm_sq_decay (H := H) hd k
  let p := 2*(k+1)
  let K := 2*H^2 * (p.factorial : ℝ) * t⁻¹ ^ p * Real.exp t
  have hK : 0 ≤ K := by unfold K; positivity
  have hnorm (n : ℕ) : ‖u (n+1) - u n‖^2 ≤ K * Real.exp (-d * ((n : ℝ)+1)^2) := by
    rw [show u (n+1) - u n =
      compactFactorialVector ((hfn (n+1)).sub (hfn n)) ((hc (n+1)).sub (hc n)) from
        compactFactorialVector_sub _ _ _ _]
    let R := 2*((n : ℝ)+2)
    have hs (x : Fin k → ℂ) (hx : ∃ j, x j ∉ Metric.ball 0 R) : fn (n+1) x - fn n x = 0 := by
      obtain ⟨j, hj⟩ := hx
      have hxR : R ≤ ‖x‖ :=
        (le_of_not_gt (fun h : ‖x j‖ < R => hj (mem_ball_zero_iff.mpr h))).trans
          (norm_le_pi_norm x j)
      have hxS : 2 * (((n + 1 : ℕ) : ℝ) + 1) ≤ ‖x‖ := by
        dsimp [R] at hxR
        push_cast
        linarith only [hxR]
      have hxN : 2*((n : ℝ)+1) ≤ ‖x‖ := by dsimp [R] at hxR; linarith
      rw [hzero (n+1) x hxS, hzero n x hxN, sub_zero]
    have hbd := norm_compactFactorialVector_sq_le_window ((hfn (n+1)).sub (hfn n))
      ((hc (n+1)).sub (hc n)) (R := R) (C := H * Real.exp (-d * ((n : ℝ)+1)^2)) (t := t)
      (by unfold R; positivity) (by positivity) ht hs
      (fun x => (cutoff_shell_decay hf hb hI h1 hB hC hd hb' hf' n x).1)
      (fun x => (cutoff_shell_decay hf hb hI h1 hB hC hd hb' hf' n x).2)
    exact hbd.trans (hm n)
  have hgeom (n : ℕ) :
      dist (u n) (u (n+1)) ≤ Real.sqrt K * (Real.exp (-(d/2)))^n := by
    rw [dist_comm, dist_eq_norm]
    have hD : Real.exp (-d*((n : ℝ)+1)^2) ≤ (Real.exp (-(d/2)))^(n*2) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [sq_nonneg (n : ℝ), mul_nonneg hd.le (sq_nonneg (n : ℝ)),
        mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) n)]
    have h := (hnorm n).trans (mul_le_mul_of_nonneg_left hD hK)
    rw [pow_mul, ← Real.sq_sqrt hK, ← mul_pow] at h
    exact (sq_le_sq.mp h).trans_eq (abs_of_nonneg (by positivity)) |>.trans_eq' (abs_of_nonneg (norm_nonneg _))
  have hcu : CauchySeq u :=
    cauchySeq_of_le_geometric _ _ (Real.exp_lt_one_iff.mpr (by linarith)) hgeom
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨v, ?_, hv⟩
  have hv' : Tendsto (fun n => relativeForm.incl (u n)) atTop (𝓝 (relativeForm.incl v)) :=
    (relativeForm.incl.continuous.tendsto v).comp hv
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hv').exists_seq_tendsto_ae
  have hrep : ∀ᵐ η ∂palmLaw, ∀ n, relativeForm.incl (u n) η = compactFactorialStatistic (fn n) η :=
    ae_all_iff.mpr (fun n => compactFactorialVector_value_ae (hfn n) (hc n))
  filter_upwards [hlim, hrep, hsum] with η hlim hrep hsum
  have hp : Tendsto (fun n => compactFactorialStatistic (fn n) η) atTop
      (𝓝 (∑' i : Fin k ↪ Occ η, f (tuple η i))) := by
    apply tendsto_tsum_of_dominated_convergence hsum
    · intro i
      apply tendsto_const_nhds.congr'
      obtain ⟨N, hN⟩ := exists_nat_ge ‖tuple η i‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have hx : ‖tuple η i‖ ≤ (n : ℝ)+1 := by
        have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      simp [fn, spatialCut_eq_one h1 hx]
    · exact Eventually.of_forall fun n i => by
        change ‖spatialCut b n (tuple η i) * f (tuple η i)‖ ≤ _
        have hcut : spatialCut b n (tuple η i) ∈ Icc (0 : ℝ) 1 := hI _
        rw [norm_mul, Real.norm_of_nonneg hcut.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hcut.2
  apply tendsto_nhds_unique hlim
  exact (hp.comp hns.tendsto_atTop).congr (fun n => (hrep (ns n)).symm)

/-- The complex kernel of a Gaussian trial. -/
def palmTrialKernel (l : List Leg) (x : Fin l.length → ℂ) : ℂ :=
  ∏ j : Fin l.length, x j ^ (l.get j).p * star (x j) ^ (l.get j).q *
    (Real.exp (-(((l.get j).num : ℝ) / (l.get j).den) * ‖x j‖ ^ 2) : ℂ)

theorem trialTerm_eq_palmTrialKernel (l : List Leg) (η : Conf) (i : Fin l.length ↪ Occ η) :
    trialTerm l η i = palmTrialKernel l (tuple η i) := rfl

theorem gaussianTupleKernel_eq_re (l : List Leg) (x : Fin l.length → ℂ) :
    gaussianTupleKernel l x = (palmTrialKernel l x).re := by
  classical
  unfold gaussianTupleKernel tupleGaussianExponent tupleGaussianPolynomial palmTrialKernel
  simp only [legRate, neg_mul]
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  let a (j : Fin l.length) := x j ^ (l.get j).p * star (x j) ^ (l.get j).q
  let e (j : Fin l.length) := Real.exp (-(↑(l.get j).num / ↑(l.get j).den * ‖x j‖ ^ 2))
  change (∏ j, e j) * (∏ j, a j).re = (∏ j, a j * (e j : ℂ)).re
  calc
    _ = ((∏ j, a j) * (↑(∏ j, e j) : ℂ)).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    _ = _ := by
      rw [Complex.ofReal_prod]
      exact congrArg Complex.re
        (Finset.prod_mul_distrib (s := Finset.univ) (f := a) (g := fun j => (e j : ℂ))).symm

/-- The angular degree of a leg list. -/
def palmLegDegree (l : List Leg) : ℤ := (l.map fun i => (i.p : ℤ) - i.q).sum

private theorem prod_zpow_sum {ι : Type*} (s : Finset ι) {c : ℂ} (hc : c ≠ 0) (e : ι → ℤ) :
    ∏ j ∈ s, c ^ e j = c ^ (∑ j ∈ s, e j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hc]

theorem palmTrialKernel_rot (l : List Leg) {c : ℂ} (hc : ‖c‖ = 1) (x : Fin l.length → ℂ) :
    palmTrialKernel l (fun j => c * x j) = c ^ palmLegDegree l * palmTrialKernel l x := by
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  have hstar : star c = c⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hc]
    simp
  unfold palmTrialKernel
  have hfac (j : Fin l.length) :
      (c * x j) ^ (l.get j).p * star (c * x j) ^ (l.get j).q *
        (Real.exp (-(((l.get j).num : ℝ) / (l.get j).den) * ‖c * x j‖ ^ 2) : ℂ) =
      c ^ (((l.get j).p : ℤ) - (l.get j).q) *
        (x j ^ (l.get j).p * star (x j) ^ (l.get j).q *
          (Real.exp (-(((l.get j).num : ℝ) / (l.get j).den) * ‖x j‖ ^ 2) : ℂ)) := by
    rw [norm_mul, hc, one_mul, star_mul', hstar, mul_pow, mul_pow, inv_pow,
      zpow_sub₀ hc0, zpow_natCast, zpow_natCast]
    field_simp
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, prod_zpow_sum _ hc0]
  congr 2
  unfold palmLegDegree
  rw [← Fin.sum_univ_fun_getElem]
  rfl

private theorem palm_pos_common_gaussian_rate {l : List Leg}
    (hpos : ∀ i ∈ l, 0 < i.num ∧ 0 < i.den) :
    ∃ b : ℝ, 0 < b ∧ ∀ x, b * ‖x‖^2 ≤ tupleGaussianExponent l x := by
  classical
  have hp (j : Fin l.length) : 0 < legRate (l.get j) := by
    rcases hpos _ (List.get_mem l j) with ⟨hn, hd⟩
    unfold legRate
    positivity
  have hsmall (s : Finset (Fin l.length)) : ∃ b : ℝ, 0 < b ∧ ∀ j ∈ s, b ≤ legRate (l.get j) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | insert i s hi ih =>
        obtain ⟨b, hb, h⟩ := ih
        refine ⟨min b (legRate (l.get i)), lt_min hb (hp i), ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h j hj)
  obtain ⟨b, hb, he⟩ := hsmall Finset.univ
  refine ⟨b, hb, fun x => ?_⟩
  have hq : 0 ≤ tupleGaussianExponent l x := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hp j).le (sq_nonneg _)
  have hn : ‖x‖ ≤ Real.sqrt (tupleGaussianExponent l x / b) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro j
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
    apply (le_div_iff₀ hb).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (he j (Finset.mem_univ _)) (sq_nonneg _)).trans
      (show _ ≤ ∑ i, legRate (l.get i) * ‖x i‖^2 from
        Finset.single_le_sum (f := fun i => legRate (l.get i) * ‖x i‖^2)
          (fun i _ => mul_nonneg (hp i).le (sq_nonneg _)) (Finset.mem_univ j))
  have h := (le_div_iff₀ hb).mp
    ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt (div_nonneg hq hb.le)))
  simpa only [mul_comm] using h

set_option maxHeartbeats 800000 in
/-- Gaussian decay of the real trial kernel for every list with positive rates. -/
theorem palm_gaussianTupleKernel_decay {l : List Leg} (hpos : ∀ i ∈ l, 0 < i.num ∧ 0 < i.den) :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ x,
      ‖gaussianTupleKernel l x‖ + ‖fderiv ℝ (gaussianTupleKernel l) x‖ ≤
        C * Real.exp (-d * ‖x‖ ^ 2) := by
  let A := tupleGaussianPolynomial l
  let Q := tupleGaussianExponent l
  obtain ⟨b, hb, hQ⟩ := palm_pos_common_gaussian_rate hpos
  obtain ⟨p, U, hU, hA⟩ := (temperate_gaussian_polynomial l).norm_iteratedFDeriv_le_uniform 1
  obtain ⟨q, V, hV, hQ'⟩ := (temperate_gaussian_exponent l).norm_iteratedFDeriv_le_uniform 1
  obtain ⟨W, hW, hW'⟩ := pow_weighted_gaussian_bounded (by positivity : 0 < b/2) (p+q)
  refine ⟨b/2, (2*U+U*V)*W, by positivity, by positivity, fun x => ?_⟩
  let z := 1 + ‖x‖
  have hz : 1 ≤ z := by dsimp [z]; linarith [norm_nonneg x]
  have ha : ‖A x‖ ≤ U*z^p := by simpa only [norm_iteratedFDeriv_zero] using hA 0 zero_le_one x
  have ha' : ‖fderiv ℝ A x‖ ≤ U*z^p := by simpa only [norm_iteratedFDeriv_one] using hA 1 le_rfl x
  have hq' : ‖fderiv ℝ Q x‖ ≤ V*z^q := by simpa only [norm_iteratedFDeriv_one] using hQ' 1 le_rfl x
  have hdf := ((((temperate_gaussian_exponent l).1.differentiable (by simp) x).hasFDerivAt.neg).exp).mul
    ((temperate_gaussian_polynomial l).1.differentiable (by simp) x).hasFDerivAt
  have hd : HasFDerivAt (gaussianTupleKernel l) _ x := hdf
  have hd' : ‖fderiv ℝ (gaussianTupleKernel l) x‖ ≤ Real.exp (-Q x) *
       (‖fderiv ℝ A x‖ + ‖A x‖ * ‖fderiv ℝ Q x‖) := by
    rw [hd.fderiv]
    refine (norm_add_le _ _).trans_eq ?_
    simp only [A, Q, Pi.neg_apply, norm_smul, norm_neg, Real.norm_of_nonneg (Real.exp_nonneg _)]
    ring
  have hExp : Real.exp (-Q x) ≤ Real.exp (-(b/2)*‖x‖^2) * Real.exp (-(b/2)*‖x‖^2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hQ x])
  calc
    _ ≤ Real.exp (-Q x) * (‖A x‖ + ‖fderiv ℝ A x‖ + ‖A x‖ * ‖fderiv ℝ Q x‖) := by
      have hv : ‖gaussianTupleKernel l x‖ = Real.exp (-Q x) * ‖A x‖ := by
        rw [gaussianTupleKernel, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      rw [hv]
      nlinarith only [hd']
    _ ≤ Real.exp (-Q x) * ((2*U+U*V)*z^(p+q)) := by
      have hpq : z^p ≤ z^(p+q) := pow_le_pow_right₀ hz (by omega)
      have hprod := mul_le_mul ha hq' (norm_nonneg _) (by positivity : 0 ≤ U*z^p)
      rw [show U*z^p*(V*z^q) = U*V*z^(p+q) by rw [pow_add]; ring] at hprod
      gcongr
      nlinarith only [ha, ha', hprod, mul_le_mul_of_nonneg_left hpq hU]
    _ ≤ _ := by
      calc
        _ ≤ (Real.exp (-(b/2)*‖x‖^2) * Real.exp (-(b/2)*‖x‖^2)) *
            ((2*U+U*V)*z^(p+q)) := mul_le_mul_of_nonneg_right hExp (by positivity)
        _ = ((2*U+U*V) * (z^(p+q) * Real.exp (-(b/2)*‖x‖^2))) *
            Real.exp (-(b/2)*‖x‖^2) := by ring
        _ ≤ _ := by gcongr; exact hW' _ (norm_nonneg _)

/-- Decay is preserved by a unit complex rotation of all coordinates. -/
theorem palm_decay_rot {k : ℕ} {f : (Fin k → ℂ) → ℝ} (hf : ContDiff ℝ ∞ f) {d C : ℝ}
    (hdec : ∀ x, ‖f x‖ + ‖fderiv ℝ f x‖ ≤ C * Real.exp (-d * ‖x‖ ^ 2)) {c : ℂ} (hc : ‖c‖ = 1) :
    ContDiff ℝ ∞ (fun x : Fin k → ℂ => f (fun j => c * x j)) ∧
      ∀ x, ‖f (fun j => c * x j)‖ + ‖fderiv ℝ (fun x : Fin k → ℂ => f (fun j => c * x j)) x‖ ≤
        C * Real.exp (-d * ‖x‖ ^ 2) := by
  let L : (Fin k → ℂ) →L[ℝ] (Fin k → ℂ) :=
    ((c • ContinuousLinearMap.id ℂ (Fin k → ℂ)).restrictScalars ℝ)
  have hL (x : Fin k → ℂ) : L x = fun j => c * x j := by
    funext j; simp [L]
  have hLn (x : Fin k → ℂ) : ‖L x‖ = ‖x‖ := by
    simp [L, norm_smul, hc]
  have hfun : (fun x : Fin k → ℂ => f (fun j => c * x j)) = f ∘ L := by
    funext x; simp [hL]
  rw [hfun]
  refine ⟨hf.comp L.contDiff, fun x => ?_⟩
  have hd : fderiv ℝ (f ∘ L) x = (fderiv ℝ f (L x)).comp L :=
    ((hf.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  have hLnorm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [hLn, one_mul]
  have h1 : ‖fderiv ℝ (f ∘ L) x‖ ≤ ‖fderiv ℝ f (L x)‖ := by
    rw [hd]
    exact ((fderiv ℝ f (L x)).opNorm_comp_le L).trans (mul_le_of_le_one_right (norm_nonneg _) hLnorm)
  have h2 := hdec (L x)
  rw [hLn] at h2
  show ‖f (L x)‖ + _ ≤ _
  linarith

/-- Every first-mode Gaussian trial vector is represented by a rotation-exact real
kernel with Gaussian decay. -/
theorem palm_firstMode_kernel {g : RelDom} (hg : g ∈ palmFirstModeGaussianVectors) :
    ∃ (k : ℕ) (f : (Fin k → ℂ) → ℝ) (d C : ℝ), ContDiff ℝ ∞ f ∧ 0 < d ∧ 0 ≤ C ∧
      (∀ x, ‖f x‖ + ‖fderiv ℝ f x‖ ≤ C * Real.exp (-d * ‖x‖ ^ 2)) ∧ PalmRotKernel k f ∧
      ∀ᵐ η ∂palmLaw, Summable (fun i : Fin k ↪ Occ η => ‖f (tuple η i)‖) ∧
        relativeForm.incl g η = ∑' i : Fin k ↪ Occ η, f (tuple η i) := by
  obtain ⟨l, hl, hdeg, π, hπ, hv⟩ := hg
  have hpos : ∀ i ∈ l, 0 < i.num ∧ 0 < i.den := fun i hi => ⟨(hl i hi).1, (hl i hi).2.1⟩
  obtain ⟨d, C, hd, hC, hdec⟩ := palm_gaussianTupleKernel_decay hpos
  have hD : palmLegDegree l = 1 ∨ palmLegDegree l = -1 := Int.natAbs_eq_iff.mp hdeg
  -- choice of the unit rotation
  obtain ⟨c, hc, hcπ⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ w : ℂ, (c ^ palmLegDegree l * w).re = π w := by
    rcases hπ with rfl | rfl
    · exact ⟨1, by simp, fun w => by simp⟩
    · rcases hD with h | h
      · exact ⟨-Complex.I, by simp, fun w => by rw [h]; simp⟩
      · exact ⟨Complex.I, by simp, fun w => by rw [h]; simp [zpow_neg]⟩
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  let f : (Fin l.length → ℂ) → ℝ := fun x => gaussianTupleKernel l (fun j => c * x j)
  obtain ⟨hfs, hfd⟩ := palm_decay_rot (contDiff_gaussianTupleKernel l) hdec hc
  have hfP (x : Fin l.length → ℂ) : f x = π (palmTrialKernel l x) := by
    simp only [f, gaussianTupleKernel_eq_re, palmTrialKernel_rot l hc, hcπ]
  refine ⟨l.length, f, d, C, hfs, hd, hC, hfd, ?_, ?_⟩
  · intro a x
    have ha : ‖(a : ℂ)‖ = 1 := Circle.norm_coe a
    have ha' : ‖((a⁻¹ : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
    have hrot (b : ℂ) (hb : ‖b‖ = 1) : f (fun j => b * x j) =
        (b ^ palmLegDegree l * (c ^ palmLegDegree l * palmTrialKernel l x)).re := by
      simp only [f, gaussianTupleKernel_eq_re]
      rw [show (fun j => c * (b * x j)) = fun j => b * (c * x j) from funext fun j => by ring,
        palmTrialKernel_rot l hb, palmTrialKernel_rot l hc]
    have hf0 : f x = (c ^ palmLegDegree l * palmTrialKernel l x).re := by
      simp only [f, gaussianTupleKernel_eq_re, palmTrialKernel_rot l hc]
    rw [hrot _ ha, hrot _ ha', hf0, ← Complex.add_re, ← add_mul]
    have hsum : (a : ℂ) ^ palmLegDegree l + ((a⁻¹ : Circle) : ℂ) ^ palmLegDegree l =
        ((2 * (a : ℂ).re : ℝ) : ℂ) := by
      rw [Circle.coe_inv_eq_conj]
      rcases hD with h | h
      · rw [h, zpow_one, zpow_one, Complex.add_conj]
      · rw [h, zpow_neg, zpow_one, zpow_neg, zpow_one, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
          inv_inv, add_comm, ← Circle.coe_inv, Circle.coe_inv_eq_conj, Complex.add_conj]
    rw [hsum, Complex.re_ofReal_mul]
  · filter_upwards [hv] with η hη
    obtain ⟨hs, hval⟩ := hη
    have hT (i : Fin l.length ↪ Occ η) : f (tuple η i) = π (trialTerm l η i) := by
      rw [trialTerm_eq_palmTrialKernel, hfP]
    have hnorm : Summable (fun i : Fin l.length ↪ Occ η => ‖trialTerm l η i‖) :=
      summable_norm_iff.mpr hs
    refine ⟨hnorm.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_, ?_⟩
    · rw [hT, Real.norm_eq_abs]
      rcases hπ with rfl | rfl
      · exact Complex.abs_re_le_norm _
      · exact Complex.abs_im_le_norm _
    · rw [hval]
      simp_rw [hT]
      rcases hπ with rfl | rfl
      · exact Complex.re_tsum hs
      · exact Complex.im_tsum hs

/-- Rotation-exact compact factorial vectors. -/
def palmRotCompactVectors : Set RelDom :=
  {u | ∃ (k : ℕ) (f : (Fin k → ℂ) → ℝ), PalmRotKernel k f ∧ ContDiff ℝ ∞ f ∧
    HasCompactSupport f ∧ relativeForm.incl u =ᵐ[palmLaw] compactFactorialStatistic f}

theorem palmRotCompactVectors_subset : palmRotCompactVectors ⊆ compactFactorialVectors := by
  rintro u ⟨k, f, -, hf, hc, hv⟩
  exact ⟨k, f, hf, hc, hv⟩

/-- Graph-norm approximation of the first-mode Gaussian span by rotation-exact
compact factorial spans. -/
theorem palm_firstMode_rotApprox {u : RelDom}
    (hu : u ∈ Submodule.span ℝ palmFirstModeGaussianVectors) :
    ∃ v : ℕ → RelDom, Tendsto v atTop (𝓝 u) ∧
      ∀ m, v m ∈ Submodule.span ℝ palmRotCompactVectors := by
  induction hu using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k, f, d, C, hf, hd, hC, hdec, hrot, hae⟩ := palm_firstMode_kernel hg
    obtain ⟨hfn, hc, v, hv, hlim⟩ :=
      palm_cutoff_tendsto_of_gaussian_decay hf hd hC hdec (hae.mono fun η h => h.1)
    have hgv : g = v := by
      apply relativeForm.injective
      apply Lp.ext
      filter_upwards [hae, hv] with η h1 h2
      rw [h1.2, h2]
    subst hgv
    exact ⟨_, hlim, fun m => Submodule.subset_span ⟨k, _, palmRotKernel_cutoff hrot m, hfn m, hc m,
      compactFactorialVector_value_ae (hfn m) (hc m)⟩⟩
  | zero => exact ⟨fun _ => 0, tendsto_const_nhds, fun _ => Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨vx, hvx, hmx⟩ := hx
    obtain ⟨vy, hvy, hmy⟩ := hy
    exact ⟨fun m => vx m + vy m, hvx.add hvy, fun m => Submodule.add_mem _ (hmx m) (hmy m)⟩
  | smul c x _ hx =>
    obtain ⟨vx, hvx, hmx⟩ := hx
    exact ⟨fun m => c • vx m, hvx.const_smul c, fun m => Submodule.smul_mem _ c (hmx m)⟩

/-- Labelled first-harmonic identity of the rotation-exact statistic span. -/
theorem palm_rot_tuple_of_mem_span {G : Conf → ℝ}
    (hG : G ∈ palmCompactFactorialSpanOf PalmRotKernel) (N : ℕ) (a : Circle) (x : Fin N → ℂ) :
    G (ofTuple (fun i => rotIso a (x i))) + G (ofTuple (fun i => rotIso a⁻¹ (x i))) =
      2 * (a : ℂ).re * G (ofTuple x) := by
  induction hG using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k, f, hrot, -, -, rfl⟩ := hg
    rw [compactFactorial_ofTuple, compactFactorial_ofTuple, compactFactorial_ofTuple,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact hrot a (x ∘ e)
  | zero => simp
  | add g h _ _ hg hh =>
    simp only [Pi.add_apply]
    linear_combination hg + hh
  | smul c g _ hg =>
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * hg

/-- (d) Local first-mode approximation. -/
theorem palmFirstModeLocalApproximation_holds : PalmFirstModeLocalApproximation := by
  intro u hu
  obtain ⟨v, hv, hvm⟩ := palm_firstMode_rotApprox hu
  refine ⟨v, hv, fun m => ⟨Submodule.span_mono palmRotCompactVectors_subset (hvm m), ?_⟩⟩
  obtain ⟨G, hG, hval, -⟩ := palm_exists_canon (P := PalmRotKernel) (S := palmRotCompactVectors)
    (fun w hw => hw) (hvm m)
  obtain ⟨R, C, d, h⟩ := palmBallTupleStat_of_mem_span hG
  exact ⟨G, _, C, d, h.toLocal, hval, fun n a x => palm_rot_tuple_of_mem_span hG (n + 1) a x⟩

end FirstModeApprox


/-! ## Unconditional transfer and the P5 targets -/

section Transfer

/-- (b) restricted to the canonical compact factorial representatives: every
compact factorial span vector has a local tuple representative whose finite
gradient energies converge to the squared occurrence derivative. -/
theorem palmCanonicalOccurrenceEnergyLimit :
    ∀ v ∈ (Submodule.span ℝ compactFactorialVectors : Set RelDom),
      ∃ (F : Conf → ℝ) (B : Set ℂ) (C : ℝ) (d : ℕ),
        PalmLocalTupleStat F B C d ∧ relativeForm.incl v =ᵐ[palmLaw] F ∧
          Tendsto (fun n => palmFiniteGradEnergy F n) atTop (𝓝 (‖occDer v‖ ^ 2)) := by
  intro v hv
  obtain ⟨G, hG, hval, hocc⟩ := palm_exists_canon (P := fun _ _ => True)
    (S := compactFactorialVectors)
    (fun w hw => by
      obtain ⟨k, f, hf, hc, hw⟩ := hw
      exact ⟨k, f, trivial, hf, hc, hw⟩) hv
  obtain ⟨R, C, d, hb⟩ := palmBallTupleStat_of_mem_span hG
  exact ⟨G, _, C, d, hb.toLocal, hval,
    palm_gradEnergy_tendsto (palmCompactFactorialSpanOf_le_Csector _ hG) hb hocc⟩

/-- The compact intrinsic estimate (4.7)+(4.8) on the compact factorial span. -/
theorem p5CompactIntrinsic_holds : P5CompactIntrinsic := by
  intro u hu
  obtain ⟨F, B, C, d, h, hv, hen⟩ := palmCanonicalOccurrenceEnergyLimit u hu
  rw [palm_centered_norm_sq hv]
  have hlim := (hen.const_mul (1 / 2 : ℝ)).add (h.error_tendsto.const_mul 2)
  rw [mul_zero, add_zero] at hlim
  exact le_of_tendsto_of_tendsto' h.variance_tendsto hlim
    (h.finite_intrinsic palmFiniteIntrinsicFamily_holds)

/-- The Gaussian first-mode single-hole estimate (4.9). -/
theorem p5GaussianHarmonicHoleBound_holds : P5GaussianHarmonicHoleBound := by
  intro u hu
  obtain ⟨v, hvlim, hvm⟩ := palm_firstMode_rotApprox hu
  let Φ : RelDom → ℝ := fun w => (1 / 2 : ℝ) * ‖occDer w‖ ^ 2 -
    (2 * ‖relativeForm.incl w‖ ^ 2 - 2 * ((inner ℝ (forceLp 1) (relativeForm.incl w)) ^ 2 +
      (inner ℝ (forceLp Complex.I) (relativeForm.incl w)) ^ 2))
  have hΦ : Continuous Φ := by
    refine ((occDer.continuous.norm.pow 2).const_mul _).sub ?_
    refine ((relativeForm.incl.continuous.norm.pow 2).const_mul _).sub ?_
    exact (((continuous_const.inner relativeForm.incl.continuous).pow 2).add
      ((continuous_const.inner relativeForm.incl.continuous).pow 2)).const_mul _
  have hm (m : ℕ) : 0 ≤ Φ (v m) := by
    obtain ⟨G, hG, hval, hocc⟩ := palm_exists_canon (P := PalmRotKernel)
      (S := palmRotCompactVectors) (fun w hw => hw) (hvm m)
    obtain ⟨R, C, d, hb⟩ := palmBallTupleStat_of_mem_span hG
    have h := hb.toLocal
    have hen := palm_gradEnergy_tendsto
      (palmCompactFactorialSpanOf_le_Csector _ hG) hb hocc
    have hpole := palmPolePairingLimit_holds (v m)
      (Submodule.span_mono palmRotCompactVectors_subset (hvm m)) G _ C d h hval
    have hsq := h.sq_tendsto
    rw [← palm_norm_sq_of_ae hval] at hsq
    have hlim := ((hen.const_mul (1 / 4 : ℝ)).add hpole).add h.error_tendsto
    rw [add_zero] at hlim
    have hle := le_of_tendsto_of_tendsto' hsq hlim fun n =>
      h.finite_hole palmFiniteHoleFamily_holds n (fun a x => palm_rot_tuple_of_mem_span hG (n + 1) a x)
    simp only [Φ]
    linarith
  have hlimΦ := (hΦ.tendsto u).comp hvlim
  have := ge_of_tendsto hlimΦ (Eventually.of_forall hm)
  simp only [Φ] at this
  linarith

/-- The finite-to-Palm transfer, unconditionally. -/
theorem palmFiniteToPalmTransfer_holds : PalmFiniteToPalmTransfer :=
  fun _ _ => ⟨p5CompactIntrinsic_holds, p5GaussianHarmonicHoleBound_holds⟩

/-- **The four P5 targets, unconditionally.** -/
theorem p5Targets_holds : P5Intrinsic ∧ P5Dipole ∧ P5ForceSupport ∧ FixedSpace :=
  p5Targets_of_projection_transfer palmGaussianGroundProjection_holds palmFiniteToPalmTransfer_holds

/-- Open identification input isolating the remaining step of (b) as literally
stated: two local tuple statistics that agree Palm-almost everywhere agree on
all labelled tuples. It is not used by any exported unconditional theorem. -/
def PalmLocalTupleIdentification : Prop :=
  ∀ (F G : Conf → ℝ) (B B' : Set ℂ) (C C' : ℝ) (d d' : ℕ),
    PalmLocalTupleStat F B C d → PalmLocalTupleStat G B' C' d' → F =ᵐ[palmLaw] G →
      ∀ (n : ℕ) (x : Fin (n + 1) → ℂ), F (ofTuple x) = G (ofTuple x)

/-- (b) as literally stated, reduced to the identification input. -/
theorem palmLocalOccurrenceEnergyLimit_of_identification (hid : PalmLocalTupleIdentification) :
    PalmLocalOccurrenceEnergyLimit := by
  intro v hv F B C d h hval
  obtain ⟨G, B', C', d', h', hval', hen⟩ := palmCanonicalOccurrenceEnergyLimit v hv
  have heq := hid F G B B' C C' d d' h h' (hval.symm.trans hval')
  refine hen.congr fun n => ?_
  unfold palmFiniteGradEnergy
  simp_rw [heq n]

end Transfer


end Ginibre.Fluct.Palm
