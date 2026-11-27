import Mathlib
open MeasureTheory Filter Topology BoundedContinuousFunction
namespace GinibreWitness
variable {Ω : Type*} [MeasurableSpace Ω]

lemma key_pointwise (c z : ℝ) (hz : 0 ≤ z) :
    2 * c * z ≤ c ^ 2 * (z / (1 + z)) + (z + z ^ 2) := by
  have h1 : 0 < 1 + z := by linarith
  have : c ^ 2 * (z / (1 + z)) + (z + z ^ 2) - 2 * c * z
      = z / (1 + z) * (c - (1 + z)) ^ 2 := by
    field_simp
    ring
  have h2 : 0 ≤ z / (1 + z) * (c - (1 + z)) ^ 2 :=
    mul_nonneg (div_nonneg hz h1.le) (sq_nonneg _)
  linarith

lemma integrable_div_one_add {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → ℝ}
    (hZm : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) :
    Integrable (fun ω => Z ω / (1 + Z ω)) P := by
  refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun ω => ?_)
  · exact (hZm.div (measurable_const.add hZm)).aestronglyMeasurable
  · have h1 : 0 < 1 + Z ω := by linarith [hZ0 ω]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hZ0 ω) h1.le), div_le_one h1]
    linarith

theorem witness_lower_bound {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZm : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hZi : Integrable Z P) (hZ2 : Integrable (fun ω => Z ω ^ 2) P) :
    (∫ ω, Z ω ∂P) ^ 2 / ((∫ ω, Z ω ∂P) + ∫ ω, Z ω ^ 2 ∂P)
      ≤ ∫ ω, Z ω / (1 + Z ω) ∂P := by
  set m := ∫ ω, Z ω ∂P with hm
  set b := (∫ ω, Z ω ∂P) + ∫ ω, Z ω ^ 2 ∂P with hb
  set a := ∫ ω, Z ω / (1 + Z ω) ∂P with ha
  have hA := integrable_div_one_add (P := P) hZm hZ0
  have hm0 : 0 ≤ m := integral_nonneg hZ0
  have hq0 : 0 ≤ ∫ ω, Z ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have ha0 : 0 ≤ a := integral_nonneg fun ω =>
    div_nonneg (hZ0 ω) (by linarith [hZ0 ω])
  -- integrated key inequality, for every real c
  have hkey : ∀ c : ℝ, 2 * c * m ≤ c ^ 2 * a + b := by
    intro c
    have hI1 : Integrable (fun ω => c ^ 2 * (Z ω / (1 + Z ω))) P := hA.const_mul _
    have hI2 : Integrable (fun ω => Z ω + Z ω ^ 2) P := hZi.add hZ2
    have hI : Integrable (fun ω => c ^ 2 * (Z ω / (1 + Z ω)) + (Z ω + Z ω ^ 2)) P :=
      hI1.add hI2
    have hL : Integrable (fun ω => 2 * c * Z ω) P := hZi.const_mul _
    have h := integral_mono (μ := P) hL hI (fun ω => key_pointwise c (Z ω) (hZ0 ω))
    have e : ∫ ω, (c ^ 2 * (Z ω / (1 + Z ω)) + (Z ω + Z ω ^ 2)) ∂P = c ^ 2 * a + b := by
      rw [integral_add hI1 hI2, integral_add hZi hZ2, integral_const_mul]
    have e2 : ∫ ω, 2 * c * Z ω ∂P = 2 * c * m := integral_const_mul _ _
    rw [e, e2] at h
    exact h
  rcases hm0.eq_or_lt with h0 | hpos
  · rw [← h0]; simpa using ha0
  · have hbpos : 0 < b := by rw [hb]; linarith
    rw [div_le_iff₀ hbpos]
    have h := hkey (b / m)
    have hmne : m ≠ 0 := hpos.ne'
    -- 2 b ≤ (b/m)^2 a + b  ⇒  b ≤ b^2 a / m^2  ⇒ m^2 ≤ a b
    have h' : b * m ^ 2 ≤ b ^ 2 * a := by
      have e1 : 2 * (b / m) * m = 2 * b := by field_simp
      have e2 : (b / m) ^ 2 * a = b ^ 2 * a / m ^ 2 := by rw [div_pow]; ring
      rw [e1, e2] at h
      have hm2 : 0 < m ^ 2 := by positivity
      have := (le_div_iff₀ hm2).mp (by linarith : b ≤ b ^ 2 * a / m ^ 2)
      linarith
    nlinarith [hbpos]


/-- Corollary (monotone form): if `0 < m ≤ E Z` and `E Z² ≤ K`, then `m²/(m+K) ≤ E[Z/(1+Z)]`. -/
theorem witness_lower_bound_of_bounds {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZm : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hZi : Integrable Z P) (hZ2 : Integrable (fun ω => Z ω ^ 2) P)
    {m K : ℝ} (hm : 0 < m) (hmZ : m ≤ ∫ ω, Z ω ∂P) (hK : ∫ ω, Z ω ^ 2 ∂P ≤ K) :
    m ^ 2 / (m + K) ≤ ∫ ω, Z ω / (1 + Z ω) ∂P := by
  have hmain := witness_lower_bound hZm hZ0 hZi hZ2
  set x := ∫ ω, Z ω ∂P
  set q := ∫ ω, Z ω ^ 2 ∂P
  have hq0 : 0 ≤ q := integral_nonneg fun ω => sq_nonneg _
  have hx : 0 < x := lt_of_lt_of_le hm hmZ
  have hK0 : 0 ≤ K := le_trans hq0 hK
  refine le_trans ?_ hmain
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg hm.le hx.le) (sub_nonneg.mpr hmZ),
    mul_nonneg hq0 (mul_nonneg (sub_nonneg.mpr hmZ) (by linarith : (0:ℝ) ≤ x + m)),
    mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hK)]



theorem witness_two_d0_sq_div_seven {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZm : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hZi : Integrable Z P) (hZ2 : Integrable (fun ω => Z ω ^ 2) P)
    {d₀ : ℝ} (hd₀ : 0 < d₀) (hlow : 2 * d₀ ≤ ∫ ω, Z ω ∂P) (hup : ∫ ω, Z ω ∂P ≤ 2)
    (hK : ∫ ω, Z ω ^ 2 ∂P ≤ 12) :
    2 * d₀ ^ 2 / 7 ≤ ∫ ω, Z ω / (1 + Z ω) ∂P := by
  have h := witness_lower_bound_of_bounds hZm hZ0 hZi hZ2 (by linarith) hlow hK
  refine le_trans ?_ h
  have hd1 : d₀ ≤ 1 := by linarith
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  nlinarith [sq_nonneg d₀, mul_nonneg (sq_nonneg d₀) (sub_nonneg.mpr hd1)]

/-! ## The planar test function -/

section Planar

variable {E : Type*} [NormedAddCommGroup E]

/-- The bounded witness `φ(y) = ‖y‖² / (1 + ‖y‖²)`. -/
noncomputable def phi (y : E) : ℝ := ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)

lemma phi_nonneg (y : E) : 0 ≤ phi y := by
  unfold phi; positivity

lemma phi_le_one (y : E) : phi y ≤ 1 := by
  unfold phi
  rw [div_le_one (by positivity)]
  linarith

@[simp] lemma phi_zero : phi (0 : E) = 0 := by simp [phi]

lemma continuous_phi : Continuous (phi : E → ℝ) := by
  unfold phi
  exact (continuous_norm.pow 2).div (continuous_const.add (continuous_norm.pow 2))
    (fun y => by positivity)

/-- `φ` as a bounded continuous function. -/
noncomputable def phiBCF : E →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨phi, continuous_phi⟩ 1 (fun x y => by
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    rw [abs_le]
    constructor <;> linarith [phi_nonneg x, phi_le_one x, phi_nonneg y, phi_le_one y])

@[simp] lemma phiBCF_apply (y : E) : phiBCF y = phi y := rfl

lemma phi_smul_inv_sqrt [NormedSpace ℝ E] (t : ℝ) (ht : 0 < t) (x : E) :
    phi ((Real.sqrt t)⁻¹ • x) = (‖x‖ ^ 2 / t) / (1 + ‖x‖ ^ 2 / t) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h : ‖(Real.sqrt t)⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), mul_pow, inv_pow,
      Real.sq_sqrt ht.le]
    ring
  simp only [phi, h]

/-- Collapse direction: if the rescaled displacement converges to `0` in law
(tested against all bounded continuous functions), then `E φ(X_T/√T) → 0`. -/
theorem tendsto_phi_of_collapse [NormedSpace ℝ E] {P : Measure Ω} {X : ℝ → Ω → E}
    (hcol : ∀ f : E →ᵇ ℝ,
      Tendsto (fun T => ∫ ω, f ((Real.sqrt T)⁻¹ • X T ω) ∂P) atTop (𝓝 (f 0))) :
    Tendsto (fun T => ∫ ω, phi ((Real.sqrt T)⁻¹ • X T ω) ∂P) atTop (𝓝 0) := by
  simpa using hcol phiBCF

variable [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Planar form: for `t > 0` and `Z = ‖X‖²/t`,
`E φ(X/√t) ≥ (E Z)² / (E Z + E Z²)`. -/
theorem witness_planar {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E}
    (hX : Measurable X) {t : ℝ} (ht : 0 < t)
    (hZi : Integrable (fun ω => ‖X ω‖ ^ 2 / t) P)
    (hZ2 : Integrable (fun ω => (‖X ω‖ ^ 2 / t) ^ 2) P) :
    (∫ ω, ‖X ω‖ ^ 2 / t ∂P) ^ 2 / ((∫ ω, ‖X ω‖ ^ 2 / t ∂P) + ∫ ω, (‖X ω‖ ^ 2 / t) ^ 2 ∂P)
      ≤ ∫ ω, phi ((Real.sqrt t)⁻¹ • X ω) ∂P := by
  have hZm : Measurable fun ω => ‖X ω‖ ^ 2 / t := (hX.norm.pow_const 2).div_const t
  have hZ0 : ∀ ω, 0 ≤ ‖X ω‖ ^ 2 / t := fun ω => by positivity
  have h := witness_lower_bound hZm hZ0 hZi hZ2
  have e : (fun ω => phi ((Real.sqrt t)⁻¹ • X ω))
      = fun ω => (‖X ω‖ ^ 2 / t) / (1 + ‖X ω‖ ^ 2 / t) := by
    funext ω; exact phi_smul_inv_sqrt t ht (X ω)
  rw [e]; exact h

end Planar

/-- The planar form for `X : Ω → ℂ`. -/
theorem witness_planar_complex {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℂ}
    (hX : Measurable X) {t : ℝ} (ht : 0 < t)
    (hZi : Integrable (fun ω => ‖X ω‖ ^ 2 / t) P)
    (hZ2 : Integrable (fun ω => (‖X ω‖ ^ 2 / t) ^ 2) P) :
    (∫ ω, ‖X ω‖ ^ 2 / t ∂P) ^ 2 / ((∫ ω, ‖X ω‖ ^ 2 / t ∂P) + ∫ ω, (‖X ω‖ ^ 2 / t) ^ 2 ∂P)
      ≤ ∫ ω, phi ((Real.sqrt t)⁻¹ • X ω) ∂P :=
  witness_planar hX ht hZi hZ2

end GinibreWitness
