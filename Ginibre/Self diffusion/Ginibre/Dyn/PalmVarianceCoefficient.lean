import Ginibre.Dyn.RelativeForm
import Ginibre.Dirichlet.BoundedResolventSpectrum

/-! # The variance coefficient of the ordinary Palm form

The force pairing extends to the closed range of the square root. The
resulting Riesz vector gives the cell infimum and its scalar spectral measure.
-/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Ginibre.Dyn.PalmVarianceCoefficient

open GinibrePalm (palmLaw)
open Ginibre.Static
open Ginibre.Dyn.RelativeForm
open Ginibre.Dirichlet.BoundedResolventSpectrum

/-- The square root of the pinned ordinary form. -/
abbrev K : V →ₗ.[ℝ] V := halfOperator relativeForm

/-- The square-root value on a form-domain element. -/
def squareRootValue : RelDom →L[ℝ] V :=
  (complementRoot relativeForm).comp (transfer relativeForm).toContinuousLinearMap

theorem squareRootValue_mem_graph (u : RelDom) :
    (relativeForm.incl u, squareRootValue u) ∈ K.graph := by
  apply (mem_halfOperator_graph_iff relativeForm _ _).mpr
  rw [incl_eq_root_transfer relativeForm u]
  exact DFunLike.congr_fun (root_commute relativeForm).eq.symm (transfer relativeForm u)

theorem halfGraph_relativeForm : HalfGraph relativeForm K := halfGraph relativeForm

theorem squareRootValue_inner (u v : RelDom) :
    relativeForm.energy u v = inner ℝ (squareRootValue u) (squareRootValue v) := by
  obtain ⟨hd, _, he⟩ := halfGraph_relativeForm.1
  have h (w : RelDom) : K ⟨relativeForm.incl w, hd w⟩ = squareRootValue w :=
    K.mem_graph_snd_inj (K.mem_graph ⟨relativeForm.incl w, hd w⟩)
      (squareRootValue_mem_graph w) rfl
  simpa only [h] using he u v

theorem squareRootValue_norm_sq (u : RelDom) :
    ‖squareRootValue u‖ ^ 2 = relativeForm.energy u u := by
  rw [squareRootValue_inner, real_inner_self_eq_norm_sq]

/-- The Hilbert subspace carrying the energy pairing. -/
def squareRootRange : Submodule ℝ V := squareRootValue.range.topologicalClosure

instance squareRootRange_complete : CompleteSpace squareRootRange :=
  squareRootValue.range.isClosed_topologicalClosure.completeSpace_coe

private def rangeValue : RelDom →ₗ[ℝ] squareRootRange :=
  squareRootValue.toLinearMap.codRestrict squareRootRange
    (fun u => squareRootValue.range.le_topologicalClosure (LinearMap.mem_range_self _ u))

private theorem rangeValue_dense : DenseRange rangeValue := by
  intro w
  rw [closure_subtype]
  have he : ((↑) : squareRootRange → V) '' Set.range rangeValue = Set.range squareRootValue := by
    rw [← Set.range_comp]
    rfl
  rw [he]
  exact w.property

private def pairing (e : ℂ) : RelDom →ₗ[ℝ] ℝ :=
  ((innerSL ℝ (forceLp e)).comp relativeForm.incl).toLinearMap

private theorem pairing_bound (e : ℂ) (u : RelDom) :
    ‖pairing e u‖ ≤ ‖e‖ * ‖rangeValue u‖ := by
  have h := force_pairing_sq_le e u
  rw [← squareRootValue_norm_sq] at h
  have hnonneg : 0 ≤ ‖e‖ * ‖squareRootValue u‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  change |inner ℝ (forceLp e) (relativeForm.incl u)| ≤ ‖e‖ * ‖squareRootValue u‖
  apply (sq_le_sq₀ (abs_nonneg _) hnonneg).mp
  rw [sq_abs, mul_pow]
  nlinarith [mul_nonneg (sq_nonneg ‖e‖) (sq_nonneg ‖squareRootValue u‖)]

private def pairingOnRange (e : ℂ) : squareRootRange →L[ℝ] ℝ :=
  (pairing e).extendOfNorm rangeValue

private theorem pairingOnRange_eq (e : ℂ) (u : RelDom) :
    pairingOnRange e (rangeValue u) = inner ℝ (forceLp e) (relativeForm.incl u) :=
  LinearMap.extendOfNorm_eq rangeValue_dense ⟨‖e‖, pairing_bound e⟩ u

private def zetaInRange (e : ℂ) : squareRootRange :=
  (InnerProductSpace.toDual ℝ squareRootRange).symm (pairingOnRange e)

private theorem zetaInRange_pairing (e : ℂ) (u : RelDom) :
    inner ℝ (zetaInRange e) (rangeValue u) = inner ℝ (forceLp e) (relativeForm.incl u) :=
  InnerProductSpace.toDual_symm_apply.trans (pairingOnRange_eq e u)

private theorem range_ext {x y : squareRootRange}
    (h : ∀ u : RelDom, inner ℝ x (rangeValue u) = inner ℝ y (rangeValue u)) : x = y := by
  apply ext_inner_right ℝ
  exact fun w => rangeValue_dense.induction_on w
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) h

private theorem zetaInRange_add (e f : ℂ) : zetaInRange (e + f) = zetaInRange e + zetaInRange f := by
  apply range_ext
  intro u
  rw [inner_add_left, zetaInRange_pairing, zetaInRange_pairing, zetaInRange_pairing,
    force_pairing, force_pairing, force_pairing]
  change (1/2 : ℝ) * inner ℝ (Lp.constₗ 2 palmLaw ℝ (e+f)) (commonDer u) = _
  rw [map_add, inner_add_left]
  simp only [Lp.constₗ_apply]
  ring

private theorem zetaInRange_smul (c : ℝ) (e : ℂ) : zetaInRange (c • e) = c • zetaInRange e := by
  apply range_ext
  intro u
  rw [real_inner_smul_left (zetaInRange e) (rangeValue u) c, zetaInRange_pairing,
    zetaInRange_pairing, force_pairing, force_pairing]
  change (1/2 : ℝ) * inner ℝ (Lp.constₗ 2 palmLaw ℝ (c • e)) (commonDer u) = _
  rw [map_smul, real_inner_smul_left]
  simp only [Lp.constₗ_apply]
  ring

/-- The linear force representer, lying in the closed square-root range. -/
def zeta : ℂ →ₗ[ℝ] V where
  toFun e := (zetaInRange e : V)
  map_add' e f := congrArg Subtype.val (zetaInRange_add e f)
  map_smul' c e := congrArg Subtype.val (zetaInRange_smul c e)

theorem zeta_mem_closure (e : ℂ) : zeta e ∈ closure (Set.range squareRootValue) :=
  (zetaInRange e).property

theorem zeta_pairing (e : ℂ) (u : RelDom) :
    inner ℝ (zeta e) (squareRootValue u) = inner ℝ (forceLp e) (relativeForm.incl u) :=
  zetaInRange_pairing e u

theorem zeta_mem_graph (e : ℂ) : (zeta e, forceLp e) ∈ K.graph := by
  apply (LinearPMap.mem_graph_iff K).mpr
  apply (halfGraph_relativeForm.2.2 (zeta e) (forceLp e)).mp
  intro w
  obtain ⟨_, hdom, _⟩ := halfGraph_relativeForm.1
  obtain ⟨u, hu⟩ : (w : V) ∈ Set.range relativeForm.incl := hdom ▸ w.property
  have hw : K w = squareRootValue u :=
    K.mem_graph_snd_inj (K.mem_graph w) (squareRootValue_mem_graph u) hu.symm
  rw [hw, ← hu, zeta_pairing]

theorem zeta_orthogonal (e : ℂ) (w : K.domain) (hw : K w = 0) :
    inner ℝ (zeta e) (w : V) = 0 := by
  have hp := (halfGraph_relativeForm.2.2 (w : V) 0).mpr ⟨w, rfl, hw⟩
  have he (u : RelDom) : inner ℝ (squareRootValue u) (w : V) = 0 := by
    obtain ⟨v, hv, hv'⟩ := (LinearPMap.mem_graph_iff K).mp (squareRootValue_mem_graph u)
    have h := hp v
    rw [inner_zero_left] at h
    change K v = squareRootValue u at hv'
    rw [← hv', real_inner_comm]
    exact h
  have hclosed : IsClosed {x : V | inner ℝ x (w : V) = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  exact (closure_minimal (Set.range_subset_iff.mpr he) hclosed) (zeta_mem_closure e)

theorem zeta_force (e : ℂ) :
    ∃ h : zeta e ∈ K.domain,
      K ⟨zeta e, h⟩ = forceLp e ∧
      ∀ w : K.domain, K w = 0 → inner ℝ (zeta e) (w : V) = 0 := by
  obtain ⟨w, hw, hb⟩ := (LinearPMap.mem_graph_iff K).mp (zeta_mem_graph e)
  have hw' : (w : V) = zeta e := hw
  have hz : zeta e ∈ K.domain := hw' ▸ w.property
  refine ⟨hz, ?_, zeta_orthogonal e⟩
  have he : (⟨zeta e, hz⟩ : K.domain) = w := Subtype.ext hw'.symm
  rw [he]
  exact hb

theorem zeta_unique (e : ℂ) (x : V) (hx : (x, forceLp e) ∈ K.graph)
    (ho : ∀ w : K.domain, K w = 0 → inner ℝ x (w : V) = 0) :
    x = zeta e := by
  have hd := K.graph.sub_mem hx (zeta_mem_graph e)
  change (x - zeta e, forceLp e - forceLp e) ∈ K.graph at hd
  rw [sub_self] at hd
  obtain ⟨w, hw, hw'⟩ := (LinearPMap.mem_graph_iff K).mp hd
  change (w : V) = x - zeta e at hw
  change K w = 0 at hw'
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change inner ℝ (x - zeta e) (x - zeta e) = 0
  rw [inner_sub_left, ← hw, ho w hw', zeta_orthogonal e w hw', sub_zero]

/-- The ordinary directional coefficient used in the variance contract. -/
def dDir (e : ℂ) : ℝ := (DS0.q e).toReal

theorem cellAction_square_completion (e : ℂ) (u : RelDom) :
    cellAction e u =
      ‖e‖ ^ 2 - 2 * ‖zeta e‖ ^ 2 + 2 * ‖squareRootValue u - zeta e‖ ^ 2 := by
  rw [cellAction_eq_energy, ← zeta_pairing, ← squareRootValue_norm_sq, norm_sub_sq_real,
    real_inner_comm (squareRootValue u) (zeta e)]
  ring

theorem dDir_eq_iInf (e : ℂ) : dDir e = ⨅ u : RelDom, cellAction e u :=
  q_toReal_eq_iInf_cellAction e

theorem dDir_eq_norm_sub (e : ℂ) : dDir e = ‖e‖ ^ 2 - 2 * ‖zeta e‖ ^ 2 := by
  let c := ‖e‖ ^ 2 - 2 * ‖zeta e‖ ^ 2
  have hb : BddBelow (Set.range (cellAction e)) :=
    ⟨0, by rintro _ ⟨u, rfl⟩; unfold cellAction; positivity⟩
  rw [dDir_eq_iInf]
  apply le_antisymm
  · have hr : Set.range squareRootValue ⊆
        {v : V | (⨅ u : RelDom, cellAction e u) ≤ c + 2 * ‖v - zeta e‖ ^ 2} := by
      rintro _ ⟨u, rfl⟩
      change (⨅ u : RelDom, cellAction e u) ≤ _
      rw [← cellAction_square_completion]
      exact ciInf_le hb u
    have hc : IsClosed {v : V | (⨅ u : RelDom, cellAction e u) ≤ c + 2 * ‖v - zeta e‖ ^ 2} :=
      isClosed_le continuous_const (by fun_prop)
    have h := (closure_minimal hr hc) (zeta_mem_closure e)
    change (⨅ u : RelDom, cellAction e u) ≤ c + 2 * ‖zeta e - zeta e‖ ^ 2 at h
    simpa using h
  · apply le_ciInf
    intro u
    rw [cellAction_square_completion]
    linarith [sq_nonneg ‖squareRootValue u - zeta e‖]

theorem dDir_unit (e : ℂ) (he : ‖e‖ = 1) : dDir e = 1 - 2 * ‖zeta e‖ ^ 2 := by
  rw [dDir_eq_norm_sub, he, one_pow]

theorem dDir_eq_dCoef_mul (e : ℂ) : dDir e = DS0.dCoef * ‖e‖ ^ 2 := by
  unfold dDir
  rw [DS0.q_eq_ofReal, ENNReal.toReal_ofReal (mul_nonneg DS0.dCoef_nonneg (sq_nonneg _))]

theorem dDir_eq_dCoef (e : ℂ) (he : ‖e‖ = 1) : dDir e = DS0.dCoef := by
  rw [dDir_eq_dCoef_mul, he, one_pow, mul_one]

theorem dDir_bounds (e : ℂ) : 0 ≤ dDir e ∧ dDir e ≤ ‖e‖ ^ 2 :=
  ⟨ENNReal.toReal_nonneg, by rw [dDir_eq_norm_sub]; linarith [sq_nonneg ‖zeta e‖]⟩

theorem zeta_norm_sq_le (e : ℂ) : ‖zeta e‖ ^ 2 ≤ ‖e‖ ^ 2 / 2 := by
  have h := (dDir_bounds e).1
  rw [dDir_eq_norm_sub] at h
  linarith

/-- The real coordinate basis used for the variance matrix. -/
def basisDir (j : Fin 2) : ℂ := if j = 0 then 1 else Complex.I

/-- The unit matrix minus twice the Gram matrix of the two representers. -/
def varianceMat (f : ℂ →ₗ[ℝ] V) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ) -
    Matrix.of (fun i j => 2 * inner ℝ (f (basisDir i)) (f (basisDir j)))

def gram : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j => inner ℝ (zeta (basisDir i)) (zeta (basisDir j)))

def M_var : Matrix (Fin 2) (Fin 2) ℝ := varianceMat zeta

theorem M_var_eq_one_sub : M_var = 1 - (2 : ℝ) • gram := by
  ext i j
  rfl

private theorem zeta_re_im (e : ℂ) :
    zeta e = e.re • zeta 1 + e.im • zeta Complex.I := by
  have h : e = e.re • (1 : ℂ) + e.im • Complex.I := by
    apply Complex.ext <;> simp
  calc
    _ = zeta (e.re • (1 : ℂ) + e.im • Complex.I) := congrArg zeta h
    _ = _ := by rw [map_add, map_smul, map_smul]

private theorem quad_expand (M : Matrix (Fin 2) (Fin 2) ℝ) (e : ℂ) :
    DS0.quad M e = e.re * (M 0 0 * e.re + M 0 1 * e.im) +
      e.im * (M 1 0 * e.re + M 1 1 * e.im) := by
  simp [DS0.quad, DS0.vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem quad_M_var (e : ℂ) : DS0.quad M_var e = dDir e := by
  rw [quad_expand, dDir_eq_norm_sub, Complex.sq_norm, Complex.normSq_apply,
    ← real_inner_self_eq_norm_sq, zeta_re_im]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp [M_var, varianceMat, basisDir]
  ring

theorem dDir_eq_quad (e : ℂ) : dDir e = DS0.quad (varianceMat zeta) e := (quad_M_var e).symm

theorem quad_M_var_bounds (e : ℂ) : 0 ≤ DS0.quad M_var e ∧ DS0.quad M_var e ≤ ‖e‖ ^ 2 := by
  rw [quad_M_var]
  exact dDir_bounds e

/-- The ordinary variance matrix equals the static cell matrix. -/
theorem M_var_eq_Sigma : M_var = DS0.Sigma := by
  have h (e : ℂ) : DS0.quad M_var e = DS0.quad DS0.Sigma e :=
    (quad_M_var e).trans (DS0.quad_Sigma_eq_toReal e).symm
  have h00 : M_var 0 0 = DS0.Sigma 0 0 := by simpa [quad_expand] using h 1
  have h11 : M_var 1 1 = DS0.Sigma 1 1 := by simpa [quad_expand] using h Complex.I
  have hm : M_var 1 0 = M_var 0 1 := by
    simp [M_var, varianceMat, basisDir, real_inner_comm]
  have hs : DS0.Sigma 1 0 = DS0.Sigma 0 1 := by
    simp [DS0.Sigma]
  have hsum := h (1 + Complex.I)
  simp only [quad_expand, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, zero_add, add_zero, mul_one, one_mul] at hsum
  have h01 : M_var 0 1 = DS0.Sigma 0 1 := by linarith
  have h10 : M_var 1 0 = DS0.Sigma 1 0 := hm.trans (h01.trans hs.symm)
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact h00 | exact h01 | exact h10 | exact h11

/-- The rate measure of the Riesz representer. -/
def sigma (e : ℂ) : Measure ℝ := spectralMeasure relativeForm (zeta e)

/-- The rate measure of the directional force. -/
def forceSigma (e : ℂ) : Measure ℝ := spectralMeasure relativeForm (forceLp e)

instance sigma_finite (e : ℂ) : IsFiniteMeasure (sigma e) :=
  spectralMeasure_finite relativeForm _

instance forceSigma_finite (e : ℂ) : IsFiniteMeasure (forceSigma e) :=
  spectralMeasure_finite relativeForm _

theorem sigma_nonpositive_null (e : ℂ) : sigma e (Iic 0) = 0 :=
  spectralMeasure_nonpositive_null_of_orthogonal relativeForm (zeta e) (zeta_orthogonal e)

theorem sigma_mass (e : ℂ) : sigma e univ = ENNReal.ofReal (‖zeta e‖ ^ 2) :=
  spectralMeasure_mass relativeForm _

theorem zeta_semigroup_eq_integral (e : ℂ) (t : ℝ≥0) :
    inner ℝ (zeta e) (relativeForm.semigroup t (zeta e)) =
      ∫ s, Real.exp (-(t : ℝ) * s) ∂sigma e :=
  inner_semigroup_eq_integral relativeForm (zeta e) t

theorem force_compact_spectral_weights (e : ℂ) :
    (scalarMeasure relativeForm (forceLp e)).withDensity
        (fun r => ENNReal.ofReal (r : ℝ)) =
      (scalarMeasure relativeForm (zeta e)).withDensity
        (fun r => ENNReal.ofReal (1 - (r : ℝ))) :=
  scalarMeasure_halfGraph_weights relativeForm (zeta_mem_graph e)

theorem forceSigma_eq_weighted (e : ℂ) :
    forceSigma e = (sigma e).withDensity ENNReal.ofReal :=
  spectralMeasure_halfGraph_weights relativeForm (zeta_mem_graph e)

theorem forceSigma_nonpositive_null (e : ℂ) : forceSigma e (Iic 0) = 0 := by
  rw [forceSigma_eq_weighted]
  exact withDensity_absolutelyContinuous _ _ (sigma_nonpositive_null e)

private theorem ae_sigma_pos (e : ℂ) : ∀ᵐ s ∂sigma e, 0 < s := by
  apply (ae_iff (p := fun s : ℝ => 0 < s)).mpr
  simp only [not_lt]
  exact sigma_nonpositive_null e

private theorem forceSigma_eq_weighted_nnreal (e : ℂ) :
    forceSigma e = (sigma e).withDensity (fun s : ℝ => (s.toNNReal : ℝ≥0∞)) := by
  rw [forceSigma_eq_weighted]
  rfl

/-- Converting integrals against the force spectral measure to rate-weighted integrals. -/
theorem integral_forceSigma (e : ℂ) (f : ℝ → ℝ) :
    ∫ s, f s ∂forceSigma e = ∫ s, s * f s ∂sigma e := by
  rw [forceSigma_eq_weighted_nnreal, integral_withDensity_eq_integral_smul
    continuous_real_toNNReal.measurable]
  apply integral_congr_ae
  filter_upwards [ae_sigma_pos e] with s hs
  change ((s.toNNReal : ℝ) * f s) = s * f s
  rw [Real.coe_toNNReal _ hs.le]

theorem force_semigroup_eq_weighted_integral (e : ℂ) (t : ℝ≥0) :
    inner ℝ (forceLp e) (relativeForm.semigroup t (forceLp e)) =
      ∫ s, s * Real.exp (-(t : ℝ) * s) ∂sigma e := by
  rw [inner_semigroup_eq_integral]
  exact integral_forceSigma e _

/-- The first rate moment is the square norm of the directional force. -/
theorem sigma_firstMoment (e : ℂ) :
    Integrable id (sigma e) ∧ (∫ s, s ∂sigma e) = ‖e‖ ^ 2 / 2 := by
  obtain ⟨hz, _, _⟩ := zeta_force e
  obtain ⟨_, hdom, _⟩ := halfGraph_relativeForm.1
  obtain ⟨u, hu⟩ : zeta e ∈ Set.range relativeForm.incl := hdom ▸ hz
  have hi := (energy_eq_spectral_integral relativeForm u).1
  rw [hu] at hi
  have hf := force_semigroup_eq_weighted_integral e 0
  rw [Dirichlet.ClosedForm.semigroup_zero, one_apply_eq_self, real_inner_self_eq_norm_sq] at hf
  simp only [NNReal.coe_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] at hf
  exact ⟨hi, hf.symm.trans (Force2.bDir_norm_sq e)⟩

theorem forceSigma_inverse_integrable (e : ℂ) :
    Integrable (fun s : ℝ => s⁻¹) (forceSigma e) := by
  rw [forceSigma_eq_weighted_nnreal,
    integrable_withDensity_iff_integrable_smul continuous_real_toNNReal.measurable]
  apply (integrable_const (1 : ℝ)).congr
  filter_upwards [ae_sigma_pos e] with s hs
  change 1 = (s.toNNReal : ℝ) * s⁻¹
  rw [Real.coe_toNNReal _ hs.le, mul_inv_cancel₀ hs.ne']

theorem forceSigma_inverse_integral (e : ℂ) :
    ∫ s, s⁻¹ ∂forceSigma e = ‖zeta e‖ ^ 2 := by
  rw [integral_forceSigma]
  have hp : (fun s : ℝ => s * s⁻¹) =ᵐ[sigma e] (fun _ => (1 : ℝ)) := by
    filter_upwards [ae_sigma_pos e] with s hs
    exact mul_inv_cancel₀ hs.ne'
  rw [integral_congr_ae hp, integral_const, smul_eq_mul, mul_one,
    measureReal_def, sigma_mass, ENNReal.toReal_ofReal (sq_nonneg _)]

theorem dDir_eq_inverse_spectral (e : ℂ) :
    dDir e = ‖e‖ ^ 2 - 2 * ∫ s, s⁻¹ ∂forceSigma e := by
  rw [forceSigma_inverse_integral, dDir_eq_norm_sub]

/-- The static analytic data of the E4 endpoint on its pinned form. -/
theorem ordinary_variance_data :
    HalfGraph relativeForm K ∧
    (∀ e : ℂ, ∃ h : zeta e ∈ K.domain,
      K ⟨zeta e, h⟩ = (Force2.bDir_memLp e).toLp (Force2.bDir e) ∧
      ∀ w : K.domain, K w = 0 → inner ℝ (zeta e) (w : V) = 0) ∧
    (∀ e : ℂ, IsFiniteMeasure (sigma e) ∧ sigma e (Iic 0) = 0 ∧
      sigma e univ = ENNReal.ofReal (‖zeta e‖ ^ 2) ∧
      ∀ t : ℝ≥0, inner ℝ (zeta e) (relativeForm.semigroup t (zeta e)) =
        ∫ s, Real.exp (-(t : ℝ) * s) ∂sigma e) ∧
    (∀ e : ℂ, dDir e = DS0.quad (varianceMat zeta) e) ∧
    (∀ e : ℂ, ‖e‖ = 1 → dDir e = 1 - 2 * ‖zeta e‖ ^ 2) ∧
    varianceMat zeta = DS0.Sigma :=
  ⟨halfGraph_relativeForm, zeta_force,
    fun e => ⟨inferInstance, sigma_nonpositive_null e, sigma_mass e,
      zeta_semigroup_eq_integral e⟩, dDir_eq_quad, dDir_unit, M_var_eq_Sigma⟩

end Ginibre.Dyn.PalmVarianceCoefficient
