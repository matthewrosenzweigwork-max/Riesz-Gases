import Ginibre.Fluct.PalmGap
import Ginibre.Fluct.PalmHarmonicApprox
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! Gaussian and finite-sector reductions of the Palm gap. -/

namespace Ginibre.Fluct.Palm

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology RealInnerProductSpace Gradient
open Ginibre.Finite (phi)
open Ginibre.Finite.Gaudin (cphi phi_eq)
open Ginibre.Dyn.FiniteOrbit (shiftedFiniteLaw shiftedFiniteLaw_apply orbitalMatrix)

noncomputable section

/-! ## The differentiated ground determinant -/

/-- The one-coordinate Wirtinger derivative, using the real Fréchet derivative. -/
def palmDbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) / 2

theorem palmDbar_eq_zero_of_holomorphic {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : palmDbar f z = 0 := by
  unfold palmDbar
  rw [hf.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  have h : fderiv ℂ f z Complex.I = Complex.I * fderiv ℂ f z 1 := by
    simpa only [smul_eq_mul, mul_one] using (fderiv ℂ f z).map_smul Complex.I (1 : ℂ)
  rw [h, ← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, zero_div]

private theorem palmDbar_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    palmDbar (fun w => f w * g w) z = palmDbar f z * g z + f z * palmDbar g z := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (fun w => f w * g w) z =
    f z • fderiv ℝ g z + g z • fderiv ℝ f z at h
  unfold palmDbar
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem palmDbar_real_norm_sq {f : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    ‖palmDbar (fun w => (f w : ℂ)) z‖ ^ 2 = (1 / 4 : ℝ) * ‖gradient f z‖ ^ 2 := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  change fderiv ℝ (fun w => (f w : ℂ)) z = Complex.ofRealCLM.comp (fderiv ℝ f z) at h
  unfold palmDbar
  rw [h]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  have hd (u : ℂ) : fderiv ℝ f z u = inner ℝ (gradient f z) u :=
    (congrArg (fun A : ℂ →L[ℝ] ℝ => A u) toDual_gradient).symm
  rw [hd 1, hd Complex.I]
  have hre : inner ℝ (gradient f z) (1 : ℂ) = (gradient f z).re := by
    rw [real_inner_comm (1 : ℂ)]
    simp only [Complex.inner, map_one, mul_one]
  have him : inner ℝ (gradient f z) Complex.I = (gradient f z).im := by
    rw [real_inner_comm Complex.I]
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_neg, mul_one, zero_sub, neg_neg]
  rw [hre, him]
  have he : ((gradient f z).re : ℂ) + Complex.I * ((gradient f z).im : ℂ) = gradient f z := by
    rw [mul_comm Complex.I]
    exact Complex.re_add_im _
  rw [he, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_pow]
  ring

/-- The product rule with a holomorphic factor gives the factor 1/4 in
the squared norm of the differentiated wave. -/
theorem palmDbar_real_mul_holomorphic_norm_sq {f : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℂ g z) :
    ‖palmDbar (fun w => (f w : ℂ) * g w) z‖ ^ 2 =
      (1 / 4 : ℝ) * ‖gradient f z‖ ^ 2 * ‖g z‖ ^ 2 := by
  have hF : DifferentiableAt ℝ (fun w => (f w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hf
  rw [palmDbar_mul hF (hg.restrictScalars ℝ), palmDbar_eq_zero_of_holomorphic hg,
    mul_zero, add_zero, norm_mul, mul_pow, palmDbar_real_norm_sq hf]

/-- The normalized holomorphic determinant with occupied orbitals 1 through N.
The Gaussian weight is taken with respect to area; the factors of π are in cphi. -/
def palmHolomorphicGround (N : ℕ) (x : Fin N → ℂ) : ℂ :=
  (Matrix.of (fun i j : Fin N =>
    (cphi (1 + j.val) : ℂ) * (x i) ^ (1 + j.val))).det /
    (Real.sqrt (N.factorial : ℝ) : ℂ)

/-- The unnormalized product Gaussian reference measure for the area-normalized
holomorphic determinant. -/
def palmGaussianReference (N : ℕ) : Measure (Fin N → ℂ) :=
  volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-∑ i, ‖x i‖ ^ 2)))

private theorem cont_palmHolomorphicGround (N : ℕ) : Continuous (palmHolomorphicGround N) := by
  unfold palmHolomorphicGround
  apply Continuous.div_const
  apply Continuous.matrix_det
  exact continuous_matrix fun i j => continuous_const.mul ((continuous_apply i).pow _)

theorem palmHolomorphicGround_differentiable (N : ℕ) :
    Differentiable ℂ (palmHolomorphicGround N) := by
  unfold palmHolomorphicGround
  rw [show (fun x : Fin N → ℂ => (Matrix.of (fun i j : Fin N =>
    (cphi (1 + j.val) : ℂ) * x i ^ (1 + j.val))).det /
      ↑(Real.sqrt (N.factorial : ℝ))) = (fun x => (∑ σ : Equiv.Perm (Fin N),
        (↑(Equiv.Perm.sign σ) : ℂ) * ∏ i : Fin N,
          (cphi (1 + i.val) : ℂ) * x (σ i) ^ (1 + i.val)) /
          ↑(Real.sqrt (N.factorial : ℝ))) from by
    funext x
    rw [Matrix.det_apply]
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]]
  fun_prop

private theorem det_area_eq_gaussian_mul (N : ℕ) (x : Fin N → ℂ) :
    (orbitalMatrix 1 N x).det =
      (∏ i, (Real.exp (-‖x i‖ ^ 2 / 2) : ℂ)) *
        (Matrix.of fun i j : Fin N => (cphi (1 + j.val) : ℂ) * x i ^ (1 + j.val)).det := by
  let v : Fin N → ℂ := fun i => (Real.exp (-‖x i‖ ^ 2 / 2) : ℂ)
  let A : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j =>
    (cphi (1 + j.val) : ℂ) * x i ^ (1 + j.val)
  have h : orbitalMatrix 1 N x = Matrix.of (fun i j => v i * A i j) := by
    ext i j
    simp only [orbitalMatrix, Matrix.of_apply, v, A, phi_eq, Complex.ofReal_mul]
    ring
  rw [h]
  exact Matrix.det_mul_column v A

private theorem det_area_norm_sq_eq (N : ℕ) (x : Fin N → ℂ) :
    ‖(orbitalMatrix 1 N x).det‖ ^ 2 =
      (N.factorial : ℝ) * (Real.exp (-∑ i, ‖x i‖ ^ 2) * ‖palmHolomorphicGround N x‖ ^ 2) := by
  have hprod : ‖∏ i, (Real.exp (-‖x i‖ ^ 2 / 2) : ℂ)‖ ^ 2 =
      Real.exp (-∑ i, ‖x i‖ ^ 2) := by
    rw [norm_prod]
    simp_rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [← Finset.prod_pow]
    simp_rw [← Real.exp_nat_mul]
    rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have hN : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  unfold palmHolomorphicGround
  rw [det_area_eq_gaussian_mul, norm_mul, mul_pow, hprod, norm_div,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hN.le]
  field_simp

/-- The Gaussian change of reference measure gives exactly the pinned finite Palm law. -/
theorem shiftedFiniteLaw_eq_gaussianGround (N : ℕ) :
    shiftedFiniteLaw 1 N =
    (palmGaussianReference N).withDensity (fun x => ENNReal.ofReal (‖palmHolomorphicGround N x‖ ^ 2)) := by
  unfold palmGaussianReference
  have hm : Measurable (fun x : Fin N → ℂ => ENNReal.ofReal (Real.exp (-∑ i, ‖x i‖ ^ 2))) := by
    apply Measurable.ennreal_ofReal
    fun_prop
  have hg : Measurable (fun x => ENNReal.ofReal (‖palmHolomorphicGround N x‖ ^ 2)) :=
    ((cont_palmHolomorphicGround N).norm.pow 2).measurable.ennreal_ofReal
  rw [← withDensity_mul _ hm hg]
  ext A hA
  rw [shiftedFiniteLaw_apply _ _ hA, withDensity_apply _ hA]
  have hN : (N.factorial : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos N).ne'
  have he (x : Fin N → ℂ) : ENNReal.ofReal (‖(orbitalMatrix 1 N x).det‖ ^ 2) =
      (N.factorial : ℝ≥0∞) *
        (ENNReal.ofReal (Real.exp (-∑ i, ‖x i‖ ^ 2)) *
          ENNReal.ofReal (‖palmHolomorphicGround N x‖ ^ 2)) := by
    rw [det_area_norm_sq_eq, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  simp_rw [he]
  have hmg : Measurable (fun x => ENNReal.ofReal (Real.exp (-∑ i, ‖x i‖ ^ 2)) *
      ENNReal.ofReal (‖palmHolomorphicGround N x‖ ^ 2)) := hm.mul hg
  rw [lintegral_const_mul _ hmg, ← mul_assoc, ENNReal.inv_mul_cancel hN (by simp), one_mul]
  rfl

/-- The exact equality in graduate equation (4.7) in labelled coordinates.
The constant c can in particular be the finite Palm mean of f. -/
theorem palmDbar_ground_slot_energy {N : ℕ} (f : (Fin N → ℂ) → ℝ)
    (hf : Differentiable ℝ f) (c : ℝ) (i : Fin N) :
    (∫ x, ‖palmDbar (fun z =>
      ((f (Function.update x i z) - c : ℝ) : ℂ) *
        palmHolomorphicGround N (Function.update x i z)) (x i)‖ ^ 2
      ∂palmGaussianReference N) =
    (1/4 : ℝ) * ∫ x, ‖gradient (fun z => f (Function.update x i z)) (x i)‖ ^ 2
      ∂shiftedFiniteLaw 1 N := by
  classical
  have he (x : Fin N → ℂ) :
      ‖palmDbar (fun z => ((f (Function.update x i z) - c : ℝ) : ℂ) *
        palmHolomorphicGround N (Function.update x i z)) (x i)‖ ^ 2 =
      (1/4 : ℝ) * ‖gradient (fun z => f (Function.update x i z)) (x i)‖ ^ 2 *
        ‖palmHolomorphicGround N x‖ ^ 2 := by
    have hr : Differentiable ℝ (fun z : ℂ => Function.update x i z) := by
      apply differentiable_pi.mpr
      intro j
      by_cases h : j = i <;> simp [Function.update, h]
    have hC : Differentiable ℂ (fun z : ℂ => Function.update x i z) := by
      apply differentiable_pi.mpr
      intro j
      by_cases h : j = i <;> simp [Function.update, h]
    have hF : DifferentiableAt ℝ (fun z => f (Function.update x i z)) (x i) :=
      (hf.comp hr) (x i)
    have hG : DifferentiableAt ℂ (fun z => palmHolomorphicGround N (Function.update x i z)) (x i) :=
      ((palmHolomorphicGround_differentiable N).comp hC) (x i)
    have hF' : DifferentiableAt ℝ (fun z => f (Function.update x i z) - c) (x i) :=
      hF.sub_const c
    have hgrad : gradient (fun z => f (Function.update x i z) - c) (x i) =
        gradient (fun z => f (Function.update x i z)) (x i) := by
      unfold gradient
      have hd := (hF.hasFDerivAt.sub_const c).fderiv
      change fderiv ℝ (fun z => f (Function.update x i z) - c) (x i) = _ at hd
      rw [hd]
    rw [palmDbar_real_mul_holomorphic_norm_sq hF' hG, hgrad, Function.update_eq_self]
  simp_rw [he]
  rw [← integral_const_mul, shiftedFiniteLaw_eq_gaussianGround]
  have hm : Measurable (fun x => ENNReal.ofReal (‖palmHolomorphicGround N x‖ ^ 2)) :=
    ((cont_palmHolomorphicGround N).norm.pow 2).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]


/-- The ground state has unit square mass in its Gaussian reference measure. -/
theorem palmHolomorphicGround_square_mass (N : ℕ) :
    (∫⁻ x, ENNReal.ofReal (‖palmHolomorphicGround N x‖ ^ 2) ∂palmGaussianReference N) = 1 := by
  rw [← Measure.restrict_univ (μ := palmGaussianReference N), ← withDensity_apply _ MeasurableSet.univ,
    ← shiftedFiniteLaw_eq_gaussianGround]
  exact measure_univ

/-- Sum of the slot derivative energies in (4.7) for the pinned finite Palm law. -/
theorem palmDbar_ground_sum_energy {N : ℕ} (f : (Fin N → ℂ) → ℝ)
    (hf : Differentiable ℝ f) (c : ℝ) :
    (∑ i : Fin N, ∫ x, ‖palmDbar (fun z =>
      ((f (Function.update x i z) - c : ℝ) : ℂ) *
        palmHolomorphicGround N (Function.update x i z)) (x i)‖ ^ 2
      ∂palmGaussianReference N) =
    (1/4 : ℝ) * ∑ i : Fin N, ∫ x, ‖gradient (fun z => f (Function.update x i z)) (x i)‖ ^ 2
      ∂shiftedFiniteLaw 1 N := by
  simp_rw [palmDbar_ground_slot_energy f hf c]
  exact (Finset.mul_sum ..).symm

/-! ## The first-harmonic Gaussian test space -/

open GinibrePalm (palmLaw)
open Ginibre.Dyn.RelativeForm

local notation "value" => relativeForm.incl

open private degree rotation_eigen exists_rotation_separating inner_rotateRelative
  from Ginibre.Fluct.PalmReflectionDensity

private def firstModeSpace : Submodule ℝ RelDom where
  carrier := {v | FirstHarmonic v}
  zero_mem' := (firstHarmonic_iff_rotateRelative 0).2 (by simp)
  add_mem' {x y} hx hy := by
    apply (firstHarmonic_iff_rotateRelative _).2
    intro a
    rw [map_add, map_add, smul_add, ← (firstHarmonic_iff_rotateRelative x).1 hx a,
      ← (firstHarmonic_iff_rotateRelative y).1 hy a]
    abel
  smul_mem' c x hx := by
    apply (firstHarmonic_iff_rotateRelative _).2
    intro a
    rw [map_smul, map_smul, ← smul_add, (firstHarmonic_iff_rotateRelative x).1 hx, smul_comm]

private theorem firstModeSpace_closed : IsClosed (firstModeSpace : Set RelDom) := by
  have he : (firstModeSpace : Set RelDom) =
      ⋂ a : Circle, {v : RelDom | rotateRelative a v + rotateRelative a⁻¹ v =
        (2 * (a : ℂ).re) • v} := by
    ext v
    change FirstHarmonic v ↔ _
    simpa only [mem_iInter, mem_ofPred_eq] using firstHarmonic_iff_rotateRelative v
  rw [he]
  apply isClosed_iInter
  intro a
  have hc : Continuous (fun v : RelDom => (2 * (a : ℂ).re) • v) := by
    fun_prop
  exact isClosed_eq ((rotateRelative a).continuous.add (rotateRelative a⁻¹).continuous) hc

private theorem orthogonal_of_other_frequency {v : RelDom} (a : Circle) (c : ℝ)
    (hc : c ≠ 2 * (a : ℂ).re)
    (hv : rotateRelative a v + rotateRelative a⁻¹ v = c • v) :
    v ∈ Submodule.orthogonal (𝕜 := ℝ) (E := RelDom) firstModeSpace := by
  apply (Submodule.mem_orthogonal (𝕜 := ℝ) _ _).2
  intro u hu
  let ca : ℝ := 2 * (a : ℂ).re
  have ha : rotateRelative a u + rotateRelative a⁻¹ u = ca • u :=
    (firstHarmonic_iff_rotateRelative u).1 hu a
  have h : inner ℝ (rotateRelative a u + rotateRelative a⁻¹ u) v =
      inner ℝ u (rotateRelative a v + rotateRelative a⁻¹ v) := by
    rw [inner_add_left, inner_add_right, inner_rotateRelative, inner_rotateRelative, inv_inv]
    ring
  rw [ha, hv] at h
  have hh : ca * inner ℝ u v = c * inner ℝ u v :=
    (real_inner_smul_left (F := RelDom) u v ca).symm.trans
      (h.trans (real_inner_smul_right (F := RelDom) u v c))
  by_contra hne
  exact hc (mul_right_cancel₀ hne hh.symm)

private theorem exists_modeProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : Submodule ℝ E) (hK : IsClosed (K : Set E)) :
    ∃ P : E →L[ℝ] E, (∀ v, P v = v ↔ v ∈ K) ∧ (∀ v ∈ Kᗮ, P v = 0) := by
  let : CompleteSpace K := hK.completeSpace_coe
  refine ⟨K.starProjection, fun _ => Submodule.starProjection_eq_self_iff, ?_⟩
  intro v hv
  exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hv)

/-- All real and imaginary Gaussian trial vectors of angular degree +1 or -1.
The unrestricted rational widths and distinct occurrence convention are those of P2. -/
def palmFirstModeGaussianVectors : Set RelDom :=
  {u | ∃ l : List Leg, (∀ i ∈ l, 0 < i.num ∧ 0 < i.den ∧ Nat.Coprime i.num i.den) ∧
    ((l.map fun i => (i.p : ℤ) - i.q).sum).natAbs = 1 ∧
    ∃ π : ℂ → ℝ, (π = Complex.re ∨ π = Complex.im) ∧
      ∀ᵐ η ∂palmLaw, Summable (trialTerm l η) ∧ value u η = π (∑' i, trialTerm l η i)}

private theorem gaussian_first_mode {l : List Leg} {v : RelDom} {π : ℂ → ℝ}
    (hd : (degree l).natAbs = 1) (hπ : π = Complex.re ∨ π = Complex.im)
    (hv : ∀ᵐ η ∂palmLaw, Summable (trialTerm l η) ∧ value v η = π (∑' i, trialTerm l η i)) :
    v ∈ firstModeSpace := by
  apply (firstHarmonic_iff_rotateRelative v).2
  intro a
  have h := rotation_eigen hπ hv a
  rcases Int.natAbs_eq_iff.mp hd with hc | hc
  · simpa only [hc, Int.ofNat_one, zpow_one] using h
  · simpa only [hc, Int.ofNat_one, zpow_neg, zpow_one, ← Circle.coe_inv, Circle.coe_inv_eq_conj,
      Complex.conj_re] using h

/-- Graph-norm density of the degree-one Gaussian sector, in both real components. -/
theorem closure_palmFirstModeGaussianVectors :
    closure (Submodule.span ℝ palmFirstModeGaussianVectors : Set RelDom) =
      {v | FirstHarmonic v} := by
  change closure (Submodule.span ℝ palmFirstModeGaussianVectors : Set RelDom) = firstModeSpace
  obtain ⟨P, hP, hzero⟩ := exists_modeProjection (E := RelDom) firstModeSpace firstModeSpace_closed
  apply le_antisymm
  · apply firstModeSpace_closed.closure_subset_iff.mpr
    apply Submodule.span_le.mpr
    rintro v ⟨l, _, hd, π, hπ, hv⟩
    exact gaussian_first_mode hd hπ hv
  · intro u hu
    have hp : P u ∈ closure (Submodule.span ℝ palmFirstModeGaussianVectors : Set RelDom) := by
      refine map_mem_closure P.continuous (allHarmonicGaussianDensity u) ?_
      intro v hv
      change P v ∈ Submodule.span ℝ palmFirstModeGaussianVectors
      refine Submodule.span_induction
        (p := fun w _ => P w ∈ Submodule.span ℝ palmFirstModeGaussianVectors) ?_ ?_ ?_ ?_ hv
      · rintro w ⟨l, hl, π, hπ, hw⟩
        by_cases hd : (degree l).natAbs = 1
        · rw [(hP w).2 (gaussian_first_mode hd hπ hw)]
          exact Submodule.subset_span ⟨l, hl, hd, π, hπ, hw⟩
        · obtain ⟨a, ha⟩ := exists_rotation_separating _ hd
          have hc : 2 * ((a : ℂ) ^ degree l).re ≠ 2 * (a : ℂ).re := by
            intro he
            apply ha
            linarith
          rw [hzero w (orthogonal_of_other_frequency a _ hc (rotation_eigen hπ hw a))]
          exact Submodule.zero_mem _
      · rw [map_zero]
        exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        rw [map_smul]
        exact Submodule.smul_mem _ c hx
    rwa [(hP u).2 hu] at hp

/-- Equation (4.9) restricted to finite linear combinations of first-mode Gaussian trials. -/
def P5GaussianHarmonicHoleBound : Prop :=
  ∀ u ∈ (Submodule.span ℝ palmFirstModeGaussianVectors : Set RelDom),
    2 * ‖value u‖ ^ 2 -
      2 * ((inner ℝ (forceLp 1) (value u)) ^ 2 +
        (inner ℝ (forceLp Complex.I) (value u)) ^ 2) ≤ (1/2 : ℝ) * ‖occDer u‖ ^ 2

theorem p5HarmonicHoleBound_iff_gaussian : P5HarmonicHoleBound ↔ P5GaussianHarmonicHoleBound := by
  let G : Set RelDom := {u | 2 * ‖value u‖ ^ 2 -
    2 * ((inner ℝ (forceLp 1) (value u)) ^ 2 +
      (inner ℝ (forceLp Complex.I) (value u)) ^ 2) ≤ (1/2 : ℝ) * ‖occDer u‖ ^ 2}
  have hG : IsClosed G := by
    apply isClosed_le
    · apply Continuous.sub
      · exact (relativeForm.incl.continuous.norm.pow 2).const_mul _
      · exact (((continuous_const.inner relativeForm.incl.continuous).pow 2).add
          ((continuous_const.inner relativeForm.incl.continuous).pow 2)).const_mul _
    · exact (occDer.continuous.norm.pow 2).const_mul _
  constructor
  · intro h u hu
    apply h u
    have hm := subset_closure hu
    rwa [closure_palmFirstModeGaussianVectors] at hm
  · intro h u hu
    have hm : u ∈ closure (Submodule.span ℝ palmFirstModeGaussianVectors : Set RelDom) := by
      rwa [closure_palmFirstModeGaussianVectors]
    exact closure_minimal h hG hm

/-- The Gaussian first-mode span is sufficient for the dipole part of the
existing Palm-gap residual pair. -/
theorem p5Residual_iff_compact_and_gaussian :
    P5CompactIntrinsic ∧ P5HarmonicHoleBound ↔ P5CompactIntrinsic ∧ P5GaussianHarmonicHoleBound :=
  and_congr Iff.rfl p5HarmonicHoleBound_iff_gaussian


/-! ## The finite single-hole coefficient -/

private theorem det_update_columns_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → ℂ) :
    (∑ j, (A.updateCol j (fun i => w i * A i j)).det) = (∑ i, w i) * A.det := by
  classical
  have ht (j : Fin n) (σ : Equiv.Perm (Fin n)) :
      (∏ i, A.updateCol j (fun k => w k * A k j) (σ i) i) =
        w (σ j) * ∏ i, A (σ i) i := by
    have h (i : Fin n) : A.updateCol j (fun k => w k * A k j) (σ i) i =
        (if i = j then w (σ i) else 1) * A (σ i) i := by
      by_cases hi : i = j
      · subst i
        simp
      · simp [hi]
    simp_rw [h]
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  simp_rw [Matrix.det_apply, ht]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have hs : (∑ j : Fin n, w (σ j)) = ∑ j : Fin n, w j := Equiv.sum_comp (σ : Fin n ≃ Fin n) w
  rw [← hs, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Units.smul_def, zsmul_eq_mul]
  ring

private theorem inv_mul_phi_succ (j : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z⁻¹ * phi (j + 1) z = ((cphi (j + 1) / cphi j : ℝ) : ℂ) * phi j z := by
  have hc : (cphi j : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Ginibre.Finite.Gaudin.cphi_pos j).ne'
  rw [phi_eq, phi_eq, pow_succ]
  push_cast
  field_simp
  ring

/-- Before division by the ground determinant, the single-hole determinant is
the ground times the sum of reciprocal particle positions. The order of the
retained columns is the increasing order used in the pinned orbitals. -/
theorem palmLowHole_one_eq_stat_mul {n : ℕ} (x : Fin (n + 1) → ℂ)
    (hx : ∀ i, x i ≠ 0) :
    palmLowHoleDet 1 x = (∑ i, (x i)⁻¹) * palmLowHoleDet 0 x := by
  classical
  let A := orbitalMatrix 1 (n + 1) x
  have hA (i j : Fin (n + 1)) : A i j = phi (j.val + 1) (x i) := by
    simp only [A, orbitalMatrix, Matrix.of_apply, Nat.add_comm]
  have h0 : A.updateCol 0 (fun i => (x i)⁻¹ * A i 0) =
      Matrix.of (fun i j : Fin (n + 1) => phi ((1 : Fin (n + 2)).succAbove j).val (x i)) := by
    ext i j
    by_cases hj : j = 0
    · subst j
      rw [Matrix.updateCol_self, hA, Matrix.of_apply, Fin.val_zero,
        Fin.succAbove_ne_zero_zero (by simp : (1 : Fin (n + 2)) ≠ 0)]
      have h := inv_mul_phi_succ 0 (hx i)
      have heq : cphi 1 = cphi 0 := by simp [cphi]
      rw [show 0 + 1 = 1 from rfl, heq, div_self (Ginibre.Finite.Gaudin.cphi_pos 0).ne',
        Complex.ofReal_one, one_mul] at h
      exact h
    · rw [Matrix.updateCol_ne hj, hA, Matrix.of_apply, Fin.succAbove_of_lt_succ]
      · rfl
      · have hpos := Fin.pos_iff_ne_zero.mpr hj
        change (1 : ℕ) % (n + 2) < j.val + 1
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
  have hvanish (j : Fin (n + 1)) (hj : j ≠ 0) :
      (A.updateCol j (fun i => (x i)⁻¹ * A i j)).det = 0 := by
    let k := j.pred hj
    have hk : k.succ = j := Fin.succ_pred j hj
    have hpred : ∀ i, A i k.castSucc = phi j.val (x i) := by
      intro i
      rw [hA, ← hk]
      rfl
    have hkne : k.castSucc ≠ j := by
      intro hh
      have hval := congrArg Fin.val hh
      rw [Fin.val_castSucc, ← hk, Fin.val_succ] at hval
      omega
    have hcol : (fun i => (x i)⁻¹ * A i j) =
        ((cphi (j.val + 1) / cphi j.val : ℝ) : ℂ) • (fun i => A i k.castSucc) := by
      funext i
      rw [hA i j, Pi.smul_apply, smul_eq_mul, hpred]
      exact inv_mul_phi_succ j.val (hx i)
    rw [hcol, Matrix.det_updateCol_smul, Matrix.det_updateCol_eq_zero hkne, mul_zero]
  rw [palmLowHoleDet_ground]
  change _ = (∑ i, (x i)⁻¹) * A.det
  rw [← det_update_columns_trace]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · rw [h0]
    rfl
  · intro j _ hj
    exact hvanish j hj
  · simp


private theorem shifted_ground_eq_zero {n : ℕ} {x : Fin n → ℂ}
    (i : Fin n) (hi : x i = 0) : (orbitalMatrix 1 n x).det = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  simp only [orbitalMatrix, Matrix.of_apply, hi, phi_eq]
  rw [zero_pow (by omega : 1 + j.val ≠ 0), mul_zero]

/-- The finite Palm law gives no mass to a labelled particle at the origin. -/
theorem shiftedFiniteLaw_ae_coordinates_ne_zero (N : ℕ) :
    ∀ᵐ x ∂shiftedFiniteLaw 1 N, ∀ i : Fin N, x i ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  let A : Set (Fin N → ℂ) := {x | x i = 0}
  have hm : MeasurableSet A := (measurable_pi_apply i) (measurableSet_singleton 0)
  have hA : shiftedFiniteLaw 1 N A = 0 := by
    rw [shiftedFiniteLaw_apply _ _ hm]
    have hzero : (∫⁻ x in A, ENNReal.ofReal (‖(orbitalMatrix 1 N x).det‖ ^ 2)) = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (Fin N → ℂ))) hm] with x hx
      change x i = 0 at hx
      simp [shifted_ground_eq_zero i hx]
    rw [hzero, mul_zero]
  exact ae_iff.mpr (by simpa only [not_not] using hA)

/-- Conjugating the ground yields a pointwise single-hole overlap identity.
It also holds at tuples with a zero coordinate because the ground is zero there. -/
theorem palmLowHole_one_mul_conj_ground {n : ℕ} (x : Fin (n + 1) → ℂ) :
    palmLowHoleDet 1 x * star (palmLowHoleDet 0 x) =
      (∑ i, (x i)⁻¹) * ((‖palmLowHoleDet 0 x‖ ^ 2 : ℝ) : ℂ) := by
  by_cases h : ∀ i, x i ≠ 0
  · rw [palmLowHole_one_eq_stat_mul x h, mul_assoc, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hi : x i = 0 := not_not.mp hi
    rw [palmLowHoleDet_ground, shifted_ground_eq_zero i hi]
    simp

/-! ## The Gaussian adjoint on monomials -/

open Ginibre.Finite.Gaudin (Fm integral_Fm)

/-- The formal coefficient of the Gaussian adjoint on a pair of monomials.
The three moments are those of the lowering term, the creation term, and the
holomorphic lowering term, in that order. -/
theorem palmGaussian_monomial_adjoint_moment (p q r s : ℕ) :
    (q : ℂ) * (∫ z : ℂ, Fm (p + s) (q - 1 + r) z) =
      (∫ z : ℂ, Fm (p + s + 1) (q + r) z) -
        (r : ℂ) * (∫ z : ℂ, Fm (p + s) (q + (r - 1)) z) := by
  rw [integral_Fm, integral_Fm, integral_Fm]
  by_cases h : p + s + 1 = q + r
  · rw [ite_eq_left h]
    have hfact : (↑((p + s + 1).factorial : ℕ) : ℝ) =
        (↑q + ↑r) * (↑((p + s).factorial) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, h, Nat.cast_add]
    simp only [hfact, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast]
    by_cases hq : q = 0
    · subst q
      rw [ite_eq_left (by omega : p+s = 0 + (r-1))]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      ring
    · rw [ite_eq_left (by omega : p+s = q-1+r)]
      by_cases hr : r = 0
      · subst r
        simp only [Nat.cast_zero, add_zero, zero_mul, sub_zero]
        ring
      · rw [ite_eq_left (by omega : p+s = q+(r-1))]
        ring
  · rw [ite_eq_right h]
    by_cases hq : q = 0
    · subst q
      simp only [Nat.cast_zero, zero_mul, zero_sub, zero_add]
      by_cases hr : r = 0
      · simp [hr]
      · rw [ite_eq_right (by omega : p+s ≠ r-1)]
        simp
    · rw [ite_eq_right (by omega : p+s ≠ q-1+r)]
      simp only [mul_zero, zero_sub]
      by_cases hr : r = 0
      · simp [hr]
      · rw [ite_eq_right (by omega : p+s ≠ q+(r-1))]
        simp


/-! ## Orthogonality of finite low-hole determinants -/

open Ginibre.Finite.Gaudin (phi_orthonormal integrable_phi_mul_conj sign_sq)

private def holeTerm {n : ℕ} (m l : Fin (n + 1)) (σ τ : Equiv.Perm (Fin n))
    (x : Fin n → ℂ) : ℂ :=
  ∏ i : Fin n,
    phi (m.succAbove (σ i)).val (x i) * star (phi (l.succAbove (τ i)).val (x i))

private theorem holeTerm_integrable {n : ℕ} (m l : Fin (n + 1)) (σ τ : Equiv.Perm (Fin n)) :
    Integrable (holeTerm m l σ τ) :=
  Integrable.fintype_prod (f := fun i z =>
    phi (m.succAbove (σ i)).val z * star (phi (l.succAbove (τ i)).val z))
    (fun i => integrable_phi_mul_conj (m.succAbove (σ i)).val (l.succAbove (τ i)).val)

private theorem integral_holeTerm {n : ℕ} (m l : Fin (n + 1)) (σ τ : Equiv.Perm (Fin n)) :
    ∫ x, holeTerm m l σ τ x = if m = l ∧ σ = τ then 1 else 0 := by
  classical
  unfold holeTerm
  rw [integral_fintype_prod_volume_eq_prod (fun i (z : ℂ) =>
    phi (m.succAbove (σ i)).val z * star (phi (l.succAbove (τ i)).val z))]
  simp_rw [Complex.star_def, phi_orthonormal]
  by_cases h : m = l ∧ σ = τ
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [ite_eq_right h]
    have hsome : ∃ i : Fin n, (m.succAbove (σ i)).val ≠ (l.succAbove (τ i)).val := by
      by_contra! he
      have he' (i : Fin n) : m.succAbove (σ i) = l.succAbove (τ i) := Fin.ext (he i)
      have hm : m = l := by
        by_contra hne
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne
        obtain ⟨i, rfl⟩ := τ.surjective a
        exact (Fin.succAbove_ne m (σ i)) ((he' i).trans ha)
      subst l
      exact h ⟨rfl, Equiv.ext fun i => Fin.succAbove_right_injective (he' i)⟩
    obtain ⟨i, hi⟩ := hsome
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem det_hole_expansion {n : ℕ} (m : Fin (n + 1)) (x : Fin n → ℂ) :
    palmLowHoleDet m x = ∑ σ : Equiv.Perm (Fin n),
      (↑(Equiv.Perm.sign σ) : ℂ) * ∏ i : Fin n, phi (m.succAbove (σ i)).val (x i) := by
  unfold palmLowHoleDet
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]

private theorem det_hole_pair_expansion {n : ℕ} (m l : Fin (n + 1)) (x : Fin n → ℂ) :
    palmLowHoleDet m x * star (palmLowHoleDet l x) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ((↑(Equiv.Perm.sign σ) : ℂ) * (↑(Equiv.Perm.sign τ) : ℂ)) * holeTerm m l σ τ x := by
  rw [Complex.star_def, det_hole_expansion, det_hole_expansion, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  unfold holeTerm
  rw [map_mul, map_prod, Finset.prod_mul_distrib]
  have hτ : (starRingEnd ℂ) (↑(Equiv.Perm.sign τ) : ℂ) = (↑(Equiv.Perm.sign τ) : ℂ) := by simp
  rw [hτ]
  simp only [Complex.star_def]
  ring

theorem integrable_palmLowHoleDet_pair {n : ℕ} (m l : Fin (n + 1)) :
    Integrable (fun x : Fin n → ℂ => palmLowHoleDet m x * star (palmLowHoleDet l x)) := by
  simp_rw [det_hole_pair_expansion]
  exact integrable_finsetSum _ fun σ _ =>
    integrable_finsetSum _ fun τ _ => (holeTerm_integrable m l σ τ).const_mul _

/-- Distinct low holes have orthogonal Slater determinants. A determinant has
square mass n factorial before the normalization by its square root. -/
theorem integral_palmLowHoleDet_pair {n : ℕ} (m l : Fin (n + 1)) :
    (∫ x : Fin n → ℂ, palmLowHoleDet m x * star (palmLowHoleDet l x)) =
      if m = l then (n.factorial : ℂ) else 0 := by
  classical
  simp_rw [det_hole_pair_expansion]
  rw [integral_finsetSum _ (fun σ _ =>
    integrable_finsetSum _ (fun τ _ => (holeTerm_integrable m l σ τ).const_mul _))]
  have h (σ : Equiv.Perm (Fin n)) :
      (∫ x : Fin n → ℂ, ∑ τ : Equiv.Perm (Fin n),
        ((↑(Equiv.Perm.sign σ) : ℂ) * (↑(Equiv.Perm.sign τ) : ℂ)) * holeTerm m l σ τ x) =
        if m = l then 1 else 0 := by
    rw [integral_finsetSum _ (fun τ _ => (holeTerm_integrable m l σ τ).const_mul _)]
    simp_rw [integral_const_mul, integral_holeTerm]
    by_cases hml : m = l
    · simp [hml, sign_sq]
    · simp [hml]
  simp_rw [h]
  by_cases he : m = l <;> simp [he, Fintype.card_perm]

end
/-- The four gap targets are equivalent to the compact estimate and the hole bound
tested on the finite span of first-harmonic Gaussian trials. -/
theorem p5Targets_iff_compact_and_gaussian :
    (P5Intrinsic ∧ P5Dipole ∧ P5ForceSupport ∧ FixedSpace) ↔
      P5CompactIntrinsic ∧ P5GaussianHarmonicHoleBound :=
  p5Remaining_iff.trans p5Residual_iff_compact_and_gaussian

end Ginibre.Fluct.Palm
