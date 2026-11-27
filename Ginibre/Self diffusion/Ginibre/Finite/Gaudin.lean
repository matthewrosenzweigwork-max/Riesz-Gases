import Ginibre.Finite.Kernel
import Ginibre.Finite.Campbell

namespace Ginibre.Finite.Gaudin

open MeasureTheory Finset Set Real
open scoped ENNReal

noncomputable section

/-! ## Step 1: orthonormality of the monomials -/

/-- `F_{j,l}(z) = z^j conj(z)^l e^{-|z|²}`. -/
def Fm (j l : ℕ) (z : ℂ) : ℂ := z ^ j * (starRingEnd ℂ) z ^ l * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ)

/-- `F_{j,l}` in polar coordinates `z = r e^{iθ}`, `r > 0`. -/
lemma Fm_polar (j l : ℕ) (r θ : ℝ) (hr : 0 < r) :
    Fm j l (Complex.polarCoord.symm (r, θ)) =
      ((r ^ (j + l) * Real.exp (-r ^ 2) : ℝ) : ℂ) * Complex.exp ((((j : ℝ) - l) * θ : ℝ) * Complex.I) := by
  have hz : Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp (θ * Complex.I) := by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    push_cast
    ring_nf
  have hn : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
    rw [Complex.norm_polarCoord_symm]; exact abs_of_pos hr
  unfold Fm
  rw [hn, hz, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, mul_pow, mul_pow]
  have e1 : (Complex.exp (θ * Complex.I)) ^ j = Complex.exp (j * (θ * Complex.I)) := by
    rw [← Complex.exp_nat_mul]
  have e2 : (Complex.exp ((starRingEnd ℂ) (θ * Complex.I))) ^ l = Complex.exp (-(l * (θ * Complex.I))) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    simp [Complex.conj_ofReal]
  rw [e1, e2]
  have e3 : Complex.exp (j * (θ * Complex.I)) * Complex.exp (-(l * (θ * Complex.I))) =
      Complex.exp ((((j : ℝ) - l) * θ : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  calc ((r : ℂ) ^ j * Complex.exp (j * (θ * Complex.I)) *
        ((r : ℂ) ^ l * Complex.exp (-(l * (θ * Complex.I)))) * ((Real.exp (-r ^ 2) : ℝ) : ℂ))
      = ((r : ℂ) ^ (j + l) * ((Real.exp (-r ^ 2) : ℝ) : ℂ)) *
        (Complex.exp (j * (θ * Complex.I)) * Complex.exp (-(l * (θ * Complex.I)))) := by ring
    _ = _ := by rw [e3]; push_cast; ring_nf

/-- Radial integral: `∫_0^∞ r^{2m+1} e^{-r²} dr = m!/2`. -/
lemma radial_integral (m : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ (2 * m + 1) * Real.exp (-r ^ 2) = (m.factorial : ℝ) / 2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (2 * m + 1 : ℝ)) (b := 1)
    (by norm_num) (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith) one_pos
  have e1 : ∀ x ∈ Ioi (0 : ℝ), x ^ (2 * m + 1 : ℝ) * Real.exp (-1 * x ^ (2 : ℝ)) =
      x ^ (2 * m + 1) * Real.exp (-x ^ 2) := by
    intro x _
    have : x ^ (2 * m + 1 : ℝ) = x ^ (2 * m + 1) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [this, Real.rpow_two]; congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e1] at h
  rw [h, Real.one_rpow, one_mul]
  have : ((2 * m + 1 : ℝ) + 1) / 2 = (m : ℝ) + 1 := by ring
  rw [this, Real.Gamma_nat_eq_factorial]; ring

/-- Angular integral: `∫_{-π}^{π} e^{i n θ} dθ = 2π` if `n = 0`, else `0` (`n ∈ ℤ`). -/
lemma angular_integral (n : ℤ) :
    ∫ θ in Ioo (-π) π, Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) =
      if n = 0 then ((2 * π : ℝ) : ℂ) else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hn : n = 0
  · subst hn; simp; ring
  · simp only [hn, ite_false]
    have hc : ((n : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
    have h := integral_exp_mul_complex (a := -π) (b := π) hc
    have e : ∀ θ : ℝ, Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) =
        Complex.exp (((n : ℂ) * Complex.I) * θ) := fun θ => by congr 1; push_cast; ring
    simp_rw [e]
    rw [h]
    have e2 : Complex.exp (((n : ℂ) * Complex.I) * (π : ℝ)) =
        Complex.exp (((n : ℂ) * Complex.I) * ((-π : ℝ))) := by
      have : ((n : ℂ) * Complex.I) * (π : ℝ) = ((n : ℂ) * Complex.I) * ((-π : ℝ)) +
          (n : ℂ) * (2 * π * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
      simp
    rw [e2, sub_self, zero_div]

/-- A product integral over a product of restricted Lebesgue measures. -/
lemma setIntegral_prod_mul_ofReal (a b : ℝ → ℂ) :
    ∫ p in (Ioi (0 : ℝ)) ×ˢ (Ioo (-π) π), a p.1 * b p.2 =
      (∫ r in Ioi (0 : ℝ), a r) * ∫ θ in Ioo (-π) π, b θ := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod_mul a b

/-- **Orthogonality relations** (unnormalised): `∫_ℂ z^j conj(z)^l e^{-|z|²} dz = π j! δ_{jl}`. -/
theorem integral_Fm (j l : ℕ) :
    ∫ z : ℂ, Fm j l z = if j = l then ((Real.pi * (j.factorial : ℝ) : ℝ) : ℂ) else 0 := by
  rw [← Complex.integral_comp_polarCoord_symm]
  have ht : polarCoord.target = (Ioi (0 : ℝ)) ×ˢ (Ioo (-π) π) := rfl
  rw [ht]
  have hcongr : ∀ p ∈ (Ioi (0 : ℝ)) ×ˢ (Ioo (-π) π),
      p.1 • Fm j l (Complex.polarCoord.symm p) =
        ((p.1 ^ (j + l + 1) * Real.exp (-p.1 ^ 2) : ℝ) : ℂ) *
          Complex.exp ((((((j : ℤ) - l : ℤ) : ℝ)) * p.2 : ℝ) * Complex.I) := by
    intro p hp
    have hr : 0 < p.1 := hp.1
    rw [show p = (p.1, p.2) from rfl, Fm_polar j l p.1 p.2 hr, Complex.real_smul]
    simp only [Int.cast_sub, Int.cast_natCast]
    push_cast
    ring_nf
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    setIntegral_prod_mul_ofReal (fun r => ((r ^ (j + l + 1) * Real.exp (-r ^ 2) : ℝ) : ℂ))
      (fun θ => Complex.exp ((((((j : ℤ) - l : ℤ) : ℝ)) * θ : ℝ) * Complex.I)),
    angular_integral]
  by_cases h : j = l
  · subst h
    simp only [sub_self, ite_true]
    have hr : ∫ r in Ioi (0 : ℝ), ((r ^ (j + j + 1) * Real.exp (-r ^ 2) : ℝ) : ℂ) =
        ((j.factorial : ℝ) / 2 : ℝ) := by
      rw [integral_complex_ofReal, show j + j + 1 = 2 * j + 1 by ring, radial_integral]
    rw [hr]
    push_cast; ring
  · have : ((j : ℤ) - l) ≠ 0 := by omega
    simp [this, h]

/-- The normalising constant of `φ_j`. -/
def cphi (j : ℕ) : ℝ := (Real.sqrt Real.pi)⁻¹ / Real.sqrt (j.factorial)

lemma cphi_pos (j : ℕ) : 0 < cphi j := by
  unfold cphi
  have : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  positivity

lemma phi_eq (j : ℕ) (z : ℂ) :
    phi j z = ((cphi j * Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) * z ^ j := by
  unfold phi cphi; congr 2; ring

lemma phi_mul_conj_eq_Fm (j l : ℕ) (z : ℂ) :
    phi j z * (starRingEnd ℂ) (phi l z) = ((cphi j * cphi l : ℝ) : ℂ) * Fm j l z := by
  rw [phi_eq, phi_eq, map_mul, Complex.conj_ofReal, map_pow, Fm]
  have h2 : Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (-‖z‖ ^ 2 / 2) = Real.exp (-‖z‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have : ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) =
      ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) * ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, h2]
  rw [this]
  push_cast
  ring

lemma integrable_Fm (j l : ℕ) : Integrable (Fm j l) := by
  have hI := integrable_poly_gauss (j + l)
  refine Integrable.mono' hI ?_ (Filter.Eventually.of_forall fun z => ?_)
  · unfold Fm
    exact (by fun_prop : Continuous fun z : ℂ => z ^ j * (starRingEnd ℂ) z ^ l *
      ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ)).aestronglyMeasurable
  · unfold Fm
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← pow_add]
    have h1 : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 _) (Real.exp_pos _).le

lemma integrable_phi_mul_conj (j l : ℕ) :
    Integrable (fun z : ℂ => phi j z * (starRingEnd ℂ) (phi l z)) := by
  simp_rw [phi_mul_conj_eq_Fm]
  exact (integrable_Fm j l).const_mul _

/-- **Orthonormality**: `∫_ℂ φ_j conj(φ_l) dz = δ_{jl}` (Lebesgue measure on ℂ). -/
theorem phi_orthonormal (j l : ℕ) :
    ∫ z : ℂ, phi j z * (starRingEnd ℂ) (phi l z) = if j = l then 1 else 0 := by
  simp_rw [phi_mul_conj_eq_Fm]
  rw [integral_const_mul, integral_Fm]
  by_cases h : j = l
  · subst h
    simp only [ite_true]
    have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
    rw [← Complex.ofReal_mul]
    have : cphi j * cphi j * (Real.pi * (j.factorial : ℝ)) = 1 := by
      unfold cphi
      have h1 : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
      have h2 : Real.sqrt (j.factorial) * Real.sqrt (j.factorial) = (j.factorial : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hs1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hs2 : Real.sqrt (j.factorial) ≠ 0 :=
        (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos j)).ne'
      field_simp
      rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [this]; simp
  · simp [h]

/-! ## Step 2: Vandermonde as a determinant of monomials -/

/-- The matrix `Φ(x) = [φ_j(x_i)]_{i,j<N}`. -/
def Phi {N : ℕ} (x : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => phi j (x i)

lemma cphi_sq (j : ℕ) : cphi j ^ 2 = (Real.pi * (j.factorial : ℝ))⁻¹ := by
  unfold cphi
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [div_pow, inv_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hf.le, mul_inv]
  field_simp

lemma norm_det_vandermonde_sq {N : ℕ} (x : Fin N → ℂ) :
    ‖(Matrix.vandermonde x).det‖ ^ 2 = vdm2 x := by
  rw [Matrix.det_vandermonde, norm_prod, ← Finset.prod_pow, vdm2]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [norm_sub_rev]

lemma Phi_eq {N : ℕ} (x : Fin N → ℂ) :
    Phi x = Matrix.diagonal (fun i => ((Real.exp (-‖x i‖ ^ 2 / 2) : ℝ) : ℂ)) *
      Matrix.vandermonde x * Matrix.diagonal (fun j : Fin N => ((cphi j : ℝ) : ℂ)) := by
  ext i j
  simp [Phi, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vandermonde_apply, phi_eq]
  ring

/-- **Vandermonde as the determinant of monomials**:
`|Δ(x)|² e^{-Σ|x|²} = π^N ∏_{j<N} j! · |det [φ_j(x_i)]|²`. -/
theorem wt_eq_det_sq {N : ℕ} (x : Fin N → ℂ) :
    wt x = (Real.pi ^ N * ∏ j : Fin N, (j.val.factorial : ℝ)) * ‖(Phi x).det‖ ^ 2 := by
  have hdet : (Phi x).det = ((∏ i, Real.exp (-‖x i‖ ^ 2 / 2) : ℝ) : ℂ) *
      (Matrix.vandermonde x).det * ((∏ j : Fin N, cphi j : ℝ) : ℂ) := by
    rw [Phi_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    push_cast; ring
  have hn : ‖(Phi x).det‖ ^ 2 = (∏ i, Real.exp (-‖x i‖ ^ 2 / 2)) ^ 2 * vdm2 x *
      (∏ j : Fin N, cphi j) ^ 2 := by
    rw [hdet, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le),
      norm_det_vandermonde_sq,
      Real.norm_of_nonneg (Finset.prod_nonneg fun j _ => (cphi_pos j.val).le)]
  rw [hn]
  have h1 : (∏ i, Real.exp (-‖x i‖ ^ 2 / 2)) ^ 2 = Real.exp (-∑ i, ‖x i‖ ^ 2) := by
    rw [← Real.exp_sum, ← Real.exp_nat_mul]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have h2 : (∏ j : Fin N, cphi j) ^ 2 = (Real.pi ^ N * ∏ j : Fin N, (j.val.factorial : ℝ))⁻¹ := by
    rw [← Finset.prod_pow]
    simp_rw [cphi_sq]
    rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib]
    simp
  rw [h1, h2, wt]
  have hpos : Real.pi ^ N * ∏ j : Fin N, (j.val.factorial : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Real.pi_pos.ne') (Finset.prod_ne_zero_iff.mpr fun j _ => by
      exact_mod_cast (Nat.factorial_pos _).ne')
  field_simp

/-! ## Step 3: `∫ |det Φ|² = N!` and `Z_N = N! π^N ∏ j!` -/

open Equiv

lemma det_Phi_apply {N : ℕ} (x : Fin N → ℂ) :
    (Phi x).det = ∑ σ : Perm (Fin N), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ∏ i, phi (σ i) (x i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp [Phi, Matrix.transpose_apply]

lemma sign_sq {N : ℕ} (σ : Perm (Fin N)) :
    (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) = 1 := by
  have h : (((Equiv.Perm.sign σ : ℤˣ) : ℤ)) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ)) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self]; rfl
  exact_mod_cast h

/-- The integral of the product term `∏_i φ_{σ i}(x_i) conj φ_{τ i}(x_i)` over `ℂ^N`. -/
lemma integral_prod_term {N : ℕ} (σ τ : Perm (Fin N)) :
    ∫ x : Fin N → ℂ, ∏ i, (phi (σ i) (x i) * (starRingEnd ℂ) (phi (τ i) (x i))) =
      if σ = τ then 1 else 0 := by
  rw [integral_fintype_prod_volume_eq_prod (fun i (z : ℂ) => phi (σ i) z * (starRingEnd ℂ) (phi (τ i) z))]
  simp_rw [phi_orthonormal]
  by_cases h : σ = τ
  · subst h; simp
  · simp only [h, ite_false]
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
      by_contra hc; exact h (Equiv.ext fun i => by by_contra hne; exact hc ⟨i, hne⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp
    intro h'
    exact hi (Fin.ext h')

lemma integrable_prod_term {N : ℕ} (σ τ : Perm (Fin N)) :
    Integrable (fun x : Fin N → ℂ => ∏ i, (phi (σ i) (x i) * (starRingEnd ℂ) (phi (τ i) (x i)))) := by
  exact Integrable.fintype_prod (f := fun i (z : ℂ) => phi (σ i) z * (starRingEnd ℂ) (phi (τ i) z))
    (fun i => integrable_phi_mul_conj _ _)

/-- `∫ |det Φ(x)|² dx = N!`, as a complex number. -/
theorem integral_det_Phi_sq_complex (N : ℕ) :
    ∫ x : Fin N → ℂ, (Phi x).det * (starRingEnd ℂ) (Phi x).det = (N.factorial : ℂ) := by
  have hexp : ∀ x : Fin N → ℂ, (Phi x).det * (starRingEnd ℂ) (Phi x).det =
      ∑ σ : Perm (Fin N), ∑ τ : Perm (Fin N),
        ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ)) *
          ∏ i, (phi (σ i) (x i) * (starRingEnd ℂ) (phi (τ i) (x i))) := by
    intro x
    rw [det_Phi_apply, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [map_mul, map_prod, Finset.prod_mul_distrib]
    have : (starRingEnd ℂ) (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) = (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) := by
      simp
    rw [this]; ring
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ =>
    (integrable_prod_term σ τ).const_mul _))]
  have h1 : ∀ σ : Perm (Fin N), ∫ x : Fin N → ℂ, ∑ τ : Perm (Fin N),
      ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ)) *
        ∏ i, (phi (σ i) (x i) * (starRingEnd ℂ) (phi (τ i) (x i))) = 1 := by
    intro σ
    rw [integral_finsetSum _ (fun τ _ => (integrable_prod_term σ τ).const_mul _)]
    simp_rw [integral_const_mul, integral_prod_term]
    simp [sign_sq]
  simp_rw [h1]
  simp [Fintype.card_perm]

/-- `∫ ‖det Φ(x)‖² dx = N!` (real form). -/
theorem integral_det_Phi_sq (N : ℕ) :
    ∫ x : Fin N → ℂ, ‖(Phi x).det‖ ^ 2 = (N.factorial : ℝ) := by
  have h := integral_det_Phi_sq_complex N
  have e : ∀ x : Fin N → ℂ, (Phi x).det * (starRingEnd ℂ) (Phi x).det =
      ((‖(Phi x).det‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [e] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- **The partition function** `Z̃_N = ∫ e^{-Σ|x|²} |Δ(x)|² dx = N! π^N ∏_{j<N} j!`. -/
theorem Zfin_eq (N : ℕ) :
    Zfin N = (N.factorial : ℝ) * Real.pi ^ N * ∏ j ∈ Finset.range N, (j.factorial : ℝ) := by
  unfold Zfin
  simp_rw [wt_eq_det_sq]
  rw [integral_const_mul, integral_det_Phi_sq, Fin.prod_univ_eq_prod_range (fun j => (j.factorial : ℝ)) N]
  ring

/-! ## Step 4: Slater form of the marginal -/

/-- The head product `a_σ(p) = ∏_{i<k} φ_{σ(i)}(p_i)`. -/
def headProd {k n : ℕ} (σ : Perm (Fin (k + n))) (p : Fin k → ℂ) : ℂ :=
  ∏ i : Fin k, phi (σ (Fin.castAdd n i)) (p i)

/-- The sign as a complex number. -/
def epsC {m : ℕ} (σ : Perm (Fin m)) : ℂ := (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)

/-- Tail agreement: `σ(k + j) = τ(k + j)` for all `j < n`. -/
def TailEq {k n : ℕ} (σ τ : Perm (Fin (k + n))) : Prop :=
  ∀ j : Fin n, σ (Fin.natAdd k j) = τ (Fin.natAdd k j)

instance {k n : ℕ} (σ τ : Perm (Fin (k + n))) : Decidable (TailEq σ τ) := by
  unfold TailEq; infer_instance

/-- The Slater sum `Σ_{σ,τ : tails agree} ε_σ ε_τ a_σ(p) conj(a_τ(p))`. -/
def slater (k n : ℕ) (p : Fin k → ℂ) : ℂ :=
  ∑ σ : Perm (Fin (k + n)), ∑ τ : Perm (Fin (k + n)),
    if TailEq σ τ then epsC σ * epsC τ * headProd σ p * (starRingEnd ℂ) (headProd τ p) else 0

lemma det_Phi_append {k n : ℕ} (p : Fin k → ℂ) (ζ : Fin n → ℂ) :
    (Phi (Fin.append p ζ)).det = ∑ σ : Perm (Fin (k + n)),
      epsC σ * headProd σ p * ∏ j : Fin n, phi (σ (Fin.natAdd k j)) (ζ j) := by
  rw [det_Phi_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, headProd, epsC]
  ring

lemma det_Phi_append_sq {k n : ℕ} (p : Fin k → ℂ) (ζ : Fin n → ℂ) :
    (Phi (Fin.append p ζ)).det * (starRingEnd ℂ) (Phi (Fin.append p ζ)).det =
      ∑ σ : Perm (Fin (k + n)), ∑ τ : Perm (Fin (k + n)),
        (epsC σ * epsC τ * headProd σ p * (starRingEnd ℂ) (headProd τ p)) *
          ∏ j : Fin n, (phi (σ (Fin.natAdd k j)) (ζ j) *
            (starRingEnd ℂ) (phi (τ (Fin.natAdd k j)) (ζ j))) := by
  rw [det_Phi_append, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [map_mul, map_mul, map_prod, Finset.prod_mul_distrib]
  have : (starRingEnd ℂ) (epsC τ) = epsC τ := by simp [epsC]
  rw [this]; ring

lemma integrable_tail_term {k n : ℕ} (σ τ : Perm (Fin (k + n))) :
    Integrable (fun ζ : Fin n → ℂ => ∏ j : Fin n, (phi (σ (Fin.natAdd k j)) (ζ j) *
      (starRingEnd ℂ) (phi (τ (Fin.natAdd k j)) (ζ j)))) :=
  Integrable.fintype_prod (f := fun j (z : ℂ) =>
    phi (σ (Fin.natAdd k j)) z * (starRingEnd ℂ) (phi (τ (Fin.natAdd k j)) z))
    (fun _ => integrable_phi_mul_conj _ _)

lemma integral_tail_term {k n : ℕ} (σ τ : Perm (Fin (k + n))) :
    ∫ ζ : Fin n → ℂ, ∏ j : Fin n, (phi (σ (Fin.natAdd k j)) (ζ j) *
      (starRingEnd ℂ) (phi (τ (Fin.natAdd k j)) (ζ j))) = if TailEq σ τ then 1 else 0 := by
  classical
  rw [integral_fintype_prod_volume_eq_prod (fun j (z : ℂ) =>
    phi (σ (Fin.natAdd k j)) z * (starRingEnd ℂ) (phi (τ (Fin.natAdd k j)) z))]
  simp_rw [phi_orthonormal]
  by_cases h : TailEq σ τ
  · simp only [h, ite_true]
    refine Finset.prod_eq_one fun j _ => ?_
    simp [h j]
  · simp only [h, ite_false]
    obtain ⟨j, hj⟩ : ∃ j, σ (Fin.natAdd k j) ≠ τ (Fin.natAdd k j) := by
      by_contra hc
      exact h fun j => by by_contra hne; exact hc ⟨j, hne⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp only [Fin.val_inj]
    simp [hj]

/-- **Slater form of the partial integral**: for every `p`,
`∫ dζ |det Φ(p ⧺ ζ)|² = Σ_{σ,τ: tails agree} ε_σ ε_τ a_σ(p) conj(a_τ(p))` (complex-valued). -/
theorem integral_det_Phi_append_sq {k n : ℕ} (p : Fin k → ℂ) :
    ∫ ζ : Fin n → ℂ, (Phi (Fin.append p ζ)).det * (starRingEnd ℂ) (Phi (Fin.append p ζ)).det =
      slater k n p := by
  classical
  simp_rw [det_Phi_append_sq]
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ =>
    (integrable_tail_term σ τ).const_mul _))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ (fun τ _ => (integrable_tail_term σ τ).const_mul _)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [integral_const_mul, integral_tail_term]
  by_cases h : TailEq σ τ <;> simp [h]

/-! ## Step 5: `rhoK` in terms of the Slater sum -/

lemma normsq_eq_det_mul_conj {m : ℕ} (x : Fin m → ℂ) :
    (((‖(Phi x).det‖ ^ 2 : ℝ)) : ℂ) = (Phi x).det * (starRingEnd ℂ) (Phi x).det := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma integrable_det_Phi_append_sq {k n : ℕ} (p : Fin k → ℂ) :
    Integrable (fun ζ : Fin n → ℂ =>
      (Phi (Fin.append p ζ)).det * (starRingEnd ℂ) (Phi (Fin.append p ζ)).det) := by
  simp_rw [det_Phi_append_sq]
  exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ =>
    (integrable_tail_term σ τ).const_mul _

lemma integrable_normsq_append {k n : ℕ} (p : Fin k → ℂ) :
    Integrable (fun ζ : Fin n → ℂ => ‖(Phi (Fin.append p ζ)).det‖ ^ 2) := by
  have h := (integrable_det_Phi_append_sq (n := n) p).re
  convert h using 2 with ζ
  rw [← normsq_eq_det_mul_conj]
  exact (Complex.ofReal_re _).symm

lemma integral_normsq_append {k n : ℕ} (p : Fin k → ℂ) :
    ∫ ζ : Fin n → ℂ, ‖(Phi (Fin.append p ζ)).det‖ ^ 2 = (slater k n p).re := by
  have h := integral_det_Phi_append_sq (n := n) p
  have e : ∀ ζ : Fin n → ℂ, (Phi (Fin.append p ζ)).det * (starRingEnd ℂ) (Phi (Fin.append p ζ)).det =
      ((‖(Phi (Fin.append p ζ)).det‖ ^ 2 : ℝ) : ℂ) := fun ζ => (normsq_eq_det_mul_conj _).symm
  simp_rw [e] at h
  rw [integral_complex_ofReal] at h
  rw [← h, Complex.ofReal_re]

lemma Zfin_eq_const_mul (N : ℕ) :
    Zfin N = (N.factorial : ℝ) * (Real.pi ^ N * ∏ j : Fin N, (j.val.factorial : ℝ)) := by
  rw [Zfin_eq, Fin.prod_univ_eq_prod_range (fun j => (j.factorial : ℝ)) N]; ring

/-- **The `k`-point density in Slater form**:
`ρ_{k,N}(p) = (1/n!) · Re Σ_{σ,τ : tails agree} ε_σ ε_τ a_σ(p) conj a_τ(p)`, `N = k + n`. -/
theorem rhoK_eq_slater (k n : ℕ) (p : Fin k → ℂ) :
    rhoK k n p = ENNReal.ofReal ((slater k n p).re / (n.factorial : ℝ)) := by
  unfold rhoK campbellDensity
  have hc : 0 < Real.pi ^ (k + n) * ∏ j : Fin (k + n), (j.val.factorial : ℝ) :=
    mul_pos (pow_pos Real.pi_pos _) (Finset.prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos _)
  have hNf : (0 : ℝ) < (k + n).factorial := by exact_mod_cast Nat.factorial_pos (k + n)
  have hZ : 0 < Zfin (k + n) := by rw [Zfin_eq_const_mul]; positivity
  have hpt : ∀ ζ : Fin n → ℂ,
      ENNReal.ofReal (Zfin (k + n))⁻¹ * ENNReal.ofReal (wt (Fin.append p ζ)) =
        ENNReal.ofReal (‖(Phi (Fin.append p ζ)).det‖ ^ 2 / ((k + n).factorial : ℝ)) := by
    intro ζ
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), wt_eq_det_sq, Zfin_eq_const_mul]
    congr 1
    field_simp
  have hmul : ∀ ζ : Fin n → ℂ,
      (((k + n).descFactorial k : ℝ≥0∞) * ENNReal.ofReal (Zfin (k + n))⁻¹ * ENNReal.ofReal (wt (Fin.append p ζ))) =
        ((k + n).descFactorial k : ℝ≥0∞) *
          ENNReal.ofReal (‖(Phi (Fin.append p ζ)).det‖ ^ 2 / ((k + n).factorial : ℝ)) := fun ζ => by
    rw [mul_assoc, hpt]
  simp_rw [hmul]
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  have hint : Integrable (fun ζ : Fin n → ℂ => ‖(Phi (Fin.append p ζ)).det‖ ^ 2 / ((k + n).factorial : ℝ)) :=
    (integrable_normsq_append p).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ζ => by positivity),
    integral_div, integral_normsq_append]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  have h1 : (n.factorial : ℝ) * ((k + n).descFactorial k : ℝ) = (k + n).factorial := by
    have h := Nat.factorial_mul_descFactorial (Nat.le_add_right k n)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have hnf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  field_simp
  rw [← h1]; ring

/-! ## Step 6: identification with `det K_N` in special cases -/

/-- The kernel determinant as `det Φ · conj det Φ` when the family has `N` points. -/
lemma det_Kfin_square {N : ℕ} (p : Fin N → ℂ) :
    (Matrix.of fun i j => Kfin N (p i) (p j)).det =
      (Phi p).det * (starRingEnd ℂ) (Phi p).det := by
  rw [Kfin_gram]
  have : (Matrix.of fun (i : Fin N) (j : Fin N) => phi j (p i)) = Phi p := rfl
  rw [this, Matrix.det_mul, Matrix.det_conjTranspose]
  rfl

/-- **`k = N` (no integration):** `ρ_{N,N}(p) = det [K_N(p_i,p_j)]`. -/
theorem rhoK_zero_right (k : ℕ) (p : Fin k → ℂ) :
    rhoK k 0 p = ENNReal.ofReal ((Matrix.of fun i j => Kfin (k + 0) (p i) (p j)).det.re) := by
  rw [rhoK_eq_slater]
  have hD := det_Phi_append_sq (n := 0) p (fun j => j.elim0)
  have hS : slater k 0 p = (Phi (Fin.append p (fun j : Fin 0 => j.elim0))).det *
      (starRingEnd ℂ) (Phi (Fin.append p (fun j : Fin 0 => j.elim0))).det := by
    rw [hD]
    unfold slater
    simp [TailEq]
  have hA : Fin.append p (fun j : Fin 0 => (j.elim0 : ℂ)) = p := Fin.append_right_nil _ _ rfl
  rw [hS, hA]
  show _ = ENNReal.ofReal ((Matrix.of fun i j => Kfin k (p i) (p j)).det.re)
  rw [det_Kfin_square]
  simp

lemma tailEq_zero_iff {n : ℕ} (σ τ : Perm (Fin (0 + n))) : TailEq σ τ ↔ σ = τ := by
  constructor
  · intro h
    ext i
    have hi : i = Fin.natAdd 0 (⟨i.val, by have := i.2; omega⟩ : Fin n) := Fin.ext (by simp)
    have := h ⟨i.val, by have := i.2; omega⟩
    rw [← hi] at this
    rw [this]
  · intro h j; rw [h]

/-- **`k = 0`: normalisation.**  `ρ_{0,n} = 1 = det` of the empty matrix. -/
theorem rhoK_zero_left (n : ℕ) (p : Fin 0 → ℂ) :
    rhoK 0 n p = ENNReal.ofReal ((Matrix.of fun i j => Kfin (0 + n) (p i) (p j)).det.re) := by
  rw [rhoK_eq_slater]
  have hS : slater 0 n p = (n.factorial : ℂ) := by
    unfold slater
    have h1 : ∀ σ τ : Perm (Fin (0 + n)), (if TailEq σ τ then epsC σ * epsC τ * headProd σ p *
        (starRingEnd ℂ) (headProd τ p) else 0) = if σ = τ then 1 else 0 := by
      intro σ τ
      by_cases h : σ = τ
      · subst h
        simp [tailEq_zero_iff, headProd, epsC, sign_sq]
      · have : ¬ TailEq σ τ := fun h' => h ((tailEq_zero_iff σ τ).1 h')
        simp [this, h]
    simp_rw [h1]
    simp [Fintype.card_perm]
  rw [hS]
  have : (Matrix.of fun i j => Kfin (0 + n) (p i) (p j)).det = 1 := Matrix.det_isEmpty
  rw [this]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  simp [hn]

/-! ### `k = 1`: the one-point function -/

/-- Counting: `|α| · Σ_σ f(σ a) = |α|! · Σ_j f(j)`. -/
lemma card_mul_sum_perm_eval {α : Type*} [Fintype α] [DecidableEq α] (a : α) (f : α → ℂ) :
    (Fintype.card α : ℂ) * ∑ σ : Perm α, f (σ a) =
      (Fintype.card α).factorial * ∑ j : α, f j := by
  have h1 : ∀ b : α, ∑ σ : Perm α, f (σ b) = ∑ σ : Perm α, f (σ a) := by
    intro b
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap a b))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Equiv.Perm.mul_apply]
  have h2 : (Fintype.card α : ℂ) * ∑ σ : Perm α, f (σ a) = ∑ b : α, ∑ σ : Perm α, f (σ b) := by
    rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [h2, Finset.sum_comm]
  have h3 : ∀ σ : Perm α, ∑ b : α, f (σ b) = ∑ j : α, f j := fun σ => Equiv.sum_comp σ f
  simp_rw [h3]
  simp [Fintype.card_perm]

lemma tailEq_one {n : ℕ} (σ τ : Perm (Fin (1 + n))) (h : TailEq σ τ) : σ = τ := by
  have hc0 : ((Fin.castAdd n (0 : Fin 1)) : Fin (1 + n)).val = 0 := rfl
  ext i
  by_cases hi : i = Fin.castAdd n (0 : Fin 1)
  · subst hi
    obtain ⟨j, hj⟩ := σ.surjective (τ (Fin.castAdd n 0))
    by_cases hj0 : j = Fin.castAdd n 0
    · rw [← hj, hj0]
    · exfalso
      have hjt : ∃ j' : Fin n, j = Fin.natAdd 1 j' := by
        have hv : 1 ≤ j.val := by
          by_contra hlt
          apply hj0
          ext; simp; omega
        exact ⟨⟨j.val - 1, by have := j.2; omega⟩, Fin.ext (by simp; omega)⟩
      obtain ⟨j', rfl⟩ := hjt
      have := h j'
      rw [hj] at this
      have := τ.injective this.symm
      exact absurd this (by
        intro h'; have := congrArg Fin.val h'; simp at this)
  · have hjt : ∃ j' : Fin n, i = Fin.natAdd 1 j' := by
      have hv : 1 ≤ i.val := by
        by_contra hlt
        apply hi
        ext; simp; omega
      exact ⟨⟨i.val - 1, by have := i.2; omega⟩, Fin.ext (by simp; omega)⟩
    obtain ⟨j', rfl⟩ := hjt
    exact congrArg Fin.val (h j')

/-- The Slater sum for `k = 1`: `n! · Σ_j |φ_j(p_0)|²`. -/
lemma slater_one (n : ℕ) (p : Fin 1 → ℂ) :
    slater 1 n p = (n.factorial : ℂ) * ∑ j : Fin (1 + n), phi j (p 0) * (starRingEnd ℂ) (phi j (p 0)) := by
  have h1 : ∀ σ τ : Perm (Fin (1 + n)), (if TailEq σ τ then epsC σ * epsC τ * headProd σ p *
      (starRingEnd ℂ) (headProd τ p) else 0) =
      if σ = τ then phi (σ (Fin.castAdd n 0)) (p 0) * (starRingEnd ℂ) (phi (σ (Fin.castAdd n 0)) (p 0))
        else 0 := by
    intro σ τ
    by_cases h : σ = τ
    · subst h
      have : TailEq σ σ := fun _ => rfl
      simp only [this, ite_true]
      have e := sign_sq σ
      simp only [headProd, Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero, epsC]
      linear_combination (phi (σ (Fin.castAdd n 0)) (p 0) *
        (starRingEnd ℂ) (phi (σ (Fin.castAdd n 0)) (p 0))) * e
    · have : ¬ TailEq σ τ := fun h' => h (tailEq_one σ τ h')
      simp [this, h]
  unfold slater
  simp_rw [h1]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have := card_mul_sum_perm_eval (Fin.castAdd n (0 : Fin 1))
    (fun j : Fin (1 + n) => phi j (p 0) * (starRingEnd ℂ) (phi j (p 0)))
  have hcard : ((Fintype.card (Fin (1 + n)) : ℕ) : ℂ) = ((1 + n : ℕ) : ℂ) := by simp
  rw [Fintype.card_fin] at this
  have hf : ((1 + n).factorial : ℂ) = ((1 + n : ℕ) : ℂ) * (n.factorial : ℂ) := by
    rw [show 1 + n = n + 1 by ring, Nat.factorial_succ]; push_cast; ring
  rw [hf] at this
  have hne : ((1 + n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 1 + n ≠ 0)
  have := mul_left_cancel₀ hne (by rw [this]; ring :
    ((1 + n : ℕ) : ℂ) * ∑ σ : Perm (Fin (1 + n)),
      phi (σ (Fin.castAdd n 0)) (p 0) * (starRingEnd ℂ) (phi (σ (Fin.castAdd n 0)) (p 0)) =
    ((1 + n : ℕ) : ℂ) * ((n.factorial : ℂ) * ∑ j : Fin (1 + n), phi j (p 0) * (starRingEnd ℂ) (phi j (p 0))))
  exact this

/-- **`k = 1`**: `ρ_{1,N}(z) = K_N(z,z)` for `N = 1 + n`. -/
theorem rhoK_one (n : ℕ) (p : Fin 1 → ℂ) :
    rhoK 1 n p = ENNReal.ofReal ((Matrix.of fun i j => Kfin (1 + n) (p i) (p j)).det.re) := by
  rw [rhoK_eq_slater, slater_one]
  have hK : (Matrix.of fun i j => Kfin (1 + n) (p i) (p j)).det = Kfin (1 + n) (p 0) (p 0) := by
    rw [Matrix.det_unique]; simp
  have hG : Kfin (1 + n) (p 0) (p 0) =
      ∑ j : Fin (1 + n), phi j (p 0) * (starRingEnd ℂ) (phi j (p 0)) := by
    have := congrFun (congrFun (Kfin_gram (1 + n) 1 p) 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def] using this
  rw [hK, hG]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  congr 1
  rw [show ((n.factorial : ℂ) * ∑ j : Fin (1 + n), phi j (p 0) * (starRingEnd ℂ) (phi j (p 0))).re =
    (n.factorial : ℝ) * (∑ j : Fin (1 + n), phi j (p 0) * (starRingEnd ℂ) (phi j (p 0))).re by
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]]
  field_simp

end
end Ginibre.Finite.Gaudin
