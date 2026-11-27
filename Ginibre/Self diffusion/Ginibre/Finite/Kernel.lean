import Ginibre.Det.Hadamard
import Ginibre.Finite.Law

namespace Ginibre.Finite

open Matrix ComplexOrder Finset

noncomputable section

/-- The normalised monomial `φ_j(z) = π^{-1/2} e^{-|z|²/2} z^j / √(j!)` (orthonormal for planar area). -/
def phi (j : ℕ) (z : ℂ) : ℂ :=
  (((Real.sqrt Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2) / Real.sqrt (j.factorial) : ℝ) : ℂ) * z ^ j

/-- The finite Ginibre kernel `K_N(z,w) = π⁻¹ e^{-|z|²/2-|w|²/2} Σ_{j<N} (z w̄)^j / j!`. -/
def Kfin (N : ℕ) (z w : ℂ) : ℂ :=
  ((Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (-‖w‖ ^ 2 / 2) : ℝ) : ℂ) *
    ∑ j ∈ range N, (z * (starRingEnd ℂ) w) ^ j / (j.factorial : ℂ)

/-- Each term of the kernel is the product `φ_j(z) conj φ_j(w)`. -/
lemma phi_mul_conj (j : ℕ) (z w : ℂ) :
    phi j z * (starRingEnd ℂ) (phi j w) =
      ((Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (-‖w‖ ^ 2 / 2) : ℝ) : ℂ) *
        ((z * (starRingEnd ℂ) w) ^ j / (j.factorial : ℂ)) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h1 : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
  have h2 : Real.sqrt (j.factorial) * Real.sqrt (j.factorial) = (j.factorial : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hs1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hs2 : Real.sqrt (j.factorial) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos j)).ne'
  have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  unfold phi
  rw [map_mul, Complex.conj_ofReal, map_pow]
  have key : (((Real.sqrt Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2) / Real.sqrt (j.factorial) : ℝ) : ℂ) *
      (((Real.sqrt Real.pi)⁻¹ * Real.exp (-‖w‖ ^ 2 / 2) / Real.sqrt (j.factorial) : ℝ) : ℂ) =
      ((Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (-‖w‖ ^ 2 / 2) : ℝ) : ℂ) *
        ((j.factorial : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    field_simp
    rw [Real.sq_sqrt hpi.le, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc _ = (((Real.sqrt Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2) / Real.sqrt (j.factorial) : ℝ) : ℂ) *
      (((Real.sqrt Real.pi)⁻¹ * Real.exp (-‖w‖ ^ 2 / 2) / Real.sqrt (j.factorial) : ℝ) : ℂ) *
        (z ^ j * (starRingEnd ℂ) w ^ j) := by ring
    _ = _ := by rw [key, mul_pow, div_eq_mul_inv]; ring

/-- `Kfin N` is the Gram matrix `V Vᴴ` of the vectors `(φ_j(p_i))_{j<N}`. -/
lemma Kfin_gram (N k : ℕ) (p : Fin k → ℂ) :
    (Matrix.of fun i j => Kfin N (p i) (p j)) =
      (Matrix.of fun (i : Fin k) (j : Fin N) => phi j (p i)) *
        (Matrix.of fun (i : Fin k) (j : Fin N) => phi j (p i))ᴴ := by
  ext i l
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
  rw [Kfin, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => ((Real.pi⁻¹ *
    Real.exp (-‖p i‖ ^ 2 / 2) * Real.exp (-‖p l‖ ^ 2 / 2) : ℝ) : ℂ) *
      ((p i * (starRingEnd ℂ) (p l)) ^ j / (j.factorial : ℂ)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [phi_mul_conj]

/-- **The finite Ginibre kernel is positive semidefinite on every finite family.** -/
theorem Kfin_posSemidef (N k : ℕ) (p : Fin k → ℂ) :
    (Matrix.of fun i j => Kfin N (p i) (p j)).PosSemidef := by
  rw [Kfin_gram]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- The diagonal of `Kfin N`: `K_N(z,z) = π⁻¹ e^{-|z|²} Σ_{j<N} |z|^{2j}/j!`. -/
lemma Kfin_diag (N : ℕ) (z : ℂ) :
    Kfin N z z = ((Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) *
      ∑ j ∈ range N, (‖z‖ ^ 2) ^ j / (j.factorial : ℝ) : ℝ) : ℂ) := by
  have h1 : z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (-‖z‖ ^ 2 / 2) = Real.exp (-‖z‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold Kfin
  rw [h1]
  push_cast
  have h3 : (Real.exp (-‖z‖ ^ 2) : ℂ) = (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) * (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) := by
    rw [← Complex.ofReal_mul, h2]
  push_cast at h3
  rw [h3]; ring

/-- **Diagonal bound** `K_N(z,z) ≤ 1/π`, in real-part form (and `K_N(z,z)` is real). -/
theorem Kfin_diag_re_le (N : ℕ) (z : ℂ) : (Kfin N z z).re ≤ Real.pi⁻¹ := by
  rw [Kfin_diag, Complex.ofReal_re]
  have hs := Real.sum_le_exp_of_nonneg (sq_nonneg ‖z‖) N
  have he : Real.exp (-‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) = 1 := by rw [← Real.exp_add]; simp
  have hpi : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  have hE : 0 ≤ Real.exp (-‖z‖ ^ 2) := (Real.exp_pos _).le
  calc Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) * ∑ j ∈ range N, (‖z‖ ^ 2) ^ j / (j.factorial : ℝ)
      ≤ Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) := by gcongr
    _ = Real.pi⁻¹ := by rw [mul_assoc, he, mul_one]

/-- **Determinant bound for the finite Ginibre kernel**: `0 ≤ det [K_N(p_i,p_j)]` and
`Re det [K_N(p_i,p_j)] ≤ π^{-k}`. -/
theorem det_Kfin_le (N k : ℕ) (p : Fin k → ℂ) :
    0 ≤ (Matrix.of fun i j => Kfin N (p i) (p j)).det ∧
      (Matrix.of fun i j => Kfin N (p i) (p j)).det.re ≤ (Real.pi⁻¹) ^ k :=
  Ginibre.Det.det_kernel_le (Kfin N) Real.pi⁻¹ (fun k p => Kfin_posSemidef N k p)
    (Kfin_diag_re_le N) k p

/-- Complex-order form: `det [K_N(p_i,p_j)] ≤ π^{-k}`. -/
theorem det_Kfin_le_complex (N k : ℕ) (p : Fin k → ℂ) :
    (Matrix.of fun i j => Kfin N (p i) (p j)).det ≤ (((Real.pi⁻¹) ^ k : ℝ) : ℂ) :=
  Ginibre.Det.det_kernel_le_complex (Kfin N) Real.pi⁻¹ (fun k p => Kfin_posSemidef N k p)
    (Kfin_diag_re_le N) k p

/-! ### The infinite kernel -/

/-- The infinite Ginibre kernel `K(z,w) = π⁻¹ exp(z w̄ - |z|²/2 - |w|²/2)`. -/
def Kinf (z w : ℂ) : ℂ :=
  ((Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (-‖w‖ ^ 2 / 2) : ℝ) : ℂ) *
    Complex.exp (z * (starRingEnd ℂ) w)

/-- `K(z,z) = 1/π`. -/
theorem Kinf_diag (z : ℂ) : Kinf z z = ((Real.pi⁻¹ : ℝ) : ℂ) := by
  have h1 : z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold Kinf
  rw [h1]
  have h2 : (Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (-‖z‖ ^ 2 / 2)) * Real.exp (‖z‖ ^ 2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; simp
  have h3 : Complex.exp ((‖z‖ ^ 2 : ℝ) : ℂ) = ((Real.exp (‖z‖ ^ 2) : ℝ) : ℂ) :=
    (Complex.ofReal_exp _).symm
  rw [h3, ← Complex.ofReal_mul]
  congr 1
  calc Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (‖z‖ ^ 2)
      = Real.pi⁻¹ * ((Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (-‖z‖ ^ 2 / 2)) * Real.exp (‖z‖ ^ 2)) := by
        ring
    _ = Real.pi⁻¹ := by rw [h2, mul_one]

/-- The partial kernels converge to the infinite kernel. -/
theorem Kfin_tendsto (z w : ℂ) :
    Filter.Tendsto (fun N => Kfin N z w) Filter.atTop (nhds (Kinf z w)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (z * (starRingEnd ℂ) w)).tendsto_sum_nat
  rw [← Complex.exp_eq_exp_ℂ] at h
  exact h.const_mul _

/-- **The infinite Ginibre kernel is positive semidefinite on every finite family.** -/
theorem Kinf_posSemidef (k : ℕ) (p : Fin k → ℂ) :
    (Matrix.of fun i j => Kinf (p i) (p j)).PosSemidef := by
  have hT : Filter.Tendsto (fun N => (Matrix.of fun i j => Kfin N (p i) (p j)))
      Filter.atTop (nhds (Matrix.of fun i j => Kinf (p i) (p j))) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact Kfin_tendsto (p i) (p j)
  exact (Matrix.posSemidef_is_closed (n := Fin k) (𝕜 := ℂ)).mem_of_tendsto hT
    (Filter.Eventually.of_forall fun N => Kfin_posSemidef N k p)

/-- Determinant bound for the infinite kernel: `Re det [K(p_i,p_j)] ≤ π^{-k}`, `0 ≤ det`. -/
theorem det_Kinf_le (k : ℕ) (p : Fin k → ℂ) :
    0 ≤ (Matrix.of fun i j => Kinf (p i) (p j)).det ∧
      (Matrix.of fun i j => Kinf (p i) (p j)).det.re ≤ (Real.pi⁻¹) ^ k :=
  Ginibre.Det.det_kernel_le Kinf Real.pi⁻¹ (fun k p => Kinf_posSemidef k p)
    (fun z => by rw [Kinf_diag, Complex.ofReal_re]) k p

end
end Ginibre.Finite
