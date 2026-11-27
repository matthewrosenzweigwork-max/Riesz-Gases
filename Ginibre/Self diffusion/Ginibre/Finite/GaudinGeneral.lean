import Ginibre.Finite.Gaudin
import Ginibre.Det.CauchyBinet














namespace Ginibre.Finite.GaudinGeneral

open Matrix
open Ginibre.Finite Ginibre.Finite.Gaudin

/-- **Slater sum = `n!` times the kernel determinant**, for every `k, n`. -/
theorem slater_eq_det_Kfin (k n : ℕ) (p : Fin k → ℂ) :
    slater k n p =
      (n.factorial : ℂ) * (Matrix.of fun i j : Fin k => Kfin (k + n) (p i) (p j)).det := by
  have h := Ginibre.Det.CauchyBinet.slaterCB_eq
    (Matrix.of fun (i : Fin k) (j : Fin (k + n)) => phi j (p i))
  rw [← Kfin_gram] at h
  exact h

/-- **General Gaudin identity**: `ρ_{k,N}(p) = det [K_N(p_i,p_j)]` (real part, `N = k + n`),
for every `k`, `n` and `p`. -/
theorem rhoK_eq_det_Kfin (k n : ℕ) (p : Fin k → ℂ) :
    rhoK k n p =
      ENNReal.ofReal ((Matrix.of fun i j : Fin k => Kfin (k + n) (p i) (p j)).det.re) := by
  rw [rhoK_eq_slater, slater_eq_det_Kfin]
  congr 1
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [show ((n.factorial : ℂ) * (Matrix.of fun i j : Fin k => Kfin (k + n) (p i) (p j)).det).re =
      (n.factorial : ℝ) * (Matrix.of fun i j : Fin k => Kfin (k + n) (p i) (p j)).det.re by
    simp [Complex.mul_re]]
  field_simp

/-- **Hadamard-type bound for the finite correlation functions**: `ρ_{k,N}(p) ≤ π^{-k}`. -/
theorem rhoK_le_pow (k n : ℕ) (p : Fin k → ℂ) :
    rhoK k n p ≤ ENNReal.ofReal Real.pi⁻¹ ^ k := by
  rw [rhoK_eq_det_Kfin, ← ENNReal.ofReal_pow (inv_nonneg.2 Real.pi_pos.le)]
  exact ENNReal.ofReal_le_ofReal (det_Kfin_le (k + n) k p).2

/-- The hypothesis `hrho` of `FactExp` (`prod_one_add_le`, `exp_moment_le`, `weighted_count_markov`,
`count_product_bound`) with `ρ = π⁻¹`, in exactly the form they expect. -/
theorem hrho_pi : ∀ (k n : ℕ) (p : Fin k → ℂ), rhoK k n p ≤ ENNReal.ofReal Real.pi⁻¹ ^ k :=
  rhoK_le_pow

/-- The same with `ρ = 1/π`. -/
theorem hrho_one_div_pi : ∀ (k n : ℕ) (p : Fin k → ℂ), rhoK k n p ≤ ENNReal.ofReal (1 / Real.pi) ^ k := by
  intro k n p
  rw [one_div]
  exact rhoK_le_pow k n p

end Ginibre.Finite.GaudinGeneral
