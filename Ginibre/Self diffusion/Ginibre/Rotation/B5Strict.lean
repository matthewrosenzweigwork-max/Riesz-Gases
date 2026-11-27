import Ginibre.Rotation.Basic
import Ginibre.Rotation.Speed



















namespace Ginibre.Rotation.B5Strict

open Matrix

noncomputable section

/-! ### Strict radius on the open input ball -/

/-- Sum of squared centred coordinates is strictly below `12 L²` on the open ball. -/
lemma sum_norm_sq_lt_twelve (L : ℝ) (a : ℂ) (p : Fin 3 → ℂ)
    (hp : ∀ j, ‖p j - a‖ < 2 * L) : ∑ j : Fin 3, ‖p j - a‖ ^ 2 < 12 * L ^ 2 := by
  have h : ∀ j, ‖p j - a‖ ^ 2 < 4 * L ^ 2 := fun j => by
    nlinarith [norm_nonneg (p j - a), hp j]
  simp only [Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

/-- B5 strict radius (open input): `‖(O_s p)_j - a‖ < 2√3 L` for every `s` and `j`. -/
theorem rot_dist_lt_two_sqrt3 (L : ℝ) (a : ℂ) (p : Fin 3 → ℂ)
    (hp : ∀ j, ‖p j - a‖ < 2 * L) (s : ℝ) (j : Fin 3) :
    ‖rot s p j - a‖ < 2 * Real.sqrt 3 * L := by
  have hL : 0 < L := by linarith [norm_nonneg (p 0 - a), hp 0]
  have hnn : 0 ≤ 2 * Real.sqrt 3 * L :=
    mul_nonneg (mul_nonneg (by norm_num) sqrt3_pos.le) hL.le
  have h12 : (2 * Real.sqrt 3 * L) ^ 2 = 12 * L ^ 2 := by
    calc (2 * Real.sqrt 3 * L) ^ 2 = 4 * Real.sqrt 3 ^ 2 * L ^ 2 := by ring
      _ = 12 * L ^ 2 := by rw [sqrt3_sq]; ring
  have hsq : ‖rot s p j - a‖ ^ 2 < (2 * Real.sqrt 3 * L) ^ 2 := by
    rw [h12]
    have hle : ‖rot s p j - a‖ ^ 2 ≤ ∑ k : Fin 3, ‖rot s p k - a‖ ^ 2 :=
      norm_sq_le_sum (fun k => rot s p k - a) j
    rw [rot_sum_norm_sq_sub] at hle
    exact lt_of_le_of_lt hle (sum_norm_sq_lt_twelve L a p hp)
  exact lt_of_pow_lt_pow_left₀ 2 hnn hsq

/-- Strict radius below `4L` on the open input ball. -/
theorem rot_dist_lt_four (L : ℝ) (a : ℂ) (p : Fin 3 → ℂ)
    (hp : ∀ j, ‖p j - a‖ < 2 * L) (s : ℝ) (j : Fin 3) :
    ‖rot s p j - a‖ < 4 * L := by
  have hL : 0 < L := by linarith [norm_nonneg (p 0 - a), hp 0]
  exact (rot_dist_lt_two_sqrt3 L a p hp s j).trans (mul_lt_mul_of_pos_right two_sqrt3_lt_four hL)

/-- The node's chain on the open input ball: `|O_s p - a·1|_j < 2√3 L < 4L`. -/
theorem rot_dist_lt_chain (L : ℝ) (a : ℂ) (p : Fin 3 → ℂ)
    (hp : ∀ j, ‖p j - a‖ < 2 * L) (s : ℝ) (j : Fin 3) :
    ‖rot s p j - a‖ < 2 * Real.sqrt 3 * L ∧ 2 * Real.sqrt 3 * L < 4 * L := by
  have hL : 0 < L := by linarith [norm_nonneg (p 0 - a), hp 0]
  exact ⟨rot_dist_lt_two_sqrt3 L a p hp s j, mul_lt_mul_of_pos_right two_sqrt3_lt_four hL⟩

/-! ### Derivative bounds -/

/-- Per-coordinate speed in the node's form: `‖∂_s (O_s p)_j‖ ≤ 4L` on the closed input ball. -/
theorem rot_deriv_le_four (L : ℝ) (a : ℂ) (p : Fin 3 → ℂ)
    (hp : ∀ j, ‖p j - a‖ ≤ 2 * L) (s : ℝ) (j : Fin 3) :
    ‖deriv (fun u : ℝ => rot u p j) s‖ ≤ 4 * L := by
  have hL : 0 ≤ L := by linarith [norm_nonneg (p 0 - a), hp 0]
  exact (rot_deriv_le L hL a p hp s j).trans (mul_le_mul_of_nonneg_right two_sqrt3_lt_four.le hL)

/-- B5 relative speed (closed input ball): `‖∂_s ((O_s p)_j - (O_s p)_k)‖ ≤ 8L`. -/
theorem rot_relative_deriv_le_eight (L : ℝ) (a : ℂ) (p : Fin 3 → ℂ)
    (hp : ∀ j, ‖p j - a‖ ≤ 2 * L) (s : ℝ) (j k : Fin 3) :
    ‖deriv (fun u : ℝ => rot u p j - rot u p k) s‖ ≤ 8 * L := by
  have hd : deriv (fun u : ℝ => rot u p j - rot u p k) s =
      deriv (fun u : ℝ => rot u p j) s - deriv (fun u : ℝ => rot u p k) s :=
    deriv_sub (hasDerivAt_rot p j s).differentiableAt (hasDerivAt_rot p k s).differentiableAt
  rw [hd]
  calc ‖deriv (fun u : ℝ => rot u p j) s - deriv (fun u : ℝ => rot u p k) s‖
      ≤ ‖deriv (fun u : ℝ => rot u p j) s‖ + ‖deriv (fun u : ℝ => rot u p k) s‖ :=
        norm_sub_le _ _
    _ ≤ 4 * L + 4 * L :=
        add_le_add (rot_deriv_le_four L a p hp s j) (rot_deriv_le_four L a p hp s k)
    _ = 8 * L := by ring

/-- B5 relative speed on the open input ball `‖p_k - a‖ < 2L`: `‖∂_s ((O_s p)_j - (O_s p)_k)‖ ≤ 8L`. -/
theorem rot_relative_deriv_le_eight_open (L : ℝ) (a : ℂ) (p : Fin 3 → ℂ)
    (hp : ∀ j, ‖p j - a‖ < 2 * L) (s : ℝ) (j k : Fin 3) :
    ‖deriv (fun u : ℝ => rot u p j - rot u p k) s‖ ≤ 8 * L :=
  rot_relative_deriv_le_eight L a p (fun i => (hp i).le) s j k

/-! ### Literal decomposition `O_s = P + cos s · Q + sin s · S` -/

/-- `P = (1/3) J` with `J` the all-ones matrix. -/
def Pmat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3]

/-- `Q = I - P`. -/
def Qmat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 / 3, -1 / 3, -1 / 3; -1 / 3, 2 / 3, -1 / 3; -1 / 3, -1 / 3, 2 / 3]

/-- `S = (1/√3) [[0,1,-1],[-1,0,1],[1,-1,0]]`, the skew generator. -/
def Smat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1 / Real.sqrt 3, -1 / Real.sqrt 3;
     -1 / Real.sqrt 3, 0, 1 / Real.sqrt 3;
     1 / Real.sqrt 3, -1 / Real.sqrt 3, 0]

/-- B5 literal form: `O_s = P + cos s · Q + sin s · S` (entrywise, against `rotMat`). -/
theorem rotMat_decomp (s : ℝ) : rotMat s = Pmat + Real.cos s • Qmat + Real.sin s • Smat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Pmat, Qmat, Smat, c0, cp, cm, Matrix.add_apply] <;>
    ring

end

end Ginibre.Rotation.B5Strict
