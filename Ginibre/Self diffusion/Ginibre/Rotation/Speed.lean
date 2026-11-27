import Ginibre.Rotation.Basic










namespace Ginibre.Rotation

noncomputable section

/-- The generator `S` of the rotation family: `(S x)_j = (x_{j+1} - x_{j+2}) / √3`. -/
def Sop (x : Fin 3 → ℂ) : Fin 3 → ℂ := fun j => (x (j + 1) - x (j + 2)) / (Real.sqrt 3 : ℂ)

lemma Sop_apply (x : Fin 3 → ℂ) (j : Fin 3) :
    Sop x j = (x (j + 1) - x (j + 2)) / (Real.sqrt 3 : ℂ) := rfl

/-- The speed identity in terms of `Sop`: `d/ds (O_s p)_j = (S (O_s p))_j`. -/
theorem hasDerivAt_rot_Sop (p : Fin 3 → ℂ) (j : Fin 3) (s : ℝ) :
    HasDerivAt (fun u : ℝ => rot u p j) (Sop (rot s p) j) s :=
  hasDerivAt_rot p j s

/-- L6(b): `‖S x‖² = ‖x‖² - |Σ_j x_j|²/3`, for the l² norm on `ℂ³` written as a sum. -/
theorem sum_norm_sq_Sop (x : Fin 3 → ℂ) :
    ∑ j : Fin 3, ‖Sop x j‖ ^ 2 = ∑ j : Fin 3, ‖x j‖ ^ 2 - ‖∑ j : Fin 3, x j‖ ^ 2 / 3 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sqrt3_pos.ne'
  have hn : ‖((Real.sqrt 3 : ℝ) : ℂ)‖ ^ 2 = 3 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact sqrt3_sq
  have e1 : ((1 : Fin 3) + 1) = 2 := by decide
  have e2 : ((1 : Fin 3) + 2) = 0 := by decide
  have e3 : ((2 : Fin 3) + 1) = 0 := by decide
  have e4 : ((2 : Fin 3) + 2) = 1 := by decide
  have e5 : ((0 : Fin 3) + 1) = 1 := by decide
  have e6 : ((0 : Fin 3) + 2) = 2 := by decide
  simp only [Fin.sum_univ_three, Sop_apply, e1, e2, e3, e4, e5, e6, norm_div, div_pow, hn,
    Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im]
  ring

/-- Consequence of L6(b): `‖S x‖² ≤ ‖x‖²`. -/
theorem sum_norm_sq_Sop_le (x : Fin 3 → ℂ) :
    ∑ j : Fin 3, ‖Sop x j‖ ^ 2 ≤ ∑ j : Fin 3, ‖x j‖ ^ 2 := by
  rw [sum_norm_sq_Sop]
  have : 0 ≤ ‖∑ j : Fin 3, x j‖ ^ 2 / 3 := by positivity
  linarith

/-- Each coordinate is bounded by the l² norm (squared form). -/
lemma norm_sq_le_sum (x : Fin 3 → ℂ) (j : Fin 3) : ‖x j‖ ^ 2 ≤ ∑ k : Fin 3, ‖x k‖ ^ 2 :=
  Finset.single_le_sum (f := fun k => ‖x k‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ j)

/-- From `r² ≤ 12 L²` get `r ≤ 2√3 L` (for `r, L ≥ 0`). -/
lemma le_two_sqrt3_mul (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L) (h : r ^ 2 ≤ 12 * L ^ 2) :
    r ≤ 2 * Real.sqrt 3 * L := by
  have h12 : (2 * Real.sqrt 3 * L) ^ 2 = 12 * L ^ 2 := by
    have := sqrt3_sq
    calc (2 * Real.sqrt 3 * L) ^ 2 = 4 * Real.sqrt 3 ^ 2 * L ^ 2 := by ring
      _ = 12 * L ^ 2 := by rw [this]; ring
  have hnn : 0 ≤ 2 * Real.sqrt 3 * L := by positivity
  exact (sq_le_sq₀ hr hnn).1 (by rw [h12]; exact h)

/-- `∑_j ‖p_j - a‖² ≤ 12 L²` when every `‖p_j - a‖ ≤ 2L`. -/
lemma sum_norm_sq_le_twelve (L : ℝ) (a : ℂ) (p : Fin 3 → ℂ)
    (hp : ∀ j, ‖p j - a‖ ≤ 2 * L) : ∑ j : Fin 3, ‖p j - a‖ ^ 2 ≤ 12 * L ^ 2 := by
  have h : ∀ j, ‖p j - a‖ ^ 2 ≤ 4 * L ^ 2 := fun j => by
    have := pow_le_pow_left₀ (norm_nonneg _) (hp j) 2
    nlinarith
  simp only [Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

/-- L6(c): the squared l² norm of `O_s p - a·1` equals that of `p - a·1`, hence is `≤ 12 L²`. -/
lemma rot_sum_norm_sq_le_twelve (L : ℝ) (a : ℂ) (p : Fin 3 → ℂ)
    (hp : ∀ j, ‖p j - a‖ ≤ 2 * L) (s : ℝ) :
    ∑ j : Fin 3, ‖rot s p j - a‖ ^ 2 ≤ 12 * L ^ 2 := by
  rw [rot_sum_norm_sq_sub]; exact sum_norm_sq_le_twelve L a p hp

/-- L6(d), position bound: if `|p_j - a| ≤ 2L` for all `j` then `|p'_j - a| ≤ 2√3 L`
for every `s` and `j`, where `p' = O_s p`. -/
theorem rot_dist_le (L : ℝ) (hL : 0 ≤ L) (a : ℂ) (p : Fin 3 → ℂ)
    (hp : ∀ j, ‖p j - a‖ ≤ 2 * L) (s : ℝ) (j : Fin 3) :
    ‖rot s p j - a‖ ≤ 2 * Real.sqrt 3 * L :=
  le_two_sqrt3_mul _ L (norm_nonneg _) hL
    ((norm_sq_le_sum (fun k => rot s p k - a) j).trans (rot_sum_norm_sq_le_twelve L a p hp s))

/-- L6(d), speed bound, explicit form: `|(p'_{j+1} - p'_{j+2})/√3| ≤ 2√3 L`. -/
theorem rot_speed_le (L : ℝ) (hL : 0 ≤ L) (a : ℂ) (p : Fin 3 → ℂ)
    (hp : ∀ j, ‖p j - a‖ ≤ 2 * L) (s : ℝ) (j : Fin 3) :
    ‖(rot s p (j + 1) - rot s p (j + 2)) / (Real.sqrt 3 : ℂ)‖ ≤ 2 * Real.sqrt 3 * L := by
  have hS : ∀ k, Sop (rot s p) k = Sop (fun m => rot s p m - a) k := fun k => by
    simp only [Sop_apply]; congr 1; ring
  have h1 : ‖Sop (rot s p) j‖ ^ 2 ≤ 12 * L ^ 2 := by
    calc ‖Sop (rot s p) j‖ ^ 2 ≤ ∑ k : Fin 3, ‖Sop (rot s p) k‖ ^ 2 :=
          norm_sq_le_sum (Sop (rot s p)) j
      _ = ∑ k : Fin 3, ‖Sop (fun m => rot s p m - a) k‖ ^ 2 := by simp only [hS]
      _ ≤ ∑ k : Fin 3, ‖rot s p k - a‖ ^ 2 := sum_norm_sq_Sop_le _
      _ ≤ 12 * L ^ 2 := rot_sum_norm_sq_le_twelve L a p hp s
  exact le_two_sqrt3_mul _ L (norm_nonneg _) hL h1

/-- L6(d), speed bound for the derivative: `|∂_s p'_j(s)| ≤ 2√3 L`. -/
theorem rot_deriv_le (L : ℝ) (hL : 0 ≤ L) (a : ℂ) (p : Fin 3 → ℂ)
    (hp : ∀ j, ‖p j - a‖ ≤ 2 * L) (s : ℝ) (j : Fin 3) :
    ‖deriv (fun u : ℝ => rot u p j) s‖ ≤ 2 * Real.sqrt 3 * L := by
  rw [(hasDerivAt_rot p j s).deriv]
  exact rot_speed_le L hL a p hp s j

/-- The `√3`-version with `4L` as the final bound (`2√3 < 4`): `|p'_j - a| ≤ 4L`. -/
lemma two_sqrt3_lt_four : 2 * Real.sqrt 3 < 4 := by
  nlinarith [sqrt3_sq, sqrt3_pos]

theorem rot_dist_le_four (L : ℝ) (hL : 0 ≤ L) (a : ℂ) (p : Fin 3 → ℂ)
    (hp : ∀ j, ‖p j - a‖ ≤ 2 * L) (s : ℝ) (j : Fin 3) :
    ‖rot s p j - a‖ ≤ 4 * L :=
  (rot_dist_le L hL a p hp s j).trans (by nlinarith [two_sqrt3_lt_four])

end

end Ginibre.Rotation
