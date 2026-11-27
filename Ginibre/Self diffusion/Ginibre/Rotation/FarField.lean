import Ginibre.Rotation.Speed










namespace Ginibre.Rotation

noncomputable section

/-- Third-order expansion of `log |1 - u|` for `‖u‖ ≤ 1/3`:
`|log |1-u| + Re (u + u²/2)| ≤ ‖u‖³/2`. -/
lemma abs_log_norm_one_sub_add_le (u : ℂ) (hu : ‖u‖ ≤ 1 / 3) :
    |Real.log ‖1 - u‖ + (u + u ^ 2 / 2).re| ≤ ‖u‖ ^ 3 / 2 := by
  have hu1 : ‖-u‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_sub_logTaylor_le 2 hu1
  have hT : Complex.logTaylor 3 (-u) = -u - u ^ 2 / 2 := by
    simp [Complex.logTaylor, Finset.sum_range_succ]
    ring
  rw [hT, norm_neg] at h
  have hlog : Real.log ‖1 - u‖ = (Complex.log (1 - u)).re := by
    rw [Complex.log_re]
  have hre : Real.log ‖1 - u‖ + (u + u ^ 2 / 2).re =
      (Complex.log (1 + -u) - (-u - u ^ 2 / 2)).re := by
    rw [hlog]
    simp only [Complex.neg_re, Complex.add_re, sub_eq_add_neg]
    ring
  rw [hre]
  have hn : 0 ≤ ‖u‖ := norm_nonneg _
  have hinv : (1 - ‖u‖)⁻¹ ≤ 3 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc |(Complex.log (1 + -u) - (-u - u ^ 2 / 2)).re|
      ≤ ‖Complex.log (1 + -u) - (-u - u ^ 2 / 2)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖u‖ ^ (2 + 1) * (1 - ‖u‖)⁻¹ / ((2 : ℕ) + 1) := h
    _ ≤ ‖u‖ ^ 3 / 2 := by
        have h3 : 0 ≤ ‖u‖ ^ 3 := by positivity
        push_cast
        have : ‖u‖ ^ (2 + 1) * (1 - ‖u‖)⁻¹ ≤ ‖u‖ ^ 3 * (3 / 2) := by
          have := mul_le_mul_of_nonneg_left hinv h3
          simpa using this
        linarith

/-- Per-point expansion: if `‖q - a‖ ≤ 4L` and `‖z - a‖ = r ≥ 12 L`, then with
`u = (q - a)/(z - a)`: `|log|z - q| - log r + Re (u + u²/2)| ≤ (4L/r)³/2`. -/
lemma abs_log_dist_sub_le (L : ℝ) (hL : 0 < L) (a z q : ℂ) (hz : 12 * L ≤ ‖z - a‖)
    (hq : ‖q - a‖ ≤ 4 * L) :
    |Real.log ‖z - q‖ - Real.log ‖z - a‖ +
        (((q - a) / (z - a)) + ((q - a) / (z - a)) ^ 2 / 2).re| ≤
      (4 * L / ‖z - a‖) ^ 3 / 2 := by
  have hr : 0 < ‖z - a‖ := by linarith
  have hw : z - a ≠ 0 := norm_pos_iff.mp hr
  set u : ℂ := (q - a) / (z - a) with hu_def
  have hun : ‖u‖ ≤ 4 * L / ‖z - a‖ := by
    rw [hu_def, norm_div]
    exact div_le_div_of_nonneg_right hq hr.le
  have hx : 4 * L / ‖z - a‖ ≤ 1 / 3 := by
    rw [div_le_iff₀ hr]; linarith
  have hu3 : ‖u‖ ≤ 1 / 3 := hun.trans hx
  have hzq : z - q = (z - a) * (1 - u) := by
    rw [hu_def]; field_simp; ring
  have h1u : ‖1 - u‖ ≠ 0 := by
    intro h
    have : 1 - u = 0 := norm_eq_zero.mp h
    have hu1 : u = 1 := by linear_combination -this
    rw [hu1, norm_one] at hu3
    norm_num at hu3
  have hlog : Real.log ‖z - q‖ = Real.log ‖z - a‖ + Real.log ‖1 - u‖ := by
    rw [hzq, norm_mul, Real.log_mul hr.ne' h1u]
  have key := abs_log_norm_one_sub_add_le u hu3
  have hcube : ‖u‖ ^ 3 ≤ (4 * L / ‖z - a‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hun 3
  rw [hlog]
  have e : Real.log ‖z - a‖ + Real.log ‖1 - u‖ - Real.log ‖z - a‖ + (u + u ^ 2 / 2).re =
      Real.log ‖1 - u‖ + (u + u ^ 2 / 2).re := by ring
  rw [e]
  linarith

/-- The power-sum cancellation in the variables `u = (q - a)/(z - a)`. -/
lemma sum_u_eq (a z : ℂ) (p p' : Fin 3 → ℂ)
    (h1 : ∑ j : Fin 3, (p' j - a) = ∑ j : Fin 3, (p j - a))
    (h2 : ∑ j : Fin 3, (p' j - a) ^ 2 = ∑ j : Fin 3, (p j - a) ^ 2) :
    ∑ j : Fin 3, (((p' j - a) / (z - a)) + ((p' j - a) / (z - a)) ^ 2 / 2) =
      ∑ j : Fin 3, (((p j - a) / (z - a)) + ((p j - a) / (z - a)) ^ 2 / 2) := by
  simp only [Fin.sum_univ_three] at h1 h2 ⊢
  simp only [div_eq_mul_inv]
  generalize (z - a)⁻¹ = t
  linear_combination t * h1 + (t ^ 2 / 2) * h2

/-- **Far-field per-atom estimate (F1, general form).**  If `|z - a| ≥ 12 L`, all
`|p_j - a|, |p'_j - a| ≤ 4L`, and `p, p'` have the same first and second centred power sums, then
`|Σ_j (log|z - p'_j| - log|z - p_j|)| ≤ 192 L³ |z - a|⁻³`. -/
theorem far_field_general (L : ℝ) (hL : 0 < L) (a z : ℂ) (p p' : Fin 3 → ℂ)
    (hz : 12 * L ≤ ‖z - a‖) (hp : ∀ j, ‖p j - a‖ ≤ 4 * L) (hp' : ∀ j, ‖p' j - a‖ ≤ 4 * L)
    (h1 : ∑ j : Fin 3, (p' j - a) = ∑ j : Fin 3, (p j - a))
    (h2 : ∑ j : Fin 3, (p' j - a) ^ 2 = ∑ j : Fin 3, (p j - a) ^ 2) :
    |∑ j : Fin 3, (Real.log ‖z - p' j‖ - Real.log ‖z - p j‖)| ≤
      192 * L ^ 3 * (‖z - a‖ ^ 3)⁻¹ := by
  have hr : 0 < ‖z - a‖ := by linarith
  have hsum := sum_u_eq a z p p' h1 h2
  have hre := congrArg Complex.re hsum
  simp only [Complex.re_sum] at hre
  simp only [Fin.sum_univ_three] at hre ⊢
  have b := fun j => abs_log_dist_sub_le L hL a z (p j) hz (hp j)
  have b' := fun j => abs_log_dist_sub_le L hL a z (p' j) hz (hp' j)
  set X := (4 * L / ‖z - a‖) ^ 3 / 2 with hX
  have hXv : 6 * X = 192 * L ^ 3 * (‖z - a‖ ^ 3)⁻¹ := by
    rw [hX, div_pow, inv_eq_one_div]; field_simp; ring
  rw [← hXv]
  rw [abs_le]
  have b0 := abs_le.mp (b 0); have b1 := abs_le.mp (b 1); have b2 := abs_le.mp (b 2)
  have c0 := abs_le.mp (b' 0); have c1 := abs_le.mp (b' 1); have c2 := abs_le.mp (b' 2)
  constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, c0.1, c0.2, c1.1, c1.2, c2.1, c2.2]

/-- **Far-field per-atom estimate (F1) for the rotation family.**  If `|z - a| ≥ 12 L` and all
`|p_j - a|, |p'_j - a| ≤ 4L` where `p' = O_s p`, then
`|Σ_j (log|z - p'_j| - log|z - p_j|)| ≤ 192 L³ |z - a|⁻³`. -/
theorem far_field (L : ℝ) (hL : 0 < L) (a z : ℂ) (p : Fin 3 → ℂ) (s : ℝ)
    (hz : 12 * L ≤ ‖z - a‖) (hp : ∀ j, ‖p j - a‖ ≤ 4 * L)
    (hp' : ∀ j, ‖rot s p j - a‖ ≤ 4 * L) :
    |∑ j : Fin 3, (Real.log ‖z - rot s p j‖ - Real.log ‖z - p j‖)| ≤
      192 * L ^ 3 * (‖z - a‖ ^ 3)⁻¹ :=
  far_field_general L hL a z p (rot s p) hz hp hp' (rot_sum_sub s p a) (rot_sum_sq_sub s p a)

/-- The same with the good-site hypothesis `|p_j - a| ≤ 2L` only (the bound on `p'` is supplied by
`rot_dist_le_four`, L6(d)). -/
theorem far_field_of_two (L : ℝ) (hL : 0 < L) (a z : ℂ) (p : Fin 3 → ℂ) (s : ℝ)
    (hz : 12 * L ≤ ‖z - a‖) (hp : ∀ j, ‖p j - a‖ ≤ 2 * L) :
    |∑ j : Fin 3, (Real.log ‖z - rot s p j‖ - Real.log ‖z - p j‖)| ≤
      192 * L ^ 3 * (‖z - a‖ ^ 3)⁻¹ :=
  far_field L hL a z p s hz (fun j => (hp j).trans (by linarith))
    (rot_dist_le_four L hL.le a p hp s)

end

end Ginibre.Rotation
