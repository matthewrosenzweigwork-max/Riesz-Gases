import Ginibre.Finite.Weight
import Ginibre.Rotation.FarField

namespace Ginibre.Finite

open Finset Ginibre.Rotation

noncomputable section

/-- The weight `w_a(z) = (1 + |z - a|/L)^{-3}`. -/
def wa (L : ℝ) (a z : ℂ) : ℝ := ((1 + ‖z - a‖ / L) ^ 3)⁻¹

lemma wa_pos (L : ℝ) (hL : 0 < L) (a z : ℂ) : 0 < wa L a z := by
  unfold wa; positivity

/-- Weight comparison (F2): for `r = |z-a| ≥ 12 L`, `L³ r⁻³ ≤ (13/12)³ w_a(z)`. -/
lemma far_comparison (L : ℝ) (hL : 0 < L) (a z : ℂ) (hz : 12 * L ≤ ‖z - a‖) :
    L ^ 3 * (‖z - a‖ ^ 3)⁻¹ ≤ (13 / 12) ^ 3 * wa L a z := by
  have hr : 0 < ‖z - a‖ := by linarith
  have h1 : 1 + ‖z - a‖ / L ≤ (13 / 12) * (‖z - a‖ / L) := by
    have : 12 ≤ ‖z - a‖ / L := by rw [le_div_iff₀ hL]; linarith
    linarith
  have ht : 0 < ‖z - a‖ / L := by positivity
  have h2 : (1 + ‖z - a‖ / L) ^ 3 ≤ ((13 / 12) * (‖z - a‖ / L)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1 3
  have e : L ^ 3 * (‖z - a‖ ^ 3)⁻¹ = ((‖z - a‖ / L) ^ 3)⁻¹ := by
    rw [div_pow, inv_div]; field_simp
  rw [e, wa]
  have hk : 0 < ((‖z - a‖ / L) ^ 3) := by positivity
  rw [mul_pow] at h2
  have hU : 0 < (1 + ‖z - a‖ / L) ^ 3 := by positivity
  calc ((‖z - a‖ / L) ^ 3)⁻¹ = (13 / 12) ^ 3 * ((13 / 12) ^ 3 * (‖z - a‖ / L) ^ 3)⁻¹ := by
        field_simp
    _ ≤ (13 / 12) ^ 3 * ((1 + ‖z - a‖ / L) ^ 3)⁻¹ := by
        gcongr

lemma sq_eq_exp_log {t : ℝ} (ht : 0 < t) : t ^ 2 = Real.exp (2 * Real.log t) := by
  have := Real.exp_log (pow_pos ht 2)
  rw [Real.log_pow] at this
  simpa using this.symm

lemma prod_sq_eq_exp {x : Fin 3 → ℝ} (hx : ∀ j, 0 < x j) :
    ∏ j, x j ^ 2 = Real.exp (2 * ∑ j, Real.log (x j)) := by
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ => sq_eq_exp_log (hx j)

/-- **Far factor, one atom.**  For `|z - a| ≥ 12 L`, `|p_j - a| ≤ 2L`:
`∏_j |z - p_j|² ≤ exp(768 w_a(z)) ∏_j |z - O_s p_j|²`. -/
theorem far_atom_le (L : ℝ) (hL : 0 < L) (a z : ℂ) (p : Fin 3 → ℂ) (s : ℝ)
    (hz : 12 * L ≤ ‖z - a‖) (hp : ∀ j, ‖p j - a‖ ≤ 2 * L) :
    ∏ j, ‖z - p j‖ ^ 2 ≤ Real.exp (768 * wa L a z) * ∏ j, ‖z - rot s p j‖ ^ 2 := by
  have hp' : ∀ j, ‖rot s p j - a‖ ≤ 4 * L := rot_dist_le_four L hL.le a p hp s
  have tri : ∀ q : ℂ, ‖q - a‖ ≤ 4 * L → 8 * L ≤ ‖z - q‖ := fun q hq => by
    have : z - a = (z - q) + (q - a) := by ring
    have h := norm_add_le (z - q) (q - a)
    rw [← this] at h
    linarith
  have hx : ∀ j, 0 < ‖z - p j‖ := fun j => by
    have := tri (p j) ((hp j).trans (by linarith)); linarith
  have hy : ∀ j, 0 < ‖z - rot s p j‖ := fun j => by
    have := tri (rot s p j) (hp' j); linarith
  rw [prod_sq_eq_exp hx, prod_sq_eq_exp hy, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hff := far_field_of_two L hL a z p s hz hp
  rw [abs_le] at hff
  have hc := far_comparison L hL a z hz
  have hw := wa_pos L hL a z
  have hsum : ∑ j : Fin 3, (Real.log ‖z - rot s p j‖ - Real.log ‖z - p j‖) =
      ∑ j : Fin 3, Real.log ‖z - rot s p j‖ - ∑ j : Fin 3, Real.log ‖z - p j‖ :=
    Finset.sum_sub_distrib _ _
  have h13 : (13 / 12 : ℝ) ^ 3 ≤ 2 := by norm_num
  nlinarith [hff.1, hff.2, hc, hw, mul_le_mul_of_nonneg_right h13 hw.le]

/-- **Near factor, one atom.**  If `|z - p_j| ≤ 14 L` and `|z - p'_j| ≥ δ > 0` for all `j`, then
`∏_j |z - p_j|² ≤ (14L/δ)^6 ∏_j |z - p'_j|²`. -/
theorem near_atom_le (L δ : ℝ) (hδ : 0 < δ) (z : ℂ) (p p' : Fin 3 → ℂ)
    (hp : ∀ j, ‖z - p j‖ ≤ 14 * L) (hp' : ∀ j, δ ≤ ‖z - p' j‖) :
    ∏ j, ‖z - p j‖ ^ 2 ≤ (14 * L / δ) ^ 6 * ∏ j, ‖z - p' j‖ ^ 2 := by
  have hL : 0 ≤ 14 * L := (norm_nonneg _).trans (hp 0)
  have h1 : ∀ j, ‖z - p j‖ ^ 2 * δ ^ 2 ≤ (14 * L) ^ 2 * ‖z - p' j‖ ^ 2 := fun j =>
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hp j) 2) (pow_le_pow_left₀ hδ.le (hp' j) 2)
      (by positivity) (by positivity)
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  simp only [Fin.prod_univ_three]
  have := h1 0; have := h1 1; have := h1 2
  have e : (14 * L) ^ 6 * (‖z - p' 0‖ ^ 2 * ‖z - p' 1‖ ^ 2 * ‖z - p' 2‖ ^ 2) =
      ((14 * L) ^ 2 * ‖z - p' 0‖ ^ 2) * ((14 * L) ^ 2 * ‖z - p' 1‖ ^ 2) *
        ((14 * L) ^ 2 * ‖z - p' 2‖ ^ 2) := by ring
  have e2 : ‖z - p 0‖ ^ 2 * ‖z - p 1‖ ^ 2 * ‖z - p 2‖ ^ 2 * δ ^ 6 =
      (‖z - p 0‖ ^ 2 * δ ^ 2) * (‖z - p 1‖ ^ 2 * δ ^ 2) * (‖z - p 2‖ ^ 2 * δ ^ 2) := by ring
  rw [e, e2]
  exact mul_le_mul (mul_le_mul (h1 0) (h1 1) (by positivity) (by positivity)) (h1 2)
    (by positivity) (by positivity)

/-! ### Aggregation over the fixed points -/

/-- The near atoms: indices `k` with `|ζ_k - a| < 12 L`. -/
def nearSet {n : ℕ} (L : ℝ) (a : ℂ) (ζ : Fin n → ℂ) : Finset (Fin n) :=
  Finset.univ.filter fun k => ‖ζ k - a‖ < 12 * L

/-- Each near atom has weight `> 13⁻³`. -/
lemma wa_gt_of_near (L : ℝ) (hL : 0 < L) (a z : ℂ) (h : ‖z - a‖ < 12 * L) :
    1 / 2197 < wa L a z := by
  unfold wa
  have h1 : 1 + ‖z - a‖ / L < 13 := by
    have : ‖z - a‖ / L < 12 := by rw [div_lt_iff₀ hL]; linarith
    linarith
  have h0 : 0 < 1 + ‖z - a‖ / L := by positivity
  have h3 : (1 + ‖z - a‖ / L) ^ 3 < 13 ^ 3 := pow_lt_pow_left₀ h1 h0.le (by norm_num)
  rw [one_div]
  apply inv_strictAnti₀ (by positivity)
  norm_num at h3 ⊢; linarith

/-- **Counting lemma.**  `W_a(ζ) = Σ_k w_a(ζ_k) ≤ M` forces at most `K_0 = ⌊13³ M⌋` near atoms. -/
theorem nearSet_card_le {n : ℕ} (L : ℝ) (hL : 0 < L) (a : ℂ) (ζ : Fin n → ℂ) (M : ℝ)
    (hW : ∑ k, wa L a (ζ k) ≤ M) : (nearSet L a ζ).card ≤ ⌊(13 : ℝ) ^ 3 * M⌋₊ := by
  apply Nat.le_floor
  have h1 : ∑ k ∈ nearSet L a ζ, (1 / 2197 : ℝ) ≤ ∑ k ∈ nearSet L a ζ, wa L a (ζ k) :=
    Finset.sum_le_sum fun k hk => (wa_gt_of_near L hL a _ (by simpa [nearSet] using hk)).le
  have h2 : ∑ k ∈ nearSet L a ζ, wa L a (ζ k) ≤ ∑ k, wa L a (ζ k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
      (wa_pos L hL a _).le
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  nlinarith

/-- **Near and far factors of the cross term.**  Under the hypotheses of the good site:
`cross p ζ ≤ (14L/δ)^{6·#near} · exp(768 Σ_far w_a) · cross (O_s p) ζ`. -/
theorem cross_le {n : ℕ} (L δ : ℝ) (hL : 0 < L) (hδ : 0 < δ) (a : ℂ) (p : Fin 3 → ℂ) (s : ℝ)
    (ζ : Fin n → ℂ) (hp : ∀ j, ‖p j - a‖ ≤ 2 * L)
    (hfourth : ∀ k j, ‖ζ k - a‖ < 12 * L → δ ≤ ‖ζ k - rot s p j‖) :
    cross p ζ ≤ ((14 * L / δ) ^ 6) ^ (nearSet L a ζ).card *
      Real.exp (768 * ∑ k ∈ Finset.univ \ nearSet L a ζ, wa L a (ζ k)) * cross (rot s p) ζ := by
  have key : ∀ k : Fin n, ∏ j, ‖ζ k - p j‖ ^ 2 ≤
      (if k ∈ nearSet L a ζ then (14 * L / δ) ^ 6 else Real.exp (768 * wa L a (ζ k))) *
        ∏ j, ‖ζ k - rot s p j‖ ^ 2 := by
    intro k
    by_cases hk : k ∈ nearSet L a ζ
    · simp only [hk, ite_true]
      have hk' : ‖ζ k - a‖ < 12 * L := by simpa [nearSet] using hk
      refine near_atom_le L δ hδ (ζ k) p (rot s p) (fun j => ?_) (hfourth k · hk')
      have : ζ k - p j = (ζ k - a) - (p j - a) := by ring
      rw [this]
      calc ‖(ζ k - a) - (p j - a)‖ ≤ ‖ζ k - a‖ + ‖p j - a‖ := norm_sub_le _ _
        _ ≤ 14 * L := by linarith [hp j]
    · simp only [hk, ite_false]
      have hk' : 12 * L ≤ ‖ζ k - a‖ := by simpa [nearSet] using hk
      exact far_atom_le L hL a (ζ k) p s hk' hp
  have hnn : ∀ k : Fin n, 0 ≤ ∏ j, ‖ζ k - p j‖ ^ 2 := fun k => by positivity
  have hnn' : ∀ k : Fin n, 0 ≤ ∏ j, ‖ζ k - rot s p j‖ ^ 2 := fun k => by positivity
  have hmain : ∏ k, ∏ j, ‖ζ k - p j‖ ^ 2 ≤
      (∏ k, (if k ∈ nearSet L a ζ then (14 * L / δ) ^ 6 else Real.exp (768 * wa L a (ζ k)))) *
        ∏ k, ∏ j, ‖ζ k - rot s p j‖ ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun k _ => hnn k) fun k _ => key k
  have hB : (∏ k, (if k ∈ nearSet L a ζ then (14 * L / δ) ^ 6 else Real.exp (768 * wa L a (ζ k)))) =
      ((14 * L / δ) ^ 6) ^ (nearSet L a ζ).card *
        Real.exp (768 * ∑ k ∈ Finset.univ \ nearSet L a ζ, wa L a (ζ k)) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.mul_sum, Real.exp_sum]
    have e1 : Finset.univ.filter (fun k => k ∈ nearSet L a ζ) = nearSet L a ζ := by
      ext k; simp
    have e2 : Finset.univ.filter (fun k => k ∉ nearSet L a ζ) = Finset.univ \ nearSet L a ζ := by
      ext k; simp
    rw [e1, e2]
  unfold cross
  rw [← hB]
  exact hmain

/-- **Combination (finite density-ratio bound).**  Under the good-site hypotheses
(radius `2L`, internal separation `δ` for `O_s p`, fourth-point separation `δ` for near atoms,
`W_a(ζ) ≤ M`), with `K_0 = ⌊13³ M⌋` and `δ ≤ 14 L`:
`wt (p, ζ) ≤ (4L/δ)^6 (14L/δ)^{6K_0} e^{768 M} · wt (O_s p, ζ)`. -/
theorem wt_le_R0 {n : ℕ} (L δ M : ℝ) (hL : 0 < L) (hδ : 0 < δ) (hδL : δ ≤ 14 * L)
    (a : ℂ) (p : Fin 3 → ℂ) (s : ℝ) (ζ : Fin n → ℂ)
    (hp : ∀ j, ‖p j - a‖ ≤ 2 * L)
    (hsep : ∀ j k, j ≠ k → δ ≤ ‖rot s p j - rot s p k‖)
    (hfourth : ∀ k j, ‖ζ k - a‖ < 12 * L → δ ≤ ‖ζ k - rot s p j‖)
    (hW : ∑ k, wa L a (ζ k) ≤ M) :
    wt (Fin.append p ζ) ≤
      (4 * L / δ) ^ 6 * (14 * L / δ) ^ (6 * ⌊(13 : ℝ) ^ 3 * M⌋₊) * Real.exp (768 * M) *
        wt (Fin.append (rot s p) ζ) := by
  have hV := vdm2_rot_le_mul L δ hδ a p s hp hsep
  have hC := cross_le L δ hL hδ a p s ζ hp hfourth
  have hcard := nearSet_card_le L hL a ζ M hW
  have hone : 1 ≤ 14 * L / δ := by rw [le_div_iff₀ hδ]; linarith
  have hpow : ((14 * L / δ) ^ 6) ^ (nearSet L a ζ).card ≤ (14 * L / δ) ^ (6 * ⌊(13 : ℝ) ^ 3 * M⌋₊) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hone (by omega)
  have hfar : Real.exp (768 * ∑ k ∈ Finset.univ \ nearSet L a ζ, wa L a (ζ k)) ≤
      Real.exp (768 * M) := by
    apply Real.exp_le_exp.mpr
    have : ∑ k ∈ Finset.univ \ nearSet L a ζ, wa L a (ζ k) ≤ ∑ k, wa L a (ζ k) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) fun k _ _ => (wa_pos L hL a _).le
    linarith
  have hB : cross p ζ ≤ (14 * L / δ) ^ (6 * ⌊(13 : ℝ) ^ 3 * M⌋₊) * Real.exp (768 * M) *
      cross (rot s p) ζ := by
    refine hC.trans ?_
    have hc' : 0 ≤ cross (rot s p) ζ := Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun j _ => by positivity
    have h1 : ((14 * L / δ) ^ 6) ^ (nearSet L a ζ).card *
        Real.exp (768 * ∑ k ∈ Finset.univ \ nearSet L a ζ, wa L a (ζ k)) ≤
        (14 * L / δ) ^ (6 * ⌊(13 : ℝ) ^ 3 * M⌋₊) * Real.exp (768 * M) :=
      mul_le_mul hpow hfar (Real.exp_pos _).le (by positivity)
    exact mul_le_mul_of_nonneg_right h1 hc'
  rw [wt_append, wt_append, gauss_rot]
  have hCn : 0 ≤ Real.exp (-∑ j, ‖p j‖ ^ 2) * (Real.exp (-∑ k, ‖ζ k‖ ^ 2) * vdm2 ζ) := by
    have : 0 ≤ vdm2 ζ := Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun k _ => by positivity
    positivity
  have hcp : 0 ≤ cross p ζ := Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun j _ => by positivity
  have hA : 0 ≤ (14 * L / δ) ^ (6 * ⌊(13 : ℝ) ^ 3 * M⌋₊) * Real.exp (768 * M) := by positivity
  have hvp : 0 ≤ vdm2 (rot s p) := Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun k _ => by positivity
  have hprod : vdm2 p * cross p ζ ≤
      ((4 * L / δ) ^ 6 * ((14 * L / δ) ^ (6 * ⌊(13 : ℝ) ^ 3 * M⌋₊) * Real.exp (768 * M))) *
        (vdm2 (rot s p) * cross (rot s p) ζ) := by
    have := mul_le_mul hV hB hcp (by positivity)
    nlinarith [this]
  have := mul_le_mul_of_nonneg_left hprod hCn
  nlinarith [this]

end
end Ginibre.Finite
