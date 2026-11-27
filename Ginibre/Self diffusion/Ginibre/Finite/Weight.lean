import Ginibre.Rotation.Basic
import Ginibre.Rotation.Volume

namespace Ginibre.Finite

open Finset

noncomputable section

/-- `|Δ(x)|² = ∏_{j<k} |x_j - x_k|²`. -/
def vdm2 {m : ℕ} (x : Fin m → ℂ) : ℝ := ∏ j : Fin m, ∏ k ∈ Ioi j, ‖x j - x k‖ ^ 2

/-- Unnormalised weight `w_m(x) = exp(-Σ|x_j|²) ∏_{j<k} |x_j - x_k|²`. -/
def wt {m : ℕ} (x : Fin m → ℂ) : ℝ := Real.exp (-∑ j, ‖x j‖ ^ 2) * vdm2 x

lemma vdm2_three (p : Fin 3 → ℂ) :
    vdm2 p = ‖p 0 - p 1‖ ^ 2 * ‖p 0 - p 2‖ ^ 2 * ‖p 1 - p 2‖ ^ 2 := by
  have h0 : Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Ioi (2 : Fin 3) = ∅ := by decide
  rw [vdm2, Fin.prod_univ_three, h0, h1, h2]
  simp

/-- Symmetric form of the Vandermonde modulus squared: product over ordered pairs `j ≠ k` of
`|x_j - x_k|`. -/
def vdmD {m : ℕ} (x : Fin m → ℂ) : ℝ := ∏ j : Fin m, ∏ k : Fin m, if j = k then 1 else ‖x j - x k‖

lemma vdm2_eq_vdmD {m : ℕ} (x : Fin m → ℂ) : vdm2 x = vdmD x := by
  have hA : ∀ j k : Fin m, (if j = k then (1 : ℝ) else ‖x j - x k‖) =
      (if j < k then ‖x j - x k‖ else 1) * (if k < j then ‖x k - x j‖ else 1) := by
    intro j k
    rcases lt_trichotomy j k with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le, norm_sub_rev]
  have hP : ∀ f : Fin m → Fin m → ℝ, ∏ j : Fin m, ∏ k : Fin m, (if j < k then f j k else 1) =
      ∏ j : Fin m, ∏ k ∈ Ioi j, f j k := by
    intro f
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Finset.prod_filter]
    congr 1
    ext k; simp
  have hQ : ∏ j : Fin m, ∏ k : Fin m, (if k < j then ‖x k - x j‖ else 1) =
      ∏ j : Fin m, ∏ k ∈ Ioi j, ‖x j - x k‖ := by
    rw [Finset.prod_comm]
    exact hP (fun j k => ‖x j - x k‖)
  rw [vdmD]
  simp only [hA, Finset.prod_mul_distrib]
  rw [hQ, hP (fun j k => ‖x j - x k‖), vdm2, ← sq]
  simp only [Finset.prod_pow]

lemma vdmD_append {a b : ℕ} (p : Fin a → ℂ) (ζ : Fin b → ℂ) :
    vdmD (Fin.append p ζ) = vdmD p * vdmD ζ * (∏ j : Fin a, ∏ k : Fin b, ‖p j - ζ k‖) ^ 2 := by
  have hcn : ∀ (i : Fin a) (k : Fin b), Fin.castAdd b i ≠ Fin.natAdd a k := fun i k h => by
    have := congrArg Fin.val h
    simp at this; omega
  have hnc : ∀ (i : Fin a) (k : Fin b), Fin.natAdd a k ≠ Fin.castAdd b i := fun i k h => (hcn i k h.symm)
  have hcc : ∀ i i' : Fin a, (Fin.castAdd b i = Fin.castAdd b i') ↔ i = i' := fun i i' => by
    simp [Fin.ext_iff]
  have hnn : ∀ i i' : Fin b, (Fin.natAdd a i = Fin.natAdd a i') ↔ i = i' := fun i i' => by
    simp [Fin.ext_iff]
  unfold vdmD
  rw [Fin.prod_univ_add]
  simp only [Fin.prod_univ_add (a := a) (b := b), Fin.append_left, Fin.append_right, hcc, hnn,
    hcn, hnc, ite_false, Finset.prod_mul_distrib]
  have e : ∏ i : Fin b, ∏ k : Fin a, ‖ζ i - p k‖ = ∏ j : Fin a, ∏ k : Fin b, ‖p j - ζ k‖ := by
    rw [Finset.prod_comm]
    simp only [norm_sub_rev]
  rw [e]
  ring

/-- The interaction between the fixed points `ζ` and the moving points `p`:
`∏_{z ∈ ζ} ∏_j |z - p_j|²`. -/
def cross {a b : ℕ} (p : Fin a → ℂ) (ζ : Fin b → ℂ) : ℝ :=
  ∏ k : Fin b, ∏ j : Fin a, ‖ζ k - p j‖ ^ 2

lemma cross_eq {a b : ℕ} (p : Fin a → ℂ) (ζ : Fin b → ℂ) :
    cross p ζ = (∏ j : Fin a, ∏ k : Fin b, ‖p j - ζ k‖) ^ 2 := by
  rw [cross, Finset.prod_comm]
  simp only [← Finset.prod_pow, norm_sub_rev (ζ _)]

lemma vdm2_append {a b : ℕ} (p : Fin a → ℂ) (ζ : Fin b → ℂ) :
    vdm2 (Fin.append p ζ) = vdm2 p * vdm2 ζ * cross p ζ := by
  rw [vdm2_eq_vdmD, vdmD_append, cross_eq, ← vdm2_eq_vdmD, ← vdm2_eq_vdmD]

lemma gauss_append {a b : ℕ} (p : Fin a → ℂ) (ζ : Fin b → ℂ) :
    ∑ j, ‖(Fin.append p ζ) j‖ ^ 2 = ∑ j, ‖p j‖ ^ 2 + ∑ k, ‖ζ k‖ ^ 2 := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Decomposition of the weight on `a + b` points into the moving part `p`, the fixed part `ζ` and
the interaction. -/
theorem wt_append {a b : ℕ} (p : Fin a → ℂ) (ζ : Fin b → ℂ) :
    wt (Fin.append p ζ) =
      Real.exp (-∑ j, ‖p j‖ ^ 2) * vdm2 p * (Real.exp (-∑ k, ‖ζ k‖ ^ 2) * vdm2 ζ) * cross p ζ := by
  rw [wt, vdm2_append, gauss_append, neg_add, Real.exp_add]
  ring

/-! ### Exact rotation ratio -/

open Ginibre.Rotation

/-- The Gaussian exponent of the moving triple is invariant: `Σ|p'_j|² = Σ|p_j|²`. -/
theorem gauss_rot (s : ℝ) (p : Fin 3 → ℂ) :
    ∑ j, ‖rot s p j‖ ^ 2 = ∑ j, ‖p j‖ ^ 2 := by
  simpa using rot_sum_norm_sq_sub s p 0

/-- The full Gaussian factor of the `3 + n` point configuration is unchanged by `p ↦ rot s p`. -/
theorem gauss_rot_append {n : ℕ} (s : ℝ) (p : Fin 3 → ℂ) (ζ : Fin n → ℂ) :
    Real.exp (-∑ j, ‖(Fin.append (rot s p) ζ) j‖ ^ 2) =
      Real.exp (-∑ j, ‖(Fin.append p ζ) j‖ ^ 2) := by
  rw [gauss_append, gauss_append, gauss_rot]

/-- **Exact ratio identity, product form (no division).**  For `p' = O_s p`:
`w(p', ζ) · |Δ(p)|² · ∏_{z∈ζ}∏_j |z - p_j|² = w(p, ζ) · |Δ(p')|² · ∏_{z∈ζ}∏_j |z - p'_j|²`. -/
theorem wt_rot_cross {n : ℕ} (s : ℝ) (p : Fin 3 → ℂ) (ζ : Fin n → ℂ) :
    wt (Fin.append (rot s p) ζ) * (vdm2 p * cross p ζ) =
      wt (Fin.append p ζ) * (vdm2 (rot s p) * cross (rot s p) ζ) := by
  rw [wt_append, wt_append, gauss_rot]
  ring

/-- Nonvanishing of the weight forces nonvanishing of each factor. -/
lemma wt_append_ne_zero {a b : ℕ} {p : Fin a → ℂ} {ζ : Fin b → ℂ}
    (h : wt (Fin.append p ζ) ≠ 0) : vdm2 p ≠ 0 ∧ cross p ζ ≠ 0 := by
  rw [wt_append] at h
  refine ⟨fun h0 => h (by rw [h0]; ring), fun h0 => h (by rw [h0]; ring)⟩

/-- **Exact ratio identity, quotient form.**  Wherever `w(p, ζ) ≠ 0`,
`w(p',ζ)/w(p,ζ) = |Δ(p')|²/|Δ(p)|² · ∏_{z∈ζ}∏_j |z - p'_j|²/|z - p_j|²`. -/
theorem wt_rot_ratio {n : ℕ} (s : ℝ) (p : Fin 3 → ℂ) (ζ : Fin n → ℂ)
    (h : wt (Fin.append p ζ) ≠ 0) :
    wt (Fin.append (rot s p) ζ) / wt (Fin.append p ζ) =
      vdm2 (rot s p) / vdm2 p *
        ∏ k : Fin n, ∏ j : Fin 3, (‖ζ k - rot s p j‖ ^ 2 / ‖ζ k - p j‖ ^ 2) := by
  obtain ⟨h1, h2⟩ := wt_append_ne_zero h
  have hprod : ∏ k : Fin n, ∏ j : Fin 3, (‖ζ k - rot s p j‖ ^ 2 / ‖ζ k - p j‖ ^ 2) =
      cross (rot s p) ζ / cross p ζ := by
    simp only [cross, ← Finset.prod_div_distrib]
  rw [hprod, div_mul_div_comm, div_eq_div_iff h (mul_ne_zero h1 h2)]
  have := wt_rot_cross s p ζ
  linear_combination this

/-! ### Measure preservation of `(p, ζ) ↦ (O_s p, ζ)` -/

open MeasureTheory

/-- `(p, ζ) ↦ (rot s p, ζ)` preserves `volume` on `(Fin 3 → ℂ) × (Fin n → ℂ)` (product measure). -/
theorem rotProd_measurePreserving (n : ℕ) (s : ℝ) :
    MeasurePreserving (fun q : (Fin 3 → ℂ) × (Fin n → ℂ) => (rot s q.1, q.2))
      (volume : Measure ((Fin 3 → ℂ) × (Fin n → ℂ))) volume := by
  have h := (rot_measurePreserving s).prod (MeasurePreserving.id (volume : Measure (Fin n → ℂ)))
  exact h

/-! ### The Vandermonde quotient bound -/

/-- Upper bound for `|Δ(p)|²` when the three mutual distances are at most `D`. -/
lemma vdm2_three_le (D : ℝ) (p : Fin 3 → ℂ) (h01 : ‖p 0 - p 1‖ ≤ D) (h02 : ‖p 0 - p 2‖ ≤ D)
    (h12 : ‖p 1 - p 2‖ ≤ D) : vdm2 p ≤ D ^ 6 := by
  rw [vdm2_three]
  have a1 := pow_le_pow_left₀ (norm_nonneg _) h01 2
  have a2 := pow_le_pow_left₀ (norm_nonneg _) h02 2
  have a3 := pow_le_pow_left₀ (norm_nonneg _) h12 2
  calc ‖p 0 - p 1‖ ^ 2 * ‖p 0 - p 2‖ ^ 2 * ‖p 1 - p 2‖ ^ 2 ≤ D ^ 2 * D ^ 2 * D ^ 2 := by
        gcongr
    _ = D ^ 6 := by ring

/-- Lower bound for `|Δ(p')|²` when the three mutual distances are at least `δ ≥ 0`. -/
lemma vdm2_three_ge (δ : ℝ) (hδ : 0 ≤ δ) (p : Fin 3 → ℂ) (h01 : δ ≤ ‖p 0 - p 1‖)
    (h02 : δ ≤ ‖p 0 - p 2‖) (h12 : δ ≤ ‖p 1 - p 2‖) : δ ^ 6 ≤ vdm2 p := by
  rw [vdm2_three]
  have a1 := pow_le_pow_left₀ hδ h01 2
  have a2 := pow_le_pow_left₀ hδ h02 2
  have a3 := pow_le_pow_left₀ hδ h12 2
  calc δ ^ 6 = δ ^ 2 * δ ^ 2 * δ ^ 2 := by ring
    _ ≤ ‖p 0 - p 1‖ ^ 2 * ‖p 0 - p 2‖ ^ 2 * ‖p 1 - p 2‖ ^ 2 := by gcongr

/-- **Quotient bound (cross-multiplied).**  If the original internal distances are at most `4L`
and the transformed internal distances are at least `δ > 0`, then
`|Δ(p)|² ≤ (4L/δ)^6 · |Δ(p')|²`. -/
theorem vdm2_le_mul (L δ : ℝ) (hδ : 0 < δ) (p p' : Fin 3 → ℂ)
    (hp : ∀ j k, ‖p j - p k‖ ≤ 4 * L) (hp' : ∀ j k, j ≠ k → δ ≤ ‖p' j - p' k‖) :
    vdm2 p ≤ (4 * L / δ) ^ 6 * vdm2 p' := by
  have h1 := vdm2_three_le (4 * L) p (hp 0 1) (hp 0 2) (hp 1 2)
  have h2 := vdm2_three_ge δ hδ.le p' (hp' 0 1 (by decide)) (hp' 0 2 (by decide))
    (hp' 1 2 (by decide))
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have : 0 ≤ (4 * L) ^ 6 := by positivity
  nlinarith [mul_le_mul h1 h2 (by positivity) this]

/-- **Quotient bound.**  `|Δ(p)|²/|Δ(p')|² ≤ (4L/δ)^6` under the same hypotheses. -/
theorem vdm2_div_le (L δ : ℝ) (hδ : 0 < δ) (p p' : Fin 3 → ℂ)
    (hp : ∀ j k, ‖p j - p k‖ ≤ 4 * L) (hp' : ∀ j k, j ≠ k → δ ≤ ‖p' j - p' k‖) :
    vdm2 p / vdm2 p' ≤ (4 * L / δ) ^ 6 := by
  have hpos : 0 < vdm2 p' :=
    lt_of_lt_of_le (by positivity)
      (vdm2_three_ge δ hδ.le p' (hp' 0 1 (by decide)) (hp' 0 2 (by decide)) (hp' 1 2 (by decide)))
  rw [div_le_iff₀ hpos]
  exact vdm2_le_mul L δ hδ p p' hp hp'

/-- The radius hypothesis `|p_j - a| ≤ 2L` gives the internal bound `|p_j - p_k| ≤ 4L`. -/
lemma dist_le_four_of_two (L : ℝ) (a : ℂ) (p : Fin 3 → ℂ) (hp : ∀ j, ‖p j - a‖ ≤ 2 * L)
    (j k : Fin 3) : ‖p j - p k‖ ≤ 4 * L := by
  have : p j - p k = (p j - a) - (p k - a) := by ring
  rw [this]
  calc ‖(p j - a) - (p k - a)‖ ≤ ‖p j - a‖ + ‖p k - a‖ := norm_sub_le _ _
    _ ≤ 4 * L := by linarith [hp j, hp k]

/-- Combined form for the rotation: `|p_j - a| ≤ 2L` and `δ ≤ |p'_j - p'_k|` for `p' = O_s p`. -/
theorem vdm2_rot_le_mul (L δ : ℝ) (hδ : 0 < δ) (a : ℂ) (p : Fin 3 → ℂ) (s : ℝ)
    (hp : ∀ j, ‖p j - a‖ ≤ 2 * L) (hsep : ∀ j k, j ≠ k → δ ≤ ‖rot s p j - rot s p k‖) :
    vdm2 p ≤ (4 * L / δ) ^ 6 * vdm2 (rot s p) :=
  vdm2_le_mul L δ hδ p (rot s p) (dist_le_four_of_two L a p hp) hsep

end
end Ginibre.Finite
