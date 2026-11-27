import Ginibre.Limit.EdgeInf




































namespace Ginibre.Static.DS0

open MeasureTheory Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core GinibrePalm GinibrePalmRot
open scoped ENNReal

noncomputable section

/-! ## 1. Abstract scaling of trials and graphs -/

section Abstract

variable {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
  {ν : Measure Ω} {νs : Measure Ωs}

/-- Real scaling of a trial (all three components). -/
def smulTrial (c : ℝ) (t : Trial Ω Ωs) : Trial Ω Ωs :=
  ⟨fun η => c * t.val η, fun η => (c : ℂ) * t.D η, fun p => (c : ℂ) * t.grad p⟩

lemma enorm_ofReal_sq (c : ℝ) : ‖(c : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (c ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

/-- `Q_{c a}(c t) = c² Q_a(t)`. -/
lemma action_smulTrial (c : ℝ) (a : ℂ) (t : Trial Ω Ωs) :
    action ν νs ((c : ℂ) * a) (smulTrial c t) = ENNReal.ofReal (c ^ 2) * action ν νs a t := by
  unfold action smulTrial
  dsimp only
  have e1 : ∀ η, ‖(c : ℂ) * a - (c : ℂ) * t.D η‖ₑ ^ 2 =
      ENNReal.ofReal (c ^ 2) * ‖a - t.D η‖ₑ ^ 2 := by
    intro η; rw [← mul_sub, enorm_mul, mul_pow, enorm_ofReal_sq]
  have e2 : ∀ p, ‖(c : ℂ) * t.grad p‖ₑ ^ 2 = ENNReal.ofReal (c ^ 2) * ‖t.grad p‖ₑ ^ 2 := by
    intro p; rw [enorm_mul, mul_pow, enorm_ofReal_sq]
  simp_rw [e1, e2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_add]

/-- The representative of `c • x` has the scaled data a.e. -/
lemma action_toTrial_smul (c : ℝ) (a : ℂ) (x : H3 ν νs) :
    action ν νs a (c • x).toTrial = action ν νs a (smulTrial c x.toTrial) := by
  apply action_congr_ae
  · show ((c • x.2.1 : Lp ℂ 2 ν) : Ω → ℂ) =ᵐ[ν] fun η => (c : ℂ) * (x.2.1 : Ω → ℂ) η
    filter_upwards [Lp.coeFn_smul c x.2.1] with η h
    rw [h, Pi.smul_apply, Complex.real_smul]
  · show ((c • x.2.2 : Lp ℂ 2 νs) : Ωs → ℂ) =ᵐ[νs] fun p => (c : ℂ) * (x.2.2 : Ωs → ℂ) p
    filter_upwards [Lp.coeFn_smul c x.2.2] with p h
    rw [h, Pi.smul_apply, Complex.real_smul]

/-- Every graph trial has a scaled partner in the graph with the scaled action. -/
lemma exists_smul_mem_graphTrials {T : Set (Trial Ω Ωs)} {t : Trial Ω Ωs}
    (ht : t ∈ graphTrials ν νs T) (c : ℝ) :
    ∃ s ∈ graphTrials ν νs T, ∀ a, action ν νs a s = action ν νs a (smulTrial c t) := by
  obtain ⟨x, hx, rfl⟩ := ht
  exact ⟨(c • x).toTrial, ⟨c • x, Submodule.smul_mem _ c hx, rfl⟩,
    fun a => action_toTrial_smul c a x⟩

/-- `q 0 = 0` on any relaxed graph (zero trial). -/
lemma coeff_graphTrials_zero (T : Set (Trial Ω Ωs)) : coeff ν νs (graphTrials ν νs T) 0 = 0 := by
  refine le_antisymm ?_ bot_le
  have h := coeff_le_action (ν := ν) (νs := νs) (toTrial_zero_mem_graphTrials ν νs T) 0
  obtain ⟨hD, hg⟩ := toTrial_zero_ae ν νs
  rw [action_congr_ae (t' := 0) hD hg, action_zero'] at h
  simpa using h

/-- `q(c a) ≤ c² q(a)`. -/
lemma coeff_graphTrials_smul_le (T : Set (Trial Ω Ωs)) (c : ℝ) (a : ℂ) :
    coeff ν νs (graphTrials ν νs T) ((c : ℂ) * a) ≤
      ENNReal.ofReal (c ^ 2) * coeff ν νs (graphTrials ν νs T) a := by
  by_cases hc : c = 0
  · subst hc
    simp [coeff_graphTrials_zero]
  have h0 : ENNReal.ofReal (c ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [← ENNReal.div_le_iff' h0 ENNReal.ofReal_ne_top]
  refine le_coeff_iff.2 fun t ht => ?_
  rw [ENNReal.div_le_iff' h0 ENNReal.ofReal_ne_top]
  obtain ⟨s, hs, hact⟩ := exists_smul_mem_graphTrials ht c
  calc coeff ν νs (graphTrials ν νs T) ((c : ℂ) * a) ≤ action ν νs ((c : ℂ) * a) s :=
        coeff_le_action hs _
    _ = ENNReal.ofReal (c ^ 2) * action ν νs a t := by rw [hact, action_smulTrial]

/-- **Scaling.** `q(c a) = c² q(a)` for every real `c`. -/
theorem coeff_graphTrials_smul (T : Set (Trial Ω Ωs)) (c : ℝ) (a : ℂ) :
    coeff ν νs (graphTrials ν νs T) ((c : ℂ) * a) =
      ENNReal.ofReal (c ^ 2) * coeff ν νs (graphTrials ν νs T) a := by
  by_cases hc : c = 0
  · subst hc
    simp [coeff_graphTrials_zero]
  refine le_antisymm (coeff_graphTrials_smul_le T c a) ?_
  have h := coeff_graphTrials_smul_le (ν := ν) (νs := νs) T c⁻¹ ((c : ℂ) * a)
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc, Complex.ofReal_one, one_mul] at h
  calc ENNReal.ofReal (c ^ 2) * coeff ν νs (graphTrials ν νs T) a
      ≤ ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal (c⁻¹ ^ 2) *
          coeff ν νs (graphTrials ν νs T) ((c : ℂ) * a)) := by gcongr
    _ = coeff ν νs (graphTrials ν νs T) ((c : ℂ) * a) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg c), ← mul_pow, mul_inv_cancel₀ hc,
          one_pow, ENNReal.ofReal_one, one_mul]

/-- **Radial form.** Under rotation invariance, `q a = ofReal ‖a‖² * q 1`. -/
theorem coeff_graphTrials_eq_norm_sq_mul {T : Set (Trial Ω Ωs)}
    (hrot : CoeffRotationInvariant ν νs (graphTrials ν νs T)) (a : ℂ) :
    coeff ν νs (graphTrials ν νs T) a =
      ENNReal.ofReal (‖a‖ ^ 2) * coeff ν νs (graphTrials ν νs T) 1 := by
  by_cases ha : a = 0
  · subst ha; simp [coeff_graphTrials_zero]
  have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha
  have hu : ‖a / (‖a‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.2 ha)]
  have hsplit : a = ((‖a‖ : ℝ) : ℂ) * (a / (‖a‖ : ℂ) * 1) := by field_simp
  rw [hsplit, coeff_graphTrials_smul, hrot _ hu, ← hsplit]

variable [IsProbabilityMeasure ν]

/-- **Radial quadratic form.** `q a = ofReal (d ‖a‖²)` with `d = (q 1).toReal`. -/
theorem coeff_graphTrials_eq_ofReal {T : Set (Trial Ω Ωs)}
    (hrot : CoeffRotationInvariant ν νs (graphTrials ν νs T)) (a : ℂ) :
    coeff ν νs (graphTrials ν νs T) a =
      ENNReal.ofReal ((coeff ν νs (graphTrials ν νs T) 1).toReal * ‖a‖ ^ 2) := by
  rw [coeff_graphTrials_eq_norm_sq_mul hrot a, mul_comm,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (coeff_ne_top (zeroAdmissible_graphTrials T) 1)]

/-- `d₀ ≤ d` from a lower bound in direction `1`. -/
theorem le_coeffReal_one {K : Set (Trial Ω Ωs)} (h0 : ZeroAdmissible ν νs K) {d₀ : ℝ}
    (hd₀ : 0 ≤ d₀) (h : ∀ t ∈ K, ENNReal.ofReal d₀ ≤ action ν νs 1 t) :
    d₀ ≤ (coeff ν νs K 1).toReal := by
  have h1 : ENNReal.ofReal d₀ ≤ coeff ν νs K 1 := le_coeff_iff.2 h
  have := ENNReal.toReal_mono (coeff_ne_top h0 1) h1
  rwa [ENNReal.toReal_ofReal hd₀] at this

/-! ### The action polynomial of a scaled `L²` trial in direction `1` -/

lemma norm_one_sub_sq (a : ℝ) (z : ℂ) :
    ‖1 - (a : ℂ) * z‖ ^ 2 = 1 - 2 * a * z.re + a ^ 2 * ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
  ring

lemma lintegral_enorm_sq_eq_ofReal {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have hi : Integrable (fun x => ‖f x‖ ^ 2) μ := hf.integrable_norm_pow (by norm_num)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- The action polynomial as a sum of two integrals of squares. -/
lemma integrals_eq_poly {t : Trial Ω Ωs} (hD : MemLp t.D 2 ν) (a : ℝ) :
    (∫ η, ‖1 - (a : ℂ) * t.D η‖ ^ 2 ∂ν) + ∫ p, ‖(a : ℂ) * t.grad p‖ ^ 2 ∂νs =
      1 - 2 * a * (∫ η, (t.D η).re ∂ν) +
        a ^ 2 * ((∫ η, ‖t.D η‖ ^ 2 ∂ν) + ∫ p, ‖t.grad p‖ ^ 2 ∂νs) := by
  have hre : Integrable (fun η => (t.D η).re) ν :=
    (hD.integrable one_le_two).re
  have hsq : Integrable (fun η => ‖t.D η‖ ^ 2) ν := hD.integrable_norm_pow (by norm_num)
  simp_rw [norm_one_sub_sq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e1 : ∫ η, 1 - 2 * a * (t.D η).re + a ^ 2 * ‖t.D η‖ ^ 2 ∂ν =
      (∫ η, (1 : ℝ) - 2 * a * (t.D η).re ∂ν) + ∫ η, a ^ 2 * ‖t.D η‖ ^ 2 ∂ν :=
    integral_add ((integrable_const _).sub (hre.const_mul _)) (hsq.const_mul _)
  have e2 : ∫ η, (1 : ℝ) - 2 * a * (t.D η).re ∂ν =
      (∫ _η, (1 : ℝ) ∂ν) - ∫ η, 2 * a * (t.D η).re ∂ν :=
    integral_sub (integrable_const _) (hre.const_mul _)
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
    probReal_univ, one_smul]
  ring

lemma poly_nonneg {t : Trial Ω Ωs} (hD : MemLp t.D 2 ν) (a : ℝ) :
    0 ≤ 1 - 2 * a * (∫ η, (t.D η).re ∂ν) +
        a ^ 2 * ((∫ η, ‖t.D η‖ ^ 2 ∂ν) + ∫ p, ‖t.grad p‖ ^ 2 ∂νs) := by
  rw [← integrals_eq_poly hD a]
  exact add_nonneg (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)

/-- **Action polynomial.** For an `L²` trial `t` and real `a`,
`Q_1(a·t) = 1 − 2 a m + a² (A + B)` with `m = ∫ Re D`, `A = ∫ ‖D‖²`, `B = ∫ ‖grad‖² dνs`. -/
theorem action_one_smulTrial {t : Trial Ω Ωs} (hD : MemLp t.D 2 ν) (hg : MemLp t.grad 2 νs)
    (a : ℝ) :
    action ν νs 1 (smulTrial a t) = ENNReal.ofReal
      (1 - 2 * a * (∫ η, (t.D η).re ∂ν) +
        a ^ 2 * ((∫ η, ‖t.D η‖ ^ 2 ∂ν) + ∫ p, ‖t.grad p‖ ^ 2 ∂νs)) := by
  have h1 : MemLp (fun η => 1 - (a : ℂ) * t.D η) 2 ν := (memLp_const 1).sub (hD.const_mul _)
  have h2 : MemLp (fun p => (a : ℂ) * t.grad p) 2 νs := hg.const_mul _
  unfold action smulTrial
  dsimp only
  rw [lintegral_enorm_sq_eq_ofReal h1, lintegral_enorm_sq_eq_ofReal h2,
    ← ENNReal.ofReal_add (integral_nonneg fun _ => by positivity)
      (integral_nonneg fun _ => by positivity), integrals_eq_poly hD a]

/-- **Upper bound from one graph element.** For `x` in the relaxed graph and every real `a`,
`d ≤ 1 − 2 a m + a² (A + B)`. -/
theorem coeffReal_one_le_of_mem {T : Set (Trial Ω Ωs)} {x : H3 ν νs}
    (hx : x ∈ relaxedGraph ν νs (trialGraph ν νs T)) (a : ℝ) :
    (coeff ν νs (graphTrials ν νs T) 1).toReal ≤
      1 - 2 * a * (∫ η, ((x.2.1 : Ω → ℂ) η).re ∂ν) +
        a ^ 2 * ((∫ η, ‖(x.2.1 : Ω → ℂ) η‖ ^ 2 ∂ν) + ∫ p, ‖(x.2.2 : Ωs → ℂ) p‖ ^ 2 ∂νs) := by
  have hmem : (a • x).toTrial ∈ graphTrials ν νs T :=
    ⟨a • x, Submodule.smul_mem _ a hx, rfl⟩
  have h := coeff_le_action (ν := ν) (νs := νs) hmem 1
  rw [action_toTrial_smul,
    action_one_smulTrial (t := x.toTrial) (Lp.memLp x.2.1) (Lp.memLp x.2.2) a] at h
  exact ENNReal.toReal_le_of_le_ofReal
    (poly_nonneg (νs := νs) (t := x.toTrial) (Lp.memLp x.2.1) a) h

/-- **`d ≤ 41/47` from the Gaussian moments.** If some element of the relaxed graph has
`m = ∫ Re G = −1/4` and `A + B = ∫‖G‖² + ∫‖H‖² = 47/96`, then `d ≤ 41/47`
(the trial `a = −24/47`: `1 − 12/47 + 6/47 = 41/47`). -/
theorem coeffReal_one_le_41_47 {T : Set (Trial Ω Ωs)} {x : H3 ν νs}
    (hx : x ∈ relaxedGraph ν νs (trialGraph ν νs T))
    (hm : ∫ η, ((x.2.1 : Ω → ℂ) η).re ∂ν = -1 / 4)
    (hAB : (∫ η, ‖(x.2.1 : Ω → ℂ) η‖ ^ 2 ∂ν) + ∫ p, ‖(x.2.2 : Ωs → ℂ) p‖ ^ 2 ∂νs = 47 / 96) :
    (coeff ν νs (graphTrials ν νs T) 1).toReal ≤ 41 / 47 := by
  have h := coeffReal_one_le_of_mem hx (-24 / 47)
  rw [hm, hAB] at h
  linarith

end Abstract

/-! ## 2. The Ginibre objects -/

section Ginibre

/-- The ordinary closed graph `𝒟` of the adopted contract: the relaxed graph of the physical
sector core (`GinInst.kin`, `Csector`) in `H3(palmLaw, ν♯)`. -/
abbrev Dord : Set (Trial Conf (Conf × ℂ)) :=
  graphTrials palmLaw GinInst.νs (GinInst.kin.trials Csector)

/-- `q(a) := ⨅_{𝒟} Q_a ∈ [0, ∞]`. -/
def q (a : ℂ) : ℝ≥0∞ := coeff palmLaw GinInst.νs Dord a

/-- `d := (q e₁).toReal`. -/
def dCoef : ℝ := (q 1).toReal

/-- `Σ := d · I₂`. -/
def Sigma : Matrix (Fin 2) (Fin 2) ℝ := dCoef • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- The real coordinate vector of `a ∈ ℂ ≅ ℝ²`. -/
def vec2 (a : ℂ) : Fin 2 → ℝ := ![a.re, a.im]

/-- The quadratic form `aᵀ M a`. -/
def quad (M : Matrix (Fin 2) (Fin 2) ℝ) (a : ℂ) : ℝ := dotProduct (vec2 a) (Matrix.mulVec M (vec2 a))

theorem isLinearClass_kinD_Csector : IsLinearClass (kinD.trials Csector) :=
  isLinearClass_trials kinD zero_mem_Csector (fun _ hg _ hh => add_mem_Csector hg hh)
    (fun c _ hg => smul_mem_Csector c hg)
    (fun _ hg => (guard_kinD_Cdist (Csector_subset_Cdist hg)).1)
    (fun _ hg => (guard_kinD_Cdist (Csector_subset_Cdist hg)).2)

/-- Rotation invariance of the ordinary-graph coefficient (rotation of the source core, both
gradients, and `ν`, `ν♯`; via B4a for the linear class `kinD.trials Csector`). -/
theorem coeffRotationInvariant_Dord : CoeffRotationInvariant palmLaw GinInst.νs Dord := by
  have hrot : RotationCovariant palmLaw GinInst.νs
      (l2Part palmLaw GinInst.νs (kinD.trials Csector)) :=
    gin_rotationCovariant_l2Part ginMarking_νs kinD_trials_Csector_rotate_mem
  have hinv := coeffRotationInvariant_of_rotationCovariant hrot
  intro u hu a
  simp only [Dord, ← graphTrials_kinD_eq,
    coeff_graphTrials_eq_of_isLinearClass isLinearClass_kinD_Csector]
  exact hinv u hu a

/-- **Conjunct 3.** `q a = ofReal (d ‖a‖²)` for all `a`. -/
theorem q_eq_ofReal (a : ℂ) : q a = ENNReal.ofReal (dCoef * ‖a‖ ^ 2) :=
  coeff_graphTrials_eq_ofReal coeffRotationInvariant_Dord a

theorem q_ne_top (a : ℂ) : q a ≠ ⊤ := by
  rw [q_eq_ofReal]; exact ENNReal.ofReal_ne_top

theorem dCoef_nonneg : 0 ≤ dCoef := ENNReal.toReal_nonneg

/-- Zero trial: `d ≤ 1`. -/
theorem dCoef_le_one : dCoef ≤ 1 := by
  have := coeffReal_le_norm_sq (ν := palmLaw) (νs := GinInst.νs)
    (zeroAdmissible_graphTrials (GinInst.kin.trials Csector)) 1
  simpa [coeffReal, dCoef, q] using this

theorem quad_Sigma (a : ℂ) : quad Sigma a = dCoef * ‖a‖ ^ 2 := by
  simp only [quad, Sigma, vec2, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
    Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **Conjunct 6, first half.** `aᵀ Σ a = (q a).toReal`. -/
theorem quad_Sigma_eq_toReal (a : ℂ) : quad Sigma a = (q a).toReal := by
  rw [quad_Sigma, q_eq_ofReal, ENNReal.toReal_ofReal (by positivity [dCoef_nonneg])]

/-- **Conjunct 4.** `d₀ ≤ d` for any nonnegative witness of the ordinary lower bound. -/
theorem le_dCoef_of_lower {d₀ : ℝ} (hd₀ : 0 ≤ d₀)
    (h : ∀ e : ℂ, ‖e‖ = 1 → ∀ t ∈ Dord, ENNReal.ofReal d₀ ≤ action palmLaw GinInst.νs e t) :
    d₀ ≤ dCoef :=
  le_coeffReal_one (zeroAdmissible_graphTrials _) hd₀ (h 1 (by simp))

/-- **Conjunct 6, second half.** `d₀ ‖a‖² ≤ aᵀ Σ a`. -/
theorem lower_quad_Sigma {d₀ : ℝ} (hd : d₀ ≤ dCoef) (a : ℂ) : d₀ * ‖a‖ ^ 2 ≤ quad Sigma a := by
  rw [quad_Sigma]; exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)


def StaticDS0 (d₀ : ℝ) : Prop :=
  0 < d₀ ∧
  (∀ e : ℂ, ‖e‖ = 1 → ∀ t ∈ Dord, ENNReal.ofReal d₀ ≤ action palmLaw GinInst.νs e t) ∧
  (∀ a : ℂ, q a = ENNReal.ofReal (dCoef * ‖a‖ ^ 2)) ∧ d₀ ≤ dCoef ∧ dCoef ≤ 41 / 47 ∧
  (∀ a : ℂ, quad Sigma a = (q a).toReal ∧ d₀ * ‖a‖ ^ 2 ≤ quad Sigma a)

/-- **Five of the six conjuncts, unconditionally**, at the explicit T1a witness
(everything except `d ≤ 41/47`). -/
theorem staticDS0_five :
    0 < T1a.witness ∧
    (∀ e : ℂ, ‖e‖ = 1 → ∀ t ∈ Dord, ENNReal.ofReal T1a.witness ≤ action palmLaw GinInst.νs e t) ∧
    (∀ a : ℂ, q a = ENNReal.ofReal (dCoef * ‖a‖ ^ 2)) ∧ T1a.witness ≤ dCoef ∧
    (∀ a : ℂ, quad Sigma a = (q a).toReal ∧ T1a.witness * ‖a‖ ^ 2 ≤ quad Sigma a) := by
  have hlow := Ginibre.Limit.EdgeInf.t1a_ginibre.2.2.1
  have hle := le_dCoef_of_lower T1a.witness_pos.le hlow
  exact ⟨T1a.witness_pos, hlow, q_eq_ofReal, hle,
    fun a => ⟨quad_Sigma_eq_toReal a, lower_quad_Sigma hle a⟩⟩

/-- The node statement given only the upper bound. -/
theorem staticDS0_of_upper (hup : dCoef ≤ 41 / 47) : StaticDS0 T1a.witness := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := staticDS0_five
  exact ⟨h1, h2, h3, h4, hup, h6⟩

/-- **`d ≤ 41/47` from any ordinary-graph element with the Gaussian moments.** -/
theorem dCoef_le_of_graph_moments {x : H3 palmLaw GinInst.νs}
    (hx : x ∈ relaxedGraph palmLaw GinInst.νs
      (trialGraph palmLaw GinInst.νs (GinInst.kin.trials Csector)))
    (hm : ∫ η, ((x.2.1 : Conf → ℂ) η).re ∂palmLaw = -1 / 4)
    (hAB : (∫ η, ‖(x.2.1 : Conf → ℂ) η‖ ^ 2 ∂palmLaw) +
      ∫ p, ‖(x.2.2 : Conf × ℂ → ℂ) p‖ ^ 2 ∂GinInst.νs = 47 / 96) :
    dCoef ≤ 41 / 47 :=
  coeffReal_one_le_41_47 hx hm hAB

/-! ### One-point Campbell identity for `ν♯` (residual intensity) -/

/-- `E_ν Σ_{z ∈ η} F(z) = ∫ F(z) (1 − e^{−|z|²})/π dz` (from `lintegral_palmLaw_ordered 1`). -/
theorem lintegral_palmLaw_sum {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ η, ∫⁻ z, F z ∂η.toMeasure ∂palmLaw =
      ∫⁻ z, F z * ENNReal.ofReal ((1 - Real.exp (-‖z‖ ^ 2)) / Real.pi) := by
  let G : (Fin 1 → ℂ) → ℝ≥0∞ := fun q => F (q 0)
  have hG : Measurable G := hF.comp (measurable_pi_apply 0)
  have hcount (η : Conf) : ∑' ι : Fin 1 ↪ Occ η, G (tuple η ι) = ∫⁻ z, F z ∂η.toMeasure := by
    rw [lintegral_eq_tsum_occ, ← (embOneEquiv η).tsum_eq]
    rfl
  have h := PalmCorollary.lintegral_palmLaw_ordered 1 hG
  simp_rw [hcount] at h
  rw [h]
  have hmp := (volume_preserving_funUnique (Fin 1) ℂ)
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding]
  refine lintegral_congr fun q => ?_
  rw [PalmCorollary.rootedDensity_one]
  rfl

/-- **Marked Campbell identity.** `∫ F(z) dν♯(η,z) = ∫ F(z) (1 − e^{−|z|²})/π dz`. -/
theorem lintegral_νs_mark {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p.2 ∂GinInst.νs =
      ∫⁻ z, F z * ENNReal.ofReal ((1 - Real.exp (-‖z‖ ^ 2)) / Real.pi) := by
  rw [GinInst.ginMarkingId (fun p : Conf × ℂ => F p.2) (hF.comp measurable_snd)]
  exact lintegral_palmLaw_sum hF

/-! ### The Gaussian trial of E l.204–209 / N l.598–651 -/

/-- `f(z) = Re(z) e^{−|z|²}`. -/
def gaussF (z : ℂ) : ℝ := z.re * Real.exp (-‖z‖ ^ 2)

/-- The complex gradient `h(z) = (1 − |z|² − z²) e^{−|z|²}` of `f`. -/
def gaussH (z : ℂ) : ℂ := (1 - ((‖z‖ ^ 2 : ℝ) : ℂ) - z ^ 2) * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ)

/-- The Gaussian trial triple `(Σ f, Σ h, h)` (E l.208: `g = Σ f`, `Dg = Σ h`, `∇g = h`). -/
def gaussTrial : Trial Conf (Conf × ℂ) :=
  ⟨fun η => ∫ z, gaussF z ∂η.toMeasure, fun η => ∫ z, gaussH z ∂η.toMeasure,
    fun p => gaussH p.2⟩

theorem continuous_gaussH : Continuous gaussH := by
  unfold gaussH
  fun_prop

/-- The residual intensity `ρ₁⁰(z) = (1 − e^{−|z|²})/π ≥ 0`. -/
def resInt (z : ℂ) : ℝ := (1 - Real.exp (-‖z‖ ^ 2)) / Real.pi

theorem resInt_nonneg (z : ℂ) : 0 ≤ resInt z := by
  unfold resInt
  apply div_nonneg _ Real.pi_pos.le
  rw [sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
  positivity

/-! ### Planar calculus: `J = ∫ |h|² ρ₁⁰ = 13/54` (exact; radial Gaussian moments via
`Complex.integral_rpow_mul_exp_neg_mul_rpow` and the quarter-turn symmetry `z ↦ i z`) -/

lemma norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma norm_gaussH_sq (z : ℂ) : ‖gaussH z‖ ^ 2 =
    ((1 - ‖z‖ ^ 2) ^ 2 + (‖z‖ ^ 2) ^ 2 - 2 * (1 - ‖z‖ ^ 2) * (z.re ^ 2 - z.im ^ 2)) *
      Real.exp (-‖z‖ ^ 2) ^ 2 := by
  unfold gaussH
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
    Complex.normSq_apply]
  congr 1
  have h := norm_sq_eq_re_im z
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.sub_im, Complex.one_im,
    Complex.ofReal_im, sq, Complex.mul_re, Complex.mul_im]
  rw [sq] at h
  rw [h]
  ring

/-- Radial Gaussian moments on `ℂ`. -/
lemma integral_radial (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ z : ℂ, ‖z‖ ^ (2 * n) * Real.exp (-b * ‖z‖ ^ 2) = Real.pi * n.factorial / b ^ (n + 1) := by
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2 * n : ℕ) : ℝ))
    (b := b) (by norm_num) (by have : (0:ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_nonneg _; linarith) hb
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  rw [h]
  have e1 : (((2 * n : ℕ) : ℝ) + 2) / 2 = (n : ℝ) + 1 := by push_cast; ring
  have e2 : -(((2 * n : ℕ) : ℝ) + 2) / 2 = -(((n + 1 : ℕ) : ℝ)) := by push_cast; ring
  rw [e1, e2, Real.Gamma_nat_eq_factorial, Real.rpow_neg hb.le, Real.rpow_natCast]
  field_simp

lemma integrable_radial (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ℂ => ‖z‖ ^ (2 * n) * Real.exp (-b * ‖z‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_radial n hb]
  have := Real.pi_pos
  have : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  positivity

/-- The radial term `‖z‖^{2n} e^{−b‖z‖²}`. -/
def radT (n : ℕ) (b : ℝ) (z : ℂ) : ℝ := ‖z‖ ^ (2 * n) * Real.exp (-b * ‖z‖ ^ 2)

/-- `Ψ = (1 − 2s + 2s²)(e^{−2s} − e^{−3s})`, `s = ‖z‖²`. -/
def psiJ (z : ℂ) : ℝ :=
  radT 0 2 z - 2 * radT 1 2 z + 2 * radT 2 2 z - radT 0 3 z + 2 * radT 1 3 z - 2 * radT 2 3 z

lemma integrable_psiJ : Integrable psiJ := by
  have h := fun n b (hb : (0:ℝ) < b) => integrable_radial n hb
  unfold psiJ radT
  exact ((((((h 0 2 (by norm_num)).sub ((h 1 2 (by norm_num)).const_mul 2)).add
    ((h 2 2 (by norm_num)).const_mul 2)).sub (h 0 3 (by norm_num))).add
    ((h 1 3 (by norm_num)).const_mul 2)).sub ((h 2 3 (by norm_num)).const_mul 2))

lemma integral_psiJ : ∫ z, psiJ z = Real.pi * (13 / 54) := by
  have h := fun n b (hb : (0:ℝ) < b) => integrable_radial n hb
  have v := fun n b (hb : (0:ℝ) < b) => integral_radial n hb
  unfold psiJ
  simp only [radT]
  rw [integral_sub, integral_add, integral_sub, integral_add, integral_sub,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    v 0 2 (by norm_num), v 1 2 (by norm_num), v 2 2 (by norm_num), v 0 3 (by norm_num),
    v 1 3 (by norm_num), v 2 3 (by norm_num)]
  · simp [Nat.factorial]; ring
  all_goals first
    | exact h _ _ (by norm_num)
    | exact (h _ _ (by norm_num)).const_mul _
    | exact (h 0 2 (by norm_num)).sub ((h 1 2 (by norm_num)).const_mul 2)
    | exact ((h 0 2 (by norm_num)).sub ((h 1 2 (by norm_num)).const_mul 2)).add
        ((h 2 2 (by norm_num)).const_mul 2)
    | exact (((h 0 2 (by norm_num)).sub ((h 1 2 (by norm_num)).const_mul 2)).add
        ((h 2 2 (by norm_num)).const_mul 2)).sub (h 0 3 (by norm_num))
    | exact ((((h 0 2 (by norm_num)).sub ((h 1 2 (by norm_num)).const_mul 2)).add
        ((h 2 2 (by norm_num)).const_mul 2)).sub (h 0 3 (by norm_num))).add
        ((h 1 3 (by norm_num)).const_mul 2)

/-- The quarter turn. -/
def quarter : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩

lemma rotation_quarter (z : ℂ) : rotation quarter z = Complex.I * z := rfl

def Gj (z : ℂ) : ℝ := ‖gaussH z‖ ^ 2 * resInt z

lemma exp_two_three (s : ℝ) :
    Real.exp (-s) ^ 2 * (1 - Real.exp (-s)) = Real.exp (-2 * s) - Real.exp (-3 * s) := by
  have h2 : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : Real.exp (-3 * s) = Real.exp (-s) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2, h3]; ring

lemma Gj_add_quarter (z : ℂ) : Gj z + Gj (Complex.I * z) = 2 / Real.pi * psiJ z := by
  have hn : ‖Complex.I * z‖ = ‖z‖ := by simp
  unfold Gj resInt
  rw [norm_gaussH_sq, norm_gaussH_sq, hn]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add]
  unfold psiJ radT
  have h2 : Real.exp (-2 * ‖z‖ ^ 2) = Real.exp (-‖z‖ ^ 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : Real.exp (-3 * ‖z‖ ^ 2) = Real.exp (-‖z‖ ^ 2) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  simp only [pow_zero, mul_zero, one_mul, mul_one]
  rw [h2, h3]
  field_simp
  ring

lemma Gj_nonneg (z : ℂ) : 0 ≤ Gj z := by
  unfold Gj resInt
  apply mul_nonneg (sq_nonneg _)
  apply div_nonneg _ Real.pi_pos.le
  rw [sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
  positivity

lemma measurable_Gj : Measurable Gj := by
  unfold Gj resInt gaussH
  fun_prop

lemma integrable_Gj : Integrable Gj := by
  refine (integrable_psiJ.const_mul (2 / Real.pi)).mono' measurable_Gj.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Gj_nonneg z), ← Gj_add_quarter z]
  linarith [Gj_nonneg (Complex.I * z)]

lemma integral_Gj_quarter : ∫ z, Gj (Complex.I * z) = ∫ z, Gj z := by
  have hmp := (rotation quarter).measurePreserving
  have := hmp.integral_comp (rotation quarter).toHomeomorph.measurableEmbedding Gj
  simpa only [rotation_quarter] using this

/-- **`J = E Σ |h|² = 13/54`** (planar form). -/
theorem integral_Gj : ∫ z, Gj z = 13 / 54 := by
  have hq : Integrable fun z => Gj (Complex.I * z) := by
    have hmp := (rotation quarter).measurePreserving
    have := (hmp.integrable_comp_emb (rotation quarter).toHomeomorph.measurableEmbedding).2
      integrable_Gj
    simpa only [Function.comp_def, rotation_quarter] using this
  have hsum : ∫ z, (Gj z + Gj (Complex.I * z)) = 2 / Real.pi * (Real.pi * (13 / 54)) := by
    simp_rw [Gj_add_quarter]
    rw [integral_const_mul, integral_psiJ]
  rw [integral_add integrable_Gj hq, integral_Gj_quarter] at hsum
  have := Real.pi_pos
  field_simp at hsum
  linarith

/-- **Reduction of the `energy` input to a planar integral**:
`∫ ‖∇g‖² dν♯ = ∫_ℂ |h(z)|² (1 − e^{−|z|²})/π dz` (Bochner integrals of nonnegative functions;
no integrability hypothesis). The planar value `13/54` is the remaining calculus. -/
theorem energy_eq_planar :
    ∫ p, ‖gaussTrial.grad p‖ ^ 2 ∂GinInst.νs = ∫ z, ‖gaussH z‖ ^ 2 * resInt z := by
  have hm : Measurable fun z => ‖gaussH z‖ ^ 2 := (continuous_gaussH.norm.pow 2).measurable
  have hF : Measurable fun z => ENNReal.ofReal (‖gaussH z‖ ^ 2) := ENNReal.measurable_ofReal.comp hm
  have h1 : ∫ p, ‖gaussTrial.grad p‖ ^ 2 ∂GinInst.νs =
      (∫⁻ p, ENNReal.ofReal (‖gaussH p.2‖ ^ 2) ∂GinInst.νs).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => by positivity)
      (hm.comp measurable_snd).aestronglyMeasurable
  rw [h1, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun z => mul_nonneg (by positivity) (resInt_nonneg z))
      ((hm.mul (by unfold resInt; fun_prop)).aestronglyMeasurable)]
  congr 1
  change ∫⁻ p, (fun z => ENNReal.ofReal (‖gaussH z‖ ^ 2)) p.2 ∂GinInst.νs = _
  rw [lintegral_νs_mark hF]
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  rfl

/-- **The `energy` input, proved:** `∫ ‖∇g‖² dν♯ = J = 13/54`. -/
theorem gauss_energy : ∫ p, ‖gaussTrial.grad p‖ ^ 2 ∂GinInst.νs = 13 / 54 := by
  rw [energy_eq_planar]
  exact integral_Gj

/-! ### Planar calculus: `m = ∫ Re h · ρ₁⁰ = −1/4` -/

lemma re_gaussH (z : ℂ) : (gaussH z).re = (1 - ‖z‖ ^ 2 - (z.re ^ 2 - z.im ^ 2)) * Real.exp (-‖z‖ ^ 2) := by
  unfold gaussH
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  congr 1
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, sq, Complex.mul_re]

lemma norm_gaussH_le (z : ℂ) : ‖gaussH z‖ ≤ (1 + 2 * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2) := by
  unfold gaussH
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  gcongr
  calc ‖1 - ((‖z‖ ^ 2 : ℝ) : ℂ) - z ^ 2‖ ≤ ‖(1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ)‖ + ‖z ^ 2‖ := norm_sub_le _ _
    _ ≤ (‖(1 : ℂ)‖ + ‖((‖z‖ ^ 2 : ℝ) : ℂ)‖) + ‖z ^ 2‖ := by gcongr; exact norm_sub_le _ _
    _ = 1 + 2 * ‖z‖ ^ 2 := by
      rw [norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_pow]
      ring

lemma resInt_le (z : ℂ) : resInt z ≤ 1 / Real.pi := by
  unfold resInt
  gcongr
  linarith [Real.exp_pos (-‖z‖ ^ 2)]

def Mj (z : ℂ) : ℝ := (gaussH z).re * resInt z

def psiM (z : ℂ) : ℝ := radT 0 1 z - radT 1 1 z - radT 0 2 z + radT 1 2 z

lemma integral_psiM : ∫ z, psiM z = Real.pi * (-1 / 4) := by
  have h := fun n b (hb : (0:ℝ) < b) => integrable_radial n hb
  have v := fun n b (hb : (0:ℝ) < b) => integral_radial n hb
  unfold psiM
  simp only [radT]
  rw [integral_add, integral_sub, integral_sub,
    v 0 1 (by norm_num), v 1 1 (by norm_num), v 0 2 (by norm_num), v 1 2 (by norm_num)]
  · simp [Nat.factorial]; ring
  all_goals first
    | exact h _ _ (by norm_num)
    | exact (h 0 1 (by norm_num)).sub (h 1 1 (by norm_num))
    | exact ((h 0 1 (by norm_num)).sub (h 1 1 (by norm_num))).sub (h 0 2 (by norm_num))

lemma Mj_add_quarter (z : ℂ) : Mj z + Mj (Complex.I * z) = 2 / Real.pi * psiM z := by
  have hn : ‖Complex.I * z‖ = ‖z‖ := by simp
  unfold Mj resInt
  rw [re_gaussH, re_gaussH, hn]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add]
  unfold psiM radT
  have h2 : Real.exp (-2 * ‖z‖ ^ 2) = Real.exp (-‖z‖ ^ 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h1 : Real.exp (-1 * ‖z‖ ^ 2) = Real.exp (-‖z‖ ^ 2) := by
    congr 1; ring
  simp only [pow_zero, mul_zero, one_mul, mul_one]
  rw [h2, h1]
  field_simp
  ring

lemma measurable_Mj : Measurable Mj := by
  unfold Mj resInt gaussH
  fun_prop

lemma abs_Mj_le (z : ℂ) : |Mj z| ≤ 1 / Real.pi * (radT 0 1 z + 2 * radT 1 1 z) := by
  unfold Mj radT
  rw [abs_mul, abs_of_nonneg (resInt_nonneg z)]
  have h1 : |(gaussH z).re| ≤ (1 + 2 * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2) :=
    (Complex.abs_re_le_norm _).trans (norm_gaussH_le z)
  have h2 := resInt_le z
  have h3 : 0 ≤ (1 + 2 * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2) := by positivity
  calc |(gaussH z).re| * resInt z ≤ (1 + 2 * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2) * (1 / Real.pi) :=
        mul_le_mul h1 h2 (resInt_nonneg z) h3
    _ = _ := by simp only [pow_zero, mul_zero, one_mul, mul_one, neg_mul]; ring

lemma integrable_Mj : Integrable Mj := by
  have h := fun n b (hb : (0:ℝ) < b) => integrable_radial n hb
  refine ((((h 0 1 (by norm_num)).add ((h 1 1 (by norm_num)).const_mul 2)).const_mul
    (1 / Real.pi))).mono' measurable_Mj.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact abs_Mj_le z

/-- **`m = E Σ Re h = −1/4`** (planar form). -/
theorem integral_Mj : ∫ z, Mj z = -1 / 4 := by
  have hq : Integrable fun z => Mj (Complex.I * z) := by
    have hmp := (rotation quarter).measurePreserving
    have := (hmp.integrable_comp_emb (rotation quarter).toHomeomorph.measurableEmbedding).2
      integrable_Mj
    simpa only [Function.comp_def, rotation_quarter] using this
  have hq' : ∫ z, Mj (Complex.I * z) = ∫ z, Mj z := by
    have hmp := (rotation quarter).measurePreserving
    have := hmp.integral_comp (rotation quarter).toHomeomorph.measurableEmbedding Mj
    simpa only [rotation_quarter] using this
  have hsum : ∫ z, (Mj z + Mj (Complex.I * z)) = 2 / Real.pi * (Real.pi * (-1 / 4)) := by
    simp_rw [Mj_add_quarter]
    rw [integral_const_mul, integral_psiM]
  rw [integral_add integrable_Mj hq, hq'] at hsum
  have := Real.pi_pos
  field_simp at hsum
  linarith

/-! ### Signed one-point Campbell step for the mean -/

lemma enorm_gaussH_mul_le (z : ℂ) :
    ‖gaussH z‖ₑ * ENNReal.ofReal (resInt z) ≤
      ENNReal.ofReal (1 / Real.pi * (radT 0 1 z + 2 * radT 1 1 z)) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h1 := norm_gaussH_le z
  have h2 := resInt_le z
  have h3 : 0 ≤ (1 + 2 * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2) := by positivity
  calc ‖gaussH z‖ * resInt z ≤ (1 + 2 * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2) * (1 / Real.pi) :=
        mul_le_mul h1 h2 (resInt_nonneg z) h3
    _ = _ := by unfold radT; simp only [pow_zero, mul_zero, one_mul, mul_one, neg_mul]; ring

theorem lintegral_gaussH_lt_top :
    ∫⁻ η, ∫⁻ z, ‖gaussH z‖ₑ ∂η.toMeasure ∂palmLaw < ⊤ := by
  have h := fun n b (hb : (0:ℝ) < b) => integrable_radial n hb
  have hb : Integrable (fun z => 1 / Real.pi * (radT 0 1 z + 2 * radT 1 1 z)) :=
    ((h 0 1 (by norm_num)).add ((h 1 1 (by norm_num)).const_mul 2)).const_mul _
  rw [lintegral_palmLaw_sum continuous_gaussH.enorm.measurable]
  calc _ ≤ ∫⁻ z, ENNReal.ofReal (1 / Real.pi * (radT 0 1 z + 2 * radT 1 1 z)) :=
        lintegral_mono fun z => enorm_gaussH_mul_le z
    _ < ⊤ := hb.lintegral_lt_top

theorem measurable_lintegral_conf {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun η : Conf => ∫⁻ z, F z ∂η.toMeasure :=
  hF.lintegral_kernel (κ := confKernel)

/-- For `palmLaw`-a.e. `η`, `h` is integrable against the counting measure of `η`. -/
theorem ae_integrable_gaussH : ∀ᵐ η ∂palmLaw, Integrable gaussH η.toMeasure := by
  filter_upwards [ae_lt_top (measurable_lintegral_conf continuous_gaussH.enorm.measurable)
    lintegral_gaussH_lt_top.ne] with η hη
  exact ⟨continuous_gaussH.aestronglyMeasurable, hη⟩

/-- **The `mean` input, proved:** `E_ν Re Σ h = −1/4`. -/
theorem gauss_mean : ∫ η, (gaussTrial.D η).re ∂palmLaw = -1 / 4 := by
  set uP : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal ((gaussH z).re) with huP
  set uN : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (-(gaussH z).re) with huN
  have hre : Measurable fun z => (gaussH z).re := Complex.measurable_re.comp continuous_gaussH.measurable
  have mP : Measurable uP := ENNReal.measurable_ofReal.comp hre
  have mN : Measurable uN := ENNReal.measurable_ofReal.comp hre.neg
  have cP : ∫⁻ η, ∫⁻ z, uP z ∂η.toMeasure ∂palmLaw = ∫⁻ z, ENNReal.ofReal (Mj z) := by
    rw [lintegral_palmLaw_sum mP]
    refine lintegral_congr fun z => ?_
    rw [huP, Mj, ENNReal.ofReal_mul' (resInt_nonneg z)]
    rfl
  have cN : ∫⁻ η, ∫⁻ z, uN z ∂η.toMeasure ∂palmLaw = ∫⁻ z, ENNReal.ofReal (-Mj z) := by
    rw [lintegral_palmLaw_sum mN]
    refine lintegral_congr fun z => ?_
    rw [huN, Mj, ← neg_mul, ENNReal.ofReal_mul' (resInt_nonneg z)]
    rfl
  have fP : ∫⁻ η, ∫⁻ z, uP z ∂η.toMeasure ∂palmLaw ≠ ⊤ := by
    rw [cP]; exact integrable_Mj.lintegral_lt_top.ne
  have fN : ∫⁻ η, ∫⁻ z, uN z ∂η.toMeasure ∂palmLaw ≠ ⊤ := by
    rw [cN]; exact integrable_Mj.neg.lintegral_lt_top.ne
  have aP := (measurable_lintegral_conf mP).aemeasurable (μ := palmLaw)
  have aN := (measurable_lintegral_conf mN).aemeasurable (μ := palmLaw)
  have hae : (fun η => (gaussTrial.D η).re) =ᵐ[palmLaw] fun η =>
      (∫⁻ z, uP z ∂η.toMeasure).toReal - (∫⁻ z, uN z ∂η.toMeasure).toReal := by
    filter_upwards [ae_integrable_gaussH] with η hη
    change (∫ z, gaussH z ∂η.toMeasure).re = _
    have h1 : ∫ z, (gaussH z).re ∂η.toMeasure = (∫ z, gaussH z ∂η.toMeasure).re :=
      integral_re hη
    have h2 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (f := fun z => (gaussH z).re) hη.re
    rw [← h1, h2]
  rw [integral_congr_ae hae,
    integral_sub (integrable_toReal_of_lintegral_ne_top aP fP)
      (integrable_toReal_of_lintegral_ne_top aN fN),
    integral_toReal aP (ae_lt_top' aP fP), integral_toReal aN (ae_lt_top' aN fN), cP, cN,
    ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part integrable_Mj, integral_Mj]

/-- **The `L²(ν♯)` clause for `∇g`, proved** (finite energy `J = 13/54 ≠ 0`). -/
theorem gauss_grad_memLp : MemLp gaussTrial.grad 2 GinInst.νs := by
  have hm : AEStronglyMeasurable gaussTrial.grad GinInst.νs :=
    (continuous_gaussH.measurable.comp measurable_snd).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).2 (Integrable.of_integral_ne_zero ?_)
  rw [gauss_energy]; norm_num







structure GaussTrialFacts : Prop where
  valL2 : MemLp gaussTrial.val 2 palmLaw
  DL2 : MemLp gaussTrial.D 2 palmLaw
  mem : gaussTrial.toH3 (ν := palmLaw) (νs := GinInst.νs) ⟨valL2, DL2, gauss_grad_memLp⟩ ∈
    relaxedGraph palmLaw GinInst.νs (trialGraph palmLaw GinInst.νs (GinInst.kin.trials Csector))
  secondD : ∫ η, ‖gaussTrial.D η‖ ^ 2 ∂palmLaw = 215 / 864

/-- **Upper bound `d ≤ 41/47`, conditional on `GaussTrialFacts`.** -/
theorem dCoef_le_41_47 (h : GaussTrialFacts) : dCoef ≤ 41 / 47 := by
  have hD := MemLp.coeFn_toLp h.DL2
  have hg := MemLp.coeFn_toLp gauss_grad_memLp
  refine dCoef_le_of_graph_moments h.mem ?_ ?_
  · rw [← gauss_mean]
    exact integral_congr_ae (hD.mono fun η hη => by simp only [Trial.toH3]; rw [hη])
  · have e1 : ∫ η, ‖((gaussTrial.toH3 (ν := palmLaw) (νs := GinInst.νs) ⟨h.valL2, h.DL2, gauss_grad_memLp⟩).2.1 : Conf → ℂ) η‖ ^ 2 ∂palmLaw = 215 / 864 := by
      rw [← h.secondD]
      exact integral_congr_ae (hD.mono fun η hη => by simp only [Trial.toH3]; rw [hη])
    have e2 : ∫ p, ‖((gaussTrial.toH3 (ν := palmLaw) (νs := GinInst.νs) ⟨h.valL2, h.DL2, gauss_grad_memLp⟩).2.2 : Conf × ℂ → ℂ) p‖ ^ 2 ∂GinInst.νs = 13 / 54 := by
      rw [← gauss_energy]
      exact integral_congr_ae (hg.mono fun p hp => by simp only [Trial.toH3]; rw [hp])
    rw [e1, e2]; norm_num

/-- **Node dS0 (all six conjuncts) at the T1a witness, conditional on `GaussTrialFacts`.** -/
theorem staticDS0_of_gaussTrialFacts (h : GaussTrialFacts) : StaticDS0 T1a.witness :=
  staticDS0_of_upper (dCoef_le_41_47 h)

end Ginibre

end

end Ginibre.Static.DS0
