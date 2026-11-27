import Ginibre.Static.Defs





















namespace Ginibre.Static

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]

/-- The coordinate directions `e₁ = 1`, `e₂ = i` of the plane `ℂ ≅ ℝ²`. -/
def coordDir : Fin 2 → ℂ := ![1, Complex.I]

@[simp] lemma coordDir_zero : coordDir 0 = 1 := rfl
@[simp] lemma coordDir_one : coordDir 1 = Complex.I := rfl

lemma norm_coordDir (p : Fin 2) : ‖coordDir p‖ = 1 := by
  fin_cases p <;> simp [coordDir]

/-! ## The two propositions -/




def StaticPositiveDiffusion (ν : Measure Ω) (νs : Measure Ωs) (K : Set (Trial Ω Ωs)) : Prop :=
  ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ e : ℂ, ‖e‖ = 1 → ∀ t ∈ K, ENNReal.ofReal d₀ ≤ action ν νs e t



def Z1 (ν : Measure Ω) (νs : Measure Ωs) (K : Set (Trial Ω Ωs)) : Prop :=
  ∀ p : Fin 2, ∀ δ : ℝ, 0 < δ → ∃ t ∈ K, action ν νs (coordDir p) t < ENNReal.ofReal δ

variable {ν : Measure Ω} {νs : Measure Ωs} {K K' : Set (Trial Ω Ωs)}

/-! ## Reformulations through the coefficient -/

lemma staticPositiveDiffusion_iff_coeff :
    StaticPositiveDiffusion ν νs K ↔
      ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ e : ℂ, ‖e‖ = 1 → ENNReal.ofReal d₀ ≤ coeff ν νs K e := by
  simp only [StaticPositiveDiffusion, le_coeff_iff]

lemma Z1_iff_coeff : Z1 ν νs K ↔ ∀ p : Fin 2, coeff ν νs K (coordDir p) = 0 := by
  constructor
  · intro h p
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    obtain ⟨t, ht, hlt⟩ := h p ε (by exact_mod_cast hε)
    rw [zero_add]
    exact (coeff_le_action ht _).trans (hlt.le.trans (by simp))
  · intro h p δ hδ
    have : coeff ν νs K (coordDir p) < ENNReal.ofReal δ := by
      rw [h p]; exact ENNReal.ofReal_pos.2 hδ
    unfold coeff at this
    obtain ⟨t, hlt⟩ := iInf_lt_iff.1 this
    obtain ⟨ht, hlt'⟩ := iInf_lt_iff.1 hlt
    exact ⟨t, ht, hlt'⟩

lemma not_Z1_iff_coeff : ¬ Z1 ν νs K ↔ ∃ p : Fin 2, 0 < coeff ν νs K (coordDir p) := by
  simp only [Z1_iff_coeff, not_forall, pos_iff_ne_zero]

/-! ## T2a: P1 ⇒ ¬Z1 (unconditional) -/

/-- **T2a.** `StaticPositiveDiffusion K → ¬ Z1 K`, for every class `K` (same action, same
class).  No hypothesis. -/
theorem not_Z1_of_staticPositiveDiffusion (h : StaticPositiveDiffusion ν νs K) :
    ¬ Z1 ν νs K := by
  obtain ⟨d₀, hd₀, hle⟩ := h
  intro hZ
  obtain ⟨t, ht, hlt⟩ := hZ 0 d₀ hd₀
  exact absurd (hle (coordDir 0) (norm_coordDir 0) t ht) (not_le.2 hlt)

/-! ## T2d: transfer -/

/-- Positivity transfers to any class whose coefficient is pointwise at least as large. -/
theorem staticPositiveDiffusion_of_coeff_le (hK : ∀ a, coeff ν νs K a ≤ coeff ν νs K' a)
    (h : StaticPositiveDiffusion ν νs K) : StaticPositiveDiffusion ν νs K' := by
  rw [staticPositiveDiffusion_iff_coeff] at h ⊢
  obtain ⟨d₀, hd₀, hle⟩ := h
  exact ⟨d₀, hd₀, fun e he => (hle e he).trans (hK e)⟩

/-- **T2d.** `(∀ a, d_K a ≤ d_K' a) → P1 K → ¬ Z1 K'`. -/
theorem not_Z1_of_coeff_le (hK : ∀ a, coeff ν νs K a ≤ coeff ν νs K' a)
    (h : StaticPositiveDiffusion ν νs K) : ¬ Z1 ν νs K' :=
  not_Z1_of_staticPositiveDiffusion (staticPositiveDiffusion_of_coeff_le hK h)

/-- **T2a corollary.** `¬ Z1 K'` for every subclass `K' ⊆ K` (same action, same units). -/
theorem not_Z1_of_subset (hK : K' ⊆ K) (h : StaticPositiveDiffusion ν νs K) :
    ¬ Z1 ν νs K' :=
  not_Z1_of_coeff_le (fun a => coeff_mono hK a) h

/-- Positivity on the relaxed graph restricts to the `L²` trials of the generating class
(conditional statement; positivity on the graph is the hypothesis). -/
theorem staticPositiveDiffusion_of_graphTrials {T : Set (Trial Ω Ωs)}
    (h : StaticPositiveDiffusion ν νs (graphTrials ν νs T)) :
    StaticPositiveDiffusion ν νs
      {t | t ∈ T ∧ MemLp t.val 2 ν ∧ MemLp t.D 2 ν ∧ MemLp t.grad 2 νs} := by
  obtain ⟨d₀, hd₀, hle⟩ := h
  refine ⟨d₀, hd₀, fun e he t ht => ?_⟩
  obtain ⟨htT, hv, hD, hg⟩ := ht
  obtain ⟨s, hs, hact⟩ := exists_mem_graphTrials htT hv hD hg
  exact (hle e he s hs).trans (hact e).le

/-! ## T2b: the corrected converse, under explicit hypotheses -/

/-- Rotation invariance of the coefficient: `d(u a) = d(a)` for every unit `u`. -/
def CoeffRotationInvariant (ν : Measure Ω) (νs : Measure Ωs) (K : Set (Trial Ω Ωs)) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → ∀ a : ℂ, coeff ν νs K (u * a) = coeff ν νs K a

/-- Trial-level rotation covariance: every trial has a rotated partner in the class whose
action in the rotated direction is no larger. -/
def RotationCovariant (ν : Measure Ω) (νs : Measure Ωs) (K : Set (Trial Ω Ωs)) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → ∀ a : ℂ, ∀ t ∈ K, ∃ t' ∈ K, action ν νs (u * a) t' ≤ action ν νs a t

/-- Radial quadratic coefficient: `d(a) = ofReal (c ‖a‖²)` for one real `c`. -/
def CoeffRadialQuadratic (ν : Measure Ω) (νs : Measure Ωs) (K : Set (Trial Ω Ωs)) : Prop :=
  ∃ c : ℝ, ∀ a : ℂ, coeff ν νs K a = ENNReal.ofReal (c * ‖a‖ ^ 2)

lemma coeff_mul_le_of_rotationCovariant (h : RotationCovariant ν νs K) {u : ℂ} (hu : ‖u‖ = 1)
    (a : ℂ) : coeff ν νs K (u * a) ≤ coeff ν νs K a := by
  refine le_coeff_iff.2 fun t ht => ?_
  obtain ⟨t', ht', hle⟩ := h u hu a t ht
  exact (coeff_le_action ht' _).trans hle

/-- Trial-level covariance implies invariance of the coefficient. -/
theorem coeffRotationInvariant_of_rotationCovariant (h : RotationCovariant ν νs K) :
    CoeffRotationInvariant ν νs K := by
  intro u hu a
  refine le_antisymm (coeff_mul_le_of_rotationCovariant h hu a) ?_
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hinv : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
  have := coeff_mul_le_of_rotationCovariant h hinv (u * a)
  rwa [← mul_assoc, inv_mul_cancel₀ hu0, one_mul] at this




theorem rotationCovariant_of_stable
    (h : ∀ u : ℂ, ‖u‖ = 1 → ∃ (ρ : Ω ≃ᵐ Ω) (ρs : Ωs ≃ᵐ Ωs), MeasurePreserving ρ ν ν ∧
      MeasurePreserving ρs νs νs ∧ ∀ t ∈ K, t.rotate u ρ ρs ∈ K) :
    RotationCovariant ν νs K := by
  intro u hu a t ht
  obtain ⟨ρ, ρs, hρ, hρs, hK⟩ := h u hu
  exact ⟨t.rotate u ρ ρs, hK t ht, (action_rotate hu hρ hρs a t).le⟩

/-- A radial quadratic coefficient is rotation invariant. -/
theorem coeffRotationInvariant_of_radialQuadratic (h : CoeffRadialQuadratic ν νs K) :
    CoeffRotationInvariant ν νs K := by
  obtain ⟨c, hc⟩ := h
  intro u hu a
  rw [hc, hc, norm_mul, hu, one_mul]

/-- **T2b (rotation-invariance form).** Under rotation invariance of the coefficient,
`¬ Z1 K → StaticPositiveDiffusion K`. -/
theorem staticPositiveDiffusion_of_not_Z1 (hrot : CoeffRotationInvariant ν νs K)
    (h : ¬ Z1 ν νs K) : StaticPositiveDiffusion ν νs K := by
  simp only [Z1, not_forall, not_exists, not_and, not_lt] at h
  obtain ⟨p, δ, hδ, hle⟩ := h
  refine ⟨δ, hδ, fun e he t ht => ?_⟩
  have hp : coordDir p ≠ 0 := by
    intro h0; have := norm_coordDir p; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hu : ‖e / coordDir p‖ = 1 := by rw [norm_div, he, norm_coordDir, div_one]
  have heq : e = (e / coordDir p) * coordDir p := by field_simp
  have hcoeff : ENNReal.ofReal δ ≤ coeff ν νs K (coordDir p) := le_coeff_iff.2 hle
  calc ENNReal.ofReal δ ≤ coeff ν νs K (coordDir p) := hcoeff
    _ = coeff ν νs K e := by rw [heq, hrot _ hu]
    _ ≤ action ν νs e t := coeff_le_action ht e

/-- **T2b (equivalence form).** Under rotation invariance, `P1 K ↔ ¬ Z1 K`. -/
theorem staticPositiveDiffusion_iff_not_Z1 (hrot : CoeffRotationInvariant ν νs K) :
    StaticPositiveDiffusion ν νs K ↔ ¬ Z1 ν νs K :=
  ⟨not_Z1_of_staticPositiveDiffusion, staticPositiveDiffusion_of_not_Z1 hrot⟩

/-- **T2b (trial-level covariance form).** -/
theorem staticPositiveDiffusion_iff_not_Z1_of_rotationCovariant (h : RotationCovariant ν νs K) :
    StaticPositiveDiffusion ν νs K ↔ ¬ Z1 ν νs K :=
  staticPositiveDiffusion_iff_not_Z1 (coeffRotationInvariant_of_rotationCovariant h)

/-- **T2b (radial quadratic form).** -/
theorem staticPositiveDiffusion_iff_not_Z1_of_radialQuadratic (h : CoeffRadialQuadratic ν νs K) :
    StaticPositiveDiffusion ν νs K ↔ ¬ Z1 ν νs K :=
  staticPositiveDiffusion_iff_not_Z1 (coeffRotationInvariant_of_radialQuadratic h)

/-! ## Non-vacuity: the zero trial -/

/-- Admissibility of an a.e.-zero trial (its `D` and `grad` vanish a.e.). -/
def ZeroAdmissible (ν : Measure Ω) (νs : Measure Ωs) (K : Set (Trial Ω Ωs)) : Prop :=
  ∃ t ∈ K, t.D =ᵐ[ν] 0 ∧ t.grad =ᵐ[νs] 0

lemma zeroAdmissible_of_zero_mem (h : (0 : Trial Ω Ωs) ∈ K) : ZeroAdmissible ν νs K :=
  ⟨0, h, Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩

/-- For a core `C` containing the zero function, the trial class is zero-admissible. -/
lemma zeroAdmissible_trials (κ : Kinematics Ω Ωs) {C : Set (Ω → ℝ)} (h0 : (0 : Ω → ℝ) ∈ C) :
    ZeroAdmissible ν νs (κ.trials C) :=
  zeroAdmissible_of_zero_mem (κ.zero_mem_trials h0)

/-- The relaxed graph of any trial class is zero-admissible (it is a submodule). -/
lemma zeroAdmissible_graphTrials (T : Set (Trial Ω Ωs)) :
    ZeroAdmissible ν νs (graphTrials ν νs T) :=
  ⟨_, toTrial_zero_mem_graphTrials ν νs T, toTrial_zero_ae ν νs⟩

variable [IsProbabilityMeasure ν]

/-- **Non-vacuity check.** If the zero trial is admissible, `d(a) ≤ ‖a‖²`. -/
theorem coeff_le_norm_sq (h0 : ZeroAdmissible ν νs K) (a : ℂ) :
    coeff ν νs K a ≤ ENNReal.ofReal (‖a‖ ^ 2) := by
  obtain ⟨t, ht, hD, hg⟩ := h0
  calc coeff ν νs K a ≤ action ν νs a t := coeff_le_action ht a
    _ = action ν νs a 0 := action_congr_ae hD hg a
    _ = ENNReal.ofReal (‖a‖ ^ 2) := action_zero ν νs a

lemma coeff_ne_top (h0 : ZeroAdmissible ν νs K) (a : ℂ) : coeff ν νs K a ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (coeff_le_norm_sq h0 a)

/-- The real coefficient is a faithful `toReal` (no `toReal ⊤ = 0` junk). -/
lemma ofReal_coeffReal (h0 : ZeroAdmissible ν νs K) (a : ℂ) :
    ENNReal.ofReal (coeffReal ν νs K a) = coeff ν νs K a :=
  ENNReal.ofReal_toReal (coeff_ne_top h0 a)

omit [IsProbabilityMeasure ν] in
lemma coeffReal_nonneg (a : ℂ) : 0 ≤ coeffReal ν νs K a := ENNReal.toReal_nonneg

/-- **Non-vacuity check (real form).** `d(a) ≤ ‖a‖²`. -/
theorem coeffReal_le_norm_sq (h0 : ZeroAdmissible ν νs K) (a : ℂ) :
    coeffReal ν νs K a ≤ ‖a‖ ^ 2 := by
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (coeff_le_norm_sq h0 a)
  rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at this

/-- On a zero-admissible class any positivity witness satisfies `d₀ ≤ 1`: the definition
cannot be met by an inflated constant. -/
theorem witness_le_one (h0 : ZeroAdmissible ν νs K) {d₀ : ℝ}
    (h : ∀ e : ℂ, ‖e‖ = 1 → ∀ t ∈ K, ENNReal.ofReal d₀ ≤ action ν νs e t) : d₀ ≤ 1 := by
  have h1 : ENNReal.ofReal d₀ ≤ coeff ν νs K 1 := le_coeff_iff.2 (h 1 (by simp))
  have h2 := h1.trans (coeff_le_norm_sq h0 1)
  rw [norm_one, one_pow] at h2
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h2

end

end Ginibre.Static
