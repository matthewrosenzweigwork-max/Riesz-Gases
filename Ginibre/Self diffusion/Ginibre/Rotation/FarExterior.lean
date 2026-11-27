import Ginibre.Rotation.FarField
import Ginibre.Finite.Ratio
import Ginibre.Conf.Campbell
import Ginibre.Limit.BadWeight



















namespace Ginibre.Rotation.FarExterior

open MeasureTheory Filter Set Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite
  Ginibre.Limit.BadWeight Ginibre.Rotation
open scoped ENNReal Topology

noncomputable section

/-- Log of the squared one-atom exterior ratio. -/
def extLog (p p' : Fin 3 → ℂ) (z : ℂ) : ℝ :=
  2 * ∑ j : Fin 3, (Real.log ‖z - p j‖ - Real.log ‖z - p' j‖)

/-- The exterior region. -/
def ext (L : ℝ) (a : ℂ) : Set ℂ := {z | 12 * L ≤ ‖z - a‖}

lemma measurableSet_ext (L : ℝ) (a : ℂ) : MeasurableSet (ext L a) :=
  (isClosed_le continuous_const (by fun_prop)).measurableSet

lemma measurable_extLog (p p' : Fin 3 → ℂ) : Measurable (extLog p p') := by
  unfold extLog
  fun_prop

/-- The one-atom exterior factor: the squared ratio on the exterior, `1` elsewhere. -/
def extFactor (L : ℝ) (a : ℂ) (p p' : Fin 3 → ℂ) (z : ℂ) : ℝ :=
  if 12 * L ≤ ‖z - a‖ then (∏ j, ‖z - p j‖ ^ 2) / ∏ j, ‖z - p' j‖ ^ 2 else 1

lemma exp_extLog (L : ℝ) (hL : 0 < L) (a z : ℂ) (p p' : Fin 3 → ℂ)
    (hp : ∀ j, ‖p j - a‖ ≤ 4 * L) (hp' : ∀ j, ‖p' j - a‖ ≤ 4 * L) (hz : 12 * L ≤ ‖z - a‖) :
    Real.exp (extLog p p' z) = (∏ j, ‖z - p j‖ ^ 2) / ∏ j, ‖z - p' j‖ ^ 2 := by
  have tri : ∀ q : ℂ, ‖q - a‖ ≤ 4 * L → 0 < ‖z - q‖ := fun q hq => by
    have : z - a = (z - q) + (q - a) := by ring
    have h := norm_add_le (z - q) (q - a)
    rw [← this] at h
    linarith
  rw [extLog, Finset.mul_sum, Real.exp_sum, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 := tri _ (hp j)
  have h2 := tri _ (hp' j)
  rw [mul_sub, Real.exp_sub, mul_comm 2, mul_comm 2, Real.exp_mul, Real.exp_mul,
    Real.exp_log h1, Real.exp_log h2]
  norm_cast

lemma extFactor_eq_exp (L : ℝ) (hL : 0 < L) (a z : ℂ) (p p' : Fin 3 → ℂ)
    (hp : ∀ j, ‖p j - a‖ ≤ 4 * L) (hp' : ∀ j, ‖p' j - a‖ ≤ 4 * L) :
    extFactor L a p p' z = Real.exp ((ext L a).indicator (extLog p p') z) := by
  by_cases hz : 12 * L ≤ ‖z - a‖
  · have hzm : z ∈ ext L a := hz
    rw [extFactor]; simp only [hz, ↓reduceIte]; rw [indicator_of_mem hzm, exp_extLog L hL a z p p' hp hp' hz]
  · have hzm : z ∉ ext L a := hz
    rw [extFactor]; simp only [hz, ↓reduceIte]; rw [indicator_of_notMem hzm, Real.exp_zero]

/-- Pointwise bound with the moment premise (general form of F3's per-atom step). -/
theorem abs_extLog_le_general (L : ℝ) (hL : 0 < L) (a z : ℂ) (p p' : Fin 3 → ℂ)
    (hz : 12 * L ≤ ‖z - a‖) (hp : ∀ j, ‖p j - a‖ ≤ 4 * L) (hp' : ∀ j, ‖p' j - a‖ ≤ 4 * L)
    (h1 : ∑ j : Fin 3, (p' j - a) = ∑ j : Fin 3, (p j - a))
    (h2 : ∑ j : Fin 3, (p' j - a) ^ 2 = ∑ j : Fin 3, (p j - a) ^ 2) :
    |extLog p p' z| ≤ 768 * wa L a z := by
  have hff := far_field_general L hL a z p p' hz hp hp' h1 h2
  have hc := far_comparison L hL a z hz
  have hw := wa_pos L hL a z
  have h13 : (13 / 12 : ℝ) ^ 3 ≤ 2 := by norm_num
  have hs : ∑ j : Fin 3, (Real.log ‖z - p' j‖ - Real.log ‖z - p j‖) =
      -∑ j : Fin 3, (Real.log ‖z - p j‖ - Real.log ‖z - p' j‖) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs, abs_neg] at hff
  have hX : |∑ j : Fin 3, (Real.log ‖z - p j‖ - Real.log ‖z - p' j‖)| ≤ 384 * wa L a z := by
    nlinarith [mul_le_mul_of_nonneg_right h13 hw.le]
  unfold extLog
  rw [abs_mul, abs_two]
  linarith

/-- Pointwise bound for the actual rotated triple `p' = O_s p`. -/
theorem abs_extLog_le (L : ℝ) (hL : 0 < L) (a z : ℂ) (p : Fin 3 → ℂ) (s : ℝ)
    (hz : 12 * L ≤ ‖z - a‖) (hp : ∀ j, ‖p j - a‖ ≤ 4 * L)
    (hp' : ∀ j, ‖rot s p j - a‖ ≤ 4 * L) :
    |extLog p (rot s p) z| ≤ 768 * wa L a z :=
  abs_extLog_le_general L hL a z p (rot s p) hz hp hp' (rot_sum_sub s p a) (rot_sum_sq_sub s p a)

/-! ## Summation over a configuration -/

/-- The weight as an occurrence sum (agreement with the finite-configuration weight `Σ_k w_a(ζ_k)`). -/
theorem wt_eq_tsum_occ (L : ℝ) (a : ℂ) (ζ : Conf) :
    wt L a ζ = ∑' o : Occ ζ, ENNReal.ofReal (wa L a o.1) :=
  lintegral_eq_tsum_occ ζ _

variable {L : ℝ} {a : ℂ} {p p' : Fin 3 → ℂ}

/-- **(F3), ENNReal form.**  `∫⁻_{ext} |extLog| dζ ≤ 768 · W_a(ζ)`, no finiteness needed. -/
theorem lintegral_ext_le (hL : 0 < L) (hp : ∀ j, ‖p j - a‖ ≤ 4 * L)
    (hp' : ∀ j, ‖p' j - a‖ ≤ 4 * L)
    (h1 : ∑ j : Fin 3, (p' j - a) = ∑ j : Fin 3, (p j - a))
    (h2 : ∑ j : Fin 3, (p' j - a) ^ 2 = ∑ j : Fin 3, (p j - a) ^ 2) (ζ : Conf) :
    ∫⁻ z in ext L a, ENNReal.ofReal |extLog p p' z| ∂ζ.toMeasure ≤ 768 * wt L a ζ := by
  calc ∫⁻ z in ext L a, ENNReal.ofReal |extLog p p' z| ∂ζ.toMeasure
      ≤ ∫⁻ z in ext L a, 768 * ENNReal.ofReal (wa L a z) ∂ζ.toMeasure := by
        refine setLIntegral_mono' (measurableSet_ext L a) fun z hz => ?_
        rw [show (768 : ℝ≥0∞) = ENNReal.ofReal 768 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (abs_extLog_le_general L hL a z p p' hz hp hp' h1 h2)
    _ ≤ ∫⁻ z, 768 * ENNReal.ofReal (wa L a z) ∂ζ.toMeasure := setLIntegral_le_lintegral _ _
    _ = 768 * wt L a ζ := by
        rw [lintegral_const_mul' _ _ (by simp)]; rfl

/-- Integrability of the exterior log on `ext` when `W_a(ζ) < ∞`. -/
theorem integrableOn_ext (hL : 0 < L) (hp : ∀ j, ‖p j - a‖ ≤ 4 * L)
    (hp' : ∀ j, ‖p' j - a‖ ≤ 4 * L)
    (h1 : ∑ j : Fin 3, (p' j - a) = ∑ j : Fin 3, (p j - a))
    (h2 : ∑ j : Fin 3, (p' j - a) ^ 2 = ∑ j : Fin 3, (p j - a) ^ 2) (ζ : Conf)
    (hW : wt L a ζ < ⊤) : IntegrableOn (extLog p p') (ext L a) ζ.toMeasure := by
  refine ⟨(measurable_extLog p p').aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  simp_rw [Real.enorm_eq_ofReal_abs]
  exact (lintegral_ext_le hL hp hp' h1 h2 ζ).trans_lt (ENNReal.mul_lt_top (by simp) hW)

/-- The exterior-indicator version is integrable against all of `ζ`. -/
theorem integrable_indicator_ext (hL : 0 < L) (hp : ∀ j, ‖p j - a‖ ≤ 4 * L)
    (hp' : ∀ j, ‖p' j - a‖ ≤ 4 * L)
    (h1 : ∑ j : Fin 3, (p' j - a) = ∑ j : Fin 3, (p j - a))
    (h2 : ∑ j : Fin 3, (p' j - a) ^ 2 = ∑ j : Fin 3, (p j - a) ^ 2) (ζ : Conf)
    (hW : wt L a ζ < ⊤) : Integrable ((ext L a).indicator (extLog p p')) ζ.toMeasure :=
  (integrable_indicator_iff (measurableSet_ext L a)).mpr (integrableOn_ext hL hp hp' h1 h2 ζ hW)

/-- **(F3), occurrence-sum form.**  `Σ_{o ∈ Occ ζ} |1_ext extLog (o)| ≤ 768 W_a(ζ)` in `[0,∞]`. -/
theorem tsum_ext_le (hL : 0 < L) (hp : ∀ j, ‖p j - a‖ ≤ 4 * L)
    (hp' : ∀ j, ‖p' j - a‖ ≤ 4 * L)
    (h1 : ∑ j : Fin 3, (p' j - a) = ∑ j : Fin 3, (p j - a))
    (h2 : ∑ j : Fin 3, (p' j - a) ^ 2 = ∑ j : Fin 3, (p j - a) ^ 2) (ζ : Conf) :
    ∑' o : Occ ζ, ENNReal.ofReal |(ext L a).indicator (extLog p p') o.1| ≤ 768 * wt L a ζ := by
  rw [← lintegral_eq_tsum_occ ζ (fun z => ENNReal.ofReal |(ext L a).indicator (extLog p p') z|)]
  have : ∀ z, ENNReal.ofReal |(ext L a).indicator (extLog p p') z| =
      (ext L a).indicator (fun z => ENNReal.ofReal |extLog p p' z|) z := by
    intro z
    by_cases hz : z ∈ ext L a <;> simp [hz]
  simp_rw [this]
  rw [lintegral_indicator (measurableSet_ext L a)]
  exact lintegral_ext_le hL hp hp' h1 h2 ζ

/-- **Absolute and unconditional convergence.**  If `W_a(ζ) < ∞`, the exterior log series over
occurrences converges unconditionally (`HasSum` over finsets of `Occ ζ`, hence for every
exhaustion) to `∫_{ext} extLog dζ`. -/
theorem hasSum_ext (hL : 0 < L) (hp : ∀ j, ‖p j - a‖ ≤ 4 * L)
    (hp' : ∀ j, ‖p' j - a‖ ≤ 4 * L)
    (h1 : ∑ j : Fin 3, (p' j - a) = ∑ j : Fin 3, (p j - a))
    (h2 : ∑ j : Fin 3, (p' j - a) ^ 2 = ∑ j : Fin 3, (p j - a) ^ 2) (ζ : Conf)
    (hW : wt L a ζ < ⊤) :
    HasSum (fun o : Occ ζ => (ext L a).indicator (extLog p p') o.1)
      (∫ z in ext L a, extLog p p' z ∂ζ.toMeasure) := by
  have hI := integrable_indicator_ext hL hp hp' h1 h2 ζ hW
  rw [toMeasure_eq_sum ζ] at hI
  have h := hasSum_integral_measure hI
  rw [← toMeasure_eq_sum ζ] at h
  rw [← integral_indicator (measurableSet_ext L a)]
  simpa [integral_dirac] using h

/-- **(F3), real form.**  If `W_a(ζ) < ∞` the occurrence series is absolutely summable and
`Σ_o |1_ext extLog (o)| ≤ 768 · (W_a(ζ)).toReal`. -/
theorem tsum_abs_ext_le (hL : 0 < L) (hp : ∀ j, ‖p j - a‖ ≤ 4 * L)
    (hp' : ∀ j, ‖p' j - a‖ ≤ 4 * L)
    (h1 : ∑ j : Fin 3, (p' j - a) = ∑ j : Fin 3, (p j - a))
    (h2 : ∑ j : Fin 3, (p' j - a) ^ 2 = ∑ j : Fin 3, (p j - a) ^ 2) (ζ : Conf)
    (hW : wt L a ζ < ⊤) :
    Summable (fun o : Occ ζ => |(ext L a).indicator (extLog p p') o.1|) ∧
    ∑' o : Occ ζ, |(ext L a).indicator (extLog p p') o.1| ≤ 768 * (wt L a ζ).toReal := by
  have hle := tsum_ext_le hL hp hp' h1 h2 ζ
  have hsab : Summable (fun o : Occ ζ => |(ext L a).indicator (extLog p p') o.1|) :=
    (summable_abs_iff.mpr (hasSum_ext hL hp hp' h1 h2 ζ hW).summable)
  refine ⟨hsab, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun o => abs_nonneg _) hsab] at hle
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hW.ne) hle
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun o => abs_nonneg _), ENNReal.toReal_mul] at this
  simpa using this

/-- **Convergence of the squared exterior product, independent of the exhaustion.**
If `W_a(ζ) < ∞`, the finite products `∏_{o ∈ s} (∏_j |o - p_j|² / ∏_j |o - p'_j|²)^{1_ext(o)}`
over finite sets `s` of occurrences converge along the net of all finite sets (so along every
exhaustion) to the positive limit `exp (∫_{ext} extLog dζ)`. -/
theorem tendsto_prod_ext (hL : 0 < L) (hp : ∀ j, ‖p j - a‖ ≤ 4 * L)
    (hp' : ∀ j, ‖p' j - a‖ ≤ 4 * L)
    (h1 : ∑ j : Fin 3, (p' j - a) = ∑ j : Fin 3, (p j - a))
    (h2 : ∑ j : Fin 3, (p' j - a) ^ 2 = ∑ j : Fin 3, (p j - a) ^ 2) (ζ : Conf)
    (hW : wt L a ζ < ⊤) :
    Tendsto (fun s : Finset (Occ ζ) => ∏ o ∈ s, extFactor L a p p' o.1) atTop
      (𝓝 (Real.exp (∫ z in ext L a, extLog p p' z ∂ζ.toMeasure))) := by
  have h := (Real.continuous_exp.tendsto _).comp (hasSum_ext hL hp hp' h1 h2 ζ hW)
  refine h.congr fun s => ?_
  simp only [Function.comp_apply]
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun o _ => (extFactor_eq_exp L hL a o.1 p p' hp hp').symm

/-- The limit of the exterior product is strictly positive. -/
theorem exp_integral_pos (ζ : Conf) :
    0 < Real.exp (∫ z in ext L a, extLog p p' z ∂ζ.toMeasure) := Real.exp_pos _

/-- Independence of the exhaustion, set version: along any monotone exhaustion `S n` of `ℂ` by
measurable sets, `exp (∫_{S n ∩ ext} extLog dζ)` tends to the same limit. -/
theorem tendsto_exhaustion (hL : 0 < L) (hp : ∀ j, ‖p j - a‖ ≤ 4 * L)
    (hp' : ∀ j, ‖p' j - a‖ ≤ 4 * L)
    (h1 : ∑ j : Fin 3, (p' j - a) = ∑ j : Fin 3, (p j - a))
    (h2 : ∑ j : Fin 3, (p' j - a) ^ 2 = ∑ j : Fin 3, (p j - a) ^ 2) (ζ : Conf)
    (hW : wt L a ζ < ⊤) (S : ℕ → Set ℂ) (hS : ∀ n, MeasurableSet (S n)) (hmono : Monotone S)
    (hU : ⋃ n, S n = univ) :
    Tendsto (fun n => Real.exp (∫ z in S n ∩ ext L a, extLog p p' z ∂ζ.toMeasure)) atTop
      (𝓝 (Real.exp (∫ z in ext L a, extLog p p' z ∂ζ.toMeasure))) := by
  have hU' : ⋃ n, (S n ∩ ext L a) = ext L a := by
    rw [← iUnion_inter, hU, univ_inter]
  have hI := integrableOn_ext hL hp hp' h1 h2 ζ hW
  have h := tendsto_setIntegral_of_monotone (μ := ζ.toMeasure) (f := extLog p p')
    (s := fun n => S n ∩ ext L a) (fun n => (hS n).inter (measurableSet_ext L a))
    (fun m n hmn => inter_subset_inter_left _ (hmono hmn)) (by rw [hU']; exact hI)
  rw [hU'] at h
  exact (Real.continuous_exp.tendsto _).comp h

/-- Rotation specialisation (the actual rotated triple `p' = O_s p`): all of the above with the
moment premises discharged by `rot_sum_sub`, `rot_sum_sq_sub`. -/
theorem hasSum_ext_rot (hL : 0 < L) (s : ℝ) (hp : ∀ j, ‖p j - a‖ ≤ 4 * L)
    (hp' : ∀ j, ‖rot s p j - a‖ ≤ 4 * L) (ζ : Conf) (hW : wt L a ζ < ⊤) :
    HasSum (fun o : Occ ζ => (ext L a).indicator (extLog p (rot s p)) o.1)
      (∫ z in ext L a, extLog p (rot s p) z ∂ζ.toMeasure) :=
  hasSum_ext hL hp hp' (rot_sum_sub s p a) (rot_sum_sq_sub s p a) ζ hW

theorem tsum_abs_ext_le_rot (hL : 0 < L) (s : ℝ) (hp : ∀ j, ‖p j - a‖ ≤ 4 * L)
    (hp' : ∀ j, ‖rot s p j - a‖ ≤ 4 * L) (ζ : Conf) (hW : wt L a ζ < ⊤) :
    Summable (fun o : Occ ζ => |(ext L a).indicator (extLog p (rot s p)) o.1|) ∧
    ∑' o : Occ ζ, |(ext L a).indicator (extLog p (rot s p)) o.1| ≤ 768 * (wt L a ζ).toReal :=
  tsum_abs_ext_le hL hp hp' (rot_sum_sub s p a) (rot_sum_sq_sub s p a) ζ hW

theorem tendsto_prod_ext_rot (hL : 0 < L) (s : ℝ) (hp : ∀ j, ‖p j - a‖ ≤ 4 * L)
    (hp' : ∀ j, ‖rot s p j - a‖ ≤ 4 * L) (ζ : Conf) (hW : wt L a ζ < ⊤) :
    Tendsto (fun t : Finset (Occ ζ) => ∏ o ∈ t, extFactor L a p (rot s p) o.1) atTop
      (𝓝 (Real.exp (∫ z in ext L a, extLog p (rot s p) z ∂ζ.toMeasure))) :=
  tendsto_prod_ext hL hp hp' (rot_sum_sub s p a) (rot_sum_sq_sub s p a) ζ hW

/-- Good-site version: only `|p_j - a| ≤ 2L` assumed (`|O_s p_j - a| ≤ 4L` by `rot_dist_le_four`). -/
theorem tendsto_prod_ext_rot_of_two (hL : 0 < L) (s : ℝ) (hp : ∀ j, ‖p j - a‖ ≤ 2 * L)
    (ζ : Conf) (hW : wt L a ζ < ⊤) :
    Tendsto (fun t : Finset (Occ ζ) => ∏ o ∈ t, extFactor L a p (rot s p) o.1) atTop
      (𝓝 (Real.exp (∫ z in ext L a, extLog p (rot s p) z ∂ζ.toMeasure))) :=
  tendsto_prod_ext_rot hL s (fun j => (hp j).trans (by linarith))
    (rot_dist_le_four L hL.le a p hp s) ζ hW

/-! ## Almost-sure finiteness under `ginInf` -/

/-- `W_a(ζ) < ∞` for `ginInf`-a.e. `ζ`. -/
theorem ae_wt_lt_top (hL : 0 < L) (a : ℂ) :
    ∀ᵐ ζ ∂(GinibreLimit.ginInf : Measure Conf), wt L a ζ < ⊤ := by
  refine ae_lt_top (measurable_wt L a) ?_
  rw [lintegral_wt_ginInf hL a]
  exact ENNReal.ofReal_ne_top

/-- Combined: for `ginInf`-a.e. `ζ`, the exterior product converges absolutely and
unconditionally to a positive limit, with the `768 W_a` bound. -/
theorem ae_ext_converges (hL : 0 < L) (hp : ∀ j, ‖p j - a‖ ≤ 4 * L)
    (hp' : ∀ j, ‖p' j - a‖ ≤ 4 * L)
    (h1 : ∑ j : Fin 3, (p' j - a) = ∑ j : Fin 3, (p j - a))
    (h2 : ∑ j : Fin 3, (p' j - a) ^ 2 = ∑ j : Fin 3, (p j - a) ^ 2) :
    ∀ᵐ ζ ∂(GinibreLimit.ginInf : Measure Conf), wt L a ζ < ⊤ ∧
      HasSum (fun o : Occ ζ => (ext L a).indicator (extLog p p') o.1)
        (∫ z in ext L a, extLog p p' z ∂ζ.toMeasure) ∧
      ∑' o : Occ ζ, |(ext L a).indicator (extLog p p') o.1| ≤ 768 * (wt L a ζ).toReal ∧
      Tendsto (fun s : Finset (Occ ζ) => ∏ o ∈ s, extFactor L a p p' o.1) atTop
        (𝓝 (Real.exp (∫ z in ext L a, extLog p p' z ∂ζ.toMeasure))) := by
  filter_upwards [ae_wt_lt_top hL a] with ζ hW
  exact ⟨hW, hasSum_ext hL hp hp' h1 h2 ζ hW, (tsum_abs_ext_le hL hp hp' h1 h2 ζ hW).2,
    tendsto_prod_ext hL hp hp' h1 h2 ζ hW⟩

end

end Ginibre.Rotation.FarExterior
