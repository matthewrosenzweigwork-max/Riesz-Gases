import Ginibre.Limit.TheoremD
import Ginibre.Finite.BadFin










namespace Ginibre.Limit.BadWeight

open MeasureTheory Topology Filter Set Ginibre.ConfSpace Ginibre.Finite
open scoped ENNReal CompactlySupported

noncomputable section

/-- The weight of a configuration: `∫ w_a dξ` in `[0,∞]`. -/
def wt (L : ℝ) (a : ℂ) (ξ : Conf) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (wa L a z) ∂ξ.toMeasure

lemma continuous_wa (L : ℝ) (hL : 0 < L) (a : ℂ) : Continuous (wa L a) := by
  unfold wa
  refine Continuous.inv₀ (by fun_prop) fun z => ?_
  have : 0 < 1 + ‖z - a‖ / L := by positivity
  positivity

/-- cutoff `χ_n`: 1 on the ball of radius `n`, 0 off radius `n+1`. -/
def chi (n : ℕ) (z : ℂ) : ℝ := min 1 (max 0 ((n : ℝ) + 1 - ‖z‖))

lemma continuous_chi (n : ℕ) : Continuous (chi n) := by unfold chi; fun_prop

lemma chi_mem (n : ℕ) (z : ℂ) : chi n z ∈ Icc (0 : ℝ) 1 := by
  unfold chi
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma chi_mono {m n : ℕ} (h : m ≤ n) (z : ℂ) : chi m z ≤ chi n z := by
  unfold chi
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  gcongr

lemma chi_eq_one {n : ℕ} {z : ℂ} (h : ‖z‖ ≤ n) : chi n z = 1 := by
  unfold chi
  rw [min_eq_left]
  exact le_max_of_le_right (by linarith)

lemma chi_eq_zero {n : ℕ} {z : ℂ} (h : (n : ℝ) + 1 ≤ ‖z‖) : chi n z = 0 := by
  unfold chi
  rw [max_eq_left (by linarith)]
  simp

/-- compactly supported continuous minorant `wa · χ_n`. -/
def gcut (L : ℝ) (hL : 0 < L) (a : ℂ) (n : ℕ) : C_c(ℂ, ℝ) :=
  ⟨⟨fun z => wa L a z * chi n z, (continuous_wa L hL a).mul (continuous_chi n)⟩, by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) ((n : ℝ) + 1)) fun z hz => ?_
    have : (n : ℝ) + 1 ≤ ‖z‖ := by
      by_contra h
      exact hz (by rw [mem_closedBall_zero_iff]; linarith)
    show wa L a z * chi n z = 0
    rw [chi_eq_zero this, mul_zero]⟩

lemma gcut_apply (L : ℝ) (hL : 0 < L) (a : ℂ) (n : ℕ) (z : ℂ) :
    gcut L hL a n z = wa L a z * chi n z := rfl

lemma gcut_nonneg (L : ℝ) (hL : 0 < L) (a : ℂ) (n : ℕ) (z : ℂ) : 0 ≤ gcut L hL a n z :=
  mul_nonneg (wa_pos L hL a z).le (chi_mem n z).1

lemma continuous_ofReal_stat (f : C_c(ℂ, ℝ)) :
    Continuous fun ξ : Conf => ENNReal.ofReal (ξ.stat f) :=
  ENNReal.continuous_ofReal.comp (continuous_stat f)

lemma ofReal_stat_eq (ξ : Conf) (f : C_c(ℂ, ℝ)) (hf : ∀ z, 0 ≤ f z) :
    ENNReal.ofReal (ξ.stat f) = ∫⁻ z, ENNReal.ofReal (f z) ∂ξ.toMeasure :=
  ofReal_integral_eq_lintegral_ofReal (ξ.integrable f) (ae_of_all _ hf)

/-- `wt` is the supremum of the continuous truncations. -/
lemma wt_eq_iSup (L : ℝ) (hL : 0 < L) (a : ℂ) (ξ : Conf) :
    wt L a ξ = ⨆ n : ℕ, ENNReal.ofReal (ξ.stat (gcut L hL a n)) := by
  have h1 : ∀ n, ENNReal.ofReal (ξ.stat (gcut L hL a n)) =
      ∫⁻ z, ENNReal.ofReal (wa L a z * chi n z) ∂ξ.toMeasure :=
    fun n => ofReal_stat_eq ξ _ (gcut_nonneg L hL a n)
  simp_rw [h1]
  unfold wt
  have hs : ∫⁻ z, ⨆ n : ℕ, ENNReal.ofReal (wa L a z * chi n z) ∂ξ.toMeasure =
      ⨆ n : ℕ, ∫⁻ z, ENNReal.ofReal (wa L a z * chi n z) ∂ξ.toMeasure :=
    lintegral_iSup
      (fun n => ((continuous_wa L hL a).mul (continuous_chi n)).measurable.ennreal_ofReal)
      (fun m n h z => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (chi_mono h z) (wa_pos L hL a z).le))
  rw [← hs]
  refine lintegral_congr fun z => ?_
  refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right (wa_pos L hL a z).le (chi_mem n z).2))
  obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
  refine le_iSup_of_le n (le_of_eq ?_)
  rw [chi_eq_one hn, mul_one]

/-- **Lower semicontinuity of the weight** (all configurations, infinite weight allowed). -/
theorem lowerSemicontinuous_wt {L : ℝ} (hL : 0 < L) (a : ℂ) : LowerSemicontinuous (wt L a) := by
  have : wt L a = fun ξ => ⨆ n : ℕ, ENNReal.ofReal (ξ.stat (gcut L hL a n)) :=
    funext (wt_eq_iSup L hL a)
  rw [this]
  exact lowerSemicontinuous_iSup fun n => (continuous_ofReal_stat _).lowerSemicontinuous

/-- Strict superlevel sets of the weight are vague-open. -/
theorem isOpen_lt_wt {L : ℝ} (hL : 0 < L) (a : ℂ) (M : ℝ) :
    IsOpen {ξ : Conf | ENNReal.ofReal M < wt L a ξ} :=
  (lowerSemicontinuous_wt hL a).isOpen_preimage _

theorem measurable_wt (L : ℝ) (a : ℂ) : Measurable (wt L a) := by
  have hm : Measurable fun z : ℂ => ENNReal.ofReal (wa L a z) :=
    (show Measurable (wa L a) by unfold wa; fun_prop).ennreal_ofReal
  exact (Measure.measurable_lintegral hm).comp measurable_toMeasure

/-- The intensity measure of `ginInf` is `π⁻¹ · Lebesgue` on all Borel sets. -/
lemma bind_ginInf_eq : (GinibreLimit.ginInf : Measure Conf).bind Conf.toMeasure =
    ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℂ) := by
  refine Measure.ext fun S hS => ?_
  have hI : ∀ {T : Set ℂ}, MeasurableSet T →
      ((GinibreLimit.ginInf : Measure Conf).bind Conf.toMeasure) T =
        ∫⁻ ξ, ξ.toMeasure T ∂(GinibreLimit.ginInf : Measure Conf) := fun hT =>
    Measure.bind_apply hT measurable_toMeasure.aemeasurable
  have hU : S = ⋃ n : ℕ, S ∩ Metric.ball (0 : ℂ) n := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, Metric.mem_ball, dist_zero_right]
    refine ⟨fun h => ?_, fun ⟨_, h, _⟩ => h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact ⟨n, h, hn⟩
  have hmono : Monotone fun n : ℕ => S ∩ Metric.ball (0 : ℂ) n := fun m n h =>
    inter_subset_inter_right _ (Metric.ball_subset_ball (by exact_mod_cast h))
  have hmeas : ∀ n : ℕ, MeasurableSet (S ∩ Metric.ball (0 : ℂ) n) := fun n =>
    hS.inter Metric.isOpen_ball.measurableSet
  have hb : ∀ n : ℕ, Bornology.IsBounded (S ∩ Metric.ball (0 : ℂ) n) := fun n =>
    Metric.isBounded_ball.subset inter_subset_right
  conv_lhs => rw [hU]
  conv_rhs => rw [hU]
  rw [hmono.measure_iUnion, hmono.measure_iUnion]
  refine iSup_congr fun n => ?_
  rw [hI (hmeas n), Measure.smul_apply, smul_eq_mul]
  exact GinibreLimit.lintegral_count_ginInf (hmeas n) (hb n)

/-- Mean weight under `ginInf`: `ofReal (π⁻¹) · (π L²) = L²`. -/
theorem lintegral_wt_ginInf {L : ℝ} (hL : 0 < L) (a : ℂ) :
    ∫⁻ ξ, wt L a ξ ∂(GinibreLimit.ginInf : Measure Conf) = ENNReal.ofReal (L ^ 2) := by
  have hm : Measurable fun z : ℂ => ENNReal.ofReal (wa L a z) :=
    (show Measurable (wa L a) by unfold wa; fun_prop).ennreal_ofReal
  have h := Measure.lintegral_bind (m := (GinibreLimit.ginInf : Measure Conf))
    (μ := Conf.toMeasure) (f := fun z => ENNReal.ofReal (wa L a z))
    measurable_toMeasure.aemeasurable hm.aemeasurable
  rw [bind_ginInf_eq, lintegral_smul_measure, Ginibre.Finite.BadFin.lintegral_wa L hL a, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity)] at h
  rw [show ∫⁻ ξ, wt L a ξ ∂(GinibreLimit.ginInf : Measure Conf) = _ from h.symm]
  congr 1
  field_simp

end

end Ginibre.Limit.BadWeight
