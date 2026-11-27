import Ginibre.Dyn.MarkedWindowBounds
import Ginibre.Dyn.TaggedForm
import Ginibre.Dyn.ConfQuasiRegular

/-! Residual Campbell cutoffs for the one-mark core. -/

namespace Ginibre.Dyn.TaggedCutoff

open Filter MeasureTheory Set
open Ginibre.ConfSpace Ginibre.Core
open Ginibre.Dyn.TaggedCore
open scoped BigOperators CompactlySupported ContDiff ENNReal Topology

noncomputable section

local notation "ρ" => ENNReal.ofReal Real.pi⁻¹

/-- The square of the planar bump for the j-th count cap. -/
def h (j : ℕ) : C_c(ℂ, ℝ) := (ConfFormNest.capTest j).1 * (ConfFormNest.capTest j).1

theorem h_apply (j : ℕ) (z : ℂ) : h j z = (ConfFormNest.capTest j).1 z ^ 2 := by
  rw [pow_two]
  rfl

theorem h_nonneg (j : ℕ) (z : ℂ) : 0 ≤ h j z := by rw [h_apply]; positivity

theorem h_le_one (j : ℕ) (z : ℂ) : h j z ≤ 1 := by
  rw [h_apply, pow_two]
  exact (mul_le_of_le_one_right (ConfFormNest.capTest_nonneg j z)
    (ConfFormNest.capTest_le_one j z)).trans (ConfFormNest.capTest_le_one j z)

theorem h_smooth (j : ℕ) : ContDiff ℝ ∞ (h j : ℂ → ℝ) :=
  (ConfFormNest.capTest j).2.mul (ConfFormNest.capTest j).2

/-- The supremum of the norm of the j-th bump gradient. -/
def B (j : ℕ) : ℝ :=
  sSup (range fun z : ℂ => ‖gradient (ConfFormNest.capTest j).1 z‖)

private theorem continuous_bump_gradient (j : ℕ) :
    Continuous (gradient (ConfFormNest.capTest j).1) :=
  (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
    ((ConfFormNest.capTest j).2.continuous_fderiv (by simp))

theorem bump_gradient_le (j : ℕ) (z : ℂ) :
    ‖gradient (ConfFormNest.capTest j).1 z‖ ≤ B j := by
  have hc : HasCompactSupport (gradient (ConfFormNest.capTest j).1) :=
    ((ConfFormNest.capTest j).1.hasCompactSupport.fderiv ℝ).comp_left
      (map_zero (InnerProductSpace.toDual ℝ ℂ).symm)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous (continuous_bump_gradient j)
  exact le_csSup ⟨M, by rintro _ ⟨y, rfl⟩; exact hM y⟩ (mem_range_self z)

theorem B_nonneg (j : ℕ) : 0 ≤ B j := (norm_nonneg _).trans (bump_gradient_le j 0)

/-- Positive weights allocating one geometric budget across mass and squared gradient. -/
def a (j : ℕ) : ℝ :=
  (1 / 2 / 2 ^ j) / (1 + (∫ z, h j z) + B j ^ 2)

private theorem h_mass_nonneg (j : ℕ) : 0 ≤ ∫ z, h j z :=
  integral_nonneg (f := fun z : ℂ => h j z) (h_nonneg j)

theorem a_pos (j : ℕ) : 0 < a j :=
  div_pos (by positivity) (by linarith [h_mass_nonneg j, sq_nonneg (B j)])

private theorem a_mul_le (j : ℕ) {c : ℝ}
    (hc : c ≤ 1 + (∫ z, h j z) + B j ^ 2) :
    a j * c ≤ 1 / 2 / 2 ^ j := by
  calc
    _ ≤ a j * (1 + (∫ z, h j z) + B j ^ 2) :=
      mul_le_mul_of_nonneg_left hc (a_pos j).le
    _ = _ := div_mul_cancel₀ _ (by linarith [h_mass_nonneg j, sq_nonneg (B j)])

private theorem a_le (j : ℕ) : a j ≤ 1 / 2 / 2 ^ j := by
  simpa only [mul_one] using a_mul_le j (c := 1)
    (by linarith [h_mass_nonneg j, sq_nonneg (B j)])

private theorem a_mass_le (j : ℕ) : a j * (∫ z, h j z) ≤ 1 / 2 / 2 ^ j :=
  a_mul_le j (by linarith [sq_nonneg (B j)])

private theorem a_B_sq_le (j : ℕ) : a j * B j ^ 2 ≤ 1 / 2 / 2 ^ j :=
  a_mul_le j (by linarith [h_mass_nonneg j])

private theorem summable_budget {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hle : ∀ j, u j ≤ 1 / 2 / 2 ^ j) : Summable u :=
  Summable.of_nonneg_of_le hu hle (summable_geometric_two' 1)

private theorem tsum_le_budget {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hle : ∀ j, u j ≤ 1 / 2 / 2 ^ j) : ∑' j, u j ≤ 1 := by
  rw [← tsum_geometric_two' 1]
  exact (summable_budget hu hle).tsum_le_tsum hle (summable_geometric_two' 1)

theorem tsum_a_le_one : ∑' j, a j ≤ 1 :=
  tsum_le_budget (fun j => (a_pos j).le) a_le

theorem tsum_a_mass_le_one : ∑' j, a j * (∫ z, h j z) ≤ 1 :=
  tsum_le_budget (fun j => mul_nonneg (a_pos j).le (h_mass_nonneg j)) a_mass_le

theorem tsum_a_B_sq_le_one : ∑' j, a j * B j ^ 2 ≤ 1 :=
  tsum_le_budget (fun j => mul_nonneg (a_pos j).le (sq_nonneg (B j))) a_B_sq_le

/-- The compactly supported planar partial sum. -/
def w_m (m : ℕ) : C_c(ℂ, ℝ) := ∑ j ∈ Finset.range m, a j • h j

theorem w_m_apply (m : ℕ) (z : ℂ) :
    w_m m z = ∑ j ∈ Finset.range m, a j * h j z := by
  simp [w_m, CompactlySupportedContinuousMap.sum_apply,
    CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]

theorem w_m_nonneg (m : ℕ) (z : ℂ) : 0 ≤ w_m m z := by
  rw [w_m_apply]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (a_pos j).le (h_nonneg j z)

theorem w_m_smooth (m : ℕ) : ContDiff ℝ ∞ (w_m m : ℂ → ℝ) := by
  rw [show (w_m m : ℂ → ℝ) = _ from funext (w_m_apply m)]
  exact ContDiff.sum fun j _ => (h_smooth j).const_smul (a j)

/-- The full nonnegative summable planar weight. -/
def w (z : ℂ) : ℝ := ∑' j, a j * h j z

theorem summable_w (z : ℂ) : Summable (fun j => a j * h j z) :=
  summable_budget (fun j => mul_nonneg (a_pos j).le (h_nonneg j z))
    (fun j => (mul_le_of_le_one_right (a_pos j).le (h_le_one j z)).trans (a_le j))

theorem w_nonneg (z : ℂ) : 0 ≤ w z :=
  tsum_nonneg fun j => mul_nonneg (a_pos j).le (h_nonneg j z)

theorem w_m_le_w (m : ℕ) (z : ℂ) : w_m m z ≤ w z := by
  rw [w_m_apply]
  exact (summable_w z).sum_le_tsum _ (fun j _ => mul_nonneg (a_pos j).le (h_nonneg j z))

private theorem ofReal_w (z : ℂ) :
    ENNReal.ofReal (w z) = ∑' j, ENNReal.ofReal (a j * h j z) :=
  ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (a_pos j).le (h_nonneg j z))
    (summable_w z)

theorem measurable_w : Measurable w :=
  Measurable.tsum fun j => (h j).continuous.measurable.const_mul (a j)

private theorem measurable_weight_term (j : ℕ) :
    Measurable (fun z : ℂ => ENNReal.ofReal (a j * h j z)) :=
  ((h j).continuous.measurable.const_mul (a j)).ennreal_ofReal

theorem lintegral_w_le_one : (∫⁻ z, ENNReal.ofReal (w z)) ≤ 1 := by
  simp_rw [ofReal_w]
  rw [lintegral_tsum (fun j => (measurable_weight_term j).aemeasurable)]
  have he (j : ℕ) : (∫⁻ z, ENNReal.ofReal (a j * h j z)) =
      ENNReal.ofReal (a j * ∫ z, h j z) := by
    rw [← integral_const_mul]
    exact (ofReal_integral_eq_lintegral_ofReal
      (((h j).continuous.integrable_of_hasCompactSupport (h j).hasCompactSupport).const_mul (a j))
      (ae_of_all _ fun z => mul_nonneg (a_pos j).le (h_nonneg j z))).symm
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg (a_pos j).le (h_mass_nonneg j))
    (summable_budget (fun j => mul_nonneg (a_pos j).le (h_mass_nonneg j)) a_mass_le)]
  simpa using ENNReal.ofReal_le_ofReal tsum_a_mass_le_one

theorem integral_w_le_one : (∫ z, w z) ≤ 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ w_nonneg) measurable_w.aestronglyMeasurable]
  simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) lintegral_w_le_one

/-- The finite residual statistic. -/
def H_m (m : ℕ) (ζ : Conf) : ℝ := ζ.stat (w_m m)

/-- The full residual statistic, including configurations with infinite statistic. -/
def H (ζ : Conf) : ℝ≥0∞ := ∑' j, ENNReal.ofReal (a j * ζ.stat (h j))

theorem H_m_nonneg (m : ℕ) (ζ : Conf) : 0 ≤ H_m m ζ := integral_nonneg (w_m_nonneg m)

theorem continuous_H_m (m : ℕ) : Continuous (H_m m) := continuous_stat _

theorem H_eq_lintegral (ζ : Conf) :
    H ζ = ∫⁻ z, ENNReal.ofReal (w z) ∂ζ.toMeasure := by
  simp_rw [ofReal_w]
  rw [lintegral_tsum (fun j => (measurable_weight_term j).aemeasurable)]
  unfold H
  congr 1
  funext j
  simp_rw [ENNReal.ofReal_mul (a_pos j).le]
  have hm : Measurable (fun z : ℂ => ENNReal.ofReal (h j z)) :=
    (h j).continuous.measurable.ennreal_ofReal
  rw [lintegral_const_mul _ hm,
    ← Ginibre.Limit.BadWeight.ofReal_stat_eq ζ _ (h_nonneg j)]

theorem H_m_eq_sum (m : ℕ) (ζ : Conf) : H_m m ζ =
    ∑ j ∈ Finset.range m, a j * ζ.stat (h j) := by
  simp only [H_m, Conf.stat, w_m_apply]
  rw [integral_finsetSum _ (fun j _ => (ζ.integrable (h j)).const_mul (a j))]
  simp_rw [integral_const_mul]

private theorem H_term_nonneg (ζ : Conf) (j : ℕ) : 0 ≤ a j * ζ.stat (h j) :=
  mul_nonneg (a_pos j).le (integral_nonneg (h_nonneg j))

theorem H_eq_iSup (ζ : Conf) : H ζ = ⨆ m, ENNReal.ofReal (H_m m ζ) := by
  simp_rw [H_m_eq_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ => H_term_nonneg ζ j)]
  exact ENNReal.tsum_eq_iSup_nat

theorem monotone_H_m (ζ : Conf) : Monotone (fun m => H_m m ζ) := by
  intro m n hmn
  simp only [H_m_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) (fun j _ _ => H_term_nonneg ζ j)

theorem tendsto_H_m_of_lt_top (ζ : Conf) (hζ : H ζ < ⊤) :
    Tendsto (fun m => H_m m ζ) atTop (𝓝 (H ζ).toReal) := by
  have ht : Tendsto (fun m => ENNReal.ofReal (H_m m ζ)) atTop (𝓝 (H ζ)) := by
    rw [H_eq_iSup]
    exact tendsto_atTop_iSup (fun m n hmn => ENNReal.ofReal_le_ofReal (monotone_H_m ζ hmn))
  have hh := (ENNReal.continuousAt_toReal hζ.ne).tendsto.comp ht
  dsimp only [Function.comp_def] at hh
  simpa only [ENNReal.toReal_ofReal (H_m_nonneg _ _)] using hh

theorem lowerSemicontinuous_H : LowerSemicontinuous H := by
  rw [show H = _ from funext H_eq_iSup]
  exact lowerSemicontinuous_iSup fun m =>
    (ENNReal.continuous_ofReal.comp (continuous_H_m m)).lowerSemicontinuous

theorem measurable_H : Measurable H :=
  Measurable.tsum fun j => ((measurable_stat (h j)).const_mul (a j)).ennreal_ofReal

/-- The residual statistic bound on every measurable tag window. -/
theorem lintegral_H_le_mul {A : Set ℂ} (hA : MeasurableSet A) :
    (∫⁻ q in A ×ˢ (univ : Set Conf), H q.2 ∂Γ) ≤
      ρ ^ 2 * volume A * ∫⁻ z, ENNReal.ofReal (w z) := by
  simp_rw [H_eq_lintegral]
  exact MarkedWindowBounds.lintegral_residual_le hA measurable_w.ennreal_ofReal

theorem lintegral_H_le {A : Set ℂ} (hA : MeasurableSet A) :
    (∫⁻ q in A ×ˢ (univ : Set Conf), H q.2 ∂Γ) ≤ ρ ^ 2 * volume A :=
  (lintegral_H_le_mul hA).trans (mul_le_of_le_one_right' lintegral_w_le_one)

/-- The corresponding bound for the weight on the pointed Campbell measure. -/
theorem lintegral_w_pointed_le {A : Set ℂ} (hA : MeasurableSet A) :
    (∫⁻ q in (A ×ˢ (univ : Set Conf)) ×ˢ (univ : Set ℂ),
      ENNReal.ofReal (w q.2) ∂Γsharp) ≤ ρ ^ 2 * volume A := by
  rw [← MarkedWindowBounds.lintegral_residual_eq_pointed hA measurable_w.ennreal_ofReal]
  simpa only [← H_eq_lintegral] using lintegral_H_le hA

theorem ae_H_lt_top : ∀ᵐ q ∂Γ, H q.2 < ⊤ := by
  have hm := measurable_H.comp (measurable_snd : Measurable (Prod.snd : Lab → Conf))
  have hwin (j : ℕ) : ∀ᵐ q ∂Γ.restrict (CompactCaps.capBall j ×ˢ (univ : Set Conf)),
      H q.2 < ⊤ :=
    ae_lt_top hm ((lintegral_H_le (A := CompactCaps.capBall j)
      Metric.isOpen_ball.measurableSet).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top measure_ball_lt_top)).ne
  have hw (j : ℕ) := (ae_restrict_iff' (Metric.isOpen_ball.measurableSet.prod
    MeasurableSet.univ)).1 (hwin j)
  filter_upwards [ae_all_iff.2 hw] with q hq
  obtain ⟨j, hj⟩ := exists_nat_gt ‖q.1‖
  have hj' : ‖q.1‖ < (j : ℝ) + 1 := by linarith
  exact hq j ⟨by simpa [CompactCaps.capBall, Metric.mem_ball, dist_zero_right] using hj', mem_univ _⟩

theorem ae_H_lt_top_pointed : ∀ᵐ q ∂Γsharp, H q.1.2 < ⊤ :=
  MarkedWindowBounds.ae_lift_lab
    (measurableSet_lt (measurable_H.comp measurable_snd) measurable_const) ae_H_lt_top

/-- An individual bump statistic dominates the count in its cap ball. -/
theorem count_le_h_stat (ζ : Conf) (j : ℕ) :
    ζ.toMeasure (CompactCaps.capBall j) ≤ ENNReal.ofReal (ζ.stat (h j)) := by
  rw [Ginibre.Limit.BadWeight.ofReal_stat_eq ζ _ (h_nonneg j),
    ← lintegral_indicator_one (s := CompactCaps.capBall j) Metric.isOpen_ball.measurableSet]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ CompactCaps.capBall j
  · simp [indicator_of_mem hz, h_apply,
      ConfFormNest.capTest_eq_one j (Metric.ball_subset_closedBall hz)]
  · simp [indicator_of_notMem hz]

/-- The increasing compact sets specified for the marked nest. -/
def K (n : ℕ) : Set Lab :=
  Metric.closedBall 0 ((n : ℝ) + 1) ×ˢ {ζ | H ζ ≤ ENNReal.ofReal ((n : ℝ) + 1)}

theorem monotone_K : Monotone K := by
  intro n m hnm q hq
  have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnm
  exact ⟨Metric.closedBall_subset_closedBall hnm' hq.1,
    hq.2.trans (ENNReal.ofReal_le_ofReal hnm')⟩

private theorem stat_le_of_term_le {R : ℝ} (hR : 0 ≤ R) {ζ : Conf} {j : ℕ}
    (hle : ENNReal.ofReal (a j * ζ.stat (h j)) ≤ ENNReal.ofReal R) :
    ζ.stat (h j) ≤ R / a j :=
  (le_div_iff₀ (a_pos j)).2 (by
    rw [mul_comm]
    exact (ENNReal.ofReal_le_ofReal_iff hR).1 hle)

theorem isCompact_K (n : ℕ) : IsCompact (K n) := by
  apply (isCompact_closedBall _ _).prod
  apply (CompactCaps.isCompact_capped (fun j => ⌈((n : ℝ) + 1) / a j⌉₊)).of_isClosed_subset
    (lowerSemicontinuous_H.isClosed_preimage _)
  intro ζ hζ j
  have hle := stat_le_of_term_le (by positivity : 0 ≤ (n : ℝ) + 1)
    ((ENNReal.le_tsum (f := fun k => ENNReal.ofReal (a k * ζ.stat (h k))) j).trans hζ)
  refine (count_le_h_stat ζ j).trans ?_
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hle.trans (Nat.le_ceil _))

private theorem hasGradientAt_mul {f g : ℂ → ℝ} {u v x : ℂ}
    (hf : HasGradientAt f u x) (hg : HasGradientAt g v x) :
    HasGradientAt (fun z => f z * g z) (f x • v + g x • u) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
  exact (hasGradientAt_iff_hasFDerivAt.1 hf).mul (hasGradientAt_iff_hasFDerivAt.1 hg)

private theorem hasGradientAt_smooth {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    HasGradientAt f (gradient f z) z :=
  ((hf.differentiable (by simp)).differentiableAt : DifferentiableAt ℝ f z).hasFDerivAt.hasGradientAt

theorem gradient_h (j : ℕ) (z : ℂ) :
    gradient (h j) z =
      (2 * (ConfFormNest.capTest j).1 z) • gradient (ConfFormNest.capTest j).1 z := by
  have hb := hasGradientAt_smooth (ConfFormNest.capTest j).2 z
  have hg := (hasGradientAt_mul hb hb).gradient
  change gradient (fun z => (ConfFormNest.capTest j).1 z * (ConfFormNest.capTest j).1 z) z = _
  simpa only [← add_smul, two_mul] using hg

theorem gradient_w_m (m : ℕ) (z : ℂ) :
    gradient (w_m m) z = ∑ j ∈ Finset.range m, a j • gradient (h j) z := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  rw [show (w_m m : ℂ → ℝ) = _ from funext (w_m_apply m)]
  apply HasFDerivAt.fun_sum
  intro j hj
  rw [map_smul]
  exact (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_smooth (h_smooth j) z)).const_mul (a j)

private theorem sum_a_B_sq_le_one (m : ℕ) : ∑ j ∈ Finset.range m, a j * B j ^ 2 ≤ 1 := by
  have hn (j : ℕ) : 0 ≤ a j * B j ^ 2 := mul_nonneg (a_pos j).le (sq_nonneg (B j))
  exact ((summable_budget hn a_B_sq_le).sum_le_tsum _ (fun j _ => hn j)).trans tsum_a_B_sq_le_one

/-- The pointwise bound in (3), with the factor four. -/
theorem gradient_w_m_sq_le (m : ℕ) (z : ℂ) :
    ‖gradient (w_m m) z‖ ^ 2 ≤ 4 * w_m m z := by
  let b (j : ℕ) : ℝ := (ConfFormNest.capTest j).1 z
  let g (j : ℕ) : ℂ := gradient (ConfFormNest.capTest j).1 z
  have hb (j : ℕ) : 0 ≤ b j := ConfFormNest.capTest_nonneg j z
  have hsum : (∑ j ∈ Finset.range m, a j * b j * ‖g j‖) ^ 2 ≤
      (∑ j ∈ Finset.range m, a j * h j z) * ∑ j ∈ Finset.range m, a j * B j ^ 2 := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun j _ => mul_nonneg (a_pos j).le (h_nonneg j z)
    · exact fun j _ => mul_nonneg (a_pos j).le (sq_nonneg (B j))
    · intro j _
      rw [h_apply]
      change (a j * b j * ‖g j‖) ^ 2 ≤ (a j * b j ^ 2) * (a j * B j ^ 2)
      rw [show (a j * b j * ‖g j‖) ^ 2 = (a j * b j) ^ 2 * ‖g j‖ ^ 2 by ring,
        show a j * b j ^ 2 * (a j * B j ^ 2) = (a j * b j) ^ 2 * B j ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (bump_gradient_le j z) 2) (sq_nonneg _)
  have he : gradient (w_m m) z = (2 : ℝ) •
      ∑ j ∈ Finset.range m, (a j * b j) • g j := by
    rw [gradient_w_m, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [gradient_h, ← smul_assoc, ← smul_assoc]
    change (a j * (2 * b j)) • g j = (2 * (a j * b j)) • g j
    ring_nf
  have hv : ‖∑ j ∈ Finset.range m, (a j * b j) • g j‖ ≤
      ∑ j ∈ Finset.range m, a j * b j * ‖g j‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl ?_)
    intro j _
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (a_pos j).le (hb j))]
  rw [he, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
  rw [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
      (by positivity)).trans
  rw [← w_m_apply] at hsum
  exact mul_le_mul_of_nonneg_left
    (hsum.trans (mul_le_of_le_one_right (w_m_nonneg m z) (sum_a_B_sq_le_one m)))
    (by norm_num : (0 : ℝ) ≤ 4)

/-- The pointwise sum of the bump-gradient series. -/
def V (z : ℂ) : ℂ := ∑' j, a j • gradient (h j) z

theorem tendstoUniformly_gradient_w_m :
    TendstoUniformly (fun m => gradient (w_m m)) V atTop := by
  have hdom (j : ℕ) (z : ℂ) : ‖a j • gradient (h j) z‖ ≤ 2 * (1 / 2 / 2 ^ j) := by
    rw [gradient_h, norm_smul, norm_smul, Real.norm_of_nonneg (a_pos j).le,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) (ConfFormNest.capTest_nonneg j z))]
    have hp : (ConfFormNest.capTest j).1 z * ‖gradient (ConfFormNest.capTest j).1 z‖ ≤ B j :=
      (mul_le_of_le_one_left (norm_nonneg _) (ConfFormNest.capTest_le_one j z)).trans
        (bump_gradient_le j z)
    have hB : B j ≤ 1 + B j ^ 2 := by nlinarith [sq_nonneg (B j - 1 / 2)]
    calc
      _ ≤ 2 * (a j * B j) := by
        calc
          _ = 2 * (a j * ((ConfFormNest.capTest j).1 z *
              ‖gradient (ConfFormNest.capTest j).1 z‖)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (a_pos j).le) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (a_mul_le j (hB.trans (by linarith [h_mass_nonneg j]))) (by norm_num)
  have hlim := tendstoUniformly_tsum_nat ((summable_geometric_two' 1).mul_left 2) hdom
  have he : (fun m => gradient (w_m m)) =
      (fun m z => ∑ j ∈ Finset.range m, a j • gradient (h j) z) :=
    funext fun m => funext (gradient_w_m m)
  rw [he]
  exact hlim

theorem V_sq_le (z : ℂ) : ‖V z‖ ^ 2 ≤ 4 * w z := by
  have ht := ((continuous_norm.pow 2).tendsto (V z)).comp
    (tendstoUniformly_gradient_w_m.tendsto_at z)
  exact le_of_tendsto ht (Eventually.of_forall fun m =>
    (gradient_w_m_sq_le m z).trans (by gcongr; exact w_m_le_w m z))

/-- The smooth scalar cutoff and its derivative budget. -/
abbrev χ : ℝ → ℝ := ConfFormNest.nestCutoff

private theorem χ_smooth : ContDiff ℝ ∞ χ := ConfFormNest.nestCutoff.contDiff

def Cχ : ℝ := sSup (range fun s => ‖deriv χ s‖)

theorem norm_deriv_χ_le (s : ℝ) : ‖deriv χ s‖ ≤ Cχ := by
  obtain ⟨M, hM⟩ := ConfFormNest.nestCutoff.hasCompactSupport.deriv.exists_bound_of_continuous
    (χ_smooth.continuous_deriv (by simp))
  exact le_csSup ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩ (mem_range_self s)

theorem χ_zero : χ 0 = 1 :=
  ConfFormNest.nestCutoff.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_self]
    change (0 : ℝ) ≤ 1 / 2
    norm_num)

theorem χ_eq_zero {s : ℝ} (hs : 1 ≤ s) : χ s = 0 := by
  apply Function.notMem_support.mp
  rw [ConfFormNest.nestCutoff.support_eq, Metric.mem_ball, dist_zero_right]
  change ¬ ‖s‖ < 1
  rwa [Real.norm_of_nonneg (zero_le_one.trans hs), not_lt]

theorem deriv_χ_eq_zero {s : ℝ} (hs : 1 < s) : deriv χ s = 0 := by
  have he : χ =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
    (eventually_gt_nhds hs).mono fun _ hx => χ_eq_zero hx.le
  rw [he.deriv_eq, deriv_const]

/-- The residual cutoff of the finite statistic at height r. -/
def eta (m : ℕ) (r : ℝ) (ζ : Conf) : ℝ := χ (H_m m ζ / r)

theorem stat_mem_Csector (f : C_c(ℂ, ℝ)) (hf : ContDiff ℝ ∞ (f : ℂ → ℝ)) :
    (fun ζ : Conf => ζ.stat f) ∈ Csector := by
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℂ)
  refine ⟨measurable_stat f, ⟨R, ?_⟩, ?_⟩
  · intro ζ ξ he
    have hz : ∀ z ∉ Metric.ball (0 : ℂ) R, f z = 0 :=
      fun z hz => Function.notMem_support.mp fun hs => hz (hR (subset_tsupport _ hs))
    change (∫ z, f z ∂ζ.toMeasure) = ∫ z, f z ∂ξ.toMeasure
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz (μ := ζ.toMeasure),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hz (μ := ξ.toMeasure), he]
  · intro n
    simp_rw [stat_ofTuple]
    exact ContDiff.sum fun j _ => hf.comp (contDiff_apply ℝ ℂ j)

theorem eta_mem_Csector (m : ℕ) (r : ℝ) : eta m r ∈ Csector :=
  comp_mem_Csector (χ_smooth.comp (contDiff_id.div_const r))
    (stat_mem_Csector _ (w_m_smooth m))

theorem eta_nonneg (m : ℕ) (r : ℝ) (ζ : Conf) : 0 ≤ eta m r ζ :=
  ConfFormNest.nestCutoff.nonneg

theorem eta_le_one (m : ℕ) (r : ℝ) (ζ : Conf) : eta m r ζ ≤ 1 :=
  ConfFormNest.nestCutoff.le_one

/-- The coefficient in the product rule for moving a residual occurrence. -/
def dEta (m : ℕ) (r : ℝ) (ζ : Conf) (z : ℂ) : ℂ :=
  (deriv χ (H_m m ζ / r) / r) • gradient (w_m m) z

theorem measurable_dEta (m : ℕ) (r : ℝ) :
    Measurable (fun q : PointedLab => dEta m r q.1.2 q.2) := by
  have hd : Continuous (deriv χ) := χ_smooth.continuous_deriv (by simp)
  have hg : Continuous (gradient (w_m m)) :=
    (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp ((w_m_smooth m).continuous_fderiv (by simp))
  exact ((hd.measurable.comp (((continuous_H_m m).measurable.comp
    measurable_fst.snd).div_const r)).div_const r).smul (hg.measurable.comp measurable_snd)

/-- The two inequalities in (5), on each residual configuration. -/
theorem lintegral_dEta_sq_le (m : ℕ) {r : ℝ} (hr : 0 < r) (ζ : Conf) :
    (∫⁻ z, ‖dEta m r ζ z‖ₑ ^ 2 ∂ζ.toMeasure) ≤
      ENNReal.ofReal (if H_m m ζ ≤ r then 4 * Cχ ^ 2 / r ^ 2 * H_m m ζ else 0) ∧
    ENNReal.ofReal (if H_m m ζ ≤ r then 4 * Cχ ^ 2 / r ^ 2 * H_m m ζ else 0) ≤
      ENNReal.ofReal (4 * Cχ ^ 2 / r) := by
  by_cases hζ : H_m m ζ ≤ r
  · simp only [hζ, ite_true]
    have hc : 0 ≤ 4 * Cχ ^ 2 / r ^ 2 := by positivity
    refine ⟨?_, ENNReal.ofReal_le_ofReal ?_⟩
    · rw [show H_m m ζ = ζ.stat (w_m m) from rfl, ENNReal.ofReal_mul hc,
        Ginibre.Limit.BadWeight.ofReal_stat_eq ζ _ (w_m_nonneg m),
        ← lintegral_const_mul _ (show Measurable (fun z : ℂ => ENNReal.ofReal (w_m m z)) from
          (w_m m).continuous.measurable.ennreal_ofReal)]
      apply lintegral_mono
      intro z
      change ‖dEta m r ζ z‖ₑ ^ 2 ≤ ENNReal.ofReal (4 * Cχ ^ 2 / r ^ 2) *
        ENNReal.ofReal (w_m m z)
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hc]
      apply ENNReal.ofReal_le_ofReal
      have hs : ‖deriv χ (H_m m ζ / r) / r‖ ^ 2 ≤ Cχ ^ 2 / r ^ 2 := by
        rw [norm_div, Real.norm_of_nonneg hr.le, div_pow]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_χ_le _) 2) (sq_nonneg r)
      rw [dEta, norm_smul, mul_pow]
      calc
        _ ≤ (Cχ ^ 2 / r ^ 2) * (4 * w_m m z) :=
          mul_le_mul hs (gradient_w_m_sq_le m z) (sq_nonneg _) (by positivity)
        _ = _ := by ring
    · calc
        _ ≤ 4 * Cχ ^ 2 / r ^ 2 * r := mul_le_mul_of_nonneg_left hζ hc
        _ = _ := by field_simp
  · simp only [hζ, ite_false, ENNReal.ofReal_zero]
    have harg : 1 < H_m m ζ / r := (lt_div_iff₀ hr).2 (by simpa using lt_of_not_ge hζ)
    simp [dEta, deriv_χ_eq_zero harg]

/-- The cutoff multiplies only the residual factor of each tensor. -/
def cutoffMul (m : ℕ) (r : ℝ) (F : Lab → ℝ) : Lab → ℝ :=
  fun q => eta m r q.2 * F q

theorem cutoff_mul_mem_LabTensor (m : ℕ) (r : ℝ) {F : Lab → ℝ} (hF : F ∈ LabTensor) :
    cutoffMul m r F ∈ LabTensor := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨φ, g, hφ, hcs, hg, rfl⟩ := hF
    have he : cutoffMul m r (fun q => φ q.1 * g q.2) =
        (fun q : Lab => φ q.1 * (eta m r * g) q.2) := by
      funext q
      simp only [cutoffMul, Pi.mul_apply]
      ring
    rw [he]
    exact tensor_mem_LabTensor hφ hcs (ConfQuasiRegular.mul_mem_Csector (eta_mem_Csector m r) hg)
  | zero =>
    rw [show cutoffMul m r 0 = 0 from funext (fun q => mul_zero _)]
    exact LabTensor.zero_mem
  | add F G _ _ hF hG =>
    rw [show cutoffMul m r (F + G) = cutoffMul m r F + cutoffMul m r G from
      funext (fun q => mul_add _ _ _)]
    exact LabTensor.add_mem hF hG
  | smul c F _ hF =>
    have he : cutoffMul m r (c • F) = c • cutoffMul m r F := by
      funext q
      simp only [cutoffMul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact LabTensor.smul_mem c hF

private theorem labTensor_differentiable {F : Lab → ℝ} (hF : F ∈ LabTensor) :
    (∀ q : Lab, DifferentiableAt ℝ (fun u : ℂ => F (q.1 + u, q.2)) 0) ∧
    (∀ q : PointedLab, DifferentiableAt ℝ
      (fun u : ℂ => F (q.1.1, GinInst.kin.move (q.1.2, q.2) u)) 0) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨φ, g, hφ, _, hg, rfl⟩ := hF
    refine ⟨fun q => ?_, fun q => ?_⟩
    · have hs : DifferentiableAt ℝ (fun u : ℂ => q.1 + u) 0 :=
        (differentiableAt_const q.1).add differentiableAt_id
      exact ((hφ.differentiable (by simp)).differentiableAt.comp (0 : ℂ) hs).mul_const (g q.2)
    · exact ((Ginibre.Static.Kinematics.hasGradientAt_grad (guard_kin_Csector hg)
        (q.1.2, q.2)).differentiableAt).const_mul (φ q.1.1)
  | zero => exact ⟨fun _ => differentiableAt_const _, fun _ => differentiableAt_const _⟩
  | add F G _ _ hF hG =>
    exact ⟨fun q => (hF.1 q).add (hG.1 q), fun q => (hF.2 q).add (hG.2 q)⟩
  | smul c F _ hF =>
    exact ⟨fun q => (hF.1 q).const_smul c, fun q => (hF.2 q).const_smul c⟩

theorem tagGrad_cutoff_mul (m : ℕ) (r : ℝ) {F : Lab → ℝ} (hF : F ∈ LabTensor)
    (q : Lab) : tagGrad (cutoffMul m r F) q = eta m r q.2 • tagGrad F q := by
  have hd := ((labTensor_differentiable hF).1 q).hasFDerivAt.const_mul (eta m r q.2)
  unfold tagGrad cutoffMul gradient
  rw [hd.fderiv, map_smul]

private theorem hasGradientAt_H_m_move (m : ℕ) (ζ : Conf) (z : ℂ) :
    HasGradientAt (fun u : ℂ => H_m m (GinInst.kin.move (ζ, z) u)) (gradient (w_m m) z) 0 := by
  let ξ := Ginibre.ConfSpace.Campbell.eraseAt ζ z
  have hstat : (fun u : ℂ => H_m m (GinInst.kin.move (ζ, z) u)) =
      fun u => ξ.stat (w_m m) + w_m m (z + u) := by
    funext u
    change (∫ p, w_m m p ∂(ξ.toMeasure + Measure.dirac (z + u))) = _
    rw [integral_add_measure (ξ.integrable (w_m m)) (integrable_dirac (by simp)), integral_dirac]
    rfl
  have hd : HasFDerivAt (w_m m : ℂ → ℝ) (fderiv ℝ (w_m m : ℂ → ℝ) z) (z + 0) := by
    simpa using ((w_m_smooth m).differentiable (by simp) z).hasFDerivAt
  have hh := (hd.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).const_add z)).const_add
    (ξ.stat (w_m m))
  rw [hstat, hasGradientAt_iff_hasFDerivAt]
  simpa [gradient, Function.comp_def] using hh

private theorem hasGradientAt_eta_move (m : ℕ) (r : ℝ) (ζ : Conf) (z : ℂ)
    (h0 : GinInst.kin.move (ζ, z) 0 = ζ) :
    HasGradientAt (fun u : ℂ => eta m r (GinInst.kin.move (ζ, z) u)) (dEta m r ζ z) 0 := by
  let f : ℂ → ℝ := fun u => H_m m (GinInst.kin.move (ζ, z) u)
  have hd : HasDerivAt (fun s : ℝ => χ (s / r)) (deriv χ (H_m m ζ / r) / r) (f 0) := by
    have hc : HasDerivAt χ (deriv χ (f 0 / r)) (f 0 / r) :=
      ((χ_smooth.differentiable (by simp)) (f 0 / r)).hasDerivAt
    have hd' := hc.comp (f 0) ((hasDerivAt_id (f 0)).div_const r)
    simpa [f, h0, Function.comp_def, div_eq_mul_inv] using hd'
  have hm := hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_H_m_move m ζ z)
  rw [hasGradientAt_iff_hasFDerivAt, dEta, map_smul]
  exact hd.comp_hasFDerivAt 0 hm

/-- Assertion (4) at each genuine pointed residual occurrence. -/
theorem otherGrad_cutoff_mul (m : ℕ) (r : ℝ) {F : Lab → ℝ} (hF : F ∈ LabTensor)
    (q : PointedLab) (h0 : GinInst.kin.move (q.1.2, q.2) 0 = q.1.2) :
    otherGrad (cutoffMul m r F) q =
      eta m r q.1.2 • otherGrad F q + F q.1 • dEta m r q.1.2 q.2 := by
  have hf := ((labTensor_differentiable hF).2 q).hasFDerivAt.hasGradientAt
  have he := (hasGradientAt_mul (hasGradientAt_eta_move m r q.1.2 q.2 h0) hf).gradient
  change otherGrad (cutoffMul m r F) q = _ at he
  simpa only [h0, gradient, otherGrad, Prod.eta] using he

theorem ae_otherGrad_cutoff_mul (m : ℕ) (r : ℝ) {F : Lab → ℝ} (hF : F ∈ LabTensor) :
    ∀ᵐ q ∂Γsharp, otherGrad (cutoffMul m r F) q =
      eta m r q.1.2 • otherGrad F q + F q.1 • dEta m r q.1.2 q.2 :=
  MarkedWindowBounds.ae_move_zero_lab.mono (otherGrad_cutoff_mul m r hF)

/-- The additional term in the residual derivative of the product. -/
def extra (m : ℕ) (r : ℝ) (F : Lab → ℝ) (q : PointedLab) : ℂ :=
  F q.1 • dEta m r q.1.2 q.2

theorem lintegral_extra_sq_le (m : ℕ) {r : ℝ} (hr : 0 < r)
    {F : Lab → ℝ} (hF : Measurable F) :
    (∫⁻ q, ‖extra m r F q‖ₑ ^ 2 ∂Γsharp) ≤
      ENNReal.ofReal (4 * Cχ ^ 2 / r) * ∫⁻ q, ‖F q‖ₑ ^ 2 ∂Γ := by
  have hm : Measurable (fun q : PointedLab => ‖extra m r F q‖ₑ ^ 2) :=
    ((hF.comp measurable_fst).smul (measurable_dEta m r)).enorm.pow_const 2
  have he := MarkedWindowBounds.lintegral_pointed_tag_window
    (A := (univ : Set ℂ)) MeasurableSet.univ hm
  simp only [univ_prod_univ, Measure.restrict_univ] at he
  rw [he]
  have hrow (q : Lab) : Measurable (fun z : ℂ => ‖dEta m r q.2 z‖ₑ ^ 2) :=
    ((measurable_dEta m r).comp (measurable_const.prodMk measurable_id)).enorm.pow_const 2
  calc
    _ = ∫⁻ q, ‖F q‖ₑ ^ 2 * ∫⁻ z, ‖dEta m r q.2 z‖ₑ ^ 2 ∂q.2.toMeasure ∂Γ := by
      apply lintegral_congr
      intro q
      simp_rw [extra, enorm_smul, mul_pow, lintegral_const_mul _ (hrow q)]
    _ ≤ ∫⁻ q, ‖F q‖ₑ ^ 2 * ENNReal.ofReal (4 * Cχ ^ 2 / r) ∂Γ :=
      lintegral_mono fun q => mul_le_mul_right ((lintegral_dEta_sq_le m hr q.2).1.trans
        (lintegral_dEta_sq_le m hr q.2).2) _
    _ = _ := by rw [lintegral_mul_const _ (hF.enorm.pow_const 2), mul_comm]

private theorem eLpNorm_two_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ := by
  have hh := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] using hh

theorem memLp_extra (m : ℕ) {r : ℝ} (hr : 0 < r) {F : Lab → ℝ}
    (hF : Measurable F) (hval : MemLp F 2 Γ) : MemLp (extra m r F) 2 Γsharp := by
  have hm : Measurable (extra m r F) := (hF.comp measurable_fst).smul (measurable_dEta m r)
  change eLpNorm (extra m r F) 2 Γsharp < ⊤
  have hfin := (lintegral_extra_sq_le m hr hF).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Ginibre.Static.lintegral_enorm_sq_lt_top hval))
  rw [← eLpNorm_two_sq hm.aestronglyMeasurable] at hfin
  exact lt_top_iff_ne_top.2 fun he => by simp [he] at hfin

private theorem memLp_smul_unit_box {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {f : α → E} {p : α → ℝ}
    (hf : MemLp f 2 μ) (hp : Measurable p) (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1) :
    MemLp (fun x => p x • f x) 2 μ := by
  refine hf.of_le (hp.aestronglyMeasurable.smul hf.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_smul, Real.norm_of_nonneg (h0 x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (h1 x)

/-- The cutoff product preserves finite energy of the entire original tensor sum. -/
theorem cutoff_mul_mem_LabD0 (F : LabD0) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    cutoffMul m r F.1 ∈ LabD0 := by
  obtain ⟨ht, hv, hx, hy⟩ := F.2
  have hm := (eta_mem_Csector m r).1
  refine ⟨cutoff_mul_mem_LabTensor m r ht,
    memLp_smul_unit_box hv (hm.comp measurable_snd) (fun q => eta_nonneg m r q.2)
      (fun q => eta_le_one m r q.2), ?_, ?_⟩
  · rw [show tagGrad (cutoffMul m r F.1) = _ from funext (tagGrad_cutoff_mul m r ht)]
    exact memLp_smul_unit_box hx (hm.comp measurable_snd) (fun q => eta_nonneg m r q.2)
      (fun q => eta_le_one m r q.2)
  · have hb := memLp_smul_unit_box hy (hm.comp measurable_fst.snd)
      (fun q => eta_nonneg m r q.1.2) (fun q => eta_le_one m r q.1.2)
    have he := memLp_extra m hr (measurable_of_mem_LabTensor ht) hv
    exact MemLp.ae_eq (Filter.EventuallyEq.symm (ae_otherGrad_cutoff_mul m r ht)) (hb.add he)

/-- A common tag support and residual locality ball for the whole tensor sum. -/
theorem labTensor_window {F : Lab → ℝ} (hF : F ∈ LabTensor) :
    ∃ A : Set ℂ, IsCompact A ∧
      (∀ q : Lab, q.1 ∉ A → F q = 0) ∧
      ∃ j : ℕ, ∀ x : ℂ, IsLocal ((j : ℝ) + 1) (fun ζ => F (x, ζ)) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨φ, g, _, hφ, hg, rfl⟩ := hF
    obtain ⟨R, hR⟩ := hg.2.1
    obtain ⟨j, hj⟩ := exists_nat_gt R
    refine ⟨tsupport φ, hφ.isCompact, fun q hq => ?_, j, fun x ζ ξ he => ?_⟩
    · change φ q.1 * g q.2 = 0
      rw [Function.notMem_support.mp (fun hh => hq (subset_tsupport _ hh)), zero_mul]
    · exact congrArg (φ x * ·) (hR.mono (by linarith : R ≤ (j : ℝ) + 1) ζ ξ he)
  | zero => exact ⟨∅, isCompact_empty, fun _ _ => rfl, 0, fun _ _ _ _ => rfl⟩
  | add F G _ _ hF hG =>
    obtain ⟨A, hA, hFA, j, hj⟩ := hF
    obtain ⟨D, hD, hGD, k, hk⟩ := hG
    refine ⟨A ∪ D, hA.union hD, fun q hq => ?_, max j k, fun x ζ ξ he => ?_⟩
    · change F q + G q = 0
      rw [hFA _ (fun h => hq (Or.inl h)), hGD _ (fun h => hq (Or.inr h)), zero_add]
    · have h₁ : (j : ℝ) + 1 ≤ (↑(max j k) : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (le_max_left j k)
      have h₂ : (k : ℝ) + 1 ≤ (↑(max j k) : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (le_max_right j k)
      change F (x, ζ) + G (x, ζ) = F (x, ξ) + G (x, ξ)
      exact congrArg₂ (· + ·) ((hj x).mono h₁ ζ ξ he) ((hk x).mono h₂ ζ ξ he)
  | smul c F _ hF =>
    obtain ⟨A, hA, hFA, j, hj⟩ := hF
    refine ⟨A, hA, fun q hq => ?_, j, fun x ζ ξ he => ?_⟩
    · change c * F q = 0
      rw [hFA q hq, mul_zero]
    · change c * F (x, ζ) = c * F (x, ξ)
      exact congrArg (c * ·) (hj x ζ ξ he)

/-- Every raw tensor sum is continuous on the laboratory space. -/
theorem continuous_of_mem_LabTensor {F : Lab → ℝ} (hF : F ∈ LabTensor) : Continuous F := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨φ, g, hφ, _, hg, rfl⟩ := hF
    exact (hφ.continuous.comp continuous_fst).mul
      ((ConfQuasiRegular.continuous_of_mem_Csector hg).comp continuous_snd)
  | zero => exact continuous_const
  | add F G _ _ hF hG => exact hF.add hG
  | smul c F _ hF => exact hF.const_smul c

private theorem count_le_of_eta_ne_zero {ζ : Conf} {m j : ℕ} (hj : j < m) {r : ℝ}
    (hr : 0 < r) (hη : eta m r ζ ≠ 0) :
    ζ.toMeasure (CompactCaps.capBall j) ≤ (⌈r / a j⌉₊ : ℝ≥0∞) := by
  have hR : H_m m ζ ≤ r := by
    by_contra! hr'
    exact hη (χ_eq_zero ((le_div_iff₀ hr).2 (by simpa using hr'.le)))
  have ht : a j * ζ.stat (h j) ≤ H_m m ζ := by
    rw [H_m_eq_sum]
    exact Finset.single_le_sum (fun k _ => H_term_nonneg ζ k) (Finset.mem_range.mpr hj)
  have hbound := stat_le_of_term_le hr.le (ζ := ζ) (j := j)
    (ENNReal.ofReal_le_ofReal (ht.trans hR))
  refine (count_le_h_stat ζ j).trans ?_
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hbound.trans (Nat.le_ceil _))

private theorem restrict_capBall_mem_tupleWindow (ζ : Conf) (j c : ℕ)
    (hc : ζ.toMeasure (CompactCaps.capBall j) ≤ (c : ℝ≥0∞)) :
    CompactCaps.restrict ζ (CompactCaps.capBall j) Metric.isOpen_ball.measurableSet ∈
      CompactCaps.tupleWindow (Metric.closedBall 0 ((j : ℝ) + 1)) c := by
  let S := CompactCaps.capBall j
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet
  let ξ := CompactCaps.restrict ζ S hS
  obtain ⟨n, hn⟩ := ζ.count_nat S hS Metric.isBounded_ball
  have hmass : ξ.toMeasure univ = (n : ℝ≥0∞) := by
    change (ζ.toMeasure.restrict S) univ = _
    rw [Measure.restrict_apply_univ, hn]
  have hncap : n ≤ c := by
    rw [hn] at hc
    exact_mod_cast hc
  obtain ⟨x, hx⟩ := CompactCaps.exists_tuple_of_mass ξ n hmass
  have h0 : (ofTuple x).toMeasure Sᶜ = 0 := by
    rw [hx]
    change (ζ.toMeasure.restrict S) Sᶜ = 0
    rw [Measure.restrict_apply hS.compl, compl_inter_self, measure_empty]
  have hmem (i : Fin n) : x i ∈ Metric.closedBall 0 ((j : ℝ) + 1) :=
    Metric.ball_subset_closedBall (CompactCaps.tuple_mem_of_compl_null x h0 i)
  exact mem_iUnion.2 ⟨⟨n, Nat.lt_succ_of_le hncap⟩, fun i => ⟨x i, hmem i⟩, hx⟩

/-- A single sufficiently long partial sum works at every positive cutoff height. -/
theorem eventually_cutoff_mul_bounded {F : Lab → ℝ} (hF : F ∈ LabTensor) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ r : ℝ, 0 < r →
      ∃ M : ℝ, ∀ q : Lab, ‖cutoffMul m r F q‖ ≤ M := by
  obtain ⟨A, hA, hzero, j, hj⟩ := labTensor_window hF
  refine ⟨j + 1, fun m hm r hr => ?_⟩
  let S := CompactCaps.capBall j
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet
  let T := CompactCaps.tupleWindow (Metric.closedBall (0 : ℂ) ((j : ℝ) + 1)) ⌈r / a j⌉₊
  have hT : IsCompact T := CompactCaps.isCompact_tupleWindow (isCompact_closedBall _ _) _
  obtain ⟨M, hM⟩ := (hA.prod hT).exists_bound_of_continuousOn
    (continuous_of_mem_LabTensor hF).continuousOn
  refine ⟨max M 0, fun q => ?_⟩
  by_cases htag : q.1 ∈ A
  · by_cases hη : eta m r q.2 = 0
    · simp [cutoffMul, hη]
    · let ξ := CompactCaps.restrict q.2 S hS
      have hξ : ξ ∈ T := restrict_capBall_mem_tupleWindow q.2 j _
        (count_le_of_eta_ne_zero (Nat.lt_of_succ_le hm) hr hη)
      have hloc : F (q.1, q.2) = F (q.1, ξ) := by
        apply hj q.1
        change q.2.toMeasure.restrict S = (q.2.toMeasure.restrict S).restrict S
        rw [Measure.restrict_restrict hS, inter_self]
      change ‖eta m r q.2 * F (q.1, q.2)‖ ≤ _
      rw [hloc, norm_mul, Real.norm_of_nonneg (eta_nonneg m r q.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (eta_le_one m r q.2)).trans
        ((hM (q.1, ξ) ⟨htag, hξ⟩).trans (le_max_left _ _))
  · simp [cutoffMul, hzero q htag]

/-- The raw cutoff trial with all three classes taken on their original measures. -/
def cutoffCore (F : LabD0) (m : ℕ) (r : ℝ) (hr : 0 < r) : LabD0 :=
  ⟨cutoffMul m r F.1, cutoff_mul_mem_LabD0 F m hr⟩

private theorem levelHeight_pos (n : ℕ) : 0 < ConfFormNest.levelHeight n := by
  unfold ConfFormNest.levelHeight
  positivity

private theorem tendsto_const_div_height (c : ℝ) :
    Tendsto (fun n => c / ConfFormNest.levelHeight n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact h.const_div_atTop c

private theorem tendsto_eta_height (m : ℕ) (ζ : Conf) :
    Tendsto (fun n => eta m (ConfFormNest.levelHeight n) ζ) atTop (𝓝 1) := by
  rw [← χ_zero]
  exact (χ_smooth.continuous.tendsto (0 : ℝ)).comp (tendsto_const_div_height (H_m m ζ))

private theorem tendsto_toLp_eta {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {f : α → E}
    (hf : MemLp f 2 μ) {residual : α → Conf} (hm : Measurable residual) (m : ℕ) :
    Tendsto (fun n => (memLp_smul_unit_box hf
      ((eta_mem_Csector m (ConfFormNest.levelHeight n)).1.comp hm)
      (fun q => eta_nonneg m _ (residual q)) (fun q => eta_le_one m _ (residual q))).toLp
      (fun q => eta m (ConfFormNest.levelHeight n) (residual q) • f q))
      atTop (𝓝 (hf.toLp f)) := by
  apply Ginibre.Static.tendsto_toLp_of_dominated _ hf hf
  · intro n
    refine ae_of_all _ fun q => ?_
    have he : eta m (ConfFormNest.levelHeight n) (residual q) • f q - f q =
        (eta m (ConfFormNest.levelHeight n) (residual q) - 1) • f q := by
      rw [sub_smul, one_smul]
    rw [he, norm_smul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [eta_nonneg m (ConfFormNest.levelHeight n) (residual q)],
      by linarith [eta_le_one m (ConfFormNest.levelHeight n) (residual q)]⟩
  · refine ae_of_all _ fun q => ?_
    simpa only [one_smul] using (tendsto_eta_height m (residual q)).smul_const (f q)

private theorem norm_sq_toLp_extra_le {F : Lab → ℝ} (hF : Measurable F)
    (hv : MemLp F 2 Γ) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ‖(memLp_extra m hr hF hv).toLp (extra m r F)‖ ^ 2 ≤
      (4 * Cχ ^ 2 / r) * (∫⁻ q, ‖F q‖ₑ ^ 2 ∂Γ).toReal := by
  have hmem := memLp_extra m hr hF hv
  have hfinite : ENNReal.ofReal (4 * Cχ ^ 2 / r) * (∫⁻ q, ‖F q‖ₑ ^ 2 ∂Γ) ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Ginibre.Static.lintegral_enorm_sq_lt_top hv)).ne
  have hle := ENNReal.toReal_mono hfinite (lintegral_extra_sq_le m hr hF)
  rw [← eLpNorm_two_sq hmem.aestronglyMeasurable, ENNReal.toReal_pow,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * Cχ ^ 2 / r)] at hle
  simpa only [Lp.norm_toLp] using hle

private theorem tendsto_toLp_extra {F : Lab → ℝ} (hF : Measurable F)
    (hv : MemLp F 2 Γ) (m : ℕ) :
    Tendsto (fun n => (memLp_extra m (levelHeight_pos n) hF hv).toLp
      (extra m (ConfFormNest.levelHeight n) F)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := squeeze_zero (fun n => sq_nonneg _)
    (fun n => norm_sq_toLp_extra_le hF hv m (levelHeight_pos n))
    (by simpa only [zero_mul] using
      (tendsto_const_div_height (4 * Cχ ^ 2)).mul_const (∫⁻ q, ‖F q‖ₑ ^ 2 ∂Γ).toReal)
  have hh := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp ht
  dsimp only [Function.comp_def] at hh
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hh

private theorem tendsto_form_of_components {u : TaggedForm.FormSpace} {v : ℕ → TaggedForm.FormSpace}
    (hi : Tendsto (fun n => TaggedForm.i (v n)) atTop (𝓝 (TaggedForm.i u)))
    (ht : Tendsto (fun n => TaggedForm.tagDer (v n)) atTop (𝓝 (TaggedForm.tagDer u)))
    (ho : Tendsto (fun n => TaggedForm.otherDer (v n)) atTop (𝓝 (TaggedForm.otherDer u))) :
    Tendsto v atTop (𝓝 u) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hs : Tendsto (fun n => ‖v n - u‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [← real_inner_self_eq_norm_sq, TaggedForm.graph_inner, TaggedForm.E_apply,
      real_inner_self_eq_norm_sq, map_sub]
    have h := ((tendsto_iff_norm_sub_tendsto_zero.1 hi).pow 2).add
      ((((tendsto_iff_norm_sub_tendsto_zero.1 ht).pow 2).add
        ((tendsto_iff_norm_sub_tendsto_zero.1 ho).pow 2)).const_mul (1 / 2 : ℝ))
    simpa using h
  have hh := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hs
  dsimp only [Function.comp_def] at hh
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hh

/-- Raising the cutoff height at fixed finite m approximates every original core trial. -/
theorem tendsto_coreEmbed_cutoffCore (F : LabD0) (m : ℕ) :
    Tendsto (fun n => TaggedForm.coreEmbed
      (cutoffCore F m (ConfFormNest.levelHeight n) (levelHeight_pos n)))
      atTop (𝓝 (TaggedForm.coreEmbed F)) := by
  apply tendsto_form_of_components
  · simp only [TaggedForm.i_coreEmbed]
    exact tendsto_toLp_eta F.2.2.1 measurable_snd m
  · simp only [TaggedForm.tagDer_coreEmbed]
    have ht := tendsto_toLp_eta F.2.2.2.1 measurable_snd m
    apply ht.congr
    intro n
    apply Lp.ext
    have hm : MemLp (fun q : Lab =>
        eta m (ConfFormNest.levelHeight n) q.2 • tagGrad F.1 q) 2 Γ :=
      memLp_smul_unit_box F.2.2.2.1 ((eta_mem_Csector m _).1.comp measurable_snd)
        (fun q => eta_nonneg m _ q.2) (fun q => eta_le_one m _ q.2)
    simp only [tagClass]
    filter_upwards [MemLp.coeFn_toLp hm, MemLp.coeFn_toLp
      (cutoffCore F m (ConfFormNest.levelHeight n) (levelHeight_pos n)).2.2.2.1] with q h₁ h₂
    rw [h₁, h₂]
    exact (tagGrad_cutoff_mul m _ F.2.1 q).symm
  · simp only [TaggedForm.otherDer_coreEmbed]
    have ht := tendsto_toLp_eta F.2.2.2.2 measurable_fst.snd m
    have he := tendsto_toLp_extra (measurable_of_mem_LabTensor F.2.1) F.2.2.1 m
    have hh := ht.add he
    rw [add_zero] at hh
    apply hh.congr
    intro n
    apply Lp.ext
    simp only [otherClass]
    have hm : MemLp (fun q : PointedLab =>
        eta m (ConfFormNest.levelHeight n) q.1.2 • otherGrad F.1 q) 2 Γsharp :=
      memLp_smul_unit_box F.2.2.2.2 ((eta_mem_Csector m _).1.comp measurable_fst.snd)
        (fun q => eta_nonneg m _ q.1.2) (fun q => eta_le_one m _ q.1.2)
    have hExtra := memLp_extra m (levelHeight_pos n) (measurable_of_mem_LabTensor F.2.1) F.2.2.1
    filter_upwards [Lp.coeFn_add (hm.toLp _) (hExtra.toLp _), MemLp.coeFn_toLp hm,
      MemLp.coeFn_toLp hExtra,
      MemLp.coeFn_toLp (cutoffCore F m (ConfFormNest.levelHeight n) (levelHeight_pos n)).2.2.2.2,
      ae_otherGrad_cutoff_mul m (ConfFormNest.levelHeight n) F.2.1] with q h₁ h₂ h₃ h₄ h₅
    rw [h₁, Pi.add_apply, h₂, h₃, h₄]
    exact h₅.symm

/-- The pointwise bounded members of the pinned tensor core. -/
def BoundedCore := {F : LabD0 // ∃ M : ℝ, ∀ q : Lab, ‖F.1 q‖ ≤ M}

def boundedCoreEmbed (F : BoundedCore) : TaggedForm.FormSpace := TaggedForm.coreEmbed F.1

theorem denseRange_boundedCoreEmbed : DenseRange boundedCoreEmbed := by
  have hsubset : range TaggedForm.coreEmbed ⊆ closure (range boundedCoreEmbed) := by
    rintro _ ⟨F, rfl⟩
    obtain ⟨m, hm⟩ := eventually_cutoff_mul_bounded F.2.1
    refine mem_closure_iff_seq_limit.mpr ⟨fun n => TaggedForm.coreEmbed
      (cutoffCore F m (ConfFormNest.levelHeight n) (levelHeight_pos n)), fun n => ?_,
      tendsto_coreEmbed_cutoffCore F m⟩
    exact ⟨⟨_, hm m le_rfl _ (levelHeight_pos n)⟩, rfl⟩
  intro u
  exact (closure_minimal hsubset isClosed_closure) (TaggedForm.denseRange_coreEmbed u)

end

end Ginibre.Dyn.TaggedCutoff
