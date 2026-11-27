import Ginibre.Limit.BoundedMark
import Ginibre.Limit.IsGin
import Ginibre.Finite.BadFin
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Topology.Metrizable.Uniformity

/-! # Joint convergence of the bounded-mark Campbell measures and the full weight -/

namespace GinibreLimit.JointWeight

open Filter MeasureTheory Set Topology Function ProbabilityTheory
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite
open GinibreLimit.BoundedMark
open scoped ENNReal NNReal CompactlySupported BoundedContinuousFunction

noncomputable section

/-- Reinsert all three marked occurrences into the remainder. -/
def Q (y : MarkedThree) : Conf :=
  ⟨y.2.toMeasure + (ofTuple y.1).toMeasure, fun B hB hb => by
    obtain ⟨m, hm⟩ := y.2.count_nat B hB hb
    obtain ⟨n, hn⟩ := (ofTuple y.1).count_nat B hB hb
    exact ⟨m + n, by rw [Measure.add_apply, hm, hn, Nat.cast_add]⟩⟩

@[simp]
theorem Q_toMeasure (y : MarkedThree) :
    (Q y).toMeasure = y.2.toMeasure + conf y.1 := rfl

theorem Q_tuple_erase (ξ : Conf) (ι : Fin 3 ↪ Occ ξ) :
    Q (tuple ξ ι, erase ξ ι) = ξ :=
  Conf.toMeasure_injective (erase_add_conf ξ ι).symm

theorem continuous_Q : Continuous Q := by
  rw [continuous_iff_stat]
  intro f
  have h (y : MarkedThree) : (Q y).stat f = y.2.stat f + (ofTuple y.1).stat f :=
    integral_add_measure (y.2.integrable f) ((ofTuple y.1).integrable f)
  simp_rw [h]
  exact ((continuous_stat f).comp continuous_snd).add
    ((continuous_stat f).comp ((continuous_ofTuple 3).comp continuous_fst))

theorem measurable_Q : Measurable Q := continuous_Q.measurable

/-- The extended nonnegative weight. -/
def WInf (L : ℝ) (a : ℂ) (ξ : Conf) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (wa L a z) ∂ξ.toMeasure

private theorem measurable_wa (L : ℝ) (a : ℂ) : Measurable (wa L a) := by
  unfold wa
  fun_prop

theorem measurable_WInf (L : ℝ) (a : ℂ) : Measurable (WInf L a) :=
  (measurable_wa L a).ennreal_ofReal.lintegral_kernel (κ := confKernel)

/-- The real coordinate in the weak convergence statement. -/
def W (L : ℝ) (a : ℂ) (ξ : Conf) : ℝ := (WInf L a ξ).toReal

/-- Retain the marks and the remainder, and append the weight of the reinserted configuration. -/
def liftW (L : ℝ) (a : ℂ) (y : MarkedThree) : MarkedThree × ℝ := (y, W L a (Q y))

theorem measurable_liftW (L : ℝ) (a : ℂ) : Measurable (liftW L a) :=
  measurable_id.prodMk ((measurable_WInf L a).ennreal_toReal.comp measurable_Q)

private def tupleOccEquiv {N : ℕ} (x : Fin N → ℂ) : Fin N ≃ Occ (ofTuple x) := by
  classical
  apply Equiv.ofFiberEquiv (f := x) (g := fun u => u.1)
  intro z
  have h := mult_cast (ofTuple x) z
  rw [ofTuple_toMeasure, conf_apply_eq_card x (measurableSet_singleton z)] at h
  have hc : Fintype.card {j : Fin N // x j = z} = Fintype.card (Fin (mult (ofTuple x) z)) := by
    rw [Fintype.card_subtype, Fintype.card_fin]
    exact_mod_cast (show (mult (ofTuple x) z : ℝ≥0∞) =
      ((Finset.univ.filter fun j => x j = z).card : ℝ≥0∞) from by simpa only [mem_singleton_iff] using h).symm
  refine (Fintype.equivOfCardEq hc).trans ?_
  exact
    { toFun := fun j => ⟨⟨z, j⟩, rfl⟩
      invFun := fun u => u.2 ▸ u.1.2
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨w, j⟩, hw⟩; change w = z at hw; subst w; rfl }

private theorem occSum_ofTuple {N k : ℕ} (x : Fin N → ℂ) (f : (Fin k → ℂ) → ℝ≥0∞) :
    (∑' ι : Fin k ↪ Occ (ofTuple x), f (tuple (ofTuple x) ι)) =
      orderedSum (fun q => f q.1) x := by
  classical
  let e := Equiv.embeddingCongr (Equiv.refl (Fin k)) (tupleOccEquiv x)
  rw [← e.tsum_eq, tsum_fintype]
  unfold orderedSum
  apply Finset.sum_congr rfl
  intro i _
  congr 1

private theorem orderedOcc_gin_le (N k : ℕ) {f : (Fin k → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ξ, ∑' ι : Fin k ↪ Occ ξ, f (tuple ξ ι) ∂(gin N : Measure Conf)) ≤
      (ENNReal.ofReal Real.pi⁻¹) ^ k * ∫⁻ p, f p := by
  have hm : Measurable (fun ξ : Conf => ∑' ι : Fin k ↪ Occ ξ, f (tuple ξ ι)) :=
    measurable_occSum k (hf.comp measurable_fst)
  rw [gin_toMeasure, lintegral_map hm (measurable_ofTuple N)]
  simp_rw [occSum_ofTuple]
  by_cases hk : k ≤ N
  · rw [Moments.lintegral_orderedSum_fst hk hf, ← lintegral_const_mul _ hf]
    refine lintegral_mono fun p => ?_
    gcongr
    have e : k + (N - k) = N := Nat.add_sub_cancel' hk
    rw [GaudinGeneral.rhoK_eq_det_Kfin, e, ← ENNReal.ofReal_pow (inv_nonneg.mpr Real.pi_pos.le)]
    exact ENNReal.ofReal_le_ofReal (det_Kfin_le N k p).2
  · have hlt : N < k := lt_of_not_ge hk
    simp [orderedSum_eq_zero_of_lt hlt]

/-- The uniform ordered factorial bound for nonnegative Borel tests under the entire family. -/
theorem orderedOcc_law_le (κ : Option ℕ) (k : ℕ) {f : (Fin k → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ξ, ∑' ι : Fin k ↪ Occ ξ, f (tuple ξ ι) ∂(law κ : Measure Conf)) ≤
      (ENNReal.ofReal Real.pi⁻¹) ^ k * ∫⁻ p, f p := by
  cases κ with
  | some N => exact orderedOcc_gin_le N k hf
  | none =>
    change (∫⁻ ξ, ∑' ι : Fin k ↪ Occ ξ, f (tuple ξ ι) ∂(ginInf : Measure Conf)) ≤ _
    rw [lintegral_ordered_ginInf k hf, ← lintegral_const_mul _ hf]
    refine lintegral_mono fun p => ?_
    rw [mul_comm (f p), ← ENNReal.ofReal_pow (inv_nonneg.mpr Real.pi_pos.le)]
    gcongr
    exact ENNReal.ofReal_le_ofReal (det_Kinf_le k p).2


private theorem lintegral_law_counting_le (κ : Option ℕ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ξ : Conf, ∫⁻ z, f z ∂ξ.toMeasure ∂(law κ : Measure Conf)) ≤
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z, f z := by
  let g (p : Fin 1 → ℂ) := f (p 0)
  have hg : Measurable g := hf.comp (measurable_pi_apply 0)
  have hF : Measurable (fun y : (Fin 1 → ℂ) × Conf => g y.1) := hg.comp measurable_fst
  have he (ξ : Conf) :
      (∫⁻ y, g y.1 ∂campbellKernel 1 ξ) = ∫⁻ z, f z ∂ξ.toMeasure := by
    rw [show campbellKernel 1 = stepKernel 0 ∘ₖ campbellKernel 0 from rfl,
      Kernel.lintegral_comp _ _ _ hF, campbellKernel, Kernel.lintegral_deterministic,
      lintegral_stepKernel 0 _ hF]
    rfl
  have h := orderedOcc_law_le κ 1 hg
  rw [← lintegral_Gamma _ 1 _ hF, lintegral_Gamma_kernel _ _ hF] at h
  simp_rw [he, pow_one] at h
  have hh := (volume_preserving_piUnique (fun _ : Fin 1 => ℂ)).lintegral_comp hf
  change (∫⁻ p : Fin 1 → ℂ, g p) = _ at hh
  rwa [hh] at h

/-- The (unmarked) expected extended weight is bounded by the full first-intensity integral. -/
theorem lintegral_WInf_law_le (κ : Option ℕ) {L : ℝ} (hL : 0 < L) (a : ℂ) :
    (∫⁻ ξ, WInf L a ξ ∂(law κ : Measure Conf)) ≤ ENNReal.ofReal (L ^ 2) := by
  calc
    _ ≤ ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z, ENNReal.ofReal (wa L a z) :=
      lintegral_law_counting_le κ (measurable_wa L a).ennreal_ofReal
    _ = _ := by
      rw [BadFin.lintegral_wa L hL a, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
      congr 1
      field_simp

theorem law_ae_WInf_lt_top (κ : Option ℕ) {L : ℝ} (hL : 0 < L) (a : ℂ) :
    ∀ᵐ ξ ∂(law κ : Measure Conf), WInf L a ξ < ⊤ :=
  ae_lt_top (measurable_WInf L a) ((lintegral_WInf_law_le κ hL a).trans_lt ENNReal.ofReal_lt_top).ne

private def box3 (a : ℂ) (r : ℝ) : Set (Fin 3 → ℂ) :=
  Set.pi univ (fun _ => Metric.ball a r)

private theorem measurableSet_box3 (a : ℂ) (r : ℝ) : MeasurableSet (box3 a r) :=
  MeasurableSet.univ_pi fun _ => measurableSet_ball

private def fourthTest (a : ℂ) (r : ℝ) (g : ℂ → ℝ≥0∞) (p : Fin 4 → ℂ) : ℝ≥0∞ :=
  g (p 0) * (box3 a r).indicator 1 (p ∘ Fin.succ)

private theorem measurable_fourthTest (a : ℂ) (r : ℝ) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fourthTest a r g) :=
  (hg.comp (measurable_pi_apply 0)).mul
    ((measurable_one.indicator (measurableSet_box3 a r)).comp
      (measurable_pi_iff.mpr fun i => measurable_pi_apply i.succ))

private theorem lintegral_fourthTest (a : ℂ) (r : ℝ) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, fourthTest a r g p) = volume (Metric.ball a r) ^ 3 * ∫⁻ z, g z := by
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℂ) 0).symm
  rw [← he.lintegral_comp (measurable_fourthTest a r hg)]
  change (∫⁻ p : ℂ × (Fin 3 → ℂ), g p.1 * (box3 a r).indicator 1 p.2) = _
  rw [Measure.volume_eq_prod, lintegral_prod_mul hg.aemeasurable
    (measurable_one.indicator (measurableSet_box3 a r)).aemeasurable,
    lintegral_indicator_one (measurableSet_box3 a r), box3, volume_pi_pi, Fin.prod_const, mul_comm]

private theorem lintegral_beta_remainder_eq (κ : Option ℕ) (a : ℂ) (r : ℝ)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y : MarkedThree, ∫⁻ z, g z ∂y.2.toMeasure ∂(beta κ a r : Measure MarkedThree)) =
      ∫⁻ ξ, ∑' ι : Fin 4 ↪ Occ ξ, fourthTest a r g (tuple ξ ι) ∂(law κ : Measure Conf) := by
  have hf : Measurable fun y : (Fin 4 → ℂ) × Conf => fourthTest a r g y.1 :=
    (measurable_fourthTest a r hg).comp measurable_fst
  rw [← lintegral_Gamma _ 4 _ hf, beta_coe]
  change (∫⁻ y in marksIn 3 (Metric.ball a r), ∫⁻ z, g z ∂y.2.toMeasure
    ∂Gamma (law κ : Measure Conf) 3) = _
  have hm : Measurable ((marksIn 3 (Metric.ball a r)).indicator
      (fun y : MarkedThree => ∫⁻ z, g z ∂y.2.toMeasure)) :=
    ((hg.lintegral_kernel (κ := confKernel)).comp measurable_snd).indicator
      (measurableSet_marksIn 3 measurableSet_ball)
  rw [← lintegral_indicator (measurableSet_marksIn 3 measurableSet_ball),
    lintegral_Gamma_kernel _ 3 hm, lintegral_Gamma_kernel _ 4 hf]
  simp only [campbellKernel, Kernel.lintegral_comp _ _ _ hf]
  refine lintegral_congr fun ξ => lintegral_congr fun y => ?_
  rw [lintegral_stepKernel 3 y hf]
  have h (z : ℂ) : fourthTest a r g (Fin.cons z y.1) =
      (marksIn 3 (Metric.ball a r)).indicator (fun _ => g z) y := by
    have he : (Fin.cons z y.1) ∘ Fin.succ = y.1 := funext fun _ => Fin.cons_succ _ _ _
    by_cases hy : y ∈ marksIn 3 (Metric.ball a r)
    · rw [indicator_of_mem hy, fourthTest, Fin.cons_zero, he, indicator_of_mem]
      · simp
      · exact Set.mem_univ_pi.mpr hy
    · rw [indicator_of_notMem hy, fourthTest, Fin.cons_zero, he, indicator_of_notMem]
      · simp
      · exact fun hmem => hy (Set.mem_univ_pi.mp hmem)
  simp_rw [h]
  change (marksIn 3 (Metric.ball a r)).indicator _ y = _
  by_cases hy : y ∈ marksIn 3 (Metric.ball a r)
  · simp_rw [indicator_of_mem hy]
  · simp_rw [indicator_of_notMem hy, lintegral_zero]

/-- A residual atom, together with the ordered triple, is governed by the fourth factorial bound. -/
theorem lintegral_beta_remainder_le (κ : Option ℕ) (a : ℂ) (r : ℝ)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y : MarkedThree, ∫⁻ z, g z ∂y.2.toMeasure ∂(beta κ a r : Measure MarkedThree)) ≤
      (ENNReal.ofReal Real.pi⁻¹) ^ 4 * volume (Metric.ball a r) ^ 3 * ∫⁻ z, g z := by
  rw [lintegral_beta_remainder_eq κ a r hg, mul_assoc, ← lintegral_fourthTest a r hg]
  exact orderedOcc_law_le κ 4 (measurable_fourthTest a r hg)

private def tailTest (L : ℝ) (a : ℂ) (R : ℝ) : ℂ → ℝ≥0∞ :=
  (Metric.closedBall a R)ᶜ.indicator (fun z => ENNReal.ofReal (wa L a z))

private theorem measurable_tailTest (L : ℝ) (a : ℂ) (R : ℝ) :
    Measurable (tailTest L a R) :=
  (measurable_wa L a).ennreal_ofReal.indicator Metric.isClosed_closedBall.measurableSet.compl

/-- Full-configuration weight outside a closed cutoff disk. -/
def weightTail (L : ℝ) (a : ℂ) (R : ℝ) (ξ : Conf) : ℝ≥0∞ :=
  ∫⁻ z, tailTest L a R z ∂ξ.toMeasure

theorem measurable_weightTail (L : ℝ) (a : ℂ) (R : ℝ) : Measurable (weightTail L a R) :=
  (measurable_tailTest L a R).lintegral_kernel (κ := confKernel)

/-- Area integral of the same weight outside the cutoff disk. -/
def areaTail (L : ℝ) (a : ℂ) (R : ℝ) : ℝ≥0∞ := ∫⁻ z, tailTest L a R z

/-- The corresponding unmarked tail is governed by the first factorial bound. -/
theorem lintegral_law_weightTail_le (κ : Option ℕ) (L : ℝ) (a : ℂ) (R : ℝ) :
    (∫⁻ ξ, weightTail L a R ξ ∂(law κ : Measure Conf)) ≤
      ENNReal.ofReal Real.pi⁻¹ * areaTail L a R :=
  lintegral_law_counting_le κ (measurable_tailTest L a R)

private theorem beta_ae_marksIn (κ : Option ℕ) (a : ℂ) (r : ℝ) :
    ∀ᵐ y ∂(beta κ a r : Measure MarkedThree), y ∈ marksIn 3 (Metric.ball a r) := by
  rw [beta_coe]
  exact ae_restrict_mem (measurableSet_marksIn 3 measurableSet_ball)

private theorem weightTail_Q_eq {L r R : ℝ} {a : ℂ} (hrR : r ≤ R) {y : MarkedThree}
    (hy : y ∈ marksIn 3 (Metric.ball a r)) : weightTail L a R (Q y) = weightTail L a R y.2 := by
  unfold weightTail
  rw [Q_toMeasure, lintegral_add_measure]
  have hz (j : Fin 3) : tailTest L a R (y.1 j) = 0 := by
    apply indicator_of_notMem
    simpa only [mem_compl_iff, not_not] using
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball hrR (hy j)))
  simp [conf, lintegral_finsetSum_measure, lintegral_dirac, hz]

/-- Uniform fourth-factorial tail estimate after reinsertion. -/
theorem lintegral_beta_weightTail_le (κ : Option ℕ) (L : ℝ) (a : ℂ) {r R : ℝ} (hrR : r ≤ R) :
    (∫⁻ y, weightTail L a R (Q y) ∂(beta κ a r : Measure MarkedThree)) ≤
      (ENNReal.ofReal Real.pi⁻¹) ^ 4 * volume (Metric.ball a r) ^ 3 * areaTail L a R := by
  have he : (fun y => weightTail L a R (Q y)) =ᵐ[(beta κ a r : Measure MarkedThree)] fun y => weightTail L a R y.2 := by
    filter_upwards [beta_ae_marksIn κ a r] with y hy
    exact weightTail_Q_eq hrR hy
  rw [lintegral_congr_ae he]
  exact lintegral_beta_remainder_le κ a r (measurable_tailTest L a R)

private theorem areaTail_le_full {L : ℝ} (hL : 0 < L) (a : ℂ) (R : ℝ) :
    areaTail L a R ≤ ENNReal.ofReal (Real.pi * L ^ 2) := by
  rw [← BadFin.lintegral_wa L hL a]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ (Metric.closedBall a R)ᶜ
  · rw [tailTest, indicator_of_mem hz]
  · rw [tailTest, indicator_of_notMem hz]
    exact bot_le

private theorem areaTail_lt_top {L : ℝ} (hL : 0 < L) (a : ℂ) (R : ℝ) :
    areaTail L a R < ⊤ :=
  (areaTail_le_full hL a R).trans_lt ENNReal.ofReal_lt_top

private def cutoff (a : ℂ) (R : ℝ) : C_c(ℂ, ℝ) :=
  (exists_cc_between (isCompact_closedBall a R) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (by linarith : R < R + 1))).choose

private theorem cutoff_spec (a : ℂ) (R : ℝ) :
    EqOn (cutoff a R) 1 (Metric.closedBall a R) ∧
    EqOn (cutoff a R) 0 (Metric.ball a (R + 1))ᶜ ∧
    ∀ z, cutoff a R z ∈ Icc (0 : ℝ) 1 :=
  (exists_cc_between (isCompact_closedBall a R) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (by linarith : R < R + 1))).choose_spec

private theorem continuous_wa_of_pos {L : ℝ} (hL : 0 < L) (a : ℂ) : Continuous (wa L a) := by
  unfold wa
  refine (show Continuous (fun z : ℂ => (1 + ‖z - a‖ / L) ^ 3) by fun_prop).inv₀ fun z => ?_
  positivity

/-- Compactly supported weight obtained using a cutoff on the closed disk. -/
def cutoffWeight (L : ℝ) (hL : 0 < L) (a : ℂ) (R : ℝ) : C_c(ℂ, ℝ) :=
  ⟨⟨fun z => cutoff a R z * wa L a z, (cutoff a R).continuous.mul (continuous_wa_of_pos hL a)⟩,
    (cutoff a R).hasCompactSupport.mul_right⟩

/-- Joint coordinate with the compactly supported approximation. -/
def liftWCut (L : ℝ) (hL : 0 < L) (a : ℂ) (R : ℝ) (y : MarkedThree) : MarkedThree × ℝ :=
  (y, (Q y).stat (cutoffWeight L hL a R))

theorem continuous_liftWCut (L : ℝ) (hL : 0 < L) (a : ℂ) (R : ℝ) :
    Continuous (liftWCut L hL a R) :=
  continuous_id.prodMk ((continuous_stat _).comp continuous_Q)

theorem joint_weight_cutoff_tendsto {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (a : ℂ) (R : ℝ) :
    Tendsto (fun N => (beta (some N) a r).map (liftWCut L hL a R)) atTop
      (𝓝 ((beta none a r).map (liftWCut L hL a R))) :=
  FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ (bounded_mark_tendsto a hr)
    (continuous_liftWCut L hL a R)

private theorem cutoffWeight_nonneg {L : ℝ} (hL : 0 < L) (a : ℂ) (R : ℝ) (z : ℂ) :
    0 ≤ cutoffWeight L hL a R z :=
  mul_nonneg ((cutoff_spec a R).2.2 z).1 (wa_pos L hL a z).le

private theorem cutoff_stat_le_WInf {L : ℝ} (hL : 0 < L) (a : ℂ) (R : ℝ) (ξ : Conf) :
    ENNReal.ofReal (ξ.stat (cutoffWeight L hL a R)) ≤ WInf L a ξ := by
  rw [Conf.stat, ofReal_integral_eq_lintegral_ofReal (ξ.integrable _)
    (ae_of_all _ (cutoffWeight_nonneg hL a R))]
  refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
  exact mul_le_of_le_one_left (wa_pos L hL a z).le ((cutoff_spec a R).2.2 z).2

private theorem WInf_le_cutoff_add_tail {L : ℝ} (hL : 0 < L) (a : ℂ) (R : ℝ) (ξ : Conf) :
    WInf L a ξ ≤ ENNReal.ofReal (ξ.stat (cutoffWeight L hL a R)) + weightTail L a R ξ := by
  rw [Conf.stat, ofReal_integral_eq_lintegral_ofReal (ξ.integrable _)
    (ae_of_all _ (cutoffWeight_nonneg hL a R)), weightTail, ← lintegral_add_left]
  · refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ Metric.closedBall a R
    · have h1 : cutoff a R z = 1 := (cutoff_spec a R).1 hz
      change _ ≤ ENNReal.ofReal (cutoff a R z * wa L a z) + _
      rw [h1, one_mul]
      exact le_self_add
    · rw [tailTest, indicator_of_mem (mem_compl hz)]
      exact le_add_self
  · exact (cutoffWeight L hL a R).continuous.measurable.ennreal_ofReal

private theorem beta_ae_tail_lt_top (κ : Option ℕ) {L r R : ℝ} (hL : 0 < L) (hrR : r ≤ R) (a : ℂ) :
    ∀ᵐ y ∂(beta κ a r : Measure MarkedThree), weightTail L a R (Q y) < ⊤ := by
  apply ae_lt_top ((measurable_weightTail L a R).comp measurable_Q)
  exact ((lintegral_beta_weightTail_le κ L a hrR).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      (ENNReal.pow_lt_top measure_ball_lt_top)) (areaTail_lt_top hL a R))).ne

/-- The real coordinate represents the full weight almost everywhere under the marked laws. -/
theorem beta_ae_WInf_lt_top (κ : Option ℕ) {L : ℝ} (hL : 0 < L) (a : ℂ) (r : ℝ) :
    ∀ᵐ y ∂(beta κ a r : Measure MarkedThree), WInf L a (Q y) < ⊤ := by
  filter_upwards [beta_ae_tail_lt_top κ hL (le_refl r) a] with y hy
  exact (WInf_le_cutoff_add_tail hL a r _).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hy⟩)

private theorem abs_W_sub_cutoff_le {L : ℝ} (hL : 0 < L) (a : ℂ) (R : ℝ) {ξ : Conf}
    (hT : weightTail L a R ξ < ⊤) :
    |W L a ξ - ξ.stat (cutoffWeight L hL a R)| ≤ (weightTail L a R ξ).toReal := by
  have hS : 0 ≤ ξ.stat (cutoffWeight L hL a R) := integral_nonneg (cutoffWeight_nonneg hL a R)
  have hW := (WInf_le_cutoff_add_tail hL a R ξ).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hT⟩)
  have h₁ := ENNReal.toReal_mono hW.ne (cutoff_stat_le_WInf hL a R ξ)
  rw [ENNReal.toReal_ofReal hS] at h₁
  have h₂ := ENNReal.toReal_mono
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hT⟩).ne (WInf_le_cutoff_add_tail hL a R ξ)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hT.ne, ENNReal.toReal_ofReal hS] at h₂
  unfold W
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith

private theorem radial_tail {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) :
    ∫ t in Ioi R, t * ((1 + t / L) ^ 3)⁻¹ =
      L ^ 2 * ((1 + R / L)⁻¹ - (1 / 2) * ((1 + R / L) ^ 2)⁻¹) := by
  let F : ℝ → ℝ := fun t => -L ^ 2 * (1 + t / L)⁻¹ + (L ^ 2 / 2) * ((1 + t / L) ^ 2)⁻¹
  have hderiv (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (t * ((1 + t / L) ^ 3)⁻¹) t := by
    have hn : (1 + t / L) ≠ 0 := by positivity
    have hu : HasDerivAt (fun x : ℝ => 1 + x / L) (1 / L) t := by
      simpa using (hasDerivAt_id t).div_const L |>.const_add 1
    have h1 := (hu.inv hn).const_mul (-L ^ 2)
    have hp : HasDerivAt (fun t : ℝ => (1 + t / L) ^ 2)
        (2 * (1 + t / L) * (1 / L)) t := by
      convert hu.mul hu using 1
      · funext x; simp only [Pi.mul_apply]; ring
      · ring
    have h2 := (hp.inv (pow_ne_zero 2 hn)).const_mul (L ^ 2 / 2)
    convert h1.add h2 using 1
    field_simp
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hu : Tendsto (fun t : ℝ => 1 + t / L) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (Tendsto.atTop_div_const hL tendsto_id)
    have h1 := tendsto_inv_atTop_zero.comp hu
    have h2 := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hu)
    simpa [F] using (h1.const_mul (-L ^ 2)).add (h2.const_mul (L ^ 2 / 2))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hderiv R hR).continuousAt.continuousWithinAt
    (fun t ht => hderiv t (hR.trans ht.le))
    ((BadFin.radial_wa L hL).1.mono_set (fun _ ht => hR.trans_lt ht)) hlim]
  dsimp [F]
  ring

private theorem tailTest_center (L : ℝ) (a : ℂ) (R : ℝ) (z : ℂ) :
    tailTest L a R z = tailTest L 0 R (z + -a) := by
  simp [tailTest, Set.indicator, Metric.mem_closedBall, dist_eq_norm, wa, sub_eq_add_neg]

/-- Exact area integral of the exterior weight. -/
theorem areaTail_eq {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (a : ℂ) :
    areaTail L a R =
      ENNReal.ofReal (Real.pi * L ^ 2 * (2 * (1 + R / L)⁻¹ - ((1 + R / L) ^ 2)⁻¹)) := by
  simp_rw [areaTail, tailTest_center L a R, lintegral_add_right_eq_self]
  let f : ℝ → ℝ := (Ioi R).indicator (fun t => ((1 + t / L) ^ 3)⁻¹)
  have he (z : ℂ) : ((Metric.closedBall (0 : ℂ) R)ᶜ.indicator (wa L 0)) z = f ‖z‖ := by
    simp [f, Set.indicator, Metric.mem_closedBall, dist_eq_norm, wa, not_le]
  have hi : Integrable (fun z : ℂ => f ‖z‖) := by
    simp_rw [← he]
    exact (BadFin.integrable_wa L hL 0).indicator Metric.isClosed_closedBall.measurableSet.compl
  have hnn (z : ℂ) : 0 ≤ f ‖z‖ := by
    rw [← he]
    by_cases hz : z ∈ (Metric.closedBall (0 : ℂ) R)ᶜ
    · rw [indicator_of_mem hz]
      exact (wa_pos L hL _ _).le
    · rw [indicator_of_notMem hz]
  have hf (z : ℂ) : tailTest L 0 R z = ENNReal.ofReal (f ‖z‖) := by
    rw [← he]
    by_cases hz : z ∈ (Metric.closedBall (0 : ℂ) R)ᶜ
    · rw [tailTest, indicator_of_mem hz, indicator_of_mem hz]
    · rw [tailTest, indicator_of_notMem hz, indicator_of_notMem hz, ENNReal.ofReal_zero]
  simp_rw [hf]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn),
    integral_fun_norm_addHaar volume f, Complex.finrank_real_complex]
  have hball : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  rw [hball]
  simp only [Nat.reduceSubDiff, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hg : (fun t => t * f t) = (Ioi R).indicator (fun t => t * ((1 + t / L) ^ 3)⁻¹) := by
    funext t
    by_cases ht : t ∈ Ioi R <;> simp [f, ht]
  have hI : Ioi (0 : ℝ) ∩ Ioi R = Ioi R :=
    inter_eq_right.mpr (fun _ ht => hR.trans_lt ht)
  rw [hg, setIntegral_indicator measurableSet_Ioi, hI, radial_tail hL hR]
  congr 1
  ring

/-- The stated simpler tail constant, uniform in the site centre. -/
theorem areaTail_le {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (a : ℂ) :
    areaTail L a R ≤ ENNReal.ofReal (2 * Real.pi * L ^ 3 / (R + L)) := by
  rw [areaTail_eq hL hR]
  apply ENNReal.ofReal_le_ofReal
  have hRL : 0 < R + L := by positivity
  have hU : 0 < 1 + R / L := by positivity
  have he : (1 + R / L)⁻¹ = L / (R + L) := by
    field_simp
    ring
  rw [he]
  have hn : 0 ≤ ((1 + R / L) ^ 2)⁻¹ := by positivity
  calc
    _ ≤ Real.pi * L ^ 2 * (2 * (L / (R + L))) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hn) (by positivity)
    _ = _ := by ring

/-- Uniform explicit fourth-factorial bound for the omitted full-configuration weight. -/
theorem lintegral_beta_weightTail_le_explicit (κ : Option ℕ) {L r R : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hrR : r ≤ R) (a : ℂ) :
    (∫⁻ y, weightTail L a R (Q y) ∂(beta κ a r : Measure MarkedThree)) ≤
      (ENNReal.ofReal Real.pi⁻¹) ^ 4 * volume (Metric.ball a r) ^ 3 *
        ENNReal.ofReal (2 * Real.pi * L ^ 3 / (R + L)) :=
  (lintegral_beta_weightTail_le κ L a hrR).trans (by
    gcongr
    exact areaTail_le hL (hr.le.trans hrR) a)

private theorem finite_mass_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : FiniteMeasure X) {f : X → Y} (hf : Measurable f) : (μ.map f).mass = μ.mass := by
  simp [FiniteMeasure.mass, FiniteMeasure.coeFn_def, FiniteMeasure.toMeasure_map, Measure.map_apply hf]

private theorem finite_tendsto_of_lipschitz {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Nonempty X] {μs : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}
    (hmass : Tendsto (fun n => (μs n).mass) atTop (𝓝 μ.mass))
    (h : ∀ (F : X →ᵇ ℝ) (C : ℝ≥0), LipschitzWith C F →
      Tendsto (fun n => ∫ x, F x ∂(μs n : Measure X)) atTop (𝓝 (∫ x, F x ∂(μ : Measure X)))) :
    Tendsto μs atTop (𝓝 μ) := by
  by_cases hzero : μ = 0
  · subst μ
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hmass
  apply (FiniteMeasure.tendsto_normalize_iff_tendsto hzero).mp
  refine ⟨?_, hmass⟩
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hb hl
  obtain ⟨C, hC⟩ := hl
  let F : X →ᵇ ℝ := ⟨⟨f, hC.continuous⟩, hb⟩
  have he (ν : FiniteMeasure X) (hn : ν.mass ≠ 0) :
      (∫ x, f x ∂(ν.normalize : Measure X)) = (∫ x, f x ∂(ν : Measure X)) / ν.mass := by
    rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero ν (ν.mass_nonzero_iff.mp hn),
      integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hm0 := μ.mass_nonzero_iff.mpr hzero
  have hmR : (μ.mass : ℝ) ≠ 0 := by exact_mod_cast hm0
  have hmRlim := (NNReal.continuous_coe.tendsto μ.mass).comp hmass
  have ht := (h F C hC).div hmRlim hmR
  change Tendsto (fun n => (∫ x, f x ∂(μs n : Measure X)) / (μs n).mass) atTop
    (𝓝 ((∫ x, f x ∂(μ : Measure X)) / μ.mass)) at ht
  rw [← he μ hm0] at ht
  refine ht.congr' ?_
  filter_upwards [hmass.eventually (isOpen_compl_singleton.mem_nhds hm0)] with n hn
  exact (he (μs n) hn).symm

section Metric

local instance : MetricSpace Conf := TopologicalSpace.metrizableSpaceMetric Conf

private theorem dist_integral_cutoff_le (κ : Option ℕ) {L r R : ℝ} (hL : 0 < L)
    (hr : 0 < r) (hrR : r ≤ R) (a : ℂ) (F : (MarkedThree × ℝ) →ᵇ ℝ)
    (C : ℝ≥0) (hC : LipschitzWith C F) :
    dist (∫ x, F x ∂((beta κ a r).map (liftW L a) : Measure (MarkedThree × ℝ)))
      (∫ x, F x ∂((beta κ a r).map (liftWCut L hL a R) : Measure (MarkedThree × ℝ))) ≤
      (C : ℝ) * ((ENNReal.ofReal Real.pi⁻¹) ^ 4 * volume (Metric.ball a r) ^ 3).toReal *
        (2 * Real.pi * L ^ 3 / (R + L)) := by
  let μ := (beta κ a r : Measure MarkedThree)
  have : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (beta κ a r : Measure MarkedThree))
  let g := liftW L a
  let gR := liftWCut L hL a R
  have hg : Measurable g := measurable_liftW L a
  have hgR : Measurable gR := (continuous_liftWCut L hL a R).measurable
  change dist (∫ x, F x ∂((beta κ a r).map g : Measure (MarkedThree × ℝ)))
    (∫ x, F x ∂((beta κ a r).map gR : Measure (MarkedThree × ℝ))) ≤ _
  simp only [FiniteMeasure.toMeasure_map]
  rw [integral_map hg.aemeasurable F.continuous.aestronglyMeasurable,
    integral_map hgR.aemeasurable F.continuous.aestronglyMeasurable]
  have hFg : Integrable (fun y => F (g y)) μ := (F.integrable (μ := Measure.map g μ)).comp_measurable hg
  have hFgR : Integrable (fun y => F (gR y)) μ := (F.integrable (μ := Measure.map gR μ)).comp_measurable hgR
  let P : ℝ≥0∞ := (ENNReal.ofReal Real.pi⁻¹) ^ 4 * volume (Metric.ball a r) ^ 3
  let E := 2 * Real.pi * L ^ 3 / (R + L)
  have hbound : (∫⁻ y, edist (F (g y)) (F (gR y)) ∂μ) ≤ (C : ℝ≥0∞) * (P * ENNReal.ofReal E) := by
    calc
      _ ≤ ∫⁻ y, (C : ℝ≥0∞) * weightTail L a R (Q y) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [beta_ae_tail_lt_top κ hL hrR a] with y hy
        calc
          _ ≤ (C : ℝ≥0∞) * edist (g y) (gR y) := hC _ _
          _ ≤ _ := by
            gcongr
            rw [edist_dist]
            have hd : dist (g y) (gR y) = |W L a (Q y) - (Q y).stat (cutoffWeight L hL a R)| := by
              simp [g, gR, liftW, liftWCut, Prod.dist_eq, Real.dist_eq, abs_nonneg]
            rw [hd, ← ENNReal.ofReal_toReal hy.ne]
            exact ENNReal.ofReal_le_ofReal (abs_W_sub_cutoff_le hL a R hy)
      _ ≤ _ := by
        have hm : Measurable (fun y : MarkedThree => weightTail L a R (Q y)) :=
          (measurable_weightTail L a R).comp measurable_Q
        rw [lintegral_const_mul _ hm]
        gcongr
        exact lintegral_beta_weightTail_le_explicit κ hL hr hrR a
  have hfin : (C : ℝ≥0∞) * (P * ENNReal.ofReal E) ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
        (ENNReal.pow_lt_top measure_ball_lt_top)) ENNReal.ofReal_lt_top)).ne
  have ht := ENNReal.toReal_mono hfin ((edist_integral_le_lintegral_edist hFg hFgR).trans hbound)
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.toReal_ofReal (by
      dsimp only [E]
      have := hr.le.trans hrR
      positivity)] at ht
  simpa only [P, E, mul_assoc] using ht

private theorem tendsto_cutoff_error (L r : ℝ) (a : ℂ) (C : ℝ≥0) :
    Tendsto (fun n : ℕ =>
      (C : ℝ) * ((ENNReal.ofReal Real.pi⁻¹) ^ 4 * volume (Metric.ball a r) ^ 3).toReal *
        (2 * Real.pi * L ^ 3 / (r + (n : ℝ) + L))) atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => r + (n : ℝ) + L) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have hi := tendsto_inv_atTop_zero.comp hden
  let K := (C : ℝ) * ((ENNReal.ofReal Real.pi⁻¹) ^ 4 * volume (Metric.ball a r) ^ 3).toReal *
    (2 * Real.pi * L ^ 3)
  have ht : Tendsto (fun n : ℕ => K * (r + (n : ℝ) + L)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using hi.const_mul K
  convert ht using 1
  funext n
  dsimp only [K]
  rw [div_eq_mul_inv]
  ring

private theorem joint_weight_tendsto_metric {L r : ℝ} (hL : 1 ≤ L) (hr : 0 < r) (a : ℂ) :
    Tendsto (fun N => (beta (some N) a r).map (liftW L a)) atTop
      (𝓝 ((beta none a r).map (liftW L a))) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have : Nonempty (MarkedThree × ℝ) := ⟨((fun _ => 0, ofTuple (fun i : Fin 0 => i.elim0)), 0)⟩
  apply finite_tendsto_of_lipschitz
  · simp only [finite_mass_map _ (measurable_liftW L a)]
    exact beta_mass_tendsto a hr
  intro F C hC
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (tendsto_cutoff_error L r a C) (ε / 3) hε'
  let R := r + (n : ℝ)
  have hrR : r ≤ R := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    dsimp only [R]
    linarith
  have hsmall : (C : ℝ) *
      ((ENNReal.ofReal Real.pi⁻¹) ^ 4 * volume (Metric.ball a r) ^ 3).toReal *
        (2 * Real.pi * L ^ 3 / (R + L)) < ε / 3 := by
    have h := hn n le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h
    · exact h
    · have := hr.le.trans hrR
      change 0 ≤ (C : ℝ) *
        ((ENNReal.ofReal Real.pi⁻¹) ^ 4 * volume (Metric.ball a r) ^ 3).toReal *
          (2 * Real.pi * L ^ 3 / (R + L))
      positivity
  have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (joint_weight_cutoff_tendsto hL0 hr a R) F
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht (ε / 3) hε'
  refine ⟨N₀, fun N hN => ?_⟩
  let I (κ : Option ℕ) := ∫ x, F x ∂((beta κ a r).map (liftW L a) : Measure (MarkedThree × ℝ))
  let J (κ : Option ℕ) := ∫ x, F x ∂((beta κ a r).map (liftWCut L hL0 a R) : Measure (MarkedThree × ℝ))
  have he (κ : Option ℕ) : dist (I κ) (J κ) < ε / 3 :=
    (dist_integral_cutoff_le κ hL0 hr hrR a F C hC).trans_lt hsmall
  change dist (I (some N)) (I none) < ε
  calc
    _ ≤ dist (I (some N)) (J (some N)) + (dist (J (some N)) (J none) + dist (J none) (I none)) :=
      (dist_triangle (I (some N)) (J (some N)) (I none)).trans
        (add_le_add_right (dist_triangle (J (some N)) (J none) (I none)) _)
    _ < ε / 3 + (ε / 3 + ε / 3) :=
      add_lt_add (he _) (add_lt_add (hN₀ N hN) (by rw [dist_comm]; exact he none))
    _ = _ := by ring

end Metric

/-- Joint weak convergence of marks, remainder, and the real reinserted weight. -/
theorem joint_weight_tendsto {L r : ℝ} (hL : 1 ≤ L) (hr : 0 < r) (a : ℂ) :
    Tendsto (fun N => (beta (some N) a r).map (liftW L a)) atTop
      (𝓝 ((beta none a r).map (liftW L a))) :=
  joint_weight_tendsto_metric hL hr a

end
end GinibreLimit.JointWeight
