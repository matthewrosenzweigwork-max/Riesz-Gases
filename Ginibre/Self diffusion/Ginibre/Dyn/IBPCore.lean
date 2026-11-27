import Ginibre.Dyn.PoleTail
import Ginibre.Dyn.Force2
import Ginibre.Dyn.FiniteIBP
import Ginibre.Static.GaussMem

/-! Static integration by parts for the common translation on the reduced Palm core. -/

namespace Ginibre.Dyn.IBPCore

open MeasureTheory Filter Set Metric Function ComplexConjugate
open Ginibre.Core Ginibre.Core.Dict Ginibre.ConfSpace Ginibre.ConfSpace.Campbell
open Ginibre.Finite GinibrePalm GinibrePalm.PalmCorollary
open Ginibre.Static Ginibre.Static.DS0 Ginibre.Static.GaussSecond
open Ginibre.Dyn.Force Ginibre.Dyn.FiniteIBP Ginibre.Dyn.FiniteOrbit Ginibre.Dyn.PoleTail
open scoped ENNReal Topology ContDiff InnerProductSpace

noncomputable section

private abbrev finitePalm (N : ℕ) : Measure Conf := shiftedProcess 1 N

private theorem tendsto_real_of_approx {u : ℕ → ℝ} {v : ℝ}
    (h : ∀ ε > 0, ∃ (u' : ℕ → ℝ) (v' : ℝ), Tendsto u' atTop (𝓝 v') ∧
      (∀ n, dist (u n) (u' n) ≤ ε) ∧ dist v' v ≤ ε) :
    Tendsto u atTop (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u', v', ht, hu, hv⟩ := h (ε / 4) (by positivity)
  filter_upwards [(Metric.tendsto_nhds.mp ht) (ε / 4) (by positivity)] with n hn
  have h1 := dist_triangle (u n) (u' n) v
  have h2 := dist_triangle (u' n) v' v
  linarith [hu n]

private theorem localTest_real {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    {F : Conf → ℝ} (hF : Measurable F)
    (hLoc : ∀ ξ η : Conf, ξ.toMeasure.restrict B = η.toMeasure.restrict B → F ξ = F η)
    {C : ℝ} (hC : 0 ≤ C) (d : ℕ) (hBound : ∀ ξ, ‖F ξ‖ ≤ C * (1 + (ξ.toMeasure B).toReal) ^ d) :
    Tendsto (fun N => ∫ ξ, F ξ ∂finitePalm N) atTop (𝓝 (∫ ξ, F ξ ∂palmLaw)) := by
  have ht := localTest_tendsto hB hb (Complex.continuous_ofReal.measurable.comp hF)
    (fun ξ η he => congrArg Complex.ofReal (hLoc ξ η he)) hC d
    (fun ξ => by simpa only [Function.comp_apply, Complex.norm_real] using hBound ξ)
  have ht' := Complex.continuous_re.continuousAt.tendsto.comp ht
  simpa only [Function.comp_def, integral_complex_ofReal, Complex.ofReal_re] using ht'

private theorem statistic_local {B : Set ℂ} {f : ℂ → ℂ} (hf : ∀ z ∉ B, f z = 0)
    {ξ η : Conf} (h : ξ.toMeasure.restrict B = η.toMeasure.restrict B) :
    statistic f ξ = statistic f η := by
  unfold statistic
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ξ.toMeasure) hf,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := η.toMeasure) hf, h]

private theorem statistic_norm_le_count {B : Set ℂ} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) {f : ℂ → ℂ} (h0 : ∀ z ∉ B, f z = 0)
    {C : ℝ} (hC : ∀ z ∈ B, ‖f z‖ ≤ C) (η : Conf) :
    ‖statistic f η‖ ≤ C * (η.toMeasure B).toReal := by
  have : IsFiniteMeasure (η.toMeasure.restrict B) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
        obtain ⟨k, hk⟩ := η.count_nat B hB hb
        simp [hk]⟩
  unfold statistic
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  apply (norm_integral_le_of_norm_le_const ((ae_restrict_mem hB).mono hC)).trans_eq
  simp [measureReal_def, Measure.restrict_apply, MeasurableSet.univ]

private theorem orbital_density_le (N : ℕ) (z : ℂ) :
    (∑ j : Fin N, ‖phi (1 + j.val) z‖ ^ 2) ≤ resInt z := by
  have h : HasSum (fun j : ℕ => ‖phi (j + 1) z‖ ^ 2) (resInt z) := by
    simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Kzero_diag,
      resInt, div_eq_mul_inv, mul_comm] using Complex.hasSum_re (hasSum_Kzero_orbitals z z)
  simp_rw [add_comm 1]
  rw [Fin.sum_univ_eq_sum_range (fun j => ‖phi (j + 1) z‖ ^ 2), ← h.tsum_eq]
  exact h.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)

private theorem lintegral_one_bound (μ : Measure Conf)
    (hμ : μ = palmLaw ∨ ∃ N, μ = finitePalm N) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ η, ∫⁻ z, f z ∂η.toMeasure ∂μ) ≤ ∫⁻ z, f z * ENNReal.ofReal (resInt z) := by
  let F (q : Fin 1 → ℂ) := f (q 0)
  have hF : Measurable F := hf.comp (measurable_pi_apply 0)
  have h1 (η : Conf) : (∫⁻ z, f z ∂η.toMeasure) = ∑' i : Fin 1 ↪ Occ η, F (tuple η i) := by
    rw [lintegral_eq_tsum_occ, ← (embOneEquiv η).tsum_eq]
    rfl
  simp_rw [h1]
  have hmp := volume_preserving_funUnique (Fin 1) ℂ
  have hR := hmp.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding
    (fun z => f z * ENNReal.ofReal (resInt z))
  rw [← hR]
  rcases hμ with rfl | ⟨N, rfl⟩
  · rw [lintegral_palmLaw_ordered 1 hF]
    apply le_of_eq
    congr 1
    funext q
    rw [rootedDensity_one]
    rfl
  · rw [lintegral_orbit_ordered 1 N 1 hF]
    apply lintegral_mono
    intro q
    change f (q 0) * orbitDensity 1 N 1 q ≤ f (q 0) * ENNReal.ofReal (resInt (q 0))
    rw [orbitDensity_one_one]
    gcongr
    exact orbital_density_le N (q 0)

private theorem resInt_le_sq (z : ℂ) : resInt z ≤ ‖z‖ ^ 2 / Real.pi := by
  unfold resInt
  apply (div_le_div_iff_of_pos_right Real.pi_pos).2
  linarith [Real.add_one_le_exp (-‖z‖ ^ 2)]

private theorem near_bound (μ : Measure Conf) (hμ : μ = palmLaw ∨ ∃ N, μ = finitePalm N)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Integrable (fun η => ‖poleCutoff r η‖) μ ∧ (∫ η, ‖poleCutoff r η‖ ∂μ) ≤ r := by
  have h := lintegral_one_bound μ hμ (measurable_poleIntegrand r).enorm
  have hpt (z : ℂ) : ‖poleIntegrand r z‖ₑ * ENNReal.ofReal (resInt z) ≤
      (ball (0 : ℂ) 1).indicator (fun _ => ENNReal.ofReal (r / Real.pi)) z := by
    by_cases hz : z ∈ ball (0 : ℂ) r
    · have hz1 := ball_subset_ball hr1 hz
      rw [indicator_of_mem hz1, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [poleIntegrand, indicator_of_mem hz, norm_inv]
      calc
        _ ≤ ‖z‖⁻¹ * (‖z‖ ^ 2 / Real.pi) :=
          mul_le_mul_of_nonneg_left (resInt_le_sq z) (inv_nonneg.mpr (norm_nonneg _))
        _ ≤ r / Real.pi := by
          by_cases h0 : z = 0
          · simp [h0, div_nonneg hr.le Real.pi_pos.le]
          · rw [show ‖z‖⁻¹ * (‖z‖ ^ 2 / Real.pi) = ‖z‖ / Real.pi by
                  field_simp [norm_ne_zero_iff.mpr h0]]
            exact div_le_div_of_nonneg_right (by simpa [mem_ball, dist_zero_right] using le_of_lt (mem_ball.mp hz))
              Real.pi_pos.le
    · simp [poleIntegrand, indicator_of_notMem hz]
  have hmain : (∫⁻ η, ‖poleCutoff r η‖ₑ ∂μ) ≤ ENNReal.ofReal r := by
    calc
      _ ≤ ∫⁻ η : Conf, ∫⁻ z, ‖poleIntegrand r z‖ₑ ∂η.toMeasure ∂μ := by
        apply lintegral_mono
        intro η
        change ‖poleCutoff r η‖ₑ ≤ ∫⁻ z, ‖poleIntegrand r z‖ₑ ∂η.toMeasure
        have hi := integrable_poleIntegrand r η
        rw [← ofReal_integral_norm_eq_lintegral_enorm hi, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
      _ ≤ _ := h
      _ ≤ ∫⁻ z : ℂ, (ball 0 1).indicator (fun _ => ENNReal.ofReal (r / Real.pi)) z :=
        lintegral_mono hpt
      _ = _ := by
        rw [lintegral_indicator measurableSet_ball, setLIntegral_const, volume_ball_one,
          ← ENNReal.ofReal_mul (div_nonneg hr.le Real.pi_pos.le)]
        field_simp
  have hi : Integrable (poleCutoff r) μ :=
    ⟨(measurable_poleCutoff r).aestronglyMeasurable, hmain.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi.norm, ?_⟩
  rw [integral_norm_eq_lintegral_enorm (measurable_poleCutoff r).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hr.le hmain

private def pairingTest (e : ℂ) (g : Conf → ℝ) (f : Conf → ℂ) (η : Conf) : ℝ :=
  inner ℝ e (-conj (f η)) * g η

private theorem pairingTest_norm_le (e : ℂ) {g : Conf → ℝ} {L : ℝ} (hL : ∀ η, |g η| ≤ L)
    (f : Conf → ℂ) (η : Conf) : ‖pairingTest e g f η‖ ≤ (‖e‖ * L) * ‖f η‖ := by
  rw [pairingTest, norm_mul]
  have h := norm_inner_le_norm (𝕜 := ℝ) e (-conj (f η))
  rw [norm_neg, Complex.norm_conj] at h
  rw [mul_right_comm]
  exact mul_le_mul h (by simpa [Real.norm_eq_abs] using hL η) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem integrable_pairing {μ : Measure Conf} (e : ℂ)
    {g : Conf → ℝ} (hg : Measurable g) {L : ℝ} (hL : ∀ η, |g η| ≤ L)
    {f : Conf → ℂ} (hf : Integrable f μ) : Integrable (pairingTest e g f) μ :=
  (hf.norm.const_mul (‖e‖ * L)).mono'
    ((aestronglyMeasurable_const.inner
      (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).neg).mul
      hg.aestronglyMeasurable) (ae_of_all _ (pairingTest_norm_le e hL f))

private theorem pairingTest_sub (e : ℂ) (g : Conf → ℝ) (f f' : Conf → ℂ) (η : Conf) :
    pairingTest e g f η - pairingTest e g f' η = pairingTest e g (f - f') η := by
  simp only [pairingTest, Pi.sub_apply, map_sub, neg_sub, inner_sub_right, inner_neg_right, sub_mul]
  ring

private theorem inner_pole_tendsto (R : ℝ) (hR : 0 < R) (e : ℂ) {g : Conf → ℝ}
    (hg : Measurable g) {A : ℝ} (hA : IsLocal A g) {L : ℝ} (hL : ∀ η, |g η| ≤ L) :
    Tendsto (fun N => ∫ η, pairingTest e g (poleCutoff R) η ∂finitePalm N) atTop
      (𝓝 (∫ η, pairingTest e g (poleCutoff R) η ∂palmLaw)) := by
  apply tendsto_real_of_approx
  intro ε hε
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL (ofTuple (fun _ : Fin 0 => (0 : ℂ))))
  let r := min (min R 1) (ε / (‖e‖ * L + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hsmall : (‖e‖ * L) * r ≤ ε := by
    calc
      _ ≤ (‖e‖ * L + 1) * r := by gcongr; linarith
      _ ≤ (‖e‖ * L + 1) * (ε / (‖e‖ * L + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = _ := by field_simp
  let f (z : ℂ) := poleIntegrand R z - poleIntegrand r z
  let B := ball (0 : ℂ) (max R A)
  have hB : ∀ z ∉ B, f z = 0 := by
    intro z hz
    have hR' : z ∉ ball (0 : ℂ) R := fun h => hz (ball_subset_ball (le_max_left _ _) h)
    have hr' : z ∉ ball (0 : ℂ) r := fun h => hR' (ball_subset_ball hrR h)
    simp [f, poleIntegrand, indicator_of_notMem hR', indicator_of_notMem hr']
  have hf : ∀ z, ‖f z‖ ≤ r⁻¹ := by
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) r
    · have hzR := ball_subset_ball hrR hz
      simp [f, poleIntegrand, indicator_of_mem hz, indicator_of_mem hzR, inv_nonneg.mpr hr.le]
    · by_cases hzR : z ∈ ball (0 : ℂ) R
      · simp only [f, poleIntegrand, indicator_of_notMem hz, indicator_of_mem hzR, sub_zero, norm_inv]
        exact inv_anti₀ hr (by simpa [mem_ball, dist_zero_right, not_lt] using hz)
      · simp [f, poleIntegrand, indicator_of_notMem hz, indicator_of_notMem hzR, inv_nonneg.mpr hr.le]
  have he (η : Conf) : poleCutoff R η - statistic f η = poleCutoff r η := by
    unfold poleCutoff statistic f
    rw [integral_sub (integrable_poleIntegrand R η) (integrable_poleIntegrand r η), sub_sub_cancel]
  let H := pairingTest e g (statistic f)
  have hm : Measurable H :=
    (measurable_const.inner (Complex.continuous_conj.measurable.comp
      (measurable_statistic ((measurable_poleIntegrand R).sub (measurable_poleIntegrand r)))).neg).mul hg
  have hl (ξ η : Conf) (h : ξ.toMeasure.restrict B = η.toMeasure.restrict B) : H ξ = H η := by
    have h' := congrArg (fun μ : Measure ℂ => μ.restrict (ball 0 A)) h
    have hs : ball (0 : ℂ) A ⊆ B := ball_subset_ball (le_max_right _ _)
    rw [Measure.restrict_restrict_of_subset hs, Measure.restrict_restrict_of_subset hs] at h'
    simp only [H, pairingTest, hA _ _ h', statistic_local hB h]
  have hbd (η : Conf) : ‖H η‖ ≤ ((‖e‖ * L) * r⁻¹) * (1 + (η.toMeasure B).toReal) ^ 1 := by
    rw [pow_one, mul_assoc]
    refine (pairingTest_norm_le e hL (statistic f) η).trans ?_
    gcongr
    exact (statistic_norm_le_count measurableSet_ball isBounded_ball hB (fun z _ => hf z) η).trans
      (by gcongr; linarith)
  have herr (μ : Measure Conf) (hμ : μ = palmLaw ∨ ∃ N, μ = finitePalm N)
      (hi : Integrable (poleCutoff R) μ) :
      dist (∫ η, pairingTest e g (poleCutoff R) η ∂μ) (∫ η, H η ∂μ) ≤ ε := by
    have hs := near_bound μ hμ hr hr1
    have hir : Integrable (poleCutoff r) μ :=
      integrable_norm_iff (measurable_poleCutoff r).aestronglyMeasurable |>.mp hs.1
    have hif : Integrable (statistic f) μ := (hi.sub hir).congr
      (ae_of_all _ fun η => by
        change poleCutoff R η - poleCutoff r η = statistic f η
        rw [← he η, sub_sub_cancel])
    rw [Real.dist_eq, ← integral_sub (integrable_pairing e hg hL hi) (integrable_pairing e hg hL hif)]
    simp_rw [pairingTest_sub]
    have hff : poleCutoff R - statistic f = poleCutoff r := funext he
    rw [hff, ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le (hs.1.const_mul _) (ae_of_all _ (pairingTest_norm_le e hL _))).trans
      (by rw [integral_const_mul]; exact (mul_le_mul_of_nonneg_left hs.2 (by positivity)).trans hsmall)
  refine ⟨fun N => ∫ η, H η ∂finitePalm N, ∫ η, H η ∂palmLaw,
    localTest_real measurableSet_ball isBounded_ball hm hl (by positivity) 1 hbd, ?_, ?_⟩
  · intro N
    refine herr _ (Or.inr ⟨N, rfl⟩) ?_
    -- For fixed R, the near bound handles the singularity and the rest is bounded per slot.
    have ht := near_bound (finitePalm N) (Or.inr ⟨N, rfl⟩) hr hr1
    have hrInt : Integrable (poleCutoff r) (finitePalm N) :=
      (integrable_norm_iff (measurable_poleCutoff r).aestronglyMeasurable).mp ht.1
    have hfInt : Integrable (statistic f) (finitePalm N) := by
      refine (integrable_const (r⁻¹ * N)).mono' (measurable_statistic
        ((measurable_poleIntegrand R).sub (measurable_poleIntegrand r))).aestronglyMeasurable ?_
      change ∀ᵐ η ∂(shiftedFiniteLaw 1 N).map ofTuple, _
      exact (ae_map_iff (measurable_ofTuple N).aemeasurable
        (measurableSet_le ((measurable_statistic ((measurable_poleIntegrand R).sub
          (measurable_poleIntegrand r))).norm) measurable_const)).2 <|
        ae_of_all _ fun x => (statistic_norm_le_count measurableSet_ball isBounded_ball hB
        (fun z _ => hf z) (ofTuple x)).trans
        (mul_le_mul_of_nonneg_left (toReal_ofTuple_le x B) (inv_nonneg.mpr hr.le))
    refine (hfInt.add hrInt).congr (ae_of_all _ fun η => ?_)
    change statistic f η + poleCutoff r η = poleCutoff R η
    rw [add_comm]
    exact (sub_eq_iff_eq_add.mp (he η)).symm
  · rw [dist_comm]
    exact herr _ (Or.inl rfl) ((pole_memLp R).integrable (by norm_num))

private theorem integral_finitePalm (N : ℕ) {F : Conf → ℝ} (hF : Measurable F) :
    (∫ η, F η ∂finitePalm N) = ∫ x, F (ofTuple x) ∂shiftedFiniteLaw 1 N :=
  integral_map (measurable_ofTuple N).aemeasurable hF.aestronglyMeasurable

private theorem measurable_pairingTest (e : ℂ) {g : Conf → ℝ} (hg : Measurable g)
    {f : Conf → ℂ} (hf : Measurable f) : Measurable (pairingTest e g f) :=
  (measurable_const.inner (Complex.continuous_conj.measurable.comp hf).neg).mul hg

private theorem ae_avoid_sphere (N : ℕ) (R : ℝ) :
    ∀ᵐ x ∂shiftedFiniteLaw 1 N, ∀ i : Fin N, x i ∉ sphere (0 : ℂ) R := by
  rw [ae_all_iff]
  intro i
  let B := sphere (0 : ℂ) R
  have hB : MeasurableSet B := isClosed_sphere.measurableSet
  let f := B.indicator (1 : ℂ → ℝ≥0∞)
  have hf : Measurable f := measurable_one.indicator hB
  have h := lintegral_coord_le N i hf
  have hz : (∫⁻ z, f z * ENNReal.ofReal (∑ j : Fin N, ‖phi (1 + j.val) z‖ ^ 2)) = 0 := by
    change (∫⁻ z, B.indicator 1 z * _) = 0
    have he : (fun z : ℂ => B.indicator 1 z * ENNReal.ofReal
        (∑ j : Fin N, ‖phi (1 + j.val) z‖ ^ 2)) =
        B.indicator (fun z => ENNReal.ofReal (∑ j : Fin N, ‖phi (1 + j.val) z‖ ^ 2)) := by
      funext z
      by_cases h : z ∈ B <;> simp [h]
    rw [he, lintegral_indicator hB,
      Measure.restrict_eq_zero.mpr (Measure.addHaar_sphere volume 0 R), lintegral_zero_measure]
  rw [hz, nonpos_iff_eq_zero] at h
  have ha := (lintegral_eq_zero_iff (hf.comp (measurable_pi_apply i))).mp h
  filter_upwards [ha] with x hx hmem
  change f (x i) = 0 at hx
  rw [show f (x i) = 1 from indicator_of_mem hmem _] at hx
  exact one_ne_zero hx

private theorem finite_tail_pairing_bound (N : ℕ) {R : ℝ} (hR : 0 < R)
    (e : ℂ) {g : Conf → ℝ} (hg : Measurable g) {L : ℝ} (hL : ∀ η, |g η| ≤ L) :
    dist (∫ η, pairingTest e g (statistic fun z => z⁻¹) η ∂finitePalm N)
      (∫ η, pairingTest e g (poleCutoff R) η ∂finitePalm N) ≤
      (‖e‖ * L) * Real.sqrt (Real.exp (-R ^ 2) + Real.sqrt 2 / R) := by
  let μ := shiftedFiniteLaw 1 N
  let F := statistic (fun z : ℂ => z⁻¹)
  have hF : Measurable F := measurable_statistic measurable_inv
  have hfin : Integrable (fun x => F (ofTuple x)) μ := by
    simp only [F, statistic_ofTuple]
    exact integrable_finsetSum _ fun i _ =>
      (integrable_norm_iff (measurable_inv.comp (measurable_pi_apply i)).aestronglyMeasurable).mp
        (integrable_norm_inv_coord N i)
  have hin : Integrable (fun x => poleCutoff R (ofTuple x)) μ := by
    unfold poleCutoff
    simp_rw [statistic_ofTuple]
    refine integrable_finsetSum _ fun i _ => (integrable_norm_inv_coord N i).mono'
      ((measurable_poleIntegrand R).comp (measurable_pi_apply i)).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      by_cases h : x i ∈ ball (0 : ℂ) R <;> simp [poleIntegrand, h]
  have htail := outerPole_memLp 1 N hR (show 0 < (1 : ℕ) by decide)
  have hb (x : Fin N → ℂ) (hx : ∀ i : Fin N, x i ∉ sphere (0 : ℂ) R) :
      F (ofTuple x) - poleCutoff R (ofTuple x) = outerPole R 1 x := by
    simp only [F, poleCutoff, statistic_ofTuple, outerPole, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hn : ‖x i‖ ≠ R := by simpa [mem_sphere, dist_zero_right] using hx i
    rcases lt_or_gt_of_ne hn with h | h
    · simp [poleIntegrand, outerIntegrand, mem_ball, dist_zero_right, h, not_lt_of_gt h]
    · simp [poleIntegrand, outerIntegrand, mem_ball, dist_zero_right, h, not_lt_of_gt h]
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL (ofTuple (fun _ : Fin 0 => (0 : ℂ))))
  have hI {f : Conf → ℂ} (hf : Measurable f) (hi : Integrable (fun x => f (ofTuple x)) μ) :
      Integrable (fun x => pairingTest e g f (ofTuple x)) μ :=
    integrable_pairing e hg hL ((integrable_map_measure hf.aestronglyMeasurable
      (measurable_ofTuple N).aemeasurable).2 hi) |>.comp_aemeasurable (measurable_ofTuple N).aemeasurable
  rw [integral_finitePalm N (measurable_pairingTest e hg hF),
    integral_finitePalm N (measurable_pairingTest e hg (measurable_poleCutoff R)),
    Real.dist_eq, ← integral_sub (hI hF hfin) (hI (measurable_poleCutoff R) hin)]
  simp_rw [pairingTest_sub]
  rw [← Real.norm_eq_abs]
  have hle := norm_integral_le_of_norm_le ((htail.integrable (by norm_num)).norm.const_mul (‖e‖ * L))
    (f := fun x : Fin N → ℂ => pairingTest e g (F - poleCutoff R) (ofTuple x)) (by
      filter_upwards [ae_avoid_sphere N R] with x hx
      have hl := pairingTest_norm_le e hL (F - poleCutoff R) (ofTuple x)
      simpa only [Pi.sub_apply, hb x hx] using hl)
  refine hle.trans ?_
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hnorm : MemLp (fun x : Fin N → ℂ => ‖outerPole R 1 x‖) 2 μ := htail.norm
  have hnon : 0 ≤ᵐ[μ] (fun x : Fin N → ℂ => ‖outerPole R 1 x‖) :=
    ae_of_all _ (fun _ => norm_nonneg _)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) (Real.holderConjugate_iff.mpr (by norm_num) : (2 : ℝ).HolderConjugate 2)
    hnon (ae_of_all _ fun _ => zero_le_one) (by simpa using hnorm)
    (by simpa using (memLp_const (p := 2) (μ := μ) (1 : ℝ)))
  refine (show (∫ x, ‖outerPole R 1 x‖ ∂μ) ≤ Real.sqrt (∫ x, ‖outerPole R 1 x‖ ^ 2 ∂μ) by
    simpa only [Pi.one_apply, mul_one, Real.rpow_two, ← Real.sqrt_eq_rpow, one_pow,
      integral_const, probReal_univ, one_smul, Real.sqrt_one] using hh).trans ?_
  exact Real.sqrt_le_sqrt (outerPole_secondMoment_one_palm_le N hR)

private theorem memLp_bounded {g : Conf → ℝ} (hg : Measurable g) {L : ℝ}
    (hL : ∀ η, |g η| ≤ L) : MemLp g 2 palmLaw :=
  (memLp_const L).of_le hg.aestronglyMeasurable (ae_of_all _ fun η =>
    (by simpa only [Real.norm_eq_abs] using (hL η).trans (le_abs_self L)))

private theorem memLp_smul_direction {g : Conf → ℝ} (hg : MemLp g 2 palmLaw) (e : ℂ) :
    MemLp (fun η => g η • e) 2 palmLaw :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight e).comp_memLp' hg

private theorem pairing_inner {g : Conf → ℝ} (hg : MemLp g 2 palmLaw) (e : ℂ)
    {f : Conf → ℂ} (hf : MemLp f 2 palmLaw) :
    inner ℝ ((memLp_smul_direction hg e).toLp (fun η => g η • e)) (hf.toLp f) =
      ∫ η, inner ℝ e (f η) * g η ∂palmLaw := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_smul_direction hg e).coeFn_toLp, hf.coeFn_toLp] with η hη hfη
  rw [hη, hfη, real_inner_smul_left, mul_comm]

/-- The finite Palm pole pairing on bounded local tests converges to the closed dE1 force pairing. -/
theorem forcePairing_tendsto (e : ℂ) {g : Conf → ℝ} (hg : Measurable g) {A : ℝ}
    (hA : IsLocal A g) {L : ℝ} (hL : ∀ η, |g η| ≤ L) :
    Tendsto (fun N => ∫ η, inner ℝ e (-conj (statistic (fun z => z⁻¹) η)) * g η ∂(shiftedProcess 1 N : Measure Conf))
      atTop (𝓝 (∫ η, inner ℝ e (Force2.b η) * g η ∂palmLaw)) := by
  let l (r : ℝ) := ∫ η, pairingTest e g (poleCutoff r) η ∂palmLaw
  have hl : Tendsto l atTop (𝓝 (∫ η, inner ℝ e (Force2.b η) * g η ∂palmLaw)) := by
    have hv := memLp_bounded hg hL
    let c := (memLp_smul_direction hv e).toLp (fun η => g η • e)
    have h := (tendsto_const_nhds (x := c)).inner (𝕜 := ℝ) Force2.tendsto_forceCutoffLp
    rw [show inner ℝ c (Force2.b_memLp.toLp Force2.b) =
      ∫ η, inner ℝ e (Force2.b η) * g η ∂palmLaw from pairing_inner hv e Force2.b_memLp] at h
    refine h.congr fun r => ?_
    rw [show inner ℝ c ((forceOfLp_memLp (poleCutoffLp r)).toLp (forceOfLp (poleCutoffLp r))) =
      ∫ η, inner ℝ e (forceOfLp (poleCutoffLp r) η) * g η ∂palmLaw from pairing_inner hv e _]
    apply integral_congr_ae
    filter_upwards [(pole_memLp r).coeFn_toLp] with η hη
    change poleCutoffLp r η = poleCutoff r η at hη
    simp only [pairingTest, forceOfLp, hη]
  have hdecay : Tendsto (fun R : ℝ => (‖e‖ * L) *
      Real.sqrt (Real.exp (-R ^ 2) + Real.sqrt 2 / R)) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_pow_atTop (α := ℝ) (by decide : (2 : ℕ) ≠ 0))
    have hd := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (Real.sqrt 2)
    simpa only [Function.comp_def, div_eq_mul_inv, add_zero, Real.sqrt_zero, mul_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp (he.add hd)).const_mul (‖e‖ * L)
  apply tendsto_real_of_approx
  intro ε hε
  obtain ⟨R, hR, hTail, hInner⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((hdecay.eventually_le_const hε).and ((Metric.tendsto_nhds.mp hl ε hε).mono
      fun _ h => h.le))).exists
  exact ⟨_, l R, inner_pole_tendsto R hR e hg hA hL,
    fun N => (finite_tail_pairing_bound N hR e hg hL).trans hTail, hInner⟩

/-! The core passage uses the same buffered translation germ as CoreSum. -/

open private eventuallyEq_shift_tuple mem_window_of_tuple from Ginibre.Core.CoreSum

private theorem plain_D_of_restrict_tuple {g : Conf → ℝ} {R : ℝ} (hR : IsLocal R g)
    {η : Conf} {n : ℕ} {w : Fin n → ℂ}
    (hw : η.toMeasure.restrict (ball 0 (R + 1)) = conf w) :
    GinInst.kin.D g η = GinInst.kin.D g (ofTuple w) := by
  have h := (eventuallyEq_shift_tuple hR η hw).gradient_eq
  convert h using 1
  · rfl
  · unfold Kinematics.D
    simp only [GinInst.kin, shift_ofTuple]

private theorem plain_D_local {g : Conf → ℝ} {R : ℝ} (hR : IsLocal R g)
    {ξ η : Conf} (he : ξ.toMeasure.restrict (ball 0 (R + 1)) =
      η.toMeasure.restrict (ball 0 (R + 1))) :
    GinInst.kin.D g ξ = GinInst.kin.D g η := by
  obtain ⟨n, w, hw⟩ := exists_tuple_restrict ξ 0 (R + 1)
  exact (plain_D_of_restrict_tuple hR hw).trans (plain_D_of_restrict_tuple hR (he.symm.trans hw)).symm

private theorem measurable_plainDir {g : Conf → ℝ} (hg : g ∈ Csector) (e : ℂ) :
    Measurable fun η => inner ℝ e (GinInst.kin.D g η) := by
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  have hm (a : ℂ) : Measurable (fun η => g (GinInst.kin.shift a η)) :=
    hg.1.comp (measurable_shiftPair.comp (measurable_const.prodMk measurable_id))
  refine measurable_of_tendsto_metrizable
    (f := fun n η => (t n)⁻¹ • (g (GinInst.kin.shift (t n • e) η) -
      g (GinInst.kin.shift 0 η)))
    (fun n => by
      change Measurable (fun η => (t n)⁻¹ * (g (GinInst.kin.shift (t n • e) η) -
        g (GinInst.kin.shift 0 η)))
      exact measurable_const.mul ((hm (t n • e)).sub (hm 0))) (tendsto_pi_nhds.2 fun η => ?_)
  have h := ((hasGradientAt_iff_hasFDerivAt.mp
    (Kinematics.hasGradientAt_D (guard_kin_Csector hg) η)).hasLineDerivAt e).tendsto_slope_zero_right.comp ht
  simpa only [Function.comp_def, zero_add, InnerProductSpace.toDual_apply_apply, real_inner_comm] using h

private theorem plainDir_ae (g : Conf → ℝ) (e : ℂ) :
    (fun η => inner ℝ e (GinInst.kin.D g η)) =ᵐ[palmLaw] fun η => inner ℝ e (kinD.D g η) :=
  (kin_D_ae_eq_kinD_D g).fun_comp (inner ℝ e)

private theorem derivative_tendsto (e : ℂ) {g : Conf → ℝ} (hg : g ∈ Csector)
    {R C : ℝ} (hR : IsLocal R g) (hC : 0 ≤ C) (d : ℕ)
    (hD : ∀ η : Conf, ‖GinInst.kin.D g η‖ ≤ C * (1 + (η.toMeasure (ball 0 (R + 1))).toReal) ^ d) :
    Tendsto (fun N => ∫ η, inner ℝ e (kinD.D g η) ∂finitePalm N) atTop
      (𝓝 (∫ η, inner ℝ e (kinD.D g η) ∂palmLaw)) := by
  have ht := localTest_real measurableSet_ball isBounded_ball (measurable_plainDir hg e)
    (fun ξ η h => congrArg (inner ℝ e) (plain_D_local hR h)) (mul_nonneg (norm_nonneg e) hC) d
    (fun η => by
      rw [mul_assoc]
      exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_left (hD η) (norm_nonneg e)))
  rw [integral_congr_ae (plainDir_ae g e)] at ht
  refine ht.congr fun N => ?_
  rw [integral_finitePalm N (measurable_plainDir hg e),
    integral_finitePalm N (measurable_const.inner (measurable_D_kinD (Csector_subset_Cdist hg)))]
  apply integral_congr_ae
  filter_upwards [ae_injective_shiftedFiniteLaw 1 N] with x hx
  rw [kinD_D_ofTuple g hx]

/-- Core IBP for bounded sector tests with polynomial translation-gradient growth. -/
theorem integral_transDir_eq_force_of_growth (e : ℂ) {g : Conf → ℝ} (hg : g ∈ Csector)
    {R C L : ℝ} (hR : IsLocal R g) (hC : 0 ≤ C) (hL : ∀ η, |g η| ≤ L) (d : ℕ)
    (hD : ∀ η : Conf, ‖GinInst.kin.D g η‖ ≤ C * (1 + (η.toMeasure (ball 0 (R + 1))).toReal) ^ d) :
    (∫ η, inner ℝ e (kinD.D g η) ∂palmLaw) =
      2 * ∫ η, inner ℝ e (Force2.b η) * g η ∂palmLaw := by
  have hGauss := gaussTerm_tendsto e hg.1 hR hL
  have hGauss' : Tendsto
      (fun N => ∫ η, inner ℝ e (statistic id η) * g η ∂finitePalm N) atTop (𝓝 0) := by
    refine hGauss.congr fun N => ?_
    rw [integral_finitePalm N (F := fun η => inner ℝ e (statistic id η) * g η)
      ((measurable_const.inner (measurable_statistic measurable_id)).mul hg.1)]
    simp only [statistic_ofTuple, id, finMass]
  have ht := ((forcePairing_tendsto e hg.1 hR hL).const_mul (2 : ℝ)).add
    (hGauss'.const_mul (2 : ℝ))
  have hd := (derivative_tendsto e hg hR hC d hD).congr
    (fun N => finiteIBP_conf N e hg hL hD)
  simpa only [mul_zero, add_zero] using tendsto_nhds_unique hd ht

open private sum_mem_Csector D_sum compactSupport_gradient continuous_gradient_of_contDiff
  from Ginibre.Static.GaussMem

private theorem count_memL1 (R : ℝ) :
    Integrable (fun η : Conf => (η.toMeasure (ball (0 : ℂ) R)).toReal) palmLaw := by
  have hm := measurable_count (measurableSet_ball : MeasurableSet (ball (0 : ℂ) R))
  apply integrable_toReal_of_lintegral_ne_top hm.aemeasurable
  rw [lintegral_palmLaw_count measurableSet_ball]
  apply ne_of_lt
  refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_).trans_lt
    (show (∫⁻ _ in ball (0 : ℂ) R, ENNReal.ofReal (1 / Real.pi)) < ⊤ by
      rw [lintegral_const, Measure.restrict_apply_univ]; finiteness)
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  linarith [Real.exp_nonneg (-‖z‖ ^ 2)]

private theorem mul_mem_Csector {f g : Conf → ℝ} (hf : f ∈ Csector) (hg : g ∈ Csector) :
    f * g ∈ Csector := by
  obtain ⟨Rf, hRf⟩ := hf.2.1
  obtain ⟨Rg, hRg⟩ := hg.2.1
  refine ⟨hf.1.mul hg.1, ⟨max Rf Rg, ?_⟩, fun n => (hf.2.2 n).mul (hg.2.2 n)⟩
  intro ξ η h
  have hef := congrArg (fun μ : Measure ℂ => μ.restrict (ball 0 Rf)) h
  have heg := congrArg (fun μ : Measure ℂ => μ.restrict (ball 0 Rg)) h
  simp only [Measure.restrict_restrict_of_subset (ball_subset_ball (le_max_left Rf Rg))] at hef
  simp only [Measure.restrict_restrict_of_subset (ball_subset_ball (le_max_right Rf Rg))] at heg
  simp [hRf _ _ hef, hRg _ _ heg]

private theorem plain_D_mul {f g : Conf → ℝ} (hf : f ∈ Csector) (hg : g ∈ Csector) (η : Conf) :
    GinInst.kin.D (f * g) η = g η • GinInst.kin.D f η + f η • GinInst.kin.D g η := by
  unfold Kinematics.D gradient
  change (InnerProductSpace.toDual ℝ ℂ).symm
      (fderiv ℝ ((fun a : ℂ => f (shift a η)) * (fun a : ℂ => g (shift a η))) 0) = _
  have hf' : DifferentiableAt ℝ (fun a : ℂ => f (shift a η)) 0 := (guard_kin_Csector hf).1 η
  have hg' : DifferentiableAt ℝ (fun a : ℂ => g (shift a η)) 0 := (guard_kin_Csector hg).1 η
  rw [fderiv_mul hf' hg',
    map_add, map_smul, map_smul]
  simp [GinInst.kin, shift_zero, add_comm]

private theorem continuous_plainD_chart {g : Conf → ℝ} (hg : g ∈ Csector) (n : ℕ) :
    Continuous fun w : Fin n → ℂ => GinInst.kin.D g (ofTuple w) := by
  let G := fun w : Fin n → ℂ => g (ofTuple w)
  let diag : ℂ →L[ℝ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℂ
  have he (w : Fin n → ℂ) : GinInst.kin.D g (ofTuple w) =
      (InnerProductSpace.toDual ℝ ℂ).symm ((fderiv ℝ G w).comp diag) := by
    have h := ((hg.2.2 n).differentiable (by simp) w).hasFDerivAt
    have hd := (diag.hasFDerivAt (x := (0 : ℂ))).const_add w
    have hh : HasFDerivAt G (fderiv ℝ G w) (w + diag 0) := by simpa using h
    have hc := hh.comp 0 hd
    have hF : (fun a : ℂ => G (w + diag a)) =
        (fun a => g (GinInst.kin.shift a (ofTuple w))) := by
      funext a
      rw [show GinInst.kin.shift a (ofTuple w) = ofTuple (fun i => w i + a) from shift_ofTuple a w]
      change g (ofTuple (w + diag a)) = _
      rfl
    unfold Kinematics.D gradient
    rw [← hF]
    exact congrArg _ hc.fderiv
  simp_rw [he]
  exact (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
    ((((ContinuousLinearMap.compL ℝ ℂ (Fin n → ℂ) ℝ).flip diag).continuous).comp
      ((hg.2.2 n).continuous_fderiv (by simp)))

private theorem bounded_plainD_small_count {g : Conf → ℝ} (hg : g ∈ Csector)
    {R : ℝ} (hl : IsLocal R g) (M : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ η : Conf, (η.toMeasure (ball 0 (R + 1))).toReal ≤ M →
      ‖GinInst.kin.D g η‖ ≤ K := by
  classical
  have hchart (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ w : Fin n → ℂ,
      (∀ j, w j ∈ closedBall 0 (R + 1)) → ‖GinInst.kin.D g (ofTuple w)‖ ≤ C := by
    let Q := Set.univ.pi (fun _ : Fin n => closedBall (0 : ℂ) (R + 1))
    have hQ : IsCompact Q := isCompact_univ_pi fun _ => isCompact_closedBall _ _
    obtain ⟨C, hC⟩ := hQ.bddAbove_image (continuous_plainD_chart hg n).norm.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun w hw =>
      (hC (mem_image_of_mem _ (by simpa [Q] using hw))).trans (le_max_left _ _)⟩
  choose C hC0 hC using hchart
  refine ⟨∑ n ∈ Finset.range (M + 1), C n, Finset.sum_nonneg (fun n _ => hC0 n), ?_⟩
  intro η hη
  obtain ⟨n, w, hw⟩ := exists_tuple_restrict η 0 (R + 1)
  have hn : η.toMeasure (ball 0 (R + 1)) = (n : ℝ≥0∞) := by
    have he := congrArg (fun μ : Measure ℂ => μ univ) hw
    simpa [Measure.restrict_apply MeasurableSet.univ, conf_apply_eq_card w MeasurableSet.univ] using he
  have hnM : n ≤ M := by
    rw [hn, ENNReal.toReal_natCast] at hη
    exact_mod_cast hη
  rw [plain_D_of_restrict_tuple hl hw]
  exact (hC n w (fun j => ball_subset_closedBall (mem_window_of_tuple hw j))).trans
    (Finset.single_le_sum (fun n _ => hC0 n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hnM)))

private def countBump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

private def countClip (m : ℕ) (t : ℝ) : ℝ :=
  countBump (((m : ℝ) + 1)⁻¹ * t)

private theorem contDiff_countClip (m : ℕ) : ContDiff ℝ ∞ (countClip m) :=
  countBump.contDiff.comp (contDiff_const.mul contDiff_id)

private theorem countClip_nonneg (m : ℕ) (t : ℝ) : 0 ≤ countClip m t := countBump.nonneg

private theorem countClip_le_one (m : ℕ) (t : ℝ) : countClip m t ≤ 1 := countBump.le_one

private theorem countClip_zero {m : ℕ} {t : ℝ} (h : (2 : ℝ) * ((m : ℝ) + 1) ≤ t) :
    countClip m t = 0 := by
  apply countBump.zero_of_le_dist
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have ht : 0 ≤ t := (by positivity : 0 ≤ 2 * ((m : ℝ) + 1)).trans h
  change (2 : ℝ) ≤ dist (((m : ℝ) + 1)⁻¹ * t) 0
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hm.le) ht),
    mul_comm, ← div_eq_mul_inv, le_div_iff₀ hm]
  exact h

private theorem deriv_countClip (m : ℕ) (t : ℝ) :
    deriv (countClip m) t = ((m : ℝ) + 1)⁻¹ *
      deriv (countBump : ℝ → ℝ) (((m : ℝ) + 1)⁻¹ * t) := by
  have h := ((countBump.contDiff : ContDiff ℝ ∞ (countBump : ℝ → ℝ)).differentiable
    (by simp) (((m : ℝ) + 1)⁻¹ * t)).hasDerivAt
  have hi := (hasDerivAt_id t).const_mul (((m : ℝ) + 1)⁻¹)
  change deriv ((countBump : ℝ → ℝ) ∘ fun x : ℝ => ((m : ℝ) + 1)⁻¹ * x) t = _
  have he := (h.comp t hi).deriv
  change deriv ((countBump : ℝ → ℝ) ∘ fun x : ℝ => ((m : ℝ) + 1)⁻¹ * x) t = _ at he
  rw [he]
  ring

private theorem bound_deriv_countClip :
    ∃ C ≥ (0 : ℝ), ∀ m t, ‖deriv (countClip m) t‖ ≤ C := by
  have hs : ContDiff ℝ ∞ (countBump : ℝ → ℝ) := countBump.contDiff
  obtain ⟨C, hC⟩ := countBump.hasCompactSupport.deriv.exists_bound_of_continuous
    (hs.continuous_deriv (by simp))
  refine ⟨max C 0, le_max_right _ _, fun m t => ?_⟩
  have hm : 0 < (m : ℝ) + 1 := by positivity
  rw [deriv_countClip, norm_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm.le)]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_ |>.trans ((hC _).trans (le_max_left _ _))
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])

private theorem tendsto_countClip (t : ℝ) :
    Tendsto (fun m => countClip m t) atTop (𝓝 1) ∧
      Tendsto (fun m => deriv (countClip m) t) atTop (𝓝 0) := by
  have hu : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hv : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹ * t) atTop (𝓝 0) := by
    simpa only [zero_mul] using hu.mul_const t
  have hs : ContDiff ℝ ∞ (countBump : ℝ → ℝ) := countBump.contDiff
  have hz : countBump 0 = 1 := countBump.one_of_mem_closedBall (by
    change (0 : ℝ) ∈ closedBall (0 : ℝ) 1
    simp)
  constructor
  · have h := hs.continuous.continuousAt (x := (0 : ℝ)).tendsto.comp hv
    change Tendsto (fun m : ℕ => countBump (((m : ℝ) + 1)⁻¹ * t)) atTop (𝓝 (countBump 0)) at h
    rw [hz] at h
    exact h
  · simp_rw [deriv_countClip]
    simpa only [zero_mul, Function.comp_apply] using hu.mul
      ((hs.continuous_deriv (by simp)).continuousAt.tendsto.comp hv)

private theorem cutoff_stat_ge_count {ψ : ℂ → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (h0 : ∀ z, 0 ≤ ψ z) {R : ℝ} (h1 : ∀ z ∈ ball (0 : ℂ) R, 1 ≤ ψ z) (η : Conf) :
    (η.toMeasure (ball 0 R)).toReal ≤ ∫ z, ψ z ∂η.toMeasure := by
  change η.toMeasure.real (ball 0 R) ≤ _
  rw [← integral_indicator_one measurableSet_ball]
  have hi : Integrable ((ball (0 : ℂ) R).indicator (1 : ℂ → ℝ)) η.toMeasure := by
    apply (integrable_indicator_iff measurableSet_ball).mpr
    obtain ⟨n, hn⟩ := η.count_nat (ball 0 R) measurableSet_ball isBounded_ball
    exact integrableOn_const (by simp [hn])
  apply integral_mono hi (hψ.integrable_of_hasCompactSupport hc)
  intro z
  by_cases hz : z ∈ ball (0 : ℂ) R
  · simpa [indicator_of_mem hz] using h1 z hz
  · simpa [indicator_of_notMem hz] using h0 z

/-- The smooth count cutoff removes the derivative-growth premise for bounded sector tests. -/
theorem integral_transDir_eq_force_of_bounded (e : ℂ) {g : Conf → ℝ} (hg : g ∈ Csector)
    {L : ℝ} (hL : ∀ η, |g η| ≤ L) (hD : Integrable (fun η => ‖kinD.D g η‖) palmLaw) :
    (∫ η, inner ℝ e (kinD.D g η) ∂palmLaw) =
      2 * ∫ η, inner ℝ e (Force2.b η) * g η ∂palmLaw := by
  obtain ⟨R, hR⟩ := hg.2.1
  obtain ⟨ψ, hψ, hψrange, hsupport, hψone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      (s := ball (0 : ℂ) (R + 2)) (t := closedBall 0 (R + 1))
      isOpen_ball isClosed_closedBall (closedBall_subset_ball (by linarith))
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL (ofTuple (fun _ : Fin 0 => (0 : ℂ))))
  have hψ0 (z : ℂ) : 0 ≤ ψ z := (hψrange (mem_range_self z)).1
  have hψc : HasCompactSupport ψ := HasCompactSupport.intro (isCompact_closedBall 0 (R + 2))
    (fun z hz => notMem_support.mp (by rw [hsupport]; exact fun h => hz (ball_subset_closedBall h)))
  let Q (η : Conf) := ∫ z, ψ z ∂η.toMeasure
  have hQ : Q ∈ Csector := sum_mem_Csector hψ hψc
  have hQloc : IsLocal (R + 2) Q := by
    intro ξ η he
    have h0 : ∀ z ∉ ball (0 : ℂ) (R + 2), ψ z = 0 := fun z hz =>
      notMem_support.mp (hsupport ▸ hz)
    unfold Q
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ξ.toMeasure) h0,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := η.toMeasure) h0, he]
  have hQcount (η : Conf) : (η.toMeasure (ball 0 (R + 1))).toReal ≤ Q η :=
    cutoff_stat_ge_count hψ.continuous hψc hψ0
      (fun z hz => ((hψone z).mp (ball_subset_closedBall hz)).ge) η
  let B := ball (0 : ℂ) (R + 2 + 1)
  obtain ⟨K, hK⟩ := (compactSupport_gradient hψc).exists_bound_of_continuous
    (continuous_gradient_of_contDiff hψ)
  have hgradzero (z : ℂ) (hz : z ∉ B) : gradient ψ z = 0 := by
    have hs : tsupport ψ ⊆ closedBall 0 (R + 2) :=
      closure_minimal (hsupport ▸ ball_subset_closedBall) isClosed_closedBall
    unfold gradient
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hz (closedBall_subset_ball (by linarith) (hs h))), map_zero]
  have hDQ (η : Conf) : ‖GinInst.kin.D Q η‖ ≤ |K| * (η.toMeasure B).toReal := by
    rw [D_sum hψ hψc]
    exact statistic_norm_le_count measurableSet_ball isBounded_ball hgradzero
      (fun z _ => (hK z).trans (le_abs_self _)) η
  obtain ⟨C, hC0, hC⟩ := bound_deriv_countClip
  let a (m : ℕ) (η : Conf) := countClip m (Q η)
  let u (m : ℕ) : Conf → ℝ := a m * g
  have hA (m : ℕ) : a m ∈ Csector := comp_mem_Csector (contDiff_countClip m) hQ
  have hU (m : ℕ) : u m ∈ Csector := mul_mem_Csector (hA m) hg
  have hUloc (m : ℕ) : IsLocal (R + 2) (u m) := by
    intro ξ η he
    have h := congrArg (fun μ : Measure ℂ => μ.restrict (ball 0 R)) he
    simp only [Measure.restrict_restrict_of_subset (ball_subset_ball (by linarith : R ≤ R + 2))] at h
    simp [u, a, hQloc _ _ he, hR _ _ h]
  have hUn (m : ℕ) (η : Conf) : |u m η| ≤ L := by
    change |a m η * g η| ≤ L
    rw [abs_mul, abs_of_nonneg (countClip_nonneg m _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (countClip_le_one m _)).trans (hL η)
  have hDformula (m : ℕ) (η : Conf) :
      GinInst.kin.D (u m) η =
        (g η * deriv (countClip m) (Q η)) • GinInst.kin.D Q η + a m η • GinInst.kin.D g η := by
    have hd : GinInst.kin.D (a m) η =
        deriv (countClip m) (Q η) • GinInst.kin.D Q η := by
      have hshift : GinInst.kin.shift 0 η = η := shift_zero η
      have hh : HasDerivAt (countClip m) (deriv (countClip m) (Q η))
          (Q (GinInst.kin.shift 0 η)) := by
        rw [hshift]
        exact ((contDiff_countClip m).differentiable (by simp) _).hasDerivAt
      exact gradient_comp_hasDerivAt ((guard_kin_Csector hQ).1 η) hh
    rw [plain_D_mul (hA m) hg, hd, smul_smul]
  have hD1 (m : ℕ) (η : Conf) :
      ‖(g η * deriv (countClip m) (Q η)) • GinInst.kin.D Q η‖ ≤
        (L * C * |K|) * (η.toMeasure B).toReal := by
    rw [norm_smul, norm_mul, Real.norm_eq_abs, mul_assoc (L * C)]
    exact mul_le_mul (mul_le_mul (hL η) (hC m _) (norm_nonneg _) hL0)
      (hDQ η) (norm_nonneg _) (mul_nonneg hL0 hC0)
  have hIBP (m : ℕ) : (∫ η, inner ℝ e (GinInst.kin.D (u m) η) ∂palmLaw) =
      2 * ∫ η, inner ℝ e (Force2.b η) * u m η ∂palmLaw := by
    obtain ⟨J, hJ0, hJ⟩ := bounded_plainD_small_count hg hR (2 * (m + 1))
    rw [integral_congr_ae (plainDir_ae (u m) e)]
    apply integral_transDir_eq_force_of_growth e (hU m) (hUloc m)
      (C := L * C * |K| + J) (by positivity) (hUn m) 1
    intro η
    have hD2 : ‖a m η • GinInst.kin.D g η‖ ≤ J := by
      by_cases hh : a m η = 0
      · simpa [hh] using hJ0
      · have ht : Q η < (2 : ℝ) * ((m : ℝ) + 1) :=
          lt_of_not_ge (fun h => hh (countClip_zero h))
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (countClip_nonneg m _)]
        apply (mul_le_of_le_one_left (norm_nonneg _) (countClip_le_one m _)).trans
        apply hJ
        push_cast
        exact (hQcount η).trans ht.le
    have h0 := (norm_add_le _ _).trans (add_le_add (hD1 m η) hD2)
    rw [hDformula, pow_one]
    apply h0.trans
    nlinarith [ENNReal.toReal_nonneg (a := η.toMeasure B),
      mul_nonneg hL0 (mul_nonneg hC0 (abs_nonneg K)),
      mul_nonneg hJ0 (ENNReal.toReal_nonneg (a := η.toMeasure B))]
  have hD' : Integrable (fun η => ‖GinInst.kin.D g η‖) palmLaw :=
    hD.congr ((kin_D_ae_eq_kinD_D g).fun_comp norm).symm
  have hconvD : Tendsto (fun m => ∫ η, inner ℝ e (GinInst.kin.D (u m) η) ∂palmLaw)
      atTop (𝓝 (∫ η, inner ℝ e (GinInst.kin.D g η) ∂palmLaw)) := by
    let H := fun η : Conf => ‖e‖ * ((L * C * |K|) * (η.toMeasure B).toReal + ‖GinInst.kin.D g η‖)
    refine tendsto_integral_of_dominated_convergence H
      (fun m => (measurable_plainDir (hU m) e).aestronglyMeasurable)
      ((((count_memL1 (R + 2 + 1)).const_mul _).add hD').const_mul _) ?_ ?_
    · intro m
      filter_upwards [] with η
      apply (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [hDformula]
      apply (norm_add_le _ _).trans (add_le_add (hD1 m η) ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (countClip_nonneg m _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (countClip_le_one m _)
    · filter_upwards [] with η
      simp_rw [hDformula]
      have h1 := ((tendsto_countClip (Q η)).2.const_mul (g η)).smul_const (GinInst.kin.D Q η)
      have h2 := (tendsto_countClip (Q η)).1.smul_const (GinInst.kin.D g η)
      have h3 := (tendsto_const_nhds (x := e)).inner (𝕜 := ℝ) (h1.add h2)
      simpa [a] using h3
  have hconvB : Tendsto (fun m => ∫ η, inner ℝ e (Force2.b η) * u m η ∂palmLaw)
      atTop (𝓝 (∫ η, inner ℝ e (Force2.b η) * g η ∂palmLaw)) := by
    let f := fun η : Conf => inner ℝ e (Force2.b η)
    have hf : Integrable f palmLaw := (Force2.bDir_memLp e).integrable (by norm_num)
    refine tendsto_integral_of_dominated_convergence (fun η => ‖f η‖ * L)
      (fun m => hf.aestronglyMeasurable.mul (hU m).1.aestronglyMeasurable)
      (hf.norm.mul_const L) ?_ ?_
    · intro m
      exact ae_of_all _ fun η => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hUn m η)
          (norm_nonneg _)
    · filter_upwards [] with η
      change Tendsto (fun m => f η * (a m η * g η)) atTop (𝓝 (f η * g η))
      simpa only [one_mul, a] using ((tendsto_countClip (Q η)).1.mul_const (g η)).const_mul (f η)
  have he := tendsto_nhds_unique (hconvD.congr hIBP) (hconvB.const_mul (2 : ℝ))
  rw [← integral_congr_ae (plainDir_ae g e)]
  exact he

/-- Core IBP requires only the value and common derivative in Palm L². -/
theorem integral_transDir_eq_force_kinD (e : ℂ) {g : Conf → ℝ} (hg : g ∈ Csector)
    (hv : MemLp g 2 palmLaw) (hD : MemLp (kinD.D g) 2 palmLaw) :
    (∫ η, inner ℝ e (kinD.D g η) ∂palmLaw) =
      2 * ∫ η, inner ℝ e (Force2.b η) * g η ∂palmLaw := by
  let u (n : ℕ) := tanhClip.clip n g
  have hu (n : ℕ) : u n ∈ Csector := tanhClip_clip_mem_Csector hg n
  have hdu (n : ℕ) (η : Conf) : kinD.D (u n) η = tanhClip.χ' n (g η) • kinD.D g η := by
    rw [D_clip kinD tanhClip (guard_kinD_Cdist (Csector_subset_Cdist hg)), kinD_shift_zero]
  have hDu (n : ℕ) (η : Conf) : ‖kinD.D (u n) η‖ ≤ ‖kinD.D g η‖ := by
    rw [hdu, norm_smul, Real.norm_eq_abs, abs_of_nonneg (tanhClip.deriv_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (tanhClip.deriv_le_one _ _)
  have hdu_meas (n : ℕ) := measurable_D_kinD (Csector_subset_Cdist (hu n))
  have hId (n : ℕ) : (∫ η, inner ℝ e (kinD.D (u n) η) ∂palmLaw) =
      2 * ∫ η, inner ℝ e (Force2.b η) * u n η ∂palmLaw := by
    obtain ⟨L, hL⟩ := tanhClip.bounded n
    exact integral_transDir_eq_force_of_bounded e (hu n) (fun η => hL (g η))
      (((hD.integrable (by norm_num)).norm).mono' (hdu_meas n).norm.aestronglyMeasurable
        (ae_of_all _ fun η => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hDu n η))
  have hl : Tendsto (fun n => ∫ η, inner ℝ e (kinD.D (u n) η) ∂palmLaw)
      atTop (𝓝 (∫ η, inner ℝ e (kinD.D g η) ∂palmLaw)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun η => ‖e‖ * ‖kinD.D g η‖)
      (fun n => (measurable_const.inner (hdu_meas n)).aestronglyMeasurable)
      ((hD.integrable (by norm_num)).norm.const_mul _) ?_ ?_
    · intro n
      exact ae_of_all _ fun η => (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
        (mul_le_mul_of_nonneg_left (hDu n η) (norm_nonneg _))
    · filter_upwards [] with η
      simp_rw [hdu]
      simpa using (tendsto_const_nhds (x := e)).inner (𝕜 := ℝ)
        ((tanhClip.tendsto_deriv (g η)).smul_const (kinD.D g η))
  let f : Conf → ℝ := Force2.bDir e
  have hf : MemLp f 2 palmLaw := Force2.bDir_memLp e
  have hr : Tendsto (fun n => ∫ η, f η * u n η ∂palmLaw)
      atTop (𝓝 (∫ η, f η * g η ∂palmLaw)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun η => ‖f η‖ * ‖g η‖)
      (fun n => hf.aestronglyMeasurable.mul (hu n).1.aestronglyMeasurable)
      (hf.norm.integrable_mul hv.norm) ?_ ?_
    · intro n
      exact ae_of_all _ fun η => by
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        change ‖tanhClip.χ n (g η)‖ ≤ ‖g η‖
        simpa only [Real.norm_eq_abs] using tanhClip.abs_le n (g η)
    · exact ae_of_all _ fun η => (tanhClip.tendsto_val (g η)).const_mul (f η)
  exact tendsto_nhds_unique (hl.congr hId) (hr.const_mul (2 : ℝ))

/-- O4.4 on the sector core, with the original physical kinematics and full finite-energy premises. -/
theorem integral_transDir_eq_force (e : ℂ) {g : Conf → ℝ} (hg : g ∈ Csector)
    (hv : MemLp g 2 palmLaw) (hD : MemLp (GinInst.kin.D g) 2 palmLaw)
    (_hgrad : MemLp (GinInst.kin.grad g) 2 GinInst.νs) :
    (∫ η, inner ℝ e (GinInst.kin.D g η) ∂palmLaw) =
      2 * ∫ η, inner ℝ e (Force2.b η) * g η ∂palmLaw := by
  rw [integral_congr_ae (plainDir_ae g e)]
  exact integral_transDir_eq_force_kinD e hg hv (hD.ae_eq (kin_D_ae_eq_kinD_D g))

private theorem L2_pair_eq_integral (f g : Lp ℝ 2 palmLaw) :
    inner ℝ f g = ∫ η, f η * g η ∂palmLaw := by
  rw [L2.inner_def]
  simp [RCLike.inner_apply, mul_comm]

private theorem L2_translation_eq_integral (e : ℂ) (v : Lp ℂ 2 palmLaw) :
    inner ℝ ((memLp_const (μ := palmLaw) (p := 2) e).toLp (fun _ : Conf => e)) v =
      ∫ η, inner ℝ e (v η) ∂palmLaw := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_const (μ := palmLaw) (p := 2) e).coeFn_toLp] with η hη
  rw [hη]

/-- The IBP identity is continuous on the closure of the sector trial graph. -/
theorem integral_transDir_eq_force_on_relaxedGraph (e : ℂ)
    {x : H3 palmLaw GinInst.νs}
    (hx : x ∈ relaxedGraph palmLaw GinInst.νs (coreGraph palmLaw GinInst.νs kinD Csector)) :
    (∫ η, inner ℝ e (x.2.1 η) ∂palmLaw) =
      2 * ∫ η, inner ℝ e (Force2.b η) * x.1 η ∂palmLaw := by
  let a := (memLp_const (μ := palmLaw) (p := 2) e).toLp (fun _ : Conf => e)
  let b := (Force2.bDir_memLp e).toLp (Force2.bDir e)
  let K : Set (H3 palmLaw GinInst.νs) :=
    {y | inner ℝ a y.2.1 = 2 * inner ℝ b y.1}
  have hK : IsClosed K := isClosed_eq (continuous_const.inner continuous_snd.fst)
    (continuous_const.mul (continuous_const.inner continuous_fst))
  rw [show (∫ η, inner ℝ e (x.2.1 η) ∂palmLaw) = inner ℝ a x.2.1 from
    (L2_translation_eq_integral e x.2.1).symm]
  have hb (v : Lp ℝ 2 palmLaw) :
      inner ℝ b v = ∫ η, inner ℝ e (Force2.b η) * v η ∂palmLaw := by
    rw [L2_pair_eq_integral]
    apply integral_congr_ae
    filter_upwards [(Force2.bDir_memLp e).coeFn_toLp] with η hη
    exact congrArg (fun s => s * v η) hη
  rw [← hb x.1]
  change x ∈ K
  have hsub : coreGraph palmLaw GinInst.νs kinD Csector ⊆ K := by
    rintro y ⟨t, ⟨g, hg, rfl⟩, hv, hD, _⟩
    show inner ℝ a y.2.1 = 2 * inner ℝ b y.1
    rw [L2_translation_eq_integral, hb]
    change (y.1 : Conf → ℝ) =ᵐ[palmLaw] g at hv
    change (y.2.1 : Conf → ℂ) =ᵐ[palmLaw] kinD.D g at hD
    have hD' : (fun η => inner ℝ e (y.2.1 η)) =ᵐ[palmLaw]
        fun η => inner ℝ e (kinD.D g η) := hD.fun_comp _
    have hv' : (fun η => inner ℝ e (Force2.b η) * y.1 η) =ᵐ[palmLaw]
        fun η => inner ℝ e (Force2.b η) * g η := EventuallyEq.rfl.mul hv
    rw [integral_congr_ae hD', integral_congr_ae hv']
    exact integral_transDir_eq_force_kinD e hg ((Lp.memLp y.1).ae_eq hv) ((Lp.memLp y.2.1).ae_eq hD)
  have hgraph := relaxedGraph_eq_closure (graphSpanClosed_of_isLinearClass isLinearClass_kinD_Csector)
    (ν := palmLaw) (νs := GinInst.νs)
  exact closure_minimal hsub hK (hgraph ▸ hx)

/-- The closure in the value and the two derivative coordinates of the relative sector form. -/
abbrev relativeSectorGraph : Submodule ℝ (H3 palmLaw GinInst.νs) :=
  relaxedGraph palmLaw GinInst.νs (coreGraph palmLaw GinInst.νs kinD Csector)

/-- R4, conditional on dD2a (relative closability). The premise says that the closure
has zero derivative data above the zero value, so it is the graph of the closed operator. -/
theorem integral_transDir_eq_force_closedDomain (e : ℂ)
    (dD2a : ∀ x ∈ relativeSectorGraph, x.1 = 0 → x.2 = 0)
    (w : relativeSectorGraph.toLinearPMap.domain) :
    (∫ η, inner ℝ e ((relativeSectorGraph.toLinearPMap w).1 η) ∂palmLaw) =
      2 * ∫ η, inner ℝ e (Force2.b η) * (w : Lp ℝ 2 palmLaw) η ∂palmLaw := by
  have hgraph := relativeSectorGraph.toLinearPMap_graph_eq dD2a
  have hw := relativeSectorGraph.toLinearPMap.mem_graph w
  rw [hgraph] at hw
  exact integral_transDir_eq_force_on_relaxedGraph e hw

end
end Ginibre.Dyn.IBPCore
