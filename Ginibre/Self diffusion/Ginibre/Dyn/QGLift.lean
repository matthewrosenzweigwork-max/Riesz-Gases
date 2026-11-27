import Ginibre.Dyn.SectorLift
import Ginibre.Core.CoreSum
import Ginibre.Limit.Abstract
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The normalized window lift and its weak convergence on the ambient tuple carrier. -/

namespace Ginibre.Dyn.QGLift

open MeasureTheory ProbabilityTheory Filter Set Metric
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite GinibreLimit
open Ginibre.Dyn.SectorLift
open scoped ENNReal Topology CompactlySupported BoundedContinuousFunction

noncomputable section

/-- Permute the interior slots while leaving the exterior unchanged. -/
def slotPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) (y : Conf × (Fin m → ℂ)) :
    Conf × (Fin m → ℂ) := (y.1, y.2 ∘ σ)

theorem continuous_slotPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Continuous (slotPerm σ) :=
  continuous_fst.prodMk (continuous_pi fun i => (continuous_apply (σ i)).comp continuous_snd)

private theorem lintegral_dirac_windowJoint {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ)
    (ξ : Conf) {F : Conf × (Fin m → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂windowJoint (Measure.dirac ξ) B m =
      (m.factorial : ℝ≥0∞)⁻¹ * ∑' ι : Fin m ↪ Occ ξ,
        (windowSet B m).indicator (fun y => F y.swap) (tuple ξ ι, erase ξ ι) := by
  rw [lintegral_windowJoint _ hB m hF, lintegral_dirac]

/-- The normalized restricted Campbell lift of a single configuration, as a kernel. -/
private def windowKernel (B : Set ℂ) (hB : MeasurableSet B) (m : ℕ) :
    Kernel Conf (Conf × (Fin m → ℂ)) :=
  ⟨fun ξ => windowJoint (Measure.dirac ξ) B m, by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp_rw [← lintegral_indicator_one hA, lintegral_dirac_windowJoint hB m _
      (measurable_one.indicator hA)]
    exact measurable_const.mul (measurable_occSum m
      ((measurable_one.indicator hA).comp measurable_swap |>.indicator
        (measurableSet_windowSet hB m)))⟩

private theorem windowKernel_univ_le (B : Set ℂ) (hB : MeasurableSet B) (m : ℕ) (ξ : Conf) :
    windowKernel B hB m ξ univ ≤ 1 := by
  change windowJoint (Measure.dirac ξ) B m univ ≤ 1
  rw [windowJoint_univ _ hB m, Measure.dirac_apply' _ (measurableSet_sectorSet hB m)]
  by_cases h : ξ ∈ sectorSet B m <;> simp [h]

private instance windowKernel_isFinite (B : Set ℂ) (hB : MeasurableSet B) (m : ℕ) :
    IsFiniteKernel (windowKernel B hB m) :=
  ⟨⟨1, ENNReal.one_lt_top, windowKernel_univ_le B hB m⟩⟩

private theorem windowJoint_eq_comp (P : Measure Conf) (B : Set ℂ) (hB : MeasurableSet B)
    (m : ℕ) : windowJoint P B m = (windowKernel B hB m) ∘ₘ P := by
  ext A hA
  have hF := measurable_one.indicator (f := (1 : Conf × (Fin m → ℂ) → ℝ≥0∞)) hA
  rw [← lintegral_indicator_one hA, lintegral_windowJoint P hB m hF,
    Measure.bind_apply hA (windowKernel B hB m).measurable.aemeasurable]
  simp_rw [show ∀ ξ : Conf, windowKernel B hB m ξ A =
      ∫⁻ y, A.indicator (1 : Conf × (Fin m → ℂ) → ℝ≥0∞) y ∂windowJoint (Measure.dirac ξ) B m
    from fun ξ => (lintegral_indicator_one hA).symm, lintegral_dirac_windowJoint hB m _ hF]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (by exact_mod_cast m.factorial_ne_zero))]

open private windowFiberEquiv from Ginibre.Core.CoreSum

private theorem lintegral_windowKernel_tuple {B : Set ℂ} (hB : MeasurableSet B)
    {m : ℕ} {ξ : Conf} {x : Fin m → ℂ} (hx : ξ.toMeasure.restrict B = conf x)
    {F : Conf × (Fin m → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂windowKernel B hB m ξ =
      (m.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin m), F (SectorLift.exterior B hB ξ, x ∘ σ) := by
  classical
  let O : Set (Occ ξ) := {u | u.1 ∈ B}
  let e : Fin m ≃ O := Equiv.ofFiberEquiv (windowFiberEquiv hB hx)
  have he (i : Fin m) : (e i).1.1 = x i :=
    Equiv.ofFiberEquiv_map (windowFiberEquiv hB hx) i
  let V : Set (Fin m ↪ Occ ξ) := {ι | range ι = O}
  have hι (ι : Fin m ↪ Occ ξ) :
      (windowSet B m).indicator (fun y => F y.swap) (tuple ξ ι, erase ξ ι) =
        V.indicator (fun ι => F (SectorLift.exterior B hB ξ, tuple ξ ι)) ι := by
    by_cases h : (tuple ξ ι, erase ξ ι) ∈ windowSet B m
    · have hv : ι ∈ V := (mem_windowSet_iff ξ ι hB).1 h
      rw [indicator_of_mem h, indicator_of_mem hv]
      simp only [Prod.swap_prod_mk, erase_eq_exterior_of_mem_windowSet ξ ι hB h]
    · have hv : ι ∉ V := mt (mem_windowSet_iff ξ ι hB).2 h
      rw [indicator_of_notMem h, indicator_of_notMem hv]
  change ∫⁻ y, F y ∂windowJoint (Measure.dirac ξ) B m = _
  rw [lintegral_dirac_windowJoint hB m ξ hF]
  simp_rw [hι]
  rw [← tsum_subtype]
  congr 1
  let permToRange : Equiv.Perm (Fin m) ≃ V :=
    ((Equiv.refl (Fin m)).equivCongr e).trans (rangeEquiv O).symm
  rw [← permToRange.tsum_eq, tsum_fintype]
  apply Finset.sum_congr rfl
  intro σ _
  have htuple : tuple ξ (permToRange σ).1 = x ∘ σ := by
    funext i
    exact he (σ i)
  rw [htuple]

private theorem windowKernel_tuple {B : Set ℂ} (hB : MeasurableSet B)
    {m : ℕ} {ξ : Conf} {x : Fin m → ℂ} (hx : ξ.toMeasure.restrict B = conf x) :
    windowKernel B hB m ξ = (m.factorial : ℝ≥0∞)⁻¹ •
      ∑ σ : Equiv.Perm (Fin m), Measure.dirac (SectorLift.exterior B hB ξ, x ∘ σ) := by
  ext A hA
  rw [← lintegral_indicator_one hA, lintegral_windowKernel_tuple hB hx
    (measurable_one.indicator hA), Measure.smul_apply, smul_eq_mul]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.dirac_apply' _ hA]

private theorem exterior_of_reinsert {B : Set ℂ} (hB : MeasurableSet B)
    {m : ℕ} {y : Conf × (Fin m → ℂ)} (hy : (∀ i, y.2 i ∈ B) ∧ y.1.toMeasure B = 0) :
    SectorLift.exterior B hB (reinsert y) = y.1 := by
  apply Conf.ext
  change (y.1.toMeasure + conf y.2).restrict Bᶜ = y.1.toMeasure
  have hxin : conf y.2 Bᶜ = 0 := by
    classical
    rw [conf_apply_eq_card _ hB.compl]
    simp [hy.1]
  rw [Measure.restrict_add, Measure.restrict_eq_zero.2 hxin, add_zero]
  exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (by change y.1.toMeasure Bᶜᶜ = 0; rw [compl_compl]; exact hy.2))

private theorem restrict_reinsert {B : Set ℂ} (hB : MeasurableSet B)
    {m : ℕ} {y : Conf × (Fin m → ℂ)} (hy : (∀ i, y.2 i ∈ B) ∧ y.1.toMeasure B = 0) :
    (reinsert y).toMeasure.restrict B = conf y.2 := by
  change (y.1.toMeasure + conf y.2).restrict B = conf y.2
  rw [Measure.restrict_add, Measure.restrict_eq_zero.2 hy.2, zero_add]
  apply Measure.restrict_eq_self_of_ae_mem
  apply mem_ae_iff.2
  change conf y.2 Bᶜ = 0
  classical
  rw [conf_apply_eq_card _ hB.compl]
  simp [hy.1]

/-- A symmetric joint carried by the window is the canonical lift of its reinserted law. -/
theorem windowJoint_of_symmetric {B : Set ℂ} (hB : MeasurableSet B) {m : ℕ}
    (J : Measure (Conf × (Fin m → ℂ))) [IsFiniteMeasure J]
    (hsymm : ∀ σ : Equiv.Perm (Fin m), J.map (slotPerm σ) = J)
    (hJ : ∀ᵐ y ∂J, (∀ i, y.2 i ∈ B) ∧ y.1.toMeasure B = 0) :
    windowJoint (J.map reinsert) B m = J := by
  classical
  ext A hA
  let F : Conf × (Fin m → ℂ) → ℝ≥0∞ := A.indicator 1
  have hF : Measurable F := measurable_one.indicator hA
  rw [windowJoint_eq_comp _ B hB m, Measure.bind_apply hA (windowKernel B hB m).measurable.aemeasurable,
    lintegral_map ((windowKernel B hB m).measurable_coe hA) (measurable_reinsert m)]
  calc
    _ = ∫⁻ y, (m.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin m), F (slotPerm σ y) ∂J := by
      apply lintegral_congr_ae
      filter_upwards [hJ] with y hy
      rw [← lintegral_indicator_one hA, lintegral_windowKernel_tuple hB (restrict_reinsert hB hy)
        hF, exterior_of_reinsert hB hy]
      rfl
    _ = J A := by
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (by exact_mod_cast m.factorial_ne_zero)),
        lintegral_finsetSum _ (f := fun σ y => F (slotPerm σ y))
          (fun σ _ => hF.comp (continuous_slotPerm σ).measurable)]
      have he (σ : Equiv.Perm (Fin m)) : (∫⁻ y, F (slotPerm σ y) ∂J) = J A := by
        rw [← lintegral_map hF (continuous_slotPerm σ).measurable, hsymm, lintegral_indicator_one hA]
      simp_rw [he]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.inv_mul_cancel_left (by exact_mod_cast m.factorial_ne_zero)
        (ENNReal.natCast_ne_top _)

/-- The normalised ordered average of a bounded test over the window occurrences. -/
private def windowAverage {m : ℕ} (B : Set ℂ) (hB : MeasurableSet B)
    (F : (Conf × (Fin m → ℂ)) →ᵇ ℝ) (ξ : Conf) : ℝ :=
  ∫ y, F y ∂windowKernel B hB m ξ

private theorem measurable_windowAverage {m : ℕ} (B : Set ℂ) (hB : MeasurableSet B)
    (F : (Conf × (Fin m → ℂ)) →ᵇ ℝ) : Measurable (windowAverage B hB F) :=
  F.continuous.measurable.stronglyMeasurable.integral_kernel.measurable

private theorem abs_windowAverage_le {m : ℕ} (B : Set ℂ) (hB : MeasurableSet B)
    (F : (Conf × (Fin m → ℂ)) →ᵇ ℝ) (ξ : Conf) : |windowAverage B hB F ξ| ≤ ‖F‖ := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ F.norm_coe_le_norm)).trans ?_
  have hmass : (windowKernel B hB m ξ).real univ ≤ 1 := by
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (windowKernel_univ_le B hB m ξ)
  exact mul_le_of_le_one_right (norm_nonneg _) hmass

private theorem integral_windowJoint_eq_average (P : Measure Conf) [IsFiniteMeasure P]
    {B : Set ℂ} (hB : MeasurableSet B) {m : ℕ} (F : (Conf × (Fin m → ℂ)) →ᵇ ℝ) :
    ∫ y, F y ∂windowJoint P B m = ∫ ξ, windowAverage B hB F ξ ∂P := by
  have : Fact (MeasurableSet B) := ⟨hB⟩
  have hi : Integrable F (windowJoint P B m) :=
    Integrable.of_bound F.continuous.measurable.aestronglyMeasurable ‖F‖ (ae_of_all _ F.norm_coe_le_norm)
  rw [windowJoint_eq_comp _ B hB m, Measure.comp_eq_comp_const_apply] at hi ⊢
  exact Kernel.integral_comp hi

private def symmAverage {m : ℕ} (F : (Conf × (Fin m → ℂ)) →ᵇ ℝ)
    (y : Conf × (Fin m → ℂ)) : ℝ :=
  (m.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin m), F (slotPerm σ y)

private theorem continuous_symmAverage {m : ℕ} (F : (Conf × (Fin m → ℂ)) →ᵇ ℝ) :
    Continuous (symmAverage F) :=
  continuous_const.mul (continuous_finsetSum _ fun σ _ => F.continuous.comp (continuous_slotPerm σ))

private theorem windowAverage_tuple {m : ℕ} {B : Set ℂ} (hB : MeasurableSet B)
    (F : (Conf × (Fin m → ℂ)) →ᵇ ℝ) {ξ : Conf} {x : Fin m → ℂ}
    (hx : ξ.toMeasure.restrict B = conf x) :
    windowAverage B hB F ξ = symmAverage F (SectorLift.exterior B hB ξ, x) := by
  rw [windowAverage, windowKernel_tuple hB hx, integral_smul_measure,
    integral_finsetSum_measure (fun σ _ => integrable_dirac (by simp))]
  simp [ENNReal.toReal_inv, symmAverage, slotPerm, integral_dirac, smul_eq_mul]

private theorem windowAverage_off_sector {m : ℕ} {B : Set ℂ} (hB : MeasurableSet B)
    (F : (Conf × (Fin m → ℂ)) →ᵇ ℝ) {ξ : Conf} (hξ : ξ ∉ sectorSet B m) :
    windowAverage B hB F ξ = 0 := by
  have hz : windowKernel B hB m ξ univ = 0 := by
    change windowJoint (Measure.dirac ξ) B m univ = _
    rw [windowJoint_univ _ hB m, Measure.dirac_apply' _ (measurableSet_sectorSet hB m),
      indicator_of_notMem hξ]
  rw [windowAverage, Measure.measure_univ_eq_zero.mp hz, integral_zero_measure]

private theorem count_of_restrict_eq_tuple {B : Set ℂ}
    {m : ℕ} {ξ : Conf} {x : Fin m → ℂ} (hx : ξ.toMeasure.restrict B = conf x) :
    ξ.toMeasure B = m := by
  have h := congrArg (fun μ : Measure ℂ => μ univ) hx
  simpa [Measure.restrict_apply_univ, conf_apply_eq_card _ MeasurableSet.univ] using h

private theorem conf_restrict_of_mem {m : ℕ} {B : Set ℂ} (hB : MeasurableSet B)
    {x : Fin m → ℂ} (hx : ∀ i, x i ∈ B) : (conf x).restrict B = conf x := by
  apply Measure.restrict_eq_self_of_ae_mem
  apply mem_ae_iff.2
  change conf x Bᶜ = 0
  classical
  rw [conf_apply_eq_card _ hB.compl]
  simp [hx]

private theorem open_eq_closed_of_closed_tuple {m : ℕ} {R : ℝ} {ξ : Conf} {x : Fin m → ℂ}
    (hx : ξ.toMeasure.restrict (closedBall 0 R) = conf x) (hxB : ∀ i, x i ∈ ball (0 : ℂ) R) :
    ξ.toMeasure.restrict (ball 0 R) = ξ.toMeasure.restrict (closedBall 0 R) := by
  conv_lhs => rw [← Measure.restrict_restrict_of_subset ball_subset_closedBall]
  rw [hx, conf_restrict_of_mem measurableSet_ball hxB]

private theorem exterior_stat {B : Set ℂ} (hB : MeasurableSet B) (ξ : Conf)
    (f : C_c(ℂ, ℝ)) :
    (SectorLift.exterior B hB ξ).stat f = ξ.stat f - ∫ z in B, f z ∂ξ.toMeasure := by
  have he : (SectorLift.exterior B hB ξ).toMeasure = ξ.toMeasure.restrict Bᶜ := rfl
  have h := integral_add_measure (f := fun z => f z)
    ((ξ.integrable f).restrict (s := B)) ((ξ.integrable f).restrict (s := Bᶜ))
  rw [Measure.restrict_add_restrict_compl hB] at h
  change (∫ z, f z ∂(SectorLift.exterior B hB ξ).toMeasure) = _
  rw [he]
  exact eq_sub_of_add_eq (by simpa only [Conf.stat, add_comm] using h.symm)

private theorem windowAverage_continuousAt {m : ℕ} {R : ℝ} (hR : R ≠ 0) {ξ : Conf}
    (hξ : ξ.toMeasure (frontier (closedBall (0 : ℂ) R)) = 0)
    (F : (Conf × (Fin m → ℂ)) →ᵇ ℝ) :
    ContinuousAt (windowAverage (ball 0 R) measurableSet_ball F) ξ := by
  classical
  let B := ball (0 : ℂ) R
  let K := closedBall (0 : ℂ) R
  have hB : MeasurableSet B := measurableSet_ball
  let Ext := SectorLift.exterior B hB
  obtain ⟨k, x, hx, hxB, hmatch⟩ := window_matching (tendsto_id (x := 𝓝 ξ)) 0 hR hξ
  have hOpen : IsOpen (univ.pi (fun _ : Fin k => B)) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_ball
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.mp
    (hOpen.mem_nhds (show x ∈ univ.pi (fun _ : Fin k => B) from fun i _ => hxB i))
  have hm (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ η : Conf in 𝓝 ξ, ∃ y : Fin k → ℂ,
        η.toMeasure.restrict B = conf y ∧ η.toMeasure.restrict B = η.toMeasure.restrict K ∧
        dist y x < ε := by
    filter_upwards [hmatch (min ε δ) (lt_min hε hδ)] with η hη
    obtain ⟨y, hy, _, hdist⟩ := hη
    have hyB (i : Fin k) : y i ∈ B :=
      hδB ((dist_pi_lt_iff hδ).2 fun j => (hdist j).trans_le (min_le_right ε δ)) i (mem_univ _)
    have he := open_eq_closed_of_closed_tuple hy hyB
    exact ⟨y, he.trans hy, he, (dist_pi_lt_iff hε).2 fun j =>
      (hdist j).trans_le (min_le_left ε δ)⟩
  have hxEq := open_eq_closed_of_closed_tuple hx hxB
  have hxOpen : ξ.toMeasure.restrict B = conf x := hxEq.trans hx
  have hExt : Tendsto Ext (𝓝 ξ) (𝓝 (Ext ξ)) := by
    rw [tendsto_conf_iff]
    intro f
    have hIn := tendsto_window_integral (tendsto_id (x := 𝓝 ξ)) 0 hR hξ f.continuous
    have he (η : Conf) (hη : η.toMeasure.restrict B = η.toMeasure.restrict K) :
        (Ext η).stat f = η.stat f - ∫ z in K, f z ∂η.toMeasure := by
      rw [exterior_stat, show (∫ z in B, f z ∂η.toMeasure) = ∫ z in K, f z ∂η.toMeasure by rw [hη]]
    rw [he ξ hxEq]
    refine (((continuous_stat f).continuousAt (x := ξ)).sub hIn).congr' ?_
    filter_upwards [hm 1 one_pos] with η hη
    obtain ⟨_, _, hh, _⟩ := hη
    exact (he η hh).symm
  by_cases hk : k = m
  · subst m
    unfold ContinuousAt
    rw [windowAverage_tuple hB F hxOpen]
    intro U hU
    have hpre := (continuous_symmAverage F).continuousAt (x := (Ext ξ, x)) hU
    obtain ⟨S, hS, V, hV, hSV⟩ := mem_nhds_prod_iff.mp hpre
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
    change {η | windowAverage B hB F η ∈ U} ∈ 𝓝 ξ
    filter_upwards [hExt hS, hm ε hε] with η hη hmatchη
    obtain ⟨y, hy, _, hyd⟩ := hmatchη
    rw [windowAverage_tuple hB F hy]
    exact hSV ⟨hη, hεV hyd⟩
  · have hcount := count_of_restrict_eq_tuple hxOpen
    have hn : ξ ∉ sectorSet B m := fun h => hk (by exact_mod_cast (hcount.symm.trans h))
    unfold ContinuousAt
    rw [windowAverage_off_sector hB F hn]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hm 1 one_pos] with η hη
    obtain ⟨_, hy, _, _⟩ := hη
    have hc := count_of_restrict_eq_tuple hy
    exact (windowAverage_off_sector hB F (fun h => hk (by exact_mod_cast (hc.symm.trans h)))).symm

private theorem ae_frontier_closedBall_zero (R : ℝ) :
    ∀ᵐ ξ ∂(ginInf : Measure Conf), ξ.toMeasure (frontier (closedBall (0 : ℂ) R)) = 0 := by
  have hS : volume (frontier (closedBall (0 : ℂ) R)) = 0 :=
    measure_mono_null frontier_closedBall_subset_sphere (Measure.addHaar_sphere volume 0 R)
  have h := lintegral_count_ginInf (B := frontier (closedBall (0 : ℂ) R)) isClosed_frontier.measurableSet
    (isBounded_closedBall.subset (isClosed_closedBall.frontier_subset))
  rw [hS, mul_zero] at h
  exact (lintegral_eq_zero_iff (measurable_count isClosed_frontier.measurableSet)).mp h

/-- The ambient finite-measure version of the canonical lift on the disk sector. -/
def uncutWindowJoint (P : Measure Conf) [IsFiniteMeasure P] (R : ℝ) (m : ℕ) :
    FiniteMeasure (Conf × (Fin m → ℂ)) :=
  ⟨windowJoint (P.restrict (sectorSet (ball 0 R) m)) (ball 0 R) m, inferInstance⟩

private theorem windowJoint_restrict_sector (P : Measure Conf) {B : Set ℂ} (hB : MeasurableSet B)
    (m : ℕ) : windowJoint (P.restrict (sectorSet B m)) B m = windowJoint P B m := by
  ext A hA
  have hF : Measurable ((A.indicator 1) : Conf × (Fin m → ℂ) → ℝ≥0∞) :=
    measurable_one.indicator hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one (μ := windowJoint P B m) hA,
    lintegral_windowJoint _ hB m hF, lintegral_windowJoint _ hB m hF,
    ← lintegral_indicator (measurableSet_sectorSet hB m)]
  congr 1
  apply lintegral_congr
  intro ξ
  by_cases hξ : ξ ∈ sectorSet B m
  · exact indicator_of_mem hξ _
  · rw [indicator_of_notMem hξ]
    symm
    rw [ENNReal.tsum_eq_zero]
    intro ι
    exact indicator_of_notMem (fun h => hξ (toMeasure_eq_of_mem_windowSet ξ ι hB h)) _

/-- The uncut sector lifts of the finite Ginibre laws converge weakly on the ambient product. -/
theorem tendsto_windowJoint_uncut {R : ℝ} (hR : 0 < R) (m : ℕ) :
    Tendsto (fun N => uncutWindowJoint (gin N : Measure Conf) R m) atTop
      (𝓝 (uncutWindowJoint (ginInf : Measure Conf) R m)) := by
  apply FiniteMeasure.tendsto_of_forall_integral_tendsto
  intro F
  change Tendsto (fun N => ∫ y, F y ∂windowJoint
      ((gin N : Measure Conf).restrict (sectorSet (ball 0 R) m)) (ball 0 R) m) atTop
    (𝓝 (∫ y, F y ∂windowJoint
      ((ginInf : Measure Conf).restrict (sectorSet (ball 0 R) m)) (ball 0 R) m))
  simp_rw [windowJoint_restrict_sector _ measurableSet_ball, integral_windowJoint_eq_average _ measurableSet_ball]
  exact GinibreLimit.tendsto_integral_of_ae_continuous_prob unmarked_tendsto
    (measurable_windowAverage _ measurableSet_ball F) (abs_windowAverage_le _ measurableSet_ball F)
    ((ae_frontier_closedBall_zero R).mono fun _ hξ => windowAverage_continuousAt hR.ne' hξ F)

end
end Ginibre.Dyn.QGLift
