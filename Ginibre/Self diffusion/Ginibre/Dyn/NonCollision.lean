import Ginibre.Dyn.ChartEnergyC5
import Ginibre.Dyn.BranchTubes
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! C6 on the fixed Ginibre path law and the frozen dB4 and dB5 endpoints. -/

noncomputable section

namespace Ginibre.Dyn.NonCollision

open Filter Function MeasureTheory ProbabilityTheory Set
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell
open Ginibre.Dyn.AtomBranches (Path «continue?» revPath)
open Ginibre.Dyn.UnmarkedCore (mu)
open Ginibre.Dyn.GinConfKernel (P)
open Ginibre.Dyn.GinForm (ginForm)
open Ginibre.Dyn.ChartEnergy
open scoped Topology ENNReal NNReal ContDiff CompactlySupported

local notation "m" => OccurrenceSemigroup.m
local notation "occKernel" => OccurrenceSemigroup.T
local notation "eqLaw" => OccurrenceSemigroup.equilibrium

section Exhaustion

private def cut (R : ℝ) (z : ℂ) : ℝ := logClose R⁻¹ ((R ^ 3)⁻¹ • z)

private theorem cut_mem_Icc (R : ℝ) (z : ℂ) : cut R z ∈ Icc (0 : ℝ) 1 :=
  logClose_mem_Icc _ _

private theorem cut_one {R : ℝ} (hR : 1 < R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    cut R z = 1 := by
  have hpos : 0 < R := zero_lt_one.trans hR
  change logClose R⁻¹ ((R^3)⁻¹ • z) = 1
  apply logClose_eq_one (inv_pos.2 hpos) (inv_lt_one_of_one_lt₀ hR)
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (R^3)⁻¹)]
  calc
    _ ≤ (R^3)⁻¹ * R := mul_le_mul_of_nonneg_left hz (by positivity)
    _ = _ := by field_simp

/-- Unit plateau on the radius-`R` disk, and already zero at radius `R²`. -/
private theorem cut_zero {R : ℝ} (hR : 1 < R) {z : ℂ} (hz : R^2 ≤ ‖z‖) : cut R z = 0 := by
  have hpos : 0 < R := zero_lt_one.trans hR
  apply logClose_eq_zero (inv_pos.2 hpos) (inv_lt_one_of_one_lt₀ hR)
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (R^3)⁻¹)]
  calc
    R⁻¹ = (R^3)⁻¹ * R^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)

private theorem cut_smooth {R : ℝ} (hR : 1 < R) : ContDiff ℝ ∞ (cut R) :=
  (logClose_smooth (inv_pos.2 (zero_lt_one.trans hR)) (inv_lt_one_of_one_lt₀ hR)).comp
    (contDiff_id.const_smul ((R^3)⁻¹))

private theorem cut_compact {R : ℝ} (hR : 1 < R) : HasCompactSupport (cut R) := by
  apply (isCompact_closedBall (0 : ℂ) (R^2)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  exact hz (cut_zero hR h.le)

/-- Logarithmic exhaustion in the planar variable. Scaling the earlier
close-pair cutoff preserves its Dirichlet integral in dimension two. -/
def logExhaust (R : ℝ) (hR : 1 < R) : UnmarkedDense.Test :=
  ⟨⟨⟨cut R,(cut_smooth hR).continuous⟩,cut_compact hR⟩,cut_smooth hR⟩

theorem logExhaust_mem_Icc (R : ℝ) (hR : 1 < R) (z : ℂ) :
    (logExhaust R hR).1 z ∈ Icc (0 : ℝ) 1 := cut_mem_Icc R z

theorem logExhaust_one {R : ℝ} (hR : 1 < R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    (logExhaust R hR).1 z = 1 := cut_one hR hz

theorem logExhaust_zero {R : ℝ} (hR : 1 < R) {z : ℂ} (hz : R^2 ≤ ‖z‖) :
    (logExhaust R hR).1 z = 0 := cut_zero hR hz

theorem logExhaust_energy_le {R : ℝ} (hR : 1 < R) {C : ℝ}
    (hC : ∀ s, ‖deriv logStep s‖ ≤ C) :
    (∫ z : ℂ, ‖gradient ((logExhaust R hR).1 : ℂ → ℝ) z‖^2) ≤
      2 * Real.pi * C^2 / Real.log R := by
  have hpos : 0 < R := zero_lt_one.trans hR
  let a : ℝ := (R^3)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have he (z : ℂ) : gradient (cut R) z = a • gradient (logClose R⁻¹) (a • z) := by
    unfold gradient
    change (InnerProductSpace.toDual ℝ ℂ).symm
      (fderiv ℝ (fun z : ℂ => logClose R⁻¹ (a • z)) z) = _
    rw [fderiv_comp_smul,map_smul]
  have hscale :
      (∫ z : ℂ, ‖gradient (cut R) z‖^2) =
        ∫ z : ℂ, ‖gradient (logClose R⁻¹) z‖^2 := by
    simp_rw [he,norm_smul,Real.norm_of_nonneg ha.le,mul_pow]
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
      (fun z : ℂ => ‖gradient (logClose R⁻¹) z‖^2) a (hR := ha.le),
      Complex.finrank_real_complex, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),one_mul]
  change (∫ z : ℂ, ‖gradient (cut R) z‖^2) ≤ _
  rw [hscale]
  have hb := integral_sq_gradient_logClose_le (inv_pos.2 hpos) (inv_lt_one_of_one_lt₀ hR) hC
  simpa only [Real.log_inv,neg_neg] using hb

end Exhaustion

section Mass

private def radius (n : ℕ) : ℝ := (n : ℝ) + 2

private theorem one_lt_radius (n : ℕ) : 1 < radius n := by
  dsimp [radius]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem radius_tendsto : Tendsto radius atTop atTop := by
  exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

private def trial (n : ℕ) : UnmarkedDense.Test := logExhaust (radius n) (one_lt_radius n)

private def lifted (n : ℕ) : OccurrenceSemigroup.L2 :=
  (memLp_liftedTest (trial n)).toLp (liftedTest (trial n))

private theorem test_tendsto (z : ℂ) : Tendsto (fun n => (trial n).1 z) atTop (𝓝 1) := by
  have h := (tendsto_atTop.mp radius_tendsto) ‖z‖
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with n hn
  exact (logExhaust_one (one_lt_radius n) hn).symm

private theorem row_integral_tendsto (t : ℝ≥0) (a : OccurrenceSemigroup.State) :
    Tendsto (fun n => ∫ b, liftedTest (trial n) b ∂occKernel t a) atTop
      (𝓝 ((occKernel t a).real univ)) := by
  rw [← show (∫ b : OccurrenceSemigroup.State, (1 : ℝ) ∂occKernel t a) = (occKernel t a).real univ by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => ((trial n).1.continuous.measurable.comp measurable_snd).aestronglyMeasurable)
    (integrable_const 1) (fun n => Eventually.of_forall fun b => ?_)
    (Eventually.of_forall fun b => test_tendsto b.2)
  have h : (trial n).1 b.2 ∈ Icc (0 : ℝ) 1 := logExhaust_mem_Icc (radius n) (one_lt_radius n) b.2
  change ‖(trial n).1 b.2‖ ≤ 1
  rw [Real.norm_of_nonneg h.1]
  exact h.2

private theorem lifted_loss_tendsto (t : ℝ≥0) (ht : 0 < t) :
    Tendsto (fun n => lifted n - OccurrenceSemigroup.operator t (lifted n)) atTop
      (𝓝 (0 : OccurrenceSemigroup.L2)) := by
  obtain ⟨C,_,hC⟩ := exists_logStep_deriv_bound
  have hu : Tendsto (fun n => (t : ℝ) * Real.pi⁻¹ * (2 * Real.pi * C^2 / Real.log (radius n)))
      atTop (𝓝 0) := by
    have hlog := Real.tendsto_log_atTop.comp radius_tendsto
    have hInv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hlog
    have hh := hInv.const_mul ((t : ℝ) * Real.pi⁻¹ * (2 * Real.pi * C^2))
    simp only [mul_zero, comp_def] at hh
    refine hh.congr fun n => ?_
    rw [div_eq_mul_inv]
    ring
  have hsq : Tendsto (fun n => ‖lifted n - OccurrenceSemigroup.operator t (lifted n)‖^2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => sq_nonneg _) fun n => ?_
    have hn := ChartEnergyC5.c5_ginibre (trial n)
      (fun z => (logExhaust_mem_Icc (radius n) (one_lt_radius n) z).1) t ht
    exact hn.trans (mul_le_mul_of_nonneg_left (logExhaust_energy_le (one_lt_radius n) hC)
      (by positivity))
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  apply tendsto_iff_dist_tendsto_zero.2
  simpa only [comp_def,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),Real.sqrt_zero,
    dist_zero_right] using hh

private theorem loss_rep (t : ℝ≥0) (n : ℕ) : ∀ᵐ a ∂m,
    (lifted n - OccurrenceSemigroup.operator t (lifted n)) a =
      liftedTest (trial n) a - ∫ b, liftedTest (trial n) b ∂occKernel t a := by
  have hv : ⇑(lifted n) =ᵐ[m] liftedTest (trial n) := (memLp_liftedTest (trial n)).coeFn_toLp
  have hrow : ∀ᵐ a ∂m, ⇑(lifted n) =ᵐ[occKernel t a] liftedTest (trial n) :=
    Measure.ae_ae_of_ae_comp (κ := occKernel t) (μ := m)
      (ae_mono (OccurrenceSemigroup.subinvariant t) hv)
  filter_upwards [Lp.coeFn_sub (lifted n) (OccurrenceSemigroup.operator t (lifted n)),
    hv,OccurrenceSemigroup.operator_apply t (lifted n),hrow] with a ha hb hv' hrow'
  rw [ha,Pi.sub_apply,hb,hv',integral_congr_ae hrow']

/-- For each elapsed time the concrete killed occurrence row has mass one
at almost every initial occurrence. The initial carrier is the infinite
incidence measure, so use an almost-everywhere subsequence of the C5
L² losses and bounded convergence within each finite row. -/
theorem ae_row_mass_one (t : ℝ≥0) : ∀ᵐ a ∂m, occKernel t a univ = 1 := by
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with hzero | ht
  · subst t
    exact OccurrenceSemigroup.ae_T_zero.mono fun a ha => by simp [ha]
  let F (n : ℕ) := lifted n - OccurrenceSemigroup.operator t (lifted n)
  have hl : Tendsto F atTop (𝓝 (0 : OccurrenceSemigroup.L2)) := lifted_loss_tendsto t ht
  obtain ⟨k,hk,hkae⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  filter_upwards [hkae,ae_all_iff.mpr (loss_rep t),
    (Lp.coeFn_zero (E := ℝ) (p := (2 : ℝ≥0∞)) (μ := m))] with a ha h hzero
  have hlim := ((test_tendsto a.2).sub (row_integral_tendsto t a)).comp hk.tendsto_atTop
  have hlimit : Tendsto (fun n => F (k n) a) atTop (𝓝 (1 - (occKernel t a).real univ)) := by
    apply hlim.congr
    intro n
    exact (h (k n)).symm
  have hmass : (occKernel t a univ).toReal = 1 := by
    have hzero' : (0 : OccurrenceSemigroup.L2) a = 0 := hzero
    rw [hzero'] at ha
    have hh : (0 : ℝ) = 1 - (occKernel t a).real univ := tendsto_nhds_unique ha hlimit
    change 0 = 1 - (occKernel t a univ).toReal at hh
    linarith
  apply (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top ENNReal.one_ne_top
    (OccurrenceSemigroup.mass_le_one t a)) ENNReal.one_ne_top).mp
  simpa only [ENNReal.toReal_one] using hmass

end Mass

section Survival

private def fails (B : Set ℂ) (s t : ℝ≥0) (w : Path) : ℝ≥0∞ :=
  (w s).toMeasure {z | z ∈ B ∧ «continue?» w s t z = none}

private theorem measurable_fails {B : Set ℂ} (hB : MeasurableSet B) (s t : ℝ≥0) :
    Measurable (fails B s t) := by
  let F : Set (Path × ℂ) := {p | p.2 ∈ B ∧ «continue?» p.1 s t p.2 = none}
  have hF : MeasurableSet F :=
    (measurable_snd hB).inter (AtomBranches.measurableSet_continue_none.preimage
      (measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_snd))))
  have hI : Measurable (F.indicator (1 : Path × ℂ → ℝ≥0∞)) := measurable_one.indicator hF
  have hm := hI.lintegral_kernel_prod_right' (κ := confKernel.comap (fun w : Path => w s)
      (ContinuousMap.measurable_eval s))
  convert hm using 1
  funext w
  change (w s).toMeasure {z | z ∈ B ∧ «continue?» w s t z = none} =
    ∫⁻ z, F.indicator 1 (w,z) ∂(w s).toMeasure
  let D := {z | z ∈ B ∧ «continue?» w s t z = none}
  have hD : MeasurableSet D := hF.preimage (measurable_prodMk_left (x := w))
  rw [← lintegral_indicator_one hD]
  rfl

private theorem fails_zero_of_mass_one (t : ℝ≥0)
    (hmass : ∀ᵐ a ∂m, occKernel t a univ = 1)
    (q : ℝ≥0) {B : Set ℂ} (hB : MeasurableSet B) :
    ∀ᵐ w ∂eqLaw, fails B q (q+t) w = 0 := by
  have he := OccurrenceSemigroup.lost_local_mass q t hB
  change _ = ∫⁻ w, fails B q (q+t) w ∂eqLaw at he
  have hz : (∫⁻ a : OccurrenceSemigroup.State,
      B.indicator (fun _ => 1 - occKernel t a univ) a.2 ∂m) = 0 := by
    rw [← lintegral_zero (μ := m)]
    apply lintegral_congr_ae
    filter_upwards [hmass] with a ha
    by_cases h : a.2 ∈ B <;> simp [h,ha]
  exact (lintegral_eq_zero_iff (measurable_fails hB q (q+t))).mp (he.symm.trans hz)

private theorem no_failure_of_count_zero {B : Set ℂ} {w : Path} {s t : ℝ≥0}
    (h : fails B s t w = 0) {z : ℂ} (hzB : z ∈ B) (hz : 0 < (w s).toMeasure {z}) :
    «continue?» w s t z ≠ none := by
  intro he
  have ho := measure_mono (μ := (w s).toMeasure)
    (singleton_subset_iff.2 (show z ∈ {a | a ∈ B ∧ «continue?» w s t a = none} from ⟨hzB,he⟩))
  exact hz.not_ge (ho.trans_eq h)

private def stop (t : ℝ≥0) (w : Path) : Path :=
  ⟨fun q => w (min q t), w.continuous.comp (continuous_id.min continuous_const)⟩

private def extendSeg (t : ℝ≥0) (u : C(Icc (0:ℝ≥0) t,Conf)) : Path :=
  u.comp ⟨fun q => ⟨min q t,bot_le,min_le_right _ _⟩,
    (continuous_id.min continuous_const).subtype_mk _⟩

private theorem measurable_revPath (t : ℝ≥0) : Measurable (revPath t) :=
  ContinuousMap.measurable_iff_eval.mpr fun q => ContinuousMap.measurable_eval (t-q)

/-- Equilibrium reversal, with both extended paths constant after the closed
time interval. This follows directly from the fixed dB3 segment law. -/
private theorem equilibrium_map_revPath (t : ℝ≥0) :
    Measure.map (revPath t) eqLaw = Measure.map (stop t) eqLaw := by
  have hm : Measurable (extendSeg t) := (ContinuousMap.continuous_precomp _).measurable
  have hh := congrArg (Measure.map (extendSeg t)) (GinConfAssociation.P_segment_reversal t)
  rw [Measure.map_map hm (Dirichlet.DiffusionReversal.measurable_revSeg t),
    Measure.map_map hm (Dirichlet.DiffusionReversal.measurable_seg t)] at hh
  have hr : extendSeg t ∘ Dirichlet.DiffusionReversal.revSeg t = revPath t := by
    funext w
    ext q : 1
    change w (t-min q t) = w (t-q)
    congr 1
    rcases le_total q t with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h,tsub_self,tsub_eq_zero_of_le h]
  rwa [hr] at hh

private theorem fails_stop (B : Set ℂ) (t : ℝ≥0) (w : Path) :
    fails B 0 t (stop t w) = fails B 0 t w := by
  have he (q : ℝ≥0) (hq : q ∈ uIcc (0 : ℝ≥0) t) : stop t w q = w q := by
    rw [uIcc_of_le (show 0 ≤ t from bot_le)] at hq
    change w (min q t) = _
    rw [min_eq_left hq.2]
  have hs (z : ℂ) := AtomBranches.continue_congrOn (s:=0) (t:=t) he (z:=z)
  have h0 : stop t w 0 = w 0 := he 0 left_mem_uIcc
  simp only [fails,h0,hs]

private theorem ae_rev_fails_zero {B : Set ℂ} (hB : MeasurableSet B) {t : ℝ≥0}
    (h : ∀ᵐ w ∂eqLaw, fails B 0 t w = 0) :
    ∀ᵐ w ∂eqLaw, fails B 0 t (revPath t w) = 0 := by
  let A : Set Path := {w | fails B 0 t w = 0}
  have hA : MeasurableSet A := measurableSet_eq_fun (measurable_fails hB 0 t) measurable_const
  have hm : Measurable (stop t) :=
    ContinuousMap.measurable_iff_eval.mpr fun q => ContinuousMap.measurable_eval (min q t)
  have hstop : ∀ᵐ w ∂eqLaw, stop t w ∈ A := h.mono fun w hw => by
    change fails B 0 t (stop t w) = 0
    rw [fails_stop,hw]
  change ∀ᵐ w ∂eqLaw, revPath t w ∈ A
  rw [← ae_map_iff (p := fun w => w ∈ A) (measurable_revPath t).aemeasurable hA, equilibrium_map_revPath,
    ae_map_iff (p := fun w => w ∈ A) hm.aemeasurable hA]
  exact hstop


/-- Almost surely every occurrence at a fixed start survives to a fixed
later endpoint, with both times included. -/
theorem ae_forward_closed_survival (q t : ℝ≥0) (hqt : q ≤ t) :
    ∀ᵐ w ∂eqLaw, ∀ z : ℂ, 0 < (w q).toMeasure {z} → «continue?» w q t z ≠ none := by
  have hwin (n : ℕ) : ∀ᵐ w ∂eqLaw, fails (Metric.ball (0 : ℂ) n) q t w = 0 := by
    have h := fails_zero_of_mass_one (t-q) (ae_row_mass_one (t-q)) q
      (B := Metric.ball (0 : ℂ) n) Metric.isOpen_ball.measurableSet
    rwa [add_tsub_cancel_of_le hqt] at h
  filter_upwards [ae_all_iff.mpr hwin] with w hw z hz
  obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
  exact no_failure_of_count_zero (hw n) (by simpa only [Metric.mem_ball,dist_zero_right] using hn) hz

/-- Reversal transports survival on a closed interval back to actual time
zero, including the test of a branch with zero as an excluded endpoint. -/
theorem ae_backward_closed_survival (t : ℝ≥0) :
    ∀ᵐ w ∂eqLaw, ∀ z : ℂ, 0 < (w t).toMeasure {z} → «continue?» w t 0 z ≠ none := by
  have hwin (n : ℕ) : ∀ᵐ w ∂eqLaw, fails (Metric.ball (0 : ℂ) n) 0 t (revPath t w) = 0 := by
    apply ae_rev_fails_zero Metric.isOpen_ball.measurableSet
    simpa only [zero_add] using fails_zero_of_mass_one t (ae_row_mass_one t) 0
      (B := Metric.ball (0 : ℂ) n) Metric.isOpen_ball.measurableSet
  filter_upwards [ae_all_iff.mpr hwin] with w hw z hz
  obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
  have hzB : z ∈ Metric.ball (0 : ℂ) n := by simpa only [Metric.mem_ball,dist_zero_right] using hn
  have hz' : 0 < (revPath t w 0).toMeasure {z} := by simpa [revPath] using hz
  have h := no_failure_of_count_zero (hw n) hzB hz'
  have he := AtomBranches.continue_rev (w := w) (T := t) (s := t) (t := 0) le_rfl zero_le z
  simp only [tsub_self,tsub_zero] at he
  exact fun hnone => h (he.trans hnone)

end Survival

/-- The frozen DB4 event, measurable for the path law. -/
theorem measurableSet_WNE : MeasurableSet AtomBranches.WNE :=
  AtomBranches.measurableSet_WNE

/-- The fixed Ginibre equilibrium law is concentrated on the frozen
non-exploding, non-entering path event. -/
theorem ae_WNE : ∀ᵐ w ∂(mu.bind P), w ∈ AtomBranches.WNE := by
  have hf (q : ℚ≥0) (n : ℕ) : ∀ᵐ w ∂eqLaw,
      (q : ℝ≥0) ≤ n →
        ∀ z : ℂ, 0 < (w (q : ℝ≥0)).toMeasure {z} → «continue?» w q n z ≠ none := by
    by_cases h : (q : ℝ≥0) ≤ n
    · exact (ae_forward_closed_survival q n h).mono fun _ hq _ => hq
    · exact Eventually.of_forall fun _ hn => (h hn).elim
  have hb (q : ℚ≥0) := ae_backward_closed_survival (q : ℝ≥0)
  filter_upwards [NonCollisionCap.ae_allTime_Ssi, ae_all_iff.mpr (fun q => ae_all_iff.mpr (hf q)),
    ae_all_iff.mpr hb] with w hs hw hr
  exact AtomBranches.mem_WNE_iff_rational_survival.mpr
    ⟨hs,fun q z hz => ⟨hr q z hz,fun n hn => hw q n hn z hz⟩⟩

theorem equilibrium_WNE_eq_one : (mu.bind P) AtomBranches.WNE = 1 :=
  (AtomBranches.measure_WNE_eq_one_iff_ae _).2 ae_WNE

/-- The frozen dB4 contract. The canonical simple-infinite carrier is
`Labeling.simpleInfinite`, also used by BR, DC, DI and the dB5 adapter. -/
def node : Prop :=
  ginForm.cap Labeling.simpleInfiniteᶜ = 0 ∧ (mu.bind P) AtomBranches.WNE = 1

/-- dB4 on the fixed dB3 path law. -/
theorem ginInf_nonCollision : node :=
  ⟨NonCollisionCap.cap_compl_Ssi,equilibrium_WNE_eq_one⟩

/-- Input consumed by the independently assembled dB5 result. -/
theorem ginInf_b4Input : IncidenceBranches.B4Input :=
  IncidenceBranches.b4Input_of_frozen_B4 ginInf_nonCollision

/-- dB5 with its dB4 premise discharged on the same fixed path law. -/
theorem ginInf_nonExplosion_faithful : BranchTubes.B5Faithful :=
  BranchTubes.ginInf_nonExplosion_faithful_of_frozen_B4 ginInf_nonCollision

end Ginibre.Dyn.NonCollision
