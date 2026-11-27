import Ginibre.OsadaMatch.HistoricalLift
import Ginibre.Dyn.T6Final

/-! A weak-solution check on the rows of the existing upper-form diffusion,
with the strict tag-centred cutoff in Osada (2025), (1.1) and (1.32). -/

noncomputable section

namespace Ginibre.OsadaMatch

open Filter Function MeasureTheory ProbabilityTheory Set
open Ginibre.ConfSpace (Conf)
open Ginibre.ConfSpace.Campbell (eraseAt Occ eraseAt_add)
open Ginibre.ConfSpace.Labeling (labelAt measurable_labelAt)
open Ginibre.Dirichlet
open Ginibre.Dirichlet.DiffusionUniqueness (ev past)
open Ginibre.Dirichlet.FiltrationTransportGeneric (completeAt)
open Ginibre.Dirichlet.CharacteristicBrownian (coord gaussianProduct)
open Ginibre.Dyn
open Ginibre.Dyn.AtomBranches (WNE)
open Ginibre.Dyn.GinConfKernel (P)
open Ginibre.Dyn.LabelOccupation (labelX labelY equilibrium completedHistory)
open Ginibre.Dyn.RootedSDE (BrownianFamily BLabel)
open Ginibre.Dyn.UnmarkedCore (mu)
open Ginibre.Dyn.VanIdentification (UPath eval0)
open scoped ENNReal NNReal Topology

/-- Half the tag-centred logarithmic derivative cutoff, on a deleted configuration. -/
def van11Cutoff (R : ℝ) (q : ℂ × Conf) : ℂ :=
  (1 / 2 : ℝ) • VarA4.d_r R q

/-- The Borel representative of half the logarithmic derivative in (1.31). -/
def van11Drift (q : ℂ × Conf) : ℂ :=
  (1 / 2 : ℝ) • VarA4.d_b q

theorem measurable_van11Cutoff (R : ℝ) : Measurable (van11Cutoff R) :=
  (VarA4.measurable_d_r R).const_smul (1 / 2 : ℝ)

theorem measurable_van11Drift : Measurable van11Drift :=
  VarA4.measurable_d_b.const_smul (1 / 2 : ℝ)

theorem van11Cutoff_eq_sum (R : ℝ) (x : ℂ) (ζ : Conf) :
    van11Cutoff R (x, ζ) =
      -star (∑' o : Occ ζ, Force.poleIntegrand R (o.1 - x)) := by
  rw [van11Cutoff, VarA4.d_r_eq_laboratory_sum, smul_smul]
  norm_num

private theorem van11VectorTerm (R : ℝ) (x z : ℂ) :
    -star (Force.poleIntegrand R (z - x)) =
      if ‖z - x‖ < R then (x - z) / (‖z - x‖ ^ 2 : ℝ) else 0 := by
  have hmem : z - x ∈ Metric.ball (0 : ℂ) R ↔ ‖z - x‖ < R := mem_ball_zero_iff
  unfold Force.poleIntegrand
  by_cases h : ‖z - x‖ < R
  · rw [indicator_of_mem (hmem.mpr h), ite_eq_left h, Complex.inv_def, Complex.normSq_eq_norm_sq]
    change -starRingEnd ℂ (starRingEnd ℂ (z - x) * ((‖z - x‖ ^ 2)⁻¹ : ℝ)) =
      (x - z) / ↑(‖z - x‖ ^ 2)
    rw [map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.ofReal_inv,
      ← neg_mul, neg_sub, div_eq_mul_inv]
  · rw [indicator_of_notMem (hmem.not.mpr h), ite_eq_right h, star_zero, neg_zero]

/-- The strict relative-ball sum written as a complex vector divided by
the square of its Euclidean length. -/
theorem van11Cutoff_eq_vector_sum (R : ℝ) (x : ℂ) (ζ : Conf) :
    van11Cutoff R (x, ζ) = ∑' o : Occ ζ,
      if ‖o.1 - x‖ < R then (x - o.1) / (‖o.1 - x‖ ^ 2 : ℝ) else 0 := by
  rw [van11Cutoff_eq_sum, tsum_star, ← tsum_neg]
  exact tsum_congr fun o => van11VectorTerm R x o.1

private theorem van11Cutoff_eq_palm (R : ℝ) (q : ℂ × Conf) :
    van11Cutoff R q = VarA4.bCutoff R (GinibrePalm.recentre q).2 := by
  rw [van11Cutoff, VarA4.d_r, smul_smul]
  norm_num

theorem van11Drift_eq_palm (q : ℂ × Conf) :
    van11Drift q = Force2.b (GinibrePalm.recentre q).2 := by
  rw [van11Drift, VarA4.d_b, smul_smul]
  norm_num

private theorem finite_Van11_window {A : Set ℂ} (hA : MeasurableSet A)
    (hb : Bornology.IsBounded A) : IsFiniteMeasure (VarA4.Γwindow A) := by
  constructor
  have hμ := hb.measure_lt_top (μ := (volume : Measure ℂ))
  rw [VarA4.Γwindow_eq_map A hA, Measure.map_apply VarA4.laboratory.measurable MeasurableSet.univ,
    preimage_univ, Measure.smul_apply]
  change ENNReal.ofReal Real.pi⁻¹ *
    (((volume : Measure ℂ).restrict A).prod GinibrePalm.palmLaw) univ < ⊤
  rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := GinibrePalm.palmLaw), mul_one, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ

/-- (1.32), with the factor one half of (1.31), on every bounded tag window. -/
def Van11CutoffLimit : Prop :=
  ∀ (A : Set ℂ), MeasurableSet A → Bornology.IsBounded A →
    ∀ p : ℝ≥0∞, 1 ≤ p → p < 2 →
      MemLp van11Drift p (VarA4.Γwindow A) ∧
      (∀ R : ℝ, MemLp (van11Cutoff R) p (VarA4.Γwindow A)) ∧
      Tendsto (fun R : ℝ => eLpNorm (van11Cutoff R - van11Drift) p (VarA4.Γwindow A))
        atTop (𝓝 0)

theorem ginInf_van11CutoffLimit : Van11CutoffLimit := by
  intro A hA hb p hp hp2
  let M := VarA4.Γwindow A
  let : IsFiniteMeasure M := finite_Van11_window hA hb
  refine ⟨((VarA4.d_b_memLp hA hb).const_smul (1 / 2 : ℝ)).mono_exponent hp2.le,
    fun R => ((VarA4.d_r_memLp R hA hb).const_smul (1 / 2 : ℝ)).mono_exponent hp2.le, ?_⟩
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun R => VarA4.d_r_memLp R hA hb)
    _ (VarA4.d_b_memLp hA hb)).1 (VarA4.tendsto_d_rLp hA hb)
  have h2 : Tendsto (fun R : ℝ => eLpNorm (van11Cutoff R - van11Drift) 2 M)
      atTop (𝓝 0) := by
    have he (R : ℝ) : van11Cutoff R - van11Drift =
        (1 / 2 : ℝ) • (VarA4.d_r R - VarA4.d_b) := by
      change (1 / 2 : ℝ) • VarA4.d_r R - (1 / 2 : ℝ) • VarA4.d_b = _
      rw [smul_sub]
    simp_rw [he, eLpNorm_const_smul]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul ht
      (a := ‖(1 / 2 : ℝ)‖ₑ) (Or.inr (by finiteness))
  let C := M univ ^ (1 / p.toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hC : C ≠ ⊤ := by
    exact ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.mpr (one_div_le_one_div_of_le
        (ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' (hp2.trans ENNReal.ofNat_lt_top).ne)
        (ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2.le))) (measure_ne_top M _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using ENNReal.Tendsto.mul_const h2 (b := C) (Or.inr hC))
    (fun _ => bot_le) (fun R => ?_)
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp2.le (zero_lt_one.trans_le hp)

/-- The actual coordinate of the persistent lift in (1.12). -/
def van11X (a : AdmissibleLabel) (i : ℕ) (t : ℝ≥0) (w : UPath) : ℂ :=
  labelLift a w t i

/-- Laboratory pair with precisely the moving tag removed. -/
def van11Pair (a : AdmissibleLabel) (i : ℕ) (t : ℝ≥0) (w : UPath) : ℂ × Conf :=
  MarkedLaw.atomLab (w t) (van11X a i t w)

theorem van11Pair_remainder (a : AdmissibleLabel) {w : UPath} (hw : w ∈ WNE)
    (ha : w 0 ∈ a.good) (i : ℕ) (t : ℝ≥0) :
    (van11Pair a i t w).2.toMeasure =
      Measure.sum (fun j : {j : ℕ // j ≠ i} => Measure.dirac (van11X a j.1 t w)) := by
  classical
  let d (j : ℕ) := Measure.dirac (van11X a j t w)
  have he : (w t).toMeasure = Measure.sum (fun j : {j : ℕ // j ≠ i} => d j.1) + d i := by
    rw [← labelLift_unlabel a hw ha t]
    change Measure.sum d = _
    rw [← Measure.sum_add_sum_compl ({i} : Set ℕ) d]
    rw [add_comm]
    congr 1
    ext S hS
    rw [Measure.sum_apply _ hS, tsum_eq_single ⟨i, mem_singleton i⟩]
    intro j hj
    exact (hj (Subtype.ext (mem_singleton_iff.mp j.property))).elim
  have hAtom : 1 ≤ (w t).toMeasure {van11X a i t w} := by
    rw [he, Measure.add_apply]
    change 1 ≤ _ + (Measure.dirac (van11X a i t w)) {van11X a i t w}
    simp
  have h := congrArg (fun ν : Measure ℂ => ν - d i)
    ((eraseAt_add (w t) (van11X a i t w) hAtom).symm.trans he)
  change (van11Pair a i t w).2.toMeasure + d i - d i =
    (Measure.sum fun j : {j : ℕ // j ≠ i} => d j.1) + d i - d i at h
  simpa only [Measure.add_sub_cancel] using h

/-- The finite sum in (1.1), indexed by the other persistent labels. -/
theorem van11Cutoff_eq_label_sum (a : AdmissibleLabel) {w : UPath} (hw : w ∈ WNE)
    (ha : w 0 ∈ a.good) (R : ℝ) (i : ℕ) (t : ℝ≥0) :
    van11Cutoff R (van11Pair a i t w) = ∑' j : {j : ℕ // j ≠ i},
      if ‖van11X a j.1 t w - van11X a i t w‖ < R then
        (van11X a i t w - van11X a j.1 t w) /
          (‖van11X a j.1 t w - van11X a i t w‖ ^ 2 : ℝ) else 0 := by
  let x := van11X a i t w
  let ζ := (van11Pair a i t w).2
  let f (z : ℂ) := Force.poleIntegrand R (z - x)
  have hf : Measurable f := (Force.measurable_poleIntegrand R).comp (measurable_sub_const x)
  have hi : Integrable f ζ.toMeasure := by
    have h := Force.integrable_poleIntegrand R (GinibrePalm.shift (-x) ζ)
    rw [GinibrePalm.shift_toMeasure] at h
    simpa only [f, Function.comp_def, sub_eq_add_neg] using
      (integrable_map_measure (Force.measurable_poleIntegrand R).aestronglyMeasurable
        (measurable_add_const (-x)).aemeasurable).1 h
  have hsum := van11Pair_remainder a hw ha i t
  change ζ.toMeasure = _ at hsum
  change van11Cutoff R (x, ζ) = _
  rw [van11Cutoff, VarA4.d_r_eq_laboratory_integral, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  change -star (∫ z, f z ∂ζ.toMeasure) = _
  rw [hsum] at hi ⊢
  rw [integral_sum_measure hi]
  simp only [integral_dirac' _ _ hf.stronglyMeasurable, tsum_star, ← tsum_neg]
  exact tsum_congr fun j => van11VectorTerm R x (van11X a j.1 t w)

private theorem van11X_eq_index (a : AdmissibleLabel) (i : ℕ) (ξ : Conf)
    {w : UPath} (hw : w ∈ WNE) (h0 : w 0 = ξ) (t : ℝ≥0) :
    van11X a i t w = labelX (labelIndex a pinnedLabel i ξ) t w := by
  simp only [van11X, labelLift, labelX, PathLift.extend_coe _ ⟨w, hw⟩, reindexedLift_eval, h0]

private theorem van11Drift_eq_index (a : AdmissibleLabel) (i : ℕ) (ξ : Conf)
    {w : UPath} (hw : w ∈ WNE) (h0 : w 0 = ξ) (t : ℝ≥0) :
    van11Drift (van11Pair a i t w) = Force2.b (labelY (labelIndex a pinnedLabel i ξ) t w) := by
  rw [van11Drift_eq_palm]
  change Force2.b (GinibrePalm.recentre (MarkedLaw.atomLab (w t) (van11X a i t w))).2 = _
  rw [van11X_eq_index a i ξ hw h0]
  rfl

section ExpectedDrift

open private rootOfLabel measurable_rootOfLabel rootOfLabel_eval from Ginibre.Dyn.RootedSDE
open Ginibre.Dyn.CoupledCoordinates (tagMeasure)

private def initialTagWindow (A : Set ℂ) (i : ℕ) : Set UPath :=
  (labelAt i ∘ ev 0) ⁻¹' A

private theorem measurableSet_initialTagWindow {A : Set ℂ} (hA : MeasurableSet A) (i : ℕ) :
    MeasurableSet (initialTagWindow A i) :=
  ((measurable_labelAt i).comp (ContinuousMap.measurable_eval 0)) hA

set_option maxHeartbeats 1200000 in
/-- The counted D4 measure dominates each pinned initial-label contribution. -/
private theorem map_initialTagWindow_le (i : ℕ) {r : ℝ} (hr : 0 < r) :
    (equilibrium.restrict (initialTagWindow (Metric.ball 0 r) i)).map (rootOfLabel i) ≤
      tagMeasure (Metric.ball 0 r) • RootLaw.rootLaw := by
  classical
  let A := Metric.ball (0 : ℂ) r
  have hA : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have hmass : tagMeasure A = ENNReal.ofReal (r ^ 2) := RootLaw.tagMeasure_ball _ hr.le
  have h0 : tagMeasure A ≠ 0 := by rw [hmass]; positivity
  have hfin : tagMeasure A ≠ ⊤ := hmass ▸ ENNReal.ofReal_ne_top
  obtain ⟨hroot, hcount⟩ := RootedEndpoints.ginInf_rootLaw.2.1 0 r hr
  apply Measure.le_iff.mpr
  intro D hD
  let f : RootedSDE.JointPath → ℝ≥0∞ := D.indicator 1
  have hf : Measurable f := measurable_const.indicator hD
  let H (ξ : Conf) (x : ℂ) := ∫⁻ w, f (RootLaw.physicalPath x ξ w) ∂(P ξ)
  have hH (ξ : Conf) : Measurable (H ξ) := by
    have hm : Measurable (fun p : ℂ × UPath => f (RootLaw.physicalPath p.1 ξ p.2)) :=
      hf.comp (RootLaw.measurable_physicalPath.comp
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
    simpa only [Kernel.const_apply] using
      hm.lintegral_kernel_prod_right' (κ := Kernel.const ℂ (P ξ))
  let K (j : ℕ) (ξ : Conf) := ∫⁻ w, (initialTagWindow A j).indicator (f ∘ rootOfLabel j) w ∂(P ξ)
  have hK (j : ℕ) : Measurable ((initialTagWindow A j).indicator (f ∘ rootOfLabel j)) :=
    (hf.comp (measurable_rootOfLabel j)).indicator (measurableSet_initialTagWindow hA j)
  have hcount' := hcount f hf
  change (∫⁻ v, D.indicator 1 v ∂(RootLaw.countedWindow A)) =
    (tagMeasure A)⁻¹ * ∫⁻ ξ : Conf, ∫⁻ x in A, H ξ x ∂ξ.toMeasure ∂mu at hcount'
  rw [lintegral_indicator_one hD, hroot] at hcount'
  have he : tagMeasure A * RootLaw.rootLaw D =
      ∫⁻ ξ : Conf, ∫⁻ x in A, H ξ x ∂ξ.toMeasure ∂mu := by
    rw [hcount', ← mul_assoc, ENNReal.mul_inv_cancel h0 hfin, one_mul]
  rw [Measure.smul_apply, smul_eq_mul, he,
    Measure.map_apply (measurable_rootOfLabel i) hD, ← lintegral_indicator_one
      ((measurable_rootOfLabel i) hD)]
  change (∫⁻ w, (f ∘ rootOfLabel i) w ∂equilibrium.restrict (initialTagWindow A i)) ≤ _
  rw [← lintegral_indicator (measurableSet_initialTagWindow hA i),
    LabelOccupation.equilibrium, Measure.lintegral_bind P.aemeasurable (hK i).aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [Ginibre.ConfSpace.Labeling.ae_ginInf_simpleInfinite] with ξ hξ
  rw [← lintegral_indicator hA, ← Ginibre.ConfSpace.Labeling.sum_labelAt_dirac_eq hξ,
    lintegral_sum_measure]
  refine (le_of_eq ?_).trans (ENNReal.le_tsum i)
  rw [lintegral_dirac' _ ((hH ξ).indicator hA)]
  by_cases hx : labelAt i ξ ∈ A
  · rw [indicator_of_mem hx]
    apply lintegral_congr_ae
    filter_upwards [GinConfKernel.P_normal ξ] with w hw
    have hw₀ : w 0 = ξ := hw
    have hwA : w ∈ initialTagWindow A i := by
      simpa only [initialTagWindow, mem_preimage, Function.comp_apply, ev, hw₀] using hx
    rw [indicator_of_mem hwA]
    simp only [Function.comp_apply, rootOfLabel, hw₀]
  · rw [indicator_of_notMem hx]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [GinConfKernel.P_normal ξ] with w hw
    have hw₀ : w 0 = ξ := hw
    have hwA : w ∉ initialTagWindow A i := by
      simpa only [initialTagWindow, mem_preimage, Function.comp_apply, ev, hw₀] using hx
    exact indicator_of_notMem hwA _

private def rootedDriftNorm (T : ℝ≥0) (v : RootedSDE.JointPath) : ℝ≥0∞ :=
  ∫⁻ r : ℝ in Icc 0 (T : ℝ), ‖Force2.b (v r.toNNReal).2‖ₑ

private theorem measurable_rootedDriftNorm (T : ℝ≥0) : Measurable (rootedDriftNorm T) := by
  exact Measurable.lintegral_prod_right' (ν := volume.restrict (Icc 0 (T : ℝ)))
    (LabelOccupation.measurable_b.enorm.comp (continuous_fst.eval
      (continuous_real_toNNReal.comp continuous_snd)).measurable.snd)

private theorem lintegral_rootedDriftNorm (T : ℝ≥0) :
    (∫⁻ v, rootedDriftNorm T v ∂(RootLaw.rootLaw)) < ⊤ := by
  unfold rootedDriftNorm
  rw [lintegral_lintegral_swap]
  · have he (r : ℝ) :
        (∫⁻ v : RootedSDE.JointPath, ‖Force2.b (v r.toNNReal).2‖ₑ ∂(RootLaw.rootLaw)) =
          ∫⁻ η, ‖Force2.b η‖ₑ ∂GinibrePalm.palmLaw := by
      have hm := (ContinuousMap.measurable_eval (Y := TaggedCore.Lab) r.toNNReal).snd
      rw [← RootedEndpoints.ginInf_rootLaw.2.2.1 r.toNNReal,
        lintegral_map LabelOccupation.measurable_b.enorm hm]
    simp_rw [he, lintegral_const]
    exact ENNReal.mul_lt_top (Force2.b_memLp.integrable (by norm_num)).hasFiniteIntegral
      (measure_lt_top _ _)
  · exact (LabelOccupation.measurable_b.enorm.comp (continuous_fst.eval
      (continuous_real_toNNReal.comp continuous_snd)).measurable.snd).aemeasurable

private def pinnedDriftNorm (i : ℕ) (T : ℝ≥0) (w : UPath) : ℝ≥0∞ :=
  ∫⁻ r : ℝ in Icc 0 (T : ℝ), ‖Force2.b (labelY i r.toNNReal w)‖ₑ

private theorem measurable_pinnedDriftNorm (i : ℕ) (T : ℝ≥0) :
    Measurable (pinnedDriftNorm i T) := by
  have h : Measurable (fun p : UPath × ℝ => (p.2.toNNReal, p.1)) :=
    (measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst
  exact Measurable.lintegral_prod_right' (ν := volume.restrict (Icc 0 (T : ℝ)))
    ((LabelOccupation.measurable_b.enorm.comp (LabelOccupation.measurable_labelY i)).comp h)

private theorem lintegral_pinnedDriftNorm_window (i : ℕ) (T : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    (∫⁻ w in initialTagWindow (Metric.ball 0 r) i, pinnedDriftNorm i T w ∂equilibrium) < ⊤ := by
  let A := Metric.ball (0 : ℂ) r
  have he : pinnedDriftNorm i T =ᵐ[equilibrium.restrict (initialTagWindow A i)]
      rootedDriftNorm T ∘ rootOfLabel i := by
    filter_upwards [ae_restrict_of_ae NonCollision.ae_WNE] with w hw
    unfold pinnedDriftNorm rootedDriftNorm
    apply lintegral_congr
    intro q
    rw [rootOfLabel_eval i ⟨w, hw⟩ q.toNNReal]
  rw [lintegral_congr_ae he]
  simp only [Function.comp_apply]
  rw [← lintegral_map (measurable_rootedDriftNorm T) (measurable_rootOfLabel i)]
  refine (lintegral_mono' (map_initialTagWindow_le i hr) le_rfl).trans_lt ?_
  rw [lintegral_smul_measure, smul_eq_mul, RootLaw.tagMeasure_ball _ hr.le]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_rootedDriftNorm T)

private theorem ae_pinnedDriftNorm_rows :
    ∀ᵐ ξ ∂mu, ∀ (i : ℕ) (T : ℝ≥0), (∫⁻ w, pinnedDriftNorm i T w ∂(P ξ)) < ⊤ := by
  let A (n : ℕ) := Metric.ball (0 : ℂ) ((n : ℝ) + 1)
  have hwin (i n N : ℕ) : ∀ᵐ ξ ∂mu, labelAt i ξ ∈ A n →
      (∫⁻ w, pinnedDriftNorm i (N : ℝ≥0) w ∂(P ξ)) < ⊤ := by
    let F := pinnedDriftNorm i (N : ℝ≥0)
    let G := (initialTagWindow (A n) i).indicator F
    have hG : Measurable G := (measurable_pinnedDriftNorm i N).indicator
      (measurableSet_initialTagWindow Metric.isOpen_ball.measurableSet i)
    have hfin : (∫⁻ ξ, ∫⁻ w, G w ∂(P ξ) ∂mu) < ⊤ := by
      rw [← Measure.lintegral_bind P.aemeasurable hG.aemeasurable,
        lintegral_indicator (measurableSet_initialTagWindow Metric.isOpen_ball.measurableSet i)]
      exact lintegral_pinnedDriftNorm_window i N (by positivity)
    filter_upwards [ae_lt_top hG.lintegral_kernel hfin.ne] with ξ hξ hA
    refine lt_of_eq_of_lt ?_ hξ
    apply lintegral_congr_ae
    filter_upwards [GinConfKernel.P_normal ξ] with w hw
    have hw₀ : w 0 = ξ := hw
    have hwA : w ∈ initialTagWindow (A n) i := by
      simpa only [initialTagWindow, mem_preimage, Function.comp_apply, ev, hw₀] using hA
    exact (indicator_of_mem hwA F).symm
  filter_upwards [ae_all_iff.2 (fun i => ae_all_iff.2 (fun n => ae_all_iff.2 (hwin i n)))]
    with ξ hξ i T
  obtain ⟨n, hn⟩ := exists_nat_gt ‖labelAt i ξ‖
  obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ)
  have hA : labelAt i ξ ∈ A n := mem_ball_zero_iff.mpr (hn.trans_le (by linarith))
  exact (lintegral_mono (fun w => lintegral_mono_set (Icc_subset_Icc_right hN))).trans_lt
    (hξ i n N hA)

end ExpectedDrift

/-- Independent standard planar Brownian motions in the completed unmarked past.
The product law tests all finite sets of labels, including at time zero. -/
def Van11Brownian (m : Measure UPath) (B : ℕ → ℝ≥0 → UPath → ℂ) : Prop :=
  BrownianFamily m past B ∧
  ∀ (A : Finset ℕ) (s t : ℝ≥0), s ≤ t →
    ∀ (C : Set UPath), MeasurableSet[completeAt m (past s)] C →
      (m.restrict C).map (fun w (j : ↥A × Fin 2) =>
        coord j.2 (B j.1.val t w - B j.1.val s w)) =
        m C • gaussianProduct (t - s)

private theorem brownian_reindex {m : Measure UPath} {B : ℕ → ℝ≥0 → UPath → ℂ}
    (hB : BrownianFamily m past B) (J : ℕ ↪ ℕ) :
    BrownianFamily m past (fun i => B (J i)) := by
  refine ⟨fun i => hB.1 (J i), hB.2.1.mono (fun _ hw i => hw (J i)), ?_⟩
  intro A s t hst C hC
  let e : (↥(A.map J) × Fin 2) ≃ (↥A × Fin 2) :=
    Equiv.prodCongr (A.equivMap J).symm (Equiv.refl _)
  let L := MeasurableEquiv.piCongrLeft (fun _ : ↥A × Fin 2 => ℝ) e
  let old (w : UPath) (j : ↥(A.map J) × Fin 2) :=
    coord j.2 (B j.1.val t w - B j.1.val s w)
  have hold : Measurable old := measurable_pi_iff.mpr fun j =>
    (CharacteristicBrownian.measurable_coord j.2).comp
      ((hB.1 j.1.val t).1.sub (hB.1 j.1.val s).1)
  have heq : L ∘ old = fun w (j : ↥A × Fin 2) =>
      coord j.2 (B (J j.1.val) t w - B (J j.1.val) s w) := by
    funext w j
    obtain ⟨k, rfl⟩ := e.surjective j
    rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    have hx : J (e k).1.val = k.1.val := by
      exact congrArg Subtype.val ((A.equivMap J).apply_symm_apply k.1)
    change coord k.2 (B k.1.val t w - B k.1.val s w) =
      coord k.2 (B (J (e k).1.val) t w - B (J (e k).1.val) s w)
    rw [hx]
  have hgauss : (gaussianProduct (ι := ↥(A.map J) × Fin 2) (t - s)).map L =
      gaussianProduct (ι := ↥A × Fin 2) (t - s) :=
    Measure.pi_map_piCongrLeft e (fun _ => gaussianReal 0 (t - s))
  rw [← heq, ← Measure.map_map L.measurable hold, hB.2.2 (A.map J) s t hst C hC,
    Measure.map_smul _ L.measurable.aemeasurable, hgauss]

private theorem van11Brownian_of_raw {m : Measure UPath} {B : ℕ → ℝ≥0 → UPath → ℂ}
    (hB : BrownianFamily m past B) : Van11Brownian m B := by
  refine ⟨hB, ?_⟩
  intro A s t hst C hC
  obtain ⟨D, hD, he⟩ := hC
  rw [Measure.restrict_congr_set he, measure_congr he]
  exact hB.2.2 A s t hst D hD

/-- The interval primitive of the selected Campbell limit in (1.1). -/
def van11DriftTime (a : AdmissibleLabel) (i : ℕ) (t : ℝ≥0) (w : UPath) : ℂ :=
  ∫ r in (0 : ℝ)..(t : ℝ), van11Drift (van11Pair a i r.toNNReal w)

def van11DriftNormTime (a : AdmissibleLabel) (i : ℕ) (T : ℝ≥0) (w : UPath) : ℝ≥0∞ :=
  ∫⁻ r : ℝ in Icc 0 (T : ℝ), ‖van11Drift (van11Pair a i r.toNNReal w)‖ₑ

/-- The integral formulation of (1.1) on the original path rows. The law
of the solution is the image of those rows by the persistent lift. -/
def Van11Rows (R : Kernel Conf UPath) (a : AdmissibleLabel) : Prop :=
  Van11CutoffLimit ∧
  ∀ᵐ ξ ∂mu, IsProbabilityMeasure (R ξ) ∧ ∃ B : ℕ → ℝ≥0 → UPath → ℂ,
    Van11Brownian (R ξ) B ∧
    (∀ T : ℝ≥0, IntegrableOn (fun _ : ℝ => ‖ContinuousLinearMap.id ℝ ℂ‖ ^ 2)
      (Icc 0 (T : ℝ)) volume) ∧
    (∀ i, IsProgressive (completedHistory (R ξ)) (van11X a i) ∧
      IsProgressive (completedHistory (R ξ)) (fun t w => van11Drift (van11Pair a i t w))) ∧
    (∀ (i : ℕ) (T : ℝ≥0),
      (∫⁻ w, van11DriftNormTime a i T w ∂(R ξ)) < ⊤) ∧
    (∀ᵐ w ∂(R ξ), w ∈ WNE ∧ w 0 = ξ ∧ eval0 (labelLift a w) = a.label ξ ∧
      (∀ t : ℝ≥0, Measure.sum (fun i : ℕ => Measure.dirac (van11X a i t w)) =
        (w t).toMeasure) ∧
      (∀ i t, (van11Pair a i t w).2.toMeasure =
        Measure.sum (fun j : {j : ℕ // j ≠ i} => Measure.dirac (van11X a j.1 t w))) ∧
      ∀ i, (∀ T : ℝ≥0, IntegrableOn (fun r : ℝ => van11Drift (van11Pair a i r.toNNReal w))
        (Icc 0 (T : ℝ)) volume) ∧
      ∀ t, van11X a i t w - van11X a i 0 w = B i t w + van11DriftTime a i t w)

/-- The identity diffusion coefficient of (1.1) is square-integrable on
every finite horizon. -/
theorem van11_identityCoeff_integrable (T : ℝ≥0) :
    IntegrableOn (fun _ : ℝ => ‖ContinuousLinearMap.id ℝ ℂ‖ ^ 2)
      (Icc 0 (T : ℝ)) volume :=
  integrableOn_const isCompact_Icc.measure_lt_top.ne

set_option maxHeartbeats 1200000 in
/-- The named upper-form diffusion, with the existing persistent lift,
solves (1.1) for each admissible enumeration. -/
theorem ginInf_van11Rows : ∀ a : AdmissibleLabel, Van11Rows P a := by
  intro a
  refine ⟨ginInf_van11CutoffLimit, ?_⟩
  have hInt := Measure.ae_ae_of_ae_bind P.aemeasurable
    (LabelOccupation.ae_allLabel_memLp_time LabelOccupation.measurable_b Force2.b_memLp)
  filter_upwards [T6Final.ginInf_E3.2.2.2.1, ae_pinnedDriftNorm_rows, hInt,
    Measure.ae_ae_of_ae_bind P.aemeasurable NonCollision.ae_WNE,
    (ae_iff.2 a.full : ∀ᵐ ξ ∂mu, ξ ∈ a.good),
    (ae_iff.2 pinnedLabel.full : ∀ᵐ ξ ∂mu, ξ ∈ pinnedLabel.good)] with ξ hE3 hfin hI hW ha hp
  refine ⟨inferInstance, ?_⟩
  let J : ℕ ↪ ℕ :=
    ⟨fun i => labelIndex a pinnedLabel i ξ, fun {i j} hij => a.injective_at ξ ha
      ((labelIndex_spec a pinnedLabel i ha hp).symm.trans
        ((congrArg (pinnedLabel.label ξ) hij).trans (labelIndex_spec a pinnedLabel j ha hp)))⟩
  have hgood : ∀ᵐ w ∂(P ξ), w ∈ WNE ∧ w 0 = ξ := by
    filter_upwards [hW, GinConfKernel.P_normal ξ] with w hw he
    exact ⟨hw, he⟩
  have hX (i : ℕ) (t : ℝ≥0) :
      labelX (J i) t =ᵐ[P ξ] van11X a i t :=
    hgood.mono fun w hw => (van11X_eq_index a i ξ hw.1 hw.2 t).symm
  have hxprog (i : ℕ) : IsProgressive (completedHistory (P ξ)) (van11X a i) :=
    AugmentedFiltration.progressive_of_adapted_rightContinuous
      (fun t => EventuallyMeasurable.congr (hE3.1 (J i) t) (hX i t).symm)
      (fun w t => (((continuous_apply i).comp (labelLift a w).continuous).continuousAt.continuousWithinAt))
  have hwprog : IsProgressive (completedHistory (P ξ)) (ev (X := Conf)) :=
    AugmentedFiltration.progressive_of_adapted_rightContinuous
      (fun t => (FiltrationTransportGeneric.history_eval ev le_rfl).eventuallyMeasurable)
      (fun w t => w.continuous.continuousAt.continuousWithinAt)
  refine ⟨fun i => BLabel (J i), van11Brownian_of_raw (brownian_reindex hE3.2.1 J),
    van11_identityCoeff_integrable, fun i => ⟨hxprog i, ?_⟩, ?_, ?_⟩
  · intro t
    simp_rw [van11Drift_eq_palm]
    exact LabelOccupation.measurable_b.comp (measurable_snd.comp (GinibrePalm.measurable_recentre.comp
      (MarkedLaw.measurable_atomLab.comp ((hwprog t).prodMk (hxprog i t)))))
  · intro i T
    have he : (∫⁻ w, van11DriftNormTime a i T w ∂(P ξ)) =
        ∫⁻ w, pinnedDriftNorm (J i) T w ∂(P ξ) := by
      apply lintegral_congr_ae
      filter_upwards [hgood] with w hw
      exact lintegral_congr fun r => congrArg enorm (van11Drift_eq_index a i ξ hw.1 hw.2 r.toNNReal)
    rw [he]
    exact hfin (J i) T
  · filter_upwards [hgood, hE3.2.2, hI] with w hw hE hIp
    have ha0 : w 0 ∈ a.good := hw.2.symm ▸ ha
    refine ⟨hw.1, hw.2, (eval0_labelLift a hw.1 ha0).trans (congrArg a.label hw.2),
      labelLift_unlabel a hw.1 ha0, fun i t => van11Pair_remainder a hw.1 ha0 i t, fun i => ⟨?_, ?_⟩⟩
    · intro T
      have h : IntegrableOn (fun r : ℝ => Force2.b (labelY (J i) r.toNNReal w))
          (Icc 0 (T : ℝ)) volume := (hIp (J i) T).integrable one_le_two
      exact IntegrableOn.congr_fun h
        (fun r _ => (van11Drift_eq_index a i ξ hw.1 hw.2 r.toNNReal).symm) measurableSet_Icc
    · intro t
      have htime : van11DriftTime a i t w = RootedSDE.forceTime (labelY (J i)) t w :=
        intervalIntegral.integral_congr (fun r _ => van11Drift_eq_index a i ξ hw.1 hw.2 r.toNNReal)
      rw [van11X_eq_index a i ξ hw.1 hw.2 t, van11X_eq_index a i ξ hw.1 hw.2 0, htime]
      exact (hE (J i)).2 t

/-- The weak solution has exactly the unmarked-index labelled law of H5. -/
theorem ginInf_van11Rows_law (a : AdmissibleLabel) :
    Van11Rows P a ∧ ∀ ξ, unmarkedLabelRows P a ξ = (P ξ).map (labelLift a) :=
  ⟨ginInf_van11Rows a, unmarkedLabelRows_apply P a⟩

/-- The strict-cutoff primitive capped at the horizon, minus the drift
primitive for the same label. -/
def van11PrimitiveError (a : AdmissibleLabel) (R : ℝ) (i : ℕ) (T t : ℝ≥0) (w : UPath) : ℂ :=
  (∫ r in (0 : ℝ)..((min t T : ℝ≥0) : ℝ), van11Cutoff R (van11Pair a i r.toNNReal w)) -
    van11DriftTime a i (min t T) w

open private exit_univ from Ginibre.Dyn.LabelOccupation

private theorem ae_van11PrimitiveError_eq (a : AdmissibleLabel) (R : ℝ) (i : ℕ) (T : ℝ≥0) :
    ∀ᵐ w ∂equilibrium, ∀ t : ℝ≥0, van11PrimitiveError a R i T t w =
      LabelOccupation.unstoppedError R (labelIndex a pinnedLabel i (w 0)) T t w := by
  filter_upwards [NonCollision.ae_WNE, LabelOccupation.ae_stoppedError_eq_primitive_sub R]
    with w hw hp t
  let j := labelIndex a pinnedLabel i (w 0)
  change _ = LabelOccupation.stoppedError univ R j T t w
  have h := hp j T t univ
  dsimp only at h
  rw [h, exit_univ]
  simp_rw [van11PrimitiveError, van11DriftTime, van11Drift_eq_index a i (w 0) hw rfl,
    van11Cutoff_eq_palm]
  simp only [van11Pair, van11X_eq_index a i (w 0) hw rfl]
  rfl

/-- The uniform error has a Borel version under the equilibrium mixture. -/
theorem aemeasurable_sup_van11PrimitiveError (a : AdmissibleLabel) (R : ℝ) (i : ℕ) (T : ℝ≥0) :
    AEMeasurable (fun w => ⨆ t : ℝ≥0, ‖van11PrimitiveError a R i T t w‖ₑ ^ (2 : ℕ)) equilibrium := by
  let idx (w : UPath) := labelIndex a pinnedLabel i (w 0)
  have hidx : Measurable idx :=
    (measurable_labelIndex a pinnedLabel i).comp (ContinuousMap.measurable_eval 0)
  let f (j : ℕ) (w : UPath) := ⨆ t : ℝ≥0, ‖LabelOccupation.unstoppedError R j T t w‖ₑ ^ (2 : ℕ)
  have hf (j : ℕ) : AEMeasurable (f j) equilibrium :=
    LabelOccupation.aemeasurable_sup_stoppedError isClosed_univ R j T
  choose F hF hEq using hf
  refine ⟨fun w => F (idx w) w, ?_, ?_⟩
  · intro S hS
    have he : (fun w => F (idx w) w) ⁻¹' S = ⋃ j : ℕ, (idx ⁻¹' {j}) ∩ (F j ⁻¹' S) := by
      ext w
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun h => ⟨idx w, rfl, h⟩, fun ⟨j, hj, h⟩ => hj.symm ▸ h⟩
    rw [he]
    exact MeasurableSet.iUnion fun j => (hidx (measurableSet_singleton j)).inter (hF j hS)
  · filter_upwards [ae_all_iff.2 hEq, ae_van11PrimitiveError_eq a R i T] with w hw he
    exact (iSup_congr fun t => congrArg (fun z : ℂ => ‖z‖ₑ ^ (2 : ℕ)) (he t)).trans (hw (idx w))

set_option maxHeartbeats 1200000 in
/-- In the equilibrium mixture the time primitives of the literal finite
sums converge uniformly on each bounded time interval in probability.
This holds for every admissible starting enumeration. -/
theorem tendsto_van11PrimitiveError_inProbability (a : AdmissibleLabel) (i : ℕ)
    (T : ℝ≥0) {ε : ℝ≥0∞} (hε : ε ≠ 0) (hε' : ε ≠ ⊤) :
    Tendsto (fun R : ℝ => equilibrium {w | ε ≤
      ⨆ t : ℝ≥0, ‖van11PrimitiveError a R i T t w‖ₑ ^ (2 : ℕ)}) atTop (𝓝 0) := by
  let idx (w : UPath) := labelIndex a pinnedLabel i (w 0)
  have hidx : Measurable idx :=
    (measurable_labelIndex a pinnedLabel i).comp (ContinuousMap.measurable_eval 0)
  let tail (n : ℕ) := {w | n ≤ idx w}
  have ht : Tendsto (fun n => equilibrium (tail n)) atTop (𝓝 0) := by
    have hempty : (⋂ n, tail n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact (Nat.not_succ_le_self _) (mem_iInter.mp hw (idx w + 1))
    have h : Tendsto (equilibrium ∘ tail) atTop (𝓝 (equilibrium (⋂ n, tail n))) :=
      tendsto_measure_iInter_atTop (μ := equilibrium)
        (fun n => (measurableSet_le measurable_const hidx).nullMeasurableSet)
        (fun _ _ h _ hw => h.trans hw) ⟨0, measure_ne_top _ _⟩
    rw [hempty, measure_empty] at h
    exact h
  let bad (R : ℝ) (j : ℕ) := {w | ε ≤
    ⨆ t : ℝ≥0, ‖LabelOccupation.unstoppedError R j T t w‖ₑ ^ (2 : ℕ)}
  let badA (R : ℝ) := {w | ε ≤ ⨆ t : ℝ≥0, ‖van11PrimitiveError a R i T t w‖ₑ ^ (2 : ℕ)}
  have hb (n : ℕ) :
      Tendsto (fun R : ℝ => ∑ j : Fin n, equilibrium (bad R j)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun j : Fin n => fun _ => LabelOccupation.tendsto_unstoppedError_inProbability j T hε hε')
  have hle (R : ℝ) (n : ℕ) : equilibrium (badA R) ≤
      equilibrium (tail n) + ∑ j : Fin n, equilibrium (bad R j) := by
    have sub : badA R ≤ᵐ[equilibrium] (tail n ∪ ⋃ j : Fin n, bad R j) := by
      filter_upwards [ae_van11PrimitiveError_eq a R i T] with w he hbad
      by_cases h : w ∈ tail n
      · exact Or.inl h
      · apply Or.inr
        have hj : idx w < n := lt_of_not_ge h
        refine mem_iUnion.mpr ⟨⟨idx w, hj⟩, ?_⟩
        change ε ≤ ⨆ t : ℝ≥0, ‖van11PrimitiveError a R i T t w‖ₑ ^ (2 : ℕ) at hbad
        simpa only [bad, mem_ofPred_eq, he] using hbad
    exact (measure_mono_ae sub).trans ((measure_union_le _ _).trans
      (add_le_add_right (measure_iUnion_fintype_le _ _) _))
  apply tendsto_order.mpr
  refine ⟨fun d hd => (not_lt_bot hd).elim, ?_⟩
  intro d hd
  have hhalf : 0 < d / 2 := ENNReal.div_pos hd.ne' (by simp)
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const hhalf).exists
  filter_upwards [(hb n).eventually_lt_const hhalf] with R hR
  apply (hle R n).trans_lt
  by_cases hfin : d = ⊤
  · rw [hfin] at hn hR ⊢
    exact ENNReal.add_lt_top.mpr ⟨hn.trans_le le_top, hR.trans_le le_top⟩
  · exact (ENNReal.add_lt_add hn hR).trans_eq (ENNReal.add_halves d)

end Ginibre.OsadaMatch
