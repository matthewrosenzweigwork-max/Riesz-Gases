import Ginibre.Witness.Center
import Ginibre.Dyn.RootedEndpoints
import Ginibre.Dyn.VanIdentification

/-! Transfer of a fixed-label collapse hypothesis to the physical count-rooted law. -/

noncomputable section

namespace Ginibre.Dyn.WindowTransferGinibre

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology
open Ginibre.ConfSpace
open Ginibre.ConfSpace.Labeling (labelAt labelledGin)
open VanIdentification (UPath Labels Init ell VanUpperAssoc VanVersions)
open JointCovariance (JointPath tagMeasure_unitBall)
open RootLaw (rootLaw)
open UnmarkedCore (mu)
open GinibreCenter (cenTest uncTest PublishedCollapse)
open GinibreWitness (phi continuous_phi phi_nonneg phi_le_one)

/-- The path of a single fixed label in the lifted upper diffusion. -/
def Xlab (i : ℕ) (v : Labels) : C(ℝ≥0, ℂ) :=
  (ContinuousMap.eval i).comp v

private theorem measurable_Xlab_eval (i : ℕ) (t : ℝ≥0) :
    Measurable (fun v => Xlab i v t) :=
  (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t)

private abbrev ball : Set ℂ := Metric.ball 0 1

private def startEvent (a : Init) : Set Labels := {v | v 0 = a}

private theorem measurableSet_startEvent (a : Init) : MeasurableSet (startEvent a) :=
  measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const

private def goodStarts (Q : Kernel Init Labels) : Set Init :=
  Labeling.simpleLabelSequences ∩ {a | Q a (startEvent a) = 1}

private theorem measurableSet_goodStarts (Q : Kernel Init Labels) [IsMarkovKernel Q] :
    MeasurableSet (goodStarts Q) := by
  refine Labeling.measurableSet_simpleLabelSequences.inter ?_
  have h : MeasurableSet {p : Init × Labels | p.2 0 = p.1} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd) measurable_fst
  exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left (κ := Q) h) measurable_const

private theorem ae_good_ell (R : Kernel Conf UPath) (Q : Kernel Init Labels)
    (hR : VanUpperAssoc R) (hQ : VanVersions R Q) : ∀ᵐ ξ ∂mu, ell ξ ∈ goodStarts Q := by
  filter_upwards [Labeling.ae_ginInf_simpleInfinite, VanIdentification.ae_lift_start,
    VanIdentification.ginInf_T5_ID R Q hR hQ] with ξ hξ hStart hRow
  refine ⟨Labeling.labelTotal_mem_simpleLabelSequences hξ, ?_⟩
  change Q (ell ξ) (startEvent (ell ξ)) = 1
  rw [← hRow]
  simpa only [startEvent, measure_univ] using
    (ae_iff_measure_eq (measurableSet_startEvent (ell ξ)).nullMeasurableSet).mp hStart

private def windowWeight (Q : Kernel Init Labels) (i : ℕ) (a : Init) : ℝ :=
  (goodStarts Q).indicator (fun a => ball.indicator (fun _ : ℂ => 1) (a i)) a

private theorem weight_cases (Q : Kernel Init Labels) (i : ℕ) (a : Init) :
    windowWeight Q i a = 0 ∨ windowWeight Q i a = 1 := by
  by_cases ha : a ∈ goodStarts Q <;> by_cases hx : a i ∈ ball <;>
    simp [windowWeight, ha, hx]

private theorem measurable_weight (Q : Kernel Init Labels) [IsMarkovKernel Q] (i : ℕ) :
    Measurable (windowWeight Q i) :=
  ((measurable_const.indicator Metric.isOpen_ball.measurableSet).comp (measurable_pi_apply i)).indicator
    (measurableSet_goodStarts Q)

private def countE (Q : Kernel Init Labels) (a : Init) : ℝ≥0∞ :=
  (goodStarts Q).indicator (fun a => (VanIdentification.decode a).toMeasure ball) a

private theorem measurable_countE (Q : Kernel Init Labels) [IsMarkovKernel Q] :
    Measurable (countE Q) :=
  ((Ginibre.ConfSpace.measurable_count Metric.isOpen_ball.measurableSet).comp
    VanIdentification.measurable_decode).indicator (measurableSet_goodStarts Q)

private theorem countE_lt_top (Q : Kernel Init Labels) (a : Init) : countE Q a < ⊤ := by
  by_cases h : a ∈ goodStarts Q
  · simpa only [countE, indicator_of_mem h] using
      (VanIdentification.decode a).lt_top_of_bounded (s := ball) Metric.isBounded_ball
  · simp [countE, h]

private theorem tsum_weight (Q : Kernel Init Labels) (a : Init) :
    (∑' i, ENNReal.ofReal (windowWeight Q i a)) = countE Q a := by
  by_cases ha : a ∈ goodStarts Q
  · have hs : a ∈ Labeling.simpleLabelSequences := ha.1
    rw [countE, indicator_of_mem ha, VanIdentification.decode, dite_eq_left hs]
    change (∑' i, ENNReal.ofReal (windowWeight Q i a)) =
      (Measure.sum (fun i : ℕ => Measure.dirac (a i))) ball
    rw [Measure.sum_apply _ Metric.isOpen_ball.measurableSet]
    apply tsum_congr
    intro i
    rw [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet]
    by_cases hx : a i ∈ ball <;> simp [windowWeight, ha, hx]
  · simp [windowWeight, countE, ha]

private theorem sum_weight_le (Q : Kernel Init Labels) (a : Init) (n : ℕ) :
    (∑ i ∈ Finset.range n, windowWeight Q i a) ≤ (countE Q a).toReal := by
  rw [← tsum_weight Q a]
  have he := ENNReal.sum_le_tsum (f := fun i => ENNReal.ofReal (windowWeight Q i a))
    (Finset.range n)
  have ht : (∑' i, ENNReal.ofReal (windowWeight Q i a)) ≠ ⊤ :=
    (tsum_weight Q a).trans_ne (countE_lt_top Q a).ne
  have hh := ENNReal.toReal_mono ht he
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)] at hh
  simpa only [ENNReal.toReal_ofReal (GinibreWindow.window_nonneg (weight_cases Q) _ _)] using hh

private theorem countE_integral (R : Kernel Conf UPath) (Q : Kernel Init Labels)
    (hR : VanUpperAssoc R) (hQ : VanVersions R Q) : ∫⁻ a, countE Q a ∂labelledGin = 1 := by
  let : IsMarkovKernel Q := hQ.1
  rw [Labeling.labelledGin, lintegral_map (measurable_countE Q) Labeling.measurable_labelTotal]
  calc
    _ = ∫⁻ ξ : Conf, ξ.toMeasure ball ∂mu := by
      apply lintegral_congr_ae
      filter_upwards [ae_good_ell R Q hR hQ, VanIdentification.ae_decode_ell] with ξ hG hd
      change countE Q (ell ξ) = ξ.toMeasure ball
      rw [countE, indicator_of_mem hG, hd]
    _ = _ := by
      rw [GinibreLimit.lintegral_count_ginInf Metric.isOpen_ball.measurableSet Metric.isBounded_ball]
      simpa only [CoupledCoordinates.tagMeasure, Measure.smul_apply, smul_eq_mul, one_div]
        using tagMeasure_unitBall

private theorem weight_start (Q : Kernel Init Labels) [IsMarkovKernel Q]
    (i : ℕ) (a : Init) (hw : windowWeight Q i a = 1) :
    ∀ᵐ v ∂Q a, ‖Xlab i v 0‖ ≤ (1 : ℝ) := by
  have ha : a ∈ goodStarts Q := by
    by_contra hn
    simp [windowWeight, hn] at hw
  have hx : a i ∈ ball := by
    by_contra hn
    simp [windowWeight, ha, hn] at hw
  have hv : ∀ᵐ v ∂Q a, v 0 = a :=
    (ae_iff_measure_eq (measurableSet_startEvent a).nullMeasurableSet).mpr (by
      have h : Q a (startEvent a) = 1 := ha.2
      simpa only [startEvent, measure_univ] using h)
  filter_upwards [hv] with v hv
  change ‖v 0 i‖ ≤ 1
  rw [hv]
  have hnorm : ‖a i‖ < 1 := by simpa only [ball, Metric.mem_ball, dist_zero_right] using hx
  exact hnorm.le

private def rootTest (T : ℝ) (v : JointPath) : ℝ :=
  phi ((Real.sqrt T)⁻¹ • (v T.toNNReal).1)

private def labelTest (i : ℕ) (T : ℝ) (v : Labels) : ℝ :=
  phi ((Real.sqrt T)⁻¹ • (Xlab i v T.toNNReal - Xlab i v 0))

private theorem measurable_root_position (T : ℝ) :
    Measurable (fun v : JointPath => (Real.sqrt T)⁻¹ • (v T.toNNReal).1) :=
  (ContinuousMap.measurable_eval T.toNNReal).fst.const_smul (Real.sqrt T)⁻¹

private theorem measurable_label_position (i : ℕ) (T : ℝ) :
    Measurable (fun v => (Real.sqrt T)⁻¹ • (Xlab i v T.toNNReal - Xlab i v 0)) :=
  ((measurable_Xlab_eval i T.toNNReal).sub (measurable_Xlab_eval i 0)).const_smul (Real.sqrt T)⁻¹

private theorem measurable_rootTest (T : ℝ) : Measurable (rootTest T) :=
  continuous_phi.measurable.comp (measurable_root_position T)

private theorem measurable_labelTest (i : ℕ) (T : ℝ) : Measurable (labelTest i T) :=
  continuous_phi.measurable.comp (measurable_label_position i T)

private theorem measurable_uncTest (Q : Kernel Init Labels) [IsMarkovKernel Q] (i : ℕ) (T : ℝ) :
    Measurable (uncTest Q Xlab i T) :=
  ((continuous_phi.measurable.comp ((measurable_Xlab_eval i T.toNNReal).const_smul (Real.sqrt T)⁻¹)).comp
    (measurable_snd : Measurable (Prod.snd : Init × Labels → Labels))).stronglyMeasurable
    |>.integral_kernel_prod_right' (κ := Q) |>.measurable

private theorem measurable_cenTest (Q : Kernel Init Labels) [IsMarkovKernel Q] (i : ℕ) (T : ℝ) :
    Measurable (cenTest Q Xlab i T) :=
  ((measurable_labelTest i T).comp
    (measurable_snd : Measurable (Prod.snd : Init × Labels → Labels))).stronglyMeasurable
    |>.integral_kernel_prod_right' (κ := Q) |>.measurable

private theorem ae_goodStarts (R : Kernel Conf UPath) (Q : Kernel Init Labels)
    (hR : VanUpperAssoc R) (hQ : VanVersions R Q) :
    ∀ᵐ a ∂labelledGin, a ∈ goodStarts Q := by
  let : IsMarkovKernel Q := hQ.1
  exact (ae_map_iff Labeling.measurable_labelTotal.aemeasurable (measurableSet_goodStarts Q)).mpr
    (ae_good_ell R Q hR hQ)

private theorem physical_rootTest_eq (ξ : Conf) (w : PathLift.W) (hw : w.val 0 = ξ)
    (i : ℕ) (T : ℝ) :
    rootTest T (RootLaw.physicalPath (labelAt i ξ) ξ w.val) =
      labelTest i T (VanIdentification.liftTotal w.val) := by
  have hatom : 1 ≤ ξ.toMeasure {labelAt i ξ} := by
    rw [← hw]
    exact PathLift.label_present PathLift.isInitialLabel_labelAt w i
  have htag := MarkedLaw.tagMap_eq_lpath_coordinate
    (q := MarkedLaw.atomLab ξ (labelAt i ξ)) w
    (hw.trans (MarkedLaw.kappa_atomLab hatom).symm) i (congrArg (labelAt i) hw) T.toNNReal
  have h0 : PathLift.lpath w 0 i = labelAt i ξ := by
    rw [congrFun (PathLift.lpath_initial w) i, hw]
  have hlift : VanIdentification.liftTotal w.val = PathLift.lpath w :=
    PathLift.extend_coe PathLift.lpath w
  rw [labelTest, hlift]
  change phi ((Real.sqrt T)⁻¹ •
    ((MarkedLaw.tagMap (MarkedLaw.atomLab ξ (labelAt i ξ)) w.val T.toNNReal).1 - labelAt i ξ)) =
    phi ((Real.sqrt T)⁻¹ • (PathLift.lpath w T.toNNReal i - PathLift.lpath w 0 i))
  rw [htag, h0]

private def windowTerm (Q : Kernel Init Labels) (T : ℝ) (i : ℕ) (a : Init) : ℝ≥0∞ :=
  ENNReal.ofReal (windowWeight Q i a) * ENNReal.ofReal (cenTest Q Xlab i T a)

private theorem measurable_windowSum (Q : Kernel Init Labels) [IsMarkovKernel Q] (T : ℝ) :
    Measurable (fun a => ∑' i, windowTerm Q T i a) :=
  Measurable.tsum fun i =>
    (measurable_weight Q i).ennreal_ofReal.mul (measurable_cenTest Q i T).ennreal_ofReal

private theorem windowTerm_le (Q : Kernel Init Labels) [IsMarkovKernel Q] (T : ℝ) (i : ℕ) (a : Init) :
    windowTerm Q T i a ≤ ENNReal.ofReal (windowWeight Q i a) := by
  have h := GinibreCenter.integral_phi_comp_mem (μ := Q a) (measurable_label_position i T)
  have ht : cenTest Q Xlab i T a ≤ 1 := (le_abs_self _).trans h
  unfold windowTerm
  exact mul_le_of_le_one_right' (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ht)

private theorem windowSum_lt_top (Q : Kernel Init Labels) [IsMarkovKernel Q] (T : ℝ) (a : Init) :
    (∑' i, windowTerm Q T i a) < ⊤ := by
  refine (ENNReal.tsum_le_tsum (windowTerm_le Q T · a)).trans_lt ?_
  rw [tsum_weight]
  exact countE_lt_top Q a

private theorem windowSum_toReal (Q : Kernel Init Labels) [IsMarkovKernel Q] (T : ℝ) (a : Init) :
    (∑' i, windowTerm Q T i a).toReal = ∑' i, windowWeight Q i a * cenTest Q Xlab i T a := by
  have hT (i : ℕ) : windowTerm Q T i a ≠ ⊤ :=
    ((windowTerm_le Q T i a).trans_lt ENNReal.ofReal_lt_top).ne
  rw [ENNReal.tsum_toReal_eq hT]
  apply tsum_congr
  intro i
  have hcen : 0 ≤ cenTest Q Xlab i T a := integral_nonneg fun _ => phi_nonneg _
  rw [windowTerm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (GinibreWindow.window_nonneg
    (weight_cases Q) i a), ENNReal.toReal_ofReal hcen]

set_option maxHeartbeats 700000 in
private theorem window_lintegral (R : Kernel Conf UPath) (Q : Kernel Init Labels)
    (hR : VanUpperAssoc R) (hQ : VanVersions R Q) (T : ℝ) :
    (∫⁻ v, ENNReal.ofReal (rootTest T v) ∂rootLaw) =
      ∫⁻ a, ∑' i, windowTerm Q T i a ∂labelledGin := by
  let : IsMarkovKernel Q := hQ.1
  let F (v : JointPath) := ENNReal.ofReal (rootTest T v)
  let H (ξ : Conf) (x : ℂ) := ∫⁻ w, F (RootLaw.physicalPath x ξ w) ∂GinConfKernel.P ξ
  have hH (ξ : Conf) : Measurable (H ξ) := by
    have hm : Measurable (fun p : ℂ × UPath => F (RootLaw.physicalPath p.1 ξ p.2)) :=
      (measurable_rootTest T).ennreal_ofReal.comp
        (RootLaw.measurable_physicalPath.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
    have h := hm.lintegral_kernel_prod_right' (κ := Kernel.const ℂ (GinConfKernel.P ξ))
    simp only [Kernel.const_apply] at h
    exact h
  obtain ⟨hRoot, hCount⟩ := RootedEndpoints.ginInf_rootLaw.2.1 0 1 zero_lt_one
  change (∫⁻ v, F v ∂rootLaw) = _
  rw [← hRoot, hCount F (measurable_rootTest T).ennreal_ofReal,
    tagMeasure_unitBall, inv_one, one_mul]
  change (∫⁻ ξ : Conf, ∫⁻ x in ball, H ξ x ∂ξ.toMeasure ∂mu) = _
  rw [Labeling.labelledGin, lintegral_map (measurable_windowSum Q T) Labeling.measurable_labelTotal]
  have hW := Measure.ae_ae_of_ae_bind GinConfKernel.P.aemeasurable NonCollision.ae_WNE
  apply lintegral_congr_ae
  filter_upwards [Labeling.ae_ginInf_simpleInfinite, hW, ae_good_ell R Q hR hQ,
    VanIdentification.ginInf_T5_ID R Q hR hQ] with ξ hξ hw hGood hRow
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet, ← Labeling.sum_labelAt_dirac_eq hξ,
    lintegral_sum_measure]
  apply tsum_congr
  intro i
  rw [lintegral_dirac' _ ((hH ξ).indicator Metric.isOpen_ball.measurableSet)]
  change ball.indicator (H ξ) (labelAt i ξ) = windowTerm Q T i (ell ξ)
  by_cases hx : labelAt i ξ ∈ ball
  · rw [indicator_of_mem hx]
    have hweight : windowWeight Q i (ell ξ) = 1 := by
      simp [windowWeight, hGood, hx]
    rw [windowTerm, hweight, ENNReal.ofReal_one, one_mul]
    calc
      H ξ (labelAt i ξ) = ∫⁻ w, ENNReal.ofReal
          (labelTest i T (VanIdentification.liftTotal w)) ∂GinConfKernel.P ξ := by
        apply lintegral_congr_ae
        filter_upwards [hw, GinConfKernel.P_normal ξ] with w hmem h0
        exact congrArg ENNReal.ofReal (physical_rootTest_eq ξ ⟨w,hmem⟩ h0 i T)
      _ = ∫⁻ v, ENNReal.ofReal (labelTest i T v) ∂VanIdentification.P ξ := by
        change _ = ∫⁻ v, ENNReal.ofReal (labelTest i T v)
          ∂(GinConfKernel.P.map VanIdentification.liftTotal) ξ
        rw [Kernel.map_apply _ VanIdentification.measurable_liftTotal,
          lintegral_map (measurable_labelTest i T).ennreal_ofReal VanIdentification.measurable_liftTotal]
      _ = ENNReal.ofReal (cenTest Q Xlab i T (ell ξ)) := by
        rw [hRow]
        exact (ofReal_integral_eq_lintegral_ofReal (f := labelTest i T)
          (GinibreCenter.integrable_phi_comp (measurable_label_position i T))
          (.of_forall fun _ => phi_nonneg _)).symm
  · rw [indicator_of_notMem hx]
    simp [windowTerm, windowWeight, hGood, hx]

private theorem window_identity (R : Kernel Conf UPath) (Q : Kernel Init Labels)
    (hR : VanUpperAssoc R) (hQ : VanVersions R Q) (T : ℝ) :
    (∫ v, rootTest T v ∂rootLaw) = ∫ a, ∑' i, windowWeight Q i a * cenTest Q Xlab i T a ∂labelledGin := by
  let : IsMarkovKernel Q := hQ.1
  have h := congrArg ENNReal.toReal (window_lintegral R Q hR hQ T)
  have hroot : (∫⁻ v, ENNReal.ofReal (rootTest T v) ∂rootLaw).toReal =
      ∫ v, rootTest T v ∂rootLaw := by
    rw [← ofReal_integral_eq_lintegral_ofReal (μ := rootLaw) (f := rootTest T)
      (GinibreCenter.integrable_phi_comp (measurable_root_position T))
      (.of_forall fun _ => phi_nonneg _)]
    exact ENNReal.toReal_ofReal (integral_nonneg (fun v : JointPath =>
      show 0 ≤ rootTest T v from phi_nonneg _))
  rw [hroot,
    ← integral_toReal (measurable_windowSum Q T).aemeasurable
      (.of_forall (windowSum_lt_top Q T))] at h
  simpa only [windowSum_toReal] using h

/-- The frozen F4 implication for the physical count-rooted Ginibre law.
Q is a Borel conditional version of Van's lifted upper law. Applying the
statement to the published quasi-everywhere family requires the μ-null Borel
modification recorded in F3-C1. -/
theorem ginInf_windowTransfer (R : Kernel Conf UPath) (Q : Kernel Init Labels)
    (hR : VanUpperAssoc R) (hQ : VanVersions R Q)
    (hcol : PublishedCollapse labelledGin Q Xlab) :
    Tendsto (fun T : ℝ => ∫ v, phi ((Real.sqrt T)⁻¹ • (v T.toNNReal).1)
      ∂(rootLaw : Measure JointPath)) atTop (𝓝 0) := by
  let : IsMarkovKernel Q := hQ.1
  have hNB : Integrable (fun a => (countE Q a).toReal) labelledGin :=
    integrable_toReal_of_lintegral_ne_top (measurable_countE Q).aemeasurable
      (by rw [countE_integral R Q hR hQ]; simp)
  refine GinibreCenter.windowTransfer_of_publishedCollapse (P := labelledGin)
    (K := Q) (X := Xlab) hcol (w := windowWeight Q) (NB := fun a => (countE Q a).toReal)
    (weight_cases Q) (measurable_weight Q) (sum_weight_le Q) hNB measurable_Xlab_eval
    (measurable_uncTest Q) (measurable_cenTest Q) (R := 1) (weight_start Q)
    (Q := rootLaw) (D := fun T (v : JointPath) => (v T.toNNReal).1) (c := 1) ?_
  exact .of_forall fun T => by simpa only [inv_one, one_mul, rootTest] using window_identity R Q hR hQ T

end Ginibre.Dyn.WindowTransferGinibre
