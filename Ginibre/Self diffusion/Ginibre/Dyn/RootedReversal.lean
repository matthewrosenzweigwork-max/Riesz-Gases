import Ginibre.Dyn.RootLaw
import Ginibre.Dyn.Force2

/-! Reversal of the whole rooted closed segment and of its displacement/force pair. -/

noncomputable section
namespace Ginibre.Dyn.RootedReversal

open Filter Set MeasureTheory ProbabilityTheory
open Ginibre.ConfSpace Ginibre.Dirichlet
open DiffusionUniqueness (competitor)
open DiffusionReversal (seg revSeg measurable_seg measurable_revSeg)
open GinibrePalm (palmLaw)
open JointCovariance (JointPath rootPath measurable_rootPath)
open JointCoupledIdentification (Pxy)
open CoupledCoordinates (M tagMeasure)
open CoupledInvariance (Pxy_segment_reversal)
open TaggedCore (Lab)
open MarkedCounted (Qgin)
open RootLaw
open scoped ENNReal NNReal RealInnerProductSpace

abbrev Segment (T : ℝ≥0) := C(Icc (0 : ℝ≥0) T, Lab)

private def startTime (T : ℝ≥0) : Icc (0 : ℝ≥0) T := ⟨0, le_rfl, zero_le⟩
private def endTime (T : ℝ≥0) : Icc (0 : ℝ≥0) T := ⟨T, zero_le, le_rfl⟩
private def reflectTime {T : ℝ≥0} (s : Icc (0 : ℝ≥0) T) : Icc (0 : ℝ≥0) T :=
  ⟨T - s.val, zero_le, tsub_le_self⟩

private theorem continuous_reflectTime (T : ℝ≥0) : Continuous (@reflectTime T) :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

/-- Reflect the time and subtract the final tag position from the reflected tag path. -/
def reverseRootSegment (T : ℝ≥0) (v : Segment T) : Segment T :=
  ⟨fun s => ((v (reflectTime s)).1 - (v (endTime T)).1, (v (reflectTime s)).2),
    ((continuous_fst.comp (v.continuous.comp (continuous_reflectTime T))).sub continuous_const).prodMk
      (continuous_snd.comp (v.continuous.comp (continuous_reflectTime T)))⟩

theorem measurable_reverseRootSegment (T : ℝ≥0) : Measurable (reverseRootSegment T) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (((ContinuousMap.measurable_eval (reflectTime t)).fst.sub
    (ContinuousMap.measurable_eval (endTime T)).fst).prodMk
    (ContinuousMap.measurable_eval (reflectTime t)).snd)

private def centerSegment (T : ℝ≥0) (v : Segment T) : Segment T :=
  ⟨fun s => ((v s).1 - (v (startTime T)).1, (v s).2),
    ((continuous_fst.comp v.continuous).sub continuous_const).prodMk
      (continuous_snd.comp v.continuous)⟩

private theorem measurable_centerSegment (T : ℝ≥0) : Measurable (centerSegment T) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  exact ((ContinuousMap.measurable_eval s).fst.sub
    (ContinuousMap.measurable_eval (startTime T)).fst).prodMk (ContinuousMap.measurable_eval s).snd

private theorem centerSegment_seg (T : ℝ≥0) (w : JointPath) :
    centerSegment T (seg T w) = seg T (rootPath w) := rfl

private theorem reverseRootSegment_seg (T : ℝ≥0) (w : JointPath) :
    reverseRootSegment T (seg T (rootPath w)) = centerSegment T (revSeg T w) := by
  apply ContinuousMap.ext
  intro s
  change (((w (T - s.val)).1 - (w 0).1) - ((w T).1 - (w 0).1), (w (T - s.val)).2) =
    ((w (T - s.val)).1 - (w (T - 0)).1, (w (T - s.val)).2)
  rw [tsub_zero]
  congr 1
  abel

/-- Move the starting tag weight to the final tag by uncentered segment reversal. -/
theorem rooted_segment_reversal (hMarked : competitor TaggedForm.markedForm Qgin) (T : ℝ≥0) :
    (rootLaw.map (seg T)).map (reverseRootSegment T) = rootLaw.map (seg T) := by
  let B := Metric.ball (0 : ℂ) 1
  let h := diskWeight B
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hh : Measurable h := measurable_diskWeight hB
  have hn : ∫⁻ x, h x ∂tagMeasure = 1 :=
    lintegral_diskWeight hB (by simp [B, JointCovariance.tagMeasure_unitBall])
      (by simp [B, JointCovariance.tagMeasure_unitBall])
  let L : Measure JointPath := M.bind Pxy
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  let G (v : Segment T) := h (v (endTime T)).1 * F (centerSegment T v)
  have hG : Measurable G :=
    (hh.comp (ContinuousMap.measurable_eval (endTime T)).fst).mul
      (hF.comp (measurable_centerSegment T))
  have h0 : Measurable (fun w : JointPath => h (w 0).1) :=
    hh.comp (ContinuousMap.measurable_eval 0).fst
  have hT : Measurable (fun w : JointPath => h (w T).1) :=
    hh.comp (ContinuousMap.measurable_eval T).fst
  have hplain : Measurable (fun w : JointPath => F (seg T w)) := hF.comp (measurable_seg T)
  have hFR : Measurable (fun v : Segment T => F (reverseRootSegment T v)) :=
    hF.comp (measurable_reverseRootSegment T)
  have hrev : Measurable (fun w : JointPath => F (reverseRootSegment T (seg T w))) :=
    hFR.comp (measurable_seg T)
  have hrevRoot : Measurable (fun w : JointPath => F (reverseRootSegment T (seg T (rootPath w)))) :=
    hrev.comp measurable_rootPath
  have hplainRoot : Measurable (fun w : JointPath => F (seg T (rootPath w))) :=
    hplain.comp measurable_rootPath
  calc
    _ = ∫⁻ w : JointPath, h (w 0).1 * F (reverseRootSegment T (seg T (rootPath w))) ∂L := by
      rw [lintegral_map hF (measurable_reverseRootSegment T),
        lintegral_map hFR (measurable_seg T),
        ← endpoint_weight_removal hMarked 0 hh hn, lintegral_map hrev measurable_rootPath,
        lintegral_withDensity_eq_lintegral_mul _ h0 hrevRoot]
      rfl
    _ = ∫⁻ w, G (revSeg T w) ∂L := by
      apply lintegral_congr
      intro w
      rw [reverseRootSegment_seg]
      simp only [G, revSeg, ContinuousMap.coe_mk, endTime, tsub_self]
    _ = ∫⁻ w, G (seg T w) ∂L := by
      rw [← lintegral_map hG (measurable_revSeg T), ← lintegral_map hG (measurable_seg T)]
      exact congrArg (fun m : Measure (Segment T) => ∫⁻ v, G v ∂m) (Pxy_segment_reversal hMarked T)
    _ = _ := by
      rw [lintegral_map hF (measurable_seg T), ← endpoint_weight_removal hMarked T hh hn,
        lintegral_map hplain measurable_rootPath,
        lintegral_withDensity_eq_lintegral_mul _ hT hplainRoot]
      exact lintegral_congr fun w => by rw [show G (seg T w) =
        h (w T).1 * F (centerSegment T (seg T w)) from rfl, centerSegment_seg]; rfl

def Dcoord (e : ℂ) (T : ℝ≥0) (v : JointPath) : ℝ :=
  inner ℝ e ((v T).1 - (v 0).1)

def Acoord (e : ℂ) (T : ℝ≥0) (v : JointPath) : ℝ :=
  ∫ s in (0 : ℝ)..(T : ℝ), Force2.bDir e (v s.toNNReal).2

def D5 : Prop :=
  (∀ T : ℝ≥0, (rootLaw.map (seg T)).map (reverseRootSegment T) = rootLaw.map (seg T)) ∧
  (∀ (e : ℂ) (T : ℝ≥0), rootLaw.map (fun v => (Dcoord e T v, Acoord e T v)) =
    rootLaw.map (fun v => (-Dcoord e T v, Acoord e T v)))

theorem measurable_bDir (e : ℂ) : Measurable (Force2.bDir e) := by
  have hs : Measurable (fun η : Conf => Force2.S η) :=
    (Lp.stronglyMeasurable Force2.S).measurable
  have hC : Continuous (fun z : ℂ => inner ℝ e (-starRingEnd ℂ z)) := by fun_prop
  exact hC.measurable.comp hs

private theorem measurable_forceEval (e : ℂ) :
    Measurable (fun p : JointPath × ℝ => Force2.bDir e (p.1 p.2.toNNReal).2) :=
  (measurable_bDir e).comp (continuous_fst.eval (continuous_real_toNNReal.comp continuous_snd)).snd.measurable

theorem measurable_Dcoord (e : ℂ) (T : ℝ≥0) : Measurable (Dcoord e T) :=
  (continuous_const.inner
    ((continuous_eval_const T).fst.sub (continuous_eval_const 0).fst)).measurable

theorem measurable_Acoord (e : ℂ) (T : ℝ≥0) : Measurable (Acoord e T) := by
  have hm := ((measurable_forceEval e).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) (T : ℝ)))).measurable
  convert hm using 1
  funext w
  exact intervalIntegral.integral_of_le T.coe_nonneg

private def clipTime (T : ℝ≥0) (s : ℝ) : Icc (0 : ℝ≥0) T :=
  ⟨min s.toNNReal T, zero_le, min_le_right _ _⟩

private theorem continuous_clipTime (T : ℝ≥0) : Continuous (clipTime T) :=
  (continuous_real_toNNReal.min continuous_const).subtype_mk _

private theorem clipTime_of_le {T : ℝ≥0} {s : ℝ} (hs : s ≤ T) :
    (clipTime T s).val = s.toNNReal := by
  exact min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs)

private theorem clipTime_reflect {T : ℝ≥0} {s : ℝ} (h₀ : 0 ≤ s) (hT : s ≤ T) :
    reflectTime (clipTime T s) = clipTime T (T - s) := by
  apply Subtype.ext
  change T - (clipTime T s).val = (clipTime T ((T : ℝ) - s)).val
  rw [clipTime_of_le hT, clipTime_of_le (sub_le_self _ h₀)]
  apply NNReal.eq
  rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr hT), Real.coe_toNNReal _ h₀,
    Real.coe_toNNReal _ (sub_nonneg.mpr hT)]

private def segD (e : ℂ) (T : ℝ≥0) (v : Segment T) : ℝ :=
  inner ℝ e ((v (endTime T)).1 - (v (startTime T)).1)

private def segA (e : ℂ) (T : ℝ≥0) (v : Segment T) : ℝ :=
  ∫ s in (0 : ℝ)..(T : ℝ), Force2.bDir e (v (clipTime T s)).2

private theorem measurable_segD (e : ℂ) (T : ℝ≥0) : Measurable (segD e T) :=
  (continuous_const.inner ((continuous_eval_const (endTime T)).fst.sub
    (continuous_eval_const (startTime T)).fst)).measurable

private theorem measurable_segA (e : ℂ) (T : ℝ≥0) : Measurable (segA e T) := by
  have hm : Measurable (fun p : Segment T × ℝ => Force2.bDir e (p.1 (clipTime T p.2)).2) :=
    (measurable_bDir e).comp
      (continuous_fst.eval ((continuous_clipTime T).comp continuous_snd)).snd.measurable
  have hi := (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) (T : ℝ)))).measurable
  convert hi using 1
  funext w
  exact intervalIntegral.integral_of_le T.coe_nonneg

private theorem segD_seg (e : ℂ) (T : ℝ≥0) (w : JointPath) : segD e T (seg T w) = Dcoord e T w :=
  rfl

private theorem segA_seg (e : ℂ) (T : ℝ≥0) (w : JointPath) : segA e T (seg T w) = Acoord e T w := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le T.coe_nonneg] at hs
  change Force2.bDir e (w (clipTime T s).val).2 = Force2.bDir e (w s.toNNReal).2
  rw [clipTime_of_le hs.2]

private theorem segD_reverse (e : ℂ) (T : ℝ≥0) (v : Segment T) :
    segD e T (reverseRootSegment T v) = -segD e T v := by
  have h₀ : reflectTime (startTime T) = endTime T := Subtype.ext (tsub_zero T)
  have hT : reflectTime (endTime T) = startTime T := Subtype.ext (tsub_self T)
  change inner ℝ e (((v (reflectTime (endTime T))).1 - (v (endTime T)).1) -
    ((v (reflectTime (startTime T))).1 - (v (endTime T)).1)) = _
  rw [h₀, hT, sub_self, sub_zero, segD, ← inner_neg_right]
  congr 1
  abel

private theorem segA_reverse (e : ℂ) (T : ℝ≥0) (v : Segment T) :
    segA e T (reverseRootSegment T v) = segA e T v := by
  let g (s : ℝ) := Force2.bDir e (v (clipTime T s)).2
  calc
    _ = ∫ s in (0 : ℝ)..(T : ℝ), g ((T : ℝ) - s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le T.coe_nonneg] at hs
      change Force2.bDir e (v (reflectTime (clipTime T s))).2 =
        Force2.bDir e (v (clipTime T ((T : ℝ)-s))).2
      rw [clipTime_reflect hs.1 hs.2]
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left g (T : ℝ), sub_self, sub_zero]
      rfl

/-- Reflection preserves the integrated force and negates the endpoint displacement. -/
theorem rooted_pair_reversal (hMarked : competitor TaggedForm.markedForm Qgin) (e : ℂ) (T : ℝ≥0) :
    rootLaw.map (fun w => (Dcoord e T w, Acoord e T w)) =
      rootLaw.map (fun w => (-Dcoord e T w, Acoord e T w)) := by
  let f (v : Segment T) := (segD e T v, segA e T v)
  have hf : Measurable f := (measurable_segD e T).prodMk (measurable_segA e T)
  have h := congrArg (Measure.map f) (rooted_segment_reversal hMarked T)
  rw [Measure.map_map hf (measurable_reverseRootSegment T),
    Measure.map_map (hf.comp (measurable_reverseRootSegment T)) (measurable_seg T),
    Measure.map_map hf (measurable_seg T)] at h
  have hpos : f ∘ seg T = (fun w => (Dcoord e T w, Acoord e T w)) := by
    funext w
    exact Prod.ext (segD_seg e T w) (segA_seg e T w)
  have hneg : (f ∘ reverseRootSegment T) ∘ seg T =
      (fun w => (-Dcoord e T w, Acoord e T w)) := by
    funext w
    change (segD e T (reverseRootSegment T (seg T w)), segA e T (reverseRootSegment T (seg T w))) = _
    rw [segD_reverse, segA_reverse, segD_seg, segA_seg]
  rw [hpos, hneg] at h
  exact h.symm

private theorem ae_intervalIntegrable_of_stationary (hMarked : competitor TaggedForm.markedForm Qgin)
    (T : ℝ≥0) {g : Conf → ℝ} (hg : Measurable g) (hi : Integrable g palmLaw) :
    ∀ᵐ v ∂rootLaw, IntervalIntegrable (fun s : ℝ => g (v s.toNNReal).2) volume 0 T := by
  let tLaw := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  let : IsFiniteMeasure tLaw := ⟨by simp [tLaw, Real.volume_Ioc]⟩
  let G (p : ℝ × JointPath) := g (p.2 p.1.toNNReal).2
  have hm : Measurable G :=
    hg.comp (continuous_snd.eval (continuous_real_toNNReal.comp continuous_fst)).snd.measurable
  have hstat (s : ℝ) :
      MeasurePreserving (fun v : JointPath => (v s.toNNReal).2) rootLaw palmLaw :=
    ⟨(ContinuousMap.measurable_eval s.toNNReal).snd, rootLaw_stationary hMarked _⟩
  have hprod : Integrable G (tLaw.prod rootLaw) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun s => (hstat s).integrable_comp_of_integrable hi, ?_⟩
    have he (s : ℝ) :
        (∫ v, ‖G (s, v)‖ ∂rootLaw) = ∫ η, ‖g η‖ ∂palmLaw :=
      calc
        _ = ∫ η, ‖g η‖ ∂rootLaw.map (fun v : JointPath => (v s.toNNReal).2) := by
          apply Eq.symm
          apply integral_map (hstat s).measurable.aemeasurable
          rw [(hstat s).map_eq]
          exact hi.norm.aestronglyMeasurable
        _ = _ := by rw [(hstat s).map_eq]
    simp only [he]
    exact integrable_const _
  filter_upwards [hprod.prod_left_ae] with v hv
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr hv

theorem ae_force_intervalIntegrable (hMarked : competitor TaggedForm.markedForm Qgin)
    (e : ℂ) (T : ℝ≥0) :
    ∀ᵐ v ∂rootLaw, IntervalIntegrable
      (fun s : ℝ => Force2.bDir e (v s.toNNReal).2) volume 0 T :=
  ae_intervalIntegrable_of_stationary hMarked T (measurable_bDir e)
    ((Force2.bDir_memLp e).integrable one_le_two)

theorem ae_force_sq_intervalIntegrable (hMarked : competitor TaggedForm.markedForm Qgin)
    (e : ℂ) (T : ℝ≥0) :
    ∀ᵐ v ∂rootLaw, IntervalIntegrable
      (fun s : ℝ => (Force2.bDir e (v s.toNNReal).2) ^ 2) volume 0 T := by
  let g : Conf → ℝ := fun η => (Force2.bDir e η) ^ 2
  have hm : Measurable g := by
    simpa only [g, pow_two] using (measurable_bDir e).fun_mul (measurable_bDir e)
  have hi : Integrable g palmLaw := MemLp.integrable_sq (Force2.bDir_memLp e)
  exact ae_intervalIntegrable_of_stationary hMarked T (g := g) hm hi

theorem ginInf_rootedPathReversal_dep (hMarked : competitor TaggedForm.markedForm Qgin) : D5 :=
  ⟨rooted_segment_reversal hMarked, rooted_pair_reversal hMarked⟩

end Ginibre.Dyn.RootedReversal
