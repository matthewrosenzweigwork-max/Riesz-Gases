import Ginibre.Dyn.RootLaw

/-! # The rooted vector segment law

The time shift is performed in the uncentered Campbell window. Its visited
state law is dominated by the Campbell measure, so the centered-row
factorization may be applied there.
-/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace Ginibre.Dyn.SegmentLaw

open GinibrePalm (palmLaw)
open Ginibre.Dirichlet.DiffusionUniqueness (competitor)
open Ginibre.Dirichlet.DiffusionReversal (shift seg measurable_seg)
open CoupledCoordinates (M tagMeasure)
open CoupledInvariance (Pxy_shiftLaw)
open JointCovariance (JointPath rootPath measurable_rootPath centerKernel
  centerKernel_apply rootKernel ae_centerKernel_eq_rootKernel tagMeasure_unitBall)
open JointCoupledIdentification (Pxy)
open MarkedCounted (Qgin)
open RootLaw (countedWindow countedWindow_eq diskWeight endpoint_weight_removal
  initial_weightedJoint lintegral_diskWeight measurable_diskWeight rootLaw
  rootLaw_stationary weightedJoint weightedJoint_eval_le)
open TaggedCore (Lab Γ)

private theorem measurable_shift_joint (s : ℝ≥0) :
    Measurable (shift (X := Lab) s) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval (s + t)

/-- Center the whole future at the tag position at the splitting time. -/
def centeredFuture (s : ℝ≥0) : JointPath → JointPath := rootPath ∘ shift s

theorem measurable_centeredFuture (s : ℝ≥0) : Measurable (centeredFuture s) :=
  measurable_rootPath.comp (measurable_shift_joint s)

theorem centeredFuture_rootPath (s : ℝ≥0) (w : JointPath) :
    centeredFuture s (rootPath w) = centeredFuture s w := by
  apply ContinuousMap.ext
  intro t
  change (((w (s+t)).1 - (w 0).1) - ((w (s+0)).1 - (w 0).1), (w (s+t)).2) =
    ((w (s+t)).1 - (w (s+0)).1, (w (s+t)).2)
  rw [sub_sub_sub_cancel_right]

/-- Markov reduction of the shifted uncentered window to the visited-state mixture. -/
theorem weightedJoint_shift (hMarked : competitor TaggedForm.markedForm Qgin)
    (h : ℂ → ℝ≥0∞) (s : ℝ≥0) :
    (weightedJoint h).map (shift s) =
      ((weightedJoint h).map (fun w : JointPath => w s)).bind Pxy := by
  ext A hA
  have hs := measurable_shift_joint s
  have he := ContinuousMap.measurable_eval (Y := Lab) s
  have hk := Pxy.measurable_coe hA
  have hw : Measurable (fun w : JointPath => Pxy (w s) A) := hk.comp he
  rw [Measure.map_apply hs hA, Measure.bind_apply hA Pxy.aemeasurable, lintegral_map hk he,
    weightedJoint, Measure.bind_apply (hs hA) Pxy.aemeasurable,
    Measure.lintegral_bind Pxy.aemeasurable hw.aemeasurable]
  have hrow := Pxy_shiftLaw hMarked s A hA
  exact lintegral_congr_ae ((withDensity_absolutelyContinuous _ _).ae_le hrow)

/-- Centering any normalized initial tag window gives the same rooted law. -/
theorem weightedJoint_map_rootPath (hMarked : competitor TaggedForm.markedForm Qgin)
    {h : ℂ → ℝ≥0∞} (hh : Measurable h) (hn : ∫⁻ x, h x ∂tagMeasure = 1) :
    (weightedJoint h).map rootPath = rootLaw := by
  rw [← initial_weightedJoint hMarked hh]
  exact endpoint_weight_removal hMarked 0 hh hn

private theorem weightedJoint_environment (hMarked : competitor TaggedForm.markedForm Qgin)
    {h : ℂ → ℝ≥0∞} (hh : Measurable h) (hn : ∫⁻ x, h x ∂tagMeasure = 1) (s : ℝ≥0) :
    ((weightedJoint h).map (fun w : JointPath => w s)).map Prod.snd = palmLaw := by
  have he := ContinuousMap.measurable_eval (Y := Lab) s
  rw [Measure.map_map measurable_snd he, ← rootLaw_stationary hMarked s,
    ← weightedJoint_map_rootPath hMarked hh hn, Measure.map_map he.snd measurable_rootPath]
  rfl

/-- The centered future of a bounded normalized uncentered window is the rooted law. -/
theorem weightedJoint_centeredFuture (hMarked : competitor TaggedForm.markedForm Qgin)
    {h : ℂ → ℝ≥0∞} {C : ℝ≥0∞} (hh : Measurable h) (hn : ∫⁻ x, h x ∂tagMeasure = 1)
    (hC : ∀ x, h x ≤ C) (s : ℝ≥0) :
    (weightedJoint h).map (centeredFuture s) = rootLaw := by
  let m := (weightedJoint h).map (fun w : JointPath => w s)
  have hm : m ≪ M := Measure.absolutelyContinuous_of_le_smul
    (weightedJoint_eval_le hMarked hC s)
  have hrow : ∀ᵐ q ∂m, centerKernel q = rootKernel q.2 :=
    hm.ae_le (ae_centerKernel_eq_rootKernel hMarked)
  rw [centeredFuture, ← Measure.map_map measurable_rootPath (measurable_shift_joint s),
    weightedJoint_shift hMarked]
  change (m.bind Pxy).map rootPath = rootLaw
  calc
    _ = m.bind centerKernel := by
      ext A hA
      rw [Measure.map_apply measurable_rootPath hA,
        Measure.bind_apply (measurable_rootPath hA) Pxy.aemeasurable,
        Measure.bind_apply hA centerKernel.aemeasurable]
      exact lintegral_congr fun q => by
        rw [centerKernel_apply, Measure.map_apply measurable_rootPath hA]
    _ = m.bind (fun q => rootKernel q.2) := Measure.bind_congr_right hrow
    _ = (m.map Prod.snd).bind rootKernel := by
      ext A hA
      have hk := rootKernel.measurable_coe hA
      have hcomp : Measurable (fun q : Lab => rootKernel q.2) :=
        rootKernel.measurable.comp measurable_snd
      rw [Measure.bind_apply hA hcomp.aemeasurable,
        Measure.bind_apply hA rootKernel.aemeasurable, lintegral_map hk measurable_snd]
    _ = rootLaw := by rw [weightedJoint_environment hMarked hh hn s]; rfl

/-- The physical uncentered counted window has the same centered future law. -/
theorem physical_window_centeredFuture (hMarked : competitor TaggedForm.markedForm Qgin)
    {B : Set ℂ} (hB : MeasurableSet B) (hp : tagMeasure B ≠ 0) (ht : tagMeasure B ≠ ⊤)
    (s : ℝ≥0) :
    ((tagMeasure B)⁻¹ • (Γ.restrict (Prod.fst ⁻¹' B)).bind
      (Qgin.map JointCoupledIdentification.PI)).map (centeredFuture s) = rootLaw := by
  rw [RootLaw.physical_window_projection hB]
  apply weightedJoint_centeredFuture hMarked (measurable_diskWeight hB)
    (lintegral_diskWeight hB hp ht) (C := (tagMeasure B)⁻¹) (s := s)
  intro x
  by_cases hx : x ∈ B <;> simp [diskWeight, hx]

/-- The whole centered future under the rooted probability has the same law. -/
theorem rootLaw_centeredFuture (hMarked : competitor TaggedForm.markedForm Qgin) (s : ℝ≥0) :
    rootLaw.map (centeredFuture s) = rootLaw := by
  let B := Metric.ball (0 : ℂ) 1
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hp : tagMeasure B ≠ 0 := by simp [B, tagMeasure_unitBall]
  have ht : tagMeasure B ≠ ⊤ := by simp [B, tagMeasure_unitBall]
  have hh := measurable_diskWeight hB
  have hn := lintegral_diskWeight hB hp ht
  have hc : ∀ x, diskWeight B x ≤ 1 := by
    intro x
    by_cases hx : x ∈ B <;> simp [diskWeight, hx, B, tagMeasure_unitBall]
  calc
    _ = (weightedJoint (diskWeight B)).map (centeredFuture s ∘ rootPath) := by
      rw [← Measure.map_map (measurable_centeredFuture s) measurable_rootPath,
        weightedJoint_map_rootPath hMarked hh hn]
    _ = (weightedJoint (diskWeight B)).map (centeredFuture s) := by
      rw [show centeredFuture s ∘ rootPath = centeredFuture s from
        funext (centeredFuture_rootPath s)]
    _ = rootLaw := weightedJoint_centeredFuture hMarked hh hn hc s

/-- Equality of the full forward segment distributions, for any horizon. -/
theorem rootLaw_centeredSegment (hMarked : competitor TaggedForm.markedForm Qgin)
    (s T : ℝ≥0) :
    rootLaw.map (seg T ∘ centeredFuture s) = rootLaw.map (seg T) := by
  rw [← Measure.map_map (measurable_seg T) (measurable_centeredFuture s),
    rootLaw_centeredFuture hMarked s]

/-- Vector displacement in the Borel space of complex numbers. -/
def disp (s t : ℝ≥0) (w : JointPath) : ℂ := (w t).1 - (w s).1

theorem measurable_disp (s t : ℝ≥0) : Measurable (disp s t) :=
  ((ContinuousMap.measurable_eval t).fst).sub ((ContinuousMap.measurable_eval s).fst)

/-- The counted unit-window law in the frozen dE5 statement. -/
def root : Measure JointPath := countedWindow (Metric.ball (0 : ℂ) 1)

theorem root_eq_rootLaw (hMarked : competitor TaggedForm.markedForm Qgin) : root = rootLaw :=
  countedWindow_eq hMarked Metric.isOpen_ball.measurableSet
    (by simp [tagMeasure_unitBall]) (by simp [tagMeasure_unitBall])

theorem root_centeredSegment (hMarked : competitor TaggedForm.markedForm Qgin) (s T : ℝ≥0) :
    root.map (seg T ∘ centeredFuture s) = root.map (seg T) := by
  rw [root_eq_rootLaw hMarked]
  exact rootLaw_centeredSegment hMarked s T

def E5 : Prop :=
  ∀ s t : ℝ≥0, s ≤ t → root.map (disp s t) = root.map (disp 0 (t-s))

theorem ginInf_segmentLaw_dep (hMarked : competitor TaggedForm.markedForm Qgin) : E5 := by
  intro s t hst
  rw [root_eq_rootLaw hMarked]
  let evalDisp (w : JointPath) : ℂ := (w (t-s)).1
  have he : Measurable evalDisp := (ContinuousMap.measurable_eval (t-s)).fst
  have hle : evalDisp ∘ centeredFuture s = disp s t := by
    funext w
    change (w (s+(t-s))).1 - (w (s+0)).1 = (w t).1 - (w s).1
    rw [add_tsub_cancel_of_le hst, add_zero]
  have hre : evalDisp ∘ centeredFuture 0 = disp 0 (t-s) := by
    funext w
    change (w (0+(t-s))).1 - (w (0+0)).1 = (w (t-s)).1 - (w 0).1
    rw [zero_add, zero_add]
  rw [← hle, ← hre, ← Measure.map_map he (measurable_centeredFuture s),
    ← Measure.map_map he (measurable_centeredFuture 0),
    rootLaw_centeredFuture hMarked s, rootLaw_centeredFuture hMarked 0]

end Ginibre.Dyn.SegmentLaw
