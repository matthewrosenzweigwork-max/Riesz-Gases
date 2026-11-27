import Ginibre.Fluct.T2CyclicEnergy
import Ginibre.Fluct.T2QuarticPositive
import Ginibre.Fluct.T2WeakCorrection
import Ginibre.Fluct.PalmP2
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Marked ordered charts for the ordinary Palm graph

The retained-chain argument uses the closed Palm derivative slots. On the
smooth core their laboratory expressions can be computed before taking graph
limits. Finite tuple manipulations below retain multiplicities.
-/

noncomputable section

namespace Ginibre.Fluct.T2

open MeasureTheory Set Filter Metric Topology
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell
open Ginibre.Dyn Ginibre.Dyn.SectorLift Ginibre.Dyn.HamzaCarrier
open Ginibre.Fluct.T2.Core
open scoped ProbabilityTheory ENNReal NNReal Topology RealInnerProductSpace Convex ContDiff Convolution

private theorem erase_reinsert_mark {n : ℕ} (ζ : Conf) (x : Fin (n+1) → ℂ)
    (i : Fin (n+1)) :
    eraseAt (reinsert (ζ,x)) (x i) =
      Ginibre.Core.Dict.addConf ζ (ofTuple (x ∘ i.succAbove)) := by
  let η := Ginibre.Core.Dict.addConf ζ (ofTuple (x ∘ i.succAbove))
  have h : (reinsert (ζ,x)).toMeasure = η.toMeasure + Measure.dirac (x i) := by
    simp only [reinsert, η, Ginibre.Core.Dict.addConf_toMeasure, ofTuple_toMeasure,
      Ginibre.Finite.conf, Function.comp_apply]
    rw [Fin.sum_univ_succAbove (fun j => Measure.dirac (x j)) i]
    ac_rfl
  have hi : 1 ≤ (reinsert (ζ,x)).toMeasure {x i} := by
    rw [h, Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  apply Conf.ext
  have hc := congrArg (fun Q : Measure ℂ => Q - Measure.dirac (x i))
    ((eraseAt_add (reinsert (ζ,x)) (x i) hi).symm.trans h)
  simpa only [Measure.add_sub_cancel] using hc

/-- The marked chart on a raw Palm function and a fixed exterior. -/
def rawMarkedChart {m : ℕ} (e : ℂ) (g : Conf → ℝ) (ζ : Conf) (i : Fin m)
    (x : Fin m → ℂ) : ℝ :=
  inner ℝ e (x i) + g (rootedAt (reinsert (ζ,x)) (x i))

private theorem shift_addConf_chart (a : ℂ) (ζ η : Conf) :
    GinibrePalm.shift a (Ginibre.Core.Dict.addConf ζ η) =
      Ginibre.Core.Dict.addConf (GinibrePalm.shift a ζ) (GinibrePalm.shift a η) := by
  apply Conf.ext
  simp only [Ginibre.Core.Dict.addConf_toMeasure, GinibrePalm.shift_toMeasure]
  exact Measure.map_add _ _ (measurable_add_const a)

/-- A translation by at most the available buffer preserves local equality
between two counting measures inside the translated observation radius. -/
private theorem restrict_shift_chart {A B : ℝ} {a : ℂ} {ζ η : Conf}
    (hAB : A + ‖a‖ ≤ B)
    (h : ζ.toMeasure.restrict (ball 0 B) = η.toMeasure.restrict (ball 0 B)) :
    (GinibrePalm.shift a ζ).toMeasure.restrict (ball 0 A) =
      (GinibrePalm.shift a η).toMeasure.restrict (ball 0 A) := by
  ext S hS
  have hmeas : MeasurableSet ((fun z : ℂ => z+a) ⁻¹' (S ∩ ball 0 A)) :=
    (measurable_add_const a) (hS.inter Metric.isOpen_ball.measurableSet)
  have hsub : (fun z : ℂ => z+a) ⁻¹' (S ∩ ball 0 A) ⊆ ball 0 B := by
    intro z hz
    have hz' : ‖z+a‖ < A := by simpa only [Metric.mem_ball, dist_zero_right] using hz.2
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖z‖ ≤ ‖z+a‖ + ‖a‖ := by
           simpa only [add_sub_cancel_right] using norm_sub_le (z+a) a
         _ < A + ‖a‖ := by linarith
         _ ≤ B := hAB
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS, GinibrePalm.shift_toMeasure,
    GinibrePalm.shift_toMeasure, Measure.map_apply (measurable_add_const a)
      (hS.inter Metric.isOpen_ball.measurableSet), Measure.map_apply (measurable_add_const a)
      (hS.inter Metric.isOpen_ball.measurableSet)]
  have he := congrArg (fun M : Measure ℂ => M ((fun z : ℂ => z+a) ⁻¹' (S ∩ ball 0 A))) h
  rwa [Measure.restrict_apply hmeas, Measure.restrict_apply hmeas, inter_eq_left.mpr hsub] at he

/-- Every raw sector function is smooth in the laboratory marked chart.
At each tuple a finite buffer of the fixed exterior suffices. -/
theorem rawMarkedChart_contDiffAt {m : ℕ} {g : Conf → ℝ}
    (hg : g ∈ Ginibre.Core.Csector) (e : ℂ) (ζ : Conf) (i : Fin m) (x : Fin m → ℂ) :
    ContDiffAt ℝ ∞ (rawMarkedChart e g ζ i) x := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨A, hA⟩ := hg.2.1
    let b := A + ‖x i‖ + 1
    obtain ⟨k, w, hw⟩ := Ginibre.Core.exists_tuple_restrict ζ 0 b
    let v (y : Fin (n+1) → ℂ) : Fin (k+n) → ℂ :=
      Fin.append (fun j => w j - y i) (fun j => y (i.succAbove j) - y i)
    have hv : ContDiff ℝ ∞ v := by
      apply contDiff_pi.mpr
      intro j
      refine Fin.addCases (fun t => ?_) (fun t => ?_) j
      · simpa only [v, Fin.append_left] using (contDiff_const.sub (contDiff_apply ℝ ℂ i) :
          ContDiff ℝ ∞ (fun y : Fin (n+1) → ℂ => w t - y i))
      · simpa only [v, Fin.append_right] using
          ((contDiff_apply ℝ ℂ (i.succAbove t)).sub (contDiff_apply ℝ ℂ i))
    have he : ContDiff ℝ ∞ (fun y : Fin (n+1) → ℂ => inner ℝ e (y i)) := by
      exact (innerSL ℝ e).contDiff.comp (contDiff_apply ℝ ℂ i)
    apply (he.add ((hg.2.2 (k+n)).comp hv)).contDiffAt.congr_of_eventuallyEq
    have hn : ∀ᶠ y : Fin (n+1) → ℂ in 𝓝 x, ‖y i‖ < ‖x i‖ + 1 :=
      ((continuous_apply i).norm.continuousAt.tendsto.eventually
        (gt_mem_nhds (lt_add_one _)))
    filter_upwards [hn] with y hy
    change inner ℝ e (y i) + g (GinibrePalm.shift (-y i) (eraseAt (reinsert (ζ,y)) (y i))) =
      inner ℝ e (y i) + g (ofTuple (v y))
    rw [erase_reinsert_mark, shift_addConf_chart]
    change _ = inner ℝ e (y i) +
      g (ofTuple (Fin.append (fun j => w j-y i) (fun j => y (i.succAbove j)-y i)))
    rw [Ginibre.Core.Dict.ofTuple_append]
    congr 1
    apply hA
    rw [Ginibre.Core.Dict.addConf_toMeasure, Ginibre.Core.Dict.addConf_toMeasure,
      Measure.restrict_add, Measure.restrict_add, Ginibre.Core.shift_ofTuple]
    have hfin : ζ.toMeasure.restrict (ball 0 b) =
        (ofTuple w).toMeasure.restrict (ball 0 b) := by
      rw [ofTuple_toMeasure, ← hw, Measure.restrict_restrict Metric.isOpen_ball.measurableSet, inter_self]
    have h := restrict_shift_chart (a := -y i) (show A + ‖-y i‖ ≤ b by
      rw [norm_neg]; dsimp [b]; linarith) hfin
    rw [Ginibre.Core.shift_ofTuple] at h
    simpa only [v, sub_eq_add_neg, Function.comp_apply] using
      congrArg (fun Q => Q + (ofTuple (fun j : Fin n => y (i.succAbove j) + -y i)).toMeasure.restrict (ball 0 A))
        h


private theorem chart_mark_translation {n : ℕ} (ζ : Conf) (x : Fin (n+1) → ℂ)
    (i : Fin (n+1)) (h : ℂ) :
    rootedAt (reinsert (ζ,x + Pi.single i h)) ((x + Pi.single i h : Fin (n+1) → ℂ) i) =
      GinibrePalm.shift (-h) (rootedAt (reinsert (ζ,x)) (x i)) := by
  classical
  have hs : (x + Pi.single i h) ∘ i.succAbove = x ∘ i.succAbove := by
    funext j
    simp
  simp only [rootedAt, erase_reinsert_mark, hs]
  simp only [Pi.add_apply, Pi.single_eq_same, GinibrePalm.shift_shift]
  congr 1
  abel

private theorem chart_other_translation {n : ℕ} (ζ : Conf) (x : Fin (n+1) → ℂ)
    {i j : Fin (n+1)} (hij : j ≠ i) (h : ℂ) :
    rootedAt (reinsert (ζ,x + Pi.single j h)) ((x + Pi.single j h : Fin (n+1) → ℂ) i) =
      GinInst.kin.move (rootedAt (reinsert (ζ,x)) (x i), x j - x i) h := by
  classical
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
  have hs : (x + Pi.single (i.succAbove k) h) ∘ i.succAbove =
      x ∘ i.succAbove + Pi.single k h := by
    funext l
    by_cases hl : l = k
    · subst l
      simp
    · simp [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne (fun he => hl (Fin.succAbove_right_inj.mp he))]
  simp only [rootedAt, erase_reinsert_mark, hs]
  simp only [Pi.add_apply, Pi.single_eq_of_ne hij.symm, add_zero]
  rw [← UnmarkedCore.move_eq_chart ζ (x ∘ i.succAbove) k h]
  exact GinInst.ginLabHyp.move_equiv (-x i) (_,x (i.succAbove k)) h

open private hasGradientAt_move measurable_gradient_family from Ginibre.Dyn.UnmarkedCore

private theorem chart_diff_translation {g : Conf → ℝ}
    (hg : g ∈ Ginibre.Core.Csector) (η : Conf) :
    DifferentiableAt ℝ (fun h : ℂ => g (GinibrePalm.shift h η)) 0 := by
  let p (h : ℂ) : Fin 1 → ℂ := fun _ => -h
  have hp : Differentiable ℝ p := by
    apply differentiable_pi.mpr
    intro j
    exact (differentiable_id.neg : Differentiable ℝ (fun h : ℂ => -h))
  have hd := (rawMarkedChart_contDiffAt hg 0 η 0 (p 0)).differentiableAt (by simp)
  refine (hd.comp 0 hp.differentiableAt).congr_of_eventuallyEq (Eventually.of_forall fun h => ?_)
  have hempty : (ofTuple ((p h) ∘ (0 : Fin 1).succAbove)).toMeasure = 0 := by
    simp [ofTuple_toMeasure, Ginibre.Finite.conf]
  have hres : Ginibre.Core.Dict.addConf η (ofTuple ((p h) ∘ (0 : Fin 1).succAbove)) = η := by
    apply Conf.ext
    rw [Ginibre.Core.Dict.addConf_toMeasure, hempty, add_zero]
  change g (GinibrePalm.shift h η) =
    inner ℝ 0 (p h 0) + g (GinibrePalm.shift (-(p h 0)) (eraseAt (reinsert (η,p h)) (p h 0)))
  rw [erase_reinsert_mark, hres]
  simp [p]

private theorem raw_chart_slot_gradient {n : ℕ} {g : Conf → ℝ} (hg : g ∈ Ginibre.Core.Csector)
    (e : ℂ) (ζ : Conf) (i j : Fin (n+1)) (x : Fin (n+1) → ℂ) :
    let η := rootedAt (reinsert (ζ,x)) (x i)
    gradient (fun h : ℂ => rawMarkedChart e g ζ i (x + Pi.single j h)) 0 =
      if j = i then e - GinInst.kin.D g η else GinInst.kin.grad g (η,x j-x i) := by
    classical
    let η := rootedAt (reinsert (ζ,x)) (x i)
    by_cases hij : j = i
    · subst j
      have hfun : (fun h : ℂ => rawMarkedChart e g ζ i (x + Pi.single i h)) =
          fun h => inner ℝ e (x i+h) + g (GinibrePalm.shift (-h) η) := by
        funext h
        unfold rawMarkedChart
        rw [chart_mark_translation]
        simp [η]
      rw [hfun]
      simp only [↓reduceIte]
      let L := InnerProductSpace.toDual ℝ ℂ
      have hg' : HasFDerivAt (fun h : ℂ => g (GinibrePalm.shift h η)) (L (GinInst.kin.D g η)) 0 := by
        change HasFDerivAt _ (L (L.symm _)) _
        rw [LinearIsometryEquiv.apply_symm_apply]
        exact (chart_diff_translation hg η).hasFDerivAt
      let N : ℂ →L[ℝ] ℂ := -ContinuousLinearMap.id ℝ ℂ
      have h0 : HasFDerivAt (fun h : ℂ => g (GinibrePalm.shift h η)) (L (GinInst.kin.D g η)) (N 0) := by
        simpa only [map_zero] using hg'
      have hm := h0.comp (0 : ℂ) N.hasFDerivAt
      have hlin : HasFDerivAt (fun h : ℂ => inner ℝ e (x i + h)) (L e) 0 := by
        convert (L e).hasFDerivAt.const_add (inner ℝ e (x i)) using 1
        funext h
        exact inner_add_right _ _ _
      have hs : HasFDerivAt (fun h : ℂ => g (GinibrePalm.shift (-h) η))
          (-(L (GinInst.kin.D g η))) 0 := by
        simpa only [neg_apply, ContinuousLinearMap.id_apply,
          Function.comp_def, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id, N] using hm
      change gradient (fun h : ℂ => inner ℝ e (x i+h) + g (GinibrePalm.shift (-h) η)) 0 =
        e - GinInst.kin.D g η
      have hsum : HasFDerivAt (fun h : ℂ => inner ℝ e (x i+h) + g (GinibrePalm.shift (-h) η))
          (L (e-GinInst.kin.D g η)) 0 := by
        rw [map_sub, sub_eq_add_neg]
        exact hlin.add hs
      exact hsum.hasGradientAt.gradient.trans (L.symm_apply_apply _)
    · have hfun : (fun h : ℂ => rawMarkedChart e g ζ i (x + Pi.single j h)) =
          fun h => inner ℝ e (x i) + g (GinInst.kin.move (η,x j-x i) h) := by
        funext h
        unfold rawMarkedChart
        rw [chart_other_translation ζ x hij]
        simp [Pi.single_eq_of_ne (Ne.symm hij), η]
      rw [hfun]
      simp only [hij, ↓reduceIte]
      have hg' := hasGradientAt_move hg (η,x j-x i)
      have hc : HasGradientAt (fun h : ℂ => inner ℝ e (x i) +
          g (GinInst.kin.move (η,x j-x i) h)) (GinInst.kin.grad g (η,x j-x i)) 0 := by
        simpa only [LinearIsometryEquiv.symm_apply_apply, UnmarkedCore.particleGrad] using
          (hg'.hasFDerivAt.const_add (inner ℝ e (x i))).hasGradientAt
      exact hc.gradient

/-- The mark slot has the linear tag derivative minus the common Palm
translation derivative. Every remaining slot differentiates its own centered
residual occurrence. -/
theorem rawMarkedChart_slots {m : ℕ} {g : Conf → ℝ} (hg : g ∈ Ginibre.Core.Csector)
    (e : ℂ) (ζ : Conf) (i j : Fin m) (x : Fin m → ℂ) :
    let η := rootedAt (reinsert (ζ,x)) (x i)
    slotGradient m (fderiv ℝ (rawMarkedChart e g ζ i) x) j =
      if j = i then e - GinInst.kin.D g η else GinInst.kin.grad g (η, x j - x i) := by
  classical
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hd := (rawMarkedChart_contDiffAt hg e ζ i x).differentiableAt (by simp)
    have hcoord : gradient (fun h : ℂ => rawMarkedChart e g ζ i (x + Pi.single j h)) 0 =
        slotGradient (n+1) (fderiv ℝ (rawMarkedChart e g ζ i) x) j := by
      unfold gradient
      rw [slotGradient_fderiv_coordinate hd j, LinearIsometryEquiv.symm_apply_apply]
    exact hcoord.symm.trans (raw_chart_slot_gradient hg e ζ i j x)

private theorem measurable_chartCommon {g : Conf → ℝ} (hg : g ∈ Ginibre.Core.Csector) :
    Measurable (GinInst.kin.D g) := by
  apply measurable_gradient_family (f := fun η h => g (GinibrePalm.shift h η))
  · intro h
    exact hg.1.comp (GinibrePalm.measurable_shift h)
  · intro η
    exact (chart_diff_translation hg η).hasFDerivAt.hasGradientAt

/-- Squared errors of the raw value and the two derivative slots on the
ordinary Palm graph. The last term integrates over residual occurrences. -/
def markedChartPalmError (g : Conf → ℝ) (u : D) (η : Conf) : ℝ≥0∞ :=
  ENNReal.ofReal (‖g η - RF.incl u η‖ ^ 2) +
  ENNReal.ofReal (‖GinInst.kin.D g η - common u η‖ ^ 2) +
  ∫⁻ z, ENNReal.ofReal (‖GinInst.kin.grad g (η,z) - occ u (η,z)‖ ^ 2) ∂η.toMeasure

private theorem measurable_markedChartPalmError {g : Conf → ℝ}
    (hg : g ∈ Ginibre.Core.Csector) (u : D) : Measurable (markedChartPalmError g u) := by
  have hv := (hg.1.sub (Lp.stronglyMeasurable (RF.incl u)).measurable).norm.pow_const 2
  have hD := ((measurable_chartCommon hg).sub (Lp.stronglyMeasurable (common u)).measurable).norm.pow_const 2
  have hz := ((UnmarkedCore.particleGrad_measurable hg).sub
    (Lp.stronglyMeasurable (occ u)).measurable).norm.pow_const 2
  exact (hv.ennreal_ofReal.add hD.ennreal_ofReal).add
    (hz.ennreal_ofReal.lintegral_kernel_prod_right' (κ := confKernel))

open private rawGraph_closure from Ginibre.Dyn.RelativeForm

private theorem chart_sq_error_lintegral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {M : Measure α} {f : α → E} {v w : Lp E 2 M}
    (h : ∀ᵐ x ∂M, f x = v x) :
    (∫⁻ x, ENNReal.ofReal (‖f x - w x‖^2) ∂M) = ENNReal.ofReal (‖v-w‖^2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg (v-w)), ofReal_norm, ← Ginibre.Static.lintegral_enorm_sq_Lp]
  apply lintegral_congr_ae
  filter_upwards [h, Lp.coeFn_sub v w] with x hx hd
  change (v-w) x = v x - w x at hd
  rw [hx, hd, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem lintegral_markedChartPalmError {g : Conf → ℝ}
    (hg : g ∈ Ginibre.Core.Csector) (hL : Ginibre.Static.IsL2 ν νs (GinInst.kin.trialOf g))
    (u : D) :
    let z := (GinInst.kin.trialOf g).toH3 hL
    (∫⁻ η, markedChartPalmError g u η ∂ν) =
      ENNReal.ofReal (‖z.1 - RF.incl u‖ ^ 2) +
      ENNReal.ofReal (‖z.2.1 - common u‖ ^ 2) + ENNReal.ofReal (‖z.2.2 - occ u‖ ^ 2) := by
  let z := (GinInst.kin.trialOf g).toH3 hL
  have hv := (hg.1.sub (Lp.stronglyMeasurable (RF.incl u)).measurable).norm.pow_const 2
  have hD := ((measurable_chartCommon hg).sub (Lp.stronglyMeasurable (common u)).measurable).norm.pow_const 2
  have hz := ((UnmarkedCore.particleGrad_measurable hg).sub
    (Lp.stronglyMeasurable (occ u)).measurable).norm.pow_const 2
  let A (η : Conf) := ENNReal.ofReal (‖g η - RF.incl u η‖ ^ 2)
  let B (η : Conf) := ENNReal.ofReal (‖GinInst.kin.D g η - common u η‖ ^ 2)
  let C (q : Conf × ℂ) := ENNReal.ofReal (‖GinInst.kin.grad g q - occ u q‖ ^ 2)
  change (∫⁻ η, (A+B) η + GinInst.psum C η ∂ν) = _
  have hA : Measurable A := hv.ennreal_ofReal
  have hB : Measurable B := hD.ennreal_ofReal
  rw [lintegral_add_left (hA.add hB)]
  change (∫⁻ η, A η + B η ∂ν) + _ = _
  rw [lintegral_add_left hA, ← GinInst.ginMarkingId C hz.ennreal_ofReal]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (chart_sq_error_lintegral hL.1.coeFn_toLp.symm)
      (chart_sq_error_lintegral hL.2.1.coeFn_toLp.symm))
    (chart_sq_error_lintegral hL.2.2.coeFn_toLp.symm)

/-- A raw sector sequence can be chosen with summable squared error in all
three closed Palm graph slots. -/
theorem exists_markedChartPalm_approximation (u : D) :
    ∃ g : ℕ → Conf → ℝ, (∀ k, g k ∈ Ginibre.Core.Csector) ∧
      (∑' k, ∫⁻ η, markedChartPalmError (g k) u η ∂ν) < ⊤ := by
  let t := RelativeForm.tripleCLM u
  have ht : t ∈ closure (RelClosable.rawRelativeSectorGraph :
      Set (RelativeForm.V × RelativeForm.Der)) := by
    change t ∈ (RelClosable.rawRelativeSectorGraph.topologicalClosure :
      Set (RelativeForm.V × RelativeForm.Der))
    rw [rawGraph_closure]
    exact RelativeForm.triple_mem_graph u
  have hnear (k : ℕ) : ∃ z ∈ (RelClosable.rawRelativeSectorGraph :
      Set (RelativeForm.V × RelativeForm.Der)), dist z t < (1/2 : ℝ)^k := by
    obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp ht ((1/2 : ℝ)^k) (by positivity)
    exact ⟨z,hz,by rwa [dist_comm]⟩
  have hget (k : ℕ) : ∃ (g : Conf → ℝ) (_hg : g ∈ Ginibre.Core.Csector)
      (hL : Ginibre.Static.IsL2 ν νs (GinInst.kin.trialOf g)),
      ‖(GinInst.kin.trialOf g).toH3 hL - t‖ ≤ (1/2 : ℝ)^k := by
    obtain ⟨z,hz,hdist⟩ := hnear k
    have hz' : z ∈ Ginibre.Static.coreGraph ν νs Ginibre.Core.kinD Ginibre.Core.Csector := hz
    obtain ⟨_, ⟨g,hg,rfl⟩, hv, hd, hz⟩ := hz'
    obtain ⟨hv',hd',hz'⟩ := Ginibre.Core.kinD_trial_ae_eq g
    have hv := hv.trans hv'
    have hd := hd.trans hd'
    have hz := hz.trans hz'
    have hL : Ginibre.Static.IsL2 ν νs (GinInst.kin.trialOf g) :=
      ⟨(Lp.memLp z.1).ae_eq hv, (Lp.memLp z.2.1).ae_eq hd, (Lp.memLp z.2.2).ae_eq hz⟩
    have he : (GinInst.kin.trialOf g).toH3 hL = z :=
      Prod.ext (Lp.ext (hL.1.coeFn_toLp.trans hv.symm))
        (Prod.ext (Lp.ext (hL.2.1.coeFn_toLp.trans hd.symm)) (Lp.ext (hL.2.2.coeFn_toLp.trans hz.symm)))
    exact ⟨g,hg,hL,by rw [he]; exact (dist_eq_norm z t ▸ hdist).le⟩
  choose g hg hL hb using hget
  refine ⟨g,hg,?_⟩
  have hbound (k : ℕ) :
      (∫⁻ η, markedChartPalmError (g k) u η ∂ν) ≤
        ENNReal.ofReal (3 * ((1/4 : ℝ)^k)) := by
    rw [lintegral_markedChartPalmError (hg k) (hL k)]
    let z := (GinInst.kin.trialOf (g k)).toH3 (hL k) - t
    have h1 : ‖z.1‖ ≤ (1/2 : ℝ)^k := (norm_fst_le z).trans (hb k)
    have h2 : ‖z.2.1‖ ≤ (1/2 : ℝ)^k := (norm_fst_le z.2).trans ((norm_snd_le z).trans (hb k))
    have h3 : ‖z.2.2‖ ≤ (1/2 : ℝ)^k := (norm_snd_le z.2).trans ((norm_snd_le z).trans (hb k))
    change ENNReal.ofReal (‖z.1‖ ^ 2) + ENNReal.ofReal (‖z.2.1‖ ^ 2) +
      ENNReal.ofReal (‖z.2.2‖ ^ 2) ≤ _
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hsq : ((1/2 : ℝ)^k)^2 = (1/4 : ℝ)^k := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    linarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2,
       pow_le_pow_left₀ (norm_nonneg _) h3 2]
  refine (ENNReal.tsum_le_tsum hbound).trans_lt ?_
  have hv : Summable (fun n : ℕ => (3 : ℝ) * (1/4 : ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)).mul_left 3
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hv).symm.trans_lt ENNReal.ofReal_lt_top


open private erase_reinsert_toMeasure measurable_rootedAt from Ginibre.Fluct.T2CyclicEnergy

/-- Closed Palm derivative slots expressed in the Euclidean laboratory chart. -/
def sectionChartGradient {m : ℕ} (e : ℂ) (u : D) (ζ : Conf) (i : Fin m)
    (x : Fin m → ℂ) : TupleL2 m := by
  classical
  let η := rootedAt (reinsert (ζ,x)) (x i)
  exact WithLp.toLp 2 (fun j => if j = i then e - common u η else occ u (η,x j-x i))

/-- Closed Palm value expressed in the same marked laboratory chart. -/
def sectionChartValue {m : ℕ} (e : ℂ) (u : D) (ζ : Conf) (i : Fin m)
    (x : Fin m → ℂ) : ℝ :=
  markValue e u (x i) (reinsert (ζ,x))

private theorem chart_slot_error_sum_le {m : ℕ} (g : Conf → ℝ)
    (hg : g ∈ Ginibre.Core.Csector) (u : D) (ζ : Conf) (x : Fin m → ℂ) (i : Fin m) :
    let η := rootedAt (reinsert (ζ,x)) (x i)
    (∑ j ∈ Finset.univ.erase i,
      ENNReal.ofReal (‖GinInst.kin.grad g (η,x j-x i) - occ u (η,x j-x i)‖^2)) ≤
      ∫⁻ z, ENNReal.ofReal (‖GinInst.kin.grad g (η,z) - occ u (η,z)‖^2) ∂η.toMeasure := by
  classical
  let η := rootedAt (reinsert (ζ,x)) (x i)
  let f (z : ℂ) := ENNReal.ofReal (‖GinInst.kin.grad g (η,z) - occ u (η,z)‖^2)
  have hf : Measurable f :=
    ((((UnmarkedCore.particleGrad_measurable hg).sub (Lp.stronglyMeasurable (occ u)).measurable).comp
      (measurable_const.prodMk measurable_id)).norm.pow_const 2).ennreal_ofReal
  have ht := GinibrePalm.shift_toMeasure (-x i) (eraseAt (reinsert (ζ,x)) (x i))
  change η.toMeasure = _ at ht
  change (∑ j ∈ Finset.univ.erase i, f (x j-x i)) ≤ ∫⁻ z, f z ∂η.toMeasure
  rw [ht, lintegral_map hf (measurable_add_const _), erase_reinsert_toMeasure, lintegral_add_measure,
    lintegral_finsetSum_measure]
  simp only [lintegral_dirac, ← sub_eq_add_neg]
  exact le_add_self

private theorem chart_approximation_pointwise {m : ℕ} (g : Conf → ℝ)
    (hg : g ∈ Ginibre.Core.Csector) (e : ℂ) (u : D) (ζ : Conf) (x : Fin m → ℂ) (i : Fin m) :
    ENNReal.ofReal (‖rawMarkedChart e g ζ i x - sectionChartValue e u ζ i x‖^2) +
    ENNReal.ofReal
      (‖slotGradient m (fderiv ℝ (rawMarkedChart e g ζ i) x) - sectionChartGradient e u ζ i x‖^2) ≤
      markedChartPalmError g u (rootedAt (reinsert (ζ,x)) (x i)) := by
  classical
  let η := rootedAt (reinsert (ζ,x)) (x i)
  have hv : rawMarkedChart e g ζ i x - sectionChartValue e u ζ i x = g η - RF.incl u η := by
    unfold rawMarkedChart sectionChartValue markValue η rootedAt
    ring
  rw [hv, PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  let ψ (j : Fin m) := ENNReal.ofReal
    (‖(slotGradient m (fderiv ℝ (rawMarkedChart e g ζ i) x) - sectionChartGradient e u ζ i x) j‖^2)
  change ENNReal.ofReal (‖g η - RF.incl u η‖^2) + (∑ j, ψ j) ≤ _
  rw [← Finset.sum_erase_add Finset.univ ψ (Finset.mem_univ i), add_comm (∑ j ∈ _, ψ j), ← add_assoc]
  have hi : ψ i = ENNReal.ofReal (‖GinInst.kin.D g η - common u η‖^2) := by
    change ENNReal.ofReal (‖slotGradient m (fderiv ℝ (rawMarkedChart e g ζ i) x) i -
      sectionChartGradient e u ζ i x i‖ ^ 2) = _
    rw [rawMarkedChart_slots hg, ite_eq_left rfl]
    change ENNReal.ofReal (‖e - GinInst.kin.D g η - (if i = i then e - common u η else _)‖^2) = _
    rw [ite_eq_left rfl, show e - GinInst.kin.D g η - (e-common u η) = -(GinInst.kin.D g η-common u η) by abel,
      norm_neg]
  rw [hi]
  apply add_le_add_right
  calc
    _ = ∑ j ∈ Finset.univ.erase i,
      ENNReal.ofReal (‖GinInst.kin.grad g (η,x j-x i) - occ u (η,x j-x i)‖^2) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hji := Finset.ne_of_mem_erase hj
        change ENNReal.ofReal (‖slotGradient m (fderiv ℝ (rawMarkedChart e g ζ i) x) j -
          sectionChartGradient e u ζ i x j‖ ^ 2) = _
        rw [rawMarkedChart_slots hg, ite_eq_right hji]
        change ENNReal.ofReal (‖GinInst.kin.grad g (η,x j-x i) -
          (if j = i then e - common u η else occ u (η,x j-x i))‖ ^ 2) = _
        rw [ite_eq_right hji]
    _ ≤ _ := chart_slot_error_sum_le g hg u ζ x i

private theorem isOpen_distinctWindow_chart (R : ℕ+) (m : ℕ) : IsOpen (distinctWindow R m) := by
  have hwin : windowLabels (window R) m = ⋂ i : Fin m, (fun x : Fin m → ℂ => x i) ⁻¹' window R := by
    ext x
    simp [windowLabels]
  have ho : IsOpen (windowLabels (window R) m) := by
    rw [hwin]
    exact isOpen_iInter_of_finite fun i => Metric.isOpen_ball.preimage (continuous_apply i)
  exact ho.inter (Ginibre.Core.isOpen_injective m)

private theorem compactCover_of_isOpen_chart {E : Type*} [TopologicalSpace E]
    [LocallyCompactSpace E] [SecondCountableTopology E] {U : Set E} (hU : IsOpen U) :
    ∃ K : ℕ → Set E, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ U) ∧
      ∀ {L : Set E}, IsCompact L → L ⊆ U → ∃ n, L ⊆ K n := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let X := CompactExhaustion.choice U
  let K (n : ℕ) := Subtype.val '' X n
  refine ⟨K, fun n => (X.isCompact n).image continuous_subtype_val,
    fun n => by rintro _ ⟨x, _, rfl⟩; exact x.property, ?_⟩
  intro L hL hLU
  have hC : IsCompact ((Subtype.val : U → E) ⁻¹' L) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_eq_left.mpr hLU]
    exact hL
  obtain ⟨n, hn⟩ := X.exists_superset_of_isCompact hC
  exact ⟨n, fun x hx => ⟨⟨x,hLU hx⟩,hn hx,rfl⟩⟩

/-- Local graph convergence on every compact subset, on one conull set of
exteriors. The summability statement includes both the value and gradient errors. -/
theorem ae_chart_graph_approximation (R : ℕ+) (m : ℕ) (e : ℂ) (u : D) :
    ∀ᵐ ζ ∂(ordered R m).fst, ∀ i : Fin m, ∃ f : ℕ → (Fin m → ℂ) → ℝ,
      (∀ n, ContDiff ℝ ∞ (f n)) ∧
      ∀ K : Set (Fin m → ℂ), IsCompact K → K ⊆ distinctWindow R m →
        (∑' n, ∫⁻ x in K,
          ENNReal.ofReal (‖f n x - sectionChartValue e u ζ i x‖^2) +
          ENNReal.ofReal
            (‖slotGradient m (fderiv ℝ (f n) x) - sectionChartGradient e u ζ i x‖^2) ∂volume) < ⊤ := by
  obtain ⟨g,hg,hs⟩ := exists_markedChartPalm_approximation u
  obtain ⟨K,hK,hKU,hcover⟩ := compactCover_of_isOpen_chart (isOpen_distinctWindow_chart R m)
  have he (k : ℕ) : ∀ᵐ ζ ∂(ordered R m).fst,
      (∫⁻ x in K k, ∑' n, ∑ i : Fin m, markedChartPalmError (g n) u
         (rootedAt (reinsert (ζ,x)) (x i)) ∂volume) < ⊤ := by
    by_cases hne : (K k).Nonempty
    · exact ae_ordered_compact_error_summable R m (fun n => markedChartPalmError (g n) u)
        (fun n => measurable_markedChartPalmError (hg n) u) hs (hK k) hne (hKU k)
    · simp [Set.not_nonempty_iff_eq_empty.mp hne]
  filter_upwards [ae_all_iff.mpr he] with ζ hζ i
  refine ⟨fun n => rawMarkedChart e (g n) ζ i,
    fun n => contDiff_iff_contDiffAt.mpr (rawMarkedChart_contDiffAt (hg n) e ζ i), ?_⟩
  intro L hL hLU
  obtain ⟨k,hL'⟩ := hcover hL hLU
  let E (n : ℕ) (x : Fin m → ℂ) :=
    ∑ j : Fin m, markedChartPalmError (g n) u (rootedAt (reinsert (ζ,x)) (x j))
  have hEm (n : ℕ) : Measurable (E n) :=
    Finset.measurable_sum Finset.univ fun j _ => (measurable_markedChartPalmError (hg n) u).comp
      (measurable_rootedAt.comp (((measurable_reinsert m).comp (measurable_const.prodMk measurable_id)).prodMk
        (measurable_pi_apply j)))
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_)
    (show (∑' n, ∫⁻ x in K k, E n x ∂volume) < ⊤ by
      rw [← lintegral_tsum (fun n => (hEm n).aemeasurable)]
      exact hζ k)
  apply lintegral_mono' (Measure.restrict_mono hL' le_rfl)
  intro x
  apply (chart_approximation_pointwise (g n) (hg n) e u ζ x i).trans
  unfold E
  exact Finset.single_le_sum (f := fun j : Fin m => markedChartPalmError (g n) u
    (rootedAt (reinsert (ζ,x)) (x j))) (fun _ _ => bot_le) (Finset.mem_univ i)


private theorem vdmSq_pos_of_injective {m : ℕ} {x : Fin m → ℂ}
    (hx : Function.Injective x) : 0 < vdmSq x := by
  unfold vdmSq
  exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
    pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne (Finset.mem_filter.mp hj).2.ne))) 2

/-- A property of the ordered law holds on Lebesgue-a.e. distinct tuple
of almost every ordered exterior. -/
theorem ae_chart_volume_of_ordered (R : ℕ+) (m : ℕ)
    {P : Conf × (Fin m → ℂ) → Prop} (hP : ∀ᵐ p ∂ordered R m, P p) :
    ∀ᵐ ζ ∂(ordered R m).fst, ∀ᵐ x ∂(volume : Measure (Fin m → ℂ)).restrict (distinctWindow R m),
      P (ζ,x) := by
  let J := ordered R m
  let V := windowVolume R m
  let w := J.rnDeriv (J.fst.prod V)
  let : Fact (MeasurableSet (window R)) := ⟨Metric.isOpen_ball.measurableSet⟩
  let : IsFiniteMeasure J := isFiniteMeasure_windowJoint μ (window R) m
  let : SigmaFinite V := inferInstanceAs (SigmaFinite (volume.restrict (windowLabels (window R) m)))
  obtain ⟨hw, hJ, hlow⟩ := ginInf_ordered_rnDeriv R m
  change ∀ᵐ p ∂J, P p at hP
  have ht : ∀ᵐ p ∂(J.fst.prod V).withDensity w, P p := hJ ▸ hP
  have hp := Measure.ae_ae_of_ae_prod ((ae_withDensity_iff hw).mp ht)
  filter_upwards [hp, hlow] with ζ hz hζ
  obtain ⟨b,hb,hl⟩ := hζ
  have hdes : (volume : Measure (Fin m → ℂ)).restrict (distinctWindow R m) ≤ V :=
    Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  filter_upwards [hz.filter_mono (ae_mono hdes), hl.filter_mono (ae_mono hdes),
    ae_restrict_mem (isOpen_distinctWindow_chart R m).measurableSet] with x hx hlx hxin
  exact hx ((ENNReal.ofReal_pos.mpr (mul_pos hb (vdmSq_pos_of_injective hxin.2))).trans_le hlx).ne'

private theorem measurable_sectionChartValue {m : ℕ} (e : ℂ) (u : D) (ζ : Conf) (i : Fin m) :
    Measurable (sectionChartValue e u ζ i) :=
  ((innerSL ℝ e).continuous.measurable.comp (measurable_pi_apply i)).add
    ((Lp.stronglyMeasurable (RF.incl u)).measurable.comp
      (measurable_rootedAt.comp (((measurable_reinsert m).comp
        (measurable_const.prodMk measurable_id)).prodMk (measurable_pi_apply i))))

private theorem measurable_sectionChartGradient {m : ℕ} (e : ℂ) (u : D) (ζ : Conf) (i : Fin m) :
    Measurable (sectionChartGradient e u ζ i) := by
  classical
  have hr : Measurable (fun x : Fin m → ℂ => rootedAt (reinsert (ζ,x)) (x i)) :=
    measurable_rootedAt.comp (((measurable_reinsert m).comp
      (measurable_const.prodMk measurable_id)).prodMk (measurable_pi_apply i))
  apply (MeasurableEquiv.toLp 2 (Fin m → ℂ)).measurable.comp
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : j = i
  · simp only [ite_eq_left h]
    exact measurable_const.sub ((Lp.stronglyMeasurable (common u)).measurable.comp hr)
  · simp only [ite_eq_right h]
    exact (Lp.stronglyMeasurable (occ u)).measurable.comp
      (hr.prodMk ((measurable_pi_apply j).sub (measurable_pi_apply i)))

/-- The derivative vector has length at most the original clock bound on
Lebesgue-a.e. distinct tuple, simultaneously for all slots. -/
theorem ae_sectionChartGradient_le {e : ℂ} {u : D} {s : ℝ} (hs : 0 ≤ s)
    (hpin : DensityPin e u) (h : ∀ᵐ η ∂ν, rateDensity e u η ≤ s^2) (R : ℕ+) (m : ℕ) :
    ∀ᵐ ζ ∂(ordered R m).fst, ∀ᵐ x ∂(volume : Measure (Fin m → ℂ)).restrict (distinctWindow R m),
      ∀ i : Fin m, ‖sectionChartGradient e u ζ i x‖ ≤ s := by
  classical
  have ha := ae_chart_volume_of_ordered R m (ae_ordered_interior_rate_le hpin h R m)
  filter_upwards [ha] with ζ hζ
  filter_upwards [hζ] with x hx i
  apply (sq_le_sq₀ (norm_nonneg _) hs).mp
  rw [PiLp.norm_sq_eq_of_L2]
  let η := rootedAt (reinsert (ζ,x)) (x i)
  let g (j : Fin m) := ‖(if j = i then e-common u η else occ u (η,x j-x i))‖^2
  change (∑ j, g j) ≤ s^2
  rw [← Finset.sum_erase_add Finset.univ g (Finset.mem_univ i), add_comm]
  have hi : g i = ‖e-common u η‖^2 := by simp [g]
  rw [hi]
  have hsum : (∑ j ∈ Finset.univ.erase i, g j) =
      ∑ j ∈ Finset.univ.erase i, ‖occ u (η,x j-x i)‖^2 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [g, Finset.ne_of_mem_erase hj]
  rw [hsum]
  exact hx i


private theorem chart_eLpNorm_two {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {M : Measure α} {f : α → E} (hf : AEStronglyMeasurable f M) :
    eLpNorm f 2 M = (∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂M) ^ (1/2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  norm_num only [ENNReal.toReal_ofNat, one_div]
  congr 1
  apply lintegral_congr
  intro x
  change ‖f x‖ₑ ^ ((2 : ℕ) : ℝ) = _
  rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem chart_memLp_two_on_compact {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [SecondCountableTopology E]
    {M : Measure E}
    [IsFiniteMeasureOnCompacts M] {g : E → F} (hg : Continuous g)
    {K : Set E} (hK : IsCompact K) : MemLp g 2 (M.restrict K) :=
  (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2
    ((hg.norm.pow 2).continuousOn.integrableOn_compact hK)

private theorem chart_sq_sum_to_L2 {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {M : Measure α} {f : ℕ → α → E} {g : α → E}
    (hf : ∀ n, MemLp (f n) 2 M) (hg : AEStronglyMeasurable g M)
    (hs : (∑' n, ∫⁻ x, ENNReal.ofReal (‖f n x - g x‖^2) ∂M) < ⊤) :
    MemLp g 2 M ∧ Tendsto (fun n => eLpNorm (f n - g) 2 M) atTop (𝓝 0) := by
  let a (n : ℕ) := ∫⁻ x, ENNReal.ofReal (‖f n x - g x‖^2) ∂M
  have ha (n : ℕ) : a n < ⊤ := (ENNReal.le_tsum n).trans_lt hs
  have hh (n : ℕ) : eLpNorm (f n - g) 2 M = a n ^ (1/2 : ℝ) :=
    chart_eLpNorm_two ((hf n).aestronglyMeasurable.sub hg)
  have hdiff : MemLp (f 0 - g) 2 M := by
    rw [memLp_iff, hh]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ha 0).ne
  refine ⟨by simpa using (hf 0).sub hdiff, ?_⟩
  have ht : Tendsto a atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hs.ne
  have he : Tendsto (fun n => a n ^ (1/2 : ℝ)) atTop (𝓝 (0 ^ (1/2 : ℝ))) :=
    (ENNReal.continuous_rpow_const (y := (1/2 : ℝ)).tendsto 0).comp ht
  simpa only [hh, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)] using he

open private tendsto_test_integral from Ginibre.Dyn.Hamza
open private tendsto_eLpNorm_comp from Ginibre.Dyn.HamzaCarrier

private theorem chart_test_integral_limit {m : ℕ} {b g : (Fin m → ℂ) → ℝ}
    (hb : Continuous b) (hbc : HasCompactSupport b)
    {f : ℕ → (Fin m → ℂ) → ℝ} (hf : ∀ n, MemLp (f n) 2 (volume.restrict (tsupport b)))
    (hg : MemLp g 2 (volume.restrict (tsupport b)))
    (hlim : Tendsto (fun n => eLpNorm (f n - g) 2 (volume.restrict (tsupport b))) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, b x * f n x) atTop (𝓝 (∫ x, b x * g x)) := by
  let K := tsupport b
  let w : (Fin m → ℂ) → ℝ≥0∞ := K.indicator 1
  have he : volume.withDensity w = volume.restrict K :=
    withDensity_indicator_one (isClosed_tsupport b).measurableSet
  have hc : Hamza.CompactLowerBound volume w K := by
    intro L hL _
    exact ⟨1, one_pos, Eventually.of_forall fun x hx => by simp [w, hL hx]⟩
  exact tendsto_test_integral hc hb hbc Subset.rfl
    (fun n => he ▸ hf n) (he ▸ hg) (by simpa only [he] using hlim)

/-- Weak directional derivative in ordered coordinates, with the Euclidean
gradient vector paired against an arbitrary ordered displacement. -/
def IsChartWeakGradient {m : ℕ} (U : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℝ)
    (G : (Fin m → ℂ) → TupleL2 m) : Prop :=
  ∀ (b : (Fin m → ℂ) → ℝ), ContDiff ℝ ∞ b → HasCompactSupport b → tsupport b ⊆ U →
    ∀ v : Fin m → ℂ, (∫ x, b x * inner ℝ (G x) (WithLp.toLp 2 v)) =
      -(∫ x, fderiv ℝ b x v * f x)

/-- Local squared summability of smooth graph errors identifies the weak
derivative. Both tests use Lebesgue measure on the actual tuple coordinates. -/
theorem chart_weakGradient_of_summable_errors {m : ℕ} {U : Set (Fin m → ℂ)}
    {f : (Fin m → ℂ) → ℝ} {G : (Fin m → ℂ) → TupleL2 m}
    (hf : Measurable f) (hG : Measurable G) {a : ℕ → (Fin m → ℂ) → ℝ}
    (ha : ∀ n, ContDiff ℝ ∞ (a n))
    (herr : ∀ K : Set (Fin m → ℂ), IsCompact K → K ⊆ U →
        (∑' n, ∫⁻ x in K, ENNReal.ofReal (‖a n x - f x‖^2) +
           ENNReal.ofReal (‖slotGradient m (fderiv ℝ (a n) x) - G x‖^2) ∂volume) < ⊤) :
    (∀ K : Set (Fin m → ℂ), IsCompact K → K ⊆ U →
      MemLp f 2 (volume.restrict K) ∧ MemLp G 2 (volume.restrict K)) ∧
    IsChartWeakGradient U f G := by
  let ds (n : ℕ) (x : Fin m → ℂ) : TupleL2 m := slotGradient m (fderiv ℝ (a n) x)
  have hds (n : ℕ) : Continuous (ds n) :=
    (slotGradient m).continuous.comp ((ha n).continuous_fderiv (by simp))
  have hloc (K : Set (Fin m → ℂ)) (hK : IsCompact K) (hKU : K ⊆ U) :
      MemLp f 2 (volume.restrict K) ∧
      Tendsto (fun n => eLpNorm (a n - f) 2 (volume.restrict K)) atTop (𝓝 0) ∧
      MemLp G 2 (volume.restrict K) ∧
      Tendsto (fun n => eLpNorm (ds n - G) 2 (volume.restrict K)) atTop (𝓝 0) := by
    have hp := herr K hK hKU
    have h1 : (∑' n, ∫⁻ x in K, ENNReal.ofReal (‖a n x - f x‖^2) ∂volume) < ⊤ :=
      (ENNReal.tsum_le_tsum fun _ => lintegral_mono fun _ => le_self_add).trans_lt hp
    have h2 : (∑' n, ∫⁻ x in K, ENNReal.ofReal (‖ds n x - G x‖^2) ∂volume) < ⊤ :=
      (ENNReal.tsum_le_tsum fun _ => lintegral_mono fun _ => le_add_self).trans_lt hp
    exact (chart_sq_sum_to_L2 (fun n => chart_memLp_two_on_compact (ha n).continuous hK)
      hf.aestronglyMeasurable h1).imp_right (fun h =>
        ⟨h, chart_sq_sum_to_L2 (fun n => chart_memLp_two_on_compact (hds n) hK)
          hG.aestronglyMeasurable h2⟩)
  refine ⟨fun K hK hKU => ⟨(hloc K hK hKU).1, (hloc K hK hKU).2.2.1⟩, ?_⟩
  intro b hb hbc hbU v
  let L : TupleL2 m →L[ℝ] ℝ := (innerSL ℝ (WithLp.toLp 2 v))
  have hdir (n : ℕ) (x : Fin m → ℂ) : L (ds n x) = fderiv ℝ (a n) x v :=
    (real_inner_comm _ _).trans (slotGradient_apply_inner _ _)
  have hK := hloc (tsupport b) hbc hbU
  have hA (n : ℕ) := chart_memLp_two_on_compact (hds n) hbc (M := volume)
  have hL (n : ℕ) := L.comp_memLp' (hA n)
  have hT := tendsto_eLpNorm_comp L (fun n => (hA n).sub hK.2.2.1) hK.2.2.2
  have hleft := chart_test_integral_limit hb.continuous hbc hL (L.comp_memLp' hK.2.2.1)
    (by
      change Tendsto (fun n => eLpNorm (fun x => L (ds n x) - L (G x)) 2
        (volume.restrict (tsupport b))) atTop (𝓝 0)
      simpa only [Function.comp_def, Pi.sub_apply, map_sub] using hT)
  let b' (x : Fin m → ℂ) := fderiv ℝ b x v
  have hb' : Continuous b' := (hb.continuous_fderiv (by simp)).clm_apply continuous_const
  have hb'c := hbc.fderiv_apply ℝ v
  have hb'U : tsupport b' ⊆ U := (tsupport_fderiv_apply_subset ℝ v).trans hbU
  have hK' := hloc (tsupport b') hb'c hb'U
  have hright := chart_test_integral_limit hb' hb'c
    (fun n => chart_memLp_two_on_compact (ha n).continuous hb'c) hK'.1 hK'.2.1
  have hibp (n : ℕ) : (∫ x, b x * fderiv ℝ (a n) x v) = -(∫ x, b' x * a n x) := by
    have ha' := ((ha n).continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hb'.mul (ha n).continuous).integrable_of_hasCompactSupport hb'c.mul_right)
      ((hb.continuous.mul ha').integrable_of_hasCompactSupport hbc.mul_right)
      ((hb.continuous.mul (ha n).continuous).integrable_of_hasCompactSupport hbc.mul_right)
      (fun x _ => hb.differentiable (by simp) x)
      (fun x _ => (ha n).differentiable (by simp) x)
  simp only [Function.comp_def, hdir] at hleft
  have he := tendsto_nhds_unique hleft (hright.neg.congr (fun n => (hibp n).symm))
  simpa only [L, innerSL_apply_apply, real_inner_comm (WithLp.toLp 2 v)] using he


/-- A compactly localized convolution on a finite-dimensional ordered chart. -/
def chartMollified {m : ℕ} (K : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℝ)
    (φ : ContDiffBump (0 : Fin m → ℂ)) : (Fin m → ℂ) → ℝ :=
  K.indicator f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (φ.normed volume)

/-- Differentiating a localized convolution pairs the weak gradient with its
nonnegative unit-mass kernel, as long as the kernel stays inside the chart. -/
theorem chartMollified_directional_le {m : ℕ} {U K : Set (Fin m → ℂ)}
    {f : (Fin m → ℂ) → ℝ} {G : (Fin m → ℂ) → TupleL2 m}
    (hf : IntegrableOn f K) (hg : IsChartWeakGradient U f G)
    (hK : MeasurableSet K) (hKU : K ⊆ U)
    {s : ℝ} (_hs : 0 ≤ s) (hG : ∀ᵐ y ∂volume.restrict U, ‖G y‖ ≤ s)
    (hU : MeasurableSet U)
    (φ : ContDiffBump (0 : Fin m → ℂ)) {x : Fin m → ℂ}
    (hx : closedBall x φ.rOut ⊆ K) (v : Fin m → ℂ) :
    ‖fderiv ℝ (chartMollified K f φ) x v‖ ≤ s * ‖WithLp.toLp 2 v‖ := by
  let κ := φ.normed (volume : Measure (Fin m → ℂ))
  let b (y : Fin m → ℂ) := κ (x-y)
  let f₀ := K.indicator f
  have hf₀ : LocallyIntegrable f₀ volume := ((integrable_indicator_iff hK).2 hf).locallyIntegrable
  have hκ : ContDiff ℝ ∞ κ := φ.contDiff_normed
  have hκc : HasCompactSupport κ := φ.hasCompactSupport_normed
  have hb : ContDiff ℝ ∞ b := hκ.comp (contDiff_const.sub contDiff_id)
  have hbsub : tsupport b ⊆ closedBall x φ.rOut := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hz : x-y ∈ Function.support κ := hy
    rw [φ.support_normed_eq (μ := (volume : Measure (Fin m → ℂ)))] at hz
    have hn : ‖x-y‖ < φ.rOut := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact hn.le
  have hbK := hbsub.trans hx
  have hbU := hbK.trans hKU
  have hbc : HasCompactSupport b := (isCompact_closedBall x φ.rOut).of_isClosed_subset (isClosed_tsupport b) hbsub
  have hδ (y : Fin m → ℂ) : fderiv ℝ b y v = -(fderiv ℝ κ (x-y) v) := by
    have ha := (hasFDerivAt_const (𝕜 := ℝ) (x := y) x).sub (hasFDerivAt_id y)
    have hh := ((hκ.differentiable (by simp)) (x-y)).hasFDerivAt.comp y ha
    simpa only [b, Function.comp_def, zero_sub,
      ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id, neg_apply] using congrArg (fun L => L v) hh.fderiv
  have hconv := hκc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    hf₀ (hκ.of_le (by simp)) x
  have hd : fderiv ℝ (chartMollified K f φ) x v = ∫ y, f₀ y * fderiv ℝ κ (x-y) v := by
    change fderiv ℝ (f₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] κ) x v = _
    rw [hconv.fderiv, convolution_precompR_apply _ hf₀ (hκc.fderiv ℝ)
      (hκ.continuous_fderiv (by simp))]
    rfl
  have he : (∫ y, f₀ y * fderiv ℝ κ (x-y) v) = -(∫ y, fderiv ℝ b y v * f y) := by
    rw [← integral_neg]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    change f₀ y * fderiv ℝ κ (x-y) v = -(fderiv ℝ b y v * f y)
    rw [hδ]
    by_cases hy : y ∈ K
    · simp [f₀, hy, mul_comm]
    · have hzero : fderiv ℝ b y v = 0 :=
        Function.notMem_support.mp (fun hp => hy (hbK ((tsupport_fderiv_apply_subset ℝ v) (subset_tsupport _ hp))))
      rw [hδ] at hzero
      simp [f₀, hy, neg_eq_zero.mp hzero]
  rw [hd, he, ← hg b hb hbc hbU v]
  have hball : ∀ᵐ y ∂volume, y ∈ U → ‖G y‖ ≤ s := (ae_restrict_iff' hU).1 hG
  have hb0 : ∀ y, 0 ≤ b y := fun _ => φ.nonneg_normed _
  have hbi : Integrable b := hb.continuous.integrable_of_hasCompactSupport hbc
  have hb1 : ∫ y, b y = 1 := by
    change (∫ y, κ (x-y)) = 1
    rw [integral_sub_left_eq_self]
    exact φ.integral_normed
  calc
    _ ≤ ∫ y, (s * ‖WithLp.toLp 2 v‖) * b y := by
      apply norm_integral_le_of_norm_le (hbi.const_mul _)
      filter_upwards [hball] with y hy
      by_cases hmem : y ∈ U
      · rw [norm_mul, Real.norm_of_nonneg (hb0 y), Real.norm_eq_abs, mul_comm _ (b y)]
        exact mul_le_mul_of_nonneg_left
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hy hmem) (norm_nonneg _))) (hb0 y)
      · have hz : b y = 0 := Function.notMem_support.mp (fun h => hmem (hbU (subset_tsupport _ h)))
        simp [hz]
    _ = _ := by rw [integral_const_mul, hb1, mul_one]


private theorem chartMollified_differentiableAt {m : ℕ} {K : Set (Fin m → ℂ)}
    {f : (Fin m → ℂ) → ℝ} (hf : IntegrableOn f K) (hK : MeasurableSet K)
    (φ : ContDiffBump (0 : Fin m → ℂ)) (x : Fin m → ℂ) :
    DifferentiableAt ℝ (chartMollified K f φ) x :=
  (φ.hasCompactSupport_normed.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    ((integrable_indicator_iff hK).2 hf).locallyIntegrable φ.contDiff_normed x).differentiableAt

private theorem chartTupleDist_eq_norm {m : ℕ} (x y : Fin m → ℂ) :
    chartTupleDist x y = ‖WithLp.toLp 2 (y-x)‖ := by
  rw [chartTupleDist, PiLp.norm_eq_of_L2]
  simp only [Pi.sub_apply, norm_sub_rev _ (x _)]

private theorem chartMollified_segment_le {m : ℕ} {U K : Set (Fin m → ℂ)}
    {f : (Fin m → ℂ) → ℝ} {G : (Fin m → ℂ) → TupleL2 m}
    (hf : IntegrableOn f K) (hg : IsChartWeakGradient U f G)
    (hK : MeasurableSet K) (hKU : K ⊆ U)
    {s : ℝ} (hs : 0 ≤ s) (hG : ∀ᵐ y ∂volume.restrict U, ‖G y‖ ≤ s)
    (hU : MeasurableSet U) (φ : ContDiffBump (0 : Fin m → ℂ)) (x y : Fin m → ℂ)
    (hcover : ∀ z ∈ segment ℝ x y, closedBall z φ.rOut ⊆ K) :
    |chartMollified K f φ y - chartMollified K f φ x| ≤ s * chartTupleDist x y := by
  let v := y-x
  let p (t : ℝ) := x + t • v
  let F := chartMollified K f φ
  let C := s * ‖WithLp.toLp 2 v‖
  have hp' (t : ℝ) : HasDerivAt p v t := by
    simpa only [p, id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hF' (t : ℝ) : HasDerivAt (F ∘ p) (fderiv ℝ F (p t) v) t :=
    (chartMollified_differentiableAt hf hK φ (p t)).hasFDerivAt.comp_hasDerivAt t (hp' t)
  have hn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖fderiv ℝ F (p t) v‖ ≤ C := by
    have hm : p t ∈ segment ℝ x y := by
      refine ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,by ring,?_⟩
      dsimp [p,v]
      module
    exact chartMollified_directional_le hf hg hK hKU hs hG hU φ (hcover _ hm) v
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hF' t).hasDerivWithinAt) (fun t ht => hn t ⟨ht.1, ht.2.le⟩)
  simpa only [Function.comp_apply, p, v, one_smul, zero_smul, add_zero, add_sub_cancel,
    Real.norm_eq_abs, chartTupleDist_eq_norm, C] using h

private def sectionBump (m : ℕ) (n : ℕ) : ContDiffBump (0 : Fin m → ℂ) where
  rIn := 1 / (n + 1 : ℝ)
  rOut := 2 / (n + 1 : ℝ)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)

private theorem sectionBump_radius_tendsto (m : ℕ) :
    Tendsto (fun n => (sectionBump m n).rOut) atTop (𝓝 0) := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
  simpa only [sectionBump, mul_zero, mul_one_div] using ht

private theorem ae_chartMollified_tendsto {m : ℕ} {K : Set (Fin m → ℂ)}
    {f : (Fin m → ℂ) → ℝ} (hf : IntegrableOn f K) (hK : MeasurableSet K) :
    ∀ᵐ x ∂(volume : Measure (Fin m → ℂ)),
      Tendsto (fun n => chartMollified K f (sectionBump m n) x) atTop (𝓝 (K.indicator f x)) := by
  have hrad : ∀ᶠ n in atTop, (sectionBump m n).rOut ≤ 2 * (sectionBump m n).rIn := by
    filter_upwards with n
    simp only [sectionBump, mul_one_div, le_refl]
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure (Fin m → ℂ))) (sectionBump_radius_tendsto m) hrad
    (((integrable_indicator_iff hK).2 hf).locallyIntegrable)
  filter_upwards [h] with x hx
  apply hx.congr
  intro n
  unfold chartMollified
  rw [convolution_symm _ (by ext; simp [ContinuousLinearMap.lsmul_apply])]


private theorem isCompact_chart_segment {m : ℕ} (x y : Fin m → ℂ) :
    IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

private theorem ae_injective_chartVolume (m : ℕ) :
    ∀ᵐ x ∂(volume : Measure (Fin m → ℂ)), Function.Injective x := by
  classical
  cases m with
  | zero => exact Eventually.of_forall fun _ i => Fin.elim0 i
  | succ n =>
    have hs (i j : Fin (n+1)) : ∀ᵐ x ∂(volume : Measure (Fin (n+1) → ℂ)),
        i ≠ j → x i ≠ x j := by
      by_cases h : i = j
      · simp [h]
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm h)
      let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℂ) i
      have hp : MeasurePreserving E (volume : Measure (Fin (n+1) → ℂ))
          ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))) :=
        volume_preserving_piFinSuccAbove _ i
      have he : ∀ᵐ p ∂((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))), p.1 ≠ p.2 k := by
        have hm : MeasurableSet {p : ℂ × (Fin n → ℂ) | p.1 ≠ p.2 k} := by
          change MeasurableSet {p : ℂ × (Fin n → ℂ) | p.1 = p.2 k}ᶜ
          have hh : Measurable (fun p : ℂ × (Fin n → ℂ) => p.2 k) :=
            (measurable_pi_apply k : Measurable (fun y : Fin n → ℂ => y k)).comp measurable_snd
          exact (measurableSet_eq_fun measurable_fst hh).compl
        refine (Measure.ae_prod_iff_ae_ae hm).mpr (Eventually.of_forall fun z => ?_)
        rw [ae_iff]
        change (volume : Measure (Fin n → ℂ)) {a | ¬ z ≠ a k} = 0
        have hset : {a : Fin n → ℂ | ¬ z ≠ a k} =
            (fun a : Fin n → ℂ => a k) ⁻¹' ({z} : Set ℂ) := by
          ext a
          change (¬ z ≠ a k) ↔ a k = z
          exact not_not.trans eq_comm
        rw [hset, volume_pi]
        exact Measure.pi_eval_preimage_null (fun _ : Fin n => (volume : Measure ℂ)) (i := k)
          (show (volume : Measure ℂ) ({z} : Set ℂ) = 0 from measure_singleton z)
      filter_upwards [hp.quasiMeasurePreserving.ae he] with x hx _
      change x i ≠ x (i.succAbove k) at hx
      rwa [hk] at hx
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hs i)] with x hx
    exact fun i j hij => not_not.mp (fun hn => hx i j hn hij)

private theorem restrict_distinctWindow_eq_windowVolume (R : ℕ+) (m : ℕ) :
    (volume : Measure (Fin m → ℂ)).restrict (distinctWindow R m) = windowVolume R m := by
  unfold windowVolume
  apply Measure.restrict_congr_set
  filter_upwards [ae_injective_chartVolume m] with x hx
  exact propext ⟨fun h => h.1, fun h => ⟨h,hx⟩⟩

/-- Compatible local mollifications yield a single Euclidean Lipschitz
representative on the marked section. Countably many compact cutoffs select
one full-measure set, and the same cutoff is used on both detour legs. -/
theorem chart_rep_of_weakGradient {R : ℕ+} {m : ℕ}
    {f : (Fin m → ℂ) → ℝ} {G : (Fin m → ℂ) → TupleL2 m}
    (hf : ∀ K : Set (Fin m → ℂ), IsCompact K → K ⊆ distinctWindow R m → IntegrableOn f K)
    (hG : IsChartWeakGradient (distinctWindow R m) f G) {s : ℝ} (hs : 0 ≤ s)
    (hbound : ∀ᵐ x ∂(volume : Measure (Fin m → ℂ)).restrict (distinctWindow R m), ‖G x‖ ≤ s) :
    ∃ F : (Fin m → ℂ) → ℝ, F =ᵐ[windowVolume R m] f ∧
      ∀ x y, |F y - F x| ≤ s * chartTupleDist x y := by
  let U := distinctWindow R m
  have hU : IsOpen U := isOpen_distinctWindow_chart R m
  obtain ⟨K,hK,hKU,hcover⟩ := compactCover_of_isOpen_chart hU
  have hms (k : ℕ) := (hK k).isClosed.measurableSet
  have hInt (k : ℕ) := hf (K k) (hK k) (hKU k)
  let S : Set (Fin m → ℂ) := {x ∈ U | ∀ k, Tendsto
    (fun n => chartMollified (K k) f (sectionBump m n) x) atTop (𝓝 ((K k).indicator f x))}
  have hS : ∀ᵐ x ∂(volume : Measure (Fin m → ℂ)).restrict U, x ∈ S := by
    filter_upwards [ae_restrict_mem hU.measurableSet,
      ae_restrict_of_ae (ae_all_iff.mpr fun k => ae_chartMollified_tendsto (hInt k) (hms k))] with x hx ht
    exact ⟨hx,ht⟩
  have hLip (x y : Fin m → ℂ) (hx : x ∈ S) (hy : y ∈ S) :
      |f y-f x| ≤ s * chartTupleDist x y := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hq : 0 < ε/(s+1) := div_pos hε (by linarith)
    obtain ⟨z,hxz,hzy,hl⟩ := exists_ordered_two_segment_detour hx.1 hy.1 hq
    let path := segment ℝ x z ∪ segment ℝ z y
    have hpath : IsCompact path := (isCompact_chart_segment x z).union (isCompact_chart_segment z y)
    have hpU : path ⊆ U := union_subset hxz hzy
    obtain ⟨δ,hδ,hd⟩ := hpath.exists_cthickening_subset_open hU hpU
    obtain ⟨δ',hδ',hd'⟩ := hpath.exists_isCompact_cthickening
    let r := min δ δ'
    have hr : 0 < r := lt_min hδ hδ'
    have hc : IsCompact (cthickening r path) :=
      hd'.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right _ _) _)
    obtain ⟨k,hk⟩ := hcover hc ((cthickening_mono (min_le_left _ _) _).trans hd)
    have hxin : x ∈ K k := hk (self_subset_cthickening _ (Or.inl (left_mem_segment ℝ x z)))
    have hyin : y ∈ K k := hk (self_subset_cthickening _ (Or.inr (right_mem_segment ℝ z y)))
    have htx := hx.2 k
    have hty := hy.2 k
    rw [indicator_of_mem hxin] at htx
    rw [indicator_of_mem hyin] at hty
    have hlim := (hty.sub htx).abs
    have hle : |f y-f x| ≤ s * (chartTupleDist x z + chartTupleDist z y) := by
      apply le_of_tendsto hlim
      filter_upwards [(sectionBump_radius_tendsto m).eventually (gt_mem_nhds hr)] with n hn
      let φ := sectionBump m n
      let F := chartMollified (K k) f φ
      have hball (w : Fin m → ℂ) (hw : w ∈ path) : closedBall w φ.rOut ⊆ K k := by
        intro a ha
        exact hk (mem_cthickening_of_dist_le a w r path hw (ha.trans hn.le))
      have h₁ := chartMollified_segment_le (hInt k) hG (hms k) (hKU k) hs hbound hU.measurableSet φ
        x z (fun w hw => hball w (Or.inl hw))
      have h₂ := chartMollified_segment_le (hInt k) hG (hms k) (hKU k) hs hbound hU.measurableSet φ
        z y (fun w hw => hball w (Or.inr hw))
      change |F y-F x| ≤ _
      calc
        _ ≤ |F y-F z| + |F z-F x| := abs_sub_le _ _ _
        _ ≤ s * chartTupleDist z y + s * chartTupleDist x z := add_le_add h₂ h₁
        _ = _ := by ring
    have hε' : s*(ε/(s+1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < s+1)]
      nlinarith
    exact hle.trans ((mul_le_mul_of_nonneg_left hl.le hs).trans
      (by rw [mul_add]; exact add_le_add_right hε' _))
  let E : Set (TupleL2 m) := WithLp.ofLp ⁻¹' S
  let H (v : TupleL2 m) := f (WithLp.ofLp v)
  let C : ℝ≥0 := ⟨s,hs⟩
  have hdist (x y : TupleL2 m) :
      dist y x = chartTupleDist (WithLp.ofLp x) (WithLp.ofLp y) := by
    rw [chartTupleDist_eq_norm, dist_eq_norm]
    rfl
  have hLC : LipschitzOnWith C H E := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [Real.dist_eq, hdist y x]
    exact hLip (WithLp.ofLp y) (WithLp.ofLp x) hy hx
  obtain ⟨F,hF,hFe⟩ := hLC.extend_real
  refine ⟨fun x => F (WithLp.toLp 2 x), ?_, fun x y => ?_⟩
  · rw [← restrict_distinctWindow_eq_windowVolume]
    filter_upwards [hS] with x hx
    exact (hFe (show WithLp.toLp 2 x ∈ E from hx)).symm
  · have hdF := hF.dist_le_mul (WithLp.toLp 2 y) (WithLp.toLp 2 x)
    rw [Real.dist_eq, hdist] at hdF
    exact hdF


theorem ginInf_chartSegmentLipschitz : ChartSegmentLipschitz := by
  intro e u s _ hs _ hpin hrate R m _
  have hA := ae_chart_graph_approximation R m e u
  have hB := ae_sectionChartGradient_le hs hpin hrate R m
  filter_upwards [hA,hB] with ζ hζ hζ' i
  obtain ⟨a,ha,herr⟩ := hζ i
  obtain ⟨hLp,hweak⟩ := chart_weakGradient_of_summable_errors
    (measurable_sectionChartValue e u ζ i) (measurable_sectionChartGradient e u ζ i) ha herr
  obtain ⟨F,hF,hLip⟩ := chart_rep_of_weakGradient (R := R)
    (fun K hK hKU => by
      let : IsFiniteMeasure ((volume : Measure (Fin m → ℂ)).restrict K) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      exact (hLp K hK hKU).1.integrable (by norm_num))
    hweak hs (hζ'.mono fun x hx => hx i)
  exact ⟨F, hF, fun x y _ => hLip x y⟩

/-- Exact ordered cycle inequality for the Ginibre law. -/
theorem ginInf_chartCycles : ChartCycles :=
  chartSectionLipschitz_implies_chartCycles
    (chartSegmentLipschitz_implies_section ginInf_chartSegmentLipschitz)

/-- Exact essential bound obstruction for the Ginibre clock. -/
theorem ginInf_H5 : H5 := chartCycles_implies_H5 ginInf_chartCycles

/-- The contract's T2 endpoint at the pinned Ginibre mode. -/
theorem ginInf_T2 : T2 := ginInf_T2_of_H5 ginInf_H5

/-- The contract's T2 audit at the same pinned mode. -/
theorem ginInf_T2Audit : T2Audit := ginInf_T2Audit_of_H5 ginInf_H5

end Ginibre.Fluct.T2
