import Ginibre.Core.Dict
import Ginibre.Core.KinD
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Guards and measured closure of the local Ginibre core -/

namespace Ginibre.Core

open MeasureTheory Filter Topology Set
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Static GinibrePalm GinibreLimit.Simple
open scoped ENNReal ContDiff

noncomputable section

/-- Near displacement zero, a translated local observable only sees the buffered tuple. -/
private theorem shift_guard_of_tuple {g : Conf → ℝ} {R : ℝ} (hl : IsLocal R g) (η : Conf)
    {n : ℕ} {w : Fin n → ℂ} (hw : η.toMeasure.restrict (Metric.ball 0 (R + 1)) =
      Ginibre.Finite.conf w)
    (hd : DifferentiableAt ℝ (fun v : Fin n → ℂ => g (ofTuple v)) w) :
    DifferentiableAt ℝ (fun a : ℂ => g (shift a η)) 0 := by
  have htrans : DifferentiableAt ℝ (fun a : ℂ => fun j => w j + a) 0 :=
    differentiableAt_pi.2 fun _ => differentiableAt_id.const_add _
  have hd' : DifferentiableAt ℝ (fun v : Fin n → ℂ => g (ofTuple v))
      (fun j => w j + (0 : ℂ)) := by simpa using hd
  have hchart := hd'.comp 0 htrans
  apply hchart.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with a ha
  change g (shift a η) = g (ofTuple (fun j => w j + a))
  rw [← shift_ofTuple]
  apply hl
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, shift_toMeasure, shift_toMeasure,
    Measure.map_apply (measurable_add_const a) (hs.inter Metric.isOpen_ball.measurableSet),
    Measure.map_apply (measurable_add_const a) (hs.inter Metric.isOpen_ball.measurableSet),
    ofTuple_toMeasure, ← hw, Measure.restrict_apply
      ((measurable_add_const a) (hs.inter Metric.isOpen_ball.measurableSet))]
  congr 1
  symm
  apply inter_eq_left.2
  intro z hz
  have hz' : z + a ∈ Metric.ball (0 : ℂ) R := hz.2
  rw [Metric.mem_ball, dist_zero_right] at ha hz' ⊢
  calc ‖z‖ = ‖(z + a) - a‖ := by rw [add_sub_cancel_right]
       _ ≤ ‖z + a‖ + ‖a‖ := norm_sub_le _ _
       _ < R + 1 := add_lt_add hz' ha

private theorem move_chart (p : Conf × ℂ) (h : ℂ) :
    GinInst.kin.move p h =
      Dict.addConf (eraseAt p.1 p.2) (ofTuple (fun _ : Fin 1 => p.2 + h)) := by
  apply Conf.ext
  change _ + Measure.dirac _ = _ + (ofTuple _).toMeasure
  simp [ofTuple_toMeasure, Ginibre.Finite.conf]

private theorem move_guard_of_chart {g : Conf → ℝ} (p : Conf × ℂ)
    (hc : DifferentiableAt ℝ
      (fun v : Fin 1 → ℂ => g (Dict.addConf (eraseAt p.1 p.2) (ofTuple v)))
      (fun _ => p.2)) :
    DifferentiableAt ℝ (fun h : ℂ => g (GinInst.kin.move p h)) 0 := by
  have ht : DifferentiableAt ℝ (fun h : ℂ => fun _ : Fin 1 => p.2 + h) 0 :=
    differentiableAt_pi.2 fun _ => differentiableAt_id.const_add _
  have hc' : DifferentiableAt ℝ
      (fun v : Fin 1 → ℂ => g (Dict.addConf (eraseAt p.1 p.2) (ofTuple v)))
      (fun _ => p.2 + (0 : ℂ)) := by simpa using hc
  simpa only [move_chart, Function.comp_def] using hc'.comp 0 ht

/-- O-G1. Distinct-coordinate charts suffice for every base of the frozen kinematics. -/
theorem guard_kinD_Cdist {g : Conf → ℝ} (hg : g ∈ Cdist) : KinematicDifferentiable kinD g := by
  obtain ⟨R, hl⟩ := hg.2.1
  constructor
  · intro η
    by_cases hs : simple η
    · obtain ⟨n, w, hi, hw⟩ := exists_injective_tuple_restrict hs 0 (R + 1)
      have hd := (hg.2.2 n).contDiffAt ((isOpen_injective n).mem_nhds hi)
      simpa only [kinD, shiftD, ite_eq_left hs] using
        shift_guard_of_tuple hl η hw (hd.differentiableAt (by norm_num))
    · simpa only [kinD, shiftD, ite_eq_right hs] using
        (differentiableAt_const (c := g η) : DifferentiableAt ℝ (fun _ : ℂ => g η) 0)
  · intro p
    by_cases hs : simple p.1
    · have hs0 := simple_kin_move_zero hs p.2
      rw [move_chart] at hs0
      have hchart := Dict.contDiffAt_exterior_chart hg (eraseAt p.1 p.2)
        (x := fun _ : Fin 1 => p.2) (fun _ _ _ => Subsingleton.elim _ _) (by simpa using hs0)
      apply (move_guard_of_chart p (hchart.differentiableAt (by norm_num))).congr_of_eventuallyEq
      exact (eventuallyEq_kinD_move hs).fun_comp g
    · simpa only [kinD, moveD, hs, false_and, ite_false] using
        (differentiableAt_const (c := g p.1) : DifferentiableAt ℝ (fun _ : ℂ => g p.1) 0)

/-- O-G2. Full sector charts allow every physical shift and move, including coincidences. -/
theorem guard_kin_Csector {g : Conf → ℝ} (hg : g ∈ Csector) :
    KinematicDifferentiable GinInst.kin g := by
  obtain ⟨R, hl⟩ := hg.2.1
  constructor
  · intro η
    obtain ⟨n, w, hw⟩ := exists_tuple_restrict η 0 (R + 1)
    exact shift_guard_of_tuple hl η hw ((hg.2.2 n).differentiable (by norm_num) w)
  · intro p
    apply move_guard_of_chart
    obtain ⟨n, w, hw⟩ := exists_tuple_restrict (eraseAt p.1 p.2) 0 R
    have hd := (hg.2.2 (n + 1)).comp (Dict.contDiff_append (m := 1) w)
    simpa only [Dict.eq_append_of_isLocal hl _ w hw, Function.comp_def] using
      hd.differentiable (by norm_num) (fun _ => p.2)

/-- For measurable evaluations, the two directional difference quotients recover a measurable
planar gradient. The value subtracted in every quotient is the evaluation at displacement zero. -/
private theorem measurable_gradient_family {α : Type*} [MeasurableSpace α]
    {f : α → ℂ → ℝ} {G : α → ℂ} (hm : ∀ h, Measurable fun p => f p h)
    (hd : ∀ p, HasGradientAt (f p) (G p) 0) : Measurable G := by
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  have hdir (v : ℂ) : Measurable fun p => inner ℝ (G p) v := by
    refine measurable_of_tendsto_metrizable
      (f := fun n p => (t n)⁻¹ • (f p (t n • v) - f p 0))
      (fun n => ((hm (t n • v)).sub (hm 0)).const_smul ((t n)⁻¹)) (tendsto_pi_nhds.2 fun p => ?_)
    simpa only [Function.comp_def, zero_add, InnerProductSpace.toDual_apply_apply] using
      (((hasGradientAt_iff_hasFDerivAt.mp (hd p)).hasLineDerivAt v).tendsto_slope_zero_right.comp ht)
  have hr : Measurable fun p => (G p).re := by
    simpa [Complex.inner, Complex.mul_re] using hdir 1
  have hi : Measurable fun p => (G p).im := by
    simpa [Complex.inner, Complex.mul_re] using hdir Complex.I
  have hsum : Measurable fun p => ((G p).re : ℂ) + ((G p).im : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.measurable.comp hr).add
      ((Complex.continuous_ofReal.measurable.comp hi).mul_const Complex.I)
  simpa only [Complex.re_add_im] using hsum

/-- O-MEASD, translation component. -/
theorem measurable_D_kinD {g : Conf → ℝ} (hg : g ∈ Cdist) : Measurable (kinD.D g) :=
  measurable_gradient_family (f := fun η a => g (kinD.shift a η))
    (fun _ => hg.1.comp (measurable_shiftD.comp (measurable_const.prodMk measurable_id)))
    (Kinematics.hasGradientAt_D (guard_kinD_Cdist hg))

/-- O-MEASD, marked component. The evaluation at zero is at the actual base configuration πD. -/
theorem measurable_grad_kinD {g : Conf → ℝ} (hg : g ∈ Cdist) : Measurable (kinD.grad g) :=
  measurable_gradient_family (f := fun p h => g (kinD.move p h))
    (fun _ => hg.1.comp (measurable_moveD.comp (measurable_id.prodMk measurable_const)))
    (Kinematics.hasGradientAt_grad (guard_kinD_Cdist hg))

theorem measurable_gradSq_kinD {g : Conf → ℝ} (hg : g ∈ Cdist) :
    Measurable fun p => ‖kinD.grad g p‖ₑ ^ 2 :=
  (measurable_grad_kinD hg).enorm.pow_const 2

theorem measurable_psum_gradSq_kinD {g : Conf → ℝ} (hg : g ∈ Cdist) :
    Measurable (GinInst.psum fun p => ‖kinD.grad g p‖ₑ ^ 2) :=
  Measurable.lintegral_kernel_prod_right (κ := confKernel)
    (f := fun η z => ‖kinD.grad g (η, z)‖ₑ ^ 2) (measurable_gradSq_kinD hg)

/-- The normalization identity specialized to the distinct core, with all measurability and
differentiability inputs discharged. -/
theorem ginNormalisation_Cdist {g : Conf → ℝ} (hg : g ∈ Cdist) (e a : ℂ) (L : ℝ) (hL : 0 ≤ L) :
    ∫⁻ q in Metric.ball a (4 * L) ×ˢ (Set.univ : Set Conf),
        labGradEnergy kinD GinInst.psum (labF kinD e g) q.1 q.2 ∂GinInst.ginGamma =
      ENNReal.ofReal (16 * L ^ 2) * action palmLaw GinInst.νs e (kinD.trialOf g) :=
  ginNormalisation_sixteenD (guard_kinD_Cdist hg) (measurable_D_kinD hg)
    (measurable_gradSq_kinD hg) (measurable_psum_gradSq_kinD hg) e a L hL

theorem isLinearClass_kinD_Cdist : IsLinearClass (kinD.trials Cdist) :=
  isLinearClass_trials kinD zero_mem_Cdist (fun _ hg _ hh => add_mem_Cdist hg hh)
    (fun c _ hg => smul_mem_Cdist c hg) (fun _ hg => (guard_kinD_Cdist hg).1)
    (fun _ hg => (guard_kinD_Cdist hg).2)

theorem graphSpanClosed_kinD_Cdist : GraphSpanClosed palmLaw GinInst.νs (kinD.trials Cdist) :=
  graphSpanClosed_of_isLinearClass isLinearClass_kinD_Cdist

/-- Bounded tanh truncations converge in all three measured graph coordinates. -/
def ginTruncation :
    Truncation palmLaw GinInst.νs (kinD.trials Cdist) (boundedPart (kinD.trials Cdist)) :=
  Truncation.ofClip' kinD tanhClip (fun _ hg => guard_kinD_Cdist hg)
    (fun _ hg => tanhClip_clip_mem_Cdist hg) (fun _ hg => hg.1)
    kinD_shift_zero πD measurable_πD kinD_move_zero

section Witness

variable {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]

/-- The action lower bound at a specified witness. Positivity of the witness is separate. -/
def PosAt (ν : Measure Ω) (νs : Measure Ωs) (K : Set (Trial Ω Ωs)) (d₀ : ℝ) : Prop :=
  ∀ e : ℂ, ‖e‖ = 1 → ∀ t ∈ K, ENNReal.ofReal d₀ ≤ action ν νs e t

/-- O-WIT. Preserve the specified positive witness on passing from bounded L² trials to the graph. -/
theorem posAt_graphTrials_of_truncation {ν : Measure Ω} [IsFiniteMeasure ν] {νs : Measure Ωs}
    {T Tb : Set (Trial Ω Ωs)} {d₀ : ℝ} (h_d : 0 < d₀)
    (hspan : GraphSpanClosed ν νs T) (tr : Truncation ν νs T Tb)
    (hb : PosAt ν νs (l2Part ν νs Tb) d₀) : PosAt ν νs (graphTrials ν νs T) d₀ := by
  -- Closure preserves any fixed lower bound; the caller supplies its strict positivity.
  exact fun e he => lowerBound_graphTrials_of_truncation hspan tr (hb e he)

end Witness

/-- O-WIT at the concrete Ginibre core. The directional lower bound on bounded L² trials is
the remaining premise for this passage to the graph. -/
theorem posAt_graphTrials_kinD_Cdist {d₀ : ℝ} (h_d : 0 < d₀)
    (hb : PosAt palmLaw GinInst.νs
      (l2Part palmLaw GinInst.νs (boundedPart (kinD.trials Cdist))) d₀) :
    PosAt palmLaw GinInst.νs (graphTrials palmLaw GinInst.νs (kinD.trials Cdist)) d₀ :=
  posAt_graphTrials_of_truncation h_d graphSpanClosed_kinD_Cdist ginTruncation hb

end

end Ginibre.Core
