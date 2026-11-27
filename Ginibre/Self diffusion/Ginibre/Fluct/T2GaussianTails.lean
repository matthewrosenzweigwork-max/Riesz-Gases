import Ginibre.Fluct.T2CorePins
import Ginibre.Dyn.T6Final
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Exponential-moment control for the counted Palm displacement from
the closed rooted Brownian and reversal endpoints. -/

noncomputable section

namespace Ginibre.Fluct.T2

open MeasureTheory ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace
open Ginibre.Dyn
open PhysicalEndpointVariance (driver reverseDriver)

open Ginibre.Fluct.T2.Core

def E2SubGaussian : Prop :=
  ∀ (e : ℂ) (t : ℝ≥0) (y : ℝ), ‖e‖ = 1 →
    Integrable (fun w => Real.exp (y * dir e t w)) baseLaw ∧
    (∫ w, Real.exp (y * dir e t w) ∂baseLaw) ≤ Real.exp (y^2 * (t : ℝ) / 2)

private theorem driver_map_gaussian (e : ℂ) (t : ℝ≥0) (he : ‖e‖ = 1) :
    baseLaw.map (driver e t) = gaussianReal 0 t := by
  have hroot : RootedSDE.root = baseLaw :=
    (RootedEndpoints.ginInf_rootLaw.2.1 0 1 zero_lt_one).1
  have : IsProbabilityMeasure RootedSDE.root := by
    rw [hroot]
    infer_instance
  have hGaussian := RootedSDE.map_inner_gaussian T6Final.ginInf_E3.2.2.2.2.1 () t e he
  rw [hroot] at hGaussian
  exact (Measure.map_congr (PhysicalEndpointVariance.ae_driver_eq_physical e t)).trans hGaussian

private theorem exp_integrable_and_integral {f : JP → ℝ} {t : ℝ≥0}
    (hf : Measurable f) (hlaw : baseLaw.map f = gaussianReal 0 t) (y : ℝ) :
    Integrable (fun w => Real.exp (y * f w)) baseLaw ∧
      (∫ w, Real.exp (y * f w) ∂baseLaw) = Real.exp (y ^ 2 * (t : ℝ) / 2) := by
  have hm : Measurable (fun x : ℝ => Real.exp (y * x)) :=
    (measurable_const.mul measurable_id).exp
  constructor
  · apply (integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable).mp
    rw [hlaw]
    exact integrable_exp_mul_gaussianReal y
  · have h : HasLaw f (gaussianReal 0 t) baseLaw := ⟨hf.aemeasurable, hlaw⟩
    simpa only [mgf, zero_mul, zero_add, mul_comm (t : ℝ)] using mgf_gaussianReal h y

private theorem exp_midpoint_le (a b : ℝ) :
    Real.exp ((a + b) / 2) ≤ (Real.exp a + Real.exp b) / 2 := by
  have hHalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hSum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have h := convexOn_exp.2 (mem_univ a) (mem_univ b) hHalf hHalf hSum
  have hArg : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  have hVal : (1 / 2 : ℝ) * Real.exp a + (1 / 2 : ℝ) * Real.exp b =
      (Real.exp a + Real.exp b) / 2 := by ring
  simpa only [smul_eq_mul, hArg, hVal] using h

/-- The two one-time Gaussian marginals control the displacement by convexity. -/
theorem ginInf_E2SubGaussian : E2SubGaussian := by
  intro e t y he
  have hd := RootedReversal.measurable_Dcoord e t
  have ha := RootedReversal.measurable_Acoord e t
  have hPlus := driver_map_gaussian e t he
  have hMinus := (PhysicalEndpointVariance.driver_eq_reverse_in_law e t).symm.trans hPlus
  obtain ⟨hF, hFi⟩ := exp_integrable_and_integral (hd.sub ha) hPlus y
  obtain ⟨hG, hGi⟩ := exp_integrable_and_integral (hd.neg.sub ha) hMinus (-y)
  let F (w : JP) := Real.exp (y * driver e t w)
  let G (w : JP) := Real.exp (-y * reverseDriver e t w)
  change Integrable F baseLaw at hF
  change Integrable G baseLaw at hG
  change (∫ w, F w ∂baseLaw) = _ at hFi
  change (∫ w, G w ∂baseLaw) = _ at hGi
  let M (w : JP) := (F w + G w) / 2
  have hM : Integrable M baseLaw := (hF.add hG).div_const 2
  have hBound (w : JP) : Real.exp (y * dir e t w) ≤ M w := by
    have hSplit :
        (y * driver e t w + -y * reverseDriver e t w) / 2 = y * dir e t w := by
      change (y * (dir e t w - RootedReversal.Acoord e t w) +
        -y * (-dir e t w - RootedReversal.Acoord e t w)) / 2 = y * dir e t w
      ring
    simpa only [M, F, G, hSplit] using
      exp_midpoint_le (y * driver e t w) (-y * reverseDriver e t w)
  have hExp : Integrable (fun w => Real.exp (y * dir e t w)) baseLaw :=
    hM.mono_nonneg ((measurable_const.mul hd).exp.aestronglyMeasurable)
      (.of_forall fun _ => (Real.exp_pos _).le) (.of_forall hBound)
  refine ⟨hExp, (integral_mono hExp hM hBound).trans_eq ?_⟩
  change (∫ w, (F w + G w) / 2 ∂baseLaw) = _
  rw [integral_div, integral_add hF hG, hFi, hGi, neg_sq]
  ring

end Ginibre.Fluct.T2
