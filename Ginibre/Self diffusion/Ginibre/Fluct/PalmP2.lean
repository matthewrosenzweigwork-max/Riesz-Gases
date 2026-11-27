import Ginibre.Fluct.PalmHarmonicApprox
import Ginibre.Fluct.PalmReflectionDensity

/-! The factorial form cores for the ordinary relative Ginibre Palm form. -/

namespace Ginibre.Fluct.Palm

open MeasureTheory Set
open scoped ENNReal
open Ginibre.ConfSpace (Conf)
open Ginibre.ConfSpace.Campbell (Occ tuple)

section PublicBounds

open private factorial_enorm_bound from Ginibre.Fluct.PalmFactorialCore

/-- A bounded tuple kernel supported in one window has an absolute ordered sum
bounded by its uniform bound times the window count to the tuple order. -/
theorem factorial_enorm_bound_of_window {k : ℕ} {f : (Fin k → ℂ) → ℝ} {B : Set ℂ}
    (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    (hs : ∀ x, (∃ j, x j ∉ B) → f x = 0)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (η : Conf) :
    (∑' i : Fin k ↪ Occ η, ‖f (tuple η i)‖ₑ) ≤
      ENNReal.ofReal C * (η.toMeasure B) ^ k :=
  factorial_enorm_bound hB hb hs hC η

end PublicBounds

section DensityTransfer

open private allHarmonicDensity_from_kernel_approx from Ginibre.Fluct.PalmHarmonicDensity

/-- Weighted kernel approximation transfers to density in the full relative form norm. -/
theorem allHarmonicGaussianDensity_of_weightedKernelApproximation
    (h : HarmonicWeightedKernelApproximation) : AllHarmonicGaussianDensity :=
  allHarmonicDensity_from_kernel_approx h

end DensityTransfer

/-- The source Gaussian trials span the reflection-even first real harmonic in the form norm. -/
theorem gaussianReflectionDensity : GaussianReflectionDensity :=
  gaussianReflectionDensity_of_allHarmonic allHarmonicGaussianDensity

/-- Continuous core, compact factorial core and raw membership, Gaussian trial membership,
all-harmonic Gaussian core, and the reflection-even first-harmonic core. -/
theorem ginInf_P2 :
    ContinuousFormCore ∧
    CompactFactorialMembership ∧
    CompactFactorialDensity ∧
    GaussianFactorialMembership ∧
    AllHarmonicGaussianDensity ∧
    GaussianReflectionDensity :=
  ⟨continuousFormCore, compactFactorialMembership, compactFactorialDensity,
    gaussianFactorialMembership, allHarmonicGaussianDensity, gaussianReflectionDensity⟩

end Ginibre.Fluct.Palm
