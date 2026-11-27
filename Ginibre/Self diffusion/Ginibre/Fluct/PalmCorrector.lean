import Ginibre.Fluct.PalmGapAssembly
import Ginibre.Fluct.RootedMixedBracketCharts
import Ginibre.Fluct.T2TiltedMode

/-! The centered corrector on the ordinary closed relative form and its
application to the harmonic martingale on the counted rooted law. -/

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace
open Ginibre.Dirichlet.GeneratorMartingale (GeneratorPair)
open Ginibre.Dyn.RelativeForm (RelDom relativeForm forceLp cellAction)
open Ginibre.Dyn.PalmVarianceCoefficient
  (cellAction_square_completion dDir_eq_dCoef dDir_eq_norm_sub squareRootValue
    squareRootValue_norm_sq)
open Ginibre.Fluct.RootedMixedBracket (P7 H1)
open GinibrePalm (palmLaw)

namespace Ginibre.Fluct.PalmCorrector

/-- The unique centered corrector solves the generator equation with generator
value `-forceLp e`, and attains the directional cell minimum `DS0.dCoef`. -/
theorem ginInf_P7 : P7 := by
  intro e he
  obtain ⟨u, hu, hunique⟩ := T2.mode_poisson_of_intrinsic Palm.p5Targets_holds.1 e
  have hgenerator : GeneratorPair relativeForm (relativeForm.incl u) (-forceLp e) :=
    ⟨u, rfl, fun j => by
      simpa only [inner_neg_left, neg_neg] using hu.2 j⟩
  have hroot := T2.squareRootValue_eq_zeta_of_poisson hu
  have hcell (j : RelDom) :
      cellAction e j = Ginibre.Static.DS0.dCoef +
        2 * relativeForm.energy (j - u) (j - u) := by
    rw [cellAction_square_completion, ← dDir_eq_norm_sub, dDir_eq_dCoef e he,
      ← hroot, ← map_sub, squareRootValue_norm_sq]
  refine ⟨u, ⟨hu.1, hgenerator, hcell⟩, ?_⟩
  intro v hv
  obtain ⟨w, hw, henergy⟩ := hv.2.1
  have hwu : w = v := relativeForm.injective hw
  subst w
  exact hunique v ⟨hv.1, fun j => by
    simpa only [inner_neg_left, neg_neg] using henergy j⟩

/-- The centered corrector supplies the P7 witness for the harmonic martingale
and its bracket identities under the counted rooted law. -/
theorem ginInf_H1 : H1 :=
  RootedMixedBracket.ginInf_H1_of_P7 ginInf_P7

end Ginibre.Fluct.PalmCorrector
