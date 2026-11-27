import Ginibre.Dirichlet.KernelRegularity
import Ginibre.Dyn.GinRegularKernels

/-! Rational kernel regularity for the same compact Ginibre representation
and analytic kernel family. -/

namespace Ginibre.Dyn.GinKernelRegularity

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology NNReal ENNReal
open Ginibre.Dirichlet.ClosedForm
open Ginibre.Dyn.ConfQRAssembly Ginibre.Dyn.GinRegularKernels

/-- The compact Ginibre kernel witness and its pointwise rational regularity data. -/
theorem ginTarget :
    ∃ c K, ginSupportForm.IsRegularRepresentation c K ∧
      let G := ginSupportForm.pushForm c.measurableEmbedding_embed
      ∃ J : G.AnalyticKernels, ∃ N : Set c.Space, (⋃ n, c.embed '' K n)ᶜ ⊆ N ∧
        J.StrictLaws G N ∧ (∀ t x, J.p t x univ = 1) ∧
        (∀ a x, J.r a x univ = ENNReal.ofReal a.val⁻¹) ∧
        (∀ t s : ℝ≥0, G.cap {x | J.p (t + s) x ≠ (J.p s ∘ₖ J.p t) x} = 0) ∧
        (∀ t s : ℝ≥0, 0 < t → 0 < s → ∀ a b, G.cap {x | ¬ J.LawsAt G t s a b x} = 0) ∧
        Nonempty (KernelRegularity.Data G J N) := by
  obtain ⟨c, K, hrep, J, N, hseed, hlaws, hp, hr, htrans, hfixed⟩ := ginInf_regular_analyticKernels
  refine ⟨c, K, hrep, J, N, hseed, hlaws, hp, hr, htrans, hfixed, ?_⟩
  obtain ⟨_, hsecond, hmetric, _, _, _, _, _, _, _, hfin, hD, hreg, _⟩ := hrep
  let := hsecond
  let := hmetric
  let := hfin
  exact KernelRegularity.genericTarget _ J hD hreg N hlaws

end Ginibre.Dyn.GinKernelRegularity
