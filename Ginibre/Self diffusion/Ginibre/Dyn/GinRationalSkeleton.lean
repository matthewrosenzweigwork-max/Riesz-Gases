import Ginibre.Dyn.GinKernelRegularity
import Ginibre.Dirichlet.RationalSkeleton

/-! The conservative rational skeleton on the existing compact Ginibre witness. -/

namespace Ginibre.Dyn.GinRationalSkeleton

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Ginibre.Dirichlet.ClosedForm Ginibre.Dirichlet.RationalSkeleton
open Ginibre.Dyn.ConfQRAssembly

/-- The Ginibre regular representation with its rational path kernel. Every row
starts at its stated point. For starts in the existing rational good set, the
entire rational trace avoids the original exceptional set. -/
theorem ginSkeleton :
    ∃ c K, ginSupportForm.IsRegularRepresentation c K ∧
      let G := ginSupportForm.pushForm c.measurableEmbedding_embed
      ∃ J : G.AnalyticKernels, ∃ N : Set c.Space, (⋃ n, c.embed '' K n)ᶜ ⊆ N ∧
        J.StrictLaws G N ∧ (∀ t x, J.p t x univ = 1) ∧
        (∀ a x, J.r a x univ = ENNReal.ofReal a.val⁻¹) ∧
        (∀ t s : ℝ≥0, G.cap {x | J.p (t+s) x ≠ (J.p s ∘ₖ J.p t) x} = 0) ∧
        (∀ t s : ℝ≥0, 0 < t → 0 < s → ∀ a b, G.cap {x | ¬ J.LawsAt G t s a b x} = 0) ∧
        ∃ reg : KernelRegularity.Data G J N,
          ∃ S : Skeleton G J reg,
            (∀ x, ∀ᵐ w ∂(S.law x), w 0 = x) ∧
            (∀ x ∈ reg.safe, ∀ᵐ w ∂(S.law x), ∀ q, w q ∉ N) := by
  obtain ⟨c, K, hrep, J, N, hseed, hJ, hp, hr, htrans, hfixed, ⟨reg⟩⟩ :=
    GinKernelRegularity.ginTarget
  have hrep' := hrep
  obtain ⟨_, hsecond, hmetric, _⟩ := hrep'
  let _ := hsecond
  let _ := hmetric
  have _ : StandardBorelSpace c.Space := inferInstance
  obtain ⟨S⟩ := exists_skeleton _ J reg hJ hp
  exact ⟨c, K, hrep, J, N, hseed, hJ, hp, hr, htrans, hfixed, reg, S, S.normal, S.avoids⟩

end Ginibre.Dyn.GinRationalSkeleton
