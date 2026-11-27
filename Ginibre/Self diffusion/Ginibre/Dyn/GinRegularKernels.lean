import Ginibre.Dirichlet.RegularKernels
import Ginibre.Dyn.GinRegular

/-! The conservative analytic kernels on the compact Ginibre regular representation. -/

namespace Ginibre.Dyn.GinRegularKernels

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal
open Ginibre.Dirichlet Ginibre.Dirichlet.ClosedForm
open Ginibre.Dyn.ConfQRAssembly Ginibre.Dyn.ConfQuasiRegular Ginibre.Dyn.GinRegular
open Ginibre.Dyn.UnmarkedFormAux

section Contract

variable {Z D : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure Z} (G : ClosedForm (Lp ℝ 2 m) D)

/-- `A` is included in the common polar exceptional set. Conservativity means
unit-mass transition and normalized resolvent rows on the compact state space. -/
def ConservativeAnalyticKernels (A : Set Z) : Prop :=
  ∃ J : G.AnalyticKernels, ∃ N : Set Z,
    A ⊆ N ∧ J.StrictLaws G N ∧
    (∀ t x, J.p t x univ = 1) ∧ (∀ a x, J.r a x univ = ENNReal.ofReal a.val⁻¹) ∧
    (∀ t s : ℝ≥0, G.cap {x | J.p (t + s) x ≠ (J.p s ∘ₖ J.p t) x} = 0) ∧
    ∀ (t s : ℝ≥0), 0 < t → 0 < s → ∀ a b : PositiveRate,
      G.cap {x | ¬ J.LawsAt G t s a b x} = 0

private theorem conservativeAnalyticKernels_from
    [CompactSpace Z] [SecondCountableTopology Z] [T2Space Z] [BorelSpace Z]
    [IsFiniteMeasure m] [MetrizableSpace Z]
    (hD : G.IsDirichlet) (hreg : G.RegularOnCompact)
    (u : D) (hu : G.incl u =ᵐ[m] (1 : Z → ℝ)) (hE : ∀ v, G.energy u v = 0)
    {A : Set Z} (hA : G.cap A = 0) : ConservativeAnalyticKernels G A := by
  obtain ⟨J, N, hAN, hlaws, hp, hr⟩ := G.conservative_kernels_from hD hreg u hu hE hA
  exact ⟨J, N, hAN, hlaws, hp, hr,
    fun t s => ae_iff.mp (G.transition_law_qe hD hreg J t s),
    fun t s ht hs a b => ae_iff.mp (G.kernel_laws_qe hD hreg J t s ht hs a b)⟩

end Contract

private theorem pushed_oneD_ae (c : Coordinates GinSupport) :
    (ginSupportForm.pushForm c.measurableEmbedding_embed).incl oneD
      =ᵐ[supportMeasure.map c.embed] (1 : c.Space → ℝ) :=
  c.measurableEmbedding_embed.ae_map_iff.mpr
    ((ginSupportForm.pushForm_value c.measurableEmbedding_embed oneD).trans supportValue_oneD_ae)

private theorem pushed_energy_oneD (c : Coordinates GinSupport) (v : UnmarkedForm.FormSpace) :
    (ginSupportForm.pushForm c.measurableEmbedding_embed).energy oneD v = 0 :=
  (ginSupportForm.pushForm_energy c.measurableEmbedding_embed oneD v).trans (E_one_left v)

/-- The existing Ginibre regular representation carries the P7a analytic
kernel laws. Conservativity means unit-mass rows on its compact space for
the semigroup and the normalized resolvent. The common polar set contains
the complement of the image of the transported compact nest. -/
theorem ginInf_regular_analyticKernels :
    ∃ c K, ginSupportForm.IsRegularRepresentation c K ∧
      ConservativeAnalyticKernels (ginSupportForm.pushForm c.measurableEmbedding_embed)
        (⋃ n, c.embed '' K n)ᶜ := by
  obtain ⟨c, K, hRep⟩ := ginInf_regularRepresentation
  refine ⟨c, K, hRep, ?_⟩
  have hseed := (ginSupportForm.representation_seed c K hRep).2
  obtain ⟨_, hcount, hmetr, _, _, _, _, _, _, _, hfin, hD, hreg, _⟩ := hRep
  let := hcount
  let := hmetr
  let := hfin
  exact conservativeAnalyticKernels_from _ hD hreg oneD (pushed_oneD_ae c) (pushed_energy_oneD c) hseed

end Ginibre.Dyn.GinRegularKernels
