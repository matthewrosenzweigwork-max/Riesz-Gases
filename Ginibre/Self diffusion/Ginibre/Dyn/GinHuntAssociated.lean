import Ginibre.Dirichlet.HuntProcess
import Ginibre.Dirichlet.ProperAssociation

/-! The P7b-2b endpoint on the compact regular representation. -/

noncomputable section
namespace Ginibre.Dyn.GinHuntAssociated

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Ginibre.Dirichlet ClosedForm AugmentedFiltration StrongMarkov HuntProcess
open CadlagExtension (Paths)
open OrdinaryMarkov (eval)
open Ginibre.Dyn.ConfQRAssembly (ginSupportForm)
open Ginibre.Dyn.GinMarkovProcess (Realization ginSpec_nonvacuous)

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
  {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure Z} {G : ClosedForm (Lp ℝ 2 m) D} {J : G.AnalyticKernels}
  {N : Set Z} {reg : KernelRegularity.Data G J N} {S : RationalSkeleton.Skeleton G J reg}

/-- The Hunt conditions and proper association for the same realization, with the
universal-filtration conditions interpreted under every trimmed initial law. -/
structure CompactHuntAssociated (R : Realization G J reg S) : Prop extends CompactHunt R where
  transition_zero : R.transition 0 = Kernel.id
  representsQC : ∀ t : ℝ≥0, 0 < t → G.RepresentsQC (G.semigroup t) (R.transition t)
  symmetric : ∀ t : ℝ≥0, (m ⊗ₘ R.transition t).map Prod.swap = m ⊗ₘ R.transition t
  eq_analytic_qe : ∀ t : ℝ≥0, 0 < t → ∃ A : Set Z,
    MeasurableSet A ∧ G.cap A = 0 ∧ ∀ x ∉ A, R.transition t x = J.p t x

/-- The existential shift and filtration statements in the paper contract,
with the representatives and symmetry for this realization's transitions. -/
theorem CompactHuntAssociated.contract {R : Realization G J reg S} (h : CompactHuntAssociated R) :
    (∃ θ : ℝ≥0 → Paths Z → Paths Z,
      Measurable (Function.uncurry θ) ∧
      (∀ s t w, eval s (θ t w) = eval (t+s) w) ∧
      ∀ v : ProbabilityMeasure Z, ∃ F : Filtration ℝ≥0 (fixedAmbient (Mix R.law v)),
        (∀ t, F t = completedAt (Mix R.law v) t) ∧ F.IsRightContinuous ∧
        StrongAt (Mix R.law v) R.transition F ∧ QLCAt (Mix R.law v) F ∧
        WholeAt (Mix R.law v) R.law θ F) ∧
    (∃ F : Filtration ℝ≥0 (universalAmbient R.law),
        (∀ t, F t = universalAt R.law t) ∧ F.IsRightContinuous) ∧
    (∀ t : ℝ≥0, 0 < t → G.RepresentsQC (G.semigroup t) (R.transition t)) ∧
    (∀ t : ℝ≥0, (m ⊗ₘ R.transition t).map Prod.swap = m ⊗ₘ R.transition t) :=
  ⟨⟨ShiftMarkov.shift, h.shift_measurable, h.shift_eval,
      fun v => ⟨mixFiltration R.law v, h.mix v⟩⟩,
    ⟨universalFiltration R.law, h.universal⟩, h.representsQC, h.symmetric⟩

/-- Combine the generic Hunt and proper-association theorems on a single realization. -/
theorem compactHuntAssociated [CompactSpace Z] [BorelSpace Z] [TopologicalSpace.MetrizableSpace Z]
    [SecondCountableTopology Z] [IsFiniteMeasure m]
    (R : Realization G J reg S) (hJ : J.StrictLaws G N)
    (hD : G.IsDirichlet) (hreg : G.RegularOnCompact) :
    CompactHuntAssociated R where
  toCompactHunt := compactHunt R
  transition_zero := R.transition_zero
  representsQC := ProperAssociation.transition_representsQC R hD hreg
  symmetric := ProperAssociation.transition_symmetric R hJ
  eq_analytic_qe := ProperAssociation.transition_eq_analytic_qe R hD hreg

/-- A conservative Hunt process properly associated with the Ginibre Dirichlet
form **on the compact regular representation**, using the realization from
`ginSpec_nonvacuous`. Transport to configuration space, continuity of the
configuration paths (the diffusion assertion), conservativity after transport,
and uniqueness up to quasi-everywhere starts are deferred to P8. -/
theorem ginInf_compactHuntAssociated :
    ∃ c K, ginSupportForm.IsRegularRepresentation c K ∧
      let G := ginSupportForm.pushForm c.measurableEmbedding_embed
      ∃ J : G.AnalyticKernels, ∃ N : Set c.Space, (⋃ n, c.embed '' K n)ᶜ ⊆ N ∧
        J.StrictLaws G N ∧ (∀ t x, J.p t x univ = 1) ∧
        (∀ a x, J.r a x univ = ENNReal.ofReal a.val⁻¹) ∧
        (∀ t s : ℝ≥0, G.cap {x | J.p (t+s) x ≠ (J.p s ∘ₖ J.p t) x} = 0) ∧
        (∀ t s : ℝ≥0, 0 < t → 0 < s → ∀ a b, G.cap {x | ¬ J.LawsAt G t s a b x} = 0) ∧
        ∃ reg : KernelRegularity.Data G J N, ∃ S : RationalSkeleton.Skeleton G J reg,
          ∃ R : Realization G J reg S, R.Y.Nonempty ∧ R.event.Nonempty ∧
            (∀ x ∈ R.Y, S.law x R.event = 1 ∧ R.law x R.goodPaths = 1) ∧
            (∀ w ∈ R.goodPaths, ∀ t : ℝ≥0, eval t w ∈ R.Y ∧ eval t w ∉ N) ∧
            CompactHuntAssociated R := by
  obtain ⟨c, K, hrep, J, N, hseed, hJ, hp, hr, htrans, hfixed,
    reg, S, R, hY, hevent, hmass, hpaths⟩ := ginSpec_nonvacuous
  have hrep' := hrep
  obtain ⟨hcpt, hsecond, hmetric, _, _, _, _, _, _, _, hfin, hD, hreg, _⟩ := hrep'
  let _ := hcpt
  let _ := hsecond
  let _ := hmetric
  let _ := hfin
  exact ⟨c, K, hrep, J, N, hseed, hJ, hp, hr, htrans, hfixed,
    reg, S, R, hY, hevent, hmass, hpaths, compactHuntAssociated R hJ hD hreg⟩

end Ginibre.Dyn.GinHuntAssociated
