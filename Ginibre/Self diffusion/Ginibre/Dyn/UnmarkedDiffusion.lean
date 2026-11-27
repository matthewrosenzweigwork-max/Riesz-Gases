import Ginibre.Dyn.GinConfFiltration
import Ginibre.Dyn.GinConfAssociation

/-! The configuration-space diffusion for the closed ordinary Ginibre form. -/

noncomputable section

namespace Ginibre.Dyn.UnmarkedDiffusion

open Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
open Ginibre.Dirichlet (ClosedForm)
open Ginibre.Dirichlet.DiffusionUniqueness (Path ev pt good competitor)
open Ginibre.Dirichlet.DiffusionReversal (seg revSeg)
open Ginibre.Dirichlet.FormTransport (ginCompactWitness)
open Ginibre.ConfSpace (Conf)
open Ginibre.Dyn.ConfQRAssembly (QuasiRegular ginInf_quasiRegular)
open Ginibre.Dyn.ConfQuasiRegular (GinSupport)
open Ginibre.Dyn.GinConfFiltration (CanonicalHunt)
open Ginibre.Dyn.GinForm (ginForm ginForm_isDirichlet ginForm_semigroup_one)
open Ginibre.Dyn.UnmarkedCore (coreGraph mu)
open Ginibre.Dyn.UnmarkedForm (T i grad E oneV)
open Ginibre.Dyn.UnmarkedFormAux (oneD)

section Contract

variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure X} (G : ClosedForm (Lp ℝ 2 m) D)

/-- Positive-time row integrals for nonnegative square-integrable tests. -/
def posRows (P : Kernel X (Path X)) : Prop :=
  ∀ t : ℝ≥0, 0 < t → ∀ f : X → ℝ, Measurable f → (∀ x, 0 ≤ f x) → ∀ h : MemLp f 2 m,
    let I := fun x => ∫⁻ y, ENNReal.ofReal (f y) ∂(pt P t x)
    G.cap {x | I x = ⊤} = 0 ∧ G.IsQRep (G.semigroup t (h.toLp f)) (fun x => (I x).toReal)

/-- Proper association with the canonical Hunt laws and equilibrium segment reversal. -/
def proper (P : Kernel X (Path X)) : Prop :=
  IsMarkovKernel P ∧ (∃ Y, good G P Y) ∧ CanonicalHunt P ∧
  (∀ t : ℝ≥0, 0 < t → G.RepresentsQC (G.semigroup t) (pt P t)) ∧ posRows G P ∧
  (∀ t, (m ⊗ₘ pt P t).map Prod.swap = m ⊗ₘ pt P t) ∧
  (∀ T, (m.bind P).map (revSeg T) = (m.bind P).map (seg T))

end Contract

/-- The frozen P8 proposition with the CA-P8-1 Borel future-event binder. -/
def node : Prop :=
  T.graph = (coreGraph mu).topologicalClosure ∧
  i oneD = oneV ∧ grad oneD = 0 ∧
  ginForm.IsAssociated ginForm.semigroup ∧ QuasiRegular ginForm ∧ ginForm.IsDirichlet ∧
    FormCalculus.Local E ∧
  (∀ t, ginForm.semigroup t oneV = oneV) ∧
  (∃ P : Kernel Conf (Path Conf), proper ginForm P ∧
    (∀ x, ∀ᵐ w ∂(P x), ev 0 w = x) ∧ (∀ x t, pt P t x univ = 1)) ∧
  ∀ P Q : Kernel Conf (Path Conf), competitor ginForm P → competitor ginForm Q →
    ∃ Y, good ginForm P Y ∧ good ginForm Q Y ∧ ∀ x ∈ Y, P x = Q x

theorem ginInf_unmarked_graph_closure : T.graph = (coreGraph mu).topologicalClosure :=
  UnmarkedForm.graph_grad

theorem ginInf_unmarked_one_in_domain : i oneD = oneV ∧ grad oneD = 0 :=
  ⟨UnmarkedFormAux.i_oneD, UnmarkedFormAux.grad_oneD⟩

theorem ginInf_unmarked_semigroup_one (t : ℝ≥0) : ginForm.semigroup t oneV = oneV :=
  ginForm_semigroup_one t

theorem ginInf_unmarked_local : FormCalculus.Local E :=
  FormCalculus.local_E

theorem ginInf_unmarked_normalContraction (u : UnmarkedForm.FormSpace) {f : ℝ → ℝ}
    (hf : LipschitzWith 1 f) (h0 : f 0 = 0) :
    ∃ v : UnmarkedForm.FormSpace, (⇑(i v)) =ᵐ[mu] (fun ξ => f (i u ξ)) ∧ E v v ≤ E u u :=
  FormCalculus.normalContraction_operates u hf h0

/-- The fixed Borel co-polar set of starts for the configuration diffusion. -/
abbrev goodStartSet : Set Conf := GinConfKernel.confGood

theorem ginInf_unmarked_good : good ginForm GinConfKernel.P goodStartSet :=
  GinConfKernel.P_good

theorem measurableSet_goodStartSet : MeasurableSet goodStartSet :=
  ginInf_unmarked_good.1

theorem cap_compl_goodStartSet : ginForm.cap goodStartSetᶜ = 0 :=
  ginInf_unmarked_good.2.1

theorem measure_compl_goodStartSet : mu goodStartSetᶜ = 0 :=
  Dirichlet.DiffusionUniqueness.measure_zero_of_polar ginForm cap_compl_goodStartSet

theorem measure_goodStartSet : mu goodStartSet = 1 :=
  (prob_compl_eq_zero_iff measurableSet_goodStartSet).mp measure_compl_goodStartSet

theorem goodStartSet_nonempty : goodStartSet.Nonempty := by
  by_contra he
  have hm := measure_goodStartSet
  rw [Set.not_nonempty_iff_eq_empty.mp he, measure_empty] at hm
  exact zero_ne_one hm

theorem ae_unmarked_good_paths {x : Conf} (hx : x ∈ goodStartSet) :
    ∀ᵐ w ∂(GinConfKernel.P x), ev 0 w = x ∧ ∀ t, ev t w ∈ goodStartSet :=
  ginInf_unmarked_good.2.2 x hx

/-- The support transport uses the realization and coordinates of the shared P8 witness. -/
theorem ginInf_unmarked_transportOn (x : GinSupport)
    (hx : ginCompactWitness.c.embed x ∈ GinConfKernel.Y) :
    (GinConfKernel.P_S x).map GinConfKernel.forward =
      ginCompactWitness.R.law (ginCompactWitness.c.embed x) :=
  GinConfKernel.transportOn x hx

theorem ginInf_unmarked_proper : proper ginForm GinConfKernel.P :=
  ⟨GinConfKernel.P_isMarkovKernel, ⟨goodStartSet, ginInf_unmarked_good⟩,
    GinConfFiltration.canonicalHunt_P, GinConfAssociation.P_representsQC,
    GinConfAssociation.P_posRows, GinConfAssociation.P_swap_symmetric,
    GinConfAssociation.P_segment_reversal⟩

/-- The fixed configuration diffusion belongs to its own uniqueness class. -/
theorem ginInf_unmarked_competitor : competitor ginForm GinConfKernel.P :=
  GinConfAssociation.P_competitor

/-- Two competitors agree as path measures on one common Borel co-polar
set of starts that is invariant for both laws. -/
theorem ginInf_unmarked_unique {P Q : Kernel Conf (Path Conf)}
    (hP : competitor ginForm P) (hQ : competitor ginForm Q) :
    ∃ Y, good ginForm P Y ∧ good ginForm Q Y ∧ ∀ x ∈ Y, P x = Q x :=
  Dirichlet.DiffusionUniqueness.exists_common_good ginForm ginForm_isDirichlet
    ginInf_unmarked_competitor GinConfKernel.P_canRefineGood hP hQ

/-- Quasi-regular association of a conservative diffusion with the closed
unmarked Ginibre form on Conf. It is unique among diffusions satisfying the
competitor contract, up to quasi-everywhere starting points. -/
theorem ginInf_unmarked_quasiRegularDiffusion : node :=
  ⟨ginInf_unmarked_graph_closure, ginInf_unmarked_one_in_domain.1,
    ginInf_unmarked_one_in_domain.2, ginForm.isAssociated, ginInf_quasiRegular,
    ginForm_isDirichlet, ginInf_unmarked_local, ginInf_unmarked_semigroup_one,
    ⟨GinConfKernel.P, ginInf_unmarked_proper, GinConfKernel.P_normal, GinConfKernel.P_mass⟩,
    fun _ _ => ginInf_unmarked_unique⟩

/-- The frozen node and the properties of its particular, shared kernel.
This includes the competitor certificate required by repair R1. -/
theorem ginInf_unmarked_quasiRegularDiffusion_with_witness :
    node ∧ proper ginForm GinConfKernel.P ∧
      (∀ x, ∀ᵐ w ∂(GinConfKernel.P x), ev 0 w = x) ∧
      (∀ x t, pt GinConfKernel.P t x univ = 1) ∧
      competitor ginForm GinConfKernel.P ∧ CanonicalHunt GinConfKernel.P ∧
      ∀ T, (mu.bind GinConfKernel.P).map (revSeg T) = (mu.bind GinConfKernel.P).map (seg T) :=
  ⟨ginInf_unmarked_quasiRegularDiffusion, ginInf_unmarked_proper,
    GinConfKernel.P_normal, GinConfKernel.P_mass, ginInf_unmarked_competitor,
    GinConfFiltration.canonicalHunt_P, GinConfAssociation.P_segment_reversal⟩

end Ginibre.Dyn.UnmarkedDiffusion
