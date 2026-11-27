import Ginibre.OsadaMatch.UpperCapacityTransport
import Ginibre.Dyn.NonCollisionCap

/-! Comparison of continuous path laws for the literal upper Ginibre form. -/

noncomputable section

namespace Ginibre.OsadaMatch

open MeasureTheory ProbabilityTheory Set
open Ginibre.ConfSpace (Conf)
open Ginibre.Dirichlet.DiffusionUniqueness (competitor good measure_zero_of_polar)
open Ginibre.Dyn.AtomBranches (Ssi isGδ_Ssi)
open Ginibre.Dyn.GinConfKernel (P P_canRefineGood)
open Ginibre.Dyn.GinForm (ginForm ginForm_isDirichlet)
open Ginibre.Dyn.NonCollisionCap (cap_compl_Ssi)
open Ginibre.Dyn.UnmarkedCore (mu)
open Ginibre.Dyn.UnmarkedDiffusion (ginInf_unmarked_competitor ginInf_unmarked_unique)
open Ginibre.Dyn.VanIdentification (UPath)

/-- The frozen competitor class consists of Borel Markov kernels on continuous
configuration paths, with normality and all-time invariance on a Borel co-polar
start set and the deterministic whole-future Markov identity there. At every
positive time the actual row integrals of bounded Borel tests must be
quasi-continuous representatives of the upper semigroup. For every kernel in
this class, one Borel co-polar subset of the simple infinite configurations
is invariant for both kernels and their whole path laws agree there. -/
theorem upperSource_eq_qe {R : Kernel Conf UPath} (h : competitor upperForm R) :
    ∃ Y : Set Conf, Y ⊆ Ssi ∧ good upperForm R Y ∧ good upperForm P Y ∧
      ∀ x ∈ Y, R x = P x := by
  have hR := (upperForm_competitor_iff R).mp h
  obtain ⟨A, _, hAP, hEq⟩ := ginInf_unmarked_unique hR ginInf_unmarked_competitor
  have hCap : ginForm.cap (A ∩ Ssi)ᶜ = 0 := by
    rw [compl_inter]
    exact measure_union_null (μ := ginForm.capacityOuterMeasure ginForm_isDirichlet)
      hAP.2.1 cap_compl_Ssi
  obtain ⟨Y, hYA, hYP⟩ :=
    P_canRefineGood (A ∩ Ssi) (hAP.1.inter isGδ_Ssi.measurableSet) hCap
  have hRows (x : Conf) (hx : x ∈ Y) : R x = P x := hEq x (hYA hx).1
  have hYR : good ginForm R Y := by
    refine ⟨hYP.1, hYP.2.1, ?_⟩
    intro x hx
    rw [hRows x hx]
    exact hYP.2.2 x hx
  exact ⟨Y, fun _ hx => (hYA hx).2, (upperForm_good_iff R Y).mpr hYR,
    (upperForm_good_iff P Y).mpr hYP, hRows⟩

/-- Equality of the continuous path rows under the ordinary Ginibre start law. -/
theorem upperSource_eq_ae {R : Kernel Conf UPath} (h : competitor upperForm R) :
    (⇑R : Conf → Measure UPath) =ᵐ[mu] P := by
  obtain ⟨Y, _, hYR, _, hEq⟩ := upperSource_eq_qe h
  have hFull : ∀ᵐ x ∂mu, x ∈ Y :=
    mem_ae_iff.mpr (measure_zero_of_polar upperForm hYR.2.1)
  exact hFull.mono hEq

/-- Equality of the equilibrium mixtures as measures on the whole path space. -/
theorem upperSource_bind_eq {R : Kernel Conf UPath} (h : competitor upperForm R) :
    mu.bind R = mu.bind P :=
  Measure.bind_congr_right (upperSource_eq_ae h)

end Ginibre.OsadaMatch
