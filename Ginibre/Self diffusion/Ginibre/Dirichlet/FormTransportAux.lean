import Ginibre.Dirichlet.FormTransport
import Ginibre.Dyn.GinHuntAssociated

/-! Transport between the Ginibre representation, support and configuration space,
and a shared choice of the compact Hunt witness for the transport construction. -/

noncomputable section

namespace Ginibre.Dirichlet.FormTransport

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open ClosedForm Ginibre.ConfSpace Ginibre.Dyn.ConfQuasiRegular Ginibre.Dyn.ConfQRAssembly
open Ginibre.Dyn.GinForm Ginibre.Dyn.UnmarkedForm
open Ginibre.Dyn.GinMarkovProcess (Realization)
open Ginibre.Dyn.GinHuntAssociated (CompactHuntAssociated ginInf_compactHuntAssociated)
open OrdinaryMarkov (eval)

variable (c : Coordinates GinSupport) {K : ℕ → Set GinSupport}
  (hrep : ginSupportForm.IsRegularRepresentation c K)

/-- Pullback to the support intertwines the compact resolvent at every positive rate. -/
theorem ginCompact_resolvent (a : ℝ) (ha : 0 < a)
    (f : Lp ℝ 2 (supportMeasure.map c.embed)) :
    pullLp supportMeasure c.measurableEmbedding_embed ((ginCompactForm c).resolvent a ha f) =
      ginSupportForm.resolvent a ha (pullLp supportMeasure c.measurableEmbedding_embed f) :=
  resolvent_isometry _ _ _ (ginSupportForm.pullLp_pushForm_incl _) a ha f

theorem ginCompact_resolvent_ambient (a : ℝ) (ha : 0 < a)
    (f : Lp ℝ 2 (supportMeasure.map c.embed)) :
    restrictValue.symm (pullLp supportMeasure c.measurableEmbedding_embed
      ((ginCompactForm c).resolvent a ha f)) =
      ginForm.resolvent a ha
        (restrictValue.symm (pullLp supportMeasure c.measurableEmbedding_embed f)) := by
  rw [ginCompact_resolvent]
  exact resolvent_isometry ginForm ginSupportForm restrictValue.symm
    (fun u => restrictValue.symm_apply_apply (i u)) a ha _

/-- Equality q.e. of configuration functions is detected on the support. -/
theorem ginSupport_qe_eq_iff {β : Type*} (u v : Conf → β) :
    ginForm.cap {x | u x ≠ v x} = 0 ↔
      ginSupportForm.cap {x | u x ≠ v x} = 0 := by
  rw [ginSupport_cap_preimage]
  rfl

include hrep in
/-- Pullback preserves the capacity of the entire disagreement set. -/
theorem ginCompact_cap_ne {β : Type*} (f g : c.Space → β) :
    (ginCompactForm c).cap {z | f z ≠ g z} =
      ginSupportForm.cap {x | f (c.embed x) ≠ g (c.embed x)} :=
  ginCompact_cap c hrep _

include hrep in
theorem ginCompact_qe_eq_iff {β : Type*} (f g : c.Space → β) :
    (ginCompactForm c).cap {z | f z ≠ g z} = 0 ↔
      ginSupportForm.cap {x | f (c.embed x) ≠ g (c.embed x)} = 0 := by
  rw [ginCompact_cap_ne c hrep]

include hrep in
theorem ginCompact_qe_eq_ambient_iff {β : Type*} (f g : c.Space → β) (u v : Conf → β)
    (hu : ∀ x : GinSupport, f (c.embed x) = u x)
    (hv : ∀ x : GinSupport, g (c.embed x) = v x) :
    (ginCompactForm c).cap {z | f z ≠ g z} = 0 ↔ ginForm.cap {x | u x ≠ v x} = 0 := by
  rw [ginCompact_qe_eq_iff c hrep, ginSupport_qe_eq_iff]
  simp only [hu, hv]

include hrep in
theorem ginCompact_quasiContinuous_extend {f : GinSupport → ℝ}
    (hf : ginSupportForm.QuasiContinuous f) :
    (ginCompactForm c).QuasiContinuous (Function.extend c.embed f (fun _ => 0)) :=
  quasiContinuous_extend ginSupportForm (ginCompactForm c) c.measurableEmbedding_embed.injective
    (ginCompact_quasiContinuous_iff c hrep) hf

include hrep in
/-- Configuration and compact versions agreeing on the embedded support have
equivalent quasi-continuity properties. -/
theorem ginCompact_quasiContinuous_ambient_iff (g : c.Space → ℝ) (f : Conf → ℝ)
    (h : ∀ x : GinSupport, g (c.embed x) = f x) :
    (ginCompactForm c).QuasiContinuous g ↔ ginForm.QuasiContinuous f := by
  rw [ginCompact_quasiContinuous_iff c hrep, ginSupport_quasiContinuous_iff,
    show g ∘ c.embed = f ∘ (Subtype.val : GinSupport → Conf) from funext h]

include hrep in
theorem ginForm_quasiContinuous_iff_compact_extend (f : Conf → ℝ) :
    ginForm.QuasiContinuous f ↔ (ginCompactForm c).QuasiContinuous
      (Function.extend c.embed (f ∘ (Subtype.val : GinSupport → Conf)) (fun _ => 0)) :=
  (ginCompact_quasiContinuous_ambient_iff c hrep _ f
    (fun x => c.measurableEmbedding_embed.injective.extend_apply _ _ x)).symm

theorem ginCompact_measure_compl_range :
    (supportMeasure.map c.embed) (range c.embed)ᶜ = 0 := by
  rw [Measure.map_apply c.embed.continuous.measurable c.measurableEmbedding_embed.measurableSet_range.compl]
  simp

/-- The full compact Hunt endpoint with dependent fields for its coordinates,
kernels, rational skeleton and realization. -/
structure GinCompactWitness where
  c : Coordinates GinSupport
  K : ℕ → Set GinSupport
  hrep : ginSupportForm.IsRegularRepresentation c K
  J : (ginCompactForm c).AnalyticKernels
  N : Set c.Space
  seed : (⋃ n, c.embed '' K n)ᶜ ⊆ N
  strictLaws : J.StrictLaws (ginCompactForm c) N
  transition_mass : ∀ t x, J.p t x univ = 1
  resolvent_mass : ∀ a x, J.r a x univ = ENNReal.ofReal a.val⁻¹
  transition_add_qe : ∀ t s : ℝ≥0,
    (ginCompactForm c).cap {x | J.p (t+s) x ≠ (J.p s ∘ₖ J.p t) x} = 0
  laws_qe : ∀ t s : ℝ≥0, 0 < t → 0 < s → ∀ a b,
    (ginCompactForm c).cap {x | ¬ J.LawsAt (ginCompactForm c) t s a b x} = 0
  reg : KernelRegularity.Data (ginCompactForm c) J N
  S : RationalSkeleton.Skeleton (ginCompactForm c) J reg
  R : Realization (ginCompactForm c) J reg S
  starts_nonempty : R.Y.Nonempty
  event_nonempty : R.event.Nonempty
  mass : ∀ x ∈ R.Y, S.law x R.event = 1 ∧ R.law x R.goodPaths = 1
  paths : ∀ w ∈ R.goodPaths, ∀ t : ℝ≥0, eval t w ∈ R.Y ∧ eval t w ∉ N
  hunt : CompactHuntAssociated R

/-- Shared choice for P8. Project the representation and realization from this
value whenever proofs on the compact space have to be composed. -/
def ginCompactWitness : GinCompactWitness :=
  Classical.choice (show Nonempty GinCompactWitness from by
    obtain ⟨c, K, hrep, J, N, hseed, hJ, hp, hr, htrans, hfixed,
      reg, S, R, hY, hevent, hmass, hpaths, hHunt⟩ := ginInf_compactHuntAssociated
    exact ⟨⟨c, K, hrep, J, N, hseed, hJ, hp, hr, htrans, hfixed,
      reg, S, R, hY, hevent, hmass, hpaths, hHunt⟩⟩)

end Ginibre.Dirichlet.FormTransport
