import Ginibre.OsadaMatch.PublishedEndpoint
import Ginibre.Dyn.UnmarkedDiffusion

/-! The literal upper form and the pinned unmarked form share values, energies,
capacity and the continuous-path competitor class. -/

noncomputable section

namespace Ginibre.OsadaMatch

open MeasureTheory ProbabilityTheory Set
open Ginibre.ConfSpace (Conf)
open Ginibre.Dirichlet.ClosedForm
open Ginibre.Dirichlet.DiffusionUniqueness (good competitor CanRefineGood pt)
open Ginibre.Dyn.GinForm (ginForm ginForm_isDirichlet)
open Ginibre.Dyn.VanIdentification (UPath)

open scoped ENNReal NNReal

/-- The graph-domain identification leaves the weighted Hilbert coordinates fixed. -/
def upperFormDomainEquiv : UpperFormSpace ≃ₗᵢ[ℝ] Ginibre.Dyn.UnmarkedForm.FormSpace :=
  LinearIsometryEquiv.ofEq upperFormSubspace Ginibre.Dyn.UnmarkedForm.formSubspace
    upperFormSubspace_eq

theorem upperFormDomainEquiv_coe (u : UpperFormSpace) :
    (upperFormDomainEquiv u : Weighted) = (u : Weighted) :=
  rfl

theorem upperFormDomainEquiv_incl (u : UpperFormSpace) :
    ginForm.incl (upperFormDomainEquiv u) = upperForm.incl u :=
  rfl

theorem upperFormDomainEquiv_energy (u v : UpperFormSpace) :
    ginForm.energy (upperFormDomainEquiv u) (upperFormDomainEquiv v) = upperForm.energy u v :=
  rfl

theorem upperForm_isDirichlet : upperForm.IsDirichlet := by
  intro u
  obtain ⟨v, hv, he⟩ := ginForm_isDirichlet (upperFormDomainEquiv u)
  refine ⟨upperFormDomainEquiv.symm v, ?_, ?_⟩
  · simpa only [← upperFormDomainEquiv_incl, LinearIsometryEquiv.apply_symm_apply] using hv
  · simpa only [← upperFormDomainEquiv_energy, LinearIsometryEquiv.apply_symm_apply] using he

theorem upperForm_admissible_iff (A : Set Conf) (u : UpperFormSpace) :
    u ∈ upperForm.admissible A ↔ upperFormDomainEquiv u ∈ ginForm.admissible A := by
  simp only [admissible, mem_ofPred_eq, upperFormDomainEquiv_incl]

/-- The same majorizers have the same form norm, for any constraint set. -/
theorem upperForm_capOpen_eq (A : Set Conf) : upperForm.capOpen A = ginForm.capOpen A := by
  apply le_antisymm
  · refine le_iInf fun v => ?_
    have hv : upperFormDomainEquiv.symm v.1 ∈ upperForm.admissible A :=
      (upperForm_admissible_iff A _).2 (by simpa only [upperFormDomainEquiv.apply_symm_apply]
        using v.2)
    simpa only [upperFormDomainEquiv.symm.norm_map] using upperForm.capOpen_le hv
  · refine le_iInf fun u => ?_
    have hu := (upperForm_admissible_iff A u.1).1 u.2
    simpa only [upperFormDomainEquiv.norm_map] using ginForm.capOpen_le hu

/-- Outer one-capacity agrees as a function on all sets of configurations. -/
theorem upperForm_cap_eq : upperForm.cap = ginForm.cap := by
  funext A
  simp only [cap, upperForm_capOpen_eq]

theorem upperForm_isCapNest_iff (K : ℕ → Set Conf) :
    upperForm.IsCapNest K ↔ ginForm.IsCapNest K := by
  simp only [IsCapNest, upperForm_cap_eq]

theorem upperForm_supported_eq_preimage (A : Set Conf) :
    upperForm.supported A = upperFormDomainEquiv ⁻¹' ginForm.supported A := by
  ext u
  simp only [supported, mem_preimage, mem_ofPred_eq, upperFormDomainEquiv_incl]

theorem upperForm_isENest_iff (K : ℕ → Set Conf) :
    upperForm.IsENest K ↔ ginForm.IsENest K := by
  simp only [IsENest, upperForm_supported_eq_preimage, ← preimage_iUnion]
  have h :
      Dense (upperFormDomainEquiv ⁻¹' ⋃ i, ginForm.supported (K i)) ↔
        Dense (⋃ i, ginForm.supported (K i)) :=
    upperFormDomainEquiv.toHomeomorph.isOpenQuotientMap.dense_preimage_iff
  rw [h]

theorem upperForm_quasiContinuous_iff (f : Conf → ℝ) :
    upperForm.QuasiContinuous f ↔ ginForm.QuasiContinuous f := by
  simp only [QuasiContinuous, upperForm_isCapNest_iff]

theorem upperForm_isQRep_iff (v : H) (f : Conf → ℝ) :
    upperForm.IsQRep v f ↔ ginForm.IsQRep v f := by
  simp only [IsQRep, upperForm_quasiContinuous_iff]

theorem upperForm_representsQC_iff (T : H →L[ℝ] H) (Q : Kernel Conf Conf) :
    upperForm.RepresentsQC T Q ↔ ginForm.RepresentsQC T Q := by
  simp only [RepresentsQC, upperForm_isQRep_iff]

theorem upperForm_representsQC_semigroup_iff (t : ℝ≥0) (Q : Kernel Conf Conf) :
    upperForm.RepresentsQC (upperForm.semigroup t) Q ↔ ginForm.RepresentsQC (ginForm.semigroup t) Q := by
  rw [upperForm_semigroup_fun_eq]
  exact upperForm_representsQC_iff _ Q

theorem upperForm_good_iff (R : Kernel Conf UPath) (Y : Set Conf) :
    good upperForm R Y ↔ good ginForm R Y := by
  simp only [good, upperForm_cap_eq]

theorem upperForm_canRefineGood_iff (R : Kernel Conf UPath) :
    CanRefineGood upperForm R ↔ CanRefineGood ginForm R := by
  simp only [CanRefineGood, upperForm_cap_eq, upperForm_good_iff]

/-- The same kernel satisfies the frozen competitor predicate on either form. -/
theorem upperForm_competitor_iff (R : Kernel Conf UPath) :
    competitor upperForm R ↔ competitor ginForm R := by
  simp only [competitor, upperForm_good_iff, upperForm_representsQC_semigroup_iff]

theorem upperForm_P_competitor : competitor upperForm Ginibre.Dyn.GinConfKernel.P :=
  (upperForm_competitor_iff _).2 Ginibre.Dyn.UnmarkedDiffusion.ginInf_unmarked_competitor

theorem upperForm_P_representsQC (t : ℝ≥0) (ht : 0 < t) :
    upperForm.RepresentsQC (upperForm.semigroup t) (pt Ginibre.Dyn.GinConfKernel.P t) :=
  (upperForm_representsQC_semigroup_iff t _).2 (Ginibre.Dyn.GinConfAssociation.P_representsQC t ht)

theorem upperForm_P_canRefineGood : CanRefineGood upperForm Ginibre.Dyn.GinConfKernel.P :=
  (upperForm_canRefineGood_iff _).2 Ginibre.Dyn.GinConfKernel.P_canRefineGood

end Ginibre.OsadaMatch
