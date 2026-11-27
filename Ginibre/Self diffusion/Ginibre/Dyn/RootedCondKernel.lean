import Ginibre.Dyn.RootedEndpoints
import Mathlib.Probability.Kernel.CondDistrib

/-! Disintegrate the pinned counted rooted law over its initial environment. -/

namespace Ginibre.Dyn.RootedCondKernel

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory
open Ginibre.ConfSpace (Conf)
open Ginibre.Dirichlet.DiffusionUniqueness (Path)
open GinibrePalm (palmLaw)
open JointCovariance (D3 JointPath rootKernel)
open RootLaw (D4 rootLaw)

noncomputable section

/-- The displacement path, namely the first coordinate of a rooted joint path. -/
def disp (w : JointPath) : Path ℂ :=
  (⟨Prod.fst, continuous_fst⟩ : C(ℂ × Conf, ℂ)).comp w

/-- The initial environment of a rooted joint path. -/
def Y0 (w : JointPath) : Conf := (w 0).2

theorem measurable_disp : Measurable disp :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (ContinuousMap.measurable_eval t).fst

theorem measurable_Y0 : Measurable Y0 :=
  (ContinuousMap.measurable_eval 0).snd

local instance : IsCompletelyMetrizableSpace JointPath := by
  let := upgradeIsCompletelyMetrizable (ℂ × Conf)
  infer_instance

local instance : PolishSpace JointPath where

/-- The existing compact-open Borel measurable space is standard Borel. -/
theorem jointPath_standardBorel : StandardBorelSpace JointPath := inferInstance

/-- The retained dL1 contract, with every Borel initial and path event. -/
def IsRootedCondKernel (J : Kernel Conf JointPath) : Prop :=
  IsMarkovKernel J ∧
    (∀ᵐ η ∂palmLaw, ∀ᵐ w ∂(J η), Y0 w = η) ∧
    ∀ (A : Set Conf) (B : Set JointPath), MeasurableSet A → MeasurableSet B →
      (∫⁻ η in A, J η B ∂palmLaw) = rootLaw (B ∩ Y0 ⁻¹' A)

theorem ginInf_rootedCondKernel_dep (h3 : D3) (_h4 : D4) :
    IsRootedCondKernel rootKernel := by
  have hstart : ∀ᵐ η ∂palmLaw, ∀ᵐ w ∂rootKernel η, Y0 w = η :=
    h3.2.2.2.mono fun _ h => h.mono fun _ hw => congrArg Prod.snd hw
  refine ⟨h3.1, hstart, fun A B hA hB => ?_⟩
  rw [← lintegral_indicator hA, rootLaw,
    Measure.bind_apply (hB.inter (measurable_Y0 hA)) rootKernel.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hstart] with η hη
  by_cases h : η ∈ A
  · rw [indicator_of_mem h]
    apply measure_congr
    filter_upwards [hη] with w hw
    simp [mem_inter_iff, mem_preimage, hw, h]
  · rw [indicator_of_notMem h, ← measure_empty (μ := rootKernel η)]
    apply measure_congr
    filter_upwards [hη] with w hw
    simp [mem_inter_iff, mem_preimage, hw, h]

/-- The disintegration as one equality of measures on environments and paths. -/
theorem map_Y0_id_eq_compProd (h : IsRootedCondKernel rootKernel) :
    rootLaw.map (fun w => (Y0 w, w)) = palmLaw ⊗ₘ rootKernel := by
  apply Measure.ext_prod
  intro A B hA hB
  have hpair : Measurable (fun w : JointPath => (Y0 w, w)) := measurable_Y0.prodMk measurable_id
  rw [Measure.map_apply hpair (hA.prod hB),
    Measure.compProd_apply_prod hA hB, h.2.2 A B hA hB]
  congr 1
  ext w
  simp [and_comm]

/-- The space contains the constant path at the zero tag and empty configuration. -/
theorem jointPath_nonempty : Nonempty JointPath :=
  ⟨ContinuousMap.const ℝ≥0 ((0 : ℂ), Ginibre.ConfSpace.ofTuple (fun _ : Fin 0 => (0 : ℂ)))⟩

attribute [local instance] jointPath_nonempty

/-- The pinned kernel agrees Palm-almost everywhere with Mathlib's version. -/
theorem condDistrib_ae_eq_rootKernel_dep (h3 : D3) (h4 : D4) :
    condDistrib (id : JointPath → JointPath) Y0 rootLaw =ᵐ[palmLaw] rootKernel := by
  have hMarginal : rootLaw.map Y0 = palmLaw := h4.2.2.1 0
  rw [← hMarginal]
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_Y0 measurable_id
  rw [hMarginal]
  exact map_Y0_id_eq_compProd (ginInf_rootedCondKernel_dep h3 h4)

/-- The retained dL1 endpoint on the counted Palm-rooted process. -/
theorem ginInf_rootedCondKernel : IsRootedCondKernel rootKernel :=
  ginInf_rootedCondKernel_dep RootedEndpoints.ginInf_jointTranslationCovariance
    RootedEndpoints.ginInf_rootLaw

/-- The Mathlib conditional distribution on the same pinned rooted law. -/
theorem condDistrib_ae_eq_rootKernel :
    condDistrib (id : JointPath → JointPath) Y0 rootLaw =ᵐ[palmLaw] rootKernel :=
  condDistrib_ae_eq_rootKernel_dep RootedEndpoints.ginInf_jointTranslationCovariance
    RootedEndpoints.ginInf_rootLaw

end

end Ginibre.Dyn.RootedCondKernel
