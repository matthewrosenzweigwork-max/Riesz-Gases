import Ginibre.Dyn.RootedSDE
import Ginibre.Dyn.LabelChartMartingaleGlobal
import Ginibre.Dyn.EnvironmentRowIdentification
import Ginibre.Dyn.T6Short

/-! Final assembly for the equilibrium-initial-law Ginibre terminal. -/

namespace Ginibre.Dyn.T6Final

open MeasureTheory
open scoped NNReal
open RelativeForm (relativeForm)

theorem ginInf_E3 : RootedSDE.E3 :=
  RootedSDE.ginInf_rootedSDE_of_bundle
    (RootedSDE.chartBundle_of_compensatedExp
      (fun _ a θ => LabelChartMartingaleGlobal.compensatedExp_martingale a θ))

theorem ginInf_rootedDriverMoments : PhysicalEndpointVariance.RootedDriverMoments :=
  RootedSDE.rootedDriverMoments_of_E3 ginInf_E3

private theorem twoTimeTarget_eq :
    PhysicalEndpointVariance.TwoTimeTarget = EnvironmentRowIdentification.TwoTimeStatement :=
  rfl

theorem ginInf_varianceEndpoint : PhysicalEndpointVariance.VarianceEndpoint :=
  PhysicalEndpointVariance.ginInf_variance_endpoint_of_twoTime
    (twoTimeTarget_eq.symm ▸ EnvironmentRowIdentification.ginInf_twoTimeIdentification)
    ginInf_rootedDriverMoments

private theorem varianceEndpoint_iff :
    PhysicalEndpointVariance.VarianceEndpoint ↔ VarianceT3.E4Endpoint relativeForm := by
  have hroot : SegmentLaw.root = RootLaw.rootLaw :=
    (RootedEndpoints.ginInf_rootLaw.2.1 0 1 zero_lt_one).1
  unfold VarianceT3.E4Endpoint VarianceT3.VarianceData VarianceT3.v
  rw [hroot]
  rfl

theorem ginInf_E4Endpoint : VarianceT3.E4Endpoint relativeForm :=
  varianceEndpoint_iff.mp ginInf_varianceEndpoint

theorem ginInf_E4Full : VarianceT3.E4Full relativeForm :=
  VarianceT3.ginInf_variance_full_of_endpoint ginInf_E4Endpoint

/-- The dF1 bounded witness on the counted rooted law, for every positive time. -/
def BoundedWitnessStatement : Prop :=
  ∀ T : ℝ, 0 < T →
    2 * Ginibre.Static.T1a.witness^2 / 7 ≤
      ∫ w : JointCovariance.JointPath,
        GinibreWitness.phi ((Real.sqrt T)⁻¹ • (w T.toNNReal).1) ∂(RootLaw.rootLaw)

theorem ginInf_boundedWitness : BoundedWitnessStatement :=
  BoundedWitnessGinibre.ginInf_boundedWitness_of_E4 ginInf_E4Full

/-- The stationary-Palm Ginibre tagged diffusion has strictly positive
self-diffusion d = dCoef ≥ d₀ > 0. For every process satisfying Van's
defining properties of upper-form association (with its compatible labelled
version), the published path collapse in [Van] Theorem 1.1 and Remark 1.1
(p. 1328) fails. The refutation concerns that equilibrium-initial-law path
claim. The static equality α[μGin] = O and the internal [VanPre] Lemma 4.4
are outside its scope. Applying the comparison to Van's published
quasi-everywhere-defined family requires the standard μ-null Borel
modification of caveat C1. -/
theorem ginInf_T6_short : T6.T6Short :=
  T6.ginInf_T6_short_of_E3 ginInf_E3 ginInf_E4Full

theorem ginInf_not_publishedCollapse_pinned :
    ¬ GinibreCenter.PublishedCollapse UnmarkedCore.mu VanIdentification.P T6.labelTrajectory := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hrefute⟩ := ginInf_T6_short
  obtain ⟨R, Q, hR, hQ⟩ := VanIdentification.versions_nonempty
  exact fun hc => hrefute R Q hR hQ ((T6.publishedCollapse_iff_pinned R Q hR hQ).mpr hc)

end Ginibre.Dyn.T6Final
