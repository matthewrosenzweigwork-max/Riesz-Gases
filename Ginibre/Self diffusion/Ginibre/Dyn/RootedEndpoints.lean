import Ginibre.Dyn.MarkedIdentity
import Ginibre.Dyn.RootedReversal
import Ginibre.Dyn.SegmentLaw

/-! The coupled and rooted endpoints with their marked competitor premise discharged. -/

namespace Ginibre.Dyn.RootedEndpoints

/-- The coupled path law is a competitor of the pinned coupled form and
is the recentered path law of the carried mark. -/
theorem ginInf_coupled_path : JointCoupledIdentification.pathTarget :=
  JointCoupledIdentification.ginInf_coupled_pathTarget_of_markedCompetitor
    MarkedIdentity.ginInf_marked_competitor

/-- The repaired dD1 contract for the ordinary coupled form and its path law. -/
theorem ginInf_coupledIdentification :
    CoupledForm.analyticTarget ∧ JointCoupledIdentification.pathTarget :=
  ⟨CoupledForm.ginInf_coupled_analytic, ginInf_coupled_path⟩

/-- Translation covariance and the Palm-rooted joint kernel for the pinned law. -/
theorem ginInf_jointTranslationCovariance : JointCovariance.D3 :=
  JointCovariance.ginInf_jointTranslationCovariance_dep MarkedIdentity.ginInf_marked_competitor

/-- The counted root law, its Palm marginals, and domination before centering. -/
theorem ginInf_rootLaw : RootLaw.D4 :=
  RootLaw.ginInf_rootLaw_dep MarkedIdentity.ginInf_marked_competitor

/-- Reversal of the full centered segment and of the displacement–force pair. -/
theorem ginInf_rootedPathReversal : RootedReversal.D5 :=
  RootedReversal.ginInf_rootedPathReversal_dep MarkedIdentity.ginInf_marked_competitor

/-- Stationary vector increments under the counted rooted probability. -/
theorem ginInf_segmentLaw : SegmentLaw.E5 :=
  SegmentLaw.ginInf_segmentLaw_dep MarkedIdentity.ginInf_marked_competitor

end Ginibre.Dyn.RootedEndpoints
