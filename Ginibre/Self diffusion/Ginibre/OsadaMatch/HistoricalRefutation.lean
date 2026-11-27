import Ginibre.OsadaMatch.LowerWindows
import Ginibre.OsadaMatch.HistoricalUpperProcess
import Ginibre.OsadaMatch.UpperProcessEquivalence
import Ginibre.OsadaMatch.HistoricalVan11




noncomputable section

namespace Ginibre.OsadaMatch

open Filter MeasureTheory ProbabilityTheory Set
open Ginibre.ConfSpace (Conf)
open Ginibre.Dirichlet.DiffusionUniqueness (competitor good)
open Ginibre.Dyn.AtomBranches (Ssi WNE)
open Ginibre.Dyn.GinConfFiltration (CanonicalHunt)
open Ginibre.Dyn.GinConfKernel (P)
open Ginibre.Dyn.T6 (VanRefutation labelTrajectory)
open Ginibre.Dyn.UnmarkedCore (coreGraph mu)
open Ginibre.Dyn.UnmarkedDiffusion (goodStartSet)
open Ginibre.Dyn.VanIdentification
  (Init Labels UPath eval0 vanUpperAssoc_of_competitor vanConditional vanConditional_version)
open GinibreCenter (PublishedCollapse rescale)
open scoped NNReal Topology BoundedContinuousFunction




theorem ginInf_OMH_candidate_attached
    (R : Kernel Conf UPath) (hR : competitor upperForm R)
    (a : AdmissibleLabel) (q : Init → Measure Labels)
    (hAttach : ∀ᵐ ξ ∂mu, q (a.label ξ) = (R ξ).map (labelLift a)) :
    ¬ PublishedCollapse (mu.map a.label) q labelTrajectory := by
  have hAssoc := vanUpperAssoc_of_competitor ((upperForm_competitor_iff R).mp hR)
  have hRefute : VanRefutation := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := Ginibre.Dyn.T6Final.ginInf_T6_short
    exact h
  have hQ := vanConditional_version hAssoc
  exact fun hc => hRefute R (vanConditional R hAssoc.1) hAssoc hQ
    ((publishedCollapse_pinned_iff_attached hAssoc hQ a hAttach).mpr hc)



theorem ginInf_OMH_candidate_unmarked :
    ∀ (R : Kernel Conf UPath), competitor upperForm R → ∀ a : AdmissibleLabel,
      (∀ ξ, unmarkedLabelRows R a ξ = (R ξ).map (labelLift a)) ∧
      (mu.bind R).map (fun w => (w 0, labelLift a w)) = mu ⊗ₘ unmarkedLabelRows R a ∧
      ((mu ⊗ₘ unmarkedLabelRows R a).map (fun p : Conf × Labels => (a.label p.1, p.2))) =
        (relabelledLaw R a).map (fun v => (eval0 v, v)) ∧
      ¬ PublishedCollapse mu (unmarkedLabelRows R a) labelTrajectory := by
  intro R hR a
  have hAssoc := vanUpperAssoc_of_competitor ((upperForm_competitor_iff R).mp hR)
  obtain ⟨q, _, hAttach⟩ := upperSource_labelLaw hAssoc a
  exact ⟨unmarkedLabelRows_apply R a, unmarked_label_disintegration hAssoc a,
    historicalLift_joint_indexing hAssoc a, fun hc =>
      ginInf_OMH_candidate_attached R hR a q hAttach
        ((publishedCollapse_attached_iff_unmarked hAssoc a hAttach).mpr hc)⟩




theorem ginInf_OMH_candidate :
    (Set.range upperPair = upperGraph ∧
      (∀ u : UpperFormSpace, upperForm.incl u = (upperPair u).1) ∧
      (∀ u v : UpperFormSpace,
        upperForm.energy u v = (1 / 2 : ℝ) * inner ℝ (upperPair u).2 (upperPair v).2) ∧
      upperGraph = closure (⋃ R : ℕ+, embedWindow R '' upperWindowGraph R) ∧
      (coreGraph mu).toLinearPMap.IsClosable ∧
      closure Ginibre.Dyn.VanUpperForm.vanPreGraph = upperGraph ∧
      ((coreGraph mu).toLinearPMap.closure.graph : Set (H × K)) = upperGraph ∧
      upperGraph ⊆ lowerGraph ∧
      ∀ u v : UpperFormSpace, ∃ (p q : lowerGraph),
        p.1 = upperPair u ∧ q.1 = upperPair v ∧ lowerEnergy p q = upperForm.energy u v) ∧
    (competitor upperForm P ∧ CanonicalHunt P ∧
      historicalUpperPublishedFamily.row = (fun x => P x) ∧
      historicalUpperPublishedFamily.qeDomain = goodStartSet ∧
      good upperForm P historicalUpperPublishedFamily.qeDomain ∧
      historicalUpperPublishedFamily.good ⊆ Ssi ∧ good upperForm P historicalUpperPublishedFamily.good ∧
      historicalUpperPublishedFamily.Version P historicalUpperStartSet ∧
      (mu.bind P) WNE = 1) ∧
    (Van11CutoffLimit ∧
      ∀ a : AdmissibleLabel, Van11Rows P a ∧
        ∃ q : Kernel Init Labels, RelabelledVersions P a q ∧
          (∀ᵐ ξ ∂mu, q (a.label ξ) = (P ξ).map (labelLift a))) ∧
    (∀ R : Kernel Conf UPath, competitor upperForm R →
      ∃ Y : Set Conf, Y ⊆ Ssi ∧ good upperForm R Y ∧ good upperForm P Y ∧
        ∀ x ∈ Y, R x = P x) ∧
    (∀ (R : Kernel Conf UPath), competitor upperForm R →
      ∀ (a : AdmissibleLabel) (q : Kernel Init Labels), RelabelledVersions R a q →
        ¬ PublishedCollapse (mu.map a.label) q labelTrajectory) ∧
    (∀ (R : Kernel Conf UPath), competitor upperForm R →
      ∀ (a : AdmissibleLabel) (q : Init → Measure Labels),
        (∀ᵐ ξ ∂mu, q (a.label ξ) = (R ξ).map (labelLift a)) →
          ¬ PublishedCollapse (mu.map a.label) q labelTrajectory) := by
  obtain ⟨hDom, hQe, hSsi, hGood⟩ := historicalUpperPublishedFamily_domains
  have hVersion := historicalUpperPublishedFamily_version
  refine ⟨⟨range_upperPair, upperForm_incl_eq, upperForm_energy_eq, rfl, ginInf_van_lemma22⟩,
    ⟨upperForm_P_competitor, Ginibre.Dyn.GinConfFiltration.canonicalHunt_P,
      historicalUpperPublishedFamily_row, hDom, hQe, hSsi, hGood, hVersion,
      Ginibre.Dyn.NonCollision.equilibrium_WNE_eq_one⟩,
    ⟨ginInf_van11CutoffLimit, fun a => ⟨ginInf_van11Rows a, ?_⟩⟩,
    fun _ hR => upperSource_eq_qe hR, ?_, ginInf_OMH_candidate_attached⟩
  · exact upperSource_labelLaw (hVersion.vanUpperAssoc upperForm_semigroup_fun_eq) a
  · intro R hR a q hq
    have hAssoc := vanUpperAssoc_of_competitor ((upperForm_competitor_iff R).mp hR)
    exact ginInf_OMH_candidate_attached R hR a q (relabelledVersions_rows hAssoc hq)




theorem historicalCollapse_audit (a : AdmissibleLabel) (q : Init → Measure Labels) :
    PublishedCollapse (mu.map a.label) q labelTrajectory ↔
      ∀ (i : ℕ) (F : C(ℝ≥0, ℂ) →ᵇ ℝ) (κ : ℝ), 0 < κ →
        Tendsto (fun ε : ℝ =>
          (mu.map a.label) {ξ | κ < |∫ w, F (rescale ε (labelTrajectory i w)) ∂(q ξ) - F 0|})
          (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) :=
  Iff.rfl



theorem historicalCollapse_rescale_apply (ε : ℝ) (i : ℕ) (w : Labels) (t : ℝ≥0) :
    rescale ε (labelTrajectory i w) t =
      ε • w (Real.toNNReal ((t : ℝ) / ε ^ 2)) i :=
  rfl



theorem historicalCollapse_startLaw (R : Kernel Conf UPath) (hR : competitor upperForm R)
    (a : AdmissibleLabel) :
    (relabelledLaw R a).map eval0 = mu.map a.label :=
  relabelledLaw_initial (vanUpperAssoc_of_competitor ((upperForm_competitor_iff R).mp hR)) a

end Ginibre.OsadaMatch
