import Ginibre.OsadaMatch.HistoricalRefutation




noncomputable section

namespace Ginibre.OsadaMatch

open Filter MeasureTheory ProbabilityTheory
open Ginibre.ConfSpace (Conf)
open Ginibre.Dyn.GinConfKernel (P)
open Ginibre.Dyn.T6 (labelTrajectory)
open Ginibre.Dyn.UnmarkedCore (mu)
open Ginibre.Dyn.VanIdentification
  (Init Labels UPath VanUpperAssoc ae_unmarked_rows bind_eq_pinned eval0 pinned_vanUpperAssoc)
open GinibreCenter (PublishedCollapse)



theorem van11Rows_iff_of_ae {R S : Kernel Conf UPath}
    (hRS : (⇑R : Conf → Measure UPath) =ᵐ[mu] S) (a : AdmissibleLabel) :
    Van11Rows R a ↔ Van11Rows S a := by
  unfold Van11Rows
  constructor
  · rintro ⟨hCutoff, hR⟩
    refine ⟨hCutoff, ?_⟩
    filter_upwards [hRS, hR] with ξ hξ h
    rw [← hξ]
    exact h
  · rintro ⟨hCutoff, hS⟩
    refine ⟨hCutoff, ?_⟩
    filter_upwards [hRS, hS] with ξ hξ h
    rw [hξ]
    exact h

private theorem attached_to_pinned_ae {R : Kernel Conf UPath} (hR : VanUpperAssoc R)
    (a : AdmissibleLabel) {q : Init → Measure Labels}
    (hAttach : ∀ᵐ ξ ∂mu, q (a.label ξ) = (R ξ).map (labelLift a)) :
    ∀ᵐ ξ ∂mu, q (a.label ξ) = (P ξ).map (labelLift a) := by
  filter_upwards [ae_unmarked_rows hR, hAttach] with ξ hξ hq
  exact hq.trans (congrArg (fun m : Measure UPath => m.map (labelLift a)) hξ)




theorem historicalAttachedRows_eq_ae {R : Kernel Conf UPath} (hR : VanUpperAssoc R)
    (a : AdmissibleLabel) {q : Init → Measure Labels}
    (hAttach : ∀ᵐ ξ ∂mu, q (a.label ξ) = (R ξ).map (labelLift a))
    {qP : Kernel Init Labels} (hQP : RelabelledVersions P a qP) :
    q =ᵐ[mu.map a.label] (⇑qP : Init → Measure Labels) :=
  (ae_attached_labelRows pinned_vanUpperAssoc a (attached_to_pinned_ae hR a hAttach)).trans
    (ae_attached_labelRows pinned_vanUpperAssoc a
      (relabelledVersions_rows pinned_vanUpperAssoc hQP)).symm




theorem ginInf_OMH_candidate_ae_attached {R : Kernel Conf UPath} (hR : VanUpperAssoc R)
    (a : AdmissibleLabel) (q : Init → Measure Labels)
    (hAttach : ∀ᵐ ξ ∂mu, q (a.label ξ) = (R ξ).map (labelLift a)) :
    ¬ PublishedCollapse (mu.map a.label) q labelTrajectory :=
  ginInf_OMH_candidate_attached P upperForm_P_competitor a q (attached_to_pinned_ae hR a hAttach)





theorem ginInf_OMH_candidate_ae :
    ∀ (R : Kernel Conf UPath), VanUpperAssoc R →
      ((⇑R : Conf → Measure UPath) =ᵐ[mu] P) ∧
      mu.bind R = mu.bind P ∧
      (∀ a : AdmissibleLabel, Van11Rows R a ↔ Van11Rows P a) ∧
      (∀ a : AdmissibleLabel, Van11Rows R a ∧ relabelledLaw R a = relabelledLaw P a ∧
        ∃ q : Kernel Init Labels, RelabelledVersions R a q ∧
          ∀ᵐ ξ ∂mu, q (a.label ξ) = (R ξ).map (labelLift a)) ∧
      (∀ (a : AdmissibleLabel) (q qP : Kernel Init Labels),
        RelabelledVersions R a q → RelabelledVersions P a qP →
        (⇑q : Init → Measure Labels) =ᵐ[mu.map a.label] qP) ∧
      (∀ (a : AdmissibleLabel) (q : Init → Measure Labels),
        (∀ᵐ ξ ∂mu, q (a.label ξ) = (R ξ).map (labelLift a)) →
        ¬ PublishedCollapse (mu.map a.label) q labelTrajectory) := by
  intro R hR
  have hRows := ae_unmarked_rows hR
  have hBind := bind_eq_pinned hR
  have hEquation := van11Rows_iff_of_ae hRows
  refine ⟨hRows, hBind, hEquation, ?_, ?_, ginInf_OMH_candidate_ae_attached hR⟩
  · intro a
    exact ⟨(hEquation a).mpr (ginInf_van11Rows a),
      congrArg (fun m : Measure UPath => m.map (labelLift a)) hBind, upperSource_labelLaw hR a⟩
  · intro a q qP hq hQP
    exact historicalAttachedRows_eq_ae hR a (relabelledVersions_rows hR hq) hQP




theorem ginInf_OMH_candidate_ae_unmarked :
    ∀ (R : Kernel Conf UPath), VanUpperAssoc R → ∀ a : AdmissibleLabel,
      ((⇑(unmarkedLabelRows R a) : Conf → Measure Labels) =ᵐ[mu] unmarkedLabelRows P a) ∧
      (∀ ξ, unmarkedLabelRows R a ξ = (R ξ).map (labelLift a)) ∧
      (mu.bind R).map (fun w => (w 0, labelLift a w)) = mu ⊗ₘ unmarkedLabelRows R a ∧
      ((mu ⊗ₘ unmarkedLabelRows R a).map (fun p : Conf × Labels => (a.label p.1, p.2))) =
        (relabelledLaw R a).map (fun v => (eval0 v, v)) ∧
      ¬ PublishedCollapse mu (unmarkedLabelRows R a) labelTrajectory := by
  intro R hR a
  have hRows : (⇑(unmarkedLabelRows R a) : Conf → Measure Labels) =ᵐ[mu] unmarkedLabelRows P a := by
    filter_upwards [ae_unmarked_rows hR] with ξ hξ
    rw [unmarkedLabelRows_apply, unmarkedLabelRows_apply, hξ]
  obtain ⟨_, _, _, hRefute⟩ := ginInf_OMH_candidate_unmarked P upperForm_P_competitor a
  exact ⟨hRows, unmarkedLabelRows_apply R a, unmarked_label_disintegration hR a,
    historicalLift_joint_indexing hR a,
    fun hc => hRefute ((publishedCollapse_congr_rows hRows).mp hc)⟩

end Ginibre.OsadaMatch
