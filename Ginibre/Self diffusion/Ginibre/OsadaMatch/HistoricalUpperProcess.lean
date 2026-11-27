import Ginibre.OsadaMatch.UpperCapacityTransport
import Ginibre.Dyn.NonCollision

/-! The pinned unmarked Ginibre diffusion on the literal upper form of (2.11). -/

noncomputable section

namespace Ginibre.OsadaMatch

open Filter MeasureTheory ProbabilityTheory Set
open Ginibre.ConfSpace (Conf)
open Ginibre.Dirichlet.ClosedForm
open Ginibre.Dirichlet.DiffusionUniqueness (good ev pt measure_zero_of_polar)
open Ginibre.Dyn.AtomBranches (WNE)
open Ginibre.Dyn.GinConfFiltration (CanonicalHunt)
open Ginibre.Dyn.GinConfKernel (P)
open Ginibre.Dyn.NonCollisionCap (Ssi)
open Ginibre.Dyn.UnmarkedCore (mu)
open Ginibre.Dyn.UnmarkedDiffusion (goodStartSet)
open Ginibre.Dyn.VanIdentification (UPath)

open scoped ENNReal NNReal

/-- The actual dB3 start set is Borel, co-polar for the literal upper form and
invariant for the named process, with normal starts. -/
theorem upperForm_goodStartSet : good upperForm P goodStartSet :=
  (upperForm_good_iff P goodStartSet).2 Ginibre.Dyn.UnmarkedDiffusion.ginInf_unmarked_good

private theorem exists_historicalUpperStartSet :
    ∃ Y : Set Conf, Y ⊆ goodStartSet ∩ Ssi ∧ good upperForm P Y := by
  have hS : MeasurableSet Ssi := Ginibre.Dyn.AtomBranches.isGδ_Ssi.measurableSet
  have hcS : upperForm.cap Ssiᶜ = 0 :=
    (congrFun upperForm_cap_eq Ssiᶜ).trans Ginibre.Dyn.NonCollisionCap.cap_compl_Ssi
  apply upperForm_P_canRefineGood (goodStartSet ∩ Ssi) (upperForm_goodStartSet.1.inter hS)
  rw [compl_inter]
  exact measure_union_null (μ := upperForm.capacityOuterMeasure upperForm_isDirichlet)
    upperForm_goodStartSet.2.1 hcS

/-- One invariant simple-infinite refinement of the natural start set of P. -/
def historicalUpperStartSet : Set Conf :=
  Classical.choose exists_historicalUpperStartSet

theorem historicalUpperStartSet_spec :
    historicalUpperStartSet ⊆ goodStartSet ∩ Ssi ∧ good upperForm P historicalUpperStartSet :=
  Classical.choose_spec exists_historicalUpperStartSet

theorem historicalUpperStartSet_full : mu historicalUpperStartSetᶜ = 0 :=
  measure_zero_of_polar upperForm historicalUpperStartSet_spec.2.2.1

/-- The raw past and future-coordinate identity holds for every starting row of P. -/
theorem historicalUpperSource_markovAt (ξ : Conf) (t s : ℝ≥0) :
    SourceMarkovAt P ξ t s :=
  (sourceMarkovAt_iff_markovAt P ξ t s).2
    (fun _ hA _ hB => Ginibre.Dyn.GinConfKernel.P_markov_eval ξ t s hA hB)

/-- The bounded Borel path-row expectations represent the literal upper semigroup. -/
theorem historicalUpperSource_assoc : SourceUpperAssoc upperForm.semigroup P := by
  intro t ht f hfM hfB hfLp
  have he : Measurable (ev (X := Conf) t) := ContinuousMap.measurable_eval t
  filter_upwards [(upperForm_P_representsQC t ht f hfM hfB hfLp).2.2] with ξ hξ
  symm
  simpa only [act, pt, Kernel.map_apply P he, integral_map he.aemeasurable
    hfM.aestronglyMeasurable] using hξ

/-- All unmarked source fields of UpperPublishedFamily are discharged for the
named process GinConfKernel.P. Its quasi-everywhere domain is the natural dB3
start set and its usable domain is the invariant simple-infinite refinement. -/
def historicalUpperPublishedFamily : UpperPublishedFamily where
  qeDomain := goodStartSet
  qe_compl := upperForm_goodStartSet.2.1
  good := historicalUpperStartSet
  good_subset := historicalUpperStartSet_spec.1.trans inter_subset_left
  good_borel := historicalUpperStartSet_spec.2.1
  good_full := historicalUpperStartSet_full
  row := fun ξ => P ξ
  probability := fun _ => inferInstance
  universal := by
    intro ν _ A hA
    exact (P.measurable_coe hA).nullMeasurable
  normal := fun ξ hξ => (historicalUpperStartSet_spec.2.2.2 ξ hξ).mono fun _ h => h.1
  markov_raw := fun t s => Eventually.of_forall fun ξ => historicalUpperSource_markovAt ξ t s
  upper_assoc := historicalUpperSource_assoc

theorem historicalUpperPublishedFamily_row :
    historicalUpperPublishedFamily.row = fun ξ => P ξ :=
  rfl

/-- The very domains stored in the source family carry the co-polar and invariant
start certificates for the same P, and the usable domain is simple-infinite. -/
theorem historicalUpperPublishedFamily_domains :
    historicalUpperPublishedFamily.qeDomain = goodStartSet ∧
      good upperForm P historicalUpperPublishedFamily.qeDomain ∧
      historicalUpperPublishedFamily.good ⊆ Ssi ∧
      good upperForm P historicalUpperPublishedFamily.good :=
  ⟨rfl, upperForm_goodStartSet, historicalUpperStartSet_spec.1.trans inter_subset_right,
    historicalUpperStartSet_spec.2⟩

/-- P itself is a Borel version of the constructed source family on its usable set. -/
theorem historicalUpperPublishedFamily_version :
    historicalUpperPublishedFamily.Version P historicalUpperStartSet :=
  ⟨inferInstance, historicalUpperStartSet_spec.2.1, historicalUpperStartSet_full,
    Subset.rfl, fun _ _ => rfl⟩

/-- H3 on the literal upper form. The unmarked source fields are discharged
for the pinned process, with an invariant co-polar simple-infinite good set
and the equilibrium non-explosion and non-entry event. -/
theorem vanUpperSource_realized :
    Ginibre.Dirichlet.DiffusionUniqueness.competitor upperForm P ∧ CanonicalHunt P ∧
      (∃ F : UpperPublishedFamily, F.row = fun x => P x) ∧
      (∃ Y : Set Conf, Y ⊆ Ssi ∧ good upperForm P Y) ∧ (mu.bind P) WNE = 1 :=
  ⟨upperForm_P_competitor, Ginibre.Dyn.GinConfFiltration.canonicalHunt_P,
    ⟨historicalUpperPublishedFamily, historicalUpperPublishedFamily_row⟩,
    ⟨historicalUpperStartSet, historicalUpperPublishedFamily_domains.2.2.1,
      historicalUpperStartSet_spec.2⟩,
    Ginibre.Dyn.NonCollision.equilibrium_WNE_eq_one⟩

end Ginibre.OsadaMatch
