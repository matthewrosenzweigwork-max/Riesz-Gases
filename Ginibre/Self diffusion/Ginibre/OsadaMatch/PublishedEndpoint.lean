import Ginibre.OsadaMatch.UpperForm
import Ginibre.OsadaMatch.SourceFamily
import Ginibre.OsadaMatch.LabelVersions
import Ginibre.Dyn.T6Final

/-! intermediate (OM-E(a)); not OM completion; finish line OM-H.

The endpoint concerns an explicitly supplied source family associated with the
literal upper form of (2.11). The external source hypotheses remain:
* `PublishedFamily.qeDomain` and `qe_compl` give a starting domain whose
  complement is polar for `upperForm.cap`. The fields `good`, `good_subset`,
  `good_borel` and `good_full` give its Borel, μ-conull usable subset.
* `row` supplies total measures on continuous configuration paths, with
  probability mass everywhere (`probability`) and universally measurable row
  evaluations (`universal`).
* `normal`, `markov_raw` and `upper_assoc` certify normality on good starts,
  the raw Markov identity for each deterministic pair of times μ-a.e., and
  association for bounded Borel L² tests with `upperForm.semigroup`.
* Both endpoints require `AdmissibleLabel`: a Borel exhaustive injective
  enumeration on a Borel conull simple-infinite carrier. The labelled-index
  endpoint additionally requires the stated μ-a.e. attachment of the
  supplied labelled rows to the pushforward of `F.row` by the persistent
  lift for that enumeration.

These data and certificates are explicit inputs. The construction or
identification of the historical source family is the OM-H obligation.
-/

noncomputable section

namespace Ginibre.OsadaMatch

open MeasureTheory ProbabilityTheory GinibreCenter
open Ginibre.ConfSpace (Conf)
open Ginibre.Dirichlet
open Ginibre.Dirichlet.DiffusionUniqueness (ev pt)
open Ginibre.Dyn.AtomBranches (WNE «continue?»)
open Ginibre.Dyn.GinForm (ginForm)
open Ginibre.ConfSpace.Labeling (labelledGin)
open Ginibre.Dyn.T6 (labelTrajectory VanRefutation)
open Ginibre.Dyn.UnmarkedCore (mu)
open Ginibre.Dyn.VanIdentification

open scoped NNReal

/-- intermediate (OM-E(a)); not OM completion; finish line OM-H.
Public ambient Hilbert carrier for the literal upper-form graph. -/
abbrev Weighted := WithLp 2 (H × K)

/-- intermediate (OM-E(a)); not OM completion; finish line OM-H.
The inclusion reads the value coordinate of the unscaled upper graph. -/
theorem upperForm_incl_eq (u : ↥(upperFormSubspace : Submodule ℝ Weighted)) :
    upperForm.incl u = (upperPair u).1 :=
  rfl

/-- intermediate (OM-E(a)); not OM completion; finish line OM-H.
The literal upper form and the core act by the same semigroup on L²(μ). -/
theorem upperForm_semigroup_fun_eq : upperForm.semigroup = ginForm.semigroup :=
  funext upperForm_semigroup_eq

/-- intermediate (OM-E(a)); not OM completion; finish line OM-H.
The source capacity and association fields refer to the literal upper form. -/
abbrev UpperPublishedFamily := PublishedFamily upperForm.cap upperForm.semigroup

/-- intermediate (OM-E(a)); not OM completion; finish line OM-H.
For Borel kernel rows the raw and kernel Markov identities agree. -/
theorem sourceMarkovAt_iff_markovAt (R : Kernel Conf UPath) (ξ : Conf) (t s : ℝ≥0) :
    SourceMarkovAt R ξ t s ↔ MarkovAt R ξ t s := by
  have he : Measurable (ev (X := Conf) s) := ContinuousMap.measurable_eval s
  constructor <;> intro h A hA B hB <;>
    simpa only [pt, Kernel.map_apply R he, Measure.map_apply he hB] using h A hA B hB

/-- intermediate (OM-E(a)); not OM completion; finish line OM-H.
The source version represents the pinned semigroup by the proved upper-form equality. -/
theorem UpperPublishedFamily.exists_vanUpperAssoc (F : UpperPublishedFamily) :
    ∃ (R : Kernel Conf UPath) (G : Set Conf), F.Version R G ∧ VanUpperAssoc R :=
  PublishedFamily.exists_vanUpperAssoc F upperForm_semigroup_fun_eq

/-- intermediate (OM-E(a)); not OM completion; finish line OM-H.
Agreement of the raw and Borel rows persists under any fixed pushforward. -/
theorem PublishedFamily.Version.ae_map_eq_raw {F : UpperPublishedFamily}
    {R : Kernel Conf UPath} {G : Set Conf} (h : F.Version R G)
    {β : Type*} [MeasurableSpace β] (lift : UPath → β) :
    (fun ξ => (R ξ).map lift) =ᵐ[mu] fun ξ => (F.row ξ).map lift :=
  h.ae_eq.mono fun _ he => congrArg (fun p : Measure UPath => p.map lift) he

/-- intermediate (OM-E(a)); not OM completion; finish line OM-H.
A supplied labelled path satisfying the persistent continuation identity equals
the canonical reindexed lift on the good paths for that label. -/
theorem labelLift_eq_of_carried (a : AdmissibleLabel) {w : UPath} (hw : w ∈ WNE)
    (h0 : w 0 ∈ a.good) {v : Labels}
    (hv : ∀ (i : ℕ) (t : ℝ≥0), «continue?» w 0 t (a.label (w 0) i) = some (v t i)) :
    labelLift a w = v := by
  ext t i
  exact Option.some.inj ((labelLift_carried a hw h0 i t).symm.trans (hv i t))

/-- intermediate (OM-E(a)); not OM completion; finish line OM-H.
The frozen labelled equilibrium is the starting pushforward for the pinned label. -/
theorem labelledGin_eq_map_pinnedLabel : labelledGin = mu.map pinnedLabel.label :=
  rfl

private theorem coreVanRefutation : VanRefutation := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hrefute⟩ :=
    Ginibre.Dyn.T6Final.ginInf_T6_short
  exact hrefute

private theorem not_publishedCollapse_unmarkedLabelRows {R : Kernel Conf UPath}
    (hR : VanUpperAssoc R) (a : AdmissibleLabel) :
    ¬ PublishedCollapse mu (unmarkedLabelRows R a) labelTrajectory := by
  have hQ := vanConditional_version hR
  intro hc
  apply coreVanRefutation R (vanConditional R hR.1) hR hQ
  rw [labelledGin_eq_map_pinnedLabel]
  have hp := (publishedCollapse_unmarkedRows_relabel_iff hR a pinnedLabel).mp hc
  exact (publishedCollapse_relabelledVersion_iff_unmarked hR
    ((relabelledVersions_pinned R (vanConditional R hR.1)).mpr hQ)).mpr hp

/-- intermediate (OM-E(a)); not OM completion; finish line OM-H.
Unmarked-index consumer for the lifted rows used in Theorems 1.2 and 1.3. -/
theorem ginInf_not_sourceCollapse_unmarked (F : UpperPublishedFamily)
    (a : AdmissibleLabel) :
    ¬ PublishedCollapse mu (fun ξ => (F.row ξ).map (labelLift a)) labelTrajectory := by
  obtain ⟨R, G, hV, hR⟩ := F.exists_vanUpperAssoc
  intro hc
  apply not_publishedCollapse_unmarkedLabelRows hR a
  rw [show (⇑(unmarkedLabelRows R a) : Conf → Measure Labels) =
      (fun ξ => (R ξ).map (labelLift a)) from funext (unmarkedLabelRows_apply R a)]
  exact (publishedCollapse_congr_rows (hV.ae_map_eq_raw (labelLift a))).mpr hc

/-- intermediate (OM-E(a)); not OM completion; finish line OM-H.
For Theorem 1.1, refute collapse for any source-labelled rows with the supplied
attachment to the raw upper-family rows. No Borel assumption on those labelled
rows is needed. The start law is the pushforward for this source enumeration. -/
theorem ginInf_not_sourceCollapse (F : UpperPublishedFamily)
    (a : AdmissibleLabel) (q_pub : Init → Measure Labels)
    (hAttach : ∀ᵐ ξ ∂mu, q_pub (a.label ξ) = (F.row ξ).map (labelLift a)) :
    ¬ PublishedCollapse (mu.map a.label) q_pub labelTrajectory := by
  obtain ⟨R, G, hV, hR⟩ := F.exists_vanUpperAssoc
  have hRattach : ∀ᵐ ξ ∂mu, q_pub (a.label ξ) = (R ξ).map (labelLift a) := by
    filter_upwards [hAttach, hV.ae_map_eq_raw (labelLift a)] with ξ hq hEq
    exact hq.trans hEq.symm
  exact fun hc => not_publishedCollapse_unmarkedLabelRows hR a
    ((publishedCollapse_attached_iff_unmarked hR a hRattach).mp hc)

end Ginibre.OsadaMatch
