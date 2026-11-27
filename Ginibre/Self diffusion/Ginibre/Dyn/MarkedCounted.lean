import Ginibre.Dyn.MarkedLaw
import Ginibre.Dyn.NonCollision

/-! Counted marks for the pinned Ginibre path law. A fixed transposition brings
each designated initial label to coordinate zero. The full labelled comparison
uses a common equilibrium set of starts for every label. -/

noncomputable section

namespace Ginibre.Dyn.MarkedCounted

open Set MeasureTheory ProbabilityTheory Ginibre.ConfSpace
open scoped NNReal ENNReal
open Ginibre.Dirichlet.DiffusionUniqueness (Path good)
open Ginibre.Dyn.AtomBranches (Ssi WNE «continue?»)
open Ginibre.Dyn.GinConfKernel (P)
open Ginibre.Dyn.GinForm (ginForm)
open Ginibre.ConfSpace.Labeling (labelAt)
open Ginibre.Dyn.MarkedLaw (Lab MarkPath atomLab kappa tagMap)
open Ginibre.Dyn.NonCollision (equilibrium_WNE_eq_one)
open Ginibre.Dyn.UnmarkedCore (mu)

/-- The marked law using the proved dB4 equilibrium input on the named base law. -/
def Qgin : Kernel Lab MarkPath :=
  MarkedLaw.Q equilibrium_WNE_eq_one

instance instIsMarkovKernelQgin : IsMarkovKernel Qgin :=
  MarkedLaw.instIsMarkovKernelQ equilibrium_WNE_eq_one

def Sgin : Set Conf :=
  MarkedLaw.startSet equilibrium_WNE_eq_one

theorem Sgin_spec : Sgin ⊆ Ssi ∧ good ginForm P Sgin :=
  ⟨(MarkedLaw.startSet_spec equilibrium_WNE_eq_one).1,
    (MarkedLaw.startSet_spec equilibrium_WNE_eq_one).2.1⟩

theorem canonicalHunt_Qgin : GinConfFiltration.CanonicalHunt Qgin :=
  MarkedLaw.canonicalHunt_Q equilibrium_WNE_eq_one

theorem Qgin_apply {q : Lab} (hq : q ∈ kappa ⁻¹' Sgin) :
    Qgin q = (P (kappa q)).map (tagMap q) :=
  MarkedLaw.Q_apply equilibrium_WNE_eq_one hq

/-- The time-independent transposition for the designated index. -/
def pi (i : ℕ) : Equiv.Perm ℕ := Equiv.swap 0 i

@[simp] theorem pi_zero (i : ℕ) : pi i 0 = i := Equiv.swap_apply_left _ _

def labelMark (i : ℕ) (ξ : Conf) : Lab := atomLab ξ (labelAt i ξ)

theorem measurable_labelMark (i : ℕ) : Measurable (labelMark i) :=
  MarkedLaw.measurable_atomLab.comp (measurable_id.prodMk (Labeling.measurable_labelAt i))

def swapInitial (i : ℕ) : PathLift.Init := fun ξ j => labelAt (pi i j) ξ.val

@[simp] theorem swapInitial_zero (i : ℕ) (ξ : ↥Ssi) :
    swapInitial i ξ 0 = labelAt i ξ.val := by simp [swapInitial]

/-- Reindex the pinned lift by the same transposition at every time. -/
def swapLpath (i : ℕ) (w : PathLift.W) : PathLift.Labels :=
  ⟨fun t j => PathLift.lpath w t (pi i j),
    continuous_pi fun j => (continuous_apply (pi i j)).comp (PathLift.lpath w).continuous⟩

theorem swapLpath_lawful (i : ℕ) :
    PathLift.Lawful (swapInitial i) (swapLpath i) := by
  refine ⟨fun w => funext fun j => congrFun (PathLift.lpath_initial w) (pi i j), ?_⟩
  intro w t
  change Measure.sum ((fun j => Measure.dirac (PathLift.lpath w t j)) ∘ pi i) =
    (w.val t).toMeasure
  rw [Measure.sum_comp_equiv, PathLift.lpath_unlabel]

theorem measurable_swapLpath (i : ℕ) : Measurable (swapLpath i) :=
  PathLift.measurable_of_carried
    (measurable_pi_iff.mpr fun j => (Labeling.measurable_labelAt (pi i j)).comp measurable_subtype_coe)
    (PathLift.carried_of_lawful (swapLpath_lawful i))

private theorem one_le_labelAt {ξ : Conf} (hξ : ξ ∈ Ssi) (i : ℕ) :
    1 ≤ ξ.toMeasure {labelAt i ξ} := by
  have h := (Measure.le_sum (fun j => Measure.dirac (labelAt j ξ)) i).trans_eq
    (Labeling.sum_labelAt_dirac_eq hξ)
  simpa using h ({labelAt i ξ} : Set ℂ)

theorem kappa_labelMark {ξ : Conf} (hξ : ξ ∈ Ssi) (i : ℕ) :
    kappa (labelMark i ξ) = ξ :=
  MarkedLaw.kappa_atomLab (one_le_labelAt hξ i)

/-- The single maximal branch gives the pinned labelled coordinate and
the configuration left after erasing that occurrence at every time. -/
theorem tagMap_lpath (w : PathLift.W) (i : ℕ) (t : ℝ≥0) :
    tagMap (labelMark i (w.val 0)) w.val t = atomLab (w.val t) (PathLift.lpath w t i) := by
  have carried : PathLift.Carried (fun ξ j => labelAt j ξ.val) PathLift.lpath :=
    PathLift.carried_of_lawful ⟨PathLift.lpath_initial, PathLift.lpath_unlabel⟩
  have ht (s : ℝ≥0) : «continue?» w.val 0 s (labelAt i (w.val 0)) =
      some (PathLift.lpath w s i) := carried w i s
  have hv : MarkedLaw.Valid (labelMark i (w.val 0)) w.val := by
    refine ⟨(kappa_labelMark (w.property.1 0) i).symm, w.property.1, fun n => ?_⟩
    change «continue?» w.val 0 n (labelAt i (w.val 0)) ≠ none
    rw [ht n]
    simp
  have he := (MarkedLaw.taggedPath_of_valid hv).2 t
  have hz : (tagMap (labelMark i (w.val 0)) w.val t).1 = PathLift.lpath w t i :=
    Option.some.inj (he.1.symm.trans (ht t))
  exact Prod.ext hz (he.2.1.trans (congrArg (Campbell.eraseAt (w.val t)) hz))

theorem tagMap_swap_zero (w : PathLift.W) (i : ℕ) (t : ℝ≥0) :
    tagMap (labelMark i (w.val 0)) w.val t = atomLab (w.val t) (swapLpath i w t 0) := by
  simpa only [swapLpath, ContinuousMap.coe_mk, pi_zero] using tagMap_lpath w i t

/-- The all-fibre row identity gives the equality for each actual atom. -/
theorem Qgin_atom_row {ξ : Conf} (hξ : ξ ∈ Sgin) {x : ℂ} (hx : 1 ≤ ξ.toMeasure {x}) :
    Qgin (atomLab ξ x) = (P ξ).map (tagMap (atomLab ξ x)) := by
  have hr := MarkedLaw.kappa_atomLab hx
  have hm : atomLab ξ x ∈ kappa ⁻¹' Sgin := by simpa only [mem_preimage, hr] using hξ
  simpa only [hr] using Qgin_apply hm

theorem ae_counted :
    ∀ᵐ ξ ∂mu, ξ ∈ Sgin ∧ ∀ x : ℂ, 1 ≤ ξ.toMeasure {x} →
      Qgin (atomLab ξ x) = (P ξ).map (tagMap (atomLab ξ x)) :=
  MarkedLaw.counted_from_row equilibrium_WNE_eq_one

/-- One Borel set of starts for all labels and all the marked observations of
the pinned dB6 lift. The extra WNE condition is imposed at equilibrium. -/
def countedStarts : Set Conf := Sgin ∩ {ξ | P ξ WNE = 1}

theorem measurableSet_countedStarts : MeasurableSet countedStarts :=
  Sgin_spec.2.1.inter (measurableSet_eq_fun (P.measurable_coe AtomBranches.measurableSet_WNE)
    measurable_const)

theorem ae_countedStarts : ∀ᵐ ξ ∂mu, ξ ∈ countedStarts := by
  have hW := Measure.ae_ae_of_ae_bind P.aemeasurable NonCollision.ae_WNE
  filter_upwards [ae_counted, hW] with ξ hξ hw
  exact ⟨hξ.1, (AtomBranches.measure_WNE_eq_one_iff_ae _).2 hw⟩

theorem measure_countedStarts : mu countedStarts = 1 :=
  (mem_ae_iff_prob_eq_one measurableSet_countedStarts).mp ae_countedStarts

theorem ae_row_lpath {ξ : Conf} (hξ : ξ ∈ countedStarts) :
    ∀ᵐ w ∂(P ξ), ∃ hw : w ∈ WNE, ∀ (i : ℕ) (t : ℝ≥0),
      tagMap (labelMark i ξ) w t = atomLab (w t) (PathLift.lpath ⟨w, hw⟩ t i) := by
  filter_upwards [(AtomBranches.measure_WNE_eq_one_iff_ae _).1 hξ.2, GinConfKernel.P_normal ξ]
    with w hw h₀
  refine ⟨hw, fun i t => ?_⟩
  have he : w 0 = ξ := h₀
  simpa only [he] using tagMap_lpath ⟨w, hw⟩ i t

/-- The tag coordinate of a whole one-mark path. -/
def tagTrajectory (w : MarkPath) : Path ℂ :=
  ⟨fun t => (w t).1, continuous_fst.comp w.continuous⟩

theorem measurable_tagTrajectory : Measurable tagTrajectory :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    measurable_fst.comp (ContinuousMap.measurable_eval t)

/-- The whole trajectory of one coordinate of the pinned labelled path. -/
def labelTrajectory (i : ℕ) (w : PathLift.Labels) : Path ℂ := PathLift.pack.symm w i

theorem measurable_labelTrajectory (i : ℕ) : Measurable (labelTrajectory i) :=
  (measurable_pi_apply i).comp PathLift.measurable_unpack

theorem Qgin_label_row {ξ : Conf} (hξ : ξ ∈ Sgin) (i : ℕ) :
    Qgin (labelMark i ξ) = (P ξ).map (tagMap (labelMark i ξ)) :=
  Qgin_atom_row hξ (one_le_labelAt (Sgin_spec.1 hξ) i)

theorem Qgin_label_trajectory {ξ : Conf} (hξ : ξ ∈ countedStarts) (i : ℕ) :
    (Qgin (labelMark i ξ)).map tagTrajectory =
      (PathLift.labeledKernel ξ).map (labelTrajectory i) := by
  have he : Measurable (PathLift.extend PathLift.lpath) :=
    PathLift.measurable_extend PathLift.measurable_lpath
  rw [Qgin_label_row hξ.1 i, PathLift.labeledKernel, Kernel.map_apply _ he,
    Measure.map_map measurable_tagTrajectory (MarkedLaw.measurable_tagMap_at _),
    Measure.map_map (measurable_labelTrajectory i) he]
  apply Measure.map_congr
  filter_upwards [ae_row_lpath hξ] with w hw
  obtain ⟨hW, hw⟩ := hw
  apply ContinuousMap.ext
  intro t
  have hext : PathLift.extend PathLift.lpath w = PathLift.lpath ⟨w, hW⟩ :=
    PathLift.extend_coe _ ⟨w, hW⟩
  change (tagMap (labelMark i ξ) w t).1 = PathLift.extend PathLift.lpath w t i
  rw [hext, hw i t]
  rfl

/-- Counted marks and all labelled path-law comparisons on the same full set. -/
theorem ae_counted_and_labeled :
    ∀ᵐ ξ ∂mu, ξ ∈ countedStarts ∧
      (∀ x : ℂ, 1 ≤ ξ.toMeasure {x} →
        Qgin (atomLab ξ x) = (P ξ).map (tagMap (atomLab ξ x))) ∧
      ∀ i : ℕ, Qgin (labelMark i ξ) = (P ξ).map (tagMap (labelMark i ξ)) ∧
        (Qgin (labelMark i ξ)).map tagTrajectory =
          (PathLift.labeledKernel ξ).map (labelTrajectory i) := by
  filter_upwards [ae_countedStarts] with ξ hξ
  exact ⟨hξ, fun _ hx => Qgin_atom_row hξ.1 hx,
    fun i => ⟨Qgin_label_row hξ.1 i, Qgin_label_trajectory hξ i⟩⟩

end Ginibre.Dyn.MarkedCounted
