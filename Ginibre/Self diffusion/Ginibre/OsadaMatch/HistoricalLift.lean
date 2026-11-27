import Ginibre.OsadaMatch.PublishedEndpoint

/-! The persistent path map in [Van] (1.10)–(1.13) and the two ways to
index its conditional law. The starting enumeration is fixed at time zero.
The deterministic statements are on WNE, restricted to the domain of the
enumeration. The joint laws use the existing Borel extension of that lift. -/

noncomputable section

namespace Ginibre.OsadaMatch

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open Ginibre.ConfSpace (Conf)
open Ginibre.ConfSpace.Campbell (mult_cast)
open Ginibre.Dyn
open Ginibre.Dyn.AtomBranches (AtomPath WNE «continue?» continue_eq_some_iff
  exists_isTrace measure_WNE_eq_one_iff_ae)
open Ginibre.Dyn.IncidenceBranches (AllComplete Branch maximalBranch maximalBranch_continue_eq)
open Ginibre.Dyn.UnmarkedCore (mu)
open Ginibre.Dyn.VanIdentification

/-- In (1.11), completeness means that every maximal atom branch has the
entire time domain, on an all-time simple-infinite path. -/
theorem historicalWNE_iff (w : UPath) : w ∈ WNE ↔ AllComplete w :=
  PathLift.mem_WNE_iff_allComplete w

/-- Each coordinate of the lift reads the maximal branch seeded by its
initial label. Its full domain implements (1.10)–(1.12) on WNE. -/
theorem historicalLift_maximal (a : AdmissibleLabel) {w : UPath} (hw : w ∈ WNE)
    (h0 : w 0 ∈ a.good) (i : ℕ) :
    ∃ hz : 1 ≤ (w 0).toMeasure {a.label (w 0) i},
      let b := maximalBranch w (fun t => (hw.1 t).1) 0 (a.label (w 0) i) hz
      b.I = univ ∧ ∀ t : b.I, labelLift a w t.val i = b.pos t := by
  have hd : Measure.dirac (a.label (w 0) i) ≤ (w 0).toMeasure := by
    rw [← label_sum_dirac a h0]
    exact Measure.le_sum (fun j : ℕ => Measure.dirac (a.label (w 0) j)) i
  have hz : 1 ≤ (w 0).toMeasure {a.label (w 0) i} := by simpa using hd {a.label (w 0) i}
  refine ⟨hz, PathLift.branch_domain ⟨w, hw⟩ _ hz, ?_⟩
  intro t
  exact Option.some.inj ((labelLift_carried a hw h0 i t.val).symm.trans
    (maximalBranch_continue_eq w _ 0 _ hz t))

/-- Conversely every complete maximal branch occurs at a unique index of
the lift, determined by its time-zero position. -/
theorem historicalLift_indexes_maximal (a : AdmissibleLabel) {w : UPath} (hw : w ∈ WNE)
    (h0 : w 0 ∈ a.good) (b : Branch w) (hb : b.Maximal) :
    ∃! i : ℕ, ∀ t : b.I, labelLift a w t.val i = b.pos t := by
  have hI := ((historicalWNE_iff w).mp hw).2 b hb
  let start : b.I := ⟨0, hI.symm ▸ mem_univ 0⟩
  have hAtom : 0 < (w 0).toMeasure {b.pos start} := zero_lt_one.trans_le (b.present start)
  have hRange : b.pos start ∈ range (a.label (w 0)) := (a.range_at _ h0).symm ▸ hAtom
  obtain ⟨i, hi⟩ := hRange
  refine ⟨i, ?_, ?_⟩
  · intro t
    have hBranch := b.continue_eq (fun q => (hw.1 q).1) start t
    rw [← hi] at hBranch
    exact Option.some.inj ((labelLift_carried a hw h0 i t.val).symm.trans hBranch)
  · intro j hj
    apply a.injective_at (w 0) h0
    have hInit := congrFun (eval0_labelLift a hw h0) j
    exact hInit.symm.trans ((hj start).trans hi.symm)

/-- A candidate map with the continuation property agrees with the
historical path map on the carrier of the initial enumeration. -/
theorem historicalLift_eqOn_of_carried (a : AdmissibleLabel) {L : UPath → Labels}
    (hL : ∀ w ∈ WNE, w 0 ∈ a.good → ∀ (i : ℕ) (t : ℝ≥0),
      «continue?» w 0 t (a.label (w 0) i) = some (L w t i)) :
    EqOn L (labelLift a) {w | w ∈ WNE ∧ w 0 ∈ a.good} :=
  fun w hw => (labelLift_eq_of_carried a hw.1 hw.2 (hL w hw.1 hw.2)).symm

/-- A continuous labelled path is the lift in (1.12) exactly when its
initial sequence is the prescribed label and its counting measure at every
time is the unmarked path in (1.10). -/
theorem historicalLift_eq_iff (a : AdmissibleLabel) {w : UPath} (hw : w ∈ WNE)
    (h0 : w 0 ∈ a.good) (v : Labels) :
    v = labelLift a w ↔
      v 0 = a.label (w 0) ∧
      ∀ t : ℝ≥0, Measure.sum (fun i : ℕ => Measure.dirac (v t i)) = (w t).toMeasure := by
  constructor
  · rintro rfl
    exact ⟨eval0_labelLift a hw h0, labelLift_unlabel a hw h0⟩
  · rintro ⟨hinit, hsum⟩
    refine (labelLift_eq_of_carried a hw h0 ?_).symm
    intro i t
    let trace : AtomPath := PathLift.pack.symm v i
    have hmass (q : ℝ≥0) : (w q).toMeasure {trace q} = 1 := by
      have hd : Measure.dirac (trace q) ≤ (w q).toMeasure := by
        rw [← hsum q]
        exact Measure.le_sum (fun j : ℕ => Measure.dirac (v q j)) i
      have hlo : 1 ≤ (w q).toMeasure {trace q} := by simpa using hd {trace q}
      have hup := (hw.1 q).1 (trace q)
      exact le_antisymm (by rw [← mult_cast]; exact_mod_cast hup) hlo
    exact continue_eq_some_iff.mpr
      (exists_isTrace trace (congrFun hinit i) (fun q _ => hmass q))

/-- Equation (1.13) holds for the equilibrium mixture. The initial
enumeration is defined on its Borel conull carrier under this same mixture. -/
theorem historicalLift_carrier {R : Kernel Conf UPath} (hR : VanUpperAssoc R)
    (a : AdmissibleLabel) :
    (mu.bind R) WNE = 1 ∧ ∀ᵐ w ∂mu.bind R, w ∈ WNE ∧ w 0 ∈ a.good := by
  let : IsMarkovKernel R := hR.1
  have hW := equilibrium_WNE hR
  refine ⟨hW, ?_⟩
  have he : Measurable (fun w : UPath => w 0) := ContinuousMap.measurable_eval 0
  have hgood : ∀ᵐ ξ ∂(mu.bind R).map (fun w : UPath => w 0), ξ ∈ a.good := by
    change ∀ᵐ ξ ∂(mu.bind R).map (Dirichlet.DiffusionUniqueness.ev 0), ξ ∈ a.good
    rw [stationary hR 0]
    exact ae_iff.2 a.full
  filter_upwards [(measure_WNE_eq_one_iff_ae _).mp hW,
    (ae_map_iff he.aemeasurable a.measurableSet_good).mp hgood] with w hw hg
  exact ⟨hw, hg⟩

/-- The joint law in Theorems 1.2–1.3 uses the unmarked start. Applying the
initial enumeration to that start gives the joint law in Theorem 1.1. -/
theorem historicalLift_joint_indexing {R : Kernel Conf UPath} (hR : VanUpperAssoc R)
    (a : AdmissibleLabel) :
    ((mu ⊗ₘ unmarkedLabelRows R a).map (fun p : Conf × Labels => (a.label p.1, p.2))) =
      (relabelledLaw R a).map (fun v => (eval0 v, v)) := by
  have hLift := measurable_labelLift a
  have hStart : Measurable (fun w : UPath => w 0) := ContinuousMap.measurable_eval 0
  have hLabelStart : Measurable (fun p : Conf × Labels => (a.label p.1, p.2)) :=
    (a.measurable_label.comp measurable_fst).prodMk measurable_snd
  have hPair : Measurable (fun v : Labels => (eval0 v, v)) :=
    measurable_eval0.prodMk measurable_id
  rw [← unmarked_label_disintegration hR a, relabelledLaw,
    Measure.map_map hLabelStart (hStart.prodMk hLift), Measure.map_map hPair hLift]
  apply Measure.map_congr
  filter_upwards [(historicalLift_carrier hR a).2] with w hw
  change (a.label (w 0), labelLift a w) = (eval0 (labelLift a w), labelLift a w)
  rw [eval0_labelLift a hw.1 hw.2]

/-- Disintegrating the actual lifted law gives a labelled conditional
kernel and its attachment to the unmarked source rows. -/
theorem upperSource_labelLaw {R : Kernel Conf UPath} (hR : VanUpperAssoc R)
    (a : AdmissibleLabel) :
    ∃ Q : Kernel Init Labels, RelabelledVersions R a Q ∧
      (∀ᵐ ξ ∂mu, Q (a.label ξ) = (R ξ).map (labelLift a)) :=
  ⟨labelConditional R hR.1 a, labelConditional_version hR a, labelConditional_rows hR a⟩

/-- A version of the raw upper-family rows yields the labelled joint law
and attachment on the raw rows by equality of measures. -/
theorem upperSource_labelLaw_raw {F : UpperPublishedFamily} {R : Kernel Conf UPath}
    {G : Set Conf} (hV : F.Version R G) (a : AdmissibleLabel) :
    ∃ Q : Kernel Init Labels, IsMarkovKernel Q ∧
      ((mu.bind F.row).map (fun w => (eval0 (labelLift a w), labelLift a w))) =
        (mu.map a.label) ⊗ₘ Q ∧
      (∀ᵐ ξ ∂mu, Q (a.label ξ) = (F.row ξ).map (labelLift a)) := by
  obtain ⟨Q, hQ, hRow⟩ := upperSource_labelLaw (hV.vanUpperAssoc upperForm_semigroup_fun_eq) a
  refine ⟨Q, hQ.1, ?_, ?_⟩
  · rw [← hV.bind_eq_raw]
    have hPair : Measurable (fun v : Labels => (eval0 v, v)) :=
      measurable_eval0.prodMk measurable_id
    have hJoint := hQ.2
    rw [relabelledLaw, Measure.map_map hPair (measurable_labelLift a)] at hJoint
    exact hJoint
  · filter_upwards [hRow, hV.ae_map_eq_raw (labelLift a)] with ξ h₁ h₂
    exact h₁.trans h₂

end Ginibre.OsadaMatch
