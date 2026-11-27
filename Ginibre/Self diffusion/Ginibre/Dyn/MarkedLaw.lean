import Ginibre.Dyn.TaggedCore
import Ginibre.Dyn.PathLift
import Ginibre.Dyn.BranchTubes
import Ginibre.Dyn.GinConfFiltration
import Mathlib.Probability.Kernel.Composition.CompProd

/-! The continuous one-mark path obtained by following the maximal branch
through the specified initial atom, and its pushforward kernel. -/

noncomputable section

namespace Ginibre.Dyn.MarkedLaw

open Set Filter MeasureTheory ProbabilityTheory Ginibre.ConfSpace
open scoped NNReal ENNReal Function
open Ginibre.Dirichlet.DiffusionUniqueness (Path ev shift past good)
open Ginibre.Dyn.AtomBranches (Ssi WNE «continue?»)
open Ginibre.Dyn.IncidenceBranches
open Ginibre.Dyn.GinConfKernel (P)
open Ginibre.Dyn.GinForm (ginForm)
open Ginibre.Dyn.UnmarkedCore (mu)

abbrev Lab := TaggedCore.Lab
abbrev MarkPath := Path Lab

def kappa (q : Lab) : Conf :=
  SectorLift.reinsert (m := 1) (q.2, fun _ => q.1)

def atomLab (ξ : Conf) (x : ℂ) : Lab := (x, Campbell.eraseAt ξ x)

theorem kappa_atomLab {ξ : Conf} {x : ℂ} (h : 1 ≤ ξ.toMeasure {x}) :
    kappa (atomLab ξ x) = ξ := by
  apply Conf.ext
  change (Campbell.eraseAt ξ x).toMeasure + (ofTuple (fun _ : Fin 1 => x)).toMeasure = ξ.toMeasure
  rw [Campbell.eraseAt_add ξ x h]
  simp [ofTuple_toMeasure, Ginibre.Finite.conf]

theorem kappa_toMeasure (q : Lab) :
    (kappa q).toMeasure = q.2.toMeasure + Measure.dirac q.1 := by
  change q.2.toMeasure + (ofTuple (fun _ : Fin 1 => q.1)).toMeasure = _
  simp [ofTuple_toMeasure, Ginibre.Finite.conf]

theorem one_le_kappa (q : Lab) : 1 ≤ (kappa q).toMeasure {q.1} := by
  rw [kappa_toMeasure, Measure.add_apply]
  simp

theorem atomLab_kappa (q : Lab) : atomLab (kappa q) q.1 = q := by
  have he := Campbell.eraseAt_add (kappa q) q.1 (one_le_kappa q)
  rw [kappa_toMeasure] at he
  refine Prod.ext ?_ ?_
  · rfl
  apply Conf.ext
  ext A hA
  have h := congrArg (fun m : Measure ℂ => m A) he.symm
  simp only [Measure.add_apply] at h
  have hfin : (Measure.dirac q.1) A ≠ ∞ :=
    (measure_ne_top (Measure.dirac q.1) A)
  exact (ENNReal.add_left_inj hfin).mp h

theorem continuous_kappa : Continuous kappa := by
  apply continuous_iff_stat.mpr
  intro f
  have he (q : Lab) : (kappa q).stat f = q.2.stat f + f q.1 := by
    simp only [Conf.stat, kappa_toMeasure]
    rw [integral_add_measure (q.2.integrable f) (integrable_dirac (by simp)),
      integral_dirac (⇑f) _]
  simp_rw [he]
  exact ((continuous_stat f).comp continuous_snd).add (f.continuous.comp continuous_fst)

theorem measurable_kappa : Measurable kappa := continuous_kappa.measurable

theorem measurable_atomLab : Measurable (fun p : Conf × ℂ => atomLab p.1 p.2) :=
  measurable_snd.prodMk (Campbell.measurable_eraseAt.comp measurable_swap)

private theorem continuous_erase_trace (w : Path Conf) (a : Path ℂ)
    (ha : ∀ t, 1 ≤ (w t).toMeasure {a t}) :
    Continuous (fun t => Campbell.eraseAt (w t) (a t)) := by
  apply continuous_iff_stat.mpr
  intro f
  have he (t : ℝ≥0) : (Campbell.eraseAt (w t) (a t)).stat f = (w t).stat f - f (a t) := by
    have hsum : (w t).stat f = (Campbell.eraseAt (w t) (a t)).stat f + f (a t) := by
      simp only [Conf.stat]
      conv_lhs => rw [Campbell.eraseAt_add (w t) (a t) (ha t)]
      rw [integral_add_measure ((Campbell.eraseAt (w t) (a t)).integrable f)
          (integrable_dirac (by simp)), integral_dirac (⇑f) _]
    linarith
  simp_rw [he]
  exact ((continuous_stat f).comp w.continuous).sub (f.continuous.comp a.continuous)

/-- Integer horizons are a countable cofinal family of nonnegative rational horizons. -/
def Valid (q : Lab) (w : Path Conf) : Prop :=
  w 0 = kappa q ∧ (∀ t, w t ∈ Ssi) ∧
    ∀ n : ℕ, «continue?» w 0 n q.1 ≠ none

theorem measurableSet_valid : MeasurableSet {p : Lab × Path Conf | Valid p.1 p.2} := by
  have h₀ : MeasurableSet {p : Lab × Path Conf | p.2 0 = kappa p.1} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval _).comp measurable_snd)
      (measurable_kappa.comp measurable_fst)
  have hS := AtomBranches.measurableSet_stays_Ssi.preimage
    (measurable_snd : Measurable (Prod.snd : Lab × Path Conf → Path Conf))
  have hN (n : ℕ) : MeasurableSet {p : Lab × Path Conf | «continue?» p.2 0 n p.1.1 ≠ none} :=
    AtomBranches.measurableSet_continue_none.compl.preimage
      (measurable_snd.prodMk (measurable_const.prodMk
        (measurable_const.prodMk (measurable_fst.comp measurable_fst))))
  convert h₀.inter (hS.inter (MeasurableSet.iInter hN)) using 1
  ext p
  simp [Valid]

theorem valid_present {q : Lab} {w : Path Conf} (h : Valid q w) :
    1 ≤ (w 0).toMeasure {q.1} := h.1.symm ▸ one_le_kappa q

private abbrev branch {q : Lab} {w : Path Conf} (h : Valid q w) :=
  maximalBranch w (fun t => (h.2.1 t).1) 0 q.1 (valid_present h)

private theorem live {q : Lab} {w : Path Conf} (h : Valid q w) (t : ℝ≥0) :
    t ∈ (branch h).I := by
  obtain ⟨hz, _⟩ := maximalBranch_through w (fun s => (h.2.1 s).1) 0 q.1 (valid_present h)
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact (branch h).ordConnected.out hz (h.2.2 n) ⟨zero_le, hn⟩

private def track {q : Lab} {w : Path Conf} (h : Valid q w) : Path ℂ :=
  ⟨fun t => (branch h).pos ⟨t, live h t⟩,
    (branch h).continuous_pos.comp (continuous_id.subtype_mk (live h))⟩

private theorem track_present {q : Lab} {w : Path Conf} (h : Valid q w) (t : ℝ≥0) :
    1 ≤ (w t).toMeasure {track h t} :=
  (branch h).present ⟨t, live h t⟩

private def tagValid {q : Lab} {w : Path Conf} (h : Valid q w) : MarkPath :=
  ⟨fun t => atomLab (w t) (track h t),
    (track h).continuous.prodMk (continuous_erase_trace w (track h) (track_present h))⟩

open Classical in
def tagMap (q : Lab) (w : Path Conf) : MarkPath :=
  if h : Valid q w then tagValid h else ContinuousMap.const _ q

theorem tagMap_maximal {q : Lab} {w : Path Conf} (h : Valid q w) (t : ℝ≥0) :
    ∃ ht : t ∈ (maximalBranch w (fun s => (h.2.1 s).1) 0 q.1 (valid_present h)).I,
      (tagMap q w t).1 = (maximalBranch w (fun s => (h.2.1 s).1) 0 q.1
        (valid_present h)).pos ⟨t, ht⟩ := by
  rw [tagMap, dite_eq_left h]
  exact ⟨live h t, rfl⟩

def TaggedPath (q : Lab) (w : Path Conf) (v : MarkPath) : Prop :=
  ev 0 v = q ∧ ∀ t,
    «continue?» w 0 t q.1 = some (v t).1 ∧
    (v t).2 = Campbell.eraseAt (w t) (v t).1 ∧ kappa (v t) = w t

theorem taggedPath_of_valid {q : Lab} {w : Path Conf} (h : Valid q w) :
    TaggedPath q w (tagMap q w) := by
  unfold TaggedPath
  rw [tagMap, dite_eq_left h]
  obtain ⟨_, hstart⟩ := maximalBranch_through w (fun s => (h.2.1 s).1) 0 q.1 (valid_present h)
  refine ⟨?_, fun t => ⟨maximalBranch_continue_eq w _ _ _ _ ⟨t, live h t⟩,
    rfl, kappa_atomLab (track_present h t)⟩⟩
  change atomLab (w 0) (track h 0) = q
  rw [show track h 0 = q.1 from hstart, h.1, atomLab_kappa]

private def endpoint (t : ℝ≥0) (p : Lab × Path Conf) : ℂ :=
  (AtomBranches.endpoint (p.2, 0, t, p.1.1)).elim id (fun _ => 0)

private theorem measurable_endpoint (t : ℝ≥0) : Measurable (endpoint t) :=
  (measurable_id.sumElim measurable_const).comp <|
    AtomBranches.measurable_endpoint.comp
      (measurable_snd.prodMk (measurable_const.prodMk
        (measurable_const.prodMk (measurable_fst.comp measurable_fst))))

theorem measurable_tagMap : Measurable (fun p : Lab × Path Conf => tagMap p.1 p.2) := by
  classical
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hm : Measurable (fun p : Lab × Path Conf => atomLab (p.2 t) (endpoint t p)) :=
    measurable_atomLab.comp (((ContinuousMap.measurable_eval t).comp measurable_snd).prodMk
      (measurable_endpoint t))
  let E : Set (Lab × Path Conf) := {p | Valid p.1 p.2}
  let inst : DecidablePred (· ∈ E) := Classical.decPred _
  have hE : MeasurableSet E := measurableSet_valid
  suffices he : E.piecewise (fun p => atomLab (p.2 t) (endpoint t p)) Prod.fst =
      fun p => tagMap p.1 p.2 t by
    rw [← he]
    exact hm.piecewise hE measurable_fst
  funext p
  by_cases hp : Valid p.1 p.2
  · rw [Set.piecewise_eq_of_mem E _ _ (show p ∈ E from hp)]
    have he := ((taggedPath_of_valid hp).2 t).1
    have hz : endpoint t p = (tagMap p.1 p.2 t).1 := by
      simp [endpoint, AtomBranches.endpoint, he]
    rw [hz]
    exact Prod.ext rfl ((taggedPath_of_valid hp).2 t).2.1.symm
  · rw [Set.piecewise_eq_of_notMem E _ _ (show p ∉ E from hp)]
    simp [tagMap, hp]

theorem measurable_tagMap_at (q : Lab) : Measurable (tagMap q) :=
  measurable_tagMap.comp (measurable_const.prodMk measurable_id)

theorem tagMap_restart {q : Lab} {w : Path Conf} (h : Valid q w) (s : ℝ≥0) :
    Valid (tagMap q w s) (shift s w) ∧
      tagMap (tagMap q w s) (shift s w) = shift s (tagMap q w) := by
  rw [show tagMap q w = tagValid h by rw [tagMap, dite_eq_left h]]
  let a : Path ℂ := shift s (track h)
  have he (t : ℝ≥0) :
      «continue?» (shift s w) 0 t (tagValid h s).1 = some (a t) := by
    apply AtomBranches.continue_eq_some_iff.mpr
    apply AtomBranches.exists_isTrace a (by simp [a, shift, tagValid, atomLab])
    intro u _
    change (w (s + u)).toMeasure {track h (s + u)} = 1
    apply le_antisymm _ (track_present h (s + u))
    rw [← Campbell.mult_cast]
    exact_mod_cast (h.2.1 (s + u)).1 (track h (s + u))
  have hv : Valid (tagValid h s) (shift s w) :=
    ⟨by
      change w (s + 0) = kappa (atomLab (w s) (track h s))
      rw [add_zero, kappa_atomLab (track_present h s)],
      fun t => h.2.1 (s + t), fun n => by rw [he n]; simp⟩
  refine ⟨hv, ?_⟩
  apply ContinuousMap.ext
  intro t
  have hf := (taggedPath_of_valid hv).2 t
  have htag := Option.some.inj (hf.1.symm.trans (he t))
  exact Prod.ext htag (hf.2.1.trans (congrArg (Campbell.eraseAt (w (s + t))) htag))

/-- Agreement with the pinned label wherever the full lift is defined. -/
theorem tagMap_eq_lpath_coordinate {q : Lab} (w : PathLift.W)
    (h₀ : w.val 0 = kappa q) (i : ℕ) (hi : Labeling.labelAt i (w.val 0) = q.1)
    (t : ℝ≥0) : (tagMap q w.val t).1 = PathLift.lpath w t i := by
  have hh (s : ℝ≥0) := hi ▸ PathLift.lpath_carried w i s
  have h : Valid q w.val := ⟨h₀, w.property.1, fun n => by rw [hh n]; simp⟩
  exact Option.some.inj (((taggedPath_of_valid h).2 t).1.symm.trans (hh t))

def forget (v : MarkPath) : Path Conf := ⟨fun t => kappa (v t), continuous_kappa.comp v.continuous⟩

theorem measurable_forget : Measurable forget :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    measurable_kappa.comp (ContinuousMap.measurable_eval t)

theorem forget_tagMap {q : Lab} {w : Path Conf} (h : Valid q w) :
    forget (tagMap q w) = w :=
  ContinuousMap.ext fun t => ((taggedPath_of_valid h).2 t).2.2

section History

open Ginibre.Dirichlet.FiltrationTransportGeneric
open scoped MeasureTheory

private def held (t : ℝ≥0) (w : Path Conf) : Path Conf :=
  ⟨fun s => w (min s t), w.continuous.comp (continuous_id.min continuous_const)⟩

private theorem past_ev {s t : ℝ≥0} (hs : s ≤ t) :
    @Measurable (Path Conf) Conf (past t) _ (ev s) :=
  history_eval ev hs

private theorem measurable_held (t : ℝ≥0) :
    @Measurable (Path Conf) (Path Conf) (past t) _ (held t) := by
  exact (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _
    (Path Conf) (past t) (held t)).mpr fun s => past_ev (min_le_right s t)

/-- The branch observation uses only the unmarked path up to the given time. -/
def causalEval (q : Lab) (t : ℝ≥0) (w : Path Conf) : Lab :=
  atomLab (w t) (endpoint t (q, held t w))

private theorem causalEval_past_of {t : ℝ≥0} {f : Path Conf → Lab}
    (hf : @Measurable (Path Conf) Lab (past t) _ f) :
    @Measurable (Path Conf) Lab (past t) _ (fun w => causalEval (f w) t w) :=
  measurable_atomLab.comp ((past_ev le_rfl).prodMk
    ((measurable_endpoint t).comp (hf.prodMk (measurable_held t))))

theorem measurable_causalEval (q : Lab) (t : ℝ≥0) :
    @Measurable (Path Conf) Lab (past t) _ (causalEval q t) :=
  causalEval_past_of measurable_const

theorem causalEval_eq {q : Lab} {w : Path Conf} (h : Valid q w) (t : ℝ≥0) :
    causalEval q t w = tagMap q w t := by
  have he : «continue?» (held t w) 0 t q.1 = «continue?» w 0 t q.1 :=
    AtomBranches.continue_congrOn (fun s hs => by
      change w (min s t) = w s
      rw [uIcc_of_le zero_le] at hs
      rw [min_eq_left hs.2]) _
  have hv := (taggedPath_of_valid h).2 t
  simp only [causalEval, endpoint, AtomBranches.endpoint, he, hv.1, Sum.elim_inl, id_eq,
    atomLab]
  exact Prod.ext rfl hv.2.1.symm

end History

section Rows

/-- The unmarked co-polar invariant set with almost-sure forward completeness.
The argument uses the equilibrium WNE input through the B5 theorem. -/
def startSet (h : (mu.bind P) WNE = 1) : Set Conf :=
  (BranchTubes.ginInf_nonExplosion_good_of_B4
    (b4Input_of_WNE_eq_one h)).choose

theorem startSet_spec (h : (mu.bind P) WNE = 1) :
    startSet h ⊆ Ssi ∧ good ginForm P (startSet h) ∧
    ∀ ξ ∈ startSet h, ∀ᵐ w ∂(P ξ), w ∉ BranchTubes.badRight := by
  obtain ⟨hB, hcap, hsub, hfull⟩ :=
    (BranchTubes.ginInf_nonExplosion_good_of_B4 (b4Input_of_WNE_eq_one h)).choose_spec
  exact ⟨hsub, ⟨hB, hcap, fun ξ hξ => (hfull ξ hξ).mono fun _ hw => ⟨hw.1, hw.2.1⟩⟩,
    fun ξ hξ => (hfull ξ hξ).mono fun _ hw => hw.2.2⟩

theorem ae_valid_and_stay (h : (mu.bind P) WNE = 1) {q : Lab}
    (hq : q ∈ kappa ⁻¹' startSet h) :
    ∀ᵐ w ∂(P (kappa q)), Valid q w ∧ ∀ t, w t ∈ startSet h := by
  obtain ⟨hsub, hgood, havoid⟩ := startSet_spec h
  filter_upwards [hgood.2.2 (kappa q) hq, havoid (kappa q) hq] with w hw hb
  have hs : ∀ t, w t ∈ Ssi := fun t => hsub (hw.2 t)
  have hs' : AllSimple w := fun t => (hs t).1
  have hstart : w 0 = kappa q := hw.1
  have hz : 1 ≤ (w 0).toMeasure {q.1} := by rw [hstart]; exact one_le_kappa q
  let a := maximalBranch w hs' 0 q.1 hz
  obtain ⟨h₀, _⟩ := maximalBranch_through w hs' 0 q.1 hz
  have hunbound : ¬ BddAbove a.I := by
    intro hB
    have hsup := isLUB_csSup a.nonempty hB
    apply hb
    apply mem_iUnion.mpr
    refine ⟨(0 : ℚ≥0), (BranchTubes.mem_badAt_iff_finite_right_endpoint hs' 0).mpr ?_⟩
    have ha : (↑(0 : ℚ≥0) : ℝ≥0) ∈ a.I := by simpa using h₀
    refine ⟨a, maximalBranch_maximal w hs' 0 q.1 hz, ha, sSup a.I, hsup, ?_⟩
    intro hm
    obtain ⟨t, ht, htI⟩ : ∃ t, sSup a.I < t ∧ t ∈ a.I :=
      Filter.Eventually.exists_gt (a.isOpen.mem_nhds hm)
    exact (not_lt_of_ge (hsup.1 htI)) ht
  refine ⟨⟨hw.1, hs, fun n => ?_⟩, hw.2⟩
  obtain ⟨r, hr, hnr⟩ := not_bddAbove_iff.mp hunbound (n : ℝ≥0)
  exact a.ordConnected.out h₀ hr ⟨zero_le, hnr.le⟩

private theorem measurable_constPath : Measurable (ContinuousMap.const ℝ≥0 : Lab → MarkPath) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => measurable_id

private def jointKernel : Kernel Lab (Lab × Path Conf) :=
  Kernel.id ⊗ₖ
    (Kernel.prodMkLeft Lab (P.comap kappa measurable_kappa))

private theorem jointKernel_apply (q : Lab) :
    jointKernel q = (P (kappa q)).map (Prod.mk q) := by
  ext B hB
  have hm : Measurable (Prod.mk q : Path Conf → Lab × Path Conf) :=
    measurable_const.prodMk measurable_id
  rw [jointKernel, Kernel.compProd_apply hB, Kernel.id_apply, lintegral_dirac,
    Measure.map_apply hm hB]
  rfl

open Classical in
/-- Outside the B5 fibre the row is the constant path at its marked start. -/
def Q (h : (mu.bind P) WNE = 1) : Kernel Lab MarkPath :=
  Kernel.piecewise ((startSet_spec h).2.1.1.preimage measurable_kappa)
    (jointKernel.map (fun p => tagMap p.1 p.2))
    (Kernel.deterministic _ measurable_constPath)

instance instIsMarkovKernelQ (h : (mu.bind P) WNE = 1) : IsMarkovKernel (Q h) := by
  have : IsMarkovKernel jointKernel := by unfold jointKernel; infer_instance
  have := Kernel.IsMarkovKernel.map jointKernel measurable_tagMap
  unfold Q
  infer_instance

theorem Q_apply (h : (mu.bind P) WNE = 1) {q : Lab} (hq : q ∈ kappa ⁻¹' startSet h) :
    Q h q = (P (kappa q)).map (tagMap q) := by
  classical
  have hm : Measurable (Prod.mk q : Path Conf → Lab × Path Conf) :=
    measurable_const.prodMk measurable_id
  rw [Q, Kernel.piecewise_apply, ite_eq_left hq, Kernel.map_apply _ measurable_tagMap,
    jointKernel_apply, Measure.map_map measurable_tagMap hm]
  rfl

theorem Q_trap (h : (mu.bind P) WNE = 1) {q : Lab} (hq : q ∉ kappa ⁻¹' startSet h) :
    Q h q = Measure.dirac (ContinuousMap.const ℝ≥0 q) := by
  classical
  rw [Q, Kernel.piecewise_apply, ite_eq_right hq, Kernel.deterministic_apply]

theorem ae_taggedPath (h : (mu.bind P) WNE = 1) {q : Lab}
    (hq : q ∈ kappa ⁻¹' startSet h) :
    ∀ᵐ w ∂(P (kappa q)), TaggedPath q w (tagMap q w) :=
  (ae_valid_and_stay h hq).mono fun _ hw => taggedPath_of_valid hw.1

theorem Q_normal (h : (mu.bind P) WNE = 1) (q : Lab) :
    ∀ᵐ v ∂(Q h q), ev 0 v = q := by
  change ∀ᵐ v ∂(Q h q), v 0 = q
  by_cases hq : q ∈ kappa ⁻¹' startSet h
  · rw [Q_apply h hq, ae_map_iff (measurable_tagMap_at q).aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)]
    exact (ae_taggedPath h hq).mono fun _ hw => hw.1
  · rw [Q_trap h hq]
    rw [ae_dirac_eq]
    rfl

theorem Q_reverse (h : (mu.bind P) WNE = 1) {q : Lab} (hq : q ∈ kappa ⁻¹' startSet h) :
    (Q h q).map forget = P (kappa q) := by
  rw [Q_apply h hq, Measure.map_map measurable_forget (measurable_tagMap_at q),
    Measure.map_congr (show forget ∘ tagMap q =ᵐ[P (kappa q)] id from
      (ae_valid_and_stay h hq).mono fun _ hw => forget_tagMap hw.1), Measure.map_id]

theorem Q_stays (h : (mu.bind P) WNE = 1) {q : Lab} (hq : q ∈ kappa ⁻¹' startSet h) :
    ∀ᵐ v ∂(Q h q), ∀ t, ev t v ∈ kappa ⁻¹' startSet h := by
  have hs : ∀ᵐ w ∂((Q h q).map forget), ∀ t, w t ∈ startSet h := by
    rw [Q_reverse h hq]
    exact (ae_valid_and_stay h hq).mono fun _ hw => hw.2
  exact ae_of_ae_map measurable_forget.aemeasurable hs

theorem counted_from_row (h : (mu.bind P) WNE = 1) :
    ∀ᵐ ξ ∂mu, ξ ∈ startSet h ∧ ∀ x : ℂ, 1 ≤ ξ.toMeasure {x} →
      Q h (atomLab ξ x) = (P ξ).map (tagMap (atomLab ξ x)) := by
  have hcap := (startSet_spec h).2.1.2.1
  have hz : mu (startSet h)ᶜ = 0 :=
    Ginibre.Dirichlet.DiffusionUniqueness.measure_zero_of_polar ginForm hcap
  filter_upwards [ae_iff.mpr hz] with ξ hξ
  refine ⟨hξ, fun x hx => ?_⟩
  have hr := kappa_atomLab hx
  have hm : atomLab ξ x ∈ kappa ⁻¹' startSet h := by simpa only [mem_preimage, hr] using hξ
  simpa only [hr] using Q_apply h hm

end Rows

section Stopped

open Ginibre.Dirichlet.FiltrationTransportGeneric
open Ginibre.Dirichlet.AugmentedFiltration
open scoped MeasureTheory

private theorem joint_ev {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] :
    Measurable (Function.uncurry (ev (X := X))) :=
  (continuous_snd.eval continuous_fst).measurable

private theorem joint_shift {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [RegularSpace X] :
    Measurable (Function.uncurry (shift (X := X))) :=
  ContinuousMap.measurable_iff_eval.mpr fun s =>
    joint_ev.comp ((measurable_fst.add_const s).prodMk measurable_snd)

/-- Insert a stopped marked observation into the whole-future identity. -/
private theorem whole_parameter (M : Measure (Path Conf)) [IsFiniteMeasure M]
    (F : Filtration ℝ≥0 (ambient M)) (hwhole : Whole M P ev shift F)
    (Z : ℝ≥0 → Path Conf → Lab) (hZ : IsProgressive F Z)
    (τ : Path Conf → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    {A : Set (Path Conf)} (hA : StoppedEvent (ambient M) F τ A)
    {B : Set (Lab × Path Conf)} (hB : MeasurableSet B) :
    (completedLaw M) ((A ∩ {w | τ w < ⊤}) ∩
      {w | (Z ((τ w).untopD 0) w, shift ((τ w).untopD 0) w) ∈ B}) =
      ∫⁻ w in A ∩ {w | τ w < ⊤},
        P (ev ((τ w).untopD 0) w) (Prod.mk (Z ((τ w).untopD 0) w) ⁻¹' B)
        ∂(completedLaw M) := by
  classical
  let U := A ∩ {w | τ w < ⊤}
  let z := fun w => Z ((τ w).untopD 0) w
  let f := fun w => shift ((τ w).untopD 0) w
  let x := fun w => ev ((τ w).untopD 0) w
  have hU : MeasurableSet[ambient M] U := hA.finite_ambient
  have hz_eq : z = Ginibre.Dirichlet.AugmentedFiltration.valueAtStop Z τ 0 := by
    funext w
    change Z ((τ w).untopD 0) w = Z ((τ w).untopD 0 + 0) w
    rw [add_zero]
  have hz : Measurable[ambient M] z := hz_eq ▸ measurable_valueAtStop hZ hτ 0
  have hf : Measurable[ambient M] f := stopped_measurable le_rfl hτ joint_shift
  have hx : Measurable[ambient M] x := stopped_measurable le_rfl hτ joint_ev
  let H := P.comap x hx
  let N := (completedLaw M).restrict U
  let d := fun p : Path Conf × Path Conf => (z p.1, p.2)
  have hd : @Measurable _ _ (.prod (ambient M) inferInstance) _ d :=
    (hz.comp measurable_fst).prodMk measurable_snd
  have hpair : Measurable[ambient M] (fun w => (z w, f w)) := hz.prodMk hf
  let raw : MeasurableSpace (Path Conf) := inferInstance
  let mp := @Prod.instMeasurableSpace Lab (Path Conf) inferInstance raw
  let side := @Prod.instMeasurableSpace (Path Conf) (Path Conf) (ambient M) raw
  have hfin : @IsFiniteMeasure (Path Conf) (ambient M) N :=
    ⟨(Measure.restrict_le_self (μ := completedLaw M) (s := U) univ).trans_lt
      (show (completedLaw M) univ < ⊤ from measure_lt_top M univ)⟩
  have hfinmap : @IsFiniteMeasure (Lab × Path Conf) mp
      (@Measure.map _ _ (ambient M) mp (fun w => (z w, f w)) N) :=
    Measure.isFiniteMeasure_map _ _
  have he : @Measure.map _ _ (ambient M) mp (fun w => (z w, f w)) N =
      @Measure.map _ _ side mp d (N ⊗ₘ H) := by
    apply Measure.ext_prod
    intro C D hC hD
    have hp : MeasurableSet (C ×ˢ D) := hC.prod hD
    rw [Measure.map_apply hpair hp, Measure.map_apply hd hp, Measure.compProd_apply (hd hp)]
    change (completedLaw M).restrict U _ = ∫⁻ w in U,
      P (x w) (Prod.mk w ⁻¹' (d ⁻¹' (C ×ˢ D))) ∂(completedLaw M)
    rw [Measure.restrict_apply (hpair hp)]
    have hs (w) : Prod.mk w ⁻¹' (d ⁻¹' (C ×ˢ D)) =
        if z w ∈ C then D else ∅ := by
      classical
      ext u
      by_cases hw : z w ∈ C <;> simp [d, hw]
    have hint : (fun w => P (x w) (Prod.mk w ⁻¹' (d ⁻¹' (C ×ˢ D)))) =
        (z ⁻¹' C).indicator (fun w => P (x w) D) := by
      classical
      funext w
      by_cases hw : z w ∈ C <;> simp [hs, Set.indicator, hw]
    rw [hint, setLIntegral_indicator (hz hC)]
    have hAz : StoppedEvent (ambient M) F τ (A ∩ z ⁻¹' C) := by
      have hst : StoppedEvent (ambient M) F τ (z ⁻¹' C) := by
        rw [hz_eq]
        exact stoppedEvent_valueAtStop hZ hτ hC
      refine ⟨hA.1.inter hst.1, fun t => ?_⟩
      convert (hA.2 t).inter (hst.2 t) using 1
      ext w
      simp only [mem_inter_iff]
      tauto
    have hleft : (fun w => (z w, f w)) ⁻¹' (C ×ˢ D) ∩ U =
        ((A ∩ z ⁻¹' C) ∩ {w | τ w < ⊤}) ∩ {w | f w ∈ D} := by
      ext w
      simp only [mem_inter_iff, mem_preimage, mem_prod, U]
      tauto
    have hright : z ⁻¹' C ∩ U = (A ∩ z ⁻¹' C) ∩ {w | τ w < ⊤} := by
      ext w
      simp only [mem_inter_iff, U]
      tauto
    rw [hleft, hright]
    exact hwhole τ hτ (A ∩ z ⁻¹' C) hAz D hD
  have hh := congrArg (fun ν : Measure (Lab × Path Conf) => ν B) he
  rw [Measure.map_apply hpair hB, Measure.map_apply hd hB, Measure.compProd_apply (hd hB)] at hh
  rw [show (completedLaw M) (U ∩ {w | (z w, f w) ∈ B}) =
    N ((fun w => (z w, f w)) ⁻¹' B) by
      rw [Measure.restrict_apply (hpair hB), inter_comm]
      rfl]
  exact hh

private theorem fixed_conf_finite (ν : Measure Conf) [IsFiniteMeasure ν] :
    (GinConfFiltration.fixed (ν.bind P)).IsRightContinuous ∧
      Whole (ν.bind P) P ev shift (GinConfFiltration.fixed (ν.bind P)) := by
  by_cases hν : ν = 0
  · subst ν
    rw [Measure.bind_zero_left]
    constructor
    · refine ⟨fun t A _ => ⟨∅, @MeasurableSet.empty _ (past t), ?_⟩⟩
      rw [ae_zero]
      exact Filter.eventually_bot
    · intro τ _ A _ B _
      have hzero : completedLaw (0 : Measure (Path Conf)) = 0 := by
        let _ := ambient (0 : Measure (Path Conf))
        ext
        rfl
      rw [hzero]
      simp
  let a := ν univ
  have ha : a ≠ 0 := fun h => hν (Measure.measure_univ_eq_zero.mp h)
  have hat : a ≠ ⊤ := measure_ne_top ν univ
  let p : ProbabilityMeasure Conf := ⟨a⁻¹ • ν, ⟨by
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel ha hat]⟩⟩
  have hνp : ν = a • (p : Measure Conf) := by
    change ν = a • (a⁻¹ • ν)
    rw [smul_smul, ENNReal.mul_inv_cancel ha hat, one_smul]
  let M := (p : Measure Conf).bind P
  have hM : ν.bind P = a • M := by
    rw [show a • M = (a • (p : Measure Conf)).bind P from
      (Measure.bind_smul a _ P.aemeasurable).symm, ← hνp]
  obtain ⟨hr, hw⟩ := GinConfFiltration.conf_fixed_laws p
  rw [hM]
  refine ⟨?_, whole_fixedHistory_smul M a P ev (fun _ => ContinuousMap.measurable_eval _)
    shift joint_ev (fun _ => hw)⟩
  apply rightContinuous_of_preimage id ?_ hr
  intro t A
  exact ⟨completeAt_le_of_ac (Measure.AbsolutelyContinuous.rfl.smul_left a) _ _,
    completeAt_le_of_ac (Measure.absolutelyContinuous_smul (μ := M) ha) _ _⟩

private theorem ae_of_bind (ν : Measure Conf) {E : Set (Path Conf)} (hE : MeasurableSet E)
    (h : ∀ᵐ x ∂ν, ∀ᵐ w ∂(P x), w ∈ E) :
    ∀ᵐ w ∂(ν.bind P), w ∈ E := by
  rw [ae_iff]
  change (ν.bind P) Eᶜ = 0
  rw [Measure.bind_apply hE.compl P.aemeasurable]
  exact lintegral_eq_zero_of_ae_eq_zero (h.mono fun _ hx => ae_iff.mp hx)

private theorem ae_rows_of_bind (ν : Measure Conf) {p : Path Conf → Prop}
    (h : ∀ᵐ w ∂(ν.bind P), p w) : ∀ᵐ x ∂ν, ∀ᵐ w ∂(P x), p w := by
  let A := {w | ¬p w}
  have hA : (ν.bind P) A = 0 := ae_iff.mp h
  have hB : (ν.bind P) (toMeasurable (ν.bind P) A) = 0 := by rwa [measure_toMeasurable]
  rw [Measure.bind_apply (measurableSet_toMeasurable _ _) P.aemeasurable,
    lintegral_eq_zero_iff (P.measurable_coe (measurableSet_toMeasurable _ _))] at hB
  exact hB.mono fun x hx => ae_iff.mpr
    (measure_mono_null (subset_toMeasurable (ν.bind P) A) hx)

private theorem ae_of_bind_completed (ν : Measure Conf) {E : Set (Path Conf)}
    (hE : MeasurableSet[ambient (ν.bind P)] E)
    (h : ∀ᵐ x ∂ν, ∀ᵐ w ∂(P x), w ∈ E) :
    ∀ᵐ w ∂(ν.bind P), w ∈ E := by
  obtain ⟨B, hB, hEB⟩ := hE
  have hBfull := (h.and (ae_rows_of_bind ν hEB)).mono fun x hx =>
    (hx.1.and hx.2).mono fun w hw => hw.2.mp hw.1
  exact ((ae_of_bind ν hB hBfull).and hEB).mono fun w hw => hw.2.mpr hw.1

private theorem ae_marked_current_in_fibre (h : (mu.bind P) WNE = 1) (ν : Measure Conf)
    (hν : ∀ᵐ x ∂ν, x ∈ startSet h) (s : Path Conf → ℝ≥0)
    (hs : Measurable[ambient (ν.bind P)] s) :
    ∀ᵐ w ∂(ν.bind P), ev (s w) w ∈ startSet h := by
  have hm : Measurable[ambient (ν.bind P)] (fun w => ev (s w) w) :=
    joint_ev.comp (hs.prodMk (measurable_id'' le_eventuallyMeasurableSpace))
  apply ae_of_bind_completed ν (hm (startSet_spec h).2.1.1)
  exact hν.mono fun x hx =>
    (((startSet_spec h).2.1.2.2 x hx).mono fun w hw => hw.2 (s w))

set_option maxHeartbeats 500000 in
private theorem transfer_component (h : (mu.bind P) WNE = 1)
    (ν : Measure Lab) [IsFiniteMeasure ν] (f : Conf → Lab) (hf : Measurable f)
    (hν : ∀ᵐ q ∂ν, q ∈ kappa ⁻¹' startSet h ∧ f (kappa q) = q) :
    let N := ν.bind (Q h)
    (GinConfFiltration.fixed N).IsRightContinuous ∧
      Whole N (Q h) ev shift (GinConfFiltration.fixed N) := by
  dsimp only
  let ϑ := ν.map kappa
  let M := ϑ.bind P
  let N := ν.bind (Q h)
  let d (w : Path Conf) := tagMap (f (w 0)) w
  have hd : Measurable d :=
    measurable_tagMap.comp (((hf.comp (ContinuousMap.measurable_eval 0))).prodMk measurable_id)
  have hrows : ∀ᵐ x ∂ϑ, x ∈ startSet h ∧ kappa (f x) = x := by
    apply (ae_map_iff measurable_kappa.aemeasurable
      ((startSet_spec h).2.1.1.inter
        (measurableSet_eq_fun (measurable_kappa.comp hf) measurable_id))).mpr
    exact hν.mono fun q hq => ⟨hq.1, congrArg kappa hq.2⟩
  have hMclose : ∀ᵐ w ∂M, Valid (f (w 0)) w := by
    apply ae_of_bind ϑ (measurableSet_valid.preimage
      ((hf.comp (ContinuousMap.measurable_eval 0)).prodMk measurable_id))
    refine hrows.mono fun x hx => ?_
    have hgood : f x ∈ kappa ⁻¹' startSet h := by
      change kappa (f x) ∈ startSet h
      rw [hx.2]
      exact hx.1
    have hh := ae_valid_and_stay h hgood
    rw [hx.2] at hh
    exact hh.mono fun w hw => by
      change Valid (f (w 0)) w
      rw [hw.1.1, hx.2]
      exact hw.1
  have hre : MeasurePreserving forget N M :=
    preserving_mix ⟨measurable_kappa, rfl⟩ measurable_forget (Q h) P
      (hν.mono fun _ hq => Q_reverse h hq.1)
  have hfor : MeasurePreserving d M N := by
    have hpres : MeasurePreserving f ϑ ν := by
      refine ⟨hf, ?_⟩
      rw [Measure.map_map hf measurable_kappa,
        Measure.map_congr (show f ∘ kappa =ᵐ[ν] id from hν.mono fun _ hq => hq.2),
        Measure.map_id]
    refine preserving_mix hpres hd P (Q h) ?_
    refine hrows.mono fun x hx => ?_
    have hgood : f x ∈ kappa ⁻¹' startSet h := by
      change kappa (f x) ∈ startSet h
      rw [hx.2]
      exact hx.1
    rw [Q_apply h hgood, hx.2]
    exact Measure.map_congr ((GinConfKernel.P_normal x).mono fun w hw => by
      change tagMap (f (w 0)) w = tagMap (f x) w
      rw [show w 0 = x from hw])
  have hfd : forget ∘ d =ᵐ[M] id :=
    hMclose.mono fun _ hw => forget_tagMap hw
  have hdf : d ∘ forget =ᵐ[N] id := by
    rw [← hfor.map_eq]
    apply (ae_map_iff hfor.measurable.aemeasurable
      (measurableSet_eq_fun (hd.comp measurable_forget) measurable_id)).mpr
    exact hfd.mono fun w hw => congrArg d hw
  have hdp (t : ℝ≥0) : @Measurable _ _ (GinConfFiltration.fixed M t)
      (GinConfFiltration.fixed N t) d := by
    apply completed_pullback hfor
    apply measurable_history ev
    intro s hs
    have hq : @Measurable _ _ (past s) _ (fun w : Path Conf => f (w 0)) :=
      hf.comp (past_ev zero_le)
    have hc := (causalEval_past_of hq).mono
      ((GinConfFiltration.fixed M).mono hs |>.trans' le_eventuallyMeasurableSpace) le_rfl
    exact EventuallyMeasurable.congr hc (hMclose.mono fun _ hw => (causalEval_eq hw s).symm)
  have hep (t : ℝ≥0) : @Measurable _ _ (GinConfFiltration.fixed N t)
      (GinConfFiltration.fixed M t) forget := by
    apply completed_pullback hre
    exact (raw_pullback ev ev forget measurable_kappa (fun _ _ => rfl) t).mono
      le_eventuallyMeasurableSpace le_rfl
  have hiff (t) (A : Set MarkPath) :
      MeasurableSet[GinConfFiltration.fixed M t] (d ⁻¹' A) ↔
        MeasurableSet[GinConfFiltration.fixed N t] A :=
    completed_preimage_iff (hdp t) (hep t) hdf A
  have hfinϑ : IsFiniteMeasure ϑ := Measure.isFiniteMeasure_map _ _
  obtain ⟨hRC,hwhole⟩ := fixed_conf_finite ϑ
  refine ⟨rightContinuous_of_preimage d hiff hRC, ?_⟩
  intro τ hτ A hA B hB
  have hcomp := preserving_completion hfor
  have hτ' : IsStoppingTime (GinConfFiltration.fixed M) (τ ∘ d) := stoppingTime_comp hdp hτ
  have hA' : StoppedEvent (ambient M) (GinConfFiltration.fixed M) (τ ∘ d) (d ⁻¹' A) := by
    let _ : MeasurableSpace (Path Conf) := ambient M
    let _ : MeasurableSpace MarkPath := ambient N
    exact stoppedEvent_preimage hcomp.measurable hdp hA
  let s (w : Path Conf) := ((τ ∘ d) w).untopD 0
  let Z (t : ℝ≥0) (w : Path Conf) := ev t (d w)
  have hZ : IsProgressive (GinConfFiltration.fixed M) Z :=
    progressive_of_adapted_rightContinuous
      (fun t => (history_eval ev (show t ≤ t from le_rfl)).mono le_eventuallyMeasurableSpace le_rfl
        |>.comp (hdp t))
      (fun w t => (d w).continuous.continuousAt.continuousWithinAt)
  have hI := whole_parameter M (GinConfFiltration.fixed M) hwhole Z hZ (τ ∘ d) hτ'
    hA' (measurable_tagMap hB)
  let U : Set MarkPath := A ∩ {v | τ v < ⊤}
  let τ' (v : MarkPath) := (τ v).untopD 0
  have hU : MeasurableSet[ambient N] U := hA.finite_ambient
  have hV : MeasurableSet[ambient N] {v | shift (τ' v) v ∈ B} :=
    stopped_measurable le_rfl hτ joint_shift hB
  have hfibre := ae_marked_current_in_fibre h ϑ (hrows.mono fun _ hx => hx.1) s
    ((hτ'.measurable').untopD 0)
  have hset : d ⁻¹' (U ∩ {v | shift (τ' v) v ∈ B}) =ᵐ[completedLaw M]
      ((d ⁻¹' A ∩ {w | (τ ∘ d) w < ⊤}) ∩
        {w | (Z (s w) w, shift (s w) w) ∈ (fun p => tagMap p.1 p.2) ⁻¹' B}) := by
    filter_upwards [show ∀ᵐ w ∂completedLaw M, Valid (f (w 0)) w from hMclose] with w hw
    have he := (tagMap_restart hw (s w)).2
    change ((d w ∈ A ∧ τ (d w) < ⊤) ∧ shift (s w) (d w) ∈ B) =
      ((d w ∈ A ∧ τ (d w) < ⊤) ∧ tagMap (d w (s w)) (shift (s w) w) ∈ B)
    rw [he]
  have hrow : ∀ᵐ w ∂(completedLaw M),
      P (ev (s w) w) (Prod.mk (Z (s w) w) ⁻¹' ((fun p => tagMap p.1 p.2) ⁻¹' B)) =
        Q h (Z (s w) w) B := by
    filter_upwards [show ∀ᵐ w ∂completedLaw M, Valid (f (w 0)) w from hMclose,
      show ∀ᵐ w ∂completedLaw M, ev (s w) w ∈ startSet h from hfibre] with w hw hy
    have he : kappa (Z (s w) w) = ev (s w) w := ((taggedPath_of_valid hw).2 _).2.2
    have hg : Z (s w) w ∈ kappa ⁻¹' startSet h := by
      change kappa (Z (s w) w) ∈ startSet h
      rwa [he]
    rw [Q_apply h hg, he, Measure.map_apply (measurable_tagMap_at _) hB]
    rfl
  have ht := stopped_row_measurable (P := N) le_rfl hτ joint_ev (Q h) hB
  change completedLaw N (U ∩ {v | shift (τ' v) v ∈ B}) =
    ∫⁻ v in U, Q h (ev (τ' v) v) B ∂completedLaw N
  let _ := ambient M
  let _ := ambient N
  rw [← hcomp.measure_preimage (hU.inter hV).nullMeasurableSet, measure_congr hset]
  refine hI.trans ?_
  have heU : (d ⁻¹' A ∩ {w | (τ ∘ d) w < ⊤}) = d ⁻¹' U := rfl
  rw [heU]
  exact (setLIntegral_congr_fun_ae (hcomp.measurable hU) (hrow.mono fun _ hw _ => hw)).trans
    (hcomp.setLIntegral_comp_preimage hU ht)

private def labelSlice (h : (mu.bind P) WNE = 1) (i : ℕ) : Set Lab :=
  {q | q ∈ kappa ⁻¹' startSet h ∧ Labeling.labelAt i (kappa q) = q.1}

private theorem measurableSet_labelSlice (h : (mu.bind P) WNE = 1) (i : ℕ) :
    MeasurableSet (labelSlice h i) :=
  ((startSet_spec h).2.1.1.preimage measurable_kappa).inter
    (measurableSet_eq_fun ((Labeling.measurable_labelAt i).comp measurable_kappa) measurable_fst)

private theorem labelSlice_disjoint (h : (mu.bind P) WNE = 1) :
    Pairwise (Disjoint on labelSlice h) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun q hi hj => hij ?_
  have hs := (startSet_spec h).1 hi.1
  exact Labeling.labelAt_injective hs (hi.2.trans hj.2.symm)

private theorem iUnion_labelSlice (h : (mu.bind P) WNE = 1) :
    ⋃ i : ℕ, labelSlice h i = kappa ⁻¹' startSet h := by
  ext q
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact hi.1
  · intro hq
    obtain ⟨i, hi⟩ := Labeling.exists_labelAt_eq ((startSet_spec h).1 hq) (one_le_kappa q)
    exact ⟨i, hq, hi⟩

/-- Completed pasts of countably many components paste when their supports
are separated by events already visible at time zero. -/
private theorem completeAt_sum (N : ℕ → Measure MarkPath) (E : ℕ → Set MarkPath)
    (m : MeasurableSpace MarkPath)
    (hE : ∀ i, MeasurableSet[m] (E i)) (hd : Pairwise (Disjoint on E))
    (hfull : ∀ i, ∀ᵐ w ∂N i, w ∈ E i) :
    completeAt (Measure.sum N) m = ⨅ i, completeAt (N i) m := by
  classical
  apply le_antisymm
  · exact le_iInf fun i => completeAt_le_of_ac (mΩ := ContinuousMap.measurableSpace)
      (Measure.absolutelyContinuous_of_le (Measure.le_sum N i)) m
  · intro A hA
    choose B hB heq using fun i =>
      (show MeasurableSet[completeAt (N i) m] A from MeasurableSpace.measurableSet_iInf.mp hA i)
    refine ⟨⋃ i, B i ∩ E i, MeasurableSet.iUnion fun i => (hB i).inter (hE i),
      Measure.ae_sum_iff.mpr fun i => ?_⟩
    filter_upwards [heq i, hfull i] with w hw hi
    have he : (w ∈ ⋃ j, B j ∩ E j) ↔ w ∈ B i := by
      simp only [mem_iUnion, mem_inter_iff]
      constructor
      · rintro ⟨j,hj,hj'⟩
        by_cases hji : j = i
        · rwa [hji] at hj
        · exact (Set.disjoint_left.mp (hd hji) hj' hi).elim
      · exact fun h => ⟨i,h,hi⟩
    exact hw.trans (propext he.symm)

private theorem whole_sum (N : ℕ → Measure MarkPath) (L : Kernel Lab MarkPath)
    (h : ∀ i, Whole (N i) L ev shift (GinConfFiltration.fixed (N i))) :
    Whole (Measure.sum N) L ev shift (GinConfFiltration.fixed (Measure.sum N)) := by
  let M := Measure.sum N
  have hac (i) (m : MeasurableSpace MarkPath) : completeAt M m ≤ completeAt (N i) m :=
    completeAt_le_of_ac (mΩ := ContinuousMap.measurableSpace)
      (Measure.absolutelyContinuous_of_le (Measure.le_sum N i)) m
  intro τ hτ A hA B hB
  let U := A ∩ {w | τ w < ⊤}
  let V := {w | shift ((τ w).untopD 0) w ∈ B}
  let f := fun w => L (ev ((τ w).untopD 0) w) B
  have hU : MeasurableSet[ambient M] U := hA.finite_ambient
  have hV : MeasurableSet[ambient M] V :=
    stopped_measurable (mΩ := ContinuousMap.measurableSpace) le_rfl hτ joint_shift hB
  have hf : Measurable[ambient M] f :=
    stopped_row_measurable (mΩ := ContinuousMap.measurableSpace) le_rfl hτ joint_ev L hB
  have hstep (i : ℕ) := ((h i).monoFiltration (F := GinConfFiltration.fixed M)
    (hac i _) (fun t => hac i (past t))) τ hτ A hA B hB
  let raw : MeasurableSpace MarkPath := inferInstance
  let _ : MeasurableSpace MarkPath := ambient M
  have hsum : completedLaw M = Measure.sum (fun i : ℕ => (completedLaw (N i)).trim
      (hac i raw)) := by
    ext A hA
    rw [Measure.sum_apply _ hA]
    simp_rw [trim_measurableSet_eq _ hA]
    exact Measure.sum_apply₀ N hA
  change completedLaw M (U ∩ V) = ∫⁻ w in U, f w ∂completedLaw M
  rw [hsum, Measure.sum_apply _ (hU.inter hV), Measure.restrict_sum _ hU, lintegral_sum_measure]
  congr 1
  funext i
  rw [trim_measurableSet_eq _ (hU.inter hV), restrict_trim _ _ hU, lintegral_trim _ hf]
  exact hstep i

/-- Both canonical completed-history laws for every finite initial marked law. -/
theorem Q_fixed_laws (h : (mu.bind P) WNE = 1) (ν : Measure Lab) [IsFiniteMeasure ν] :
    let M := ν.bind (Q h)
    (GinConfFiltration.fixed M).IsRightContinuous ∧
      Whole M (Q h) ev shift (GinConfFiltration.fixed M) := by
  let S := kappa ⁻¹' startSet h
  have hS : MeasurableSet S := (startSet_spec h).2.1.1.preimage measurable_kappa
  let N (i : ℕ) := (ν.restrict (labelSlice h i)).bind (Q h)
  have he : (ν.restrict S).bind (Q h) = Measure.sum N := by
    unfold S
    rw [← iUnion_labelSlice h, Measure.restrict_iUnion (labelSlice_disjoint h)
      (measurableSet_labelSlice h), Measure.bind_sum _ _ (Q h).aemeasurable]
  have hpart (i) : (GinConfFiltration.fixed (N i)).IsRightContinuous ∧
      Whole (N i) (Q h) ev shift (GinConfFiltration.fixed (N i)) := by
    let f (ξ : Conf) := atomLab ξ (Labeling.labelAt i ξ)
    have hf : Measurable f := measurable_atomLab.comp
      (measurable_id.prodMk (Labeling.measurable_labelAt i))
    apply transfer_component h (ν.restrict (labelSlice h i)) f hf
    exact (ae_restrict_mem (measurableSet_labelSlice h i)).mono fun q hq => by
      refine ⟨hq.1, ?_⟩
      change atomLab (kappa q) (Labeling.labelAt i (kappa q)) = q
      rw [hq.2, atomLab_kappa]
  have hRC : (GinConfFiltration.fixed ((ν.restrict S).bind (Q h))).IsRightContinuous := by
    rw [he]
    apply rightContinuous_of_forall (fun i => GinConfFiltration.fixed (N i)) _ (fun i => (hpart i).1)
    intro t A
    let E (i) := ev 0 ⁻¹' labelSlice h i
    have hd : Pairwise (Disjoint on E) := fun i j hij =>
      (labelSlice_disjoint h hij).preimage (ev 0)
    change MeasurableSet[completeAt (Measure.sum N) (past t)] A ↔
      ∀ i, MeasurableSet[completeAt (N i) (past t)] A
    rw [completeAt_sum N E (past t)
      (fun i => (history_eval ev (show (0 : ℝ≥0) ≤ t from zero_le)) (measurableSet_labelSlice h i))
      hd (fun i => good_component_timeZero ν (Q h) (measurableSet_labelSlice h i)
        (ContinuousMap.measurable_eval 0) (fun q _ => Q_normal h q))]
    exact MeasurableSpace.measurableSet_iInf
  have hw : Whole ((ν.restrict S).bind (Q h)) (Q h) ev shift
      (GinConfFiltration.fixed ((ν.restrict S).bind (Q h))) := by
    rw [he]
    exact whole_sum N (Q h) fun i => (hpart i).2
  exact ⟨rightContinuous_paste_traps ν (Q h) hS measurable_constPath
    (fun _ => Q_trap h) ev (fun _ => ContinuousMap.measurable_eval _)
    (fun q _ => Q_normal h q) (fun _ _ => rfl) hRC,
    whole_paste_traps ν (Q h) hS measurable_constPath (fun _ => Q_trap h)
      joint_ev joint_shift (fun _ _ _ => rfl) (fun _ _ _ => rfl) hw⟩

/-- Canonical Hunt on the continuous marked path space, with the fixed-law
and universal completions of its own natural filtration. -/
theorem canonicalHunt_Q (h : (mu.bind P) WNE = 1) :
    GinConfFiltration.CanonicalHunt (Q h) := by
  obtain ⟨hr, hw⟩ := universalHistory_laws
    (fun v : ProbabilityMeasure Lab => (v : Measure Lab).bind (Q h))
    (Q h) ev (fun _ => ContinuousMap.measurable_eval _) shift
    (fun v => (Q_fixed_laws h (v : Measure Lab)).1)
    (fun v => (Q_fixed_laws h (v : Measure Lab)).2)
  exact ⟨fun v => ⟨GinConfFiltration.fixed ((v : Measure Lab).bind (Q h)),
    fun _ => rfl, Q_fixed_laws h (v : Measure Lab)⟩,
    ⟨GinConfFiltration.universal (Q h), fun _ => rfl, hr, hw⟩⟩

end Stopped

end Ginibre.Dyn.MarkedLaw
