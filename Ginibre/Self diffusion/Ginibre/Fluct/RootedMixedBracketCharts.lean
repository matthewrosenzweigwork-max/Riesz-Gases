import Ginibre.Fluct.RootedMixedBracketCore

/-! Stopping finite labelled windows and testing the compact chart bracket
on the counted rooted law. -/

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace BigOperators
open Ginibre.ConfSpace (Conf)
open Ginibre.Dyn
open Ginibre.Dyn.LabelOccupation (ConfigPath equilibrium labelX labelY)
open Ginibre.Dyn.LabelChartMartingale (completedEquilibrium)
open Ginibre.Dyn.JointCovariance (JointPath)
open Ginibre.Dyn.RelativeForm (RelDom commonDer)
open Ginibre.Dirichlet.DiffusionUniqueness (past)
open Ginibre.Dirichlet.FiltrationTransportGeneric (ambient completeAt)
open GinibrePalm (palmLaw)

namespace Ginibre.Fluct.RootedMixedBracket

private theorem chartHistory_rightContinuous : LabelChartMartingale.history.IsRightContinuous := by
  let v : ProbabilityMeasure Conf := ⟨UnmarkedCore.mu, inferInstance⟩
  exact (GinConfFiltration.conf_fixed_laws v).1

private def chartRationalTime (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

private theorem chartRationalTime_dense : DenseRange chartRationalTime :=
  (show Surjective Real.toNNReal from fun t => ⟨t,by simp⟩).denseRange.comp
    Rat.denseRange_cast continuous_real_toNNReal

/-- Position of a labelled atom relative to a specified initial tag. -/
def chartRelativePosition (tag i : ℕ) (t : ℝ≥0) (w : ConfigPath) : ℂ :=
  labelX i t w - labelX tag t w

theorem chartRelativePosition_continuous (tag i : ℕ) (w : ConfigPath) :
    Continuous (fun t => chartRelativePosition tag i t w) :=
  (LabelOccupation.continuous_labelX i w).sub (LabelOccupation.continuous_labelX tag w)

theorem chartRelativePosition_adapted (tag i : ℕ) :
    Adapted LabelChartMartingale.history (chartRelativePosition tag i) :=
  fun t => (LabelOccupation.label_past_equilibrium i t).1.sub
    (LabelOccupation.label_past_equilibrium tag t).1

private theorem chart_openEntry_stopping (tag i : ℕ) {U : Set ℂ} (hU : IsOpen U) :
    IsStoppingTime LabelChartMartingale.history
      (hittingAfter (chartRelativePosition tag i) U (0 : ℝ≥0)) := by
  let : LabelChartMartingale.history.IsRightContinuous := chartHistory_rightContinuous
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  classical
  have he :
      {w | hittingAfter (chartRelativePosition tag i) U (0 : ℝ≥0) w < (t : WithTop ℝ≥0)} =
        ⋃ q : ℚ, if chartRationalTime q < t then
          {w | chartRelativePosition tag i (chartRationalTime q) w ∈ U} else ∅ := by
    ext w
    rw [mem_ofPred_eq,hittingAfter_lt_iff,mem_iUnion]
    constructor
    · rintro ⟨r,hr,hrU⟩
      let O : Set ℝ≥0 := Iio t ∩ (fun s => chartRelativePosition tag i s w) ⁻¹' U
      have hO : IsOpen O := isOpen_Iio.inter (hU.preimage (chartRelativePosition_continuous tag i w))
      obtain ⟨q,hq⟩ := chartRationalTime_dense.exists_mem_open hO ⟨r,hr.2,hrU⟩
      refine ⟨q, ?_⟩
      have hqt : chartRationalTime q < t := hq.1
      rw [ite_eq_left hqt]
      exact hq.2
    · rintro ⟨q,hq⟩
      by_cases hqt : chartRationalTime q < t
      · rw [ite_eq_left hqt] at hq
        exact ⟨_,⟨zero_le,hqt⟩,hq⟩
      · simp [hqt] at hq
  rw [he]
  apply MeasurableSet.iUnion
  intro q
  by_cases hq : chartRationalTime q < t
  · rw [ite_eq_left hq]
    exact LabelChartMartingale.history.mono hq.le _
      (chartRelativePosition_adapted tag i _ hU.measurableSet)
  · simp [hq]

/-- The horizon-capped first intrusion into the window by any omitted label. -/
def chartPrefixStop (tag N : ℕ) (U : Set ℂ) (T : ℝ≥0) (w : ConfigPath) : WithTop ℝ≥0 :=
  ⨅ i : ℕ, min (T : WithTop ℝ≥0)
    (hittingAfter (chartRelativePosition tag (N+i)) U 0 w)

theorem chartPrefixStop_stopping (tag N : ℕ) {U : Set ℂ} (hU : IsOpen U) (T : ℝ≥0) :
    IsStoppingTime LabelChartMartingale.history (chartPrefixStop tag N U T) := by
  let : LabelChartMartingale.history.IsRightContinuous := chartHistory_rightContinuous
  exact IsStoppingTime.iInf (fun i =>
    (isStoppingTime_const _ T).min (chart_openEntry_stopping tag (N+i) hU))

theorem chartPrefixStop_le_horizon (tag N : ℕ) (U : Set ℂ) (T : ℝ≥0) (w : ConfigPath) :
    chartPrefixStop tag N U T w ≤ T :=
  (iInf_le _ 0).trans (min_le_left _ _)

theorem chartPrefixStop_mono (tag : ℕ) {N M : ℕ} (hNM : N ≤ M)
    (U : Set ℂ) (T : ℝ≥0) (w : ConfigPath) :
    chartPrefixStop tag N U T w ≤ chartPrefixStop tag M U T w := by
  apply le_iInf
  intro i
  have hi : N + (M-N+i) = M+i := by omega
  simpa only [chartPrefixStop,hi] using (iInf_le
    (fun j : ℕ => min (T:WithTop ℝ≥0)
      (hittingAfter (chartRelativePosition tag (N+j)) U 0 w)) (M-N+i))

/-- An omitted label cannot visit the window strictly before the stop. -/
theorem chartPrefixStop_excludes (tag N : ℕ) (U : Set ℂ) {T t : ℝ≥0} {w : ConfigPath}
    (ht : (t : WithTop ℝ≥0) < chartPrefixStop tag N U T w)
    {i : ℕ} (hi : N ≤ i) :
    chartRelativePosition tag i t w ∉ U := by
  intro hu
  have he := (iInf_le (fun j : ℕ => min (T:WithTop ℝ≥0)
    (hittingAfter (chartRelativePosition tag (N+j)) U 0 w)) (i-N)).trans
      (min_le_right _ _)
  have hb : chartPrefixStop tag N U T w ≤ (t : WithTop ℝ≥0) := by
    have hi' : N + (i-N) = i := by omega
    rw [hi'] at he
    exact he.trans (hittingAfter_le_of_mem zero_le hu)
  exact (not_lt_of_ge hb) ht

/-- The excluded-label statement includes the positive endpoint of the
stopped interval because the larger localization window is open. -/
theorem chartPrefixStop_excludes_at_positive (tag N : ℕ) {U : Set ℂ} (hU : IsOpen U)
    {T t : ℝ≥0} {w : ConfigPath} (ht₀ : 0 < t)
    (ht : (t : WithTop ℝ≥0) ≤ chartPrefixStop tag N U T w)
    {i : ℕ} (hi : N ≤ i) : chartRelativePosition tag i t w ∉ U := by
  intro hu
  have hOpen : IsOpen ((fun s => chartRelativePosition tag i s w) ⁻¹' U) :=
    hU.preimage (chartRelativePosition_continuous tag i w)
  have hn := hOpen.mem_nhds (show t ∈ (fun s => chartRelativePosition tag i s w) ⁻¹' U from hu)
  have hs : ∃ r < t, chartRelativePosition tag i r w ∈ U := by
    obtain ⟨l,hlt,hsub⟩ := exists_Ioc_subset_of_mem_nhds hn ⟨0,ht₀⟩
    obtain ⟨r,hlr,hrt⟩ := exists_between hlt
    exact ⟨r,hrt,hsub ⟨hlr,hrt.le⟩⟩
  obtain ⟨r,hr,hrU⟩ := hs
  exact chartPrefixStop_excludes tag N U (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr) ht) hi hrU

/-- For every lawful path and relatively compact window the stopping
sequence eventually reaches each bounded horizon. -/
theorem chartPrefixStop_eventually_horizon (w : PathLift.W) (tag : ℕ)
    {U : Set ℂ} (hU : IsCompact (closure U)) (T : ℝ≥0) :
    ∀ᶠ N : ℕ in atTop, chartPrefixStop tag N U T w.val = T := by
  obtain ⟨N,hN⟩ := finite_label_prefix_on_relative_window w tag T hU
  filter_upwards [eventually_ge_atTop N] with M hM
  apply le_antisymm (chartPrefixStop_le_horizon _ _ _ _ _)
  apply le_iInf
  intro i
  refine le_min le_rfl (le_of_not_gt ?_)
  intro h
  obtain ⟨r,hr,hrU⟩ := hittingAfter_lt_iff.mp h
  have hinside : PathLift.lpath w r (M+i) - PathLift.lpath w r tag ∈ closure U := by
    apply subset_closure
    simpa only [chartRelativePosition, labelX, PathLift.extend_coe] using hrU
  exact (not_lt_of_ge (show N ≤ M+i by omega)) (hN r ⟨hr.1,hr.2.le⟩ _ hinside)


section Counted

open private rootOfLabel startWindow
  measurable_rootOfLabel startWindow_past
  measurableSet_startWindow rootOfLabel_past
  root_sum root_eq
  rootOfLabel_eval rootOfLabel_driver
  rawHistory from Ginibre.Dyn.RootedSDE

/-- Laboratory paths with the selected time-zero label retained. The
restriction uses the same unit counting window as the pinned rooted law. -/
def countedChartLaw : Measure (ℕ × ConfigPath) :=
  Measure.sum (fun i : ℕ => (equilibrium.restrict (startWindow i)).map (Prod.mk i))

/-- Forget the initial label through the pinned physical re-rooting map. -/
def countedChartPath (p : ℕ × ConfigPath) : JointPath :=
  rootOfLabel p.1 p.2

theorem measurable_countedChartPath : Measurable countedChartPath :=
  measurable_from_prod_countable_right fun i => measurable_rootOfLabel i

theorem countedChartPath_preserving : MeasurePreserving countedChartPath countedChartLaw root := by
  refine ⟨measurable_countedChartPath,?_⟩
  have hr : RootedSDE.root = root := root_eq
  rw [countedChartLaw, Measure.map_sum measurable_countedChartPath.aemeasurable, ← hr,
    root_sum]
  congr 1
  funext i
  have h : Measurable (Prod.mk i : ConfigPath → ℕ × ConfigPath) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_map measurable_countedChartPath h]
  rfl

theorem countedChartLaw_ae_lawful : ∀ᵐ p ∂countedChartLaw, p.2 ∈ AtomBranches.WNE := by
  unfold countedChartLaw
  apply Measure.ae_sum_iff.mpr
  intro i
  have hm : Measurable (Prod.mk i : ConfigPath → ℕ × ConfigPath) :=
    measurable_const.prodMk measurable_id
  exact (ae_map_iff hm.aemeasurable
    (measurable_snd NonCollision.measurableSet_WNE)).mpr (ae_restrict_of_ae NonCollision.ae_WNE)

theorem countedChartPath_physicalEval :
    ∀ᵐ p ∂countedChartLaw, ∀ t,
      countedChartPath p t = (labelX p.1 t p.2 - labelX p.1 0 p.2, labelY p.1 t p.2) ∧
      RootedSDE.BRoot t (countedChartPath p) = RootedSDE.BLabel p.1 t p.2 :=
  countedChartLaw_ae_lawful.mono fun p hp t =>
    ⟨rootOfLabel_eval p.1 ⟨p.2,hp⟩ t,
      rootOfLabel_driver p.1 ⟨p.2,hp⟩ t⟩

/-- A rooted past test pulls back on each selected laboratory row to a
completed laboratory past test. -/
theorem countedChart_rawPast_pullback (i : ℕ) (s : ℝ≥0) {A : Set JointPath}
    (hA : MeasurableSet[past s] A) :
    MeasurableSet[LabelChartMartingale.history s]
      ((fun w => countedChartPath (i,w)) ⁻¹' A ∩ startWindow i) :=
  (rootOfLabel_past i s hA).inter
    ⟨startWindow i, startWindow_past i, Filter.EventuallyEq.rfl⟩

/-- Counted integration of a rooted observable over a raw past event. The
signed integrals are absolutely summable under the given integrability. -/
theorem countedChart_setIntegral_hasSum (s : ℝ≥0) {A : Set JointPath}
    (hA : MeasurableSet[past s] A) {f : JointPath → ℝ} (hf : Measurable f)
    (hfi : Integrable f root) :
    HasSum (fun i : ℕ => ∫ w in (fun w => countedChartPath (i,w)) ⁻¹' A ∩ startWindow i,
      f (countedChartPath (i,w)) ∂equilibrium) (∫ w in A, f w ∂root) := by
  have hA' : MeasurableSet A := (rawHistory (Z := TaggedCore.Lab)).le s A hA
  let E (i : ℕ) := rootOfLabel i ⁻¹' A ∩ startWindow i
  have hS : root.restrict A =
      Measure.sum (fun i => (equilibrium.restrict (E i)).map (rootOfLabel i)) := by
    have hr : RootedSDE.root = root := root_eq
    rw [← hr, root_sum, Measure.restrict_sum _ hA']
    congr 1
    funext i
    rw [Measure.restrict_map (measurable_rootOfLabel i) hA',
      Measure.restrict_restrict (measurable_rootOfLabel i hA')]
  rw [hS]
  have hi : Integrable f (Measure.sum (fun i => (equilibrium.restrict (E i)).map (rootOfLabel i))) :=
    hS ▸ hfi.integrableOn
  refine (hasSum_integral_measure hi).congr_fun ?_
  intro i
  exact (integral_map (measurable_rootOfLabel i).aemeasurable hf.aestronglyMeasurable).symm

/-- The local stops exhaust under the counted law on the actual initial
tag, and hence can be removed when the stopped terms have an integrable
majorant pulled back from the rooted path. -/
theorem countedChart_removePrefixStops {U : Set ℂ} (hU : IsCompact (closure U))
    (T : ℝ≥0) {F : ℕ → (ℕ × ConfigPath) → ℝ} {f g : JointPath → ℝ}
    (hf : Measurable f) (hgi : Integrable g root)
    (hF : ∀ N, AEStronglyMeasurable (F N) countedChartLaw)
    (hb : ∀ N, ∀ᵐ p ∂countedChartLaw, ‖F N p‖ ≤ g (countedChartPath p))
    (he : ∀ N, ∀ᵐ p ∂countedChartLaw, chartPrefixStop p.1 N U T p.2 = T →
      F N p = f (countedChartPath p)) :
    Tendsto (fun N => ∫ p, F N p ∂countedChartLaw) atTop (𝓝 (∫ w, f w ∂root)) := by
  have hgc := countedChartPath_preserving.integrable_comp_of_integrable hgi
  have hEq := ae_all_iff.mpr he
  have hLim : ∀ᵐ p ∂countedChartLaw, Tendsto (fun N => F N p) atTop (𝓝 (f (countedChartPath p))) := by
    filter_upwards [countedChartLaw_ae_lawful, hEq] with p hp heq
    apply tendsto_const_nhds.congr'
    filter_upwards [chartPrefixStop_eventually_horizon ⟨p.2,hp⟩ p.1 hU T] with N hN
    exact (heq N hN).symm
  have h := tendsto_integral_of_dominated_convergence _ hF hgc hb hLim
  have hmap := integral_map (μ := countedChartLaw) countedChartPath_preserving.measurable.aemeasurable
    (f := f) hf.aestronglyMeasurable
  rw [countedChartPath_preserving.map_eq] at hmap
  convert h using 1
  exact congrArg nhds hmap

end Counted


section Factorial

open Ginibre.ConfSpace.Campbell (Occ mult mult_cast tuple eraseAt eraseAt_add)
open Ginibre.ConfSpace.Labeling (labelAt labelAt_injective)
open GinibrePalm (shift shift_toMeasure)

/-- Indices of all labels other than the carried time-zero tag. -/
abbrev ChartResidualLabels (tag : ℕ) := {i : ℕ // i ≠ tag}

private theorem labelX_injective_on_lawful (w : PathLift.W) (t : ℝ≥0) :
    Injective (fun j : ℕ => labelX j t w.val) := by
  intro i j hij
  have hi := AtomBranches.continue_swap.mp (PathLift.lpath_carried w i t)
  have hj := AtomBranches.continue_swap.mp (PathLift.lpath_carried w j t)
  have he : PathLift.lpath w t i = PathLift.lpath w t j := by
    simpa only [labelX,PathLift.extend_coe] using hij
  rw [he] at hi
  exact labelAt_injective (w.property.1 0) (Option.some.inj (hi.symm.trans hj))

/-- The rooted residual measure is the measured sum of the remaining
labels, with each coordinate translated by the position of the carried tag. -/
theorem chartResidualMeasure (w : PathLift.W) (tag : ℕ) (t : ℝ≥0) :
    (labelY tag t w.val).toMeasure =
      Measure.sum (fun i : ChartResidualLabels tag => Measure.dirac
        (chartRelativePosition tag i t w.val)) := by
  let x := labelX tag t w.val
  let F (i : ℕ) : Measure ℂ := Measure.dirac (labelX i t w.val)
  let K : Set ℕ := {tag}
  have hfull : Measure.sum F = (w.val t).toMeasure := by
    simpa only [F,labelX,PathLift.extend_coe] using PathLift.lpath_unlabel w t
  have hx : 1 ≤ (w.val t).toMeasure {x} := by
    rw [← hfull]
    exact le_trans (by simp [F,x]) (Measure.le_sum F tag _)
  have htag : Measure.sum (fun j : K => F j.val) = Measure.dirac x := by
    ext A hA
    rw [Measure.sum_apply _ hA, tsum_eq_single (⟨tag,rfl⟩ : K)]
    intro j hj
    exact (hj (Subtype.ext j.2)).elim
  have hEr : (eraseAt (w.val t) x).toMeasure = Measure.sum (fun i : ChartResidualLabels tag => F i.val) := by
    have hsplit := Measure.sum_add_sum_compl K F
    rw [htag,hfull,eraseAt_add _ _ hx, add_comm (Measure.dirac x)] at hsplit
    exact ((Measure.dirac x).add_left_inj _ _).mp hsplit.symm
  change (shift (-x) (eraseAt (w.val t) x)).toMeasure = _
  rw [shift_toMeasure,hEr,Measure.map_sum (measurable_add_const (-x)).aemeasurable]
  congr 1
  funext i
  unfold F
  have hm : Measurable (fun y : ℂ => y + -x) := measurable_add_const (-x)
  rw [Measure.map_dirac' hm]
  simp only [chartRelativePosition, x, sub_eq_add_neg]

private theorem chartRelativePosition_injective_on_lawful (w : PathLift.W) (tag : ℕ) (t : ℝ≥0) :
    Injective (fun i : ChartResidualLabels tag => chartRelativePosition tag i t w.val) := by
  intro i j hij
  apply Subtype.ext
  apply labelX_injective_on_lawful w t
  exact sub_left_inj.mp hij

private theorem chartResidual_count_label (w : PathLift.W) (tag : ℕ) (t : ℝ≥0)
    (i : ChartResidualLabels tag) :
    (labelY tag t w.val).toMeasure {chartRelativePosition tag i t w.val} = 1 := by
  rw [chartResidualMeasure,Measure.sum_apply _ (measurableSet_singleton _),tsum_eq_single i]
  · simp
  · intro j hj
    have hnot : chartRelativePosition tag j t w.val ∉
        {chartRelativePosition tag i t w.val} := fun h =>
      hj (chartRelativePosition_injective_on_lawful w tag t (mem_singleton_iff.mp h))
    rw [Measure.dirac_apply' _ (measurableSet_singleton _), indicator_of_notMem hnot]

private theorem chartResidual_present (w : PathLift.W) (tag : ℕ) (t : ℝ≥0)
    (z : ℂ) (hz : 0 < (labelY tag t w.val).toMeasure {z}) :
    ∃ i : ChartResidualLabels tag, chartRelativePosition tag i t w.val = z := by
  classical
  by_contra h
  rw [chartResidualMeasure,Measure.sum_apply _ (measurableSet_singleton _)] at hz
  have he : (fun i : ChartResidualLabels tag => (Measure.dirac
      (chartRelativePosition tag i t w.val)) {z}) = 0 := by
    funext i
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [show chartRelativePosition tag i t w.val ≠ z from fun he => h ⟨i,he⟩]
  rw [he] at hz
  change 0 < ∑' _ : ChartResidualLabels tag, (0:ℝ≥0∞) at hz
  rw [tsum_zero] at hz
  exact lt_irrefl _ hz

/-- On a lawful path, occurrences of the tagged relative environment
correspond bijectively to all labels except the tag, with the same positions. -/
def chartResidualEquiv (w : PathLift.W) (tag : ℕ) (t : ℝ≥0) :
    ChartResidualLabels tag ≃ Occ (labelY tag t w.val) := by
  let F (i : ChartResidualLabels tag) :=
    chartRelativePosition tag i t w.val
  have hm (i : ChartResidualLabels tag) : mult (labelY tag t w.val) (F i) = 1 := by
    have he : (mult (labelY tag t w.val) (F i) : ℝ≥0∞) = 1 :=
      (mult_cast _ _).trans (chartResidual_count_label w tag t i)
    exact_mod_cast he
  let f (i : ChartResidualLabels tag) : Occ (labelY tag t w.val) :=
    ⟨F i,⟨0,by rw [hm]; exact zero_lt_one⟩⟩
  apply Equiv.ofBijective f
  refine ⟨fun i j hij => chartRelativePosition_injective_on_lawful w tag t (congrArg Sigma.fst hij),?_⟩
  intro p
  have hz : 0 < (labelY tag t w.val).toMeasure {p.1} := by
    rw [← mult_cast]
    exact_mod_cast (Nat.zero_lt_of_lt p.2.isLt)
  obtain ⟨i,hi⟩ := chartResidual_present w tag t p.1 hz
  refine ⟨i,?_⟩
  rcases p with ⟨z,j⟩
  change F i = z at hi
  subst z
  have ht : (f i).1 = F i := rfl
  refine Sigma.ext ht ?_
  apply heq_of_eq
  apply Fin.ext
  have hj : j.val < 1 := (hm i) ▸ j.isLt
  exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)).symm

theorem chartResidualEquiv_position (w : PathLift.W) (tag : ℕ) (t : ℝ≥0)
    (i : ChartResidualLabels tag) :
    (chartResidualEquiv w tag t i).1 = chartRelativePosition tag i t w.val := rfl


/-- Indices of the residual occurrences in a fixed finite prefix. -/
abbrev ChartPrefixLabels (tag N : ℕ) := {i : Fin N // i.val ≠ tag}

private def prefixLabelEmbedding (tag N : ℕ) :
    ChartPrefixLabels tag N ↪ ChartResidualLabels tag :=
  ⟨fun i => ⟨i.1.val,i.2⟩, fun _ _ he => Subtype.ext (Fin.ext (congrArg Subtype.val he))⟩

private def prefixTupleEmbedding (tag N k : ℕ) :
    (Fin k ↪ ChartPrefixLabels tag N) ↪ (Fin k ↪ ChartResidualLabels tag) :=
  ⟨fun b => b.trans (prefixLabelEmbedding tag N), by
    intro b c h
    apply Function.Embedding.ext
    intro j
    exact (prefixLabelEmbedding tag N).injective (congrArg (fun g => g j) h)⟩

private theorem mem_range_prefixTuple {tag N k : ℕ}
    {b : Fin k ↪ ChartResidualLabels tag} (hb : ∀ j, (b j).val < N) :
    b ∈ range (prefixTupleEmbedding tag N k) := by
  let a : Fin k ↪ ChartPrefixLabels tag N :=
    ⟨fun j => ⟨⟨(b j).val,hb j⟩,(b j).2⟩,by
      intro i j hij
      apply b.injective
      exact Subtype.ext (congrArg (fun x : ChartPrefixLabels tag N => x.1.val) hij)⟩
  exact ⟨a,Function.Embedding.ext fun j => rfl⟩

private theorem tsum_prefix_image {α β : Type*} [Fintype α]
    (e : α ↪ β) (g : β → ℝ) (hzero : ∀ b ∉ range e, g b = 0) :
    (∑' b, g b) = ∑ a, g (e a) := by
  calc
    _ = ∑' b : range e, g b := by
      rw [tsum_subtype]
      apply tsum_congr
      intro b
      by_cases h : b ∈ range e
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, hzero b h]
    _ = ∑' a, g (e a) := ((Equiv.ofInjective e e.injective).tsum_eq _).symm
    _ = _ := tsum_fintype _

/-- The actual smooth function on finite laboratory coordinates obtained
from a compact factorial test, with an explicit tag coordinate. -/
def finiteFactorialChart {k : ℕ} (f : (Fin k → ℂ) → ℝ) (tag N : ℕ)
    (p : ℂ × (Fin N → ℂ)) : ℝ := by
  classical
  exact ∑ b : Fin k ↪ ChartPrefixLabels tag N, f (fun j => p.2 (b j).1 - p.1)

theorem finiteFactorialChart_smooth {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ (⊤ : WithTop ℕ∞) f) (tag N : ℕ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (finiteFactorialChart f tag N) := by
  classical
  unfold finiteFactorialChart
  apply ContDiff.sum
  intro b _
  apply hf.comp
  apply contDiff_pi.mpr
  intro j
  exact ((contDiff_apply ℝ ℂ (b j).1).comp contDiff_snd).sub contDiff_fst

/-- The finite chart evaluates the exact factorial statistic whenever omitted
labels miss the window that contains every nonzero tuple of the kernel. -/
theorem finiteFactorialChart_eq_onWindow {k : ℕ} (f : (Fin k → ℂ) → ℝ)
    (w : PathLift.W) (tag N : ℕ) (t : ℝ≥0) {U : Set ℂ}
    (hf : ∀ (z : Fin k → ℂ) (j : Fin k), z j ∉ U → f z = 0)
    (hMiss : ∀ i ≥ N, chartRelativePosition tag i t w.val ∉ U) :
    finiteFactorialChart f tag N (labelX tag t w.val, fun i => labelX i t w.val) =
      Palm.compactFactorialStatistic f (labelY tag t w.val) := by
  classical
  let e := chartResidualEquiv w tag t
  let ee : (Fin k ↪ ChartResidualLabels tag) ≃ (Fin k ↪ Occ (labelY tag t w.val)) :=
    Equiv.embeddingCongr (Equiv.refl (Fin k)) e
  let g (b : Fin k ↪ ChartResidualLabels tag) := f (fun j => chartRelativePosition tag (b j) t w.val)
  have htest (b : Fin k ↪ ChartResidualLabels tag) :
      tuple (labelY tag t w.val) (ee b) =
        fun j => chartRelativePosition tag (b j) t w.val := by
    funext j
    exact chartResidualEquiv_position w tag t (b j)
  have hzero (b : Fin k ↪ ChartResidualLabels tag) (hb : b ∉ range (prefixTupleEmbedding tag N k)) :
      g b = 0 := by
    obtain ⟨j,hj⟩ := not_forall.mp (fun h => hb (mem_range_prefixTuple h))
    exact hf _ j (hMiss _ (le_of_not_gt hj))
  calc
    _ = ∑ a, g (prefixTupleEmbedding tag N k a) := rfl
    _ = ∑' b, g b := (tsum_prefix_image _ _ hzero).symm
    _ = ∑' b, f (tuple (labelY tag t w.val) (ee b)) :=
      tsum_congr (fun b => congrArg f (htest b).symm)
    _ = _ := ee.tsum_eq (fun b => f (tuple (labelY tag t w.val) b))

/-- A positive stopped interval uses the same compact factorial observable
through its endpoint. -/
theorem finiteFactorialChart_eq_beforeStop {k : ℕ} (f : (Fin k → ℂ) → ℝ)
    (w : PathLift.W) (tag N : ℕ) {T t : ℝ≥0} {U : Set ℂ} (hU : IsOpen U)
    (hf : ∀ (z : Fin k → ℂ) (j : Fin k), z j ∉ U → f z = 0)
    (ht₀ : 0 < t) (ht : (t : WithTop ℝ≥0) ≤ chartPrefixStop tag N U T w.val) :
    finiteFactorialChart f tag N (labelX tag t w.val, fun i => labelX i t w.val) =
      Palm.compactFactorialStatistic f (labelY tag t w.val) :=
  finiteFactorialChart_eq_onWindow f w tag N t hf fun _i hi =>
    chartPrefixStop_excludes_at_positive tag N hU ht₀ ht hi


private def chartReadTuple {k tag N : ℕ} (b : Fin k ↪ ChartPrefixLabels tag N) :
    (ℂ × (Fin N → ℂ)) →L[ℝ] (Fin k → ℂ) :=
  ContinuousLinearMap.pi fun j =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) (b j).1).comp
      (ContinuousLinearMap.snd ℝ ℂ (Fin N → ℂ))) -
      ContinuousLinearMap.fst ℝ ℂ (Fin N → ℂ)

/-- Differential on the actual finite factorial chart. The tag displacement
is subtracted in every relative argument of the tuple kernel. -/
theorem finiteFactorialChart_derivative {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : Differentiable ℝ f) (tag N : ℕ)
    (p h : ℂ × (Fin N → ℂ)) :
    fderiv ℝ (finiteFactorialChart f tag N) p h =
      ∑ b : Fin k ↪ ChartPrefixLabels tag N,
        fderiv ℝ f (fun j => p.2 (b j).1-p.1) (fun j => h.2 (b j).1-h.1) := by
  classical
  have hh (b : Fin k ↪ ChartPrefixLabels tag N) :
      HasFDerivAt (fun x => f (chartReadTuple b x))
        ((fderiv ℝ f (chartReadTuple b p)).comp (chartReadTuple b)) p :=
    ((hf (chartReadTuple b p)).hasFDerivAt).comp p (chartReadTuple b).hasFDerivAt
  have hD : HasFDerivAt (finiteFactorialChart f tag N)
      (∑ b : Fin k ↪ ChartPrefixLabels tag N,
        (fderiv ℝ f (chartReadTuple b p)).comp (chartReadTuple b)) p :=
    HasFDerivAt.fun_sum (u := Finset.univ) (fun b _ => hh b)
  rw [hD.fderiv, sum_apply]
  rfl

theorem finiteFactorialChart_tagDerivative {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : Differentiable ℝ f) (tag N : ℕ) (p : ℂ × (Fin N → ℂ)) (a : ℂ) :
    fderiv ℝ (finiteFactorialChart f tag N) p (a,0) =
      - ∑ b : Fin k ↪ ChartPrefixLabels tag N,
        fderiv ℝ f (fun j => p.2 (b j).1-p.1) (fun _ => a) := by
  classical
  rw [finiteFactorialChart_derivative hf, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  change fderiv ℝ f _ (fun _ => 0-a) = _
  simpa only [zero_sub,Pi.neg_def] using
    map_neg (fderiv ℝ f (fun j => p.2 (b j).1-p.1)) (fun _ => a)

end Factorial


section BrownianCoordinates

open Ginibre.Dirichlet.CharacteristicBrownian (array coord coord_sub gaussianProduct)

open private gaussian_second from Ginibre.Dyn.RootedSDE

private theorem gaussianProduct_eval_mean {J : Type*} [Fintype J] (r : ℝ≥0) (j : J) :
    ∫ x : J → ℝ, x j ∂gaussianProduct r = 0 := by
  have hp := measurePreserving_eval (fun _ : J => gaussianReal 0 r) j
  have h := integral_map (μ := gaussianProduct (ι := J) r) hp.measurable.aemeasurable
    (f := id) measurable_id.aestronglyMeasurable
  unfold gaussianProduct at h
  rw [hp.map_eq] at h
  exact h.symm.trans integral_id_gaussianReal

private theorem gaussianProduct_eval_cross {J : Type*} [Fintype J] [DecidableEq J]
    (r : ℝ≥0) (i j : J) :
    (∫ x : J → ℝ, x i * x j ∂gaussianProduct r) = if i = j then (r:ℝ) else 0 := by
  by_cases h : i = j
  · subst j
    have hp := measurePreserving_eval (fun _ : J => gaussianReal 0 r) i
    have h' := integral_map (μ := gaussianProduct (ι := J) r) hp.measurable.aemeasurable
      (f := fun x : ℝ => x^2) (show Measurable (fun x : ℝ => x^2) by fun_prop).aestronglyMeasurable
    unfold gaussianProduct at h'
    rw [hp.map_eq, gaussian_second] at h'
    rw [ite_eq_left rfl]
    unfold gaussianProduct
    simpa only [pow_two, Function.eval] using h'.symm
  · rw [ite_eq_right h]
    have hi : iIndepFun (fun (k : J) (x : J → ℝ) => x k) (gaussianProduct r) :=
      iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    have hi' := (hi.indepFun h).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable
    simpa only [gaussianProduct_eval_mean, mul_zero] using hi'

private theorem labIncrement_test (L : Finset ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set ConfigPath} (hA : MeasurableSet[LabelChartMartingale.history s] A)
    (f : ((L × Fin 2) → ℝ) → ℝ) (hf : Measurable f) :
    (∫ w in A, f (array RootedSDE.BLabel L t w - array RootedSDE.BLabel L s w) ∂completedEquilibrium) =
      completedEquilibrium.real A * ∫ x, f x ∂gaussianProduct (t-s) := by
  let : MeasurableSpace ConfigPath := ambient equilibrium
  let B := LabelChartMartingaleGlobal.labelDriver_brownianFamily
  let G (w : ConfigPath) (j : L × Fin 2) :=
    coord j.2 (RootedSDE.BLabel j.1 t w - RootedSDE.BLabel j.1 s w)
  have hGa : (completedEquilibrium.restrict A).map G =
      completedEquilibrium A • gaussianProduct (t-s) := B.2.2 L s t hst A hA
  have hGm : Measurable G := measurable_pi_iff.mpr fun j =>
    (Ginibre.Dirichlet.CharacteristicBrownian.measurable_coord j.2).comp
      (((B.1 j.1 t).mono (LabelChartMartingale.history.le t) le_rfl).sub
        ((B.1 j.1 s).mono (LabelChartMartingale.history.le s) le_rfl))
  have hG (w : ConfigPath) : G w = array RootedSDE.BLabel L t w - array RootedSDE.BLabel L s w := by
    funext j
    exact coord_sub j.2 _ _
  simp_rw [← hG]
  rw [← integral_map hGm.aemeasurable hf.aestronglyMeasurable, hGa,
    integral_smul_measure, smul_eq_mul, measureReal_def]

/-- Centered finite-label increments tested against the completed
laboratory past. -/
theorem chartBrownian_coordinate_mean (L : Finset ℕ) (j : L × Fin 2)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set ConfigPath}
    (hA : MeasurableSet[LabelChartMartingale.history s] A) :
    (∫ w in A, array RootedSDE.BLabel L t w j - array RootedSDE.BLabel L s w j
      ∂completedEquilibrium) = 0 := by
  have h := labIncrement_test L hst hA (fun x => x j) (measurable_pi_apply j)
  rw [gaussianProduct_eval_mean, mul_zero] at h
  exact h

/-- Exact conditional quadratic products of the actual labelled Brownian
array, including the zero covariance between different labels. -/
theorem chartBrownian_coordinate_cross (L : Finset ℕ) (i j : L × Fin 2)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set ConfigPath}
    (hA : MeasurableSet[LabelChartMartingale.history s] A) :
    (∫ w in A, (array RootedSDE.BLabel L t w i - array RootedSDE.BLabel L s w i) *
      (array RootedSDE.BLabel L t w j - array RootedSDE.BLabel L s w j) ∂completedEquilibrium) =
      completedEquilibrium.real A * (if i = j then (t:ℝ)-(s:ℝ) else 0) := by
  have h := labIncrement_test L hst hA (fun x => x i*x j)
    ((measurable_pi_apply i).mul (measurable_pi_apply j))
  rw [gaussianProduct_eval_cross, NNReal.coe_sub hst] at h
  exact h

end BrownianCoordinates


section ExactOpenTests

open Ginibre.Fluct.RelativeDynkin (EnvMartsQCWithResidual ginInf_envMartsQCWithResidual ZeroEnergyResidual)

/-- Canonical pinned Dynkin family for reducing compact-chart calculations
to scalar tests. The chosen family already satisfies the frozen residual. -/
def chartDynkin : RelDom → RealProcess := ginInf_envMartsQCWithResidual.choose

theorem chartDynkin_env : EnvMartsQC chartDynkin :=
  ginInf_envMartsQCWithResidual.choose_spec.1

theorem chartDynkin_residual (j : RelDom) :
    ∃ (f : Conf → ℝ) (v : JointPath → C(ℝ≥0, ℝ)),
      QCPath j f v ∧ ZeroEnergyResidual v (chartDynkin j) :=
  ginInf_envMartsQCWithResidual.choose_spec.2 j

/-- The compact chart calculation expressed solely as signed scalar
integrals on raw past events for the pinned Dynkin family. -/
def CompactChartRawTests : Prop :=
  ∀ (s t : ℝ≥0), s ≤ t → ∀ A : Set JointPath, MeasurableSet[past s] A →
    (∀ u v : RelDom, u ∈ Palm.compactFactorialVectors → v ∈ Palm.compactFactorialVectors →
      (∫ w in A, compensatedIncrement (chartDynkin u) (chartDynkin v) (slotPair 0 0 u v) s t w
        ∂rootCompleted) = 0) ∧
    ∀ (a : ℂ) (u : RelDom), u ∈ Palm.compactFactorialVectors →
      (∫ w in A, compensatedIncrement (bProj a) (chartDynkin u)
        (fun η => -inner ℝ a (commonDer u η)) s t w ∂rootCompleted) = 0

private theorem productCompensator_of_raw_tests {M N : RealProcess} {g : Conf → ℝ}
    (hM : SquareMartingale M) (hN : SquareMartingale N)
    (hg : Measurable g) (hgi : Integrable g palmLaw)
    (h : ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set JointPath, MeasurableSet[past s] A →
      (∫ w in A, compensatedIncrement M N g s t w ∂rootCompleted) = 0) :
    ProductCompensator M N g := by
  apply (productCompensator_iff_increment hM hN hg hgi).mpr
  intro s t hst A hA
  obtain ⟨C,hC,hAC⟩ := hA
  let : MeasurableSpace JointPath := ambient root
  have hz : (∫ w in A, compensatedIncrement M N g s t w ∂rootCompleted) = 0 :=
    (setIntegral_congr_set (show A =ᵐ[rootCompleted] C from hAC)).trans (h s t hst C hC)
  have hprod : IntegrableOn (fun w => (M t w-M s w)*(N t w-N s w)) A rootCompleted :=
    (((hM.2.1 t).sub (hM.2.1 s)).integrable_mul ((hN.2.1 t).sub (hN.2.1 s))).integrableOn
  have hocc : IntegrableOn (fun w => timeDensity g t w - timeDensity g s w) A rootCompleted :=
    ((timeDensity_integrable hg hgi t).sub (timeDensity_integrable hg hgi s)).integrableOn
  unfold compensatedIncrement at hz
  rw [integral_sub hprod hocc] at hz
  exact sub_eq_zero.mp hz

/-- This reduction keeps the exact compact chart contract. It uses the closed
canonical martingales and extends raw event tests to the actual completion. -/
theorem compactChart_iff_rawTests : CompactChartCompensators ↔ CompactChartRawTests := by
  constructor
  · intro h
    obtain ⟨m,hm,hE,hB⟩ := compactCore_iff_chartCompensators.mpr h
    have he (u : RelDom) (t : ℝ≥0) : m u t =ᵐ[root] chartDynkin u t :=
      (envMartsQC_indistinguishable hm chartDynkin_env u).mono fun w hw => hw t
    intro s t hst A hA
    have hA' : MeasurableSet[pairPast s] A := le_eventuallyMeasurableSpace A hA
    constructor
    · intro u v hu hv
      exact compensatedIncrement_centered (chartDynkin_env.1 u) (chartDynkin_env.1 v)
        (productCompensator_congr_process (chartDynkin_env.1 u) (chartDynkin_env.1 v)
          (he u) (he v) (hE u v hu hv)) hst hA'
    · intro a u hu
      exact compensatedIncrement_centered (bProj_squareMartingale a) (chartDynkin_env.1 u)
        (productCompensator_congr_process (bProj_squareMartingale a) (chartDynkin_env.1 u)
          (fun _ => EventuallyEq.rfl) (he u) (hB a u hu)) hst hA'
  · intro h
    refine ⟨chartDynkin,fun u _ => ⟨chartDynkin_env.1 u,chartDynkin_residual u⟩,?_,?_⟩
    · intro u v hu hv
      exact productCompensator_of_raw_tests (chartDynkin_env.1 u) (chartDynkin_env.1 v)
        (slotPair_measurable 0 0 u v) (slotPair_integrable 0 0 u v)
        (fun s t hst A hA => (h s t hst A hA).1 u v hu hv)
    · intro a u hu
      have hf : Measurable (fun η => -inner ℝ a (commonDer u η)) :=
        (measurable_const.inner (𝕜 := ℝ) (Lp.stronglyMeasurable (commonDer u)).measurable).neg
      have hi : Integrable (fun η => -inner ℝ a (commonDer u η)) palmLaw := by
        refine (((Lp.memLp (commonDer u)).integrable one_le_two).norm.const_mul ‖a‖).mono'
          hf.aestronglyMeasurable (Eventually.of_forall fun η => ?_)
        rw [norm_neg]
        exact norm_inner_le_norm _ _
      exact productCompensator_of_raw_tests (bProj_squareMartingale a) (chartDynkin_env.1 u)
        hf hi (fun s t hst A hA => (h s t hst A hA).2 a u hu)

/-- Exactly the raw chart product tests plus the independent P7 corrector. -/
def H1RawChartRemaining : Prop := CompactChartRawTests ∧ P7

theorem h1CoreRemaining_iff_rawChart : H1CoreRemaining ↔ H1RawChartRemaining :=
  and_congr (compactCore_iff_chartCompensators.trans compactChart_iff_rawTests) Iff.rfl

/-- The literal mixed bracket is equivalent to the raw compact chart tests. -/
theorem mixedBracket_iff_rawTests : MixedBracket ↔ CompactChartRawTests :=
  mixedBracket_iff_compactCore.trans
    (compactCore_iff_chartCompensators.trans compactChart_iff_rawTests)

/-- Reduction only: the frozen H1 follows from the open raw chart tests
together with P7. This is NOT the final endpoint (which must assume only P7);
`CompactChartRawTests` remains an open named Prop. -/
theorem h1_of_rawChartRemaining (h : H1RawChartRemaining) : H1 :=
  h1_of_remaining (h1Remaining_iff_core.mpr (h1CoreRemaining_iff_rawChart.mpr h))

end ExactOpenTests


section SegmentProductRule

open Ginibre.Fluct.RelativeDynkin (history)
open private quadraticSum meshIncrement quadraticSum_small_event quadraticSum_integrable
  from Ginibre.Fluct.RootedMixedBracketCore

private instance segmentCompletedProbability :
    @IsProbabilityMeasure JointPath (ambient root) rootCompleted where
  measure_univ := by
    change root univ = 1
    exact measure_univ

/-- Uniform dyadic subdivision of a deterministic segment `[s,t]`. -/
def segmentTime (s t : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  s + (t - s) * (k : ℝ≥0) / (2 ^ n : ℕ)

theorem segmentTime_mono (s t : ℝ≥0) (n : ℕ) : Monotone (segmentTime s t n) := by
  intro i j hij
  unfold segmentTime
  gcongr

theorem segmentTime_zero (s t : ℝ≥0) (n : ℕ) : segmentTime s t n 0 = s := by
  simp [segmentTime]

theorem segmentTime_end {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) : segmentTime s t n (2^n) = t := by
  unfold segmentTime
  rw [mul_div_cancel_right₀ _ (by positivity), add_tsub_cancel_of_le hst]

/-- Discrete covariation of two processes along the dyadic subdivision of `[s,t]`. -/
def segmentCovariation (M N : RealProcess) (s t : ℝ≥0) (n : ℕ) (w : JointPath) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n),
    (M (segmentTime s t n (k+1)) w - M (segmentTime s t n k) w) *
    (N (segmentTime s t n (k+1)) w - N (segmentTime s t n k) w)

/-- Discrete product rule tested on the initial past: the Riemann-sum terms
`X_{t_k} ΔY + Y_{t_k} ΔX` are orthogonal to every initial event, so only the
cross term survives. -/
theorem setIntegral_product_eq_covariation {M N : RealProcess}
    (hM : SquareMartingale M) (hN : SquareMartingale N)
    {q : ℕ → ℝ≥0} (hq : Monotone q) (n : ℕ) {C : Set JointPath}
    (hC : MeasurableSet[pairPast (q 0)] C) :
    (∫ w in C, (M (q n) w - M (q 0) w) * (N (q n) w - N (q 0) w) ∂rootCompleted) =
      ∫ w in C, ∑ k ∈ Finset.range n,
        (M (q (k+1)) w - M (q k) w) * (N (q (k+1)) w - N (q k) w) ∂rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  have hCm : MeasurableSet C := history.le _ C hC
  have hML (t : ℝ≥0) := hM.2.1 t
  have hNL (t : ℝ≥0) := hN.2.1 t
  induction n with
  | zero => simp
  | succ n ih =>
    have hCn : MeasurableSet[pairPast (q n)] C := history.mono (hq (Nat.zero_le n)) C hC
    -- the two Riemann terms are orthogonal to the event
    have horth {P Q : RealProcess} (hP : SquareMartingale P) (hQ : SquareMartingale Q) :
        (∫ w in C, (P (q n) w - P (q 0) w) * (Q (q (n+1)) w - Q (q n) w) ∂rootCompleted) = 0 := by
      have hf : Measurable[pairPast (q n)]
          (C.indicator (fun w => P (q n) w - P (q 0) w)) :=
        ((hP.1.1 _).1.sub ((hP.1.1 _).1.mono (history.mono (hq (Nat.zero_le n))) le_rfl)).indicator hCn
      have hfL : MemLp (C.indicator (fun w => P (q n) w - P (q 0) w)) 2 rootCompleted :=
        ((hP.2.1 _).sub (hP.2.1 _)).indicator hCm
      have h := past_mul_centered hf hfL ((hQ.2.1 (q (n+1))).sub (hQ.2.1 (q n)))
        (fun D hD => by
          change (∫ w in D, Q (q (n+1)) w - Q (q n) w ∂rootCompleted) = 0
          rw [integral_sub (hQ.1.1 _).2.integrableOn (hQ.1.1 _).2.integrableOn,
            hQ.1.2 _ _ (hq (Nat.le_succ n)) D hD, sub_self])
      rw [← h, ← integral_indicator hCm]
      congr 1
      funext w
      by_cases hw : w ∈ C <;> simp [hw]
    have hA : Integrable (fun w => (M (q n) w - M (q 0) w) * (N (q (n+1)) w - N (q n) w))
        rootCompleted := ((hML _).sub (hML _)).integrable_mul ((hNL _).sub (hNL _))
    have hB : Integrable (fun w => (N (q n) w - N (q 0) w) * (M (q (n+1)) w - M (q n) w))
        rootCompleted := ((hNL _).sub (hNL _)).integrable_mul ((hML _).sub (hML _))
    have hP : Integrable (fun w => (M (q n) w - M (q 0) w) * (N (q n) w - N (q 0) w))
        rootCompleted := ((hML _).sub (hML _)).integrable_mul ((hNL _).sub (hNL _))
    have hD : Integrable (fun w => (M (q (n+1)) w - M (q n) w) * (N (q (n+1)) w - N (q n) w))
        rootCompleted := ((hML _).sub (hML _)).integrable_mul ((hNL _).sub (hNL _))
    have hS : Integrable (fun w => ∑ k ∈ Finset.range n,
        (M (q (k+1)) w - M (q k) w) * (N (q (k+1)) w - N (q k) w)) rootCompleted :=
      integrable_finsetSum _ fun k _ => ((hML _).sub (hML _)).integrable_mul ((hNL _).sub (hNL _))
    have he : (fun w => (M (q (n+1)) w - M (q 0) w) * (N (q (n+1)) w - N (q 0) w)) =
        fun w => ((M (q n) w - M (q 0) w) * (N (q n) w - N (q 0) w) +
          (M (q (n+1)) w - M (q n) w) * (N (q (n+1)) w - N (q n) w)) +
          ((M (q n) w - M (q 0) w) * (N (q (n+1)) w - N (q n) w) +
          (N (q n) w - N (q 0) w) * (M (q (n+1)) w - M (q n) w)) := by
      funext w; ring
    have hPD : Integrable (fun w => (M (q n) w - M (q 0) w) * (N (q n) w - N (q 0) w) +
        (M (q (n+1)) w - M (q n) w) * (N (q (n+1)) w - N (q n) w)) rootCompleted := hP.add hD
    have hAB : Integrable (fun w => (M (q n) w - M (q 0) w) * (N (q (n+1)) w - N (q n) w) +
        (N (q n) w - N (q 0) w) * (M (q (n+1)) w - M (q n) w)) rootCompleted := hA.add hB
    rw [he, integral_add hPD.integrableOn hAB.integrableOn,
      integral_add hA.integrableOn hB.integrableOn, horth hM hN, horth hN hM, add_zero, add_zero,
      integral_add hP.integrableOn hD.integrableOn, ih]
    simp_rw [Finset.sum_range_succ]
    rw [integral_add hS.integrableOn hD.integrableOn]

/-- An `L¹` limit of the segment covariations identifies the tested product
increment: every initial-event test of the compensated increment vanishes. -/
theorem setIntegral_compensated_zero_of_mean {M N : RealProcess} {g : Conf → ℝ}
    (hM : SquareMartingale M) (hN : SquareMartingale N)
    (hg : Measurable g) (hgi : Integrable g palmLaw) {s t : ℝ≥0} (hst : s ≤ t)
    (h : Tendsto (fun n => ∫ w, |segmentCovariation M N s t n w -
      (timeDensity g t w - timeDensity g s w)| ∂rootCompleted) atTop (𝓝 0))
    {C : Set JointPath} (hC : MeasurableSet[pairPast s] C) :
    (∫ w in C, compensatedIncrement M N g s t w ∂rootCompleted) = 0 := by
  let : MeasurableSpace JointPath := ambient root
  have hY : Integrable (fun w => timeDensity g t w - timeDensity g s w) rootCompleted :=
    (timeDensity_integrable hg hgi t).sub (timeDensity_integrable hg hgi s)
  have hS (n : ℕ) : Integrable (segmentCovariation M N s t n) rootCompleted :=
    integrable_finsetSum _ fun k _ =>
      ((hM.2.1 _).sub (hM.2.1 _)).integrable_mul ((hN.2.1 _).sub (hN.2.1 _))
  have hP : Integrable (fun w => (M t w - M s w) * (N t w - N s w)) rootCompleted :=
    ((hM.2.1 _).sub (hM.2.1 _)).integrable_mul ((hN.2.1 _).sub (hN.2.1 _))
  have key (n : ℕ) : (∫ w in C, compensatedIncrement M N g s t w ∂rootCompleted) =
      ∫ w in C, segmentCovariation M N s t n w -
        (timeDensity g t w - timeDensity g s w) ∂rootCompleted := by
    have h0 : MeasurableSet[pairPast (segmentTime s t n 0)] C := by
      rwa [segmentTime_zero]
    have hp := setIntegral_product_eq_covariation hM hN (segmentTime_mono s t n) (2^n) h0
    rw [segmentTime_zero, segmentTime_end hst] at hp
    unfold compensatedIncrement
    rw [integral_sub hP.integrableOn hY.integrableOn,
      integral_sub (hS n).integrableOn hY.integrableOn, hp]
    rfl
  have hle (n : ℕ) : |∫ w in C, compensatedIncrement M N g s t w ∂rootCompleted| ≤
      ∫ w, |segmentCovariation M N s t n w -
        (timeDensity g t w - timeDensity g s w)| ∂rootCompleted := by
    rw [key n]
    exact (abs_integral_le_integral_abs).trans (setIntegral_le_integral ((hS n).sub hY).abs
      (Eventually.of_forall fun _ => abs_nonneg _))
  have h0 := ge_of_tendsto h (Eventually.of_forall hle)
  exact abs_nonpos_iff.mp h0

/-- Convergence in probability of the segment covariations upgrades to
convergence in mean: the quadratic sums of square martingales are uniformly
integrable along every subdivision ending at a fixed horizon. -/
theorem segmentCovariation_mean_of_inProb {M N : RealProcess} {g : Conf → ℝ}
    (hM : SquareMartingale M) (hN : SquareMartingale N)
    (hg : Measurable g) (hgi : Integrable g palmLaw) {s t : ℝ≥0} (hst : s ≤ t)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => root {w | ε < |segmentCovariation M N s t n w -
      (timeDensity g t w - timeDensity g s w)|}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, |segmentCovariation M N s t n w -
      (timeDensity g t w - timeDensity g s w)| ∂rootCompleted) atTop (𝓝 0) := by
  let : MeasurableSpace JointPath := ambient root
  let Y (w : JointPath) := timeDensity g t w - timeDensity g s w
  have hY : Integrable Y rootCompleted :=
    (timeDensity_integrable hg hgi t).sub (timeDensity_integrable hg hgi s)
  have hYm : Measurable Y :=
    ((timeDensity_history hg t).mono (history.le t) le_rfl).sub
      ((timeDensity_history hg s).mono (history.le s) le_rfl)
  let q (n : ℕ) := segmentTime s t n
  let F (n : ℕ) (w : JointPath) := |segmentCovariation M N s t n w - Y w|
  have hMm (r : ℝ≥0) : Measurable (M r) := (hM.1.1 r).1.mono (history.le r) le_rfl
  have hNm (r : ℝ≥0) : Measurable (N r) := (hN.1.1 r).1.mono (history.le r) le_rfl
  have hFm (n : ℕ) : Measurable (F n) := by
    apply Measurable.abs
    refine Measurable.sub ?_ hYm
    exact Finset.measurable_sum _ fun k _ => ((hMm _).sub (hMm _)).mul ((hNm _).sub (hNm _))
  have hS (n : ℕ) : Integrable (segmentCovariation M N s t n) rootCompleted :=
    integrable_finsetSum _ fun k _ =>
      ((hM.2.1 _).sub (hM.2.1 _)).integrable_mul ((hN.2.1 _).sub (hN.2.1 _))
  have hFi (n : ℕ) : Integrable (F n) rootCompleted := ((hS n).sub hY).abs
  have hQM (n : ℕ) := quadraticSum_integrable hM.2.1 (q n) (2^n)
  have hQN (n : ℕ) := quadraticSum_integrable hN.2.1 (q n) (2^n)
  have hpt (n : ℕ) (w : JointPath) :
      F n w ≤ (quadraticSum M (q n) (2^n) w + quadraticSum N (q n) (2^n) w)/2 + |Y w| := by
    have h1 : |segmentCovariation M N s t n w| ≤
        (quadraticSum M (q n) (2^n) w + quadraticSum N (q n) (2^n) w)/2 := by
      unfold segmentCovariation quadraticSum meshIncrement
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul]
      nlinarith [sq_nonneg (|M (q n (k+1)) w - M (q n k) w| - |N (q n (k+1)) w - N (q n k) w|),
        sq_abs (M (q n (k+1)) w - M (q n k) w), sq_abs (N (q n (k+1)) w - N (q n k) w)]
    exact (abs_sub _ _).trans (add_le_add h1 le_rfl)
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le
    (integral_nonneg fun _ => abs_nonneg _), ?_⟩
  intro a ha
  obtain ⟨BM,hBM,hM'⟩ := quadraticSum_small_event hM t (show 0 < a/8 by positivity)
  obtain ⟨BN,hBN,hN'⟩ := quadraticSum_small_event hN t (show 0 < a/8 by positivity)
  let η := a/8
  have hη : 0 < η := by positivity
  let E (n : ℕ) := {w | η < F n w}
  have hEm (n : ℕ) : MeasurableSet (E n) := measurableSet_lt measurable_const (hFm n)
  have hE : Tendsto (fun n => rootCompleted (E n)) atTop (𝓝 0) := h η hη
  have hYE : Tendsto (fun n => ∫ w in E n, |Y w| ∂rootCompleted) atTop (𝓝 0) :=
    hY.abs.tendsto_setIntegral_nhds_zero hE
  have hPE : Tendsto (fun n => rootCompleted.real (E n)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE
    simp only [Function.comp_def, ENNReal.toReal_zero] at this
    simpa only [measureReal_def] using this
  have hPE' : Tendsto (fun n => (BM + BN)/2 * rootCompleted.real (E n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hPE.const_mul ((BM + BN)/2)
  filter_upwards [hYE.eventually (gt_mem_nhds (show 0 < a/8 by positivity)),
    hPE'.eventually (gt_mem_nhds (show 0 < a/8 by positivity))] with n hn1 hn2
  let G (w : JointPath) :=
    (quadraticSum M (q n) (2^n) w + quadraticSum N (q n) (2^n) w)/2 + |Y w|
  have hGi : Integrable G rootCompleted := (((hQM n).add (hQN n)).div_const 2).add hY.abs
  have hptE (w : JointPath) : F n w ≤ η + (E n).indicator G w := by
    by_cases hw : w ∈ E n
    · rw [indicator_of_mem hw]
      have h1 := hpt n w
      change F n w ≤ G w at h1
      linarith
    · rw [indicator_of_notMem hw]
      have : ¬ η < F n w := hw
      linarith
  have hb1 : (∫ w, F n w ∂rootCompleted) ≤ η + ∫ w in E n, G w ∂rootCompleted := by
    calc
      _ ≤ ∫ w, η + (E n).indicator G w ∂rootCompleted :=
        integral_mono (hFi n) ((integrable_const _).add (hGi.indicator (hEm n))) hptE
      _ = _ := by
        rw [integral_add (integrable_const _) (hGi.indicator (hEm n)), integral_indicator (hEm n)]
        simp
  have hb2 : (∫ w in E n, G w ∂rootCompleted) =
      ((∫ w in E n, quadraticSum M (q n) (2^n) w ∂rootCompleted) +
        ∫ w in E n, quadraticSum N (q n) (2^n) w ∂rootCompleted)/2 +
        ∫ w in E n, |Y w| ∂rootCompleted := by
    have hA : Integrable (fun w => (quadraticSum M (q n) (2^n) w +
        quadraticSum N (q n) (2^n) w)/2) rootCompleted := ((hQM n).add (hQN n)).div_const 2
    have hA' : Integrable (fun w => quadraticSum M (q n) (2^n) w +
        quadraticSum N (q n) (2^n) w) rootCompleted := (hQM n).add (hQN n)
    show (∫ w in E n, ((quadraticSum M (q n) (2^n) w + quadraticSum N (q n) (2^n) w)/2 + |Y w|)
      ∂rootCompleted) = _
    rw [integral_add hA.integrableOn hY.abs.integrableOn, integral_div,
      integral_add (hQM n).integrableOn (hQN n).integrableOn]
  have hqM := hM' (segmentTime_mono s t n) (2^n) (segmentTime_end hst n) (E n) (hEm n)
  have hqN := hN' (segmentTime_mono s t n) (2^n) (segmentTime_end hst n) (E n) (hEm n)
  change (∫ w, F n w ∂rootCompleted) < a
  have : (BM + BN)/2 * rootCompleted.real (E n) =
      (BM * rootCompleted.real (E n) + BN * rootCompleted.real (E n))/2 := by ring
  rw [this] at hn2
  rw [hb2] at hb1
  have hηa : η = a/8 := rfl
  linarith

end SegmentProductRule

section CovariationReduction

open Ginibre.Fluct.RelativeDynkin (history)

/-- Convergence in probability, under the rooted law, of the dyadic
covariations on every deterministic segment to the occupation increment. -/
def SegmentCovariationRep (M N : RealProcess) (g : Conf → ℝ) : Prop :=
  ∀ s t : ℝ≥0, s ≤ t → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => root {w | ε < |segmentCovariation M N s t n w -
      (timeDensity g t w - timeDensity g s w)|}) atTop (𝓝 0)

/-- Converse bracket realization: segment covariations converging in
probability force the product compensator (discrete product rule plus
uniform integrability of martingale quadratic sums). -/
theorem productCompensator_of_segmentCovariation {M N : RealProcess} {g : Conf → ℝ}
    (hM : SquareMartingale M) (hN : SquareMartingale N)
    (hg : Measurable g) (hgi : Integrable g palmLaw) (h : SegmentCovariationRep M N g) :
    ProductCompensator M N g :=
  productCompensator_of_raw_tests hM hN hg hgi fun s t hst A hA =>
    setIntegral_compensated_zero_of_mean hM hN hg hgi hst
      (segmentCovariation_mean_of_inProb hM hN hg hgi hst (h s t hst))
      (le_eventuallyMeasurableSpace A hA)

/-- The compact chart calculation as convergence in probability of segment
covariations of the pinned Dynkin family and the rooted Brownian projections. -/
def CompactChartCovariation : Prop :=
  (∀ u v : RelDom, u ∈ Palm.compactFactorialVectors → v ∈ Palm.compactFactorialVectors →
    SegmentCovariationRep (chartDynkin u) (chartDynkin v) (slotPair 0 0 u v)) ∧
  ∀ (a : ℂ) (u : RelDom), u ∈ Palm.compactFactorialVectors →
    SegmentCovariationRep (bProj a) (chartDynkin u) (fun η => -inner ℝ a (commonDer u η))

theorem compactChartCompensators_of_covariation (h : CompactChartCovariation) :
    CompactChartCompensators := by
  refine ⟨chartDynkin, fun u _ => ⟨chartDynkin_env.1 u, chartDynkin_residual u⟩, ?_, ?_⟩
  · intro u v hu hv
    exact productCompensator_of_segmentCovariation (chartDynkin_env.1 u) (chartDynkin_env.1 v)
      (slotPair_measurable 0 0 u v) (slotPair_integrable 0 0 u v) (h.1 u v hu hv)
  · intro a u hu
    have hf : Measurable (fun η => -inner ℝ a (commonDer u η)) :=
      (measurable_const.inner (𝕜 := ℝ) (Lp.stronglyMeasurable (commonDer u)).measurable).neg
    have hi : Integrable (fun η => -inner ℝ a (commonDer u η)) palmLaw := by
      refine (((Lp.memLp (commonDer u)).integrable one_le_two).norm.const_mul ‖a‖).mono'
        hf.aestronglyMeasurable (Eventually.of_forall fun η => ?_)
      rw [norm_neg]
      exact norm_inner_le_norm _ _
    exact productCompensator_of_segmentCovariation (bProj_squareMartingale a)
      (chartDynkin_env.1 u) hf hi (h.2 a u hu)

theorem rawTests_of_compactChartCovariation (h : CompactChartCovariation) :
    CompactChartRawTests :=
  compactChart_iff_rawTests.mp (compactChartCompensators_of_covariation h)

theorem mixedBracket_of_compactChartCovariation (h : CompactChartCovariation) : MixedBracket :=
  mixedBracket_iff_rawTests.mpr (rawTests_of_compactChartCovariation h)

/-- Remaining obligations after the discrete product rule: chart covariations
in probability, together with the independent corrector P7. -/
def H1ChartCovariationRemaining : Prop := CompactChartCovariation ∧ P7

/-- Reduction only (not the final `P7 → H1` endpoint). -/
theorem h1_of_chartCovariationRemaining (h : H1ChartCovariationRemaining) : H1 :=
  h1_of_rawChartRemaining ⟨rawTests_of_compactChartCovariation h.1, h.2⟩

end CovariationReduction



section ResidualRemoval

open Ginibre.Fluct.RelativeDynkin (history meshSquare ZeroEnergyResidual)
open private quadraticSum meshIncrement quadraticSum_mean
  from Ginibre.Fluct.RootedMixedBracketCore

/-- Quadratic variation sum of a process along the dyadic subdivision of `[s,t]`. -/
def segmentSquare (M : RealProcess) (s t : ℝ≥0) (n : ℕ) (w : JointPath) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), (M (segmentTime s t n (k+1)) w - M (segmentTime s t n k) w)^2

theorem segmentSquare_nonneg (M : RealProcess) (s t : ℝ≥0) (n : ℕ) (w : JointPath) :
    0 ≤ segmentSquare M s t n w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem segmentTime_step {s t : ℝ≥0} (hst : s ≤ t) (n k : ℕ) :
    (segmentTime s t n (k+1) : ℝ) - (segmentTime s t n k : ℝ) =
      ((t:ℝ) - (s:ℝ)) / ((2^n : ℕ) : ℝ) := by
  unfold segmentTime
  push_cast [NNReal.coe_sub hst]
  ring

theorem inProb_add {F G : ℕ → JointPath → ℝ}
    (hF : InProb root atTop F 0) (hG : InProb root atTop G 0) :
    InProb root atTop (fun n w => F n w + G n w) 0 := by
  intro ε hε
  have hε' : 0 < ε/2 := by positivity
  have hlim := (hF _ hε').add (hG _ hε')
  simp only [add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le)
  refine Eventually.of_forall fun n => (measure_mono ?_).trans (measure_union_le _ _)
  intro w hw
  simp only [mem_ofPred_eq, sub_zero, mem_union] at hw ⊢
  by_contra hc
  push Not at hc
  linarith [abs_add_le (F n w) (G n w)]

/-- Cauchy-Schwarz control in probability: a tight factor times a factor
vanishing in probability. -/
theorem inProb_of_sq_le_mul {X A B : ℕ → JointPath → ℝ}
    (hX : ∀ n w, (X n w)^2 ≤ A n w * B n w)
    (hB0 : ∀ n w, 0 ≤ B n w)
    (hA : ∀ η : ℝ≥0∞, 0 < η → ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, root {w | L < A n w} ≤ η)
    (hB : InProb root atTop B 0) : InProb root atTop X 0 := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨L,hL,hLA⟩ := hA (η/2) (ENNReal.half_pos hη.ne')
  have hc : 0 < ε^2/L := by positivity
  have hBe := (ENNReal.tendsto_nhds_zero.mp (hB _ hc)) (η/2) (ENNReal.half_pos hη.ne')
  filter_upwards [hLA, hBe] with n h1 h2
  calc
    _ ≤ root ({w | L < A n w} ∪ {w | ε^2/L < |B n w - 0|}) := by
      apply measure_mono
      intro w hw
      simp only [mem_ofPred_eq, sub_zero, mem_union] at hw ⊢
      by_contra hcon
      push Not at hcon
      rw [abs_of_nonneg (hB0 n w)] at hcon
      have hXB : (X n w)^2 ≤ L * (ε^2/L) :=
        (hX n w).trans (mul_le_mul hcon.1 hcon.2 (hB0 n w) hL.le)
      rw [mul_div_cancel₀ _ hL.ne'] at hXB
      have : |X n w| ≤ ε := (sq_le_sq₀ (abs_nonneg _) hε.le).mp (by rwa [sq_abs])
      linarith
    _ ≤ η/2 + η/2 := (measure_union_le _ _).trans (add_le_add h1 h2)
    _ = η := ENNReal.add_halves η

theorem tight_of_inProb {A : ℕ → JointPath → ℝ} (h : InProb root atTop A 0) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, root {w | L < A n w} ≤ η := by
  intro η hη
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [(h 1 one_pos).eventually (Iic_mem_nhds hη)] with n hn
  refine (measure_mono fun w hw => ?_).trans hn
  simp only [mem_ofPred_eq, sub_zero] at hw ⊢
  exact hw.trans_le (le_abs_self _)

private theorem root_lt_le_mean {S : JointPath → ℝ} (hS : Integrable S rootCompleted)
    (h0 : ∀ w, 0 ≤ S w) {L : ℝ} (hL : 0 < L) :
    root {w | L < S w} ≤ ENNReal.ofReal ((∫ w, S w ∂rootCompleted)/L) := by
  let : MeasurableSpace JointPath := ambient root
  change rootCompleted {w | L < S w} ≤ _
  rw [ENNReal.ofReal_div_of_pos hL,
    ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)]
  calc
    _ ≤ ENNReal.ofReal L * rootCompleted {w | ENNReal.ofReal L ≤ ENNReal.ofReal (S w)} := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (measure_mono fun w hw =>
        ENNReal.ofReal_le_ofReal (le_of_lt hw)) zero_le
    _ ≤ ∫⁻ w, ENNReal.ofReal (S w) ∂rootCompleted :=
      mul_meas_ge_le_lintegral₀ hS.aestronglyMeasurable.aemeasurable.ennreal_ofReal _
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hS (Eventually.of_forall h0)).symm

/-- Segment quadratic sums of a square martingale are tight (Markov with the
uniform mean bound `E (M_t)^2`). -/
theorem segmentSquare_tight {M : RealProcess} (hM : SquareMartingale M) {s t : ℝ≥0}
    (hst : s ≤ t) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop,
      root {w | L < segmentSquare M s t n w} ≤ η := by
  let : MeasurableSpace JointPath := ambient root
  intro η hη
  let K := ∫ w, (M t w)^2 ∂rootCompleted
  have hmean (n : ℕ) : (∫ w, segmentSquare M s t n w ∂rootCompleted) ≤ K := by
    have h := quadraticSum_mean hM.1 hM.2.1 (segmentTime_mono s t n) (2^n)
    rw [segmentTime_end hst] at h
    exact h
  have hint (n : ℕ) : Integrable (segmentSquare M s t n) rootCompleted :=
    integrable_finsetSum _ fun k _ => ((hM.2.1 _).sub (hM.2.1 _)).integrable_sq
  have hlim : Tendsto (fun L : ℝ => ENNReal.ofReal (K/L)) atTop (𝓝 0) := by
    have h : Tendsto (fun L : ℝ => K/L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp h
  obtain ⟨L,hL1,hL2⟩ := ((hlim.eventually (Iic_mem_nhds hη)).and
    (eventually_gt_atTop (0:ℝ))).exists
  refine ⟨L, hL2, Eventually.of_forall fun n => ?_⟩
  refine (root_lt_le_mean (hint n) (segmentSquare_nonneg M s t n) hL2).trans
    (le_trans (ENNReal.ofReal_le_ofReal ?_) hL1)
  exact div_le_div_of_nonneg_right (hmean n) hL2.le

/-- Concatenated dyadic subdivision of `[0,s]` and `[s,t]`. -/
def joinTime (s t : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  if k ≤ 2^n then segmentTime 0 s n k else segmentTime s t n (k - 2^n)

theorem joinTime_shift (s t : ℝ≥0) (n k : ℕ) :
    joinTime s t n (2^n + k) = segmentTime s t n k := by
  unfold joinTime
  by_cases hk : k = 0
  · subst hk
    simp only [add_zero, le_refl, ↓reduceIte, segmentTime_end (show (0:ℝ≥0) ≤ s by simp), segmentTime_zero]
  · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem joinTime_mono (s t : ℝ≥0) (n : ℕ) : Monotone (joinTime s t n) := by
  intro i j hij
  unfold joinTime
  split_ifs with hi hj hj
  · exact segmentTime_mono 0 s n hij
  · calc segmentTime 0 s n i ≤ s := by
          calc _ ≤ segmentTime 0 s n (2^n) := segmentTime_mono 0 s n hi
            _ = s := segmentTime_end (show (0:ℝ≥0) ≤ s by simp) n
      _ = segmentTime s t n 0 := (segmentTime_zero s t n).symm
      _ ≤ _ := segmentTime_mono s t n (Nat.zero_le _)
  · omega
  · exact segmentTime_mono s t n (by omega)

theorem joinTime_zero (s t : ℝ≥0) (n : ℕ) : joinTime s t n 0 = 0 := by
  simp [joinTime, segmentTime_zero]

theorem joinTime_end {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) : joinTime s t n (2^(n+1)) = t := by
  rw [pow_succ, mul_two, joinTime_shift, segmentTime_end hst]

theorem joinTime_step {s t : ℝ≥0} (hst : s ≤ t) (n k : ℕ) :
    (joinTime s t n (k+1) : ℝ) - (joinTime s t n k : ℝ) ≤ (t:ℝ) * (1/2)^n := by
  have hpow : ((2^n : ℕ) : ℝ) = 2^n := by push_cast; ring
  have hb : (t:ℝ) * (1/2)^n = (t:ℝ) / ((2^n : ℕ) : ℝ) := by
    rw [hpow, one_div, inv_pow, div_eq_mul_inv]
  rw [hb]
  have hpos : (0:ℝ) < ((2^n : ℕ) : ℝ) := by positivity
  by_cases hk : k + 1 ≤ 2^n
  · unfold joinTime
    rw [ite_eq_left hk, ite_eq_left (by omega), segmentTime_step (show (0:ℝ≥0) ≤ s by simp)]
    apply div_le_div_of_nonneg_right _ hpos.le
    simp only [NNReal.coe_zero, sub_zero]
    exact_mod_cast hst
  · obtain ⟨j,rfl⟩ : ∃ j, k = 2^n + j := ⟨k - 2^n, by omega⟩
    rw [show 2^n + j + 1 = 2^n + (j+1) by ring, joinTime_shift, joinTime_shift,
      segmentTime_step hst]
    apply div_le_div_of_nonneg_right _ hpos.le
    linarith [s.2]

/-- The residual of a zero-energy decomposition has vanishing quadratic
sums on every deterministic segment. -/
theorem residual_segmentSquare_inProb {p : JointPath → C(ℝ≥0, ℝ)} {M : RealProcess}
    (hR : ZeroEnergyResidual p M) {s t : ℝ≥0} (hst : s ≤ t) :
    InProb root atTop
      (segmentSquare (fun r w => p w r - p w 0 - M r w) s t) 0 := by
  obtain ⟨-, -, h3⟩ := hR
  have hδ : Tendsto (fun n : ℕ => (t:ℝ) * (1/2)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (t:ℝ)
  have hmesh := h3 t (joinTime s t) (fun n => 2^(n+1)) (fun n => (t:ℝ) * (1/2)^n)
    (fun n => ⟨joinTime_mono s t n, joinTime_zero s t n, joinTime_end hst n,
      fun k _ => joinTime_step hst n k⟩) hδ
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hmesh ε hε)
    (Eventually.of_forall fun _ => zero_le)
  refine Eventually.of_forall fun n => measure_mono fun w hw => ?_
  simp only [mem_ofPred_eq, sub_zero] at hw ⊢
  let N : RealProcess := fun r w => p w r - p w 0 - M r w
  have hsplit : meshSquare N (joinTime s t n) (2^(n+1)) w =
      (∑ k ∈ Finset.range (2^n),
        (N (joinTime s t n (k+1)) w - N (joinTime s t n k) w)^2) +
        segmentSquare N s t n w := by
    unfold meshSquare segmentSquare
    rw [pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [show 2^n + k + 1 = 2^n + (k+1) by ring, joinTime_shift, joinTime_shift]
  have hnn : 0 ≤ ∑ k ∈ Finset.range (2^n),
      (N (joinTime s t n (k+1)) w - N (joinTime s t n k) w)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_of_nonneg (segmentSquare_nonneg _ _ _ _ _)] at hw
  change ε < |meshSquare N (joinTime s t n) (2^(n+1)) w|
  rw [hsplit]
  exact hw.trans_le ((le_add_of_nonneg_left hnn).trans (le_abs_self _))

/-- Segment covariation representations only see modifications. -/
theorem segmentCovariationRep_congr {M N M' N' : RealProcess} {g : Conf → ℝ}
    (hM : ∀ r, M r =ᵐ[root] M' r) (hN : ∀ r, N r =ᵐ[root] N' r)
    (h : SegmentCovariationRep M N g) : SegmentCovariationRep M' N' g := by
  intro s t hst ε hε
  refine (h s t hst ε hε).congr fun n => measure_congr ?_
  filter_upwards [ae_all_iff.mpr fun k => hM (segmentTime s t n k),
    ae_all_iff.mpr fun k => hN (segmentTime s t n k)] with w h1 h2
  simp only [segmentCovariation, h1, h2]

private theorem inProb_neg {F : ℕ → JointPath → ℝ} (h : InProb root atTop F 0) :
    InProb root atTop (fun n w => -F n w) 0 := by
  intro ε hε
  simpa only [sub_zero, abs_neg] using h ε hε

/-- Removing zero-energy residuals on both sides of an environment covariation. -/
theorem segmentCovariationRep_of_residuals {M M' : RealProcess} {g : Conf → ℝ}
    {p p' : JointPath → C(ℝ≥0, ℝ)} (hM : SquareMartingale M) (hM' : SquareMartingale M')
    (hR : ZeroEnergyResidual p M) (hR' : ZeroEnergyResidual p' M')
    (h : SegmentCovariationRep (fun r w => p w r) (fun r w => p' w r) g) :
    SegmentCovariationRep M M' g := by
  intro s t hst ε hε
  let N : RealProcess := fun r w => p w r - p w 0 - M r w
  let N' : RealProcess := fun r w => p' w r - p' w 0 - M' r w
  let q := segmentTime s t
  let G (w : JointPath) := timeDensity g t w - timeDensity g s w
  have hN := residual_segmentSquare_inProb hR hst
  have hN' := residual_segmentSquare_inProb hR' hst
  have hP : InProb root atTop (fun n w => segmentCovariation (fun r w => p w r)
      (fun r w => p' w r) s t n w - G w) 0 := fun ε hε => by
    simpa only [sub_zero] using h s t hst ε hε
  let X1 (n : ℕ) (w : JointPath) := ∑ k ∈ Finset.range (2^n),
    (M (q n (k+1)) w - M (q n k) w) * (N' (q n (k+1)) w - N' (q n k) w)
  let X2 (n : ℕ) (w : JointPath) := ∑ k ∈ Finset.range (2^n),
    (N (q n (k+1)) w - N (q n k) w) * (M' (q n (k+1)) w - M' (q n k) w)
  let X3 (n : ℕ) (w : JointPath) := ∑ k ∈ Finset.range (2^n),
    (N (q n (k+1)) w - N (q n k) w) * (N' (q n (k+1)) w - N' (q n k) w)
  have h1 : InProb root atTop X1 0 :=
    inProb_of_sq_le_mul (A := segmentSquare M s t) (B := segmentSquare N' s t)
      (fun n w => Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
      (segmentSquare_nonneg N' s t) (segmentSquare_tight hM hst) hN'
  have h2 : InProb root atTop X2 0 :=
    inProb_of_sq_le_mul (A := segmentSquare M' s t) (B := segmentSquare N s t)
      (fun n w => (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq (mul_comm _ _)))
      (segmentSquare_nonneg N s t) (segmentSquare_tight hM' hst) hN
  have h3 : InProb root atTop X3 0 :=
    inProb_of_sq_le_mul (A := segmentSquare N s t) (B := segmentSquare N' s t)
      (fun n w => Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
      (segmentSquare_nonneg N' s t) (tight_of_inProb hN) hN'
  have hsum := inProb_add (inProb_add (inProb_add hP (inProb_neg h1)) (inProb_neg h2))
    (inProb_neg h3)
  have he (n : ℕ) (w : JointPath) :
      segmentCovariation M M' s t n w - G w =
        segmentCovariation (fun r w => p w r) (fun r w => p' w r) s t n w - G w +
          -X1 n w + -X2 n w + -X3 n w := by
    simp only [segmentCovariation, X1, X2, X3, N, N', q, ← Finset.sum_neg_distrib]
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_add_eq_add_sub, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  refine (hsum ε hε).congr fun n => ?_
  congr 1
  ext w
  simp only [mem_ofPred_eq, sub_zero]
  rw [← he n w]

/-- Removing the zero-energy residual of the environment side of a
Brownian-environment covariation. -/
theorem segmentCovariationRep_of_residual_right {B M' : RealProcess} {g : Conf → ℝ}
    {p' : JointPath → C(ℝ≥0, ℝ)} (hB : SquareMartingale B) (hR' : ZeroEnergyResidual p' M')
    (h : SegmentCovariationRep B (fun r w => p' w r) g) :
    SegmentCovariationRep B M' g := by
  intro s t hst ε hε
  let N' : RealProcess := fun r w => p' w r - p' w 0 - M' r w
  let q := segmentTime s t
  let G (w : JointPath) := timeDensity g t w - timeDensity g s w
  have hN' := residual_segmentSquare_inProb hR' hst
  have hP : InProb root atTop (fun n w => segmentCovariation B
      (fun r w => p' w r) s t n w - G w) 0 := fun ε hε => by
    simpa only [sub_zero] using h s t hst ε hε
  let X1 (n : ℕ) (w : JointPath) := ∑ k ∈ Finset.range (2^n),
    (B (q n (k+1)) w - B (q n k) w) * (N' (q n (k+1)) w - N' (q n k) w)
  have h1 : InProb root atTop X1 0 :=
    inProb_of_sq_le_mul (A := segmentSquare B s t) (B := segmentSquare N' s t)
      (fun n w => Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
      (segmentSquare_nonneg N' s t) (segmentSquare_tight hB hst) hN'
  have hsum := inProb_add hP (inProb_neg h1)
  have he (n : ℕ) (w : JointPath) :
      segmentCovariation B M' s t n w - G w =
        segmentCovariation B (fun r w => p' w r) s t n w - G w + -X1 n w := by
    simp only [segmentCovariation, X1, N', q, ← Finset.sum_neg_distrib]
    rw [sub_add_eq_add_sub, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  refine (hsum ε hε).congr fun n => ?_
  congr 1
  ext w
  simp only [mem_ofPred_eq, sub_zero]
  rw [← he n w]

end ResidualRemoval


section ObservedReduction

/-- The chart calculation stated only for the observed environment paths
`f (Y_t)` of quasi-continuous representatives and the rooted Brownian
projections; no abstract Dynkin martingale appears. -/
def ObservedChartCovariation : Prop :=
  (∀ u v : RelDom, u ∈ Palm.compactFactorialVectors → v ∈ Palm.compactFactorialVectors →
    ∀ (f f' : Conf → ℝ) (p p' : JointPath → C(ℝ≥0, ℝ)), QCPath u f p → QCPath v f' p' →
      SegmentCovariationRep (fun r w => f (Y r w)) (fun r w => f' (Y r w))
        (slotPair 0 0 u v)) ∧
  ∀ (a : ℂ) (u : RelDom), u ∈ Palm.compactFactorialVectors →
    ∀ (f : Conf → ℝ) (p : JointPath → C(ℝ≥0, ℝ)), QCPath u f p →
      SegmentCovariationRep (bProj a) (fun r w => f (Y r w))
        (fun η => -inner ℝ a (commonDer u η))

/-- The zero-energy residuals of the pinned Dynkin family do not contribute
to segment covariations. -/
theorem compactChartCovariation_of_observed (h : ObservedChartCovariation) :
    CompactChartCovariation := by
  constructor
  · intro u v hu hv
    obtain ⟨f,p,hp,hR⟩ := chartDynkin_residual u
    obtain ⟨f',p',hp',hR'⟩ := chartDynkin_residual v
    have hpath := segmentCovariationRep_congr (M' := fun r w => p w r)
      (N' := fun r w => p' w r) (fun r => hp.2.2.1.mono fun w hw => (hw r).symm)
      (fun r => hp'.2.2.1.mono fun w hw => (hw r).symm) (h.1 u v hu hv f f' p p' hp hp')
    exact segmentCovariationRep_of_residuals (chartDynkin_env.1 u) (chartDynkin_env.1 v)
      hR hR' hpath
  · intro a u hu
    obtain ⟨f,p,hp,hR⟩ := chartDynkin_residual u
    have hpath := segmentCovariationRep_congr (M' := bProj a) (N' := fun r w => p w r)
      (fun _ => EventuallyEq.rfl) (fun r => hp.2.2.1.mono fun w hw => (hw r).symm)
      (h.2 a u hu f p hp)
    exact segmentCovariationRep_of_residual_right (bProj_squareMartingale a) hR hpath

theorem rawTests_of_observedChartCovariation (h : ObservedChartCovariation) :
    CompactChartRawTests :=
  rawTests_of_compactChartCovariation (compactChartCovariation_of_observed h)

theorem mixedBracket_of_observedChartCovariation (h : ObservedChartCovariation) :
    MixedBracket :=
  mixedBracket_of_compactChartCovariation (compactChartCovariation_of_observed h)

/-- Smallest remaining bundle in this file: observed-path chart covariations
in probability, together with the independent corrector P7. -/
def H1ObservedChartRemaining : Prop := ObservedChartCovariation ∧ P7

/-- Reduction only (not the final `P7 → H1` endpoint):
`ObservedChartCovariation` remains an open named Prop. -/
theorem h1_of_observedChartRemaining (h : H1ObservedChartRemaining) : H1 :=
  h1_of_chartCovariationRemaining ⟨compactChartCovariation_of_observed h.1, h.2⟩

end ObservedReduction



section StatisticReduction

open scoped ContDiff

/-- Time integration does not depend on the density version under the
Palm marginal, so segment covariation statements may change it. -/
theorem segmentCovariationRep_congr_density {M N : RealProcess} {g g' : Conf → ℝ}
    (hg : Measurable g) (hg' : Measurable g') (he : g =ᵐ[palmLaw] g')
    (h : SegmentCovariationRep M N g) : SegmentCovariationRep M N g' := by
  intro s t hst ε hε
  have hall := timeDensity_congr_ae_all hg hg' he
  refine (h s t hst ε hε).congr fun n => measure_congr ?_
  filter_upwards [hall] with w hw
  simp only [hw]

/-- At each deterministic time the observed path of a quasi-continuous
representative is the compact factorial statistic of the environment. -/
theorem qcPath_statistic_ae {u : RelDom} {k : ℕ} {f₀ : (Fin k → ℂ) → ℝ}
    (hu : RelativeForm.relativeForm.incl u =ᵐ[palmLaw] Palm.compactFactorialStatistic f₀)
    {f : Conf → ℝ} {p : JointPath → C(ℝ≥0, ℝ)} (hp : QCPath u f p) (r : ℝ≥0) :
    (fun w => f (Y r w)) =ᵐ[root] fun w => Palm.compactFactorialStatistic f₀ (Y r w) := by
  have h1 : (RelativeForm.relativeForm.incl u : Conf → ℝ) =ᵐ[palmLaw] f := hp.1.2.2
  have h : f =ᵐ[palmLaw] Palm.compactFactorialStatistic f₀ := h1.symm.trans hu
  have hq := (DiscreteCorrector.measurePreserving_Y r).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [hq] with w hw
  exact hw

/-- The chart covariation stated for the explicit compact factorial
statistics of the environment; no quasi-continuous representative appears. -/
def StatisticChartCovariation : Prop :=
  (∀ (u v : RelDom) (k k' : ℕ) (f : (Fin k → ℂ) → ℝ) (f' : (Fin k' → ℂ) → ℝ),
    ContDiff ℝ ∞ f → HasCompactSupport f →
    RelativeForm.relativeForm.incl u =ᵐ[palmLaw] Palm.compactFactorialStatistic f →
    ContDiff ℝ ∞ f' → HasCompactSupport f' →
    RelativeForm.relativeForm.incl v =ᵐ[palmLaw] Palm.compactFactorialStatistic f' →
    SegmentCovariationRep (fun r w => Palm.compactFactorialStatistic f (Y r w))
      (fun r w => Palm.compactFactorialStatistic f' (Y r w)) (slotPair 0 0 u v)) ∧
  ∀ (a : ℂ) (u : RelDom) (k : ℕ) (f : (Fin k → ℂ) → ℝ),
    ContDiff ℝ ∞ f → HasCompactSupport f →
    RelativeForm.relativeForm.incl u =ᵐ[palmLaw] Palm.compactFactorialStatistic f →
    SegmentCovariationRep (bProj a) (fun r w => Palm.compactFactorialStatistic f (Y r w))
      (fun η => -inner ℝ a (commonDer u η))

theorem observedChartCovariation_of_statistic (h : StatisticChartCovariation) :
    ObservedChartCovariation := by
  constructor
  · intro u v hu hv f f' p p' hp hp'
    obtain ⟨k,f₀,hs,hc,he⟩ := hu
    obtain ⟨k',g₀,hs',hc',he'⟩ := hv
    exact segmentCovariationRep_congr (fun r => (qcPath_statistic_ae he hp r).symm)
      (fun r => (qcPath_statistic_ae he' hp' r).symm)
      (h.1 u v k k' f₀ g₀ hs hc he hs' hc' he')
  · intro a u hu f p hp
    obtain ⟨k,f₀,hs,hc,he⟩ := hu
    exact segmentCovariationRep_congr (fun _ => EventuallyEq.rfl)
      (fun r => (qcPath_statistic_ae he hp r).symm) (h.2 a u k f₀ hs hc he)

theorem rawTests_of_statisticChartCovariation (h : StatisticChartCovariation) :
    CompactChartRawTests :=
  rawTests_of_observedChartCovariation (observedChartCovariation_of_statistic h)

theorem mixedBracket_of_statisticChartCovariation (h : StatisticChartCovariation) :
    MixedBracket :=
  mixedBracket_of_observedChartCovariation (observedChartCovariation_of_statistic h)

/-- Remaining bundle with the statistic form of the chart covariation. -/
def H1StatisticChartRemaining : Prop := StatisticChartCovariation ∧ P7

/-- Reduction only (not the final `P7 → H1` endpoint):
`StatisticChartCovariation` remains an open named Prop. -/
theorem h1_of_statisticChartRemaining (h : H1StatisticChartRemaining) : H1 :=
  h1_of_observedChartRemaining ⟨observedChartCovariation_of_statistic h.1, h.2⟩

/-- A compactly supported tuple kernel vanishes as soon as one coordinate
leaves a relatively compact open ball. -/
theorem compactKernel_window {k : ℕ} {f : (Fin k → ℂ) → ℝ} (hc : HasCompactSupport f) :
    ∃ U : Set ℂ, IsOpen U ∧ IsCompact (closure U) ∧
      ∀ (z : Fin k → ℂ) (j : Fin k), z j ∉ U → f z = 0 := by
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨Metric.ball 0 (R+1), Metric.isOpen_ball,
    (isCompact_closedBall (0:ℂ) (R+1)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall, ?_⟩
  intro z j hz
  by_contra hne
  have hzs : z ∈ tsupport f := subset_tsupport f hne
  have hzR : ‖z‖ ≤ R := by simpa using hR hzs
  apply hz
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_le_of_lt ((norm_le_pi_norm z j).trans hzR) (lt_add_one R)

/-- Along counted laboratory paths the compact factorial statistic of the
rooted environment is, on each bounded horizon and for all large prefixes,
the finite factorial chart of the labelled positions. -/
theorem countedChart_statistic_eq_chart {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hc : HasCompactSupport f) :
    ∀ᵐ p ∂countedChartLaw, ∀ T : ℝ≥0, ∀ᶠ N : ℕ in atTop, ∀ t : ℝ≥0, t < T →
      Palm.compactFactorialStatistic f (Y t (countedChartPath p)) =
        finiteFactorialChart f p.1 N (labelX p.1 t p.2, fun i => labelX i t p.2) := by
  obtain ⟨U,_hU,hUc,hf⟩ := compactKernel_window hc
  filter_upwards [countedChartLaw_ae_lawful, countedChartPath_physicalEval] with p hp hev
  intro T
  filter_upwards [chartPrefixStop_eventually_horizon ⟨p.2,hp⟩ p.1 hUc T] with N hN t ht
  have hY : Y t (countedChartPath p) = labelY p.1 t p.2 := by
    change (countedChartPath p t).2 = _
    rw [(hev t).1]
  rw [hY]
  refine (finiteFactorialChart_eq_onWindow f ⟨p.2,hp⟩ p.1 N t hf fun i hi => ?_).symm
  have hlt : (t : WithTop ℝ≥0) < chartPrefixStop p.1 N U T p.2 := by
    rw [hN]
    exact_mod_cast ht
  exact chartPrefixStop_excludes p.1 N U hlt hi

theorem finiteFactorialChart_continuous {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : Continuous f) (tag N : ℕ) : Continuous (finiteFactorialChart f tag N) := by
  classical
  unfold finiteFactorialChart
  refine continuous_finsetSum _ fun b _ => hf.comp (continuous_pi fun j => ?_)
  exact ((continuous_apply (b j).1).comp continuous_snd).sub continuous_fst

/-- Consequently the observed statistic has continuous paths under the
counted laboratory law. -/
theorem countedChart_statistic_continuous {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∀ᵐ p ∂countedChartLaw,
      Continuous (fun t => Palm.compactFactorialStatistic f (Y t (countedChartPath p))) := by
  filter_upwards [countedChart_statistic_eq_chart hc] with p hp
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨N,hN⟩ := (hp (t₀+1)).exists
  have hcont : Continuous (fun t : ℝ≥0 =>
      finiteFactorialChart f p.1 N (labelX p.1 t p.2, fun i : Fin N => labelX i t p.2)) :=
    (finiteFactorialChart_continuous hs.continuous p.1 N).comp
      ((LabelOccupation.continuous_labelX _ _).prodMk
        (continuous_pi fun i => LabelOccupation.continuous_labelX _ _))
  refine hcont.continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds (lt_add_one t₀)] with t ht
  exact (hN t ht).symm

end StatisticReduction


section FactorialDerivatives

open scoped ContDiff
open Ginibre.ConfSpace (ofTuple)
open Ginibre.ConfSpace.Campbell (Occ mult mult_cast tuple)
open private eventuallyEq_shift_tuple move_restrict_eq_tuple grad_eq_zero_outside windowFiberEquiv
  from Ginibre.Core.CoreSum

/-- Gradient of a tuple kernel along a common displacement of all its arguments. -/
def kernelCommonGrad {k : ℕ} (f : (Fin k → ℂ) → ℝ) (x : Fin k → ℂ) : ℂ :=
  gradient (fun a : ℂ => f (fun j => x j + a)) 0

/-- Gradient of a tuple kernel in its `l`-th argument. -/
def kernelSlotGrad {k : ℕ} (f : (Fin k → ℂ) → ℝ) (x : Fin k → ℂ) (l : Fin k) : ℂ :=
  gradient (fun h : ℂ => f (x + Pi.single l h)) 0

/-- Closed occurrence formula for the common translation derivative of a
compact factorial statistic. -/
def factorialCommonGrad {k : ℕ} (f : (Fin k → ℂ) → ℝ) (η : Conf) : ℂ :=
  ∑' i : Fin k ↪ Occ η, kernelCommonGrad f (tuple η i)

/-- Closed occurrence formula for the particle gradient of a compact factorial
statistic at one occurrence `o`: every ordered tuple using `o` in slot `l`
contributes the `l`-th kernel gradient. -/
def factorialOccGrad {k : ℕ} (f : (Fin k → ℂ) → ℝ) (η : Conf) (o : Occ η) : ℂ := by
  classical
  exact ∑' i : Fin k ↪ Occ η, ∑ l : Fin k, if i l = o then kernelSlotGrad f (tuple η i) l else 0

private theorem gradient_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {x : E} (hφ : DifferentiableAt ℝ φ x) (A : ℂ →L[ℝ] E) :
    gradient (fun h : ℂ => φ (x + A h)) 0 = (InnerProductSpace.toDual ℝ ℂ).symm ((fderiv ℝ φ x).comp A) := by
  have hA : HasFDerivAt (fun h : ℂ => x + A h) A 0 := A.hasFDerivAt.const_add x
  have hφ' : HasFDerivAt φ (fderiv ℝ φ x) (x + A 0) := by simpa using hφ.hasFDerivAt
  unfold gradient
  rw [show (fun h : ℂ => φ (x + A h)) = φ ∘ fun h => x + A h from rfl, (hφ'.comp (0 : ℂ) hA).fderiv]

private def kernelDiag (k : ℕ) : ℂ →L[ℝ] (Fin k → ℂ) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℂ

private def kernelSlot (k : ℕ) (l : Fin k) : ℂ →L[ℝ] (Fin k → ℂ) :=
  ContinuousLinearMap.single ℝ (fun _ : Fin k => ℂ) l

private theorem kernelCommonGrad_eq {k : ℕ} {f : (Fin k → ℂ) → ℝ} (hf : Differentiable ℝ f)
    (x : Fin k → ℂ) :
    kernelCommonGrad f x = (InnerProductSpace.toDual ℝ ℂ).symm ((fderiv ℝ f x).comp (kernelDiag k)) :=
  gradient_comp_affine (hf x) (kernelDiag k)

private theorem kernelSlotGrad_eq {k : ℕ} {f : (Fin k → ℂ) → ℝ} (hf : Differentiable ℝ f)
    (x : Fin k → ℂ) (l : Fin k) :
    kernelSlotGrad f x l = (InnerProductSpace.toDual ℝ ℂ).symm ((fderiv ℝ f x).comp (kernelSlot k l)) := by
  have he : (fun h : ℂ => f (x + Pi.single l h)) = fun h => f (x + kernelSlot k l h) := by
    funext h
    simp [kernelSlot]
  unfold kernelSlotGrad
  rw [he]
  exact gradient_comp_affine (hf x) (kernelSlot k l)

/-- A radius such that every tuple with a coordinate outside the ball lies
outside the topological support of the kernel. -/
private theorem kernel_support_radius {k : ℕ} {f : (Fin k → ℂ) → ℝ} (hc : HasCompactSupport f) :
    ∃ R : ℝ, ∀ (x : Fin k → ℂ) (j : Fin k), x j ∉ Metric.ball (0 : ℂ) R → x ∉ tsupport f := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨R + 1, fun x j hj hx => hj ?_⟩
  have hxR : ‖x‖ ≤ R := by simpa using hR hx
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_le_of_lt ((norm_le_pi_norm x j).trans hxR) (lt_add_one R)

private theorem kernelCommonGrad_eq_zero {k : ℕ} {f : (Fin k → ℂ) → ℝ} (hf : Differentiable ℝ f)
    {x : Fin k → ℂ} (hx : x ∉ tsupport f) : kernelCommonGrad f x = 0 := by
  have h0 : fderiv ℝ f x = 0 := notMem_support.mp fun h => hx (support_fderiv_subset ℝ h)
  rw [kernelCommonGrad_eq hf, h0, ContinuousLinearMap.zero_comp, map_zero]

private theorem kernelSlotGrad_eq_zero {k : ℕ} {f : (Fin k → ℂ) → ℝ} (hf : Differentiable ℝ f)
    {x : Fin k → ℂ} (hx : x ∉ tsupport f) (l : Fin k) : kernelSlotGrad f x l = 0 := by
  have h0 : fderiv ℝ f x = 0 := notMem_support.mp fun h => hx (support_fderiv_subset ℝ h)
  rw [kernelSlotGrad_eq hf, h0, ContinuousLinearMap.zero_comp, map_zero]

/-- Enumeration of the occurrences of a window by a representing tuple. -/
private def chartOccEmb {η : Conf} {B : Set ℂ} (hB : MeasurableSet B) {n : ℕ}
    {w : Fin n → ℂ} (hw : η.toMeasure.restrict B = Ginibre.Finite.conf w) : Fin n ↪ Occ η :=
  (Equiv.ofFiberEquiv (windowFiberEquiv hB hw)).toEmbedding.trans (Function.Embedding.subtype _)

private theorem chartOccEmb_position {η : Conf} {B : Set ℂ} (hB : MeasurableSet B) {n : ℕ}
    {w : Fin n → ℂ} (hw : η.toMeasure.restrict B = Ginibre.Finite.conf w) (j : Fin n) :
    (chartOccEmb hB hw j).1 = w j :=
  Equiv.ofFiberEquiv_map (windowFiberEquiv hB hw) j

private theorem chartOccEmb_surj {η : Conf} {B : Set ℂ} (hB : MeasurableSet B) {n : ℕ}
    {w : Fin n → ℂ} (hw : η.toMeasure.restrict B = Ginibre.Finite.conf w) (o : Occ η)
    (ho : o.1 ∈ B) : chartOccEmb hB hw ((Equiv.ofFiberEquiv (windowFiberEquiv hB hw)).symm ⟨o, ho⟩) = o := by
  change ((Equiv.ofFiberEquiv (windowFiberEquiv hB hw))
    ((Equiv.ofFiberEquiv (windowFiberEquiv hB hw)).symm ⟨o, ho⟩)).1 = o
  rw [Equiv.apply_symm_apply]

/-- Sums over ordered occurrence tuples of a functional vanishing off a window
are finite sums over the embeddings of the representing tuple. -/
private theorem occ_tsum_eq_chart_sum {η : Conf} {B : Set ℂ} (hB : MeasurableSet B) {n : ℕ}
    {w : Fin n → ℂ} (hw : η.toMeasure.restrict B = Ginibre.Finite.conf w) {k : ℕ}
    (F : (Fin k ↪ Occ η) → ℂ) (hF : ∀ i : Fin k ↪ Occ η, (∃ l, (i l).1 ∉ B) → F i = 0) :
    ∑' i, F i = ∑ a : Fin k ↪ Fin n, F (a.trans (chartOccEmb hB hw)) := by
  let ι : (Fin k ↪ Fin n) ↪ (Fin k ↪ Occ η) :=
    ⟨fun a => a.trans (chartOccEmb hB hw), by
      intro a b h
      apply Function.Embedding.ext
      intro j
      exact (chartOccEmb hB hw).injective (congrArg (fun g => g j) h)⟩
  have hzero : ∀ i ∉ range ι, F i = 0 := by
    intro i hi
    apply hF
    by_contra hall'
    have hall : ∀ l, (i l).1 ∈ B := fun l => not_not.mp (not_exists.mp hall' l)
    apply hi
    let e := Equiv.ofFiberEquiv (windowFiberEquiv hB hw)
    let a : Fin k ↪ Fin n := ⟨fun l => e.symm ⟨i l, hall l⟩, by
      intro l m hlm
      apply i.injective
      have := congrArg (fun x => (e x).1) hlm
      simpa only [Equiv.apply_symm_apply] using this⟩
    refine ⟨a, Function.Embedding.ext fun l => ?_⟩
    exact chartOccEmb_surj hB hw (i l) (hall l)
  calc
    _ = ∑' i : range ι, F i := by
      rw [tsum_subtype]
      apply tsum_congr
      intro i
      by_cases h : i ∈ range ι
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, hzero i h]
    _ = ∑' a, F (ι a) := ((Equiv.ofInjective ι ι.injective).tsum_eq _).symm
    _ = _ := tsum_fintype _

private def chartRead {k n : ℕ} (a : Fin k ↪ Fin n) : (Fin n → ℂ) →L[ℝ] (Fin k → ℂ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (a j)

/-- Gradient of the finite factorial chart along a linear displacement. -/
private theorem gradient_factorialTuple {k n : ℕ} {f : (Fin k → ℂ) → ℝ} (hf : Differentiable ℝ f)
    (w : Fin n → ℂ) (A : ℂ →L[ℝ] (Fin n → ℂ)) :
    gradient (fun h : ℂ => ∑ a : Fin k ↪ Fin n, f ((w + A h) ∘ a)) 0 =
      ∑ a : Fin k ↪ Fin n, (InnerProductSpace.toDual ℝ ℂ).symm
        ((fderiv ℝ f (w ∘ a)).comp ((chartRead a).comp A)) := by
  let Φ := fun y : Fin n → ℂ => ∑ a : Fin k ↪ Fin n, f (chartRead a y)
  have hd (a : Fin k ↪ Fin n) :
      HasFDerivAt (fun y => f (chartRead a y)) ((fderiv ℝ f (chartRead a w)).comp (chartRead a)) w :=
    ((hf (chartRead a w)).hasFDerivAt).comp w (chartRead a).hasFDerivAt
  have hΦ : HasFDerivAt Φ (∑ a : Fin k ↪ Fin n, (fderiv ℝ f (chartRead a w)).comp (chartRead a)) w :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => hd a
  have he : (fun h : ℂ => ∑ a : Fin k ↪ Fin n, f ((w + A h) ∘ a)) = fun h => Φ (w + A h) := rfl
  rw [he, gradient_comp_affine hΦ.differentiableAt, hΦ.fderiv, ContinuousLinearMap.finsetSum_comp, map_sum]
  rfl

/-- The common translation derivative of a smooth compact factorial statistic
is the occurrence sum of the diagonal kernel gradients. -/
theorem kinD_compactFactorial {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (η : Conf) :
    GinInst.kin.D (Palm.compactFactorialStatistic f) η = factorialCommonGrad f η := by
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  obtain ⟨R, hR⟩ := kernel_support_radius hc
  have hl : Ginibre.Core.IsLocal R (Palm.compactFactorialStatistic f) := fun ξ ξ' h =>
    Palm.compactFactorial_eq_of_restrict
      (fun x ⟨j, hj⟩ => image_eq_zero_of_notMem_tsupport (hR x j hj)) h
  obtain ⟨n, w, hw⟩ := Ginibre.Core.exists_tuple_restrict η 0 (R + 1)
  have hB : MeasurableSet (Metric.ball (0 : ℂ) (R + 1)) := measurableSet_ball
  have hshift := eventuallyEq_shift_tuple hl η hw
  have hgerm : (fun a : ℂ => Palm.compactFactorialStatistic f (GinInst.kin.shift a η)) =ᶠ[𝓝 (0 : ℂ)]
      fun h => ∑ a : Fin k ↪ Fin n, f ((w + kernelDiag n h) ∘ a) := by
    filter_upwards [hshift] with h hh
    rw [hh, Palm.compactFactorial_ofTuple]
    rfl
  unfold Ginibre.Static.Kinematics.D
  rw [hgerm.gradient_eq, gradient_factorialTuple hdf, factorialCommonGrad,
    occ_tsum_eq_chart_sum hB hw]
  · apply Finset.sum_congr rfl
    intro a _
    have ht : tuple η (a.trans (chartOccEmb hB hw)) = w ∘ a := by
      funext j
      exact chartOccEmb_position hB hw (a j)
    have hc' : (chartRead a).comp (kernelDiag n) = kernelDiag k := by
      ext h j
      rfl
    rw [ht, kernelCommonGrad_eq hdf, hc']
  · rintro i ⟨l, hl'⟩
    apply kernelCommonGrad_eq_zero hdf
    exact hR _ l fun h => hl' (Metric.ball_subset_ball (by linarith) h)

private theorem one_le_occ_count {η : Conf} (o : Occ η) : 1 ≤ η.toMeasure {o.1} := by
  rw [← mult_cast]
  have h : 1 ≤ mult η o.1 := Nat.zero_lt_of_lt o.2.isLt
  exact_mod_cast h

/-- The particle gradient of a smooth compact factorial statistic at an
occurrence `o` is the closed occurrence formula `factorialOccGrad`. -/
theorem kinGrad_compactFactorial {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (η : Conf) (o : Occ η) :
    GinInst.kin.grad (Palm.compactFactorialStatistic f) (η, o.1) = factorialOccGrad f η o := by
  classical
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  obtain ⟨R, hR⟩ := kernel_support_radius hc
  have hl : Ginibre.Core.IsLocal R (Palm.compactFactorialStatistic f) := fun ξ ξ' h =>
    Palm.compactFactorial_eq_of_restrict
      (fun x ⟨j, hj⟩ => image_eq_zero_of_notMem_tsupport (hR x j hj)) h
  obtain ⟨n, w, hw⟩ := Ginibre.Core.exists_tuple_restrict η 0 (R + 1)
  have hB : MeasurableSet (Metric.ball (0 : ℂ) (R + 1)) := measurableSet_ball
  have hzeroRHS : ∀ i : Fin k ↪ Occ η, (∃ l, (i l).1 ∉ Metric.ball (0 : ℂ) (R + 1)) →
      (∑ l : Fin k, if i l = o then kernelSlotGrad f (tuple η i) l else 0) = 0 := by
    rintro i ⟨l, hl'⟩
    apply Finset.sum_eq_zero
    intro m _
    split_ifs
    · exact kernelSlotGrad_eq_zero hdf
        (hR _ l fun h => hl' (Metric.ball_subset_ball (by linarith) h)) m
    · rfl
  by_cases ho : o.1 ∈ Metric.ball (0 : ℂ) (R + 1)
  · let j := (Equiv.ofFiberEquiv (windowFiberEquiv hB hw)).symm ⟨o, ho⟩
    have hj : chartOccEmb hB hw j = o := chartOccEmb_surj hB hw o ho
    have hwj : w j = o.1 := by rw [← chartOccEmb_position hB hw j, hj]
    have hmove : (fun h : ℂ => Palm.compactFactorialStatistic f (GinInst.kin.move (η, o.1) h)) =
        fun h => ∑ a : Fin k ↪ Fin n, f ((w + kernelSlot n j h) ∘ a) := by
      funext h
      refine (hl _ _ ?_).trans (Palm.compactFactorial_ofTuple f (w + kernelSlot n j h))
      have hr := congrArg (fun μ : Measure ℂ => μ.restrict (Metric.ball 0 R))
        (move_restrict_eq_tuple hw j h)
      rw [hwj] at hr
      simpa only [kernelSlot, ContinuousLinearMap.single_apply,
        Measure.restrict_restrict_of_subset (Metric.ball_subset_ball (by linarith : R ≤ R + 1))]
        using hr
    unfold Ginibre.Static.Kinematics.grad
    rw [hmove, gradient_factorialTuple hdf, factorialOccGrad, occ_tsum_eq_chart_sum hB hw _ hzeroRHS]
    apply Finset.sum_congr rfl
    intro a _
    have ht : tuple η (a.trans (chartOccEmb hB hw)) = w ∘ a :=
      funext fun m => chartOccEmb_position hB hw (a m)
    have hiff : ∀ l, (a.trans (chartOccEmb hB hw)) l = o ↔ a l = j := fun l => by
      rw [← hj]
      exact (chartOccEmb hB hw).injective.eq_iff
    rw [ht]
    by_cases hex : ∃ l, a l = j
    · obtain ⟨l, hl'⟩ := hex
      have hcomp : (chartRead a).comp (kernelSlot n j) = kernelSlot k l := by
        refine ContinuousLinearMap.ext fun h => funext fun m => ?_
        by_cases hm : m = l
        · subst hm
          simp [chartRead, kernelSlot, hl']
        · have ham : a m ≠ j := fun h' => hm (a.injective (h'.trans hl'.symm))
          simp [chartRead, kernelSlot, ham, hm]
      rw [hcomp, ← kernelSlotGrad_eq hdf, Finset.sum_eq_single l]
      · rw [ite_eq_left ((hiff l).mpr hl')]
      · intro m _ hm
        refine ite_eq_right ?_
        rw [hiff]
        exact fun h' => hm (a.injective (h'.trans hl'.symm))
      · simp
    · have hcomp : (chartRead a).comp (kernelSlot n j) = 0 := by
        refine ContinuousLinearMap.ext fun h => funext fun m => ?_
        have ham : a m ≠ j := fun h' => hex ⟨m, h'⟩
        simp [chartRead, kernelSlot, ham]
      rw [hcomp, ContinuousLinearMap.comp_zero, map_zero]
      symm
      apply Finset.sum_eq_zero
      intro m _
      refine ite_eq_right ?_
      rw [hiff]
      exact fun h' => hex ⟨m, h'⟩
  · rw [grad_eq_zero_outside hl η (one_le_occ_count o) ho, factorialOccGrad]
    symm
    refine (tsum_congr fun i => ?_).trans tsum_zero
    by_cases hex : ∃ l, i l = o
    · obtain ⟨l, hl'⟩ := hex
      exact hzeroRHS i ⟨l, by rw [hl']; exact ho⟩
    · exact Finset.sum_eq_zero fun m _ => ite_eq_right fun h => hex ⟨m, h⟩

/-- The common derivative is the occurrence sum of the particle gradients. -/
theorem factorialCommonGrad_eq_tsum_occ {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (η : Conf) :
    factorialCommonGrad f η = ∑' o : Occ η, factorialOccGrad f η o := by
  rw [← kinD_compactFactorial hf hc,
    Ginibre.Core.CoreSum.D_eq_tsum_grad_Csector (Palm.compactFactorial_mem_Csector hf hc)]
  exact tsum_congr fun o => kinGrad_compactFactorial hf hc η o

/-- Explicit `commonDer` and `occDer` of a compact factorial vector of the
relative sector graph: the common derivative is the occurrence sum of the
diagonal kernel gradients, and the occurrence derivative is the particle
gradient of the statistic. -/
theorem relDer_compactFactorial {u : RelDom} {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hu : RelativeForm.relativeForm.incl u =ᵐ[palmLaw] Palm.compactFactorialStatistic f) :
    (commonDer u : Conf → ℂ) =ᵐ[palmLaw] factorialCommonGrad f ∧
      (RelativeForm.occDer u : Conf × ℂ → ℂ) =ᵐ[GinInst.νs]
        GinInst.kin.grad (Palm.compactFactorialStatistic f) := by
  let h := Palm.compactFactorialMembership k f hf hc
  let hL : Ginibre.Static.IsL2 palmLaw GinInst.νs
      (GinInst.kin.trialOf (Palm.compactFactorialStatistic f)) := ⟨h.1.2.1, h.2, h.1.2.2⟩
  have huv : u = Palm.sectorVector h.1.1 hL := by
    apply RelativeForm.relativeForm.injective
    apply Lp.ext
    exact hu.trans (Palm.value_sectorVector_ae h.1.1 hL).symm
  have ht := Palm.triple_sectorVector h.1.1 hL
  subst huv
  constructor
  · have hd : commonDer (Palm.sectorVector h.1.1 hL) = hL.2.1.toLp _ :=
      congrArg (fun z => z.2.1) ht
    rw [hd]
    filter_upwards [hL.2.1.coeFn_toLp] with η hη
    rw [hη]
    exact kinD_compactFactorial hf hc η
  · have hz : RelativeForm.occDer (Palm.sectorVector h.1.1 hL) = hL.2.2.toLp _ :=
      congrArg (fun z => z.2.2) ht
    rw [hz]
    exact hL.2.2.coeFn_toLp

theorem commonDer_compactFactorial {u : RelDom} {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hu : RelativeForm.relativeForm.incl u =ᵐ[palmLaw] Palm.compactFactorialStatistic f) :
    (commonDer u : Conf → ℂ) =ᵐ[palmLaw] factorialCommonGrad f :=
  (relDer_compactFactorial hf hc hu).1

/-- Occurrence form of `occDer`: at `νs`-almost every marked configuration,
the derivative at any occurrence carrying the mark is `factorialOccGrad`. -/
theorem occDer_compactFactorial {u : RelDom} {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hu : RelativeForm.relativeForm.incl u =ᵐ[palmLaw] Palm.compactFactorialStatistic f) :
    ∀ᵐ q ∂GinInst.νs, ∀ o : Occ q.1, o.1 = q.2 →
      RelativeForm.occDer u q = factorialOccGrad f q.1 o := by
  filter_upwards [(relDer_compactFactorial hf hc hu).2] with q hq o ho
  rw [hq]
  obtain ⟨η, z⟩ := q
  change o.1 = z at ho
  rw [← ho]
  exact kinGrad_compactFactorial hf hc η o

/-- Integration against a configuration of a measurable function vanishing at
all but finitely many occurrences is the occurrence sum. -/
private theorem integral_toMeasure_eq_tsum_occ {η : Conf} {G : ℂ → ℝ} (hG : Measurable G)
    (s : Finset (Occ η)) (hs : ∀ o ∉ s, G o.1 = 0) :
    ∫ z, G z ∂η.toMeasure = ∑' o : Occ η, G o.1 := by
  rw [Ginibre.ConfSpace.Campbell.toMeasure_eq_sum]
  have hint : Integrable G (Measure.sum fun o : Occ η => Measure.dirac o.1) := by
    refine ⟨hG.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_sum_measure]
    simp only [lintegral_dirac]
    rw [tsum_eq_sum (s := s) (fun o ho => by simp [hs o ho])]
    exact ENNReal.sum_lt_top.mpr fun o _ => enorm_lt_top
  rw [integral_sum_measure hint]
  simp only [integral_dirac]

/-- Matching of the bracket density: for compact factorial vectors the slot
pairing `slotPair 0 0 u v` is, Palm-almost everywhere, the product of the
common gradients plus the occurrence sum of products of particle gradients. -/
theorem slotPair_compactFactorial {u v : RelDom} {k k' : ℕ}
    {f : (Fin k → ℂ) → ℝ} {f' : (Fin k' → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hu : RelativeForm.relativeForm.incl u =ᵐ[palmLaw] Palm.compactFactorialStatistic f)
    (hf' : ContDiff ℝ ∞ f') (hc' : HasCompactSupport f')
    (hv : RelativeForm.relativeForm.incl v =ᵐ[palmLaw] Palm.compactFactorialStatistic f') :
    slotPair 0 0 u v =ᵐ[palmLaw] fun η =>
      inner ℝ (factorialCommonGrad f η) (factorialCommonGrad f' η) +
        ∑' o : Occ η, inner ℝ (factorialOccGrad f η o) (factorialOccGrad f' η o) := by
  have hu' := relDer_compactFactorial hf hc hu
  have hv' := relDer_compactFactorial hf' hc' hv
  have hg := Palm.compactFactorial_mem_Csector hf hc
  have hg' := Palm.compactFactorial_mem_Csector hf' hc'
  have hocc : ∀ᵐ η ∂palmLaw, ∀ᵐ z ∂(Ginibre.ConfSpace.Campbell.confKernel η),
      RelativeForm.occDer u (η, z) = GinInst.kin.grad (Palm.compactFactorialStatistic f) (η, z) ∧
      RelativeForm.occDer v (η, z) = GinInst.kin.grad (Palm.compactFactorialStatistic f') (η, z) :=
    Measure.ae_ae_of_ae_compProd (hu'.2.and hv'.2)
  filter_upwards [hu'.1, hv'.1, hocc] with η h1 h2 h3
  rw [Ginibre.ConfSpace.Campbell.confKernel_apply] at h3
  unfold slotPair dSlot
  rw [h1, h2, zero_sub, zero_sub, inner_neg_neg]
  congr 1
  have hm : Measurable (fun z : ℂ => inner ℝ (GinInst.kin.grad (Palm.compactFactorialStatistic f) (η, z))
      (GinInst.kin.grad (Palm.compactFactorialStatistic f') (η, z))) :=
    ((UnmarkedCore.particleGrad_measurable hg).comp measurable_prodMk_left).inner
      ((UnmarkedCore.particleGrad_measurable hg').comp measurable_prodMk_left)
  obtain ⟨s, hs, -⟩ := Ginibre.Core.CoreSum.coreSum_Csector hg η
  have hcongr : (∫ z, inner ℝ (RelativeForm.occDer u (η, z)) (RelativeForm.occDer v (η, z))
        ∂η.toMeasure) =
      ∫ z, inner ℝ (GinInst.kin.grad (Palm.compactFactorialStatistic f) (η, z))
        (GinInst.kin.grad (Palm.compactFactorialStatistic f') (η, z)) ∂η.toMeasure :=
    integral_congr_ae (h3.mono fun z hz => by simp only [hz.1, hz.2])
  rw [hcongr, integral_toMeasure_eq_tsum_occ hm s fun o ho => by simp only [hs o ho, inner_zero_left]]
  exact tsum_congr fun o => by
    simp only [kinGrad_compactFactorial hf hc η o, kinGrad_compactFactorial hf' hc' η o]

/-- Matching of the Brownian cross density for a compact factorial vector. -/
theorem brownianDensity_compactFactorial (a : ℂ) {u : RelDom} {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hu : RelativeForm.relativeForm.incl u =ᵐ[palmLaw] Palm.compactFactorialStatistic f) :
    (fun η => -inner ℝ a (commonDer u η)) =ᵐ[palmLaw]
      fun η => -inner ℝ a (factorialCommonGrad f η) := by
  filter_upwards [commonDer_compactFactorial hf hc hu] with η h
  rw [h]

end FactorialDerivatives


section ChartGradients

open scoped ContDiff
open Ginibre.ConfSpace.Campbell (Occ tuple)

/-- A relatively compact open window such that a tuple with one coordinate
outside it lies outside the topological support of the kernel. -/
theorem compactKernel_supportWindow {k : ℕ} {f : (Fin k → ℂ) → ℝ} (hc : HasCompactSupport f) :
    ∃ U : Set ℂ, IsOpen U ∧ IsCompact (closure U) ∧
      ∀ (z : Fin k → ℂ) (j : Fin k), z j ∉ U → z ∉ tsupport f := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨Metric.ball 0 (R+1), Metric.isOpen_ball,
    (isCompact_closedBall (0:ℂ) (R+1)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall, ?_⟩
  intro z j hz hzs
  have hzR : ‖z‖ ≤ R := by simpa using hR hzs
  apply hz
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_le_of_lt ((norm_le_pi_norm z j).trans hzR) (lt_add_one R)

private theorem tsum_prefix_image_complex {α β : Type*} [Fintype α]
    (e : α ↪ β) (g : β → ℂ) (hzero : ∀ b ∉ range e, g b = 0) :
    (∑' b, g b) = ∑ a, g (e a) := by
  calc
    _ = ∑' b : range e, g b := by
      rw [tsum_subtype]
      apply tsum_congr
      intro b
      by_cases h : b ∈ range e
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, hzero b h]
    _ = ∑' a, g (e a) := ((Equiv.ofInjective e e.injective).tsum_eq _).symm
    _ = _ := tsum_fintype _

/-- Ordered tuples of the residual labels of a finite prefix, read as
ordered occurrence tuples of the tagged relative environment. -/
private def prefixOccTuple (w : PathLift.W) (tag N k : ℕ) (t : ℝ≥0)
    (a : Fin k ↪ ChartPrefixLabels tag N) : Fin k ↪ Occ (labelY tag t w.val) :=
  (Equiv.embeddingCongr (Equiv.refl (Fin k)) (chartResidualEquiv w tag t))
    (prefixTupleEmbedding tag N k a)

private theorem prefixOccTuple_tuple (w : PathLift.W) (tag N k : ℕ) (t : ℝ≥0)
    (a : Fin k ↪ ChartPrefixLabels tag N) :
    tuple (labelY tag t w.val) (prefixOccTuple w tag N k t a) =
      fun j => labelX (a j).1 t w.val - labelX tag t w.val := rfl

private theorem occ_tsum_eq_prefix_sum (w : PathLift.W) (tag N k : ℕ) (t : ℝ≥0) {U : Set ℂ}
    (F : (Fin k ↪ Occ (labelY tag t w.val)) → ℂ)
    (hF : ∀ I : Fin k ↪ Occ (labelY tag t w.val), (∃ l, (I l).1 ∉ U) → F I = 0)
    (hMiss : ∀ i ≥ N, chartRelativePosition tag i t w.val ∉ U) :
    ∑' I, F I = ∑ a : Fin k ↪ ChartPrefixLabels tag N, F (prefixOccTuple w tag N k t a) := by
  let ee : (Fin k ↪ ChartResidualLabels tag) ≃ (Fin k ↪ Occ (labelY tag t w.val)) :=
    Equiv.embeddingCongr (Equiv.refl (Fin k)) (chartResidualEquiv w tag t)
  rw [← ee.tsum_eq]
  refine tsum_prefix_image_complex (prefixTupleEmbedding tag N k) (fun b => F (ee b)) ?_
  intro b hb
  obtain ⟨j, hj⟩ := not_forall.mp (fun h => hb (mem_range_prefixTuple h))
  exact hF _ ⟨j, hMiss _ (le_of_not_gt hj)⟩

/-- Tag derivative of the finite chart: minus the common gradient of the
tagged relative environment, on a window that omitted labels miss. -/
theorem finiteFactorialChart_tagGrad {k : ℕ} {f : (Fin k → ℂ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : PathLift.W) (tag N : ℕ) (t : ℝ≥0) {U : Set ℂ}
    (hU : ∀ (z : Fin k → ℂ) (j : Fin k), z j ∉ U → z ∉ tsupport f)
    (hMiss : ∀ i ≥ N, chartRelativePosition tag i t w.val ∉ U) (a : ℂ) :
    fderiv ℝ (finiteFactorialChart f tag N) (labelX tag t w.val, fun i => labelX i t w.val) (a, 0) =
      -inner ℝ (factorialCommonGrad f (labelY tag t w.val)) a := by
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  rw [finiteFactorialChart_tagDerivative hdf, factorialCommonGrad,
    occ_tsum_eq_prefix_sum w tag N k t (fun I => kernelCommonGrad f (tuple (labelY tag t w.val) I))
      (fun I ⟨l, hl⟩ => kernelCommonGrad_eq_zero hdf (hU _ l hl))
      hMiss, sum_inner]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [prefixOccTuple_tuple, kernelCommonGrad_eq hdf, InnerProductSpace.toDual_symm_apply]
  rfl

/-- Slot derivative of the finite chart in the direction of one residual
label: the particle gradient at the corresponding occurrence. -/
theorem finiteFactorialChart_slotGrad {k : ℕ} {f : (Fin k → ℂ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : PathLift.W) (tag N : ℕ) (t : ℝ≥0) {U : Set ℂ}
    (hU : ∀ (z : Fin k → ℂ) (j : Fin k), z j ∉ U → z ∉ tsupport f)
    (hMiss : ∀ i ≥ N, chartRelativePosition tag i t w.val ∉ U)
    (i : ChartPrefixLabels tag N) (e : ℂ) :
    fderiv ℝ (finiteFactorialChart f tag N) (labelX tag t w.val, fun i => labelX i t w.val)
        (0, Pi.single i.1 e) =
      inner ℝ (factorialOccGrad f (labelY tag t w.val)
        (chartResidualEquiv w tag t (prefixLabelEmbedding tag N i))) e := by
  classical
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  let o := chartResidualEquiv w tag t (prefixLabelEmbedding tag N i)
  have hzero : ∀ I : Fin k ↪ Occ (labelY tag t w.val), (∃ l, (I l).1 ∉ U) →
      (∑ l : Fin k, if I l = o then kernelSlotGrad f (tuple (labelY tag t w.val) I) l else 0) = 0 := by
    rintro I ⟨l, hl⟩
    apply Finset.sum_eq_zero
    intro m _
    split_ifs
    · exact kernelSlotGrad_eq_zero hdf (hU _ l hl) m
    · rfl
  rw [finiteFactorialChart_derivative hdf, factorialOccGrad,
    occ_tsum_eq_prefix_sum w tag N k t _ hzero hMiss, sum_inner]
  apply Finset.sum_congr rfl
  intro b _
  have hiff : ∀ l, prefixOccTuple w tag N k t b l = o ↔ b l = i := fun l => by
    constructor
    · intro h
      exact (prefixLabelEmbedding tag N).injective ((chartResidualEquiv w tag t).injective h)
    · intro h
      simp only [o, ← h]
      rfl
  rw [prefixOccTuple_tuple, sum_inner]
  by_cases hex : ∃ l, b l = i
  · obtain ⟨l, hl⟩ := hex
    have hdir : (fun j => (Pi.single (M := fun _ : Fin N => ℂ) i.1 e) (b j).1 - (0 : ℂ)) =
        Pi.single l e := by
      funext j
      by_cases hj : j = l
      · subst hj
        simp [hl]
      · have hb : (b j).1 ≠ i.1 := fun h' => hj (b.injective (Subtype.ext h' |>.trans hl.symm))
        simp [hj, hb]
    rw [hdir, Finset.sum_eq_single l]
    · rw [ite_eq_left ((hiff l).mpr hl), kernelSlotGrad_eq hdf, InnerProductSpace.toDual_symm_apply]
      simp [kernelSlot]
    · intro m _ hm
      rw [ite_eq_right ?_, inner_zero_left]
      rw [hiff]
      exact fun h' => hm (b.injective (h'.trans hl.symm))
    · simp
  · have hdir : (fun j => (Pi.single (M := fun _ : Fin N => ℂ) i.1 e) (b j).1 - (0 : ℂ)) = 0 := by
      funext j
      have hb : (b j).1 ≠ i.1 := fun h' => hex ⟨j, Subtype.ext h'⟩
      simp [hb]
    rw [hdir, map_zero]
    symm
    apply Finset.sum_eq_zero
    intro m _
    rw [ite_eq_right ?_, inner_zero_left]
    rw [hiff]
    exact fun h' => hex ⟨m, h'⟩

/-- Along counted laboratory paths, for every bounded horizon and all large
prefixes, the tag derivative of the finite chart is minus the common
gradient of the rooted environment. -/
theorem countedChart_tagGrad {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∀ᵐ p ∂countedChartLaw, ∀ T : ℝ≥0, ∀ᶠ N : ℕ in atTop, ∀ t : ℝ≥0, t < T → ∀ a : ℂ,
      fderiv ℝ (finiteFactorialChart f p.1 N) (labelX p.1 t p.2, fun i => labelX i t p.2) (a, 0) =
        -inner ℝ (factorialCommonGrad f (Y t (countedChartPath p))) a := by
  obtain ⟨U, _hU, hUc, hf0⟩ := compactKernel_supportWindow hc
  filter_upwards [countedChartLaw_ae_lawful, countedChartPath_physicalEval] with p hp hev
  intro T
  filter_upwards [chartPrefixStop_eventually_horizon ⟨p.2,hp⟩ p.1 hUc T] with N hN t ht a
  have hY : Y t (countedChartPath p) = labelY p.1 t p.2 := by
    change (countedChartPath p t).2 = _
    rw [(hev t).1]
  rw [hY]
  refine finiteFactorialChart_tagGrad hf ⟨p.2,hp⟩ p.1 N t hf0 (fun i hi => ?_) a
  have hlt : (t : WithTop ℝ≥0) < chartPrefixStop p.1 N U T p.2 := by
    rw [hN]
    exact_mod_cast ht
  exact chartPrefixStop_excludes p.1 N U hlt hi

end ChartGradients

section ExplicitChartCovariation

open scoped ContDiff
open Ginibre.ConfSpace.Campbell (Occ)
open private measurable_gradient_family from Ginibre.Core.Guard

/-- The closed bracket density of two compact factorial statistics. -/
def factorialSlotDensity {k k' : ℕ} (f : (Fin k → ℂ) → ℝ) (f' : (Fin k' → ℂ) → ℝ)
    (η : Conf) : ℝ :=
  inner ℝ (factorialCommonGrad f η) (factorialCommonGrad f' η) +
    ∑' o : Occ η, inner ℝ (factorialOccGrad f η o) (factorialOccGrad f' η o)

private theorem measurable_kinD_Csector {g : Conf → ℝ} (hg : g ∈ Ginibre.Core.Csector) :
    Measurable (GinInst.kin.D g) :=
  measurable_gradient_family (f := fun η h => g (GinInst.kin.shift h η))
    (fun h => hg.1.comp (GinibrePalm.measurable_shift h))
    (Ginibre.Static.Kinematics.hasGradientAt_D (Ginibre.Core.guard_kin_Csector hg))

theorem measurable_factorialCommonGrad {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Measurable (factorialCommonGrad f) := by
  have he : factorialCommonGrad f = GinInst.kin.D (Palm.compactFactorialStatistic f) :=
    funext fun η => (kinD_compactFactorial hf hc η).symm
  rw [he]
  exact measurable_kinD_Csector (Palm.compactFactorial_mem_Csector hf hc)

private theorem factorialSlotDensity_eq {k k' : ℕ} {f : (Fin k → ℂ) → ℝ} {f' : (Fin k' → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hf' : ContDiff ℝ ∞ f') (hc' : HasCompactSupport f') (η : Conf) :
    factorialSlotDensity f f' η =
      inner ℝ (GinInst.kin.D (Palm.compactFactorialStatistic f) η)
          (GinInst.kin.D (Palm.compactFactorialStatistic f') η) +
        ∫ z, inner ℝ (GinInst.kin.grad (Palm.compactFactorialStatistic f) (η, z))
          (GinInst.kin.grad (Palm.compactFactorialStatistic f') (η, z))
          ∂(Ginibre.ConfSpace.Campbell.confKernel η) := by
  have hg := Palm.compactFactorial_mem_Csector hf hc
  have hg' := Palm.compactFactorial_mem_Csector hf' hc'
  have hm : Measurable (fun z : ℂ => inner ℝ (GinInst.kin.grad (Palm.compactFactorialStatistic f) (η, z))
      (GinInst.kin.grad (Palm.compactFactorialStatistic f') (η, z))) :=
    ((UnmarkedCore.particleGrad_measurable hg).comp measurable_prodMk_left).inner
      ((UnmarkedCore.particleGrad_measurable hg').comp measurable_prodMk_left)
  obtain ⟨s, hs, -⟩ := Ginibre.Core.CoreSum.coreSum_Csector hg η
  rw [Ginibre.ConfSpace.Campbell.confKernel_apply,
    integral_toMeasure_eq_tsum_occ hm s fun o ho => by simp only [hs o ho, inner_zero_left],
    kinD_compactFactorial hf hc, kinD_compactFactorial hf' hc', factorialSlotDensity]
  congr 1
  exact tsum_congr fun o => by
    simp only [kinGrad_compactFactorial hf hc η o, kinGrad_compactFactorial hf' hc' η o]

theorem measurable_factorialSlotDensity {k k' : ℕ} {f : (Fin k → ℂ) → ℝ} {f' : (Fin k' → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hf' : ContDiff ℝ ∞ f') (hc' : HasCompactSupport f') :
    Measurable (factorialSlotDensity f f') := by
  have hg := Palm.compactFactorial_mem_Csector hf hc
  have hg' := Palm.compactFactorial_mem_Csector hf' hc'
  rw [show factorialSlotDensity f f' = _ from funext (factorialSlotDensity_eq hf hc hf' hc')]
  have hG : Measurable (fun q : Conf × ℂ => inner ℝ (GinInst.kin.grad (Palm.compactFactorialStatistic f) q)
      (GinInst.kin.grad (Palm.compactFactorialStatistic f') q)) :=
    (UnmarkedCore.particleGrad_measurable hg).inner (UnmarkedCore.particleGrad_measurable hg')
  exact ((measurable_kinD_Csector hg).inner (measurable_kinD_Csector hg')).add
    (hG.stronglyMeasurable.integral_kernel_prod_right'
      (κ := Ginibre.ConfSpace.Campbell.confKernel)).measurable

/-- The chart covariation with the closed densities of the compact factorial
statistics: no relative-form vector and no quasi-continuous representative
appear. This is the remaining stochastic-calculus content. -/
def ExplicitChartCovariation : Prop :=
  (∀ (k k' : ℕ) (f : (Fin k → ℂ) → ℝ) (f' : (Fin k' → ℂ) → ℝ),
    ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ f' → HasCompactSupport f' →
    SegmentCovariationRep (fun r w => Palm.compactFactorialStatistic f (Y r w))
      (fun r w => Palm.compactFactorialStatistic f' (Y r w)) (factorialSlotDensity f f')) ∧
  ∀ (a : ℂ) (k : ℕ) (f : (Fin k → ℂ) → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
    SegmentCovariationRep (bProj a) (fun r w => Palm.compactFactorialStatistic f (Y r w))
      (fun η => -inner ℝ a (factorialCommonGrad f η))

theorem statisticChartCovariation_of_explicit (h : ExplicitChartCovariation) :
    StatisticChartCovariation := by
  constructor
  · intro u v k k' f f' hf hc hu hf' hc' hv
    exact segmentCovariationRep_congr_density (measurable_factorialSlotDensity hf hc hf' hc')
      (slotPair_measurable 0 0 u v) (slotPair_compactFactorial hf hc hu hf' hc' hv).symm
      (h.1 k k' f f' hf hc hf' hc')
  · intro a u k f hf hc hu
    exact segmentCovariationRep_congr_density
      ((measurable_const.inner (𝕜 := ℝ) (measurable_factorialCommonGrad hf hc)).neg)
      ((measurable_const.inner (𝕜 := ℝ) (Lp.stronglyMeasurable (commonDer u)).measurable).neg)
      (brownianDensity_compactFactorial a hf hc hu).symm (h.2 a k f hf hc)

theorem mixedBracket_of_explicitChartCovariation (h : ExplicitChartCovariation) : MixedBracket :=
  mixedBracket_of_statisticChartCovariation (statisticChartCovariation_of_explicit h)

/-- Remaining bundle with the closed-density chart covariation. -/
def H1ExplicitChartRemaining : Prop := ExplicitChartCovariation ∧ P7

/-- Reduction only (not the final `P7 → H1` endpoint):
`ExplicitChartCovariation` remains an open named Prop. -/
theorem h1_of_explicitChartRemaining (h : H1ExplicitChartRemaining) : H1 :=
  h1_of_statisticChartRemaining ⟨statisticChartCovariation_of_explicit h.1, h.2⟩

end ExplicitChartCovariation

section FiniteChartReduction

open scoped ContDiff
open Ginibre.ConfSpace.Campbell (Occ tuple)
open Ginibre.Fluct.RelativeDynkin (history)

/-- Finite labelled chart coordinates of a counted laboratory path: the
position of the carried tag and the positions of the first `N` labels. -/
def chartPoint (N : ℕ) (r : ℝ≥0) (p : ℕ × ConfigPath) : ℂ × (Fin N → ℂ) :=
  (labelX p.1 r p.2, fun i => labelX i r p.2)

/-- Gradient of a finite chart function in the tag coordinate. -/
def chartTagGrad {N : ℕ} (F : ℂ × (Fin N → ℂ) → ℝ) (z : ℂ × (Fin N → ℂ)) : ℂ :=
  (InnerProductSpace.toDual ℝ ℂ).symm
    ((fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ ℂ (Fin N → ℂ)))

/-- Gradient of a finite chart function in the coordinate of label `i`. -/
def chartSlotGrad {N : ℕ} (F : ℂ × (Fin N → ℂ) → ℝ) (z : ℂ × (Fin N → ℂ)) (i : Fin N) : ℂ :=
  (InnerProductSpace.toDual ℝ ℂ).symm
    ((fderiv ℝ F z).comp ((ContinuousLinearMap.inr ℝ ℂ (Fin N → ℂ)).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin N => ℂ) i)))

/-- Euclidean product of the coordinate gradients of two finite chart functions. -/
def chartDensity {N : ℕ} (F G : ℂ × (Fin N → ℂ) → ℝ) (z : ℂ × (Fin N → ℂ)) : ℝ :=
  inner ℝ (chartTagGrad F z) (chartTagGrad G z) +
    ∑ i : Fin N, inner ℝ (chartSlotGrad F z i) (chartSlotGrad G z i)

/-- Dyadic segment covariation of two processes on counted laboratory paths. -/
def countedSegmentCovariation (A B : ℝ≥0 → ℕ × ConfigPath → ℝ) (s t : ℝ≥0) (n : ℕ)
    (p : ℕ × ConfigPath) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n),
    (A (segmentTime s t n (k+1)) p - A (segmentTime s t n k) p) *
    (B (segmentTime s t n (k+1)) p - B (segmentTime s t n k) p)

/-- Time integral of a density process on counted laboratory paths. -/
def countedTimeDensity (G : ℝ≥0 → ℕ × ConfigPath → ℝ) (t : ℝ≥0) (p : ℕ × ConfigPath) : ℝ :=
  ∫ r in (0 : ℝ)..(t : ℝ), G r.toNNReal p

/-- Convergence in probability, under the counted laboratory law, of the
dyadic segment covariations to the time integral of the density. -/
def CountedSegmentRep (A B G : ℝ≥0 → ℕ × ConfigPath → ℝ) : Prop :=
  ∀ s t : ℝ≥0, s ≤ t → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => countedChartLaw {p | ε < |countedSegmentCovariation A B s t n p -
      (countedTimeDensity G t p - countedTimeDensity G s p)|}) atTop (𝓝 0)

theorem segmentTime_le_end {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) {k : ℕ} (hk : k ≤ 2^n) :
    segmentTime s t n k ≤ t :=
  (segmentTime_mono s t n hk).trans_eq (segmentTime_end hst n)

private theorem nullMeasurableSet_root_of_ambient {S : Set JointPath}
    (h : MeasurableSet[ambient root] S) : NullMeasurableSet S root := by
  obtain ⟨u, hu, hSu⟩ := h
  exact hu.nullMeasurableSet.congr hSu.symm

private theorem segmentEvent_nullMeasurable {M M' : RealProcess} {g : Conf → ℝ}
    (hM : ∀ r, Measurable (M r)) (hM' : ∀ r, Measurable (M' r)) (hg : Measurable g)
    (s t : ℝ≥0) (n : ℕ) (ε : ℝ) :
    NullMeasurableSet {w | ε < |segmentCovariation M M' s t n w -
      (timeDensity g t w - timeDensity g s w)|} root := by
  apply nullMeasurableSet_root_of_ambient
  let _ : MeasurableSpace JointPath := ambient root
  have hA (r : ℝ≥0) : Measurable (M r) := (hM r).mono le_eventuallyMeasurableSpace le_rfl
  have hA' (r : ℝ≥0) : Measurable (M' r) := (hM' r).mono le_eventuallyMeasurableSpace le_rfl
  have hT (q : ℝ≥0) : Measurable (timeDensity g q) :=
    (timeDensity_history hg q).mono (history.le q) le_rfl
  have hF : Measurable (fun w => |segmentCovariation M M' s t n w -
      (timeDensity g t w - timeDensity g s w)|) := by
    refine Measurable.abs (Measurable.sub ?_ ((hT t).sub (hT s)))
    exact Finset.measurable_sum _ fun k _ => ((hA _).sub (hA _)).mul ((hA' _).sub (hA' _))
  exact measurableSet_lt measurable_const hF

/-- Transfer of a segment covariation from finite counted charts to the rooted
law. The charts must agree with the rooted processes off bad events whose
counted mass vanishes as the chart grows; the agreement is required only up
to the horizon of the bad event. -/
theorem segmentCovariationRep_of_counted {M M' : RealProcess} {g : Conf → ℝ}
    (hM : ∀ r, Measurable (M r)) (hM' : ∀ r, Measurable (M' r)) (hg : Measurable g)
    {A B G : ℕ → ℝ≥0 → ℕ × ConfigPath → ℝ} {bad : ℕ → ℝ≥0 → Set (ℕ × ConfigPath)}
    (hbad : ∀ T, Tendsto (fun N => countedChartLaw (bad N T)) atTop (𝓝 0))
    (hagree : ∀ N T, ∀ᵐ p ∂countedChartLaw, p ∉ bad N T → ∀ r ≤ T,
      M r (countedChartPath p) = A N r p ∧ M' r (countedChartPath p) = B N r p ∧
        g (Y r (countedChartPath p)) = G N r p)
    (hrep : ∀ N, CountedSegmentRep (A N) (B N) (G N)) :
    SegmentCovariationRep M M' g := by
  intro s t hst ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_nhds_zero.mp (hbad t) (δ/2) hδ2).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (hrep N s t hst ε hε) (δ/2) hδ2] with n hn
  let S := {w | ε < |segmentCovariation M M' s t n w - (timeDensity g t w - timeDensity g s w)|}
  let C := {p | ε < |countedSegmentCovariation (A N) (B N) s t n p -
    (countedTimeDensity (G N) t p - countedTimeDensity (G N) s p)|}
  let Z := {p : ℕ × ConfigPath | ¬ (p ∉ bad N t → ∀ r ≤ t,
    M r (countedChartPath p) = A N r p ∧ M' r (countedChartPath p) = B N r p ∧
      g (Y r (countedChartPath p)) = G N r p)}
  have hZ0 : countedChartLaw Z = 0 := ae_iff.mp (hagree N t)
  have hsub : countedChartPath ⁻¹' S ⊆ (C ∪ bad N t) ∪ Z := by
    intro p hp
    by_cases hpZ : p ∈ Z
    · exact Or.inr hpZ
    by_cases hpb : p ∈ bad N t
    · exact Or.inl (Or.inr hpb)
    left; left
    have hgood := (not_not.mp hpZ) hpb
    have hcov : segmentCovariation M M' s t n (countedChartPath p) =
        countedSegmentCovariation (A N) (B N) s t n p := by
      unfold segmentCovariation countedSegmentCovariation
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [(hgood _ (segmentTime_le_end hst n hk')).1, (hgood _ (segmentTime_le_end hst n hk'.le)).1,
        (hgood _ (segmentTime_le_end hst n hk')).2.1,
        (hgood _ (segmentTime_le_end hst n hk'.le)).2.1]
    have hdens (q : ℝ≥0) (hq : q ≤ t) :
        timeDensity g q (countedChartPath p) = countedTimeDensity (G N) q p := by
      unfold timeDensity countedTimeDensity
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le q.coe_nonneg] at hr
      exact (hgood _ ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hq)).2.2
    change ε < |_| at hp
    change ε < |_|
    rw [← hcov, ← hdens t le_rfl, ← hdens s hst]
    exact hp
  calc root S = countedChartLaw (countedChartPath ⁻¹' S) :=
        (countedChartPath_preserving.measure_preimage
          (segmentEvent_nullMeasurable hM hM' hg s t n ε)).symm
    _ ≤ countedChartLaw ((C ∪ bad N t) ∪ Z) := measure_mono hsub
    _ ≤ countedChartLaw (C ∪ bad N t) + countedChartLaw Z := measure_union_le _ _
    _ ≤ (countedChartLaw C + countedChartLaw (bad N t)) + 0 := by
        rw [hZ0]
        gcongr
        exact measure_union_le _ _
    _ ≤ δ/2 + δ/2 + 0 := by gcongr
    _ = δ := by rw [add_zero, ENNReal.add_halves]

/-- Counted paths on which some label beyond the prefix visits the window
at a rational time up to one unit past the horizon. -/
def chartWindowBad (U : Set ℂ) (N : ℕ) (T : ℝ≥0) : Set (ℕ × ConfigPath) :=
  ⋃ q : ℚ, ⋃ i : ℕ, {p | ((q : ℝ).toNNReal) ≤ T + 1 ∧ N ≤ i ∧
    chartRelativePosition p.1 i ((q : ℝ).toNNReal) p.2 ∈ U}

theorem measurableSet_chartWindowBad {U : Set ℂ} (hU : IsOpen U) (N : ℕ) (T : ℝ≥0) :
    MeasurableSet (chartWindowBad U N T) := by
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun i => ?_
  have hm : Measurable (fun p : ℕ × ConfigPath =>
      chartRelativePosition p.1 i ((q : ℝ).toNNReal) p.2) := by
    apply measurable_from_prod_countable_right
    intro j
    change Measurable (fun w => labelX i ((q : ℝ).toNNReal) w - labelX j ((q : ℝ).toNNReal) w)
    exact ((LabelOccupation.measurable_labelX i).comp (measurable_const.prodMk measurable_id)).sub
      ((LabelOccupation.measurable_labelX j).comp (measurable_const.prodMk measurable_id))
  exact measurableSet_setOfPred.mpr (measurable_const.and (measurable_const.and
    (measurableSet_setOfPred.mp (hm hU.measurableSet))))

theorem chartWindowBad_antitone (U : Set ℂ) (T : ℝ≥0) :
    Antitone (fun N => chartWindowBad U N T) :=
  fun _ _ hNM => iUnion_mono fun _ => iUnion_mono fun _ => fun _ hp =>
    ⟨hp.1, hNM.trans hp.2.1, hp.2.2⟩

theorem countedChartLaw_univ : countedChartLaw univ = 1 := by
  have h := countedChartPath_preserving.measure_preimage (s := univ)
    MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at h
  rw [h]
  exact measure_univ

/-- The bad chart events have vanishing counted mass as the prefix grows. -/
theorem countedChartLaw_chartWindowBad_tendsto {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (T : ℝ≥0) :
    Tendsto (fun N => countedChartLaw (chartWindowBad U N T)) atTop (𝓝 0) := by
  have hne : countedChartLaw (chartWindowBad U 0 T) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [countedChartLaw_univ]; exact ENNReal.one_ne_top)
      (measure_mono (subset_univ _))
  have hlim := tendsto_measure_iInter_atTop (μ := countedChartLaw)
    (fun N => (measurableSet_chartWindowBad hU N T).nullMeasurableSet)
    (chartWindowBad_antitone U T) ⟨0, hne⟩
  have h0 : countedChartLaw (⋂ N, chartWindowBad U N T) = 0 := by
    apply measure_mono_null _ (ae_iff.mp countedChartLaw_ae_lawful)
    intro p hp hw
    obtain ⟨N0, hN0⟩ := finite_label_prefix_on_relative_window ⟨p.2, hw⟩ p.1 (T+1) hUc
    obtain ⟨q, hq⟩ := mem_iUnion.mp (mem_iInter.mp hp N0)
    obtain ⟨i, hq, hi, hpos⟩ := mem_iUnion.mp hq
    let w : PathLift.W := ⟨p.2, hw⟩
    have hpos' : chartRelativePosition p.1 i ((q : ℝ).toNNReal) w.val ∈ U := hpos
    have hin : PathLift.lpath w ((q : ℝ).toNNReal) i -
        PathLift.lpath w ((q : ℝ).toNNReal) p.1 ∈ closure U := by
      apply subset_closure
      simpa only [chartRelativePosition, labelX, PathLift.extend_coe] using hpos'
    have := hN0 _ ⟨zero_le, hq⟩ i hin
    omega
  rw [h0] at hlim
  exact hlim

/-- Off the bad event every label beyond the prefix misses the window at
every real time up to the horizon. -/
theorem chartWindowBad_miss {U : Set ℂ} (hU : IsOpen U) {N : ℕ} {T : ℝ≥0}
    {p : ℕ × ConfigPath} (hp : p ∉ chartWindowBad U N T) {r : ℝ≥0} (hr : r ≤ T) :
    ∀ i ≥ N, chartRelativePosition p.1 i r p.2 ∉ U := by
  intro i hi hu
  let O : Set ℝ≥0 := Iio (T+1) ∩ (fun s => chartRelativePosition p.1 i s p.2) ⁻¹' U
  have hO : IsOpen O :=
    isOpen_Iio.inter (hU.preimage (chartRelativePosition_continuous p.1 i p.2))
  obtain ⟨q, hq⟩ := chartRationalTime_dense.exists_mem_open hO
    ⟨r, lt_of_le_of_lt hr (lt_add_one T), hu⟩
  exact hp (mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨i, le_of_lt hq.1, hi, hq.2⟩⟩)

end FiniteChartReduction

section FiniteChartDensity

open scoped ContDiff
open Ginibre.ConfSpace.Campbell (Occ tuple)

/-- A common window for two compactly supported tuple kernels. -/
theorem compactKernel_pairWindow {k k' : ℕ} {f : (Fin k → ℂ) → ℝ} {f' : (Fin k' → ℂ) → ℝ}
    (hc : HasCompactSupport f) (hc' : HasCompactSupport f') :
    ∃ U : Set ℂ, IsOpen U ∧ IsCompact (closure U) ∧
      (∀ (z : Fin k → ℂ) (j : Fin k), z j ∉ U → z ∉ tsupport f) ∧
      (∀ (z : Fin k' → ℂ) (j : Fin k'), z j ∉ U → z ∉ tsupport f') := by
  obtain ⟨U, hU, hUc, hf⟩ := compactKernel_supportWindow hc
  obtain ⟨U', hU', hUc', hf'⟩ := compactKernel_supportWindow hc'
  refine ⟨U ∪ U', hU.union hU', by rw [closure_union]; exact hUc.union hUc',
    fun z j hz => hf z j (fun h => hz (Or.inl h)), fun z j hz => hf' z j (fun h => hz (Or.inr h))⟩

theorem chartTagGrad_finiteFactorialChart {k : ℕ} {f : (Fin k → ℂ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : PathLift.W) (tag N : ℕ) (t : ℝ≥0) {U : Set ℂ}
    (hU : ∀ (z : Fin k → ℂ) (j : Fin k), z j ∉ U → z ∉ tsupport f)
    (hMiss : ∀ i ≥ N, chartRelativePosition tag i t w.val ∉ U) :
    chartTagGrad (finiteFactorialChart f tag N) (labelX tag t w.val, fun i => labelX i t w.val) =
      -factorialCommonGrad f (labelY tag t w.val) := by
  apply ext_inner_right ℝ
  intro a
  rw [chartTagGrad, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, finiteFactorialChart_tagGrad hf w tag N t hU hMiss a,
    inner_neg_left]

theorem chartSlotGrad_finiteFactorialChart {k : ℕ} {f : (Fin k → ℂ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : PathLift.W) (tag N : ℕ) (t : ℝ≥0) {U : Set ℂ}
    (hU : ∀ (z : Fin k → ℂ) (j : Fin k), z j ∉ U → z ∉ tsupport f)
    (hMiss : ∀ i ≥ N, chartRelativePosition tag i t w.val ∉ U) (i : ChartPrefixLabels tag N) :
    chartSlotGrad (finiteFactorialChart f tag N) (labelX tag t w.val, fun i => labelX i t w.val) i.1 =
      factorialOccGrad f (labelY tag t w.val)
        (chartResidualEquiv w tag t (prefixLabelEmbedding tag N i)) := by
  apply ext_inner_right ℝ
  intro e
  rw [chartSlotGrad, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  exact finiteFactorialChart_slotGrad hf w tag N t hU hMiss i e

private theorem chartSlotGrad_finiteFactorialChart_tag {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : Differentiable ℝ f) (tag N : ℕ) (z : ℂ × (Fin N → ℂ)) (i : Fin N) (hi : i.val = tag) :
    chartSlotGrad (finiteFactorialChart f tag N) z i = 0 := by
  classical
  apply ext_inner_right ℝ
  intro e
  rw [chartSlotGrad, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, inner_zero_left,
    finiteFactorialChart_derivative hf]
  apply Finset.sum_eq_zero
  intro b _
  have hdir : (fun j => ((0 : ℂ), (ContinuousLinearMap.single ℝ (fun _ : Fin N => ℂ) i) e).2 (b j).1 -
      ((0 : ℂ), (ContinuousLinearMap.single ℝ (fun _ : Fin N => ℂ) i) e).1) = 0 := by
    funext j
    have hb : (b j).1 ≠ i := fun h => (b j).2 (by rw [h, hi])
    simp [hb]
  rw [hdir, map_zero]

private theorem factorialOccGrad_eq_zero_of_notMem {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : Differentiable ℝ f) {U : Set ℂ}
    (hU : ∀ (z : Fin k → ℂ) (j : Fin k), z j ∉ U → z ∉ tsupport f)
    (η : Conf) (o : Occ η) (ho : o.1 ∉ U) : factorialOccGrad f η o = 0 := by
  classical
  rw [factorialOccGrad]
  refine (tsum_congr fun I => ?_).trans tsum_zero
  apply Finset.sum_eq_zero
  intro l _
  split_ifs with h
  · exact kernelSlotGrad_eq_zero hf (hU _ l (by change (I l).1 ∉ U; rw [h]; exact ho)) l
  · rfl

/-- On a window that omitted labels miss, the Euclidean product of the
coordinate gradients of two finite factorial charts is the closed bracket
density of the rooted environment. -/
theorem chartDensity_finiteFactorialChart {k k' : ℕ} {f : (Fin k → ℂ) → ℝ}
    {f' : (Fin k' → ℂ) → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f')
    (w : PathLift.W) (tag N : ℕ) (t : ℝ≥0) {U : Set ℂ}
    (hU : ∀ (z : Fin k → ℂ) (j : Fin k), z j ∉ U → z ∉ tsupport f)
    (hU' : ∀ (z : Fin k' → ℂ) (j : Fin k'), z j ∉ U → z ∉ tsupport f')
    (hMiss : ∀ i ≥ N, chartRelativePosition tag i t w.val ∉ U) :
    chartDensity (finiteFactorialChart f tag N) (finiteFactorialChart f' tag N)
        (labelX tag t w.val, fun i => labelX i t w.val) =
      factorialSlotDensity f f' (labelY tag t w.val) := by
  classical
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  have hdf' : Differentiable ℝ f' := hf'.differentiable (by simp)
  let z : ℂ × (Fin N → ℂ) := (labelX tag t w.val, fun i => labelX i t w.val)
  let e := chartResidualEquiv w tag t
  rw [chartDensity, factorialSlotDensity, chartTagGrad_finiteFactorialChart hf w tag N t hU hMiss,
    chartTagGrad_finiteFactorialChart hf' w tag N t hU' hMiss, inner_neg_neg]
  congr 1
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i : Fin N => i.val ≠ tag)]
  have h2 : ∑ i : {i : Fin N // ¬ i.val ≠ tag},
      inner ℝ (chartSlotGrad (finiteFactorialChart f tag N) z i)
        (chartSlotGrad (finiteFactorialChart f' tag N) z i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [chartSlotGrad_finiteFactorialChart_tag hdf tag N z i (not_not.mp i.2), inner_zero_left]
  rw [h2, add_zero, ← e.tsum_eq, tsum_prefix_image (prefixLabelEmbedding tag N)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [chartSlotGrad_finiteFactorialChart hf w tag N t hU hMiss i,
      chartSlotGrad_finiteFactorialChart hf' w tag N t hU' hMiss i]
  · intro b hb
    have hbN : N ≤ b.1 := by
      by_contra h
      exact hb ⟨⟨⟨b.1, by omega⟩, b.2⟩, rfl⟩
    have ho : (e b).1 ∉ U := by
      rw [chartResidualEquiv_position]
      exact hMiss _ hbN
    rw [factorialOccGrad_eq_zero_of_notMem hdf hU _ (e b) ho, inner_zero_left]

end FiniteChartDensity

section FiniteChartCovariation

open scoped ContDiff

/-- The remaining chart covariation stated purely on finite labelled charts
under the counted laboratory law, for every fixed prefix length `N` and with
no stopping: the dyadic covariations of the finite factorial charts (and of
the tag Brownian projection against a chart) converge in probability to the
time integral of the Euclidean product of their coordinate gradients. No
configuration-space object, relative-form vector or Palm density occurs. -/
def FiniteChartCovariation : Prop :=
  (∀ (k k' : ℕ) (f : (Fin k → ℂ) → ℝ) (f' : (Fin k' → ℂ) → ℝ),
    ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ f' → HasCompactSupport f' →
    ∀ N : ℕ, CountedSegmentRep
      (fun r p => finiteFactorialChart f p.1 N (chartPoint N r p))
      (fun r p => finiteFactorialChart f' p.1 N (chartPoint N r p))
      (fun r p => chartDensity (finiteFactorialChart f p.1 N) (finiteFactorialChart f' p.1 N)
        (chartPoint N r p))) ∧
  ∀ (a : ℂ) (k : ℕ) (f : (Fin k → ℂ) → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
    ∀ N : ℕ, CountedSegmentRep
      (fun r p => inner ℝ a (RootedSDE.BLabel p.1 r p.2))
      (fun r p => finiteFactorialChart f p.1 N (chartPoint N r p))
      (fun r p => inner ℝ a (chartTagGrad (finiteFactorialChart f p.1 N) (chartPoint N r p)))

private theorem measurable_statistic_path {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (r : ℝ≥0) :
    Measurable (fun w : JointPath => Palm.compactFactorialStatistic f (Y r w)) :=
  (Palm.compactFactorial_mem_Csector hf hc).1.comp (DiscreteCorrector.measurePreserving_Y r).measurable

/-- Stop removal and root transfer: the finite chart covariation implies the
closed-density chart covariation of the rooted statistics. -/
theorem explicitChartCovariation_of_finite (h : FiniteChartCovariation) :
    ExplicitChartCovariation := by
  constructor
  · intro k k' f f' hf hc hf' hc'
    obtain ⟨U, hU, hUc, hfU, hfU'⟩ := compactKernel_pairWindow hc hc'
    have hz : ∀ (z : Fin k → ℂ) (j : Fin k), z j ∉ U → f z = 0 :=
      fun z j hj => image_eq_zero_of_notMem_tsupport (hfU z j hj)
    have hz' : ∀ (z : Fin k' → ℂ) (j : Fin k'), z j ∉ U → f' z = 0 :=
      fun z j hj => image_eq_zero_of_notMem_tsupport (hfU' z j hj)
    refine segmentCovariationRep_of_counted (measurable_statistic_path hf hc)
      (measurable_statistic_path hf' hc') (measurable_factorialSlotDensity hf hc hf' hc')
      (bad := fun N T => chartWindowBad U N T)
      (fun T => countedChartLaw_chartWindowBad_tendsto hU hUc T) ?_
      (fun N => h.1 k k' f f' hf hc hf' hc' N)
    intro N T
    filter_upwards [countedChartLaw_ae_lawful, countedChartPath_physicalEval] with p hp hev hgood r hr
    have hMiss := chartWindowBad_miss hU hgood hr
    have hY : Y r (countedChartPath p) = labelY p.1 r p.2 := by
      change (countedChartPath p r).2 = _
      rw [(hev r).1]
    rw [hY]
    exact ⟨(finiteFactorialChart_eq_onWindow f ⟨p.2, hp⟩ p.1 N r hz hMiss).symm,
      (finiteFactorialChart_eq_onWindow f' ⟨p.2, hp⟩ p.1 N r hz' hMiss).symm,
      (chartDensity_finiteFactorialChart hf hf' ⟨p.2, hp⟩ p.1 N r hfU hfU' hMiss).symm⟩
  · intro a k f hf hc
    obtain ⟨U, hU, hUc, hfU⟩ := compactKernel_supportWindow hc
    have hz : ∀ (z : Fin k → ℂ) (j : Fin k), z j ∉ U → f z = 0 :=
      fun z j hj => image_eq_zero_of_notMem_tsupport (hfU z j hj)
    refine segmentCovariationRep_of_counted (bProj_measurable a)
      (measurable_statistic_path hf hc)
      ((measurable_const.inner (𝕜 := ℝ) (measurable_factorialCommonGrad hf hc)).neg)
      (bad := fun N T => chartWindowBad U N T)
      (fun T => countedChartLaw_chartWindowBad_tendsto hU hUc T) ?_
      (fun N => h.2 a k f hf hc N)
    intro N T
    filter_upwards [countedChartLaw_ae_lawful, countedChartPath_physicalEval] with p hp hev hgood r hr
    have hMiss := chartWindowBad_miss hU hgood hr
    have hY : Y r (countedChartPath p) = labelY p.1 r p.2 := by
      change (countedChartPath p r).2 = _
      rw [(hev r).1]
    refine ⟨?_, ?_, ?_⟩
    · change inner ℝ a (RootedSDE.BRoot r (countedChartPath p)) = _
      rw [(hev r).2]
    · rw [hY]
      exact (finiteFactorialChart_eq_onWindow f ⟨p.2, hp⟩ p.1 N r hz hMiss).symm
    · rw [hY]
      change _ = inner ℝ a (chartTagGrad (finiteFactorialChart f p.1 N)
        (labelX p.1 r (⟨p.2, hp⟩ : PathLift.W).val,
          fun i => labelX i r (⟨p.2, hp⟩ : PathLift.W).val))
      rw [chartTagGrad_finiteFactorialChart hf ⟨p.2, hp⟩ p.1 N r hfU hMiss, inner_neg_right]

theorem mixedBracket_of_finiteChartCovariation (h : FiniteChartCovariation) : MixedBracket :=
  mixedBracket_of_explicitChartCovariation (explicitChartCovariation_of_finite h)

/-- Remaining bundle with the finite-chart covariation. -/
def H1FiniteChartRemaining : Prop := FiniteChartCovariation ∧ P7

/-- Reduction only (not the final `P7 → H1` endpoint):
`FiniteChartCovariation` remains an open named Prop. -/
theorem h1_of_finiteChartRemaining (h : H1FiniteChartRemaining) : H1 :=
  h1_of_explicitChartRemaining ⟨explicitChartCovariation_of_finite h.1, h.2⟩

end FiniteChartCovariation

section ChartTaylorBounds

open scoped ContDiff

/-- First-order Taylor remainder controlled by a Lipschitz derivative. -/
theorem taylor_remainder_le_of_lipschitz_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → ℝ} (hF : Differentiable ℝ F) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y z, ‖fderiv ℝ F y - fderiv ℝ F z‖ ≤ K * ‖y - z‖) (x y : E) :
    |F y - F x - fderiv ℝ F x (y - x)| ≤ K * ‖y - x‖^2 := by
  let φ : E → ℝ := fun z => F z - fderiv ℝ F x z
  have hφ (z : E) : HasFDerivAt φ (fderiv ℝ F z - fderiv ℝ F x) z :=
    (hF z).hasFDerivAt.sub (fderiv ℝ F x).hasFDerivAt
  have hb : ∀ z ∈ Metric.closedBall x ‖y - x‖, ‖fderiv ℝ φ z‖ ≤ K * ‖y - x‖ := by
    intro z hz
    rw [(hφ z).fderiv]
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact (hK z x).trans (mul_le_mul_of_nonneg_left hz hK0)
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => (hφ z).differentiableAt) hb
    (convex_closedBall x _) (Metric.mem_closedBall_self (norm_nonneg _))
    (by rw [Metric.mem_closedBall, dist_eq_norm])
  have he : φ y - φ x = F y - F x - fderiv ℝ F x (y - x) := by
    simp only [φ, map_sub]
    ring
  rw [← he, ← Real.norm_eq_abs]
  calc ‖φ y - φ x‖ ≤ K * ‖y - x‖ * ‖y - x‖ := h
    _ = K * ‖y - x‖^2 := by ring

private theorem chartRead_norm_le {k tag N : ℕ} (b : Fin k ↪ ChartPrefixLabels tag N)
    (h : ℂ × (Fin N → ℂ)) :
    ‖(fun j => h.2 (b j).1 - h.1 : Fin k → ℂ)‖ ≤ 2 * ‖h‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  calc ‖h.2 (b j).1 - h.1‖ ≤ ‖h.2 (b j).1‖ + ‖h.1‖ := norm_sub_le _ _
    _ ≤ ‖h‖ + ‖h‖ := add_le_add ((norm_le_pi_norm h.2 _).trans (norm_snd_le h)) (norm_fst_le h)
    _ = 2 * ‖h‖ := by ring

/-- The derivative of a finite factorial chart is uniformly bounded. -/
theorem finiteFactorialChart_fderiv_bound {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (tag N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖fderiv ℝ (finiteFactorialChart f tag N) z‖ ≤ C := by
  classical
  obtain ⟨c, hc'⟩ := (hf.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  refine ⟨Fintype.card (Fin k ↪ ChartPrefixLabels tag N) * (max c 0 * 2), by positivity,
    fun z => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [finiteFactorialChart_derivative hdf]
  calc ‖∑ b : Fin k ↪ ChartPrefixLabels tag N,
          fderiv ℝ f (fun j => z.2 (b j).1 - z.1) (fun j => h.2 (b j).1 - h.1)‖
        ≤ ∑ b : Fin k ↪ ChartPrefixLabels tag N, max c 0 * 2 * ‖h‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        calc _ ≤ max c 0 * (2 * ‖h‖) :=
              mul_le_mul ((hc' _).trans (le_max_left _ _)) (chartRead_norm_le b h)
                (norm_nonneg _) (le_max_right _ _)
          _ = _ := by ring
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The derivative of a finite factorial chart is globally Lipschitz. -/
theorem finiteFactorialChart_fderiv_lipschitz {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (tag N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y z, ‖fderiv ℝ (finiteFactorialChart f tag N) y -
      fderiv ℝ (finiteFactorialChart f tag N) z‖ ≤ K * ‖y - z‖ := by
  classical
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_cast)
  obtain ⟨L, hL⟩ := h1.lipschitzWith_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ)) (by simp)
  refine ⟨Fintype.card (Fin k ↪ ChartPrefixLabels tag N) * ((L : ℝ) * 2 * 2), by positivity,
    fun y z => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [sub_apply, finiteFactorialChart_derivative hdf,
    finiteFactorialChart_derivative hdf, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ b : Fin k ↪ ChartPrefixLabels tag N, (L : ℝ) * 2 * 2 * ‖y - z‖ * ‖h‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [← sub_apply]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        have hlin : (fun j => y.2 (b j).1 - y.1) - (fun j => z.2 (b j).1 - z.1) =
            (fun j => (y - z).2 (b j).1 - (y - z).1 : Fin k → ℂ) := by
          funext j
          simp only [Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]
          ring
        have hd := hL.dist_le_mul (fun j => y.2 (b j).1 - y.1) (fun j => z.2 (b j).1 - z.1)
        rw [dist_eq_norm, dist_eq_norm, hlin] at hd
        calc _ ≤ (L : ℝ) * (2 * ‖y - z‖) * (2 * ‖h‖) :=
              mul_le_mul (hd.trans (mul_le_mul_of_nonneg_left (chartRead_norm_le b _) L.2))
                (chartRead_norm_le b h) (norm_nonneg _) (by positivity)
          _ = _ := by ring
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end ChartTaylorBounds

section ChartGradientCovariation

open scoped ContDiff

/-- The real orthonormal basis `1, i` of `ℂ`. -/
def realBasis : Fin 2 → ℂ := ![1, Complex.I]

/-- Trace of a pair of chart covectors against the covariance of the labelled
chart: unit covariance in the tag coordinate and in every label coordinate,
plus the duplication of the tag among the labels of the prefix. -/
def chartTrace {N : ℕ} (tag : ℕ) (a b : (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ) : ℝ :=
  ∑ d : Fin 2, (a (realBasis d, 0) * b (realBasis d, 0) +
    ∑ i : Fin N, a (0, Pi.single i (realBasis d)) * b (0, Pi.single i (realBasis d)) +
    if h : tag < N then
      a (realBasis d, 0) * b (0, Pi.single ⟨tag, h⟩ (realBasis d)) +
        a (0, Pi.single ⟨tag, h⟩ (realBasis d)) * b (realBasis d, 0)
    else 0)

theorem inner_toDual_symm (φ ψ : ℂ →L[ℝ] ℝ) :
    inner ℝ ((InnerProductSpace.toDual ℝ ℂ).symm φ) ((InnerProductSpace.toDual ℝ ℂ).symm ψ) =
      ∑ d : Fin 2, φ (realBasis d) * ψ (realBasis d) := by
  set u := (InnerProductSpace.toDual ℝ ℂ).symm φ
  set v := (InnerProductSpace.toDual ℝ ℂ).symm ψ
  have hφ (x : ℂ) : φ x = inner ℝ u x := by rw [InnerProductSpace.toDual_symm_apply]
  have hψ (x : ℂ) : ψ x = inner ℝ v x := by rw [InnerProductSpace.toDual_symm_apply]
  rw [Fin.sum_univ_two, hφ, hφ, hψ, hψ]
  simp [realBasis, Complex.inner]
  ring

/-- When neither chart function depends on the duplicated tag label, the
trace of their derivatives is the chart density. -/
theorem chartTrace_fderiv {N tag : ℕ} {F G : ℂ × (Fin N → ℂ) → ℝ} (z : ℂ × (Fin N → ℂ))
    (hF : ∀ (h : tag < N) (v : ℂ), fderiv ℝ F z (0, Pi.single ⟨tag, h⟩ v) = 0)
    (hG : ∀ (h : tag < N) (v : ℂ), fderiv ℝ G z (0, Pi.single ⟨tag, h⟩ v) = 0) :
    chartTrace tag (fderiv ℝ F z) (fderiv ℝ G z) = chartDensity F G z := by
  have hif (d : Fin 2) : (if h : tag < N then
      fderiv ℝ F z (realBasis d, 0) * fderiv ℝ G z (0, Pi.single ⟨tag, h⟩ (realBasis d)) +
        fderiv ℝ F z (0, Pi.single ⟨tag, h⟩ (realBasis d)) * fderiv ℝ G z (realBasis d, 0)
      else 0) = 0 := by
    split_ifs with h
    · rw [hF h, hG h, mul_zero, zero_mul, add_zero]
    · rfl
  unfold chartTrace chartDensity chartTagGrad chartSlotGrad
  simp only [hif, add_zero, inner_toDual_symm, Finset.sum_add_distrib,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  rw [Finset.sum_comm]
  rfl

end ChartGradientCovariation

section ChartGradientTools

open scoped ContDiff

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem inProb_add_gen {F G : ℕ → α → ℝ}
    (hF : InProb μ atTop F 0) (hG : InProb μ atTop G 0) :
    InProb μ atTop (fun n w => F n w + G n w) 0 := by
  intro ε hε
  have hε' : 0 < ε/2 := by positivity
  have hlim := (hF _ hε').add (hG _ hε')
  simp only [add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le)
  refine Eventually.of_forall fun n => (measure_mono ?_).trans (measure_union_le _ _)
  intro w hw
  simp only [mem_ofPred_eq, sub_zero, mem_union] at hw ⊢
  by_contra hc
  push Not at hc
  linarith [abs_add_le (F n w) (G n w)]

private theorem inProb_finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → α → ℝ}
    (h : ∀ j ∈ s, InProb μ atTop (F j) 0) :
    InProb μ atTop (fun n w => ∑ j ∈ s, F j n w) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    have he : {w : α | ε < |(∑ j ∈ (∅ : Finset ι), F j 0 w) - 0|} = ∅ := by
      ext w
      simp [not_lt.mpr hε.le]
    simp [not_lt.mpr hε.le]
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact inProb_add_gen (h j (Finset.mem_insert_self j s))
      (ih fun j' hj' => h j' (Finset.mem_insert_of_mem hj'))

private theorem inProb_of_abs_le_mul {X A B : ℕ → α → ℝ}
    (hX : ∀ n w, |X n w| ≤ A n w * B n w) (hB0 : ∀ n w, 0 ≤ B n w)
    (hA : ∀ η : ℝ≥0∞, 0 < η → ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, μ {w | L < A n w} ≤ η)
    (hB : InProb μ atTop B 0) : InProb μ atTop X 0 := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨L, hL, hLA⟩ := hA (η/2) (ENNReal.half_pos hη.ne')
  have hc : 0 < ε/L := by positivity
  have hBe := (ENNReal.tendsto_nhds_zero.mp (hB _ hc)) (η/2) (ENNReal.half_pos hη.ne')
  filter_upwards [hLA, hBe] with n h1 h2
  calc
    _ ≤ μ ({w | L < A n w} ∪ {w | ε/L < |B n w - 0|}) := by
      apply measure_mono
      intro w hw
      simp only [mem_ofPred_eq, sub_zero, mem_union] at hw ⊢
      by_contra hcon
      push Not at hcon
      rw [abs_of_nonneg (hB0 n w)] at hcon
      have h1 : A n w * B n w ≤ L * (ε/L) :=
        (mul_le_mul_of_nonneg_right hcon.1 (hB0 n w)).trans
          (mul_le_mul_of_nonneg_left hcon.2 hL.le)
      rw [mul_div_cancel₀ _ hL.ne'] at h1
      linarith [hX n w]
    _ ≤ η/2 + η/2 := (measure_union_le _ _).trans (add_le_add h1 h2)
    _ = η := ENNReal.add_halves η

private theorem tight_of_inProb_sub_bounded {A Y : ℕ → α → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : InProb μ atTop (fun n w => A n w - Y n w) 0) (hY : ∀ n w, |Y n w| ≤ M) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, μ {w | L < A n w} ≤ η := by
  intro η hη
  refine ⟨M + 1, by positivity, ?_⟩
  filter_upwards [(h 1 one_pos).eventually (Iic_mem_nhds hη)] with n hn
  refine (measure_mono fun w hw => ?_).trans hn
  simp only [mem_ofPred_eq, sub_zero] at hw ⊢
  have h1 : A n w ≤ |A n w - Y n w| + M := by
    have := le_abs_self (A n w - Y n w)
    linarith [le_abs_self (Y n w), hY n w]
  linarith

private theorem inProb_of_tendsto_ae [IsFiniteMeasure μ] {B : ℕ → α → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (B n) μ)
    (h : ∀ᵐ w ∂μ, Tendsto (fun n => B n w) atTop (𝓝 0)) : InProb μ atTop B 0 := by
  intro ε hε
  have hT := tendstoInMeasure_of_tendsto_ae (g := fun _ => (0:ℝ)) hm h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hT (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε))
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => measure_mono ?_)
  intro w hw
  simp only [mem_ofPred_eq] at hw ⊢
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal hw.le

end ChartGradientTools

section ChartGradientEstimates

open scoped ContDiff

private theorem segment_mesh_tendsto_zero (s t : ℝ≥0) :
    Tendsto (fun n : ℕ => ((t:ℝ) - (s:ℝ)) / ((2^n:ℕ):ℝ)) atTop (𝓝 0) := by
  have h := ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num)).tendsto_atTop_zero).const_mul ((t:ℝ) - (s:ℝ))
  convert h using 1
  · funext n
    simp [div_eq_mul_inv]
  · simp

/-- A continuous path has uniformly small increments on the dyadic
subdivisions of a segment. -/
theorem continuous_segment_increments_small {E : Type*} [SeminormedAddCommGroup E]
    {x : ℝ≥0 → E} (hx : Continuous x) {s t : ℝ≥0} (hst : s ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k < 2^n,
      ‖x (segmentTime s t n (k+1)) - x (segmentTime s t n k)‖ < ε := by
  obtain ⟨δ, hδ, hU⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Icc s t) hx.continuousOn) ε hε
  filter_upwards [(segment_mesh_tendsto_zero s t).eventually (gt_mem_nhds hδ)] with n hn
  intro k hk
  have hq := segmentTime_mono s t n
  have hstep : segmentTime s t n k ≤ segmentTime s t n (k+1) := hq (Nat.le_succ k)
  have hle : segmentTime s t n (k+1) ≤ t := segmentTime_le_end hst n hk
  have hge : s ≤ segmentTime s t n k := (segmentTime_zero s t n).symm.le.trans (hq (Nat.zero_le k))
  have hdist : dist (segmentTime s t n (k+1)) (segmentTime s t n k) < δ := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show
      (segmentTime s t n k:ℝ) ≤ (segmentTime s t n (k+1):ℝ) from hstep)), segmentTime_step hst]
    exact hn
  have := hU _ ⟨hge.trans hstep, hle⟩ _ ⟨hge, hstep.trans hle⟩ hdist
  rwa [dist_eq_norm] at this

/-- Second-order control of one product increment by first-order Taylor
remainders. -/
theorem chart_product_remainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → ℝ} {CF KF CG KG : ℝ} (hCF0 : 0 ≤ CF) (hKF0 : 0 ≤ KF) (hKG0 : 0 ≤ KG)
    (hCF : ∀ z, ‖fderiv ℝ F z‖ ≤ CF) (hCG : ∀ z, ‖fderiv ℝ G z‖ ≤ CG)
    (hTF : ∀ x y, |F y - F x - fderiv ℝ F x (y - x)| ≤ KF * ‖y - x‖^2)
    (hTG : ∀ x y, |G y - G x - fderiv ℝ G x (y - x)| ≤ KG * ‖y - x‖^2)
    (x y : E) {m : ℝ} (hm : ‖y - x‖ ≤ m) :
    |(F y - F x) * (G y - G x) - fderiv ℝ F x (y - x) * fderiv ℝ G x (y - x)| ≤
      (CF * KG + KF * CG + KF * KG * m) * m * ‖y - x‖^2 := by
  set d := ‖y - x‖
  set u := fderiv ℝ F x (y - x)
  set v := fderiv ℝ G x (y - x)
  have hd0 : 0 ≤ d := norm_nonneg _
  have hCG0 : 0 ≤ CG := (norm_nonneg _).trans (hCG x)
  have hu : |u| ≤ CF * d := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hCF x) hd0)
  have hv : |v| ≤ CG * d := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hCG x) hd0)
  have hRF := hTF x y
  have hRG := hTG x y
  have he : (F y - F x) * (G y - G x) - u * v =
      u * (G y - G x - v) + (F y - F x - u) * v + (F y - F x - u) * (G y - G x - v) := by ring
  have h3 : d^3 ≤ m * d^2 := by nlinarith [pow_nonneg hd0 2]
  have h4 : d^4 ≤ m^2 * d^2 := by nlinarith [pow_nonneg hd0 2, mul_nonneg hd0 hd0]
  rw [he]
  calc _ ≤ |u| * |G y - G x - v| + |F y - F x - u| * |v| +
          |F y - F x - u| * |G y - G x - v| := by
        rw [← abs_mul, ← abs_mul, ← abs_mul]
        exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ CF * d * (KG * d^2) + KF * d^2 * (CG * d) + KF * d^2 * (KG * d^2) := by
        gcongr
    _ = CF * KG * d^3 + KF * CG * d^3 + KF * KG * d^4 := by ring
    _ ≤ CF * KG * (m * d^2) + KF * CG * (m * d^2) + KF * KG * (m^2 * d^2) := by
        gcongr
    _ = _ := by ring

/-- Control of one tagged Brownian increment against a chart increment. -/
theorem chart_tag_remainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {KF : ℝ}
    (hTF : ∀ x y, |F y - F x - fderiv ℝ F x (y - x)| ≤ KF * ‖y - x‖^2)
    (X : ℝ) (x y : E) {m : ℝ} (hm : |X| ≤ m) :
    |X * (F y - F x) - X * fderiv ℝ F x (y - x)| ≤ KF * m * ‖y - x‖^2 := by
  rw [← mul_sub, abs_mul]
  calc _ ≤ m * (KF * ‖y - x‖^2) := mul_le_mul hm (hTF x y) (abs_nonneg _) ((abs_nonneg _).trans hm)
    _ = _ := by ring

/-- Real coordinate functionals of the finite chart. -/
def chartCoord (N : ℕ) : Fin 2 × Option (Fin N) → (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ
  | (d, none) => (innerSL ℝ (realBasis d)).comp (ContinuousLinearMap.fst ℝ ℂ (Fin N → ℂ))
  | (d, some i) => (innerSL ℝ (realBasis d)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) i).comp
        (ContinuousLinearMap.snd ℝ ℂ (Fin N → ℂ)))

private theorem norm_sq_eq_realBasis (c : ℂ) :
    ‖c‖^2 = ∑ d : Fin 2, (inner ℝ (realBasis d) c)^2 := by
  rw [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
  simp [realBasis, Complex.inner]
  ring

theorem norm_sq_le_chartCoord {N : ℕ} (v : ℂ × (Fin N → ℂ)) :
    ‖v‖^2 ≤ ∑ j, (chartCoord N j v)^2 := by
  classical
  have hsum : ∑ j, (chartCoord N j v)^2 = ‖v.1‖^2 + ∑ i, ‖v.2 i‖^2 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fintype.sum_option, chartCoord, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply]
    simp only [norm_sq_eq_realBasis, Fin.sum_univ_two, Finset.sum_add_distrib]
    ring
  rw [hsum]
  have h1 : ‖v.1‖^2 ≤ ‖v.1‖^2 + ∑ i, ‖v.2 i‖^2 :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  have h2 : ‖v.2‖^2 ≤ ‖v.1‖^2 + ∑ i, ‖v.2 i‖^2 := by
    have hb : ‖v.2‖ ≤ Real.sqrt (∑ i, ‖v.2 i‖^2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
      apply Real.le_sqrt_of_sq_le
      exact Finset.single_le_sum (f := fun i => ‖v.2 i‖^2) (fun _ _ => by positivity)
        (Finset.mem_univ i)
    have := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)] at this
    linarith [pow_nonneg (norm_nonneg v.1) 2]
  rw [Prod.norm_def]
  rcases le_total ‖v.1‖ ‖v.2‖ with h | h
  · rw [max_eq_right h]; exact h2
  · rw [max_eq_left h]; exact h1

theorem norm_chartCoord_le {N : ℕ} (j : Fin 2 × Option (Fin N)) : ‖chartCoord N j‖ ≤ 1 := by
  have hb (d : Fin 2) : ‖realBasis d‖ = 1 := by
    fin_cases d <;> simp [realBasis]
  rcases j with ⟨d, _ | i⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simp only [chartCoord, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.coe_fst', one_mul]
    exact (norm_inner_le_norm _ _).trans (by rw [hb, one_mul]; exact norm_fst_le v)
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simp only [chartCoord, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, one_mul]
    exact (norm_inner_le_norm _ _).trans (by
      rw [hb, one_mul]; exact (norm_le_pi_norm v.2 i).trans (norm_snd_le v))

theorem abs_chartTrace_le {N : ℕ} (tag : ℕ) (a b : (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ) :
    |chartTrace tag a b| ≤ 2 * ((N:ℝ) + 3) * (‖a‖ * ‖b‖) := by
  have hb (d : Fin 2) : ‖realBasis d‖ = 1 := by
    fin_cases d <;> simp [realBasis]
  have hl (d : Fin 2) : ‖((realBasis d, 0) : ℂ × (Fin N → ℂ))‖ ≤ 1 := by
    rw [Prod.norm_def, hb]; simp
  have hr (d : Fin 2) (i : Fin N) :
      ‖(((0:ℂ), Pi.single i (realBasis d)) : ℂ × (Fin N → ℂ))‖ ≤ 1 := by
    rw [Prod.norm_def, Pi.norm_single, hb]; simp
  have hp {v w : ℂ × (Fin N → ℂ)} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) : |a v * b w| ≤ ‖a‖ * ‖b‖ := by
    rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact mul_le_mul ((a.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv))
      ((b.le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg _) hw)) (norm_nonneg _)
      (norm_nonneg _)
  have hab : 0 ≤ ‖a‖ * ‖b‖ := by positivity
  have hterm (d : Fin 2) : |a (realBasis d, 0) * b (realBasis d, 0) +
      ∑ i : Fin N, a (0, Pi.single i (realBasis d)) * b (0, Pi.single i (realBasis d)) +
      (if h : tag < N then
        a (realBasis d, 0) * b (0, Pi.single ⟨tag, h⟩ (realBasis d)) +
          a (0, Pi.single ⟨tag, h⟩ (realBasis d)) * b (realBasis d, 0)
      else 0)| ≤ ((N:ℝ) + 3) * (‖a‖ * ‖b‖) := by
    have hs : |∑ i : Fin N, a (0, Pi.single i (realBasis d)) * b (0, Pi.single i (realBasis d))|
        ≤ N * (‖a‖ * ‖b‖) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _i : Fin N, ‖a‖ * ‖b‖ := Finset.sum_le_sum fun i _ => hp (hr d i) (hr d i)
        _ = _ := by simp
    have hi : |(if h : tag < N then
        a (realBasis d, 0) * b (0, Pi.single ⟨tag, h⟩ (realBasis d)) +
          a (0, Pi.single ⟨tag, h⟩ (realBasis d)) * b (realBasis d, 0)
      else 0)| ≤ 2 * (‖a‖ * ‖b‖) := by
      split_ifs with h
      · exact (abs_add_le _ _).trans (by linarith [hp (hl d) (hr d ⟨tag, h⟩), hp (hr d ⟨tag, h⟩) (hl d)])
      · simp only [abs_zero]; positivity
    calc _ ≤ |a (realBasis d, 0) * b (realBasis d, 0)| +
          |∑ i : Fin N, a (0, Pi.single i (realBasis d)) * b (0, Pi.single i (realBasis d))| +
          |(if h : tag < N then
            a (realBasis d, 0) * b (0, Pi.single ⟨tag, h⟩ (realBasis d)) +
              a (0, Pi.single ⟨tag, h⟩ (realBasis d)) * b (realBasis d, 0)
          else 0)| := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ ‖a‖ * ‖b‖ + N * (‖a‖ * ‖b‖) + 2 * (‖a‖ * ‖b‖) := by
          gcongr
          exact hp (hl d) (hl d)
      _ = _ := by ring
  unfold chartTrace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _d : Fin 2, ((N:ℝ) + 3) * (‖a‖ * ‖b‖) := Finset.sum_le_sum fun d _ => hterm d
    _ = _ := by simp; ring

theorem measurable_chartPoint (N : ℕ) (r : ℝ≥0) : Measurable (chartPoint N r) := by
  refine Measurable.prodMk ?_ (measurable_pi_iff.mpr fun i => ?_)
  · apply measurable_from_prod_countable_right
    intro j
    exact (LabelOccupation.measurable_labelX j).comp (measurable_const.prodMk measurable_id)
  · exact (LabelOccupation.measurable_labelX i).comp (measurable_const.prodMk measurable_snd)

theorem continuous_chartPoint (N : ℕ) (p : ℕ × ConfigPath) :
    Continuous (fun r => chartPoint N r p) :=
  (LabelOccupation.continuous_labelX _ _).prodMk
    (continuous_pi fun _ => LabelOccupation.continuous_labelX _ _)

/-- A finite factorial chart does not depend on the duplicated tag label. -/
theorem finiteFactorialChart_fderiv_tagSlot {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : Differentiable ℝ f) (tag N : ℕ) (z : ℂ × (Fin N → ℂ)) (i : Fin N) (hi : i.val = tag)
    (v : ℂ) : fderiv ℝ (finiteFactorialChart f tag N) z (0, Pi.single i v) = 0 := by
  classical
  rw [finiteFactorialChart_derivative hf]
  apply Finset.sum_eq_zero
  intro b _
  have hdir : (fun j => ((0 : ℂ), (Pi.single i v : Fin N → ℂ)).2 (b j).1 -
      ((0 : ℂ), (Pi.single i v : Fin N → ℂ)).1) = 0 := by
    funext j
    have hb : (b j).1 ≠ i := fun h => (b j).2 (by rw [h, hi])
    simp [hb]
  rw [hdir, map_zero]

theorem countedTimeDensity_const (c : ℕ × ConfigPath → ℝ) (t : ℝ≥0) (p : ℕ × ConfigPath) :
    countedTimeDensity (fun _ p => c p) t p = (t:ℝ) * c p := by
  simp [countedTimeDensity]

end ChartGradientEstimates

section ChartGradientReduction

open scoped ContDiff

/-- Weighted dyadic quadratic covariation of the finite labelled chart, with
covector weights evaluated at the left end of every step. -/
def chartWeightedCovariation {N : ℕ}
    (a b : ℕ → ℂ × (Fin N → ℂ) → (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ)
    (s t : ℝ≥0) (n : ℕ) (p : ℕ × ConfigPath) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n),
    a p.1 (chartPoint N (segmentTime s t n k) p)
        (chartPoint N (segmentTime s t n (k+1)) p - chartPoint N (segmentTime s t n k) p) *
      b p.1 (chartPoint N (segmentTime s t n k) p)
        (chartPoint N (segmentTime s t n (k+1)) p - chartPoint N (segmentTime s t n k) p)

/-- Weighted dyadic covariation of the projected tag driver with the chart. -/
def tagWeightedCovariation {N : ℕ} (e : ℂ)
    (b : ℕ → ℂ × (Fin N → ℂ) → (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ)
    (s t : ℝ≥0) (n : ℕ) (p : ℕ × ConfigPath) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n),
    inner ℝ e (RootedSDE.BLabel p.1 (segmentTime s t n (k+1)) p.2 -
        RootedSDE.BLabel p.1 (segmentTime s t n k) p.2) *
      b p.1 (chartPoint N (segmentTime s t n k) p)
        (chartPoint N (segmentTime s t n (k+1)) p - chartPoint N (segmentTime s t n k) p)

/-- Covariation density of the projected tag driver with a chart covector:
the tag coordinate and, when the tag lies in the prefix, its duplicate. -/
def tagTrace {N : ℕ} (tag : ℕ) (e : ℂ) (b : (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ) : ℝ :=
  b (e, 0) + if h : tag < N then b (0, Pi.single ⟨tag, h⟩ e) else 0

/-- Weighted quadratic covariation of the labelled chart (Brownian squares
plus vanishing drift contributions), for continuous covector weights. -/
def ChartWeightedCovariation : Prop :=
  ∀ (N : ℕ) (a b : ℕ → ℂ × (Fin N → ℂ) → (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ),
    (∀ tag, Continuous (a tag)) → (∀ tag, Continuous (b tag)) →
    ∀ s t : ℝ≥0, s ≤ t →
      InProb countedChartLaw atTop (fun n p => chartWeightedCovariation a b s t n p -
        (countedTimeDensity (fun r p => chartTrace p.1 (a p.1 (chartPoint N r p))
            (b p.1 (chartPoint N r p))) t p -
          countedTimeDensity (fun r p => chartTrace p.1 (a p.1 (chartPoint N r p))
            (b p.1 (chartPoint N r p))) s p)) 0

/-- Weighted covariation of the projected tag driver with the chart. -/
def TagWeightedCovariation : Prop :=
  ∀ (N : ℕ) (e : ℂ) (b : ℕ → ℂ × (Fin N → ℂ) → (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ),
    (∀ tag, Continuous (b tag)) →
    ∀ s t : ℝ≥0, s ≤ t →
      InProb countedChartLaw atTop (fun n p => tagWeightedCovariation e b s t n p -
        (countedTimeDensity (fun r p => tagTrace p.1 e (b p.1 (chartPoint N r p))) t p -
          countedTimeDensity (fun r p => tagTrace p.1 e (b p.1 (chartPoint N r p))) s p)) 0

/-- The remaining pure Ito content: weighted quadratic covariations of the
finite labelled chart along `RootedSDE.PhysicalEq`. No configuration-space
object, no factorial kernel and no Taylor expansion occurs. -/
def ChartGradientCovariation : Prop := ChartWeightedCovariation ∧ TagWeightedCovariation

private theorem finiteFactorialChart_contDiff {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (tag N : ℕ) : ContDiff ℝ ∞ (finiteFactorialChart f tag N) := by
  classical
  unfold finiteFactorialChart
  apply ContDiff.sum
  intro b _
  apply hf.comp
  apply contDiff_pi.mpr
  intro j
  exact ((contDiff_apply ℝ ℂ (b j).1).comp contDiff_snd).sub contDiff_fst

private theorem countedChartLaw_isFinite : IsFiniteMeasure countedChartLaw :=
  ⟨by rw [countedChartLaw_univ]; exact ENNReal.one_lt_top⟩

/-- Quadratic sums of the chart increments are tight. -/
theorem chartSquare_tight (h : ChartWeightedCovariation) (N : ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, countedChartLaw
      {p | L < ∑ k ∈ Finset.range (2 ^ n), ‖chartPoint N (segmentTime s t n (k+1)) p -
        chartPoint N (segmentTime s t n k) p‖^2} ≤ η := by
  classical
  let ℓ (j : Fin 2 × Option (Fin N)) : ℕ → ℂ × (Fin N → ℂ) → (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ :=
    fun _ _ => chartCoord N j
  let W (j : Fin 2 × Option (Fin N)) (n : ℕ) (p : ℕ × ConfigPath) :=
    chartWeightedCovariation (ℓ j) (ℓ j) s t n p
  let Y (j : Fin 2 × Option (Fin N)) (n : ℕ) (p : ℕ × ConfigPath) :=
    countedTimeDensity (fun r p => chartTrace p.1 (ℓ j p.1 (chartPoint N r p))
      (ℓ j p.1 (chartPoint N r p))) t p -
    countedTimeDensity (fun r p => chartTrace p.1 (ℓ j p.1 (chartPoint N r p))
      (ℓ j p.1 (chartPoint N r p))) s p
  have hj (j : Fin 2 × Option (Fin N)) : InProb countedChartLaw atTop
      (fun n p => W j n p - Y j n p) 0 :=
    h N (ℓ j) (ℓ j) (fun _ => continuous_const) (fun _ => continuous_const) s t hst
  have hsum := inProb_finset_sum Finset.univ (fun j _ => hj j)
  have hsum' : InProb countedChartLaw atTop
      (fun n p => (∑ j, W j n p) - ∑ j, Y j n p) 0 := by
    simpa only [Finset.sum_sub_distrib] using hsum
  let M : ℝ := Fintype.card (Fin 2 × Option (Fin N)) * (((t:ℝ) + s) * (2 * ((N:ℝ) + 3)))
  have hY : ∀ n p, |∑ j, Y j n p| ≤ M := by
    intro n p
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hYj (j : Fin 2 × Option (Fin N)) :
        |Y j n p| ≤ ((t:ℝ) + s) * (2 * ((N:ℝ) + 3)) := by
      have hc := abs_chartTrace_le p.1 (chartCoord N j) (chartCoord N j)
      have hn := norm_chartCoord_le j
      have hc' : |chartTrace p.1 (chartCoord N j) (chartCoord N j)| ≤ 2 * ((N:ℝ) + 3) :=
        hc.trans (by
          have : ‖chartCoord N j‖ * ‖chartCoord N j‖ ≤ 1 :=
            (mul_le_mul hn hn (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          nlinarith)
      have hY' : Y j n p = ((t:ℝ) - s) * chartTrace p.1 (chartCoord N j) (chartCoord N j) := by
        simp only [Y, ℓ, countedTimeDensity_const (fun p => chartTrace p.1 (chartCoord N j)
          (chartCoord N j))]
        ring
      rw [hY', abs_mul]
      have hts : |(t:ℝ) - s| ≤ t + s := by
        rw [abs_le]; constructor <;> linarith [s.coe_nonneg, t.coe_nonneg]
      exact mul_le_mul hts hc' (abs_nonneg _) (by positivity)
    calc _ ≤ ∑ _j : Fin 2 × Option (Fin N), ((t:ℝ) + s) * (2 * ((N:ℝ) + 3)) :=
          Finset.sum_le_sum fun j _ => hYj j
      _ = M := by simp [M]
  have hT := tight_of_inProb_sub_bounded (by positivity) hsum' hY
  intro η hη
  obtain ⟨L, hL, hev⟩ := hT η hη
  refine ⟨L, hL, ?_⟩
  filter_upwards [hev] with n hn
  refine (measure_mono fun p hp => ?_).trans hn
  simp only [mem_ofPred_eq] at hp ⊢
  refine lt_of_lt_of_le hp ?_
  calc _ ≤ ∑ k ∈ Finset.range (2 ^ n), ∑ j, (chartCoord N j
          (chartPoint N (segmentTime s t n (k+1)) p - chartPoint N (segmentTime s t n k) p))^2 :=
        Finset.sum_le_sum fun k _ => norm_sq_le_chartCoord _
    _ = ∑ j, W j n p := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        simp only [ℓ, sq]

end ChartGradientReduction

section ChartGradientMain

open scoped ContDiff

/-- Taylor reduction: the weighted chart covariations imply the finite
chart covariation of compact factorial charts. -/
theorem finiteChartCovariation_of_gradient (h : ChartGradientCovariation) :
    FiniteChartCovariation := by
  classical
  have := countedChartLaw_isFinite
  have hne (n : ℕ) : (Finset.range (2^n)).Nonempty := ⟨0, by simp⟩
  constructor
  · intro k k' f f' hf hc hf' hc' N s t hst ε hε
    have hdf : Differentiable ℝ f := hf.differentiable (by simp)
    have hdf' : Differentiable ℝ f' := hf'.differentiable (by simp)
    let F : ℕ → ℂ × (Fin N → ℂ) → ℝ := fun tag => finiteFactorialChart f tag N
    let G : ℕ → ℂ × (Fin N → ℂ) → ℝ := fun tag => finiteFactorialChart f' tag N
    have hFd (tag : ℕ) : Differentiable ℝ (F tag) :=
      (finiteFactorialChart_contDiff hf tag N).differentiable (by simp)
    have hGd (tag : ℕ) : Differentiable ℝ (G tag) :=
      (finiteFactorialChart_contDiff hf' tag N).differentiable (by simp)
    choose CF hCF0 hCF using fun tag => finiteFactorialChart_fderiv_bound hf hc tag N
    choose KF hKF0 hKF using fun tag => finiteFactorialChart_fderiv_lipschitz hf hc tag N
    choose CG hCG0 hCG using fun tag => finiteFactorialChart_fderiv_bound hf' hc' tag N
    choose KG hKG0 hKG using fun tag => finiteFactorialChart_fderiv_lipschitz hf' hc' tag N
    have hTF (tag : ℕ) := taylor_remainder_le_of_lipschitz_fderiv (hFd tag) (hKF0 tag) (hKF tag)
    have hTG (tag : ℕ) := taylor_remainder_le_of_lipschitz_fderiv (hGd tag) (hKG0 tag) (hKG tag)
    let a : ℕ → ℂ × (Fin N → ℂ) → (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ := fun tag z => fderiv ℝ (F tag) z
    let b : ℕ → ℂ × (Fin N → ℂ) → (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ := fun tag z => fderiv ℝ (G tag) z
    have ha (tag : ℕ) : Continuous (a tag) :=
      (finiteFactorialChart_contDiff hf tag N).continuous_fderiv (by simp)
    have hb (tag : ℕ) : Continuous (b tag) :=
      (finiteFactorialChart_contDiff hf' tag N).continuous_fderiv (by simp)
    have hmain := h.1 N a b ha hb s t hst
    have htr : (fun r p => chartTrace p.1 (a p.1 (chartPoint N r p)) (b p.1 (chartPoint N r p))) =
        fun (r : ℝ≥0) (p : ℕ × ConfigPath) =>
          chartDensity (F p.1) (G p.1) (chartPoint N r p) := by
      funext r p
      exact chartTrace_fderiv _
        (fun hN v => finiteFactorialChart_fderiv_tagSlot hdf p.1 N _ ⟨p.1, hN⟩ rfl v)
        (fun hN v => finiteFactorialChart_fderiv_tagSlot hdf' p.1 N _ ⟨p.1, hN⟩ rfl v)
    rw [htr] at hmain
    -- the Taylor remainder
    let Δ (n k : ℕ) (p : ℕ × ConfigPath) :=
      chartPoint N (segmentTime s t n (k+1)) p - chartPoint N (segmentTime s t n k) p
    let m (n : ℕ) : ℕ × ConfigPath → ℝ := (Finset.range (2^n)).sup' (hne n) (fun k p => ‖Δ n k p‖)
    have hm_apply (n : ℕ) (p : ℕ × ConfigPath) :
        m n p = (Finset.range (2^n)).sup' (hne n) (fun k => ‖Δ n k p‖) :=
      Finset.sup'_apply _ _ _
    have hm_le (n k : ℕ) (p : ℕ × ConfigPath) (hk : k ∈ Finset.range (2^n)) :
        ‖Δ n k p‖ ≤ m n p := by
      rw [hm_apply]
      exact Finset.le_sup' (fun k => ‖Δ n k p‖) hk
    have hm0 (n : ℕ) (p : ℕ × ConfigPath) : 0 ≤ m n p :=
      (norm_nonneg _).trans (hm_le n 0 p (by simp))
    let S (n : ℕ) (p : ℕ × ConfigPath) := ∑ k ∈ Finset.range (2 ^ n), ‖Δ n k p‖^2
    let B (n : ℕ) (p : ℕ × ConfigPath) :=
      (CF p.1 * KG p.1 + KF p.1 * CG p.1 + KF p.1 * KG p.1 * m n p) * m n p
    let E (n : ℕ) (p : ℕ × ConfigPath) :=
      countedSegmentCovariation (fun r p => F p.1 (chartPoint N r p))
        (fun r p => G p.1 (chartPoint N r p)) s t n p - chartWeightedCovariation a b s t n p
    have hE (n : ℕ) (p : ℕ × ConfigPath) : |E n p| ≤ S n p * B n p := by
      have he : E n p = ∑ k ∈ Finset.range (2 ^ n),
          ((F p.1 (chartPoint N (segmentTime s t n (k+1)) p) -
              F p.1 (chartPoint N (segmentTime s t n k) p)) *
            (G p.1 (chartPoint N (segmentTime s t n (k+1)) p) -
              G p.1 (chartPoint N (segmentTime s t n k) p)) -
            a p.1 (chartPoint N (segmentTime s t n k) p) (Δ n k p) *
              b p.1 (chartPoint N (segmentTime s t n k) p) (Δ n k p)) := by
        simp only [E, countedSegmentCovariation, chartWeightedCovariation, Finset.sum_sub_distrib]
        rfl
      rw [he]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ k ∈ Finset.range (2 ^ n),
            (CF p.1 * KG p.1 + KF p.1 * CG p.1 + KF p.1 * KG p.1 * m n p) * m n p *
              ‖Δ n k p‖^2 :=
          Finset.sum_le_sum fun k hk => chart_product_remainder_le (hCF0 p.1) (hKF0 p.1)
            (hKG0 p.1) (hCF p.1) (hCG p.1) (hTF p.1) (hTG p.1) _ _ (hm_le n k p hk)
        _ = S n p * B n p := by
          rw [← Finset.mul_sum]
          simp only [S, B]
          ring
    have hB0 (n : ℕ) (p : ℕ × ConfigPath) : 0 ≤ B n p := by
      have := hm0 n p
      have := hCF0 p.1; have := hKF0 p.1; have := hKG0 p.1
      have hCG0' : 0 ≤ CG p.1 := hCG0 p.1
      positivity
    have hmeasΔ (n k : ℕ) : Measurable (fun p => ‖Δ n k p‖) :=
      ((measurable_chartPoint N _).sub (measurable_chartPoint N _)).norm
    have hmm (n : ℕ) : Measurable (m n) :=
      Finset.measurable_sup' (hne n) fun k _ => hmeasΔ n k
    have hcm (C : ℕ → ℝ) : Measurable (fun p : ℕ × ConfigPath => C p.1) :=
      measurable_from_nat.comp measurable_fst
    have hBm (n : ℕ) : Measurable (B n) :=
      ((((hcm CF).mul (hcm KG)).add ((hcm KF).mul (hcm CG))).add
        (((hcm KF).mul (hcm KG)).mul (hmm n))).mul (hmm n)
    have hmlim (p : ℕ × ConfigPath) : Tendsto (fun n => m n p) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨n0, hn0⟩ := (continuous_segment_increments_small (continuous_chartPoint N p) hst
        hδ).exists_forall_of_atTop
      refine ⟨n0, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm0 n p), hm_apply, Finset.sup'_lt_iff]
      exact fun k hk => hn0 n hn k (Finset.mem_range.mp hk)
    have hBlim : ∀ᵐ p ∂countedChartLaw, Tendsto (fun n => B n p) atTop (𝓝 0) := by
      refine Eventually.of_forall fun p => ?_
      have := ((tendsto_const_nhds (x := CF p.1 * KG p.1 + KF p.1 * CG p.1)).add
        ((tendsto_const_nhds (x := KF p.1 * KG p.1)).mul (hmlim p))).mul (hmlim p)
      simpa only [mul_zero] using this
    have hBp := inProb_of_tendsto_ae (fun n => (hBm n).aestronglyMeasurable) hBlim
    have hS := chartSquare_tight h.1 N hst
    have hEp : InProb countedChartLaw atTop E 0 :=
      inProb_of_abs_le_mul (A := S) (B := B) (fun n p => hE n p) hB0 hS hBp
    have hsum := inProb_add_gen hmain hEp
    have heq : ∀ n p, countedSegmentCovariation (fun r p => F p.1 (chartPoint N r p))
        (fun r p => G p.1 (chartPoint N r p)) s t n p -
        (countedTimeDensity (fun r p => chartDensity (F p.1) (G p.1) (chartPoint N r p)) t p -
          countedTimeDensity (fun r p => chartDensity (F p.1) (G p.1) (chartPoint N r p)) s p) =
        (chartWeightedCovariation a b s t n p -
          (countedTimeDensity (fun r p => chartDensity (F p.1) (G p.1) (chartPoint N r p)) t p -
            countedTimeDensity (fun r p => chartDensity (F p.1) (G p.1) (chartPoint N r p)) s p))
          + E n p := by
      intro n p
      simp only [E]
      ring
    have hfin := hsum ε hε
    simp only [sub_zero] at hfin
    refine hfin.congr fun n => ?_
    congr 1
    ext p
    simp only [mem_ofPred_eq]
    rw [heq n p]
  · intro e k f hf hc N s t hst ε hε
    have hdf : Differentiable ℝ f := hf.differentiable (by simp)
    let F : ℕ → ℂ × (Fin N → ℂ) → ℝ := fun tag => finiteFactorialChart f tag N
    have hFd (tag : ℕ) : Differentiable ℝ (F tag) :=
      (finiteFactorialChart_contDiff hf tag N).differentiable (by simp)
    choose KF hKF0 hKF using fun tag => finiteFactorialChart_fderiv_lipschitz hf hc tag N
    have hTF (tag : ℕ) := taylor_remainder_le_of_lipschitz_fderiv (hFd tag) (hKF0 tag) (hKF tag)
    let b : ℕ → ℂ × (Fin N → ℂ) → (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ := fun tag z => fderiv ℝ (F tag) z
    have hb (tag : ℕ) : Continuous (b tag) :=
      (finiteFactorialChart_contDiff hf tag N).continuous_fderiv (by simp)
    have hmain := h.2 N e b hb s t hst
    have htr : (fun r p => tagTrace p.1 e (b p.1 (chartPoint N r p))) =
        fun (r : ℝ≥0) (p : ℕ × ConfigPath) =>
          inner ℝ e (chartTagGrad (F p.1) (chartPoint N r p)) := by
      funext r p
      have h0 : (if h : p.1 < N then b p.1 (chartPoint N r p) (0, Pi.single ⟨p.1, h⟩ e)
          else 0) = 0 := by
        split_ifs with hN
        · exact finiteFactorialChart_fderiv_tagSlot hdf p.1 N _ ⟨p.1, hN⟩ rfl e
        · rfl
      rw [tagTrace, h0, add_zero, real_inner_comm, chartTagGrad,
        InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply]
    rw [htr] at hmain
    let Δ (n k : ℕ) (p : ℕ × ConfigPath) :=
      chartPoint N (segmentTime s t n (k+1)) p - chartPoint N (segmentTime s t n k) p
    let X (n k : ℕ) (p : ℕ × ConfigPath) :=
      inner ℝ e (RootedSDE.BLabel p.1 (segmentTime s t n (k+1)) p.2 -
        RootedSDE.BLabel p.1 (segmentTime s t n k) p.2)
    let m (n : ℕ) : ℕ × ConfigPath → ℝ := (Finset.range (2^n)).sup' (hne n) (fun k p => |X n k p|)
    have hm_apply (n : ℕ) (p : ℕ × ConfigPath) :
        m n p = (Finset.range (2^n)).sup' (hne n) (fun k => |X n k p|) :=
      Finset.sup'_apply _ _ _
    have hm_le (n k : ℕ) (p : ℕ × ConfigPath) (hk : k ∈ Finset.range (2^n)) :
        |X n k p| ≤ m n p := by
      rw [hm_apply]
      exact Finset.le_sup' (fun k => |X n k p|) hk
    have hm0 (n : ℕ) (p : ℕ × ConfigPath) : 0 ≤ m n p :=
      (abs_nonneg _).trans (hm_le n 0 p (by simp))
    let S (n : ℕ) (p : ℕ × ConfigPath) := ∑ k ∈ Finset.range (2 ^ n), ‖Δ n k p‖^2
    let B (n : ℕ) (p : ℕ × ConfigPath) := KF p.1 * m n p
    let E (n : ℕ) (p : ℕ × ConfigPath) :=
      countedSegmentCovariation (fun r p => inner ℝ e (RootedSDE.BLabel p.1 r p.2))
        (fun r p => F p.1 (chartPoint N r p)) s t n p - tagWeightedCovariation e b s t n p
    have hE (n : ℕ) (p : ℕ × ConfigPath) : |E n p| ≤ S n p * B n p := by
      have he : E n p = ∑ k ∈ Finset.range (2 ^ n),
          (X n k p * (F p.1 (chartPoint N (segmentTime s t n (k+1)) p) -
              F p.1 (chartPoint N (segmentTime s t n k) p)) -
            X n k p * b p.1 (chartPoint N (segmentTime s t n k) p) (Δ n k p)) := by
        simp only [E, countedSegmentCovariation, tagWeightedCovariation, Finset.sum_sub_distrib,
          X, inner_sub_right]
        rfl
      rw [he]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ k ∈ Finset.range (2 ^ n), KF p.1 * m n p * ‖Δ n k p‖^2 :=
          Finset.sum_le_sum fun k hk => chart_tag_remainder_le (hTF p.1) _ _ _ (hm_le n k p hk)
        _ = S n p * B n p := by
          rw [← Finset.mul_sum]
          simp only [S, B]
          ring
    have hB0 (n : ℕ) (p : ℕ × ConfigPath) : 0 ≤ B n p :=
      mul_nonneg (hKF0 p.1) (hm0 n p)
    have hBLm (r : ℝ≥0) : Measurable (fun p : ℕ × ConfigPath => RootedSDE.BLabel p.1 r p.2) :=
      measurable_from_prod_countable_right fun i => (T6Final.ginInf_E3.2.1.1 i r).1
    have hXm (n k : ℕ) : Measurable (fun p => |X n k p|) :=
      ((continuous_const.inner continuous_id).measurable.comp
        ((hBLm _).sub (hBLm _))).abs
    have hmm (n : ℕ) : Measurable (m n) :=
      Finset.measurable_sup' (hne n) fun k _ => hXm n k
    have hBm (n : ℕ) : Measurable (B n) :=
      (measurable_from_nat.comp measurable_fst).mul (hmm n)
    have hcont : ∀ᵐ p ∂countedChartLaw, Continuous (fun r => RootedSDE.BLabel p.1 r p.2) := by
      have h1 : ∀ᵐ p ∂countedChartLaw, ∀ _i : Unit, RootedSDE.BRoot 0 (countedChartPath p) = 0 ∧
          Continuous (fun r => RootedSDE.BRoot r (countedChartPath p)) :=
        ae_of_ae_map measurable_countedChartPath.aemeasurable
          (by rw [countedChartPath_preserving.map_eq]; exact rootedBrownian.2.1)
      filter_upwards [h1, countedChartPath_physicalEval] with p hp hev
      have he : (fun r => RootedSDE.BRoot r (countedChartPath p)) =
          fun r => RootedSDE.BLabel p.1 r p.2 := funext fun r => (hev r).2
      rw [← he]
      exact (hp ()).2
    have hBlim : ∀ᵐ p ∂countedChartLaw, Tendsto (fun n => B n p) atTop (𝓝 0) := by
      filter_upwards [hcont] with p hp
      have hmlim : Tendsto (fun n => m n p) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        have hδ' : 0 < δ / (‖e‖ + 1) := by positivity
        obtain ⟨n0, hn0⟩ := (continuous_segment_increments_small hp hst hδ').exists_forall_of_atTop
        refine ⟨n0, fun n hn => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm0 n p), hm_apply, Finset.sup'_lt_iff]
        intro k hk
        have h1 := hn0 n hn k (Finset.mem_range.mp hk)
        calc |X n k p| ≤ ‖e‖ * ‖RootedSDE.BLabel p.1 (segmentTime s t n (k+1)) p.2 -
              RootedSDE.BLabel p.1 (segmentTime s t n k) p.2‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖e‖ * (δ / (‖e‖ + 1)) := mul_le_mul_of_nonneg_left h1.le (norm_nonneg _)
          _ < (‖e‖ + 1) * (δ / (‖e‖ + 1)) := mul_lt_mul_of_pos_right (by linarith) hδ'
          _ = δ := by field_simp
      simpa only [mul_zero] using (tendsto_const_nhds (x := KF p.1)).mul hmlim
    have hBp := inProb_of_tendsto_ae (fun n => (hBm n).aestronglyMeasurable) hBlim
    have hS := chartSquare_tight h.1 N hst
    have hEp : InProb countedChartLaw atTop E 0 :=
      inProb_of_abs_le_mul (A := S) (B := B) (fun n p => hE n p) hB0 hS hBp
    have hsum := inProb_add_gen hmain hEp
    have hfin := hsum ε hε
    simp only [sub_zero] at hfin
    refine hfin.congr fun n => ?_
    congr 1
    ext p
    simp only [mem_ofPred_eq, E, F]
    ring_nf

theorem explicitChartCovariation_of_gradient (h : ChartGradientCovariation) :
    ExplicitChartCovariation :=
  explicitChartCovariation_of_finite (finiteChartCovariation_of_gradient h)

theorem mixedBracket_of_chartGradientCovariation (h : ChartGradientCovariation) : MixedBracket :=
  mixedBracket_of_finiteChartCovariation (finiteChartCovariation_of_gradient h)

/-- Remaining bundle with the weighted labelled-chart covariations. -/
def H1ChartGradientRemaining : Prop := ChartGradientCovariation ∧ P7

/-- Reduction only (not the final `P7 → H1` endpoint):
`ChartGradientCovariation` remains an open named Prop. -/
theorem h1_of_chartGradientRemaining (h : H1ChartGradientRemaining) : H1 :=
  h1_of_finiteChartRemaining ⟨finiteChartCovariation_of_gradient h.1, h.2⟩

end ChartGradientMain

section ChartBrownianGeneric

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℝ≥0 m0}

private theorem gen_past_mul_centered [IsFiniteMeasure μ] {s : ℝ≥0} {f g : Ω → ℝ}
    (hf : Measurable[F s] f) (hfL : MemLp f 2 μ) (hgL : MemLp g 2 μ)
    (hzero : ∀ C : Set Ω, MeasurableSet[F s] C → (∫ w in C, g w ∂μ) = 0) :
    (∫ w, f w * g w ∂μ) = 0 := by
  have : IsFiniteMeasure (μ.trim (F.le s)) := isFiniteMeasure_trim (F.le s)
  have hg := hgL.integrable (by norm_num)
  have hprod : Integrable (f * g) μ := hfL.integrable_mul hgL
  have hce : μ[g | F s] =ᵐ[μ] 0 := by
    apply EventuallyEq.symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (F.le s) hg
      (fun _ _ _ => (integrable_zero _ _ _).integrableOn) ?_
      stronglyMeasurable_zero.aestronglyMeasurable
    intro C hC _
    change (∫ w in C, (0:ℝ) ∂μ) = _
    rw [hzero C hC, integral_zero]
  have hpull := condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hprod hg
  change (∫ w, (f*g) w ∂μ) = 0
  rw [← integral_condExp (F.le s)]
  apply integral_eq_zero_of_ae
  filter_upwards [hpull,hce] with w h1 h2
  change μ[f*g | F s] w = 0
  rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]

private theorem gen_centered_sum_secondMoment [IsFiniteMeasure μ] {q : ℕ → ℝ≥0} (hq : Monotone q)
    {n : ℕ} {D : ℕ → Ω → ℝ}
    (hL : ∀ i < n, MemLp (D i) 2 μ)
    (hM : ∀ i < n, Measurable[F (q (i+1))] (D i))
    (hZ : ∀ i < n, ∀ C : Set Ω, MeasurableSet[F (q i)] C → (∫ w in C, D i w ∂μ) = 0) :
    (∫ w, (∑ i ∈ Finset.range n, D i w)^2 ∂μ) = ∑ i ∈ Finset.range n, ∫ w, (D i w)^2 ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let S : Ω → ℝ := fun w => ∑ i ∈ Finset.range n, D i w
    have hS : MemLp S 2 μ :=
      memLp_finsetSum _ fun i hi => hL i ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self n))
    have hSm : Measurable[F (q n)] S := by
      apply Finset.measurable_sum
      intro i hi
      have hni := Finset.mem_range.mp hi
      exact (hM i (hni.trans (Nat.lt_succ_self n))).mono
        (F.mono (hq (Nat.succ_le_of_lt hni))) le_rfl
    have hN : MemLp (D n) 2 μ := hL n (Nat.lt_succ_self n)
    have h0 := gen_past_mul_centered hSm hS hN (hZ n (Nat.lt_succ_self n))
    have he (w : Ω) :
        (∑ i ∈ Finset.range (n+1), D i w)^2 = (S w^2 + (D n w)^2) + 2*(S w * D n w) := by
      rw [Finset.sum_range_succ]
      change (S w+D n w)^2 = _
      ring
    have hInt :
        (∫ w, (S w^2 + (D n w)^2) + 2*(S w * D n w) ∂μ) =
          ((∫ w, (S w)^2 ∂μ) + ∫ w, (D n w)^2 ∂μ) + 2 * ∫ w, S w * D n w ∂μ :=
      (integral_add (hS.integrable_sq.add hN.integrable_sq)
        ((hS.integrable_mul hN).const_mul 2)).trans
        (congrArg₂ (· + ·) (integral_add hS.integrable_sq hN.integrable_sq) (integral_const_mul 2 _))
    have hfirst : (∫ w, (S w)^2 ∂μ) = ∑ i ∈ Finset.range n, ∫ w, (D i w)^2 ∂μ :=
      ih (fun i hi => hL i (hi.trans (Nat.lt_succ_self n)))
        (fun i hi => hM i (hi.trans (Nat.lt_succ_self n)))
        (fun i hi => hZ i (hi.trans (Nat.lt_succ_self n)))
    simp_rw [he]
    rw [hInt, hfirst, h0, mul_zero, add_zero, Finset.sum_range_succ]

private theorem gen_weighted_centered_sum_le [IsFiniteMeasure μ] {q : ℕ → ℝ≥0} (hq : Monotone q)
    {n : ℕ} {D W : ℕ → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hL : ∀ i < n, MemLp (D i) 2 μ)
    (hM : ∀ i < n, Measurable[F (q (i+1))] (D i))
    (hZ : ∀ i < n, ∀ C : Set Ω, MeasurableSet[F (q i)] C → (∫ w in C, D i w ∂μ) = 0)
    (hW : ∀ i < n, Measurable[F (q i)] (W i))
    (hb : ∀ i < n, ∀ w, |W i w| ≤ K) :
    (∫ w, (∑ i ∈ Finset.range n, W i w * D i w)^2 ∂μ) ≤
      K^2 * ∑ i ∈ Finset.range n, ∫ w, (D i w)^2 ∂μ := by
  have hWa (i : ℕ) (hi : i<n) : Measurable (W i) := (hW i hi).mono (F.le _) le_rfl
  have hWM (i : ℕ) (hi : i<n) : MemLp (W i) 2 μ :=
    (memLp_const K).of_le (hWa i hi).aestronglyMeasurable (Eventually.of_forall fun w => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hK] using hb i hi w)
  have hD (i : ℕ) (hi : i<n) : MemLp (fun w => W i w * D i w) 2 μ :=
    ((hL i hi).norm.const_mul K).of_le
      ((hWa i hi).aestronglyMeasurable.mul (hL i hi).aestronglyMeasurable) (Eventually.of_forall fun w => by
        rw [norm_mul, Real.norm_eq_abs (W i w), norm_mul, Real.norm_of_nonneg hK, norm_norm]
        exact mul_le_mul_of_nonneg_right (hb i hi w) (norm_nonneg _))
  have hmd (i : ℕ) (hi : i<n) : Measurable[F (q (i+1))] (fun w => W i w * D i w) :=
    ((hW i hi).mono (F.mono (hq (Nat.le_succ i))) le_rfl).mul (hM i hi)
  have hzd (i : ℕ) (hi : i<n) (C : Set Ω) (hC : MeasurableSet[F (q i)] C) :
      (∫ w in C, W i w * D i w ∂μ) = 0 := by
    have hC' := F.le (q i) C hC
    have hh := gen_past_mul_centered ((hW i hi).indicator hC) ((hWM i hi).indicator hC')
      (hL i hi) (hZ i hi)
    rw [← integral_indicator hC']
    have eq (w : Ω) :
        C.indicator (fun w => W i w * D i w) w = C.indicator (W i) w * D i w := by
      by_cases h : w ∈ C <;> simp [h]
    simpa only [eq] using hh
  rw [gen_centered_sum_secondMoment hq hD hmd hzd, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have ht : i<n := Finset.mem_range.mp hi
  rw [← integral_const_mul]
  apply integral_mono (hD i ht).integrable_sq ((hL i ht).integrable_sq.const_mul _)
  intro w
  change (W i w * D i w)^2 ≤ K^2 * (D i w)^2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb i ht w) 2) (sq_nonneg _)

private theorem gen_measure_abs_gt_le [IsFiniteMeasure μ] {G : Ω → ℝ} (hG : MemLp G 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    μ {w | ε < |G w|} ≤ ENNReal.ofReal ((∫ w, (G w)^2 ∂μ) / ε^2) := by
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hε),
    ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)]
  calc
    _ ≤ ENNReal.ofReal (ε^2)*μ {w | ENNReal.ofReal (ε^2) ≤ ENNReal.ofReal ((G w)^2)} := by
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left (measure_mono ?_) zero_le
      intro w hw
      exact ENNReal.ofReal_le_ofReal (by
        simpa only [sq_abs] using pow_le_pow_left₀ hε.le (le_of_lt hw) 2)
    _ ≤ ∫⁻ w, ENNReal.ofReal ((G w)^2) ∂μ :=
      mul_meas_ge_le_lintegral₀ ((hG.integrable_sq).aestronglyMeasurable.aemeasurable.ennreal_ofReal) _
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hG.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)).symm

/-- Markov's inequality for a nonnegative integrable function. -/
private theorem gen_measure_gt_le [IsFiniteMeasure μ] {G : Ω → ℝ} (hG : Integrable G μ)
    (hG0 : ∀ w, 0 ≤ G w) {L : ℝ} (hL : 0 < L) :
    μ {w | L < G w} ≤ ENNReal.ofReal ((∫ w, G w ∂μ) / L) := by
  rw [ENNReal.ofReal_div_of_pos hL,
    ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)]
  calc
    _ ≤ ENNReal.ofReal L * μ {w | ENNReal.ofReal L ≤ ENNReal.ofReal (G w)} := by
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left (measure_mono ?_) zero_le
      intro w hw
      exact ENNReal.ofReal_le_ofReal (le_of_lt hw)
    _ ≤ ∫⁻ w, ENNReal.ofReal (G w) ∂μ :=
      mul_meas_ge_le_lintegral₀ hG.aestronglyMeasurable.aemeasurable.ennreal_ofReal _
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hG (Eventually.of_forall hG0)).symm

end ChartBrownianGeneric

section ChartProbabilityTools

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Boundedness in probability of a sequence of real functions. -/
private def TightSeq (μ : Measure α) (A : ℕ → α → ℝ) : Prop :=
  ∀ η : ℝ≥0∞, 0 < η → ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, μ {w | L < A n w} ≤ η

private theorem tightSeq_mono {A B : ℕ → α → ℝ} (h : ∀ n w, A n w ≤ B n w)
    (hB : TightSeq μ B) : TightSeq μ A := by
  intro η hη
  obtain ⟨L, hL, hB⟩ := hB η hη
  exact ⟨L, hL, hB.mono fun n hn => (measure_mono fun w hw => lt_of_lt_of_le hw (h n w)).trans hn⟩

private theorem tightSeq_add {A B : ℕ → α → ℝ} (hA : TightSeq μ A) (hB : TightSeq μ B) :
    TightSeq μ (fun n w => A n w + B n w) := by
  intro η hη
  obtain ⟨L₁, hL₁, h₁⟩ := hA (η/2) (ENNReal.half_pos hη.ne')
  obtain ⟨L₂, hL₂, h₂⟩ := hB (η/2) (ENNReal.half_pos hη.ne')
  refine ⟨L₁ + L₂, by positivity, ?_⟩
  filter_upwards [h₁, h₂] with n h1 h2
  calc
    _ ≤ μ ({w | L₁ < A n w} ∪ {w | L₂ < B n w}) := by
      apply measure_mono
      intro w hw
      simp only [mem_ofPred_eq, mem_union] at hw ⊢
      by_contra hc
      push Not at hc
      linarith
    _ ≤ η/2 + η/2 := (measure_union_le _ _).trans (add_le_add h1 h2)
    _ = η := ENNReal.add_halves η

private theorem tightSeq_const_mul {A : ℕ → α → ℝ} {c : ℝ} (hc : 0 ≤ c) (hA : TightSeq μ A) :
    TightSeq μ (fun n w => c * A n w) := by
  intro η hη
  obtain ⟨L, hL, h⟩ := hA η hη
  refine ⟨c * L + 1, by positivity, h.mono fun n hn => (measure_mono fun w hw => ?_).trans hn⟩
  simp only [mem_ofPred_eq] at hw ⊢
  by_contra hc'
  push Not at hc'
  nlinarith [mul_le_mul_of_nonneg_left hc' hc]

private theorem tightSeq_const (c : ℝ) : TightSeq μ (fun _ _ => c) := by
  intro η _
  refine ⟨|c| + 1, by positivity, Eventually.of_forall fun n => ?_⟩
  have he : {w : α | |c| + 1 < c} = ∅ := by
    ext w
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    linarith [le_abs_self c]
  rw [he, measure_empty]
  exact zero_le

private theorem tightSeq_of_inProb {A : ℕ → α → ℝ} (h : InProb μ atTop A 0) : TightSeq μ A := by
  intro η hη
  refine ⟨1, one_pos, ((h 1 one_pos).eventually (Iic_mem_nhds hη)).mono fun n hn => ?_⟩
  refine (measure_mono fun w hw => ?_).trans hn
  simp only [mem_ofPred_eq, sub_zero] at hw ⊢
  exact lt_of_lt_of_le hw (le_abs_self _)

/-- Localization of convergence in probability on events of almost full mass. -/
private theorem inProb_of_localized {X : ℕ → α → ℝ} {G : ℕ → Set α}
    (hG : Tendsto (fun R => μ (G R)ᶜ) atTop (𝓝 0))
    (h : ∀ R, ∃ Y : ℕ → α → ℝ, InProb μ atTop Y 0 ∧ ∀ n, ∀ w ∈ G R, |X n w| ≤ |Y n w|) :
    InProb μ atTop X 0 := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨R, hR⟩ := ((ENNReal.tendsto_nhds_zero.mp hG) (η/2) (ENNReal.half_pos hη.ne')).exists
  obtain ⟨Y, hY, hXY⟩ := h R
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp (hY ε hε)) (η/2) (ENNReal.half_pos hη.ne')]
    with n hn
  calc
    _ ≤ μ ((G R)ᶜ ∪ {w | ε < |Y n w - 0|}) := by
      apply measure_mono
      intro w hw
      by_cases hw' : w ∈ G R
      · right
        simp only [mem_ofPred_eq, sub_zero] at hw ⊢
        exact lt_of_lt_of_le hw (hXY n w hw')
      · exact Or.inl hw'
    _ ≤ η/2 + η/2 := (measure_union_le _ _).trans (add_le_add hR hn)
    _ = η := ENNReal.add_halves η

private theorem inProb_congr_abs {X Y : ℕ → α → ℝ} (h : ∀ n w, |X n w| ≤ |Y n w|)
    (hY : InProb μ atTop Y 0) : InProb μ atTop X 0 := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY ε hε)
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => measure_mono ?_)
  intro w hw
  simp only [mem_ofPred_eq, sub_zero] at hw ⊢
  exact lt_of_lt_of_le hw (h n w)

end ChartProbabilityTools

section ChartRows

open private startWindow from Ginibre.Dyn.RootedSDE

/-- Convergence in probability under the counted law follows from convergence
on every selected laboratory row, for measurable sequences. -/
private theorem counted_inProb_of_rows {F : ℕ → ℕ × ConfigPath → ℝ} (hF : ∀ n, Measurable (F n))
    (h : ∀ i, InProb equilibrium atTop (fun n w => F n (i,w)) 0) :
    InProb countedChartLaw atTop F 0 := by
  intro ε hε
  let ν (i : ℕ) : Measure (ℕ × ConfigPath) :=
    (equilibrium.restrict (startWindow i)).map (Prod.mk i)
  have hν : countedChartLaw = Measure.sum ν := rfl
  let A (n : ℕ) : Set (ℕ × ConfigPath) := {p | ε < |F n p - 0|}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_lt measurable_const ((hF n).sub measurable_const).abs
  have hm (i : ℕ) : Measurable (Prod.mk i : ConfigPath → ℕ × ConfigPath) :=
    measurable_const.prodMk measurable_id
  have he (n : ℕ) : countedChartLaw (A n) = ∫⁻ i, ν i (A n) ∂Measure.count := by
    rw [lintegral_count, hν, Measure.sum_apply _ (hA n)]
  have hU : ∫⁻ i, ν i univ ∂Measure.count = 1 := by
    rw [lintegral_count, ← Measure.sum_apply _ MeasurableSet.univ, ← hν, countedChartLaw_univ]
  change Tendsto (fun n => countedChartLaw (A n)) atTop (𝓝 0)
  simp_rw [he]
  have h0 : (0 : ℝ≥0∞) = ∫⁻ _i, (0 : ℝ≥0∞) ∂(Measure.count : Measure ℕ) := by simp
  rw [h0]
  refine tendsto_lintegral_of_dominated_convergence (fun i => ν i univ)
    (fun _ => measurable_from_nat) (fun n => Eventually.of_forall fun i => measure_mono (subset_univ _))
    (by rw [hU]; exact ENNReal.one_ne_top) (Eventually.of_forall fun i => ?_)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h i ε hε)
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => ?_)
  change ν i (A n) ≤ _
  rw [Measure.map_apply (hm i) (hA n)]
  exact Measure.restrict_le_self _

end ChartRows

section ChartGaussian

open Ginibre.Dirichlet.CharacteristicBrownian (coord gaussianProduct)
open private gaussian_fourth gaussian_pow_integrable from Ginibre.Dyn.RootedSDE

variable {J : Type*} [Fintype J]

private instance gaussianProduct_isProb (v : ℝ≥0) :
    IsProbabilityMeasure (gaussianProduct (ι := J) v) := by
  unfold gaussianProduct
  infer_instance

private theorem gaussianProduct_coord_map (v : ℝ≥0) (j : J) :
    (gaussianProduct (ι := J) v).map (fun x => x j) = gaussianReal 0 v :=
  (measurePreserving_eval (fun _ : J => gaussianReal 0 v) j).map_eq

private theorem gaussianProduct_coord_pow_integrable (v : ℝ≥0) (j : J) (k : ℕ) :
    Integrable (fun x : J → ℝ => x j ^ k) (gaussianProduct v) := by
  have h := gaussian_pow_integrable v k
  rw [← gaussianProduct_coord_map v j] at h
  exact h.comp_measurable (measurable_pi_apply j)

private theorem gaussianProduct_coord_fourth (v : ℝ≥0) (j : J) :
    (∫ x : J → ℝ, x j ^ 4 ∂gaussianProduct v) = 3 * (v:ℝ)^2 := by
  have h := integral_map (μ := gaussianProduct (ι := J) v) (measurable_pi_apply j).aemeasurable
    (f := fun x : ℝ => x^4) (by fun_prop : Measurable (fun x : ℝ => x^4)).aestronglyMeasurable
  rw [gaussianProduct_coord_map] at h
  rw [← h]
  exact gaussian_fourth v

private theorem sq_mul_sub_le (x y c : ℝ) : (x*y - c)^2 ≤ x^4 + y^4 + 2*c^2 := by
  nlinarith [sq_nonneg (x^2 - y^2), sq_nonneg (x*y + c)]

private theorem gaussianProduct_pairError_integrable (v : ℝ≥0) (p q : J) (c : ℝ) :
    Integrable (fun x : J → ℝ => (x p * x q - c)^2) (gaussianProduct v) := by
  refine (((gaussianProduct_coord_pow_integrable v p 4).add
    (gaussianProduct_coord_pow_integrable v q 4)).add (integrable_const (2*c^2))).mono'
    (by fun_prop : Measurable (fun x : J → ℝ => (x p * x q - c)^2)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_mul_sub_le _ _ _

private theorem gaussianProduct_pairError_le (v : ℝ≥0) (p q : J) {c : ℝ} (hc : |c| ≤ v) :
    (∫ x : J → ℝ, (x p * x q - c)^2 ∂gaussianProduct v) ≤ 8 * (v:ℝ)^2 := by
  have h4p := gaussianProduct_coord_pow_integrable v p 4
  have h4q := gaussianProduct_coord_pow_integrable v q 4
  calc
    _ ≤ ∫ x : J → ℝ, (x p ^ 4 + x q ^ 4 + 2*c^2) ∂gaussianProduct v :=
      integral_mono (gaussianProduct_pairError_integrable v p q c)
        ((h4p.add h4q).add (integrable_const _)) fun x => sq_mul_sub_le _ _ _
    _ = 3 * (v:ℝ)^2 + 3 * (v:ℝ)^2 + 2*c^2 := by
      rw [integral_add (f := fun x : J → ℝ => x p ^ 4 + x q ^ 4) (g := fun _ => 2*c^2)
        (h4p.add h4q) (integrable_const _), integral_add h4p h4q,
        gaussianProduct_coord_fourth, gaussianProduct_coord_fourth, integral_const]
      simp [measureReal_def]
    _ ≤ 8 * (v:ℝ)^2 := by
      have : c^2 ≤ (v:ℝ)^2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
      linarith

private theorem gaussianProduct_pair_integrable (v : ℝ≥0) (p q : J) :
    Integrable (fun x : J → ℝ => x p * x q) (gaussianProduct v) := by
  refine ((gaussianProduct_coord_pow_integrable v p 2).add
    (gaussianProduct_coord_pow_integrable v q 2)).mono'
    (by fun_prop : Measurable (fun x : J → ℝ => x p * x q)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (x p + x q), sq_nonneg (x p - x q)]

end ChartGaussian

section ChartLabIncrements

open Ginibre.Dirichlet.CharacteristicBrownian (coord gaussianProduct)

/-- Real coordinates of the laboratory Brownian increments on a finite label set. -/
private def labIncr (L : Finset ℕ) (s t : ℝ≥0) (w : ConfigPath) (j : L × Fin 2) : ℝ :=
  coord j.2 (RootedSDE.BLabel j.1 t w - RootedSDE.BLabel j.1 s w)

private theorem labIncr_coord_measurable (L : Finset ℕ) {s t : ℝ≥0} (hst : s ≤ t) (j : L × Fin 2) :
    Measurable[LabelChartMartingale.history t] (fun w => labIncr L s t w j) := by
  let B := LabelChartMartingaleGlobal.labelDriver_brownianFamily
  exact (Ginibre.Dirichlet.CharacteristicBrownian.measurable_coord j.2).comp
    ((B.1 j.1 t).sub ((B.1 j.1 s).mono (LabelChartMartingale.history.mono hst) le_rfl))

private theorem labIncr_measurable (L : Finset ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[ambient equilibrium] (labIncr L s t) := by
  let : MeasurableSpace ConfigPath := ambient equilibrium
  exact measurable_pi_iff.mpr fun j =>
    (labIncr_coord_measurable L hst j).mono (LabelChartMartingale.history.le t) le_rfl

private theorem labIncr_test (L : Finset ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set ConfigPath} (hA : MeasurableSet[LabelChartMartingale.history s] A)
    (f : ((L × Fin 2) → ℝ) → ℝ) (hf : Measurable f) :
    (∫ w in A, f (labIncr L s t w) ∂completedEquilibrium) =
      completedEquilibrium.real A * ∫ x, f x ∂gaussianProduct (t-s) := by
  let : MeasurableSpace ConfigPath := ambient equilibrium
  let B := LabelChartMartingaleGlobal.labelDriver_brownianFamily
  have hGa : (completedEquilibrium.restrict A).map (labIncr L s t) =
      completedEquilibrium A • gaussianProduct (t-s) := B.2.2 L s t hst A hA
  rw [← integral_map (labIncr_measurable L hst).aemeasurable hf.aestronglyMeasurable, hGa,
    integral_smul_measure, smul_eq_mul, measureReal_def]

private theorem completedEquilibrium_apply (A : Set ConfigPath) :
    completedEquilibrium A = equilibrium A :=
  Measure.completion_apply equilibrium A

private instance completedEquilibrium_isProb :
    @IsProbabilityMeasure ConfigPath (ambient equilibrium) completedEquilibrium :=
  ⟨(completedEquilibrium_apply univ).trans measure_univ⟩

private theorem labIncr_map (L : Finset ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    letI : MeasurableSpace ConfigPath := ambient equilibrium
    completedEquilibrium.map (labIncr L s t) = gaussianProduct (t-s) := by
  let B := LabelChartMartingaleGlobal.labelDriver_brownianFamily
  have h := B.2.2 L s t hst univ MeasurableSet.univ
  rw [Measure.restrict_univ, measure_univ, one_smul] at h
  exact h

/-- The centered product of two Brownian coordinates over one step. -/
private def labPairError (L : Finset ℕ) (p q : L × Fin 2) (s t : ℝ≥0) (w : ConfigPath) : ℝ :=
  labIncr L s t w p * labIncr L s t w q - (if p = q then ((t:ℝ) - (s:ℝ)) else 0)

private theorem labPairError_measurable (L : Finset ℕ) (p q : L × Fin 2) {s t : ℝ≥0}
    (hst : s ≤ t) : Measurable[LabelChartMartingale.history t] (labPairError L p q s t) :=
  ((labIncr_coord_measurable L hst p).mul (labIncr_coord_measurable L hst q)).sub
    measurable_const

private theorem labPairError_centered (L : Finset ℕ) (p q : L × Fin 2) {s t : ℝ≥0}
    (hst : s ≤ t) {A : Set ConfigPath} (hA : MeasurableSet[LabelChartMartingale.history s] A) :
    (∫ w in A, labPairError L p q s t w ∂completedEquilibrium) = 0 := by
  classical
  have h := labIncr_test L hst hA (fun x => x p * x q - (if p = q then ((t:ℝ) - (s:ℝ)) else 0))
    (by fun_prop)
  rw [integral_sub (gaussianProduct_pair_integrable _ p q) (integrable_const _),
    gaussianProduct_eval_cross, integral_const, NNReal.coe_sub hst] at h
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, sub_self,
    mul_zero] at h
  exact h

private theorem labPairError_sq_integral (L : Finset ℕ) (p q : L × Fin 2) {s t : ℝ≥0}
    (hst : s ≤ t) :
    Integrable (fun w => (labPairError L p q s t w)^2) completedEquilibrium ∧
      (∫ w, (labPairError L p q s t w)^2 ∂completedEquilibrium) ≤ 8 * ((t:ℝ) - (s:ℝ))^2 := by
  classical
  let : MeasurableSpace ConfigPath := ambient equilibrium
  let c : ℝ := if p = q then ((t:ℝ) - (s:ℝ)) else 0
  let g : ((L × Fin 2) → ℝ) → ℝ := fun x => (x p * x q - c)^2
  have hg : Measurable g := by fun_prop
  have hc : |c| ≤ ((t - s : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sub hst]
    have h0 : 0 ≤ (t:ℝ) - (s:ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
    by_cases h : p = q <;> simp [c, h, abs_of_nonneg h0, h0]
  have hint := gaussianProduct_pairError_integrable (t-s) p q c
  have hle := gaussianProduct_pairError_le (t-s) p q hc
  rw [← labIncr_map L hst] at hint hle
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable
    (labIncr_measurable L hst).aemeasurable).mp hint, ?_⟩
  rw [integral_map (labIncr_measurable L hst).aemeasurable hg.aestronglyMeasurable,
    NNReal.coe_sub hst] at hle
  exact hle

private theorem labPairError_memLp (L : Finset ℕ) (p q : L × Fin 2) {s t : ℝ≥0}
    (hst : s ≤ t) : MemLp (labPairError L p q s t) 2 completedEquilibrium :=
  (memLp_two_iff_integrable_sq ((labPairError_measurable L p q hst).mono
    (LabelChartMartingale.history.le t) le_rfl).aestronglyMeasurable).mpr
    (labPairError_sq_integral L p q hst).1

private theorem labIncr_sq_integral (L : Finset ℕ) (p : L × Fin 2) {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (fun w => (labIncr L s t w p)^2) completedEquilibrium ∧
      (∫ w, (labIncr L s t w p)^2 ∂completedEquilibrium) = (t:ℝ) - (s:ℝ) := by
  classical
  let : MeasurableSpace ConfigPath := ambient equilibrium
  have hg : Measurable (fun x : (L × Fin 2) → ℝ => x p ^ 2) := by fun_prop
  have hint := gaussianProduct_coord_pow_integrable (t-s) p 2
  rw [← labIncr_map L hst] at hint
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable
    (labIncr_measurable L hst).aemeasurable).mp hint, ?_⟩
  have h := labIncr_test L hst (A := univ) MeasurableSet.univ (fun x => x p * x p) (by fun_prop)
  rw [gaussianProduct_eval_cross, ite_eq_left rfl, Measure.restrict_univ, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_mul, NNReal.coe_sub hst] at h
  simpa only [pow_two] using h

end ChartLabIncrements

section ChartBasis

open Ginibre.Dirichlet.CharacteristicBrownian (coord)

/-- The laboratory label carried by a chart coordinate slot. -/
def chartLabel {N : ℕ} (tag : ℕ) : Option (Fin N) → ℕ
  | none => tag
  | some j => j.val

/-- Labels read by the finite chart: the carried tag and the first `N` labels. -/
abbrev chartLabelSet (tag N : ℕ) : Finset ℕ := insert tag (Finset.range N)

theorem chartLabel_mem {N : ℕ} (tag : ℕ) (o : Option (Fin N)) :
    chartLabel tag o ∈ chartLabelSet tag N := by
  cases o with
  | none => exact Finset.mem_insert_self _ _
  | some j => exact Finset.mem_insert_of_mem (Finset.mem_range.mpr j.isLt)

/-- The Brownian array coordinate read by a chart coordinate slot. -/
def chartPair {N : ℕ} (tag : ℕ) (c : Fin 2 × Option (Fin N)) : chartLabelSet tag N × Fin 2 :=
  (⟨chartLabel tag c.2, chartLabel_mem tag c.2⟩, c.1)

theorem chartPair_eq_iff {N : ℕ} (tag : ℕ) (c c' : Fin 2 × Option (Fin N)) :
    chartPair tag c = chartPair tag c' ↔ chartLabel tag c.2 = chartLabel tag c'.2 ∧ c.1 = c'.1 := by
  simp [chartPair, Prod.ext_iff]

/-- Real basis of the finite chart, dual to `chartCoord`. -/
def chartBasis (N : ℕ) : Fin 2 × Option (Fin N) → ℂ × (Fin N → ℂ)
  | (d, none) => (realBasis d, 0)
  | (d, some j) => (0, Pi.single j (realBasis d))

theorem realBasis_expand (z : ℂ) : ∑ d : Fin 2, inner ℝ (realBasis d) z • realBasis d = z := by
  rw [Fin.sum_univ_two]
  apply Complex.ext <;> simp [realBasis, Complex.inner]

theorem chartBasis_expand {N : ℕ} (v : ℂ × (Fin N → ℂ)) :
    ∑ c, chartCoord N c v • chartBasis N c = v := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option, chartCoord, chartBasis, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum, Prod.fst_add, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
      add_zero]
    exact realBasis_expand v.1
  · funext j
    simp only [Prod.snd_sum, Prod.snd_add, Prod.smul_snd, smul_zero, zero_add,
      Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact realBasis_expand (v.2 j)

theorem clm_chartBasis_expand {N : ℕ} (φ : (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ) (v : ℂ × (Fin N → ℂ)) :
    φ v = ∑ c, chartCoord N c v * φ (chartBasis N c) := by
  conv_lhs => rw [← chartBasis_expand v]
  simp [map_sum, map_smul, smul_eq_mul]

private theorem sum_fin_ite_val_eq {N : ℕ} (tag : ℕ) (f : Fin N → ℝ) :
    (∑ j : Fin N, if (j:ℕ) = tag then f j else 0) = if h : tag < N then f ⟨tag, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨tag, h⟩]
    · simp
    · intro j _ hj
      simp only [ite_eq_right_iff]
      exact fun hv => absurd (Fin.ext hv) hj
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    simp only [ite_eq_right_iff]
    intro hv
    exact absurd (hv ▸ j.isLt) h

private theorem sum_fin_ite_eq_val {N : ℕ} (tag : ℕ) (f : Fin N → ℝ) :
    (∑ j : Fin N, if tag = (j:ℕ) then f j else 0) = if h : tag < N then f ⟨tag, h⟩ else 0 := by
  simp_rw [eq_comm (a := tag)]
  exact sum_fin_ite_val_eq tag f

/-- The chart trace is the covariance contraction of the duplicated Brownian chart
coordinates: two slots are correlated exactly when they read the same label and the same
real direction. -/
theorem chartTrace_eq_sum {N : ℕ} (tag : ℕ) (a b : (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ) :
    chartTrace tag a b = ∑ c, ∑ c', a (chartBasis N c) * b (chartBasis N c') *
      (if chartPair tag c = chartPair tag c' then 1 else 0) := by
  classical
  simp only [chartPair_eq_iff, Fintype.sum_prod_type, Fintype.sum_option, Fin.sum_univ_two,
    chartBasis, chartLabel, mul_ite, mul_one, mul_zero, Fin.isValue]
  simp only [and_true, zero_ne_one, one_ne_zero, and_false, ite_false, ite_true, add_zero,
    zero_add, Finset.sum_const_zero]
  simp only [Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_add_distrib,
    sum_fin_ite_eq_val, sum_fin_ite_val_eq]
  unfold chartTrace
  rw [Fin.sum_univ_two]
  by_cases h : tag < N
  · simp only [h, dite_true]
    ring
  · simp only [h, dite_false]
    ring

end ChartBasis

section ChartDriverDecomposition

open Ginibre.Dirichlet.CharacteristicBrownian (coord)

/-- Brownian drivers read by the finite chart of a counted path. -/
def chartDriver (N : ℕ) (r : ℝ≥0) (p : ℕ × ConfigPath) : ℂ × (Fin N → ℂ) :=
  (RootedSDE.BLabel p.1 r p.2, fun j => RootedSDE.BLabel j r p.2)

/-- Drift primitives read by the finite chart of a counted path. -/
def chartDrift (N : ℕ) (r : ℝ≥0) (p : ℕ × ConfigPath) : ℂ × (Fin N → ℂ) :=
  (LabelOccupation.forceTime p.1 r p.2, fun j => LabelOccupation.forceTime j r p.2)

/-- The finite chart is its start plus Brownian drivers plus drift primitives. -/
theorem chartPoint_eq_driver_add_drift (N : ℕ) (r : ℝ≥0) (p : ℕ × ConfigPath) :
    chartPoint N r p = chartPoint N 0 p + chartDriver N r p + chartDrift N r p := by
  refine Prod.ext ?_ (funext fun j => ?_) <;>
    simp [chartPoint, chartDriver, chartDrift, RootedSDE.BLabel, LabelChartMartingale.labelDriver] <;>
    ring

theorem chartPoint_sub (N : ℕ) (u v : ℝ≥0) (p : ℕ × ConfigPath) :
    chartPoint N u p - chartPoint N v p =
      (chartDriver N u p - chartDriver N v p) + (chartDrift N u p - chartDrift N v p) := by
  rw [chartPoint_eq_driver_add_drift N u p, chartPoint_eq_driver_add_drift N v p]
  abel

theorem inner_realBasis_eq_coord (d : Fin 2) (z : ℂ) : inner ℝ (realBasis d) z = coord d z := by
  fin_cases d <;> simp [realBasis, coord, Complex.inner]

private theorem chartCoord_driver {N : ℕ} (c : Fin 2 × Option (Fin N)) (s t : ℝ≥0) (i : ℕ)
    (w : ConfigPath) :
    chartCoord N c (chartDriver N t (i,w) - chartDriver N s (i,w)) =
      labIncr (chartLabelSet i N) s t w (chartPair i c) := by
  rcases c with ⟨d, _ | j⟩ <;>
  · simp only [chartCoord, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
      inner_realBasis_eq_coord]
    rfl

/-- Algebraic Brownian error of one step, expanded into centered coordinate products. -/
private theorem driver_step_error {N : ℕ} (i : ℕ) (α β : (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ)
    (s t : ℝ≥0) (w : ConfigPath) :
    α (chartDriver N t (i,w) - chartDriver N s (i,w)) *
        β (chartDriver N t (i,w) - chartDriver N s (i,w)) -
      chartTrace i α β * ((t:ℝ) - (s:ℝ)) =
    ∑ c, ∑ c', α (chartBasis N c) * β (chartBasis N c') *
      labPairError (chartLabelSet i N) (chartPair i c) (chartPair i c') s t w := by
  classical
  rw [clm_chartBasis_expand α, clm_chartBasis_expand β, chartTrace_eq_sum, Finset.sum_mul_sum,
    Finset.sum_mul]
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  simp only [chartCoord_driver, labPairError]
  split_ifs <;> ring

end ChartDriverDecomposition

section ChartRowBrownian

private theorem chartPoint_row_adapted (N i : ℕ) (r : ℝ≥0) :
    Measurable[LabelChartMartingale.history r] (fun w => chartPoint N r (i,w)) := by
  let : MeasurableSpace ConfigPath := LabelChartMartingale.history r
  exact (LabelOccupation.label_past_equilibrium i r).1.prodMk
    (measurable_pi_iff.mpr fun j => (LabelOccupation.label_past_equilibrium j r).1)

private theorem segmentTime_step_le {s t : ℝ≥0} (n k : ℕ) :
    segmentTime s t n k ≤ segmentTime s t n (k+1) :=
  segmentTime_mono s t n (Nat.le_succ k)

/-- Predictable bounded weights against one centered coordinate product: an `L²` bound at
the dyadic mesh rate. -/
private theorem row_weighted_pair_secondMoment (N i : ℕ) (p q : chartLabelSet i N × Fin 2)
    {ψ : ℂ × (Fin N → ℂ) → ℝ} (hψ : Measurable ψ) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ z, |ψ z| ≤ K)
    {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) :
    MemLp (fun w => ∑ k ∈ Finset.range (2^n), ψ (chartPoint N (segmentTime s t n k) (i,w)) *
        labPairError (chartLabelSet i N) p q (segmentTime s t n k) (segmentTime s t n (k+1)) w)
        2 completedEquilibrium ∧
    (∫ w, (∑ k ∈ Finset.range (2^n), ψ (chartPoint N (segmentTime s t n k) (i,w)) *
        labPairError (chartLabelSet i N) p q (segmentTime s t n k) (segmentTime s t n (k+1)) w)^2
        ∂completedEquilibrium) ≤ K^2 * (8 * ((t:ℝ) - (s:ℝ))^2 / ((2^n:ℕ):ℝ)) := by
  let q' := segmentTime s t n
  have hq : Monotone q' := segmentTime_mono s t n
  let D (k : ℕ) := labPairError (chartLabelSet i N) p q (q' k) (q' (k+1))
  let W (k : ℕ) (w : ConfigPath) := ψ (chartPoint N (q' k) (i,w))
  have hW (k : ℕ) : Measurable[LabelChartMartingale.history (q' k)] (W k) :=
    hψ.comp (chartPoint_row_adapted N i (q' k))
  have hWD (k : ℕ) : MemLp (fun w => W k w * D k w) 2 completedEquilibrium := by
    have hWa : Measurable[ambient equilibrium] (W k) :=
      (hW k).mono (LabelChartMartingale.history.le _) le_rfl
    exact ((labPairError_memLp _ p q (segmentTime_step_le n k)).norm.const_mul K).of_le
      (hWa.aestronglyMeasurable.mul (labPairError_memLp _ p q (segmentTime_step_le n k)).aestronglyMeasurable)
      (Eventually.of_forall fun w => by
        rw [norm_mul, Real.norm_eq_abs (W k w), norm_mul, Real.norm_of_nonneg hK, norm_norm]
        exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
  refine ⟨memLp_finsetSum _ fun k _ => hWD k, ?_⟩
  have h := gen_weighted_centered_sum_le (μ := completedEquilibrium)
    (F := LabelChartMartingale.history) hq (n := 2^n) (D := D) (W := W) hK
    (fun k _ => labPairError_memLp _ p q (segmentTime_step_le n k))
    (fun k _ => labPairError_measurable _ p q (segmentTime_step_le n k))
    (fun k _ _ hC => labPairError_centered _ p q (segmentTime_step_le n k) hC)
    (fun k _ => hW k) (fun k _ w => hb _)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg K))
  calc
    _ ≤ ∑ _k ∈ Finset.range (2^n), 8 * (((t:ℝ) - (s:ℝ)) / ((2^n:ℕ):ℝ))^2 := by
      apply Finset.sum_le_sum
      intro k _
      have h8 := (labPairError_sq_integral (chartLabelSet i N) p q (segmentTime_step_le (s := s)
        (t := t) n k)).2
      rwa [segmentTime_step hst] at h8
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hden : ((2^n : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at hden ⊢
      field_simp

private theorem row_weighted_pair_inProb (N i : ℕ) (p q : chartLabelSet i N × Fin 2)
    {ψ : ℂ × (Fin N → ℂ) → ℝ} (hψ : Measurable ψ) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ z, |ψ z| ≤ K)
    {s t : ℝ≥0} (hst : s ≤ t) :
    InProb equilibrium atTop (fun n w =>
      ∑ k ∈ Finset.range (2^n), ψ (chartPoint N (segmentTime s t n k) (i,w)) *
        labPairError (chartLabelSet i N) p q (segmentTime s t n k) (segmentTime s t n (k+1)) w) 0 := by
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
      (K^2 * (8 * ((t:ℝ) - (s:ℝ))^2 / ((2^n:ℕ):ℝ)) / ε^2)) atTop (𝓝 0) := by
    have h := ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num)).tendsto_atTop_zero).const_mul (K^2 * (8 * ((t:ℝ) - (s:ℝ))^2) / ε^2)
    rw [mul_zero] at h
    have h' := (ENNReal.continuous_ofReal.tendsto _).comp h
    rw [ENNReal.ofReal_zero] at h'
    refine h'.congr fun n => ?_
    simp only [Function.comp_apply]
    congr 1
    rw [one_div, inv_pow]
    push_cast
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => ?_)
  obtain ⟨hL, hM⟩ := row_weighted_pair_secondMoment N i p q hψ hK hb hst n
  simp only [sub_zero]
  rw [← completedEquilibrium_apply]
  refine (gen_measure_abs_gt_le hL hε).trans (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right hM (sq_nonneg ε)

end ChartRowBrownian

section ChartRowTruncated

/-- Truncation of a covector field outside the closed ball of radius `R`. -/
private def chartTrunc {N : ℕ} (R : ℝ) (a : ℂ × (Fin N → ℂ) → (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ)
    (z : ℂ × (Fin N → ℂ)) : (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ :=
  if ‖z‖ ≤ R then a z else 0

private theorem chartTrunc_apply_measurable {N : ℕ} (R : ℝ)
    {a : ℂ × (Fin N → ℂ) → (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ} (ha : Continuous a)
    (v : ℂ × (Fin N → ℂ)) : Measurable (fun z => chartTrunc R a z v) := by
  have he : (fun z => chartTrunc R a z v) = fun z => if ‖z‖ ≤ R then a z v else 0 := by
    funext z
    unfold chartTrunc
    split_ifs <;> simp
  rw [he]
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (ha.clm_apply continuous_const).measurable measurable_const

private theorem chartField_bound {N : ℕ} (R : ℝ)
    {a : ℂ × (Fin N → ℂ) → (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ} (ha : Continuous a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖z‖ ≤ R → ‖a z‖ ≤ K := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ × (Fin N → ℂ)) R).exists_bound_of_continuousOn
    ha.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z hz => (hC z ?_).trans (le_max_left _ _)⟩
  rwa [mem_closedBall_zero_iff]

private theorem chartTrunc_norm_le {N : ℕ} {R K : ℝ} (hK : 0 ≤ K)
    {a : ℂ × (Fin N → ℂ) → (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ} (h : ∀ z, ‖z‖ ≤ R → ‖a z‖ ≤ K)
    (z : ℂ × (Fin N → ℂ)) : ‖chartTrunc R a z‖ ≤ K := by
  unfold chartTrunc
  split_ifs with hz
  · exact h z hz
  · simpa using hK

private theorem norm_chartBasis_le {N : ℕ} (c : Fin 2 × Option (Fin N)) : ‖chartBasis N c‖ ≤ 1 := by
  have hb (d : Fin 2) : ‖realBasis d‖ = 1 := by
    fin_cases d <;> simp [realBasis]
  rcases c with ⟨d, _ | j⟩
  · simp only [chartBasis, Prod.norm_def, hb, norm_zero]; simp
  · simp only [chartBasis, Prod.norm_def, Pi.norm_single, hb, norm_zero]; simp

/-- Truncated predictable chart weights against the Brownian chart increments. -/
private theorem row_trunc_brownian_inProb (N i : ℕ)
    {a b : ℂ × (Fin N → ℂ) → (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ} (ha : Continuous a) (hb : Continuous b)
    (R : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    InProb equilibrium atTop (fun n w => ∑ k ∈ Finset.range (2^n),
      (chartTrunc R a (chartPoint N (segmentTime s t n k) (i,w))
          (chartDriver N (segmentTime s t n (k+1)) (i,w) - chartDriver N (segmentTime s t n k) (i,w)) *
        chartTrunc R b (chartPoint N (segmentTime s t n k) (i,w))
          (chartDriver N (segmentTime s t n (k+1)) (i,w) - chartDriver N (segmentTime s t n k) (i,w)) -
        chartTrace i (chartTrunc R a (chartPoint N (segmentTime s t n k) (i,w)))
          (chartTrunc R b (chartPoint N (segmentTime s t n k) (i,w))) *
          ((segmentTime s t n (k+1) : ℝ) - (segmentTime s t n k : ℝ)))) 0 := by
  obtain ⟨Ka, hKa, hA⟩ := chartField_bound R ha
  obtain ⟨Kb, hKb, hB⟩ := chartField_bound R hb
  let ψ (c c' : Fin 2 × Option (Fin N)) (z : ℂ × (Fin N → ℂ)) : ℝ :=
    chartTrunc R a z (chartBasis N c) * chartTrunc R b z (chartBasis N c')
  have hψm (c c' : Fin 2 × Option (Fin N)) : Measurable (ψ c c') :=
    (chartTrunc_apply_measurable R ha _).mul (chartTrunc_apply_measurable R hb _)
  have hψb (c c' : Fin 2 × Option (Fin N)) (z : ℂ × (Fin N → ℂ)) : |ψ c c' z| ≤ Ka * Kb := by
    have h1 : ‖chartTrunc R a z (chartBasis N c)‖ ≤ Ka :=
      ((chartTrunc R a z).le_opNorm _).trans (by
        nlinarith [chartTrunc_norm_le hKa hA z, norm_chartBasis_le c, norm_nonneg (chartTrunc R a z),
          norm_nonneg (chartBasis N c)])
    have h2 : ‖chartTrunc R b z (chartBasis N c')‖ ≤ Kb :=
      ((chartTrunc R b z).le_opNorm _).trans (by
        nlinarith [chartTrunc_norm_le hKb hB z, norm_chartBasis_le c', norm_nonneg (chartTrunc R b z),
          norm_nonneg (chartBasis N c')])
    rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact mul_le_mul h1 h2 (norm_nonneg _) hKa
  have he : (fun n w => ∑ k ∈ Finset.range (2^n),
      (chartTrunc R a (chartPoint N (segmentTime s t n k) (i,w))
          (chartDriver N (segmentTime s t n (k+1)) (i,w) - chartDriver N (segmentTime s t n k) (i,w)) *
        chartTrunc R b (chartPoint N (segmentTime s t n k) (i,w))
          (chartDriver N (segmentTime s t n (k+1)) (i,w) - chartDriver N (segmentTime s t n k) (i,w)) -
        chartTrace i (chartTrunc R a (chartPoint N (segmentTime s t n k) (i,w)))
          (chartTrunc R b (chartPoint N (segmentTime s t n k) (i,w))) *
          ((segmentTime s t n (k+1) : ℝ) - (segmentTime s t n k : ℝ)))) =
      fun n w => ∑ c, ∑ c', ∑ k ∈ Finset.range (2^n),
        ψ c c' (chartPoint N (segmentTime s t n k) (i,w)) *
          labPairError (chartLabelSet i N) (chartPair i c) (chartPair i c')
            (segmentTime s t n k) (segmentTime s t n (k+1)) w := by
    funext n w
    simp only [driver_step_error, ψ, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
  rw [he]
  exact inProb_finset_sum _ fun c _ => inProb_finset_sum _ fun c' _ =>
    row_weighted_pair_inProb N i _ _ (hψm c c') (mul_nonneg hKa hKb) (hψb c c') hst

/-- Coordinate quadratic sum of the Brownian chart increments. -/
private def rowDriverSquare (N i : ℕ) (s t : ℝ≥0) (n : ℕ) (w : ConfigPath) : ℝ :=
  ∑ k ∈ Finset.range (2^n), ∑ c : Fin 2 × Option (Fin N),
    (chartCoord N c (chartDriver N (segmentTime s t n (k+1)) (i,w) -
      chartDriver N (segmentTime s t n k) (i,w)))^2

private theorem rowDriverSquare_tight (N i : ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    TightSeq equilibrium (rowDriverSquare N i s t) := by
  let M : ℝ := (Fintype.card (Fin 2 × Option (Fin N)) : ℝ) * ((t:ℝ) - (s:ℝ))
  have hM0 : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
  have hint (n : ℕ) : Integrable (rowDriverSquare N i s t n) completedEquilibrium ∧
      (∫ w, rowDriverSquare N i s t n w ∂completedEquilibrium) = M := by
    have hk (k : ℕ) (c : Fin 2 × Option (Fin N)) :=
      labIncr_sq_integral (chartLabelSet i N) (chartPair i c) (segmentTime_step_le (s := s) (t := t) n k)
    have hrw : rowDriverSquare N i s t n = fun w => ∑ k ∈ Finset.range (2^n),
        ∑ c : Fin 2 × Option (Fin N), (labIncr (chartLabelSet i N) (segmentTime s t n k)
          (segmentTime s t n (k+1)) w (chartPair i c))^2 := by
      funext w
      unfold rowDriverSquare
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by
        rw [chartCoord_driver]
    rw [hrw]
    refine ⟨integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun c _ => (hk k c).1, ?_⟩
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun c _ => (hk k c).1]
    simp_rw [integral_finsetSum _ fun c _ => (hk _ c).1, fun k c => (hk k c).2, segmentTime_step hst]
    rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul,
      nsmul_eq_mul]
    have hden : ((2^n : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [M]
    field_simp
  intro η hη
  obtain ⟨δ, hδ0, hδpos, hδη⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη
  have hδ : 0 < δ := ENNReal.ofReal_pos.mp hδpos
  refine ⟨M/δ + 1, by positivity, Eventually.of_forall fun n => ?_⟩
  have h0 : ∀ w, 0 ≤ rowDriverSquare N i s t n w := fun w =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← completedEquilibrium_apply]
  refine (gen_measure_gt_le (hint n).1 h0 (by positivity)).trans (le_trans ?_ hδη.le)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [(hint n).2, div_le_iff₀ (by positivity)]
  have : M = (M/δ) * δ := by field_simp
  nlinarith

end ChartRowTruncated

section ChartRowPathwise

private theorem segmentTime_mem_Icc {s t : ℝ≥0} (hst : s ≤ t) {n k : ℕ} (hk : k ≤ 2^n) :
    segmentTime s t n k ∈ Icc s t :=
  ⟨(segmentTime_zero s t n).symm.le.trans (segmentTime_mono s t n (Nat.zero_le k)),
    segmentTime_le_end hst n hk⟩

/-- Left Riemann sums of a continuous function along the dyadic subdivisions of a segment. -/
private theorem riemann_segment_tendsto {g : ℝ≥0 → ℝ} (hg : Continuous g) {s t : ℝ≥0}
    (hst : s ≤ t) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (2^n), g (segmentTime s t n k) *
      ((segmentTime s t n (k+1) : ℝ) - (segmentTime s t n k : ℝ)) -
      ((∫ r in (0:ℝ)..(t:ℝ), g r.toNNReal) - ∫ r in (0:ℝ)..(s:ℝ), g r.toNNReal)) atTop (𝓝 0) := by
  let G : ℝ → ℝ := fun r => g r.toNNReal
  have hG : Continuous G := hg.comp continuous_real_toNNReal
  have hGi : ∀ u v : ℝ, IntervalIntegrable G volume u v := fun u v => hG.intervalIntegrable u v
  let x (n k : ℕ) : ℝ := (segmentTime s t n k : ℝ)
  have hsplit (n : ℕ) : (∫ r in (0:ℝ)..(t:ℝ), G r) - ∫ r in (0:ℝ)..(s:ℝ), G r =
      ∑ k ∈ Finset.range (2^n), ∫ r in x n k..x n (k+1), G r := by
    rw [intervalIntegral.integral_interval_sub_left (hGi _ _) (hGi _ _),
      intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hGi _ _)]
    simp [x, segmentTime_zero, segmentTime_end hst]
  have hterm (n k : ℕ) : g (segmentTime s t n k) * (x n (k+1) - x n k) -
      ∫ r in x n k..x n (k+1), G r = ∫ r in x n k..x n (k+1), (G (x n k) - G r) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hGi _ _),
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [G, x, Real.toNNReal_coe]
    ring
  have hts : 0 ≤ (t:ℝ) - (s:ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' := ε / ((t:ℝ) - (s:ℝ) + 1)
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc s t) hg.continuousOn) ε' hε'
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp
    ((segment_mesh_tendsto_zero s t).eventually (gt_mem_nhds hδ))
  refine ⟨n0, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  change |∑ k ∈ Finset.range (2^n), g (segmentTime s t n k) * (x n (k+1) - x n k) -
    ((∫ r in (0:ℝ)..(t:ℝ), G r) - ∫ r in (0:ℝ)..(s:ℝ), G r)| < ε
  rw [hsplit n, ← Finset.sum_sub_distrib]
  simp_rw [hterm]
  have hstep (k : ℕ) : x n (k+1) - x n k = ((t:ℝ) - (s:ℝ)) / ((2^n:ℕ):ℝ) := segmentTime_step hst n k
  have hbd (k : ℕ) (hk : k ∈ Finset.range (2^n)) :
      ‖∫ r in x n k..x n (k+1), (G (x n k) - G r)‖ ≤ ε' * |x n (k+1) - x n k| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    have hk' : k < 2^n := Finset.mem_range.mp hk
    have hle : x n k ≤ x n (k+1) := NNReal.coe_le_coe.mpr (segmentTime_step_le n k)
    rw [uIoc_of_le hle] at hr
    have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans hr.1.le
    have hk1 := segmentTime_mem_Icc hst (n := n) hk'.le
    have hk2 := segmentTime_mem_Icc hst (n := n) (Nat.succ_le_of_lt hk')
    have hrI : r.toNNReal ∈ Icc s t := by
      constructor
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]
        exact (NNReal.coe_le_coe.mpr hk1.1).trans hr.1.le
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]
        exact hr.2.trans (NNReal.coe_le_coe.mpr hk2.2)
    have hd : dist (segmentTime s t n k) r.toNNReal < δ := by
      rw [NNReal.dist_eq, Real.coe_toNNReal _ hr0, abs_sub_comm, abs_of_nonneg (by
        linarith [hr.1])]
      calc r - x n k ≤ x n (k+1) - x n k := by linarith [hr.2]
        _ = _ := hstep k
        _ < δ := hn0 n hn
    have h := hU _ hk1 _ hrI hd
    rw [Real.dist_eq] at h
    simp only [G, x, Real.toNNReal_coe, Real.norm_eq_abs]
    exact h.le
  calc
    _ ≤ ∑ k ∈ Finset.range (2^n), ‖∫ r in x n k..x n (k+1), (G (x n k) - G r)‖ :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (2^n), ε' * |x n (k+1) - x n k| := Finset.sum_le_sum hbd
    _ = ε' * ((t:ℝ) - (s:ℝ)) := by
      simp_rw [hstep]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        abs_of_nonneg (div_nonneg hts (by positivity))]
      have hden : ((2^n : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at hden ⊢
      field_simp
    _ < ε := by
      have h1 : ε' * ((t:ℝ) - (s:ℝ) + 1) = ε := by
        simp only [ε']; field_simp
      nlinarith

/-- Total variation of an interval primitive along the dyadic subdivision. -/
private theorem primitive_segment_variation_le {f : ℝ → ℂ}
    (hf : ∀ u v : ℝ≥0, IntervalIntegrable f volume u v) {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) :
    ∑ k ∈ Finset.range (2^n), ‖(∫ r in (0:ℝ)..(segmentTime s t n (k+1) : ℝ), f r) -
      ∫ r in (0:ℝ)..(segmentTime s t n k : ℝ), f r‖ ≤ ∫ r in (s:ℝ)..(t:ℝ), ‖f r‖ := by
  have h0 : ∀ u v : ℝ≥0, IntervalIntegrable f volume (0:ℝ) u := fun u _ => by
    simpa using hf 0 u
  calc
    _ = ∑ k ∈ Finset.range (2^n),
        ‖∫ r in (segmentTime s t n k : ℝ)..(segmentTime s t n (k+1) : ℝ), f r‖ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_interval_sub_left (h0 _ 0) (h0 _ 0)]
    _ ≤ ∑ k ∈ Finset.range (2^n),
        ∫ r in (segmentTime s t n k : ℝ)..(segmentTime s t n (k+1) : ℝ), ‖f r‖ :=
      Finset.sum_le_sum fun k _ => intervalIntegral.norm_integral_le_integral_norm
        (NNReal.coe_le_coe.mpr (segmentTime_step_le n k))
    _ = _ := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => (hf _ _).norm)]
      simp [segmentTime_zero, segmentTime_end hst]

/-- A continuous path of bounded dyadic variation has vanishing dyadic quadratic sums. -/
private theorem quadratic_tendsto_of_variation {E : Type*} [SeminormedAddCommGroup E]
    {x : ℝ≥0 → E} (hx : Continuous x) {s t : ℝ≥0} (hst : s ≤ t) {V : ℝ}
    (hV : ∀ n : ℕ, ∑ k ∈ Finset.range (2^n),
      ‖x (segmentTime s t n (k+1)) - x (segmentTime s t n k)‖ ≤ V) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (2^n),
      ‖x (segmentTime s t n (k+1)) - x (segmentTime s t n k)‖^2) atTop (𝓝 0) := by
  have hV0 : 0 ≤ V := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hV 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε / (V + 1) := by positivity
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp (continuous_segment_increments_small hx hst hε')
  refine ⟨n0, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
  calc
    _ ≤ ∑ k ∈ Finset.range (2^n), ε / (V + 1) *
        ‖x (segmentTime s t n (k+1)) - x (segmentTime s t n k)‖ := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hn0 n hn k (Finset.mem_range.mp hk)).le (norm_nonneg _)
    _ = ε / (V + 1) * ∑ k ∈ Finset.range (2^n),
        ‖x (segmentTime s t n (k+1)) - x (segmentTime s t n k)‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ ε / (V + 1) * V := mul_le_mul_of_nonneg_left (hV n) hε'.le
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith

private theorem norm_prod_pi_le {N : ℕ} (v : ℂ × (Fin N → ℂ)) : ‖v‖ ≤ ‖v.1‖ + ∑ j, ‖v.2 j‖ := by
  have h2 : ‖v.2‖ ≤ ∑ j, ‖v.2 j‖ :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr fun j =>
      Finset.single_le_sum (f := fun j => ‖v.2 j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    (h2.trans (le_add_of_nonneg_left (norm_nonneg _)))

/-- Dyadic quadratic sum of the drift primitives on one row. -/
private def rowDriftSquare (N i : ℕ) (s t : ℝ≥0) (n : ℕ) (w : ConfigPath) : ℝ :=
  ∑ k ∈ Finset.range (2^n), ‖chartDrift N (segmentTime s t n (k+1)) (i,w) -
    chartDrift N (segmentTime s t n k) (i,w)‖^2

open private ae_force_interval from Ginibre.Dyn.LabelChartMartingaleGlobal
open private measurable_BLabel from Ginibre.Dyn.RootedSDE

private theorem ae_equilibrium_of_completed {P : ConfigPath → Prop}
    (h : ∀ᵐ w ∂completedEquilibrium, P w) : ∀ᵐ w ∂equilibrium, P w :=
  ae_iff.mpr ((completedEquilibrium_apply _).symm.trans (ae_iff.mp h))

private theorem rowDriftSquare_tendsto (N i : ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ w ∂equilibrium, Tendsto (fun n => rowDriftSquare N i s t n w) atTop (𝓝 0) := by
  have hI : ∀ᵐ w ∂equilibrium, ∀ (j : ℕ) (u v : ℝ≥0),
      IntervalIntegrable (fun r => Force2.b (labelY j r.toNNReal w)) volume u v := by
    exact ae_equilibrium_of_completed ae_force_interval
  have hC : ∀ᵐ w ∂equilibrium, ∀ j, RootedSDE.BLabel j 0 w = 0 ∧
      Continuous (fun r => RootedSDE.BLabel j r w) := by
    exact ae_equilibrium_of_completed LabelChartMartingaleGlobal.ae_labelDriver_continuous_start
  filter_upwards [hI, hC] with w hw hc
  have hD : Continuous (fun r => chartDrift N r (i,w)) := by
    have he : (fun r => chartDrift N r (i,w)) =
        fun r => chartPoint N r (i,w) - chartPoint N 0 (i,w) - chartDriver N r (i,w) := by
      funext r
      rw [chartPoint_eq_driver_add_drift N r (i,w)]
      abel
    rw [he]
    exact ((continuous_chartPoint N (i,w)).sub continuous_const).sub
      ((hc i).2.prodMk (continuous_pi fun j => (hc j).2))
  let V : ℝ := (∫ r in (s:ℝ)..(t:ℝ), ‖Force2.b (labelY i r.toNNReal w)‖) +
    ∑ j : Fin N, ∫ r in (s:ℝ)..(t:ℝ), ‖Force2.b (labelY j r.toNNReal w)‖
  refine quadratic_tendsto_of_variation hD hst (V := V) fun n => ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (2^n),
        (‖LabelOccupation.forceTime i (segmentTime s t n (k+1)) w -
            LabelOccupation.forceTime i (segmentTime s t n k) w‖ +
          ∑ j : Fin N, ‖LabelOccupation.forceTime j (segmentTime s t n (k+1)) w -
            LabelOccupation.forceTime j (segmentTime s t n k) w‖) :=
      Finset.sum_le_sum fun k _ => norm_prod_pi_le _
    _ ≤ V := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      exact add_le_add (primitive_segment_variation_le (hw i) hst n)
        (Finset.sum_le_sum fun j _ => primitive_segment_variation_le (hw j) hst n)

private theorem measurable_chartDriver_row (N i : ℕ) (r : ℝ≥0) :
    Measurable (fun w : ConfigPath => chartDriver N r (i,w)) := by
  exact (measurable_BLabel i r).prodMk (measurable_pi_iff.mpr fun j => measurable_BLabel j r)

end ChartRowPathwise

section ChartRowLocalization

/-- Rows whose finite chart stays in the closed ball of radius `R` up to time `t + 1`,
tested at rational times. -/
private def rowGood (N i : ℕ) (t : ℝ≥0) (R : ℕ) : Set ConfigPath :=
  ⋂ q ∈ {q : ℚ | chartRationalTime q ≤ t + 1},
    {w | ‖chartPoint N (chartRationalTime q) (i,w)‖ ≤ R}

private theorem measurableSet_rowGood (N i : ℕ) (t : ℝ≥0) (R : ℕ) :
    MeasurableSet (rowGood N i t R) :=
  MeasurableSet.biInter (Set.to_countable _) fun _ _ =>
    measurableSet_le ((measurable_chartPoint N _).comp (measurable_const.prodMk measurable_id)).norm
      measurable_const

private theorem rowGood_bound {N i : ℕ} {t : ℝ≥0} {R : ℕ} {w : ConfigPath}
    (hw : w ∈ rowGood N i t R) {r : ℝ≥0} (hr : r ≤ t) : ‖chartPoint N r (i,w)‖ ≤ R := by
  by_contra h
  push Not at h
  let O : Set ℝ≥0 := {u | (R:ℝ) < ‖chartPoint N u (i,w)‖} ∩ Iio (t+1)
  have hO : IsOpen O :=
    (isOpen_lt continuous_const (continuous_chartPoint N (i,w)).norm).inter isOpen_Iio
  have hrO : r ∈ O := ⟨h, lt_of_le_of_lt hr (lt_add_one t)⟩
  obtain ⟨q, hq⟩ := chartRationalTime_dense.exists_mem_open hO ⟨r, hrO⟩
  have hq2 : q ∈ {q : ℚ | chartRationalTime q ≤ t + 1} := by
    change chartRationalTime q ≤ t + 1
    exact le_of_lt hq.2
  have hmem : ‖chartPoint N (chartRationalTime q) (i,w)‖ ≤ R := mem_iInter₂.mp hw q hq2
  exact absurd hmem (not_le.mpr hq.1)

private theorem rowGood_compl_tendsto (N i : ℕ) (t : ℝ≥0) :
    Tendsto (fun R : ℕ => equilibrium (rowGood N i t R)ᶜ) atTop (𝓝 0) := by
  have hanti : Antitone (fun R : ℕ => (rowGood N i t R)ᶜ) := by
    intro R R' h
    apply compl_subset_compl.mpr
    intro w hw
    refine mem_iInter₂.mpr fun q hq => ?_
    have hmem : ‖chartPoint N (chartRationalTime q) (i,w)‖ ≤ R := mem_iInter₂.mp hw q hq
    exact hmem.trans (Nat.cast_le.mpr h)
  have hempty : (⋂ R : ℕ, (rowGood N i t R)ᶜ) = ∅ := by
    ext w
    simp only [mem_iInter, mem_compl_iff, mem_empty_iff_false, iff_false, not_forall, not_not]
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := t+1)).exists_bound_of_continuousOn
      (continuous_chartPoint N (i,w)).continuousOn
    obtain ⟨R, hR⟩ := exists_nat_ge C
    exact ⟨R, mem_iInter₂.mpr fun q hq => (hC _ ⟨zero_le, hq⟩).trans hR⟩
  have h := tendsto_measure_iInter_atTop (μ := equilibrium)
    (fun R => (measurableSet_rowGood N i t R).compl.nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rwa [hempty, measure_empty] at h

private theorem measurable_chartPoint_joint (N i : ℕ) :
    Measurable (fun p : ConfigPath × ℝ => chartPoint N p.2.toNNReal (i,p.1)) := by
  have hj (j : ℕ) : Measurable (fun p : ConfigPath × ℝ => labelX j p.2.toNNReal p.1) :=
    (LabelOccupation.measurable_labelX j).comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  exact (hj i).prodMk (measurable_pi_iff.mpr fun j => hj j)

private theorem measurable_row_timeIntegral {N : ℕ} (i : ℕ) {h : ℂ × (Fin N → ℂ) → ℝ}
    (hh : Measurable h) (t : ℝ≥0) :
    Measurable (fun w : ConfigPath => ∫ r in (0:ℝ)..(t:ℝ), h (chartPoint N r.toNNReal (i,w))) := by
  have hm : StronglyMeasurable (fun p : ConfigPath × ℝ => h (chartPoint N p.2.toNNReal (i,p.1))) :=
    (hh.comp (measurable_chartPoint_joint N i)).stronglyMeasurable
  have hi := hm.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) t))
  have he : (fun w : ConfigPath => ∫ r in (0:ℝ)..(t:ℝ), h (chartPoint N r.toNNReal (i,w))) =
      fun w => ∫ r in Ioc (0:ℝ) t, h (chartPoint N r.toNNReal (i,w)) := by
    funext w
    exact intervalIntegral.integral_of_le t.coe_nonneg
  rw [he]
  exact hi.measurable

private theorem continuous_chartTrace_field {N : ℕ} (i : ℕ)
    {a b : ℂ × (Fin N → ℂ) → (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun z => chartTrace i (a z) (b z) := by
  unfold chartTrace
  refine continuous_finsetSum _ fun d _ => ?_
  by_cases h : i < N
  · simp only [h, dite_true]
    fun_prop
  · simp only [h, dite_false, add_zero]
    fun_prop

private theorem measurable_chartDrift_row (N i : ℕ) (r : ℝ≥0) :
    Measurable (fun w : ConfigPath => chartDrift N r (i,w)) := by
  have he : (fun w : ConfigPath => chartDrift N r (i,w)) =
      fun w => chartPoint N r (i,w) - chartPoint N 0 (i,w) - chartDriver N r (i,w) := by
    funext w
    rw [chartPoint_eq_driver_add_drift N r (i,w)]
    abel
  rw [he]
  have hp (u : ℝ≥0) : Measurable (fun w : ConfigPath => chartPoint N u (i,w)) :=
    (measurable_chartPoint N u).comp (measurable_const.prodMk measurable_id)
  exact ((hp r).sub (hp 0)).sub (measurable_chartDriver_row N i r)

private theorem clm_pair_perturb_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α β : E →L[ℝ] ℝ) (ω δ : E) {θ : ℝ} (hθ : |θ| ≤ 1) :
    |α (ω + θ • δ) * β (ω + δ) - α ω * β ω| ≤ ‖α‖ * ‖β‖ * (2 * ‖ω‖ * ‖δ‖ + ‖δ‖^2) := by
  have he : α (ω + θ • δ) * β (ω + δ) - α ω * β ω = θ * (α δ * β (ω + δ)) + α ω * β δ := by
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  rw [he]
  have h1 : |α δ * β (ω + δ)| ≤ ‖α‖ * ‖β‖ * (‖δ‖ * (‖ω‖ + ‖δ‖)) := by
    rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    calc ‖α δ‖ * ‖β (ω + δ)‖ ≤ (‖α‖ * ‖δ‖) * (‖β‖ * ‖ω + δ‖) :=
          mul_le_mul (α.le_opNorm δ) (β.le_opNorm _) (norm_nonneg _) (by positivity)
      _ ≤ (‖α‖ * ‖δ‖) * (‖β‖ * (‖ω‖ + ‖δ‖)) := by gcongr; exact norm_add_le _ _
      _ = _ := by ring
  have h2 : |α ω * β δ| ≤ ‖α‖ * ‖β‖ * (‖ω‖ * ‖δ‖) := by
    rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    calc ‖α ω‖ * ‖β δ‖ ≤ (‖α‖ * ‖ω‖) * (‖β‖ * ‖δ‖) :=
          mul_le_mul (α.le_opNorm ω) (β.le_opNorm _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h3 : |θ * (α δ * β (ω + δ))| ≤ ‖α‖ * ‖β‖ * (‖δ‖ * (‖ω‖ + ‖δ‖)) := by
    rw [abs_mul]
    calc |θ| * |α δ * β (ω + δ)| ≤ 1 * |α δ * β (ω + δ)| :=
          mul_le_mul_of_nonneg_right hθ (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h1
  calc _ ≤ |θ * (α δ * β (ω + δ))| + |α ω * β δ| := abs_add_le _ _
    _ ≤ ‖α‖ * ‖β‖ * (‖δ‖ * (‖ω‖ + ‖δ‖)) + ‖α‖ * ‖β‖ * (‖ω‖ * ‖δ‖) := add_le_add h3 h2
    _ = _ := by ring

private theorem sqrt_le_one_add {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ 1 + x := by
  nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]

end ChartRowLocalization

section ChartRowMain

/-- The weighted dyadic covariation error on one selected laboratory row. The left
increment is the Brownian chart increment plus `θ` times the drift increment. -/
private theorem row_weighted_inProb (N i : ℕ)
    {a b : ℂ × (Fin N → ℂ) → (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ} (ha : Continuous a) (hb : Continuous b)
    {θ : ℝ} (hθ : |θ| ≤ 1) {s t : ℝ≥0} (hst : s ≤ t) :
    InProb equilibrium atTop (fun n w =>
      ∑ k ∈ Finset.range (2^n),
        a (chartPoint N (segmentTime s t n k) (i,w))
          ((chartDriver N (segmentTime s t n (k+1)) (i,w) - chartDriver N (segmentTime s t n k) (i,w)) +
            θ • (chartDrift N (segmentTime s t n (k+1)) (i,w) -
              chartDrift N (segmentTime s t n k) (i,w))) *
        b (chartPoint N (segmentTime s t n k) (i,w))
          (chartPoint N (segmentTime s t n (k+1)) (i,w) - chartPoint N (segmentTime s t n k) (i,w)) -
      ((∫ r in (0:ℝ)..(t:ℝ), chartTrace i (a (chartPoint N r.toNNReal (i,w)))
          (b (chartPoint N r.toNNReal (i,w)))) -
        ∫ r in (0:ℝ)..(s:ℝ), chartTrace i (a (chartPoint N r.toNNReal (i,w)))
          (b (chartPoint N r.toNNReal (i,w))))) 0 := by
  let Z (n k : ℕ) (w : ConfigPath) := chartPoint N (segmentTime s t n k) (i,w)
  let ω (n k : ℕ) (w : ConfigPath) :=
    chartDriver N (segmentTime s t n (k+1)) (i,w) - chartDriver N (segmentTime s t n k) (i,w)
  let δ (n k : ℕ) (w : ConfigPath) :=
    chartDrift N (segmentTime s t n (k+1)) (i,w) - chartDrift N (segmentTime s t n k) (i,w)
  let dt (n k : ℕ) : ℝ := (segmentTime s t n (k+1) : ℝ) - (segmentTime s t n k : ℝ)
  let I (u : ℝ≥0) (w : ConfigPath) : ℝ := ∫ r in (0:ℝ)..(u:ℝ),
    chartTrace i (a (chartPoint N r.toNNReal (i,w))) (b (chartPoint N r.toNNReal (i,w)))
  let T1 (n : ℕ) (w : ConfigPath) : ℝ := ∑ k ∈ Finset.range (2^n),
    (a (Z n k w) (ω n k w + θ • δ n k w) * b (Z n k w) (ω n k w + δ n k w) -
      a (Z n k w) (ω n k w) * b (Z n k w) (ω n k w))
  let T2 (n : ℕ) (w : ConfigPath) : ℝ := ∑ k ∈ Finset.range (2^n),
    (a (Z n k w) (ω n k w) * b (Z n k w) (ω n k w) - chartTrace i (a (Z n k w)) (b (Z n k w)) * dt n k)
  let T3 (n : ℕ) (w : ConfigPath) : ℝ := ∑ k ∈ Finset.range (2^n),
    chartTrace i (a (Z n k w)) (b (Z n k w)) * dt n k - (I t w - I s w)
  have hsplit (n : ℕ) (w : ConfigPath) :
      (∑ k ∈ Finset.range (2^n),
        a (chartPoint N (segmentTime s t n k) (i,w))
          ((chartDriver N (segmentTime s t n (k+1)) (i,w) - chartDriver N (segmentTime s t n k) (i,w)) +
            θ • (chartDrift N (segmentTime s t n (k+1)) (i,w) -
              chartDrift N (segmentTime s t n k) (i,w))) *
        b (chartPoint N (segmentTime s t n k) (i,w))
          (chartPoint N (segmentTime s t n (k+1)) (i,w) - chartPoint N (segmentTime s t n k) (i,w)) -
      (I t w - I s w)) = (T1 n w + T2 n w) + T3 n w := by
    simp only [T1, T2, T3, Finset.sum_sub_distrib, chartPoint_sub]
    ring
  -- the Riemann term
  have hZm (n k : ℕ) : Measurable (Z n k) :=
    (measurable_chartPoint N _).comp (measurable_const.prodMk measurable_id)
  have hTr := continuous_chartTrace_field i ha hb
  have hT3 : InProb equilibrium atTop T3 0 := by
    refine inProb_of_tendsto_ae (fun n => ?_) (Eventually.of_forall fun w => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      refine (Finset.measurable_sum _ fun k _ => (hTr.measurable.comp (hZm n k)).mul_const _).sub
        ((measurable_row_timeIntegral i hTr.measurable t).sub (measurable_row_timeIntegral i hTr.measurable s))
    · exact riemann_segment_tendsto (g := fun r => chartTrace i (a (chartPoint N r (i,w)))
        (b (chartPoint N r (i,w)))) (hTr.comp (continuous_chartPoint N (i,w))) hst
  -- the localized Brownian and drift terms
  have hT12 : InProb equilibrium atTop (fun n w => T1 n w + T2 n w) 0 := by
    refine inProb_of_localized (rowGood_compl_tendsto N i t) fun R => ?_
    obtain ⟨Ka, hKa, hA⟩ := chartField_bound (R:ℝ) ha
    obtain ⟨Kb, hKb, hB⟩ := chartField_bound (R:ℝ) hb
    let K := Ka * Kb
    have hK : 0 ≤ K := mul_nonneg hKa hKb
    let SD := rowDriftSquare N i s t
    let SW := rowDriverSquare N i s t
    have hSD0 (n : ℕ) (w : ConfigPath) : 0 ≤ SD n w :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hSW0 (n : ℕ) (w : ConfigPath) : 0 ≤ SW n w :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    let A (n : ℕ) (w : ConfigPath) : ℝ :=
      K * (Real.sqrt (SD n w) * (2 * Real.sqrt (SW n w) + Real.sqrt (SD n w)))
    have hA0 (n : ℕ) (w : ConfigPath) : 0 ≤ A n w := by positivity
    let T2R (n : ℕ) (w : ConfigPath) : ℝ := ∑ k ∈ Finset.range (2^n),
      (chartTrunc R a (chartPoint N (segmentTime s t n k) (i,w))
          (chartDriver N (segmentTime s t n (k+1)) (i,w) - chartDriver N (segmentTime s t n k) (i,w)) *
        chartTrunc R b (chartPoint N (segmentTime s t n k) (i,w))
          (chartDriver N (segmentTime s t n (k+1)) (i,w) - chartDriver N (segmentTime s t n k) (i,w)) -
        chartTrace i (chartTrunc R a (chartPoint N (segmentTime s t n k) (i,w)))
          (chartTrunc R b (chartPoint N (segmentTime s t n k) (i,w))) *
          ((segmentTime s t n (k+1) : ℝ) - (segmentTime s t n k : ℝ)))
    have hT2R : InProb equilibrium atTop T2R 0 := row_trunc_brownian_inProb N i ha hb R hst
    have hSDm (n : ℕ) : Measurable (SD n) :=
      Finset.measurable_sum _ fun k _ =>
        ((measurable_chartDrift_row N i _).sub (measurable_chartDrift_row N i _)).norm.pow_const 2
    have hSDae := rowDriftSquare_tendsto N i hst
    have hSDp : InProb equilibrium atTop SD 0 :=
      inProb_of_tendsto_ae (fun n => (hSDm n).aestronglyMeasurable) hSDae
    have hsqrt : InProb equilibrium atTop (fun n w => Real.sqrt (SD n w)) 0 := by
      refine inProb_of_tendsto_ae (fun n => (Real.continuous_sqrt.measurable.comp (hSDm n)).aestronglyMeasurable) ?_
      filter_upwards [hSDae] with w hw
      have h := (Real.continuous_sqrt.tendsto 0).comp hw
      rw [Real.sqrt_zero] at h
      exact h
    have htight : TightSeq equilibrium (fun n w => K * (2 * Real.sqrt (SW n w) + Real.sqrt (SD n w))) := by
      refine tightSeq_mono (B := fun n w => K * (2 * (1 + SW n w) + (1 + SD n w))) (fun n w => ?_) ?_
      · exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
          (sqrt_le_one_add (hSW0 n w)) zero_le_two) (sqrt_le_one_add (hSD0 n w))) hK
      · exact tightSeq_const_mul hK (tightSeq_add (tightSeq_const_mul zero_le_two
          (tightSeq_add (tightSeq_const 1) (rowDriverSquare_tight N i hst)))
          (tightSeq_add (tightSeq_const 1) (tightSeq_of_inProb hSDp)))
    have hAp : InProb equilibrium atTop A 0 :=
      inProb_of_abs_le_mul (A := fun n w => K * (2 * Real.sqrt (SW n w) + Real.sqrt (SD n w)))
        (B := fun n w => Real.sqrt (SD n w)) (fun n w => by
          rw [abs_of_nonneg (hA0 n w)]
          exact le_of_eq (by simp only [A]; ring))
        (fun n w => Real.sqrt_nonneg _) htight hsqrt
    refine ⟨fun n w => |A n w| + |T2R n w|,
      inProb_add_gen (inProb_congr_abs (fun n w => (abs_abs _).le) hAp)
        (inProb_congr_abs (fun n w => (abs_abs _).le) hT2R), fun n w hw => ?_⟩
    have hZR (k : ℕ) (hk : k ∈ Finset.range (2^n)) : ‖Z n k w‖ ≤ R :=
      rowGood_bound hw (segmentTime_le_end hst n (Finset.mem_range.mp hk).le)
    have h2 : T2 n w = T2R n w := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have ha' : chartTrunc R a (Z n k w) = a (Z n k w) := by
        unfold chartTrunc; rw [ite_eq_left_iff.mpr (fun h => absurd (hZR k hk) h)]
      have hb' : chartTrunc R b (Z n k w) = b (Z n k w) := by
        unfold chartTrunc; rw [ite_eq_left_iff.mpr (fun h => absurd (hZR k hk) h)]
      change _ = chartTrunc R a (Z n k w) (ω n k w) * chartTrunc R b (Z n k w) (ω n k w) -
        chartTrace i (chartTrunc R a (Z n k w)) (chartTrunc R b (Z n k w)) * dt n k
      rw [ha', hb']
    have hW : ∑ k ∈ Finset.range (2^n), ‖ω n k w‖^2 ≤ SW n w :=
      Finset.sum_le_sum fun k _ => norm_sq_le_chartCoord _
    have h1 : |T1 n w| ≤ A n w := by
      calc
        _ ≤ ∑ k ∈ Finset.range (2^n), |a (Z n k w) (ω n k w + θ • δ n k w) * b (Z n k w) (ω n k w + δ n k w) -
            a (Z n k w) (ω n k w) * b (Z n k w) (ω n k w)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (2^n), K * (2 * (‖ω n k w‖ * ‖δ n k w‖) + ‖δ n k w‖^2) := by
          refine Finset.sum_le_sum fun k hk => (clm_pair_perturb_le _ _ _ _ hθ).trans ?_
          have hab : ‖a (Z n k w)‖ * ‖b (Z n k w)‖ ≤ K :=
            mul_le_mul (hA _ (hZR k hk)) (hB _ (hZR k hk)) (norm_nonneg _) hKa
          have hpos : 0 ≤ 2 * ‖ω n k w‖ * ‖δ n k w‖ + ‖δ n k w‖^2 := by positivity
          calc _ ≤ K * (2 * ‖ω n k w‖ * ‖δ n k w‖ + ‖δ n k w‖^2) :=
                mul_le_mul_of_nonneg_right hab hpos
            _ = _ := by ring
        _ = K * (2 * ∑ k ∈ Finset.range (2^n), ‖ω n k w‖ * ‖δ n k w‖ + SD n w) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          rfl
        _ ≤ K * (2 * (Real.sqrt (SW n w) * Real.sqrt (SD n w)) + SD n w) := by
          refine mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left ?_ zero_le_two) _) hK
          refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hW) (Real.sqrt_nonneg _)
        _ = A n w := by
          simp only [A]
          have hs' := Real.mul_self_sqrt (hSD0 n w)
          linear_combination (-K) * hs'
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ |A n w| + |T2R n w|), abs_of_nonneg (hA0 n w), ← h2]
    exact (abs_add_le _ _).trans (add_le_add_left h1 _)
  exact inProb_congr_abs (fun n w => le_of_eq (congrArg abs (hsplit n w)))
    (inProb_add_gen hT12 hT3)

end ChartRowMain

section ChartGradientProof

open private measurable_BLabel from Ginibre.Dyn.RootedSDE

/-- The tag driver projection as a chart covector: its chart trace is the tag trace. -/
theorem chartTrace_innerFst {N : ℕ} (tag : ℕ) (e : ℂ) (β : (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ) :
    chartTrace tag ((innerSL ℝ e).comp (ContinuousLinearMap.fst ℝ ℂ (Fin N → ℂ))) β =
      tagTrace tag e β := by
  have h1 : ((e, 0) : ℂ × (Fin N → ℂ)) =
      e.re • (((1:ℂ), 0) : ℂ × (Fin N → ℂ)) + e.im • ((Complex.I, 0) : ℂ × (Fin N → ℂ)) := by
    refine Prod.ext ?_ ?_
    · apply Complex.ext <;> simp
    · simp
  have h2 (j : Fin N) : (((0:ℂ), Pi.single j e) : ℂ × (Fin N → ℂ)) =
      e.re • (((0:ℂ), Pi.single j 1) : ℂ × (Fin N → ℂ)) +
        e.im • (((0:ℂ), Pi.single j Complex.I) : ℂ × (Fin N → ℂ)) := by
    refine Prod.ext (by simp) (funext fun x => ?_)
    by_cases hx : x = j
    · subst hx
      apply Complex.ext <;> simp
    · simp [hx]
  unfold chartTrace tagTrace
  rw [Fin.sum_univ_two]
  by_cases h : tag < N
  · simp only [h, dite_true, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      innerSL_apply_apply, inner_zero_right, zero_mul, Finset.sum_const_zero, add_zero, h1, h2,
      map_add, map_smul, smul_eq_mul]
    simp [realBasis, Complex.inner]
    ring
  · simp only [h, dite_false, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      innerSL_apply_apply, inner_zero_right, zero_mul, Finset.sum_const_zero, add_zero, h1,
      map_add, map_smul, smul_eq_mul]
    simp [realBasis, Complex.inner]

private theorem measurable_chartPoint_row (N i : ℕ) (r : ℝ≥0) :
    Measurable (fun w : ConfigPath => chartPoint N r (i,w)) :=
  (measurable_chartPoint N r).comp (measurable_const.prodMk measurable_id)

/-- Weighted quadratic covariation of the finite labelled chart. -/
theorem ginInf_chartWeightedCovariation : ChartWeightedCovariation := by
  intro N a b ha hb s t hst
  refine counted_inProb_of_rows (fun n => ?_) (fun i => ?_)
  · refine measurable_from_prod_countable_right fun i => ?_
    have hΦ : Continuous (fun x : (ℂ × (Fin N → ℂ)) × (ℂ × (Fin N → ℂ)) =>
        a i x.1 (x.2 - x.1) * b i x.1 (x.2 - x.1)) :=
      ((ha i).comp continuous_fst).clm_apply (continuous_snd.sub continuous_fst) |>.mul
        (((hb i).comp continuous_fst).clm_apply (continuous_snd.sub continuous_fst))
    have hTr := continuous_chartTrace_field i (ha i) (hb i)
    refine (Finset.measurable_sum _ fun k _ => hΦ.measurable.comp
      ((measurable_chartPoint_row N i _).prodMk (measurable_chartPoint_row N i _))).sub
      ((measurable_row_timeIntegral i hTr.measurable t).sub
        (measurable_row_timeIntegral i hTr.measurable s))
  · have h := row_weighted_inProb N i (ha i) (hb i) (θ := 1) (by simp) hst
    refine inProb_congr_abs (fun n w => le_of_eq (congrArg abs ?_)) h
    simp only [chartWeightedCovariation, countedTimeDensity, one_smul, ← chartPoint_sub]

/-- Weighted covariation of the projected tag driver with the finite labelled chart. -/
theorem ginInf_tagWeightedCovariation : TagWeightedCovariation := by
  intro N e b hb s t hst
  let ℓ : (ℂ × (Fin N → ℂ)) →L[ℝ] ℝ :=
    (innerSL ℝ e).comp (ContinuousLinearMap.fst ℝ ℂ (Fin N → ℂ))
  refine counted_inProb_of_rows (fun n => ?_) (fun i => ?_)
  · refine measurable_from_prod_countable_right fun i => ?_
    have hB (r : ℝ≥0) : Measurable (RootedSDE.BLabel i r) := measurable_BLabel i r
    have hΦ : Continuous (fun x : (ℂ × (Fin N → ℂ)) × (ℂ × (Fin N → ℂ)) =>
        b i x.1 (x.2 - x.1)) :=
      ((hb i).comp continuous_fst).clm_apply (continuous_snd.sub continuous_fst)
    have hTr : Continuous (fun z => tagTrace i e (b i z)) := by
      have h := continuous_chartTrace_field i (a := fun _ => ℓ) continuous_const (hb i)
      simpa only [ℓ, chartTrace_innerFst] using h
    refine (Finset.measurable_sum _ fun k _ =>
      ((continuous_const.inner continuous_id).measurable.comp ((hB _).sub (hB _))).mul
        (hΦ.measurable.comp ((measurable_chartPoint_row N i _).prodMk
          (measurable_chartPoint_row N i _)))).sub
      ((measurable_row_timeIntegral i hTr.measurable t).sub
        (measurable_row_timeIntegral i hTr.measurable s))
  · have h := row_weighted_inProb N i (a := fun _ => ℓ) continuous_const (hb i) (θ := 0)
      (by simp) hst
    refine inProb_congr_abs (fun n w => le_of_eq (congrArg abs ?_)) h
    simp only [tagWeightedCovariation, countedTimeDensity, zero_smul, add_zero,
      chartTrace_innerFst, ℓ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      innerSL_apply_apply, chartDriver, Prod.fst_sub]

/-- The weighted labelled-chart covariations hold. -/
theorem ginInf_chartGradientCovariation : ChartGradientCovariation :=
  ⟨ginInf_chartWeightedCovariation, ginInf_tagWeightedCovariation⟩

/-- The rooted mixed bracket and its realization: `P7 → H1`. -/
theorem ginInf_H1_of_P7 : P7 → H1 := fun hp =>
  h1_of_chartGradientRemaining ⟨ginInf_chartGradientCovariation, hp⟩

end ChartGradientProof

end Ginibre.Fluct.RootedMixedBracket
