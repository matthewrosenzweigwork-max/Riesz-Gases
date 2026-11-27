import Ginibre.Dyn.MarkedSemigroup
import Ginibre.Dyn.MarkedChartsFull
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Closed-sheet comparison for the semigroup of the pinned marked Ginibre law. -/

namespace Ginibre.Dyn.MarkedIdentification

open MeasureTheory ProbabilityTheory Set Filter Ginibre.ConfSpace Ginibre.Dirichlet
open TaggedCore MarkedCharts UnmarkedCore
open scoped ENNReal NNReal Topology RealInnerProductSpace


noncomputable section

local notation "Q" => MarkedCounted.Qgin
local notation "P" => GinConfKernel.P
local notation "K" => KilledRows.isolationSheet
local notation "U" => labSheet

/-- Closed-interval survival of a marked branch in a closed sheet. -/
def markedAvoid (a : ℂ) (r R : ℝ) (t : ℝ≥0) : Set MarkedLaw.MarkPath :=
  {v | ∀ s : ℝ≥0, s ≤ t → v s ∈ U a r R}

theorem isClosed_markedAvoid (a : ℂ) (r R : ℝ) (t : ℝ≥0) :
    IsClosed (markedAvoid a r R t) := by
  have h : markedAvoid a r R t =
      ⋂ s : Iic t, (fun v : MarkedLaw.MarkPath => v s.val) ⁻¹' U a r R := by
    ext v
    simp [markedAvoid]
  rw [h]
  exact isClosed_iInter fun s =>
    (isClosed_labSheet a r R).preimage (continuous_eval_const s.val)

/-- The tagged position lies in the inner disk if it stays in the outer disk on the sheet. -/
private theorem tag_mem_inner {a : ℂ} {r R : ℝ} (hr : r < R) {q : Lab}
    {w : DiffusionUniqueness.Path Conf} {v : MarkedLaw.MarkPath}
    (h : MarkedLaw.TaggedPath q w v) {s : ℝ≥0}
    (hw : w s ∈ K a r R) (hv : (v s).1 ∈ Metric.ball a R) :
    (v s).1 ∈ Metric.closedBall a r := by
  let ξ := (⟨w s, hw⟩ : K a r R)
  let x := isolatedAtom hr ξ
  have he := (isolatedAtom_spec hr ξ).2.2
  have hpos : 1 ≤ (w s).toMeasure {(v s).1} := (h.2 s).2.2 ▸ MarkedLaw.one_le_kappa (v s)
  have hcount := congrArg (fun m : Measure ℂ => m {(v s).1}) he
  rw [Measure.restrict_apply (measurableSet_singleton _),
    inter_eq_left.mpr (singleton_subset_iff.mpr hv)] at hcount
  have htag : (v s).1 = x := by
    by_contra hne
    have hzero : Measure.dirac x {(v s).1} = 0 := by
      simp [Measure.dirac_apply', Ne.symm hne]
    rw [hcount, hzero] at hpos
    exact (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 0) hpos
  rw [htag]
  exact (isolatedAtom_spec hr ξ).1

/-- The tracked tag cannot change isolated occurrence along a surviving segment. -/
theorem markedAvoid_iff {a : ℂ} {r R : ℝ} (hr : r < R) {q : Lab}
    (hq : q ∈ U a r R) {w : DiffusionUniqueness.Path Conf} {v : MarkedLaw.MarkPath}
    (h : MarkedLaw.TaggedPath q w v) (t : ℝ≥0) :
    v ∈ markedAvoid a r R t ↔ w ∈ DyadicSurvival.avoid (K a r R)ᶜ t := by
  have hk (s : ℝ≥0) : kappa (v s) = w s := by
    rw [MarkedChartsFull.kappa_eq_markedLaw]
    exact (h.2 s).2.2
  constructor
  · intro hv s hs hh
    exact hh ((hk s) ▸ kappa_mem_sheet hr (hv s hs))
  · intro hw s hs
    have hconf (b : ℝ≥0) (hb : b ≤ t) : w b ∈ K a r R :=
      notMem_compl_iff.mp (hw b hb)
    have hs' : (v s).1 ∈ Metric.closedBall a r := by
      by_contra hs'
      let d (b : ℝ≥0) := dist (v b).1 a
      have hd : Continuous d := (continuous_fst.comp v.continuous).dist continuous_const
      have hzero : d 0 ≤ r := by
        have hv : v 0 = q := h.1
        exact Metric.mem_closedBall.mp (hv.symm ▸ hq.1)
      have hdgt : r < d s := lt_of_not_ge hs'
      let c := (r + min R (d s)) / 2
      have hrc : r < c := by dsimp [c]; linarith [lt_min hr hdgt]
      have hcR : c < R := by dsimp [c]; linarith [min_le_left R (d s)]
      have hcs : c ≤ d s := by dsimp [c]; linarith [min_le_right R (d s)]
      obtain ⟨b, hb, he⟩ := intermediate_value_Icc (show (0 : ℝ≥0) ≤ s from zero_le)
        hd.continuousOn (show c ∈ Icc (d 0) (d s) from ⟨hzero.trans hrc.le, hcs⟩)
      have hb' := tag_mem_inner hr h (hconf b (hb.2.trans hs))
        (Metric.mem_ball.mpr (show d b < R from he ▸ hcR))
      exact hrc.not_ge (he ▸ Metric.mem_closedBall.mp hb')
    have hsR := Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hs').trans_lt hr)
    have hcount := (hconf s hs).2
    rw [← (h.2 s).2.2, MarkedLaw.kappa_toMeasure, Measure.add_apply,
      Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet, indicator_of_mem hsR,
      Pi.one_apply] at hcount
    refine ⟨hs', le_antisymm ?_ bot_le⟩
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp
      (by simpa only [zero_add] using hcount)

/-- The terminal state of a surviving segment is the chart inverse at its unmarked endpoint. -/
theorem markedAvoid_endpoint {a : ℂ} {r R : ℝ} (hr : r < R) {q : Lab}
    {w : DiffusionUniqueness.Path Conf} {v : MarkedLaw.MarkPath}
    (h : MarkedLaw.TaggedPath q w v) {t : ℝ≥0} (hv : v ∈ markedAvoid a r R t) :
    sheetInverse a hr (w t) = v t := by
  have hk : kappa (v t) = w t := MarkedChartsFull.kappa_eq_markedLaw ▸ (h.2 t).2.2
  rw [← hk]
  exact sheetInverse_kappa hr (hv t le_rfl)

/-- Actual killed marked row on the same closed chart as the ordinary killed row. -/
def markedKilledRow (a : ℂ) (r R : ℝ) (t : ℝ≥0) (f : Lab → ℝ) (q : Lab) : ℝ :=
  ∫ v in markedAvoid a r R t, f (v t) ∂Q q

theorem markedKilledRow_measurable (a : ℂ) (r R : ℝ) (t : ℝ≥0) {f : Lab → ℝ}
    (hf : Measurable f) : Measurable (markedKilledRow a r R t f) := by
  let A := markedAvoid a r R t
  have hA := (isClosed_markedAvoid a r R t).measurableSet
  have hF : Measurable (A.indicator (fun v : MarkedLaw.MarkPath => f (v t))) :=
    (hf.comp (ContinuousMap.measurable_eval t)).indicator hA
  change Measurable (fun q : Lab => ∫ v in markedAvoid a r R t, f (v t) ∂Q q)
  simpa only [A, integral_indicator hA] using
    (hF.stronglyMeasurable.integral_kernel (κ := Q)).measurable

theorem markedKilledRow_eq (a : ℂ) {r R : ℝ} (hr : r < R) (t : ℝ≥0)
    {f : Lab → ℝ} (hf : Measurable f) {q : Lab} (hq : q ∈ U a r R)
    (hgood : MarkedLaw.kappa q ∈ MarkedCounted.Sgin) :
    markedKilledRow a r R t f q =
      KilledRows.row (K a r R)ᶜ t (f ∘ sheetInverse a hr) (kappa q) := by
  let A := markedAvoid a r R t
  let B := DyadicSurvival.avoid (K a r R)ᶜ t
  have hA := (isClosed_markedAvoid a r R t).measurableSet
  have hB := DyadicSurvival.measurableSet_avoid (KilledRows.isClosed_isolationSheet a r R).isOpen_compl t
  have hF : Measurable (A.indicator (fun v : MarkedLaw.MarkPath => f (v t))) :=
    (hf.comp (ContinuousMap.measurable_eval t)).indicator hA
  have hQ := MarkedCounted.Qgin_apply (q := q) hgood
  have hvalid := MarkedLaw.ae_valid_and_stay NonCollision.equilibrium_WNE_eq_one (q := q) hgood
  unfold markedKilledRow KilledRows.row
  rw [← integral_indicator hA, ← integral_indicator hB, hQ,
    integral_map (MarkedLaw.measurable_tagMap_at q).aemeasurable hF.aestronglyMeasurable]
  rw [MarkedChartsFull.kappa_eq_markedLaw]
  apply integral_congr_ae
  filter_upwards [hvalid] with w hw
  let v := MarkedLaw.tagMap q w
  have h := MarkedLaw.taggedPath_of_valid hw.1
  change A.indicator (fun v : MarkedLaw.MarkPath => f (v t)) v =
    B.indicator (fun w : DiffusionUniqueness.Path Conf => (f ∘ sheetInverse a hr) (w t)) w
  have he := markedAvoid_iff hr hq h t
  by_cases hv : v ∈ A
  · rw [indicator_of_mem hv, indicator_of_mem (he.mp hv)]
    exact congrArg f (markedAvoid_endpoint hr h hv).symm
  · rw [indicator_of_notMem hv, indicator_of_notMem (fun hh => hv (he.mpr hh))]


/-- The radial log exhaustion as actual vectors of the pinned marked core. -/
def logCore (R : ℝ) (hR : 1 < R) : LabD0 :=
  MarkedSemigroup.tagTest (NonCollision.logExhaust R hR)

theorem logCore_unit (R : ℝ) (hR : 1 < R) (q : Lab) : (logCore R hR).val q ∈ Icc 0 1 :=
  NonCollision.logExhaust_mem_Icc R hR q.1

theorem logCore_one {R : ℝ} (hR : 1 < R) {q : Lab} (hq : ‖q.1‖ ≤ R) :
    (logCore R hR).val q = 1 := NonCollision.logExhaust_one hR hq

private theorem tagTest_core_energy (b : UnmarkedDense.Test) :
    labEnergy (MarkedSemigroup.tagTest b) (MarkedSemigroup.tagTest b) =
      (Real.pi⁻¹ / 2) * ∫ z : ℂ, ‖gradient (b.1 : ℂ → ℝ) z‖ ^ 2 := by
  have hmp : MeasurePreserving (Prod.fst : Lab → ℂ) Γ (ENNReal.ofReal Real.pi⁻¹ • volume) :=
    (show MeasurePreserving (Prod.snd : OccurrenceSemigroup.State → ℂ)
      OccurrenceSemigroup.m (ENNReal.ofReal Real.pi⁻¹ • volume) from
      ⟨measurable_snd, ChartEnergy.particleMeasure_position_marginal⟩).comp
      MarkedSemigroup.measurePreserving_unmark
  rw [labEnergy_eq_integrals]
  have htag (q : Lab) : tagGrad (MarkedSemigroup.tagTest b).val q =
      gradient (b.1 : ℂ → ℝ) q.1 := by
    let f : ℂ → ℝ := b.1
    have h : HasFDerivAt f (fderiv ℝ f q.1) (q.1 + 0) := by
      simpa using (b.2.differentiable (by simp) q.1).hasFDerivAt
    have ht : HasGradientAt (fun h : ℂ => f (q.1 + h)) (gradient f q.1) 0 := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa [Function.comp_def, gradient] using
        h.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).const_add q.1)
    exact ht.gradient
  have hother (q : PointedLab) : otherGrad (MarkedSemigroup.tagTest b).val q = 0 := by
    change gradient (fun _ : ℂ => b.1 q.1.1) 0 = 0
    simp
  have hm : AEStronglyMeasurable (fun z : ℂ => ‖gradient (b.1 : ℂ → ℝ) z‖ ^ 2)
      (Measure.map Prod.fst Γ) :=
    (((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
      (b.2.continuous_fderiv (by simp))).norm.pow 2).aestronglyMeasurable
  simp only [htag, hother, inner_zero_left, integral_zero, add_zero, real_inner_self_eq_norm_sq]
  rw [← integral_map measurable_fst.aemeasurable hm, hmp.map_eq, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le), smul_eq_mul]
  ring

theorem logCore_energy_le {R : ℝ} (hR : 1 < R) {C : ℝ}
    (hC : ∀ s, ‖deriv ChartEnergy.logStep s‖ ≤ C) :
    labEnergy (logCore R hR) (logCore R hR) ≤
      Real.pi * Real.pi⁻¹ * C^2 / Real.log R := by
  unfold logCore
  rw [tagTest_core_energy]
  have h := mul_le_mul_of_nonneg_left (NonCollision.logExhaust_energy_le hR hC)
    (show 0 ≤ Real.pi⁻¹ / 2 by positivity)
  exact h.trans_eq (by ring)

theorem logCore_in_rowForm {R : ℝ} (hR : 1 < R) {C : ℝ}
    (hC : ∀ s, ‖deriv ChartEnergy.logStep s‖ ≤ C) :
    ∃ v : MarkedSemigroup.FormDomain,
      MarkedSemigroup.form.incl v = value (logCore R hR) ∧
      MarkedSemigroup.form.energy v v ≤ Real.pi * Real.pi⁻¹ * C^2 / Real.log R := by
  obtain ⟨v, hv, hE⟩ := MarkedSemigroup.tagTest_in_form (NonCollision.logExhaust R hR)
    (fun z => (NonCollision.logExhaust_mem_Icc R hR z).1)
  exact ⟨v, hv, hE.trans (logCore_energy_le hR hC)⟩

section SheetPivot

variable (a : ℂ) {r R : ℝ} (hr : r < R)

private theorem preserve_sheetInverse :
    MeasurePreserving (sheetInverse a hr) (mu.restrict (K a r R)) (Γ.restrict (U a r R)) :=
  ⟨measurable_sheetInverse a hr, map_sheetInverse a hr⟩

private theorem reinsert_sheetInverse {ξ : Conf} (hξ : ξ ∈ K a r R) :
    kappa (sheetInverse a hr ξ) = ξ := by
  rw [sheetInverse_of_mem hr hξ]
  exact congrArg Subtype.val ((sheetHomeomorph a hr).apply_symm_apply ⟨ξ, hξ⟩)

private theorem mem_sheetInverse {ξ : Conf} (hξ : ξ ∈ K a r R) :
    sheetInverse a hr ξ ∈ U a r R := by
  rw [sheetInverse_of_mem hr hξ]
  exact ((sheetHomeomorph a hr).symm ⟨ξ, hξ⟩).property

private theorem memLp_push (f : LabH) :
    MemLp ((K a r R).indicator (f ∘ sheetInverse a hr)) 2 mu := by
  apply (memLp_indicator_iff_restrict (KilledRows.isClosed_isolationSheet a r R).measurableSet).mpr
  exact ((Lp.memLp f).restrict (U a r R)).comp_measurePreserving (preserve_sheetInverse a hr)

/-- Transport the marked value to the ordinary pivot and extend it by zero. -/
def pushValue (f : LabH) : UnmarkedForm.V :=
  (memLp_push a hr f).toLp _

theorem pushValue_ae (f : LabH) :
    ⇑(pushValue a hr f) =ᵐ[mu] (K a r R).indicator (f ∘ sheetInverse a hr) :=
  (memLp_push a hr f).coeFn_toLp

theorem pushValue_supported (f : LabH) :
    KilledRows.SupportedOff (K a r R)ᶜ (pushValue a hr f) :=
  (pushValue_ae a hr f).mono fun _ hx h => hx.trans (indicator_of_notMem h _)

theorem pushValue_killed_ae (t : ℝ≥0) (f : LabH) :
    let hK := KilledRows.isClosed_isolationSheet a r R
    ⇑(DyadicSurvival.killedOp (K a r R)ᶜ hK.isOpen_compl t (pushValue a hr f)) =ᵐ[mu]
      KilledRows.row (K a r R)ᶜ t (f ∘ sheetInverse a hr) := by
  intro hK
  refine (KilledRows.killedOp_row_ae hK.isOpen_compl t (memLp_push a hr f)).trans
    (Eventually.of_forall fun _ => ?_)
  unfold KilledRows.row
  apply setIntegral_congr_fun (DyadicSurvival.measurableSet_avoid hK.isOpen_compl t)
  intro w hw
  exact indicator_of_mem (notMem_compl_iff.mp (hw t le_rfl)) _

private theorem sheet_ae_good :
    ∀ᵐ ξ ∂mu.restrict (K a r R), ξ ∈ MarkedCounted.Sgin :=
  ae_mono Measure.restrict_le_self (MarkedCounted.ae_counted.mono fun _ h => h.1)

private theorem sheet_integral (F : Lab → ℝ) (hF : Measurable F) :
    (∫ q in U a r R, F q ∂Γ) = ∫ x in K a r R, F (sheetInverse a hr x) ∂mu := by
  calc
    _ = ∫ q, F q ∂(mu.restrict (K a r R)).map (sheetInverse a hr) := by rw [map_sheetInverse]
    _ = _ := integral_map (measurable_sheetInverse a hr).aemeasurable hF.aestronglyMeasurable

/-- The bilinear loss of the actual marked killed rows on the sheet. -/
def markedKilledLoss (a : ℂ) (r R : ℝ) (t : ℝ≥0) (f g : LabH) : ℝ :=
  ∫ q in U a r R, f q * (g q - markedKilledRow a r R t g q) ∂Γ

/-- The marked killed loss is the unmarked killed loss for the transported values. -/
theorem markedKilledLoss_eq (t : ℝ≥0) (f g : LabH) :
    markedKilledLoss a r R t f g =
      ⟪pushValue a hr f, pushValue a hr g -
        DyadicSurvival.killedOp (K a r R)ᶜ
          (KilledRows.isClosed_isolationSheet a r R).isOpen_compl t (pushValue a hr g)⟫ := by
  let hK := KilledRows.isClosed_isolationSheet a r R
  let F := pushValue a hr f
  let G := pushValue a hr g
  let H := DyadicSurvival.killedOp (K a r R)ᶜ hK.isOpen_compl t G
  have hsub := Lp.coeFn_sub G H
  have hm : Measurable (fun q => f q * (g q - markedKilledRow a r R t g q)) :=
    (Lp.stronglyMeasurable f).measurable.mul
      ((Lp.stronglyMeasurable g).measurable.sub
        (markedKilledRow_measurable a r R t (Lp.stronglyMeasurable g).measurable))
  rw [markedKilledLoss, sheet_integral a hr _ hm]
  change _ = ⟪F, G - H⟫
  rw [MeasureTheory.L2.inner_def]
  let B := K a r R
  let Φ (x : Conf) := ⟪F x, (G - H) x⟫
  have hzero : Φ =ᵐ[mu] B.indicator Φ := by
    filter_upwards [pushValue_supported a hr f] with x hx
    by_cases h : x ∈ B
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      change ⟪F x, (G - H) x⟫ = 0
      rw [hx h, inner_zero_left]
  rw [integral_congr_ae hzero, integral_indicator hK.measurableSet]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hK.measurableSet, sheet_ae_good (a := a) (r := r) (R := R),
    ae_mono Measure.restrict_le_self (pushValue_ae a hr f),
    ae_mono Measure.restrict_le_self (pushValue_ae a hr g),
    ae_mono Measure.restrict_le_self (pushValue_killed_ae a hr t g),
    ae_mono Measure.restrict_le_self hsub] with x hx hgood hF hG hH hGH
  have hk := reinsert_sheetInverse a hr hx
  have hs : MarkedLaw.kappa (sheetInverse a hr x) ∈ MarkedCounted.Sgin := by
    rwa [← MarkedChartsFull.kappa_eq_markedLaw, hk]
  have hrow := markedKilledRow_eq a hr t (Lp.stronglyMeasurable g).measurable
    (mem_sheetInverse a hr hx) hs
  rw [hk] at hrow
  change f (sheetInverse a hr x) * (g (sheetInverse a hr x) -
    markedKilledRow a r R t g (sheetInverse a hr x)) = ⟪F x, (G - H) x⟫
  simp only [indicator_of_mem hx, Function.comp_apply] at hF hG
  change (G - H) x = G x - H x at hGH
  rw [hGH, hF, hG, hH, hrow]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

private theorem supported_ext {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : Set X} (hA : MeasurableSet A) {f g : Lp ℝ 2 μ}
    (hf : ∀ᵐ x ∂μ, x ∉ A → f x = 0) (hg : ∀ᵐ x ∂μ, x ∉ A → g x = 0)
    (he : ⇑f =ᵐ[μ.restrict A] ⇑g) : f = g := by
  apply Lp.ext
  filter_upwards [hf, hg, (ae_restrict_iff' hA).mp he] with x h₁ h₂ h₃
  by_cases hx : x ∈ A
  · exact h₃ hx
  · rw [h₁ hx, h₂ hx]

private theorem restore_value (f : LabH) (hf : ∀ᵐ q ∂Γ, q ∉ U a r R → f q = 0)
    {u : MarkedChartsFull.BasePart a r R} (hu : UnmarkedForm.i u.val = pushValue a hr f)
    (h₀ : 0 < r) :
    TaggedForm.i (MarkedChartsFull.isolationPartIso a r R h₀ hr u).val = f := by
  let v := MarkedChartsFull.isolationPartIso a r R h₀ hr u
  apply supported_ext (isClosed_labSheet a r R).measurableSet v.property hf
  have hi := MarkedChartsFull.isolationPartIso_value a r R h₀ hr u
  have hk : MeasurePreserving kappa (Γ.restrict (U a r R)) (mu.restrict (K a r R)) :=
    ⟨measurable_kappa, map_labSheet a hr⟩
  have hp := hk.quasiMeasurePreserving.ae_eq_comp
    (ae_mono Measure.restrict_le_self (pushValue_ae a hr f))
  rw [hu] at hi
  apply hi.trans
  filter_upwards [hp, ae_restrict_mem (isClosed_labSheet a r R).measurableSet] with q hq hq'
  change pushValue a hr f (kappa q) = f q
  have he : pushValue a hr f (kappa q) =
      (K a r R).indicator (f ∘ sheetInverse a hr) (kappa q) := hq
  rw [he, indicator_of_mem (kappa_mem_sheet hr hq'), Function.comp_apply,
    sheetInverse_kappa hr hq']

private theorem push_part_value (h₀ : 0 < r) (u : MarkedChartsFull.BasePart a r R) :
    pushValue a hr (TaggedForm.i (MarkedChartsFull.isolationPartIso a r R h₀ hr u).val) =
      UnmarkedForm.i u.val := by
  let v := MarkedChartsFull.isolationPartIso a r R h₀ hr u
  apply supported_ext (KilledRows.isClosed_isolationSheet a r R).measurableSet
    (pushValue_supported a hr _) u.property
  have hi := (preserve_sheetInverse a hr).quasiMeasurePreserving.ae_eq_comp
    (MarkedChartsFull.isolationPartIso_value a r R h₀ hr u)
  filter_upwards [hi, ae_restrict_mem (KilledRows.isClosed_isolationSheet a r R).measurableSet,
    ae_mono Measure.restrict_le_self (pushValue_ae a hr (TaggedForm.i v.val))] with x h hx hx'
  change pushValue a hr (TaggedForm.i v.val) x = UnmarkedForm.i u.val x
  rw [hx', indicator_of_mem hx, Function.comp_apply]
  exact h.trans (congrArg (fun y => UnmarkedForm.i u.val y) (reinsert_sheetInverse a hr hx))

include hr

/-- Exact local form-domain identification for the actual killed marked rows. -/
theorem killedLossLE_iff (h₀ : 0 < r) (f : LabH)
    (hf : ∀ᵐ q ∂Γ, q ∉ U a r R → f q = 0) (C : ℝ) :
    (∀ t : ℝ≥0, 0 < t → markedKilledLoss a r R t f f ≤ (t : ℝ) * C) ↔
      ∃ v : MarkedChartsFull.LabPart a r R,
        TaggedForm.i v.val = f ∧ TaggedForm.E v.val v.val ≤ C := by
  simp_rw [markedKilledLoss_eq a hr]
  change KilledRows.KilledEnergyLE _ (pushValue a hr f) C ↔ _
  rw [KilledRows.killedEnergyLE_iff _ _ (pushValue_supported a hr f)]
  constructor
  · rintro ⟨u, hu, hE⟩
    let v : MarkedChartsFull.BasePart a r R := ⟨u, by
      change KilledRows.SupportedOff (K a r R)ᶜ (UnmarkedForm.i u)
      rw [show UnmarkedForm.i u = pushValue a hr f from hu]
      exact pushValue_supported a hr f⟩
    refine ⟨MarkedChartsFull.isolationPartIso a r R h₀ hr v,
      restore_value a hr f hf (u := v) hu h₀, ?_⟩
    rw [MarkedChartsFull.isolationPartIso_energy]
    exact hE
  · rintro ⟨v, hv, hE⟩
    let u := (MarkedChartsFull.isolationPartIso a r R h₀ hr).symm v
    have huv := (MarkedChartsFull.isolationPartIso a r R h₀ hr).apply_symm_apply v
    have h := push_part_value a hr h₀ u
    rw [huv, hv] at h
    have he := MarkedChartsFull.isolationPartIso_energy a r R h₀ hr u
    rw [huv] at he
    exact ⟨u.val, h.symm, he ▸ hE⟩

/-- The quadratic right secant on a closed marked sheet has exactly the pinned energy. -/
theorem killedLoss_tendsto (h₀ : 0 < r) (v : MarkedChartsFull.LabPart a r R) :
    Tendsto (fun t : ℝ => t⁻¹ *
      markedKilledLoss a r R t.toNNReal (TaggedForm.i v.val) (TaggedForm.i v.val))
      (𝓝[>] 0) (𝓝 (TaggedForm.E v.val v.val)) := by
  let u := (MarkedChartsFull.isolationPartIso a r R h₀ hr).symm v
  have huv := (MarkedChartsFull.isolationPartIso a r R h₀ hr).apply_symm_apply v
  have hval := push_part_value a hr h₀ u
  have hE := MarkedChartsFull.isolationPartIso_energy a r R h₀ hr u
  rw [huv] at hval hE
  simp_rw [markedKilledLoss_eq a hr, hval, hE]
  exact KilledRows.part_energy_secant (KilledRows.isClosed_isolationSheet a r R).isOpen_compl u.val
    u.property

theorem killedLoss_bilinear_tendsto (h₀ : 0 < r) (v w : MarkedChartsFull.LabPart a r R) :
    Tendsto (fun t : ℝ => t⁻¹ *
      markedKilledLoss a r R t.toNNReal (TaggedForm.i v.val) (TaggedForm.i w.val))
      (𝓝[>] 0) (𝓝 (TaggedForm.E v.val w.val)) := by
  let e := MarkedChartsFull.isolationPartIso a r R h₀ hr
  let u := e.symm v
  let z := e.symm w
  have hv := e.apply_symm_apply v
  have hw := e.apply_symm_apply w
  have hE := MarkedChartsFull.isolationPartIso_bilinear a r R h₀ hr u z
  change TaggedForm.E (e u).val (e z).val = _ at hE
  rw [hv, hw] at hE
  have hF := push_part_value a hr h₀ u
  have hG := push_part_value a hr h₀ z
  change pushValue a hr (TaggedForm.i (e u).val) = _ at hF
  change pushValue a hr (TaggedForm.i (e z).val) = _ at hG
  rw [hv] at hF
  rw [hw] at hG
  simp_rw [markedKilledLoss_eq a hr, hF, hG, hE]
  let F := GinForm.ginForm
  let hK := (KilledRows.isClosed_isolationSheet a r R).isOpen_compl
  let V := F.incl u.val
  let W := F.incl z.val
  let A := fun t : ℝ => DyadicSurvival.killedOp (K a r R)ᶜ hK t.toNNReal
  have hsupp : KilledRows.SupportedOff (K a r R)ᶜ (F.incl (u + z).val) := (u + z).property
  have ht₁ := KilledRows.part_energy_secant hK u.val u.property
  have ht₂ := KilledRows.part_energy_secant hK z.val z.property
  have htPlus := KilledRows.part_energy_secant hK (u + z).val hsupp
  change Tendsto (fun t : ℝ => t⁻¹ * ⟪V + W, V + W - A t (V + W)⟫) _ _ at htPlus
  have hl := ((htPlus.sub ht₁).sub ht₂).const_mul (1 / 2 : ℝ)
  have hai (t : ℝ) (ht : 0 < t) : (A t).toLinearMap.IsSymmetric :=
    DyadicSurvival.killedOp_symm hK (Real.toNNReal_pos.mpr ht)
  change Tendsto (fun t : ℝ => t⁻¹ * ⟪V, W - A t W⟫) _ _
  have henergy :
      (1 / 2 : ℝ) * (F.energy (u + z).val (u + z).val - F.energy u.val u.val -
        F.energy z.val z.val) = F.energy u.val z.val := by
    change (1 / 2 : ℝ) * (F.energy (u.val + z.val) (u.val + z.val) -
      F.energy u.val u.val - F.energy z.val z.val) = _
    simp only [map_add, LinearMap.add_apply, F.energy_symm z.val u.val]
    ring
  rw [henergy] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  have hA : ⟪A t W, V⟫ = ⟪W, A t V⟫ := hai t ht W V
  change (1 / 2 : ℝ) * (t⁻¹ * ⟪V+W, V+W-A t (V+W)⟫ -
    t⁻¹ * ⟪V, V-A t V⟫ - t⁻¹ * ⟪W, W-A t W⟫) = t⁻¹ * ⟪V, W-A t W⟫
  simp only [map_add, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_comm W V, ← hA, real_inner_comm (A t W) V]
  ring

end SheetPivot

section Pairing

private abbrev StartPath := Lab × MarkedLaw.MarkPath

private def pathJoint : Measure StartPath := Γ ⊗ₘ Q

private def finish (t : ℝ≥0) (p : StartPath) : Lab := p.2 t

private theorem measurable_finish (t : ℝ≥0) : Measurable (finish t) :=
  (ContinuousMap.measurable_eval t).comp measurable_snd

private theorem pathJoint_fst :
    MeasurePreserving Prod.fst pathJoint Γ := ⟨measurable_fst, Measure.fst_compProd Γ Q⟩

private theorem pathJoint_finish (t : ℝ≥0) :
    MeasurePreserving (finish t) pathJoint Γ := by
  refine ⟨measurable_finish t, ?_⟩
  ext B hB
  rw [Measure.map_apply (measurable_finish t) hB, pathJoint, Measure.compProd_apply
    (measurable_finish t hB)]
  conv_rhs => rw [← MarkedSemigroup.stationary t,
    Measure.bind_apply hB (MarkedSemigroup.transition t).aemeasurable]
  apply lintegral_congr
  intro q
  change Q q ((fun w : MarkedLaw.MarkPath => w t) ⁻¹' B) =
    ((Q).map (fun w : MarkedLaw.MarkPath => w t)) q B
  rw [Kernel.map_apply Q (ContinuousMap.measurable_eval t),
    Measure.map_apply (ContinuousMap.measurable_eval t) hB]

private theorem integrable_path_pair (t : ℝ≥0) (f g : LabH) :
    Integrable (fun p : StartPath => f p.1 * g (finish t p)) pathJoint :=
  ((Lp.memLp f).comp_measurePreserving pathJoint_fst).integrable_mul
    ((Lp.memLp g).comp_measurePreserving (pathJoint_finish t))

private theorem inner_QL2_path (t : ℝ≥0) (f g : LabH) :
    ⟪f, MarkedSemigroup.QL2 t g⟫ = ∫ p : StartPath, f p.1 * g (finish t p) ∂pathJoint := by
  have h := integrable_path_pair t f g
  unfold pathJoint at h ⊢
  rw [Measure.integral_compProd h, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MarkedSemigroup.QL2_apply t g] with q hq
  have hm := (Lp.stronglyMeasurable g).aestronglyMeasurable
    (μ := (MarkedSemigroup.transition t) q)
  change _ = ∫ w, f q * g (w t) ∂Q q
  rw [integral_const_mul, hq]
  change ⟪f q, ∫ r, g r ∂((Q).map (fun w : MarkedLaw.MarkPath => w t)) q⟫ = _
  rw [Kernel.map_apply Q (ContinuousMap.measurable_eval t),
    integral_map (ContinuousMap.measurable_eval t).aemeasurable
      (Lp.stronglyMeasurable g).aestronglyMeasurable]
  simp [mul_comm]

/-- The loss of correlation on paths that leave the sheet, before dividing by the lag. -/
def leavingPair (a : ℂ) (r R : ℝ) (t : ℝ≥0) (f g : LabH) : ℝ :=
  ∫ p : StartPath in (Prod.snd ⁻¹' markedAvoid a r R t)ᶜ,
    f p.1 * g (finish t p) ∂pathJoint

private theorem integrable_killedRow_pair (a : ℂ) (r R : ℝ) (t : ℝ≥0) (f g : LabH) :
    Integrable (fun q : Lab => f q * markedKilledRow a r R t g q) Γ := by
  let A := markedAvoid a r R t
  have hA := (isClosed_markedAvoid a r R t).measurableSet
  let H (p : StartPath) := (Prod.snd ⁻¹' A).indicator (fun p => f p.1 * g (finish t p)) p
  have hH : Integrable H pathJoint := (integrable_path_pair t f g).indicator (measurable_snd hA)
  have hi := hH.integral_compProd
  refine hi.congr (Eventually.of_forall fun q => ?_)
  change (∫ w, A.indicator (fun w : MarkedLaw.MarkPath => f q * g (w t)) w ∂Q q) = _
  rw [integral_indicator hA, integral_const_mul]
  rfl

/-- The killed loss equals the unrestricted loss plus the pairing over exits.
Only the first factor needs to have value zero outside the sheet. -/
theorem markedKilledLoss_global (a : ℂ) (r R : ℝ) (t : ℝ≥0) (f g : LabH)
    (hf : ∀ᵐ q ∂Γ, q ∉ U a r R → f q = 0) :
    markedKilledLoss a r R t f g =
      ⟪f, g - MarkedSemigroup.QL2 t g⟫ + leavingPair a r R t f g := by
  let A := markedAvoid a r R t
  let V := U a r R
  let J (p : StartPath) : ℝ := f p.1 * g (finish t p)
  have hA := (isClosed_markedAvoid a r R t).measurableSet
  have hV := (isClosed_labSheet a r R).measurableSet
  have hJ : Integrable J pathJoint := integrable_path_pair t f g
  have hJ₀ : Integrable ((Prod.snd ⁻¹' A).indicator J) pathJoint :=
    hJ.indicator (measurable_snd hA)
  have hsup (g : Lab → ℝ) : (∫ q in V, f q * g q ∂Γ) = ∫ q, f q * g q ∂Γ := by
    rw [← integral_indicator hV]
    apply integral_congr_ae
    filter_upwards [hf] with q hq
    by_cases h : q ∈ V
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hq h, zero_mul]
  have hi : (∫ q, f q * markedKilledRow a r R t g q ∂Γ) =
      ∫ p in Prod.snd ⁻¹' A, J p ∂pathJoint := by
    rw [← integral_indicator (measurable_snd hA)]
    unfold pathJoint at hJ₀ ⊢
    rw [Measure.integral_compProd hJ₀]
    apply integral_congr_ae
    refine Eventually.of_forall fun q => ?_
    change _ = ∫ w, A.indicator (fun w : MarkedLaw.MarkPath => f q * g (w t)) w ∂Q q
    rw [integral_indicator hA, integral_const_mul]
    rfl
  have hex : (fun q : Lab => f q * (g q - markedKilledRow a r R t g q)) =
      fun q => f q * g q - f q * markedKilledRow a r R t g q := by ext q; ring
  unfold markedKilledLoss leavingPair
  have hfgInt : Integrable (fun q => f q * g q) Γ := (Lp.memLp f).integrable_mul (Lp.memLp g)
  rw [hsup, hex, integral_sub hfgInt (integrable_killedRow_pair a r R t f g),
    hi, inner_sub_right, inner_QL2_path]
  have hfg : ⟪f, g⟫ = ∫ q, f q * g q ∂Γ := by
    rw [MeasureTheory.L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun _ => by simp [mul_comm])
  rw [hfg, ← integral_add_compl (measurable_snd hA) hJ]
  ring

private theorem loss_eq_mul_secant {t : ℝ≥0} (ht : 0 < t) (f : LabH) :
    ⟪f, f - MarkedSemigroup.QL2 t f⟫ = (t : ℝ) * MarkedSemigroup.secant t f f := by
  unfold MarkedSemigroup.secant
  rw [← mul_assoc, mul_inv_cancel₀ (show (t : ℝ) ≠ 0 from ne_of_gt ht), one_mul,
    real_inner_comm]

theorem leavingPair_nonneg (a : ℂ) (r R : ℝ) (t : ℝ≥0) {f : LabH}
    (hf : ∀ᵐ q ∂Γ, 0 ≤ f q) : 0 ≤ leavingPair a r R t f f := by
  apply integral_nonneg_of_ae
  have h : ∀ᵐ p ∂pathJoint, 0 ≤ f p.1 * f (finish t p) := by
    filter_upwards [pathJoint_fst.quasiMeasurePreserving.ae hf,
      (pathJoint_finish t).quasiMeasurePreserving.ae hf] with p hp hq
    exact mul_nonneg hp hq
  exact ae_mono Measure.restrict_le_self h

/-- Positive functions with finite killed energy on one sheet belong to the
full row form with the same upper bound. -/
theorem rowDomain_of_killed_nonnegative (a : ℂ) (r R : ℝ) (f : LabH)
    (hf : ∀ᵐ q ∂Γ, q ∉ U a r R → f q = 0)
    (hpos : ∀ᵐ q ∂Γ, 0 ≤ f q) (C : ℝ)
    (hC : ∀ t : ℝ≥0, 0 < t → markedKilledLoss a r R t f f ≤ (t : ℝ) * C) :
    ∃ v : MarkedSemigroup.FormDomain,
      MarkedSemigroup.form.incl v = f ∧ MarkedSemigroup.form.energy v v ≤ C := by
  have hb (t : ℝ≥0) (ht : 0 < t) : MarkedSemigroup.secant t f f ≤ C := by
    have h := hC t ht
    rw [markedKilledLoss_global a r R t f f hf, loss_eq_mul_secant ht] at h
    exact (mul_le_mul_iff_right₀ (show (0 : ℝ) < t from ht)).mp
      (le_trans (le_add_of_nonneg_right (leavingPair_nonneg a r R t hpos)) h)
  let v := MarkedSemigroup.FormDomain.ofMem f ⟨C, hb⟩
  refine ⟨v, rfl, le_of_tendsto (MarkedSemigroup.form_energy_tendsto v v) ?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with t ht
  exact hb t ht

private theorem squared_increment_product
    {x y a b M : ℝ} (hx : x ∈ Icc 0 1) (hb : |b| ≤ M) :
    (x * a - y * b)^2 ≤ 2 * ((a - b)^2 + M^2 * (x - y)^2) := by
  have h₁ : (x * (a - b))^2 ≤ (a - b)^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hx.1, hx.2, mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
  have h₂ : (b * (x - y))^2 ≤ M^2 * (x - y)^2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg _) hb _
  nlinarith [sq_nonneg (x * (a - b) - b * (x - y))]

private theorem increment_integrable (t : ℝ≥0) (u : LabH) :
    Integrable (fun p : Lab × Lab => (u p.2 - u p.1)^2) (MarkedSemigroup.joint t) :=
  (((Lp.memLp u).comp_measurePreserving (MarkedSemigroup.joint_snd_preserving t)).sub
    ((Lp.memLp u).comp_measurePreserving (MarkedSemigroup.joint_fst_preserving t))).integrable_sq

private theorem secant_product_le (t : ℝ≥0) (f g h : LabH) (M : ℝ)
    (hf : ∀ᵐ q ∂Γ, f q ∈ Icc 0 1) (hg : ∀ᵐ q ∂Γ, |g q| ≤ M)
    (hh : ⇑h =ᵐ[Γ] fun q => f q * g q) :
    MarkedSemigroup.secant t h h ≤
      2 * (MarkedSemigroup.secant t g g + M^2 * MarkedSemigroup.secant t f f) := by
  simp only [MarkedSemigroup.secant_eq_increment]
  let J := MarkedSemigroup.joint t
  have ha := increment_integrable t g
  have hb := (increment_integrable t f).const_mul (M^2)
  have hi := (ha.add hb).const_mul (2 : ℝ)
  have hm : (∫ p : Lab × Lab, (h p.2 - h p.1)^2 ∂J) ≤
      ∫ p : Lab × Lab, 2 * ((g p.2 - g p.1)^2 + M^2 * (f p.2 - f p.1)^2) ∂J := by
    apply integral_mono_ae (increment_integrable t h) hi
    have h₁ := (MarkedSemigroup.joint_fst_preserving t).quasiMeasurePreserving
    have h₂ := (MarkedSemigroup.joint_snd_preserving t).quasiMeasurePreserving
    filter_upwards [h₂.ae hf, h₁.ae hg, h₁.ae hh, h₂.ae hh] with p hpf hpg hp hq
    change h p.1 = f p.1 * g p.1 at hp
    change h p.2 = f p.2 * g p.2 at hq
    rw [hp, hq]
    exact squared_increment_product hpf hpg
  have hm' := mul_le_mul_of_nonneg_left hm
    (inv_nonneg.mpr (show 0 ≤ 2 * (t : ℝ) by positivity))
  rw [integral_const_mul, integral_add ha hb, integral_const_mul] at hm'
  exact hm'.trans_eq (by ring)

private theorem leavingPair_product_le (a : ℂ) (r R : ℝ) (t : ℝ≥0)
    (f g h : LabH) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ᵐ q ∂Γ, 0 ≤ f q) (hg : ∀ᵐ q ∂Γ, |g q| ≤ M)
    (hh : ⇑h =ᵐ[Γ] fun q => f q * g q) :
    leavingPair a r R t h h ≤ M^2 * leavingPair a r R t f f := by
  rw [leavingPair, leavingPair, ← integral_const_mul]
  apply integral_mono_ae (integrable_path_pair t h h).restrict
    ((integrable_path_pair t f f).const_mul (M^2)).restrict
  have h₁ := pathJoint_fst.quasiMeasurePreserving
  have h₂ := (pathJoint_finish t).quasiMeasurePreserving
  apply ae_mono Measure.restrict_le_self
  filter_upwards [h₁.ae hf, h₂.ae hf, h₁.ae hg, h₂.ae hg, h₁.ae hh, h₂.ae hh]
    with p hp₀ hp₁ hg₀ hg₁ hh₀ hh₁
  change h p.1 = f p.1 * g p.1 at hh₀
  change h (finish t p) = f (finish t p) * g (finish t p) at hh₁
  rw [hh₀, hh₁]
  have hB : g p.1 * g (finish t p) ≤ M^2 :=
    (le_abs_self _).trans (by
      rw [abs_mul, pow_two]
      exact mul_le_mul hg₀ hg₁ (abs_nonneg _) hM)
  have h := mul_le_mul_of_nonneg_right hB (mul_nonneg hp₀ hp₁)
  convert h using 1
  ring

/-- Multiplication by a unit-box function in the closed marked part sends a
bounded vector of the full row form into the same pinned marked part. -/
theorem killed_product_mem_markedPart (a : ℂ) {r R : ℝ} (h₀ : 0 < r) (hr : r < R)
    (v : MarkedChartsFull.LabPart a r R) (g : MarkedSemigroup.FormDomain)
    (hv : ∀ᵐ q ∂Γ, TaggedForm.i v.val q ∈ Icc 0 1)
    {M : ℝ} (hM : 0 ≤ M) (hg : ∀ᵐ q ∂Γ, |MarkedSemigroup.form.incl g q| ≤ M) :
    ∃ w : MarkedChartsFull.LabPart a r R,
      ⇑(TaggedForm.i w.val) =ᵐ[Γ]
        (fun q => TaggedForm.i v.val q * MarkedSemigroup.form.incl g q) ∧
      TaggedForm.E w.val w.val ≤
        2 * (MarkedSemigroup.form.energy g g + M^2 * TaggedForm.E v.val v.val) := by
  let f := TaggedForm.i v.val
  let u := MarkedSemigroup.form.incl g
  have hmem : MemLp (fun q => f q * u q) 2 Γ := by
    apply (Lp.memLp u).mono
      ((Lp.stronglyMeasurable f).mul (Lp.stronglyMeasurable u)).aestronglyMeasurable
    filter_upwards [hv] with q hq
    change ‖f q * u q‖ ≤ ‖u q‖
    rw [norm_mul, Real.norm_of_nonneg hq.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hq.2
  let p := hmem.toLp _
  have hp : ∀ᵐ q ∂Γ, q ∉ U a r R → p q = 0 := by
    filter_upwards [hmem.coeFn_toLp, v.property] with q hq hq' h
    change p q = f q * u q at hq
    rw [hq, show f q = 0 from hq' h, zero_mul]
  let C := 2 * (MarkedSemigroup.form.energy g g + M^2 * TaggedForm.E v.val v.val)
  have hk : ∀ t : ℝ≥0, 0 < t → markedKilledLoss a r R t f f ≤ (t : ℝ) * TaggedForm.E v.val v.val :=
    (killedLossLE_iff a hr h₀ f v.property _).mpr ⟨v, rfl, le_rfl⟩
  have hb (t : ℝ≥0) (ht : 0 < t) : markedKilledLoss a r R t p p ≤ (t : ℝ) * C := by
    have hl := leavingPair_nonneg a r R t (hf := hv.mono fun _ h => h.1)
    have ha := secant_product_le t f u p M hv hg hmem.coeFn_toLp
    have he := leavingPair_product_le a r R t f u p M hM (hv.mono fun _ h => h.1) hg
      hmem.coeFn_toLp
    have hk' := hk t ht
    rw [markedKilledLoss_global a r R t f f v.property, loss_eq_mul_secant ht] at hk'
    rw [markedKilledLoss_global a r R t p p hp, loss_eq_mul_secant ht]
    have hh := MarkedSemigroup.FormDomain.secant_le_energy g ht
    have ht' := (show 0 ≤ (t : ℝ) from t.coe_nonneg)
    have hbounds := mul_le_mul_of_nonneg_left ha ht'
    have hk'' := mul_le_mul_of_nonneg_left hk' (show 0 ≤ M^2 from sq_nonneg _)
    have he' := mul_nonneg (sq_nonneg M) hl
    have hu := mul_le_mul_of_nonneg_left hh ht'
    change (t : ℝ) * MarkedSemigroup.secant t u u ≤
      (t : ℝ) * MarkedSemigroup.form.energy g g at hu
    change 0 ≤ M ^ 2 * leavingPair a r R t f f at he'
    dsimp [C]
    linarith

  obtain ⟨w, hw, hwE⟩ := (killedLossLE_iff a hr h₀ p hp C).mp hb
  exact ⟨w, hw ▸ hmem.coeFn_toLp, hwE⟩

private theorem sheet_finite (a : ℂ) {r R : ℝ} (hr : r < R) :
    IsFiniteMeasure (Γ.restrict (U a r R)) := by
  refine ⟨?_⟩
  have h := congrArg (fun m : Measure Conf => m univ) (map_labSheet a hr)
  rw [Measure.map_apply measurable_kappa MeasurableSet.univ, preimage_univ] at h
  rw [h]
  exact measure_lt_top _ _

private theorem integrable_of_supported (a : ℂ) {r R : ℝ} (hr : r < R) (f : LabH)
    (hf : ∀ᵐ q ∂Γ, q ∉ U a r R → f q = 0) : Integrable f Γ := by
  let _ : IsFiniteMeasure (Γ.restrict (U a r R)) := sheet_finite a hr
  have he : (U a r R).indicator (f : Lab → ℝ) =ᵐ[Γ] ⇑f := by
    filter_upwards [hf] with q hq
    by_cases h : q ∈ U a r R
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hq h]
  apply Integrable.congr _ he
  apply (integrable_indicator_iff (isClosed_labSheet a r R).measurableSet).mpr
  exact ((Lp.memLp f).restrict (U a r R)).integrable (by norm_num)

private theorem inner_eq_initial_mass (f b : LabH) (hf : Integrable f Γ)
    (hb : ∀ᵐ q ∂Γ, f q ≠ 0 → b q = 1) :
    ⟪f, b⟫ = ∫ p : StartPath, f p.1 ∂pathJoint := by
  rw [MeasureTheory.L2.inner_def]
  have he : (fun q : Lab => ⟪f q, b q⟫) =ᵐ[Γ] ⇑f := by
    filter_upwards [hb] with q hq
    by_cases h : f q = 0
    · rw [h, inner_zero_left]
    · simp [hq h]
  rw [integral_congr_ae he]
  have hm : AEStronglyMeasurable (f : Lab → ℝ) (Measure.map Prod.fst pathJoint) := by
    rw [pathJoint_fst.map_eq]
    exact hf.aestronglyMeasurable
  calc
    _ = ∫ q, f q ∂Measure.map Prod.fst pathJoint :=
      congrArg (fun m : Measure Lab => ∫ q, f q ∂m) pathJoint_fst.map_eq.symm
    _ = _ := integral_map measurable_fst.aemeasurable hm

/-- Exit pairing bounded by the killed loss against a unit plateau. -/
theorem norm_leavingPair_le_plateau (a : ℂ) {r R : ℝ} (hr : r < R) (t : ℝ≥0)
    (f g fAbs b : LabH) (M : ℝ) (hM : 0 ≤ M)
    (hAbs : ⇑fAbs =ᵐ[Γ] fun q => |f q|)
    (hF : ∀ᵐ q ∂Γ, q ∉ U a r R → fAbs q = 0)
    (hg : ∀ᵐ q ∂Γ, |g q| ≤ M) (hb : ∀ᵐ q ∂Γ, b q ∈ Icc 0 1)
    (hplateau : ∀ᵐ q ∂Γ, fAbs q ≠ 0 → b q = 1) :
    ‖leavingPair a r R t f g‖ ≤ M * markedKilledLoss a r R t fAbs b := by
  let A : Set StartPath := Prod.snd ⁻¹' markedAvoid a r R t
  let F (p : StartPath) : ℝ := fAbs p.1
  let B (p : StartPath) : ℝ := b (finish t p)
  have hA : MeasurableSet A := measurable_snd (isClosed_markedAvoid a r R t).measurableSet
  have hFi := integrable_of_supported a hr fAbs hF
  have hi : Integrable F pathJoint := pathJoint_fst.integrable_comp_of_integrable hFi
  have hpair : Integrable (fun p : StartPath => F p * B p) pathJoint := integrable_path_pair t fAbs b
  let W (p : StartPath) := F p - A.indicator (fun p => F p * B p) p
  have hWi : Integrable W pathJoint := hi.sub (hpair.indicator hA)
  have hW : markedKilledLoss a r R t fAbs b = ∫ p, W p ∂pathJoint := by
    rw [markedKilledLoss_global a r R t fAbs b hF, inner_sub_right,
      inner_eq_initial_mass _ _ hFi hplateau, inner_QL2_path, leavingPair]
    simp only [W, F, B]
    rw [integral_sub hi (hpair.indicator hA), integral_indicator hA]
    have he := integral_add_compl hA hpair
    change (∫ p in A, F p * B p ∂pathJoint) +
      (∫ p in Aᶜ, F p * B p ∂pathJoint) = ∫ p, F p * B p ∂pathJoint at he
    change (∫ p, F p ∂pathJoint) - (∫ p, F p * B p ∂pathJoint) +
      (∫ p in Aᶜ, F p * B p ∂pathJoint) = (∫ p, F p ∂pathJoint) -
      (∫ p in A, F p * B p ∂pathJoint)
    linarith
  rw [leavingPair, ← integral_indicator hA.compl, hW, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hWi.const_mul M)
  filter_upwards [pathJoint_fst.quasiMeasurePreserving.ae hAbs,
    (pathJoint_finish t).quasiMeasurePreserving.ae hg,
    (pathJoint_finish t).quasiMeasurePreserving.ae hb] with p hAbs' hg' hb'
  change F p = |f p.1| at hAbs'
  change B p ∈ Icc 0 1 at hb'
  by_cases hp : p ∈ A
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hp), norm_zero]
    change 0 ≤ M * (F p - A.indicator (fun p => F p * B p) p)
    rw [indicator_of_mem hp]
    exact mul_nonneg hM (sub_nonneg.mpr (mul_le_of_le_one_right (hAbs' ▸ abs_nonneg _) hb'.2))
  · rw [indicator_of_mem (show p ∈ Aᶜ from hp), norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    change |f p.1| * |g (finish t p)| ≤ M * (F p - A.indicator (fun p => F p * B p) p)
    rw [indicator_of_notMem hp, sub_zero, hAbs', mul_comm M]
    exact mul_le_mul_of_nonneg_left hg' (abs_nonneg _)

end Pairing

section LocalComparison

open MarkedChartsFull

private theorem labSheet_mono {a : ℂ} {r r' R R' : ℝ} (hr : r ≤ r') (hR : R' ≤ R) :
    U a r R ⊆ U a r' R' := by
  intro q h
  exact ⟨Metric.closedBall_subset_closedBall hr h.1,
    le_antisymm ((measure_mono (Metric.ball_subset_ball hR)).trans h.2.le) bot_le⟩

private theorem exists_collarPart {a : ℂ} {r R : ℝ} (c : SheetCollar a r R) :
    ∃ w : LabPart a c.inner c.outer, ⇑(TaggedForm.i w.val) =ᵐ[Γ] c.gate.θ := by
  obtain ⟨S, hS, hz, _⟩ := TaggedCutoff.labTensor_window c.gate.tensor
  obtain ⟨d, hd⟩ := hS.isBounded.subset_ball (0 : ℂ)
  let R₀ : ℝ := max 2 d
  have hR₀ : 1 < R₀ := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
  let f := logCore R₀ hR₀
  let v := c.gate.Mtheta (TaggedForm.coreEmbed f)
  have hv : ⇑(TaggedForm.i v) =ᵐ[Γ] c.gate.θ := by
    filter_upwards [c.gate.Mtheta_value (TaggedForm.coreEmbed f), f.property.2.1.coeFn_toLp]
      with q hq hq'
    rw [TaggedForm.i_coreEmbed] at hq
    rw [hq, show value f q = f.val q from hq']
    by_cases h : q.1 ∈ S
    · have hd' : ‖q.1‖ ≤ R₀ :=
        (by simpa only [Metric.mem_ball, dist_zero_right] using hd h : ‖q.1‖ < d).le.trans
          (le_max_right _ _)
      rw [show f.val q = 1 from logCore_one hR₀ hd', mul_one]
    · rw [hz q h, zero_mul]
  refine ⟨⟨v, ?_⟩, hv⟩
  exact hv.mono fun q hq h => hq.trans (c.support q h)

private theorem part_energy_zero_plateau (a : ℂ) {r R : ℝ} (h₀ : 0 < r) (hr : r < R)
    (v w : LabPart a r R)
    (h : ∀ᵐ q ∂Γ, TaggedForm.i v.val q ≠ 0 → TaggedForm.i w.val q = 1) :
    TaggedForm.E v.val w.val = 0 := by
  let e := isolationPartIso a r R h₀ hr
  let u := e.symm v
  let z := e.symm w
  have hv := e.apply_symm_apply v
  have hw := e.apply_symm_apply w
  have hE := isolationPartIso_bilinear a r R h₀ hr u z
  change TaggedForm.E (e u).val (e z).val = _ at hE
  rw [hv, hw] at hE
  rw [hE]
  apply DyadicSurvival.plateau_energy_eq_zero u.val z.val
  have hF := push_part_value a hr h₀ u
  have hG := push_part_value a hr h₀ z
  change pushValue a hr (TaggedForm.i (e u).val) = _ at hF
  change pushValue a hr (TaggedForm.i (e z).val) = _ at hG
  rw [hv] at hF
  rw [hw] at hG
  change ∀ᵐ x ∂mu, UnmarkedForm.i u.val x ≠ 0 → UnmarkedForm.i z.val x = 1
  rw [← hF, ← hG]
  let hK := (KilledRows.isClosed_isolationSheet a r R).measurableSet
  have hplat := (preserve_sheetInverse a hr).quasiMeasurePreserving.ae
    (ae_mono (μ := Γ.restrict (U a r R)) Measure.restrict_le_self h)
  filter_upwards [pushValue_ae a hr (TaggedForm.i v.val), pushValue_ae a hr (TaggedForm.i w.val),
    (ae_restrict_iff' hK).1 hplat] with x hx hy hl hn
  by_cases hK' : x ∈ K a r R
  · rw [hx, indicator_of_mem hK', Function.comp_apply] at hn
    rw [hy, indicator_of_mem hK', Function.comp_apply]
    exact hl hK' hn
  · exact (hn (hx.trans (indicator_of_notMem hK' _))).elim

private theorem coe_tendsto_right :
    Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(NNReal.tendsto_coe.mpr tendsto_id).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with t ht
  exact ht

/-- A bounded terminal test against starts on a smaller sheet has a negligible
exit pairing on its collar at the short-time energy scale. -/
private theorem collar_leaving_tendsto (a : ℂ) {r R : ℝ} (h₀ : 0 < r)
    (c : SheetCollar a r R) (v : LabPart a r R)
    (g : LabH) {M : ℝ} (hM : 0 ≤ M) (hg : ∀ᵐ q ∂Γ, |g q| ≤ M) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ *
      leavingPair a c.inner c.outer t (TaggedForm.i v.val) g) (𝓝[>] 0) (𝓝 0) := by
  have hPos := h₀.trans c.r_inner
  have hWide := labSheet_mono (a := a) c.r_inner.le c.outer_R.le
  obtain ⟨b, hb⟩ := exists_collarPart c
  have hbox : ∀ᵐ q ∂Γ, TaggedForm.i b.val q ∈ Icc 0 1 :=
    hb.mono fun q hq => hq.symm ▸ ⟨c.gate.nonneg q, c.gate.le_one q⟩
  have hAbsLip : LipschitzWith 1 (abs : ℝ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  obtain ⟨w, hw, _⟩ := TaggedFormCalculus.normalContraction_operates v.val hAbsLip (abs_zero : |(0:ℝ)| = 0)
  have hvs : ∀ᵐ q ∂Γ, q ∉ U a r R → TaggedForm.i v.val q = 0 := v.property
  let w' : LabPart a c.inner c.outer :=
    ⟨w, by
      change ∀ᵐ q ∂Γ, q ∉ U a c.inner c.outer → TaggedForm.i w q = 0
      filter_upwards [hw, hvs] with q hq hq' hn
      rw [hq, hq' (fun h => hn (hWide h)), abs_zero]⟩
  have hplateau : ∀ᵐ q ∂Γ, TaggedForm.i w'.val q ≠ 0 → TaggedForm.i b.val q = 1 := by
    filter_upwards [hw, hvs, hb] with q hq hq' hqb hnon
    have hm : q ∈ U a r R := by
      by_contra hn
      exact hnon (by change TaggedForm.i w q = 0; rw [hq, hq' hn, abs_zero])
    exact hqb.trans (c.one hm)
  have hz := part_energy_zero_plateau a hPos c.inner_outer w' b hplateau
  have hb₀ := killedLoss_bilinear_tendsto a c.inner_outer hPos w' b
  rw [hz] at hb₀
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hB : Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ *
      (M * markedKilledLoss a c.inner c.outer t (TaggedForm.i w'.val) (TaggedForm.i b.val)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_apply, Real.toNNReal_coe, mul_left_comm M, mul_zero]
      using (hb₀.comp coe_tendsto_right).const_mul M
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hB
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with t _
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr t.coe_nonneg)]
  exact mul_le_mul_of_nonneg_left
    (norm_leavingPair_le_plateau a c.inner_outer t _ _ _ _ M hM hw w'.property hg hbox hplateau)
    (inv_nonneg.mpr t.coe_nonneg)

/-- A bounded marked vector supported on one closed sheet has its exact pinned
energy for the unrestricted row semigroup. The collar supplies the unit plateau. -/
theorem local_quadratic_secant (a : ℂ) {r R : ℝ} (h₀ : 0 < r) (hr : r < R)
    (v : LabPart a r R) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ᵐ q ∂Γ, |TaggedForm.i v.val q| ≤ M) :
    Tendsto (fun t : ℝ≥0 =>
      MarkedSemigroup.secant t (TaggedForm.i v.val) (TaggedForm.i v.val))
      (𝓝[>] 0) (𝓝 (TaggedForm.E v.val v.val)) := by
  let c := sheetCollar a r R h₀ hr
  have hPos := h₀.trans c.r_inner
  have hWide := labSheet_mono (a := a) c.r_inner.le c.outer_R.le
  have hvs : ∀ᵐ q ∂Γ, q ∉ U a r R → TaggedForm.i v.val q = 0 := v.property
  let v' : LabPart a c.inner c.outer :=
    ⟨v.val, hvs.mono fun _ hn h => hn fun hh => h (hWide hh)⟩
  have hErr := collar_leaving_tendsto a h₀ c v (TaggedForm.i v.val) hM hv
  have hlim := (killedLoss_tendsto a c.inner_outer hPos v').comp coe_tendsto_right
  rw [← sub_zero (TaggedForm.E v.val v.val)]
  apply (hlim.sub hErr).congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with t ht
  simp only [Function.comp_apply, Real.toNNReal_coe, v']
  have hV : ∀ᵐ q ∂Γ, q ∉ U a c.inner c.outer → TaggedForm.i v.val q = 0 := v'.property
  rw [markedKilledLoss_global a c.inner c.outer t _ _ hV, loss_eq_mul_secant ht]
  rw [mul_add, add_sub_cancel_right, ← mul_assoc,
    inv_mul_cancel₀ (show (t : ℝ) ≠ 0 from ne_of_gt ht), one_mul]

theorem local_row_form (a : ℂ) {r R : ℝ} (h₀ : 0 < r) (hr : r < R)
    (v : LabPart a r R) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ᵐ q ∂Γ, |TaggedForm.i v.val q| ≤ M) :
    ∃ w : MarkedSemigroup.FormDomain,
      MarkedSemigroup.form.incl w = TaggedForm.i v.val ∧
      MarkedSemigroup.form.energy w w = TaggedForm.E v.val v.val := by
  have h := local_quadratic_secant a h₀ hr v hM hv
  let w := MarkedSemigroup.FormDomain.ofMem (TaggedForm.i v.val)
    (MarkedSemigroup.mem_valueDomain_of_tendsto h)
  exact ⟨w, rfl, tendsto_nhds_unique (MarkedSemigroup.form_energy_tendsto w w) h⟩

private theorem pushValue_zero {a : ℂ} {r R : ℝ} (hr : r < R) (g : LabH)
    (hg : ∀ᵐ q ∂Γ, q ∈ U a r R → g q = 0) : pushValue a hr g = 0 := by
  have hK := (KilledRows.isClosed_isolationSheet a r R).measurableSet
  have hU := (isClosed_labSheet a r R).measurableSet
  have h := (preserve_sheetInverse a hr).quasiMeasurePreserving.ae
    ((ae_restrict_iff' hU).2 hg :
      ∀ᵐ q ∂Γ.restrict (U a r R), g q = 0)
  apply Lp.ext
  filter_upwards [pushValue_ae a hr g, (ae_restrict_iff' hK).1 h, Lp.coeFn_zero ℝ 2 mu]
    with ξ hx hz h0
  by_cases hξ : ξ ∈ K a r R
  · rw [h0, hx, indicator_of_mem hξ]
    exact hz hξ
  · rw [h0, hx, indicator_of_notMem hξ]
    rfl

private theorem energy_zero_of_complementary_values (v w : TaggedForm.FormSpace)
    (h : ∀ᵐ q ∂Γ, TaggedForm.i v q = 0 ∨ TaggedForm.i w q = 0) :
    TaggedForm.E v w = 0 := by
  have ht (u : TaggedForm.FormSpace) := (marked_grad_zero_on_level_zero u).1
  have ho (u : TaggedForm.FormSpace) := (marked_grad_zero_on_level_zero u).2
  have ht' : ⟪TaggedForm.tagDer v, TaggedForm.tagDer w⟫ = 0 := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [ht v, ht w, h] with q hv hw hq
    rcases hq with hq | hq
    · rw [hv hq, inner_zero_left]
      rfl
    · rw [hw hq, inner_zero_right]
      rfl
  have ho' : ⟪TaggedForm.otherDer v, TaggedForm.otherDer w⟫ = 0 := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [ho v, ho w, TaggedFormCalculus.ae_lift_lab_fst h] with p hv hw hp
    rcases hp with hp | hp
    · rw [hv hp, inner_zero_left]
      rfl
    · rw [hw hp, inner_zero_right]
      rfl
  simp only [TaggedForm.E_apply, ht', ho', add_zero, mul_zero]

/-- The first argument may be on any one closed isolation sheet, and the
second may be any bounded marked form vector. -/
theorem local_bilinear_secant (a : ℂ) {r R : ℝ} (h₀ : 0 < r) (hr : r < R)
    (v : LabPart a r R) (w : TaggedForm.FormSpace) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ᵐ q ∂Γ, |TaggedForm.i w q| ≤ M) :
    Tendsto (fun t : ℝ≥0 =>
      MarkedSemigroup.secant t (TaggedForm.i w) (TaggedForm.i v.val))
      (𝓝[>] 0) (𝓝 (TaggedForm.E v.val w)) := by
  let c := sheetCollar a r R h₀ hr
  have hc₀ := h₀.trans c.r_inner
  let d := sheetCollar a c.inner c.outer hc₀ c.inner_outer
  have hp := hc₀.trans d.r_inner
  let f := TaggedForm.i v.val
  have hf : ∀ᵐ q ∂Γ, q ∉ U a r R → f q = 0 := v.property
  have hc : U a r R ⊆ U a c.inner c.outer :=
    labSheet_mono c.r_inner.le c.outer_R.le
  have hd : U a c.inner c.outer ⊆ U a d.inner d.outer :=
    labSheet_mono d.r_inner.le d.outer_R.le
  let v₁ : LabPart a c.inner c.outer := ⟨v.val, hf.mono fun _ h hn => h fun hm => hn (hc hm)⟩
  let v₂ : LabPart a d.inner d.outer :=
    ⟨v.val, hf.mono fun _ h hn => h fun hm => hn (hd (hc hm))⟩
  let w₂ : LabPart a d.inner d.outer := ⟨d.gate.Mtheta w, by
    change ∀ᵐ q ∂Γ, q ∉ U a d.inner d.outer → TaggedForm.i (d.gate.Mtheta w) q = 0
    filter_upwards [d.gate.Mtheta_value w] with q hq h
    rw [hq, d.support q h, zero_mul]⟩
  let g := TaggedForm.i w₂.val
  let z := w - w₂.val
  let j := TaggedForm.i z
  have hj : ⇑j =ᵐ[Γ] fun q => TaggedForm.i w q - g q := by
    change ⇑(TaggedForm.i (w - w₂.val)) =ᵐ[Γ] _
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hgVal : ⇑g =ᵐ[Γ] fun q => d.gate.θ q * TaggedForm.i w q := d.gate.Mtheta_value w
  have hg : ∀ᵐ q ∂Γ, |g q| ≤ M := by
    filter_upwards [hgVal, hw] with q hq hb
    rw [hq, abs_mul, abs_of_nonneg (d.gate.nonneg q)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (d.gate.le_one q)).trans hb
  have hjBound : ∀ᵐ q ∂Γ, |j q| ≤ 2 * M := by
    filter_upwards [hj, hg, hw] with q hq h₁ h₂
    rw [hq]
    linarith [abs_sub (TaggedForm.i w q) (g q)]
  have hjZero : ∀ᵐ q ∂Γ, q ∈ U a c.inner c.outer → j q = 0 := by
    filter_upwards [hj, hgVal] with q hq h' hm
    rw [hq, h', show d.gate.θ q = 1 from d.one hm, one_mul, sub_self]
  have he := energy_zero_of_complementary_values v.val z (by
    filter_upwards [hf, hjZero] with q h₁ h₂
    by_cases hq : q ∈ U a r R
    · exact Or.inr (h₂ (hc hq))
    · exact Or.inl (h₁ hq))
  change TaggedForm.E v.val (w - w₂.val) = 0 at he
  rw [LinearMap.map_sub] at he
  have hE : TaggedForm.E v₂.val w₂.val = TaggedForm.E v.val w := by
    change TaggedForm.E v.val w₂.val = _
    linarith
  have hlim := (killedLoss_bilinear_tendsto a d.inner_outer hp v₂ w₂).comp coe_tendsto_right
  rw [hE] at hlim
  have hErr₁ := collar_leaving_tendsto a h₀ c v j (show 0 ≤ 2 * M by positivity) hjBound
  have hErr₂ := collar_leaving_tendsto a hc₀ d v₁ g hM hg
  have hl := (hlim.sub hErr₂).sub hErr₁
  simp only [sub_zero] at hl
  apply hl.congr
  intro t
  have hzero : markedKilledLoss a c.inner c.outer t f j = 0 := by
    rw [markedKilledLoss_eq a c.inner_outer, pushValue_zero c.inner_outer j hjZero,
      map_zero, sub_zero, inner_zero_right]
  rw [markedKilledLoss_global a c.inner c.outer t f j v₁.property] at hzero
  simp only [Function.comp_apply, Real.toNNReal_coe]
  change (t : ℝ)⁻¹ * markedKilledLoss a d.inner d.outer t f g -
    (t : ℝ)⁻¹ * leavingPair a d.inner d.outer t f g -
    (t : ℝ)⁻¹ * leavingPair a c.inner c.outer t f j = _
  rw [markedKilledLoss_global a d.inner d.outer t f g v₂.property]
  have hs : g + j = TaggedForm.i w := by
    change TaggedForm.i w₂.val + TaggedForm.i (w - w₂.val) = _
    rw [← map_add]
    congr 1
    abel
  have hsym : ⟪TaggedForm.i w - MarkedSemigroup.QL2 t (TaggedForm.i w), TaggedForm.i v.val⟫ =
      ⟪f, TaggedForm.i w - MarkedSemigroup.QL2 t (TaggedForm.i w)⟫ := real_inner_comm _ _
  unfold MarkedSemigroup.secant
  rw [hsym, ← hs,
    map_add, add_sub_add_comm, inner_add_right]
  linarith [congrArg (fun x : ℝ => (t : ℝ)⁻¹ * x) hzero]

end LocalComparison

section LocalCore

open MarkedChartsFull

/-- Closed isolation sheets with positive inner radius. -/
structure Sheet where
  center : ℂ
  inner : ℝ
  outer : ℝ
  inner_pos : 0 < inner
  inner_lt : inner < outer

def Sheet.states (s : Sheet) : Set Lab := U s.center s.inner s.outer

private def boundedValues : Submodule ℝ TaggedForm.FormSpace where
  carrier := {u | ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ q ∂Γ, |TaggedForm.i u q| ≤ M}
  zero_mem' := by
    use 0, le_rfl
    rw [map_zero]
    exact (Lp.coeFn_zero ℝ 2 Γ).mono fun q h => by simpa [h]
  add_mem' := by
    rintro u v ⟨M,hM,hu⟩ ⟨N,hN,hv⟩
    refine ⟨M+N, add_nonneg hM hN, ?_⟩
    rw [map_add]
    filter_upwards [hu,hv,Lp.coeFn_add (TaggedForm.i u) (TaggedForm.i v)] with q h₁ h₂ h₃
    rw [h₃, Pi.add_apply]
    exact (abs_add_le ..).trans (add_le_add h₁ h₂)
  smul_mem' := by
    rintro c u ⟨M,hM,hu⟩
    refine ⟨|c| * M, mul_nonneg (abs_nonneg _) hM, ?_⟩
    rw [map_smul]
    filter_upwards [hu,Lp.coeFn_smul c (TaggedForm.i u)] with q h₁ h₂
    rw [h₂, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)

private def localGenerator : Set TaggedForm.FormSpace :=
  {u | u ∈ boundedValues ∧ ∃ s : Sheet, u ∈ TaggedForm.markedForm.supportedSpace s.states}

/-- Finite linear combinations of bounded vectors supported on closed isolation sheets. -/
def localCore : Submodule ℝ TaggedForm.FormSpace := Submodule.span ℝ localGenerator

private theorem localCore_bounded : localCore ≤ boundedValues :=
  Submodule.span_le.mpr fun _ h => h.1

theorem secant_of_mem_localCore {v : TaggedForm.FormSpace} (hv : v ∈ localCore)
    (w : TaggedForm.FormSpace) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ᵐ q ∂Γ, |TaggedForm.i w q| ≤ M) :
    Tendsto (fun t : ℝ≥0 => MarkedSemigroup.secant t (TaggedForm.i w) (TaggedForm.i v))
      (𝓝[>] 0) (𝓝 (TaggedForm.E v w)) := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
      obtain ⟨s,hs⟩ := hu.2
      let u' : LabPart s.center s.inner s.outer := ⟨u,hs⟩
      exact local_bilinear_secant s.center s.inner_pos s.inner_lt u' w hM hw
  | zero =>
      simp [MarkedSemigroup.secant]
  | add u v _ _ hu hv =>
      simpa only [map_add, LinearMap.add_apply, MarkedSemigroup.secant, inner_add_right, mul_add]
        using hu.add hv
  | smul c u _ hu =>
      simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, MarkedSemigroup.secant,
        real_inner_smul_right, mul_left_comm c] using hu.const_mul c

theorem localCore_row_form {v : TaggedForm.FormSpace} (hv : v ∈ localCore) :
    ∃ u : MarkedSemigroup.FormDomain,
      MarkedSemigroup.form.incl u = TaggedForm.i v ∧
      MarkedSemigroup.form.energy u u = TaggedForm.E v v := by
  obtain ⟨M,hM,hvB⟩ := localCore_bounded hv
  have h := secant_of_mem_localCore hv v hM hvB
  let u := MarkedSemigroup.FormDomain.ofMem (TaggedForm.i v)
    (MarkedSemigroup.mem_valueDomain_of_tendsto h)
  exact ⟨u,rfl,tendsto_nhds_unique (MarkedSemigroup.form_energy_tendsto u u) h⟩

private theorem gate_part_of (s : Sheet) (u : TaggedForm.FormSpace) :
    let c := sheetCollar s.center s.inner s.outer s.inner_pos s.inner_lt
    c.gate.Mtheta u ∈ LabPart s.center c.inner c.outer := by
  intro c
  change ∀ᵐ q ∂Γ, q ∉ U s.center c.inner c.outer → TaggedForm.i (c.gate.Mtheta u) q = 0
  filter_upwards [c.gate.Mtheta_value u] with q hq hn
  rw [hq,c.support q hn,zero_mul]

private theorem gate_bounded (d : Gate) {u : TaggedForm.FormSpace} (hu : u ∈ boundedValues) :
    d.Mtheta u ∈ boundedValues := by
  obtain ⟨M,hM,hb⟩ := hu
  refine ⟨M,hM,?_⟩
  filter_upwards [d.Mtheta_value u,hb] with q hq h
  rw [hq,abs_mul,abs_of_nonneg (d.nonneg q)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (d.le_one q)).trans h

private theorem mem_localCore_of_finset (S : Finset Sheet) (u : TaggedForm.FormSpace)
    (hb : u ∈ boundedValues)
    (h : ∀ᵐ q ∂Γ, (∀ s ∈ S, q ∉ s.states) → TaggedForm.i u q = 0) : u ∈ localCore := by
  classical
  induction S using Finset.induction_on generalizing u with
  | empty =>
    have h0 : TaggedForm.i u = 0 := by
      apply Lp.ext
      filter_upwards [h,Lp.coeFn_zero ℝ 2 Γ] with q hq he
      exact (hq (by simp)).trans (he.symm)
    have hu : u = 0 := TaggedForm.i_injective (by rw [h0,map_zero])
    rw [hu]
    exact localCore.zero_mem
  | insert s S hn ih =>
    let c := sheetCollar s.center s.inner s.outer s.inner_pos s.inner_lt
    let v := c.gate.Mtheta u
    have hv : v ∈ localCore :=
      Submodule.subset_span ⟨gate_bounded c.gate hb,
        ⟨⟨s.center,c.inner,c.outer,s.inner_pos.trans c.r_inner,c.inner_outer⟩,gate_part_of s u⟩⟩
    have hrest : u - v ∈ localCore := by
      apply ih (u - v) (boundedValues.sub_mem hb (gate_bounded c.gate hb))
      rw [map_sub]
      filter_upwards [h,c.gate.Mtheta_value u,Lp.coeFn_sub (TaggedForm.i u) (TaggedForm.i v)]
        with q hq he hs hout
      rw [hs,Pi.sub_apply,show TaggedForm.i v q = _ from he]
      by_cases hm : q ∈ s.states
      · rw [show c.gate.θ q = 1 from c.one hm,one_mul,sub_self]
      · have hz : TaggedForm.i u q = 0 := hq (fun d hd => by
          rcases Finset.mem_insert.mp hd with rfl|hd
          · exact hm
          · exact hout d hd)
        rw [hz,mul_zero,sub_zero]
    exact (sub_add_cancel u v) ▸ localCore.add_mem hrest hv

private theorem covered_on_good (q : Lab) (hq : MarkedLaw.kappa q ∈ MarkedCounted.Sgin) :
    ∃ s : Sheet, q ∈ interior s.states := by
  have hs := (MarkedCounted.Sgin_spec.1 hq).1
  have hle : (MarkedLaw.kappa q).toMeasure {q.1} ≤ 1 := by
    rw [← Campbell.mult_cast]
    exact_mod_cast (hs q.1)
  rw [MarkedLaw.kappa_toMeasure, Measure.add_apply, Measure.dirac_apply_of_mem (by simp)] at hle
  have hzero : q.2.toMeasure {q.1} = 0 := by
    apply le_antisymm _ bot_le
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp (show _ ≤ (0 : ℝ≥0∞) + 1 by simpa only [zero_add] using hle)
  obtain ⟨R,hR,hball⟩ := ConfSpace.exists_outer q.2 q.1 0
  rw [Metric.closedBall_zero,hzero] at hball
  have hmem : q ∈ U q.1 (R/2) R := by
    refine ⟨Metric.mem_closedBall_self (by positivity),le_antisymm ?_ bot_le⟩
    exact (measure_mono Metric.ball_subset_closedBall).trans hball
  have hr : R/2 < R := by linarith
  let c := sheetCollar q.1 (R/2) R (by positivity) hr
  let s : Sheet := ⟨q.1,c.inner,c.outer,(half_pos hR).trans c.r_inner,c.inner_outer⟩
  refine ⟨s,mem_interior_iff_mem_nhds.mpr ?_⟩
  have hc := TaggedCutoff.continuous_of_mem_LabTensor c.gate.tensor
  apply Filter.mem_of_superset
    ((isOpen_ne.preimage hc).mem_nhds (show c.gate.θ q ≠ 0 by
      rw [show c.gate.θ q = 1 from c.one hmem]; exact one_ne_zero))
  intro p hp
  by_contra h
  exact hp (c.support p h)

private theorem mem_localCore_of_compact_good (u : TaggedForm.FormSpace) (hb : u ∈ boundedValues)
    {C : Set Lab} (hC : IsCompact C) (hgood : ∀ q ∈ C, MarkedLaw.kappa q ∈ MarkedCounted.Sgin)
    (hs : ∀ᵐ q ∂Γ, q ∉ C → TaggedForm.i u q = 0) : u ∈ localCore := by
  obtain ⟨S,hS⟩ := hC.elim_finite_subcover (fun s : Sheet => interior s.states)
    (fun _ => isOpen_interior) (fun q hq => by
      obtain ⟨s,hs⟩ := covered_on_good q (hgood q hq)
      exact mem_iUnion.mpr ⟨s,hs⟩)
  refine mem_localCore_of_finset S u hb ?_
  filter_upwards [hs] with q he hout
  apply he
  intro h
  obtain ⟨s,hs⟩ := mem_iUnion.mp (hS h)
  obtain ⟨hs₁,hs₂⟩ := mem_iUnion.mp hs
  exact hout s hs₁ (interior_subset hs₂)

end LocalCore

section Density

private theorem marked_clip (u : TaggedForm.FormSpace) (c : ℝ → ℝ)
    (hc : LipschitzWith 1 c) (h0 : c 0 = 0) :
    ∃ v : TaggedForm.FormSpace, ⇑(TaggedForm.i v) =ᵐ[Γ] (fun q => c (TaggedForm.i u q)) ∧
      ‖v‖ ≤ ‖u‖ := by
  obtain ⟨v, hv, hE⟩ := TaggedFormCalculus.normalContraction_operates u hc h0
  have hi : ‖TaggedForm.i v‖ ≤ ‖TaggedForm.i u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hv] with q hq
    rw [hq]
    simpa [dist_eq_norm,h0] using hc.dist_le_mul (TaggedForm.i u q) 0
  have h := pow_le_pow_left₀ (norm_nonneg _) hi 2
  have hvn := TaggedForm.markedForm.graph_norm_sq v
  have hun := TaggedForm.markedForm.graph_norm_sq u
  change ‖v‖ ^ 2 = ‖TaggedForm.i v‖ ^ 2 + TaggedForm.E v v at hvn
  change ‖u‖ ^ 2 = ‖TaggedForm.i u‖ ^ 2 + TaggedForm.E u u at hun
  exact ⟨v,hv,by nlinarith [norm_nonneg v,norm_nonneg u]⟩

private theorem closure_of_weak_approx {u : TaggedForm.FormSpace}
    {v : ℕ → TaggedForm.FormSpace} {B : ℝ} (hv : ∀ n, v n ∈ localCore.topologicalClosure)
    (hb : ∀ n, ‖v n‖ ≤ B)
    (ht : Tendsto (fun n => TaggedForm.i (v n)) atTop (𝓝 (TaggedForm.i u))) :
    u ∈ localCore.topologicalClosure := by
  obtain ⟨p,w,hp,hw⟩ := TaggedFormCalculus.bounded_weak_limit hb
  have he : w = u := by
    apply TaggedForm.i_injective
    apply ext_inner_left ℝ
    intro z
    let L : TaggedForm.FormSpace →L[ℝ] ℝ :=
      ((InnerProductSpace.toDual ℝ LabH) z).comp TaggedForm.i
    apply tendsto_nhds_unique (hw L)
    exact (tendsto_const_nhds (x := z)).inner (ht.mono_left hp)
  rw [← he]
  by_contra hn
  obtain ⟨L,c,hc,hwc⟩ := geometric_hahn_banach_closed_point
    localCore.topologicalClosure.convex localCore.isClosed_topologicalClosure hn
  exact (not_lt_of_ge (le_of_tendsto_of_tendsto (hw L) tendsto_const_nhds
    (Eventually.of_forall fun n => (hc (v n) (hv n)).le))) hwc

private theorem pos_lipschitz : LipschitzWith 1 (fun x : ℝ => max 0 x) := by
  simpa using (LipschitzWith.id.const_max (0 : ℝ) : LipschitzWith 1 (fun x : ℝ => max 0 (id x)))

private theorem clip_lipschitz (L : ℝ) :
    LipschitzWith 1 (fun x : ℝ => max 0 (min L x)) := by
  simpa using ((LipschitzWith.id.const_min L).const_max (0 : ℝ) :
    LipschitzWith 1 (fun x : ℝ => max 0 (min L (id x))))

private theorem small_majorant {O : Set Lab} {ε : ℝ} (hε : 0 < ε)
    (hO : TaggedForm.markedForm.capOpen O < ENNReal.ofReal (ε^2)) :
    ∃ p : TaggedForm.FormSpace, ‖p‖ ≤ ε ∧
      (∀ᵐ q ∂Γ, TaggedForm.i p q ∈ Icc 0 1) ∧
      (∀ᵐ q ∂Γ, q ∈ O → TaggedForm.i p q = 1) := by
  obtain ⟨u, hu, hnorm⟩ := TaggedForm.markedForm.capOpen_attained hO.ne_top
  obtain ⟨p,hp,hpN⟩ := marked_clip u (fun x => max 0 (min 1 x)) (clip_lipschitz 1) (by norm_num)
  have hn : ‖u‖ < ε := by
    have h := (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mp (hnorm ▸ hO)
    nlinarith [norm_nonneg u]
  refine ⟨p,hpN.trans hn.le,hp.mono fun q hq => ?_,?_⟩
  · rw [hq]
    exact ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  · filter_upwards [hp, hu] with q hq h' hm
    rw [hq,min_eq_left (show 1 ≤ TaggedForm.i u q from h' hm),max_eq_right zero_le_one]

private theorem bounded_positive_compact_in_closure (u : TaggedForm.FormSpace)
    {M : ℝ} (hM : 0 ≤ M) (hu : ∀ᵐ q ∂Γ, TaggedForm.i u q ∈ Icc 0 M)
    {C : Set Lab} (hC : IsCompact C)
    (hs : ∀ᵐ q ∂Γ, q ∉ C → TaggedForm.i u q = 0) :
    u ∈ localCore.topologicalClosure := by
  let Y := MarkedLaw.kappa ⁻¹' MarkedCounted.Sgin
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hcap : TaggedForm.markedForm.cap Yᶜ = 0 := MarkedChartsFull.cap_marked_Sgin_compl
  have hopen (n : ℕ) : ∃ O : {O : Set Lab // IsOpen O ∧ Yᶜ ⊆ O},
      TaggedForm.markedForm.capOpen O.val < ENNReal.ofReal (ε n ^ 2) := by
    apply iInf_lt_iff.mp
    change TaggedForm.markedForm.cap Yᶜ < _
    rw [hcap]
    exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hε n))
  choose O hO using hopen
  choose p hp hpBox hpOne using fun n => small_majorant (hε n) (hO n)
  choose z hz hzN using fun n => marked_clip (u - M • p n) (fun x => max 0 x)
    pos_lipschitz (max_self 0)
  have hzVal (n : ℕ) :
      ⇑(TaggedForm.i (z n)) =ᵐ[Γ] fun q => max 0 (TaggedForm.i u q - M * TaggedForm.i (p n) q) := by
    have h := hz n
    rw [map_sub, map_smul] at h
    filter_upwards [h,Lp.coeFn_sub (TaggedForm.i u) (M • TaggedForm.i (p n)),
      Lp.coeFn_smul M (TaggedForm.i (p n))] with q hq hsub hm
    rw [hq,hsub,Pi.sub_apply,hm,Pi.smul_apply,smul_eq_mul]
  have hmem (n : ℕ) : z n ∈ localCore := by
    refine mem_localCore_of_compact_good (z n) (C := C ∩ (O n).valᶜ)
      ⟨M,hM,?_⟩ (hC.inter_right (O n).property.1.isClosed_compl) ?_ ?_
    · filter_upwards [hu,hpBox n,hzVal n] with q h₁ h₂ h₃
      rw [h₃, abs_of_nonneg (le_max_left ..)]
      exact max_le hM (by nlinarith [mul_nonneg hM h₂.1,h₁.2])
    · intro q h
      change q ∈ Y
      exact not_not.mp (fun hn => h.2 ((O n).property.2 hn))
    · filter_upwards [hs,hpOne n,hzVal n,hu,hpBox n] with q h₁ h₂ h₃ h₄ h₅ ho
      rw [h₃]
      apply max_eq_left
      by_cases h : q ∈ C
      · have h' : q ∈ (O n).val := not_not.mp (fun hn => ho ⟨h,hn⟩)
        rw [h₂ h',mul_one]
        exact sub_nonpos.mpr h₄.2
      · rw [h₁ h,zero_sub]
        exact neg_nonpos.mpr (mul_nonneg hM h₅.1)
  apply closure_of_weak_approx (fun n => subset_closure (hmem n))
      (B := ‖u‖ + M)
  · intro n
    have hn : ε n ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact (hzN n).trans ((norm_sub_le ..).trans (by
      rw [norm_smul,Real.norm_of_nonneg hM]
      linarith [mul_le_mul_of_nonneg_left ((hp n).trans hn) hM]))
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa using he.const_mul M)
    intro n
    have hi : ‖TaggedForm.i (z n) - TaggedForm.i u‖ ≤ ‖M • TaggedForm.i (p n)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hzVal n,hu,hpBox n,Lp.coeFn_sub (TaggedForm.i (z n)) (TaggedForm.i u),
        Lp.coeFn_smul M (TaggedForm.i (p n))] with q hq h₁ h₂ h₃ h₄
      rw [h₃,Pi.sub_apply,hq,h₄,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      have hm := mul_nonneg hM h₂.1
      rw [abs_of_nonneg hm]
      by_cases hx : 0 ≤ TaggedForm.i u q - M * TaggedForm.i (p n) q
      · rw [max_eq_right hx,sub_sub_cancel_left,abs_neg,abs_of_nonneg hm]
      · rw [max_eq_left (le_of_not_ge hx),zero_sub,abs_neg,abs_of_nonneg h₁.1]
        linarith
    have hn (w : TaggedForm.FormSpace) : ‖TaggedForm.i w‖ ≤ ‖w‖ := by
      have h : ‖w‖ ^ 2 = ‖TaggedForm.i w‖ ^ 2 + TaggedForm.E w w :=
        TaggedForm.markedForm.graph_norm_sq w
      have hE : 0 ≤ TaggedForm.E w w := TaggedForm.markedForm.nonneg w
      nlinarith [hE,norm_nonneg w,norm_nonneg (TaggedForm.i w)]
    exact hi.trans (by rw [norm_smul,Real.norm_of_nonneg hM]
                       exact mul_le_mul_of_nonneg_left ((hn _).trans (hp n)) hM)

private theorem pos_compact_in_closure (u : TaggedForm.FormSpace)
    (hu : ∀ᵐ q ∂Γ, 0 ≤ TaggedForm.i u q)
    {C : Set Lab} (hC : IsCompact C)
    (hs : ∀ᵐ q ∂Γ, q ∉ C → TaggedForm.i u q = 0) :
    u ∈ localCore.topologicalClosure := by
  let φ (n : ℕ) (x : ℝ) := max 0 (min (n : ℝ) x)
  choose v hv hvN using fun n : ℕ => marked_clip u (φ n) (clip_lipschitz n) (by simp [φ])
  have hval (n : ℕ) : ∀ᵐ q ∂Γ, TaggedForm.i (v n) q ∈ Icc 0 (n : ℝ) := by
    filter_upwards [hv n] with q hq
    rw [hq]
    exact ⟨le_max_left .., max_le (Nat.cast_nonneg n) (min_le_left ..)⟩
  have hvs n : ∀ᵐ q ∂Γ, q ∉ C → TaggedForm.i (v n) q = 0 := by
    filter_upwards [hv n,hs] with q hq hq' hn
    rw [hq,hq' hn]
    simp [φ]
  refine closure_of_weak_approx (fun n => bounded_positive_compact_in_closure _
    (Nat.cast_nonneg n) (hval n) hC (hvs n)) hvN ?_
  have hi := Ginibre.Static.tendsto_toLp_of_dominated
    (fun n => Lp.memLp (TaggedForm.i (v n))) (Lp.memLp (TaggedForm.i u)) (Lp.memLp (TaggedForm.i u))
    (fun n => by
      filter_upwards [hv n,hu] with q hq hq'
      rw [hq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq']
      have h : φ n (TaggedForm.i u q) ≤ TaggedForm.i u q := max_le hq' (min_le_right ..)
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [le_max_left (0:ℝ) (min (n:ℝ) (TaggedForm.i u q))])
    (by
      filter_upwards [ae_all_iff.mpr hv, hu] with q hq hq'
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_atTop.mp tendsto_natCast_atTop_atTop (TaggedForm.i u q)] with n hn
      rw [hq n]
      simp [φ,min_eq_right hn,max_eq_right hq'])
  simpa only [Lp.toLp_coeFn] using hi

private theorem compact_in_closure (u : TaggedForm.FormSpace) {C : Set Lab}
    (hC : IsCompact C)
    (hs : ∀ᵐ q ∂Γ, q ∉ C → TaggedForm.i u q = 0) : u ∈ localCore.topologicalClosure := by
  obtain ⟨p,hp,_⟩ := marked_clip u (fun x => max 0 x) pos_lipschitz (max_self 0)
  obtain ⟨n,hn,_⟩ := marked_clip (-u) (fun x => max 0 x) pos_lipschitz (max_self 0)
  rw [map_neg] at hn
  have hn' : ⇑(TaggedForm.i n) =ᵐ[Γ] fun q => max 0 (-(TaggedForm.i u q)) := by
    filter_upwards [hn,Lp.coeFn_neg (TaggedForm.i u)] with q he hq
    rw [he,hq,Pi.neg_apply]
  have hp' := pos_compact_in_closure p (hp.mono fun _ he => he ▸ le_max_left ..) hC
    (by filter_upwards [hp,hs] with q hq hq' ho; rw [hq,hq' ho,max_self])
  have hn'' := pos_compact_in_closure n (hn'.mono fun _ he => he ▸ le_max_left ..) hC
    (by filter_upwards [hn',hs] with q hq hq' ho; rw [hq,hq' ho,neg_zero,max_self])
  have he : p - n = u := by
    apply TaggedForm.i_injective
    rw [map_sub]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (TaggedForm.i p) (TaggedForm.i n), hp, hn'] with q he h₁ h₂
    rw [he,Pi.sub_apply,h₁,h₂]
    rcases le_total 0 (TaggedForm.i u q) with h|h
    · simp [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    · simp [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
  exact he ▸ localCore.topologicalClosure.sub_mem hp' hn''

/-- The compact marked nest, trimmed by the co-polar simple start set, makes
the finite closed-sheet spans dense in the marked graph norm. -/
theorem dense_localCore : Dense (localCore : Set TaggedForm.FormSpace) := by
  have hc : IsClosed (localCore.topologicalClosure : Set TaggedForm.FormSpace) :=
    localCore.isClosed_topologicalClosure
  have hraw : ∀ b : TaggedCutoff.BoundedCore, TaggedCutoff.boundedCoreEmbed b ∈
      localCore.topologicalClosure := by
    intro b
    obtain ⟨v,hv,hlim⟩ := TaggedNest.boundedCore_supported_approximation b
    apply hc.mem_of_tendsto hlim
    refine Eventually.of_forall fun n => compact_in_closure (v n) (TaggedCutoff.isCompact_K n) ?_
    exact (ae_restrict_iff' (TaggedCutoff.isCompact_K n).isClosed.measurableSet.compl).mp (hv n)
  exact fun u => hc.closure_subset_iff.mpr (by rintro _ ⟨b,rfl⟩; exact hraw b)
    (TaggedCutoff.denseRange_boundedCoreEmbed u)

end Density

section LocalProducts

open MarkedChartsFull

private theorem product_of_single_sheet (s : Sheet) (u : TaggedForm.FormSpace)
    (hs : u ∈ LabPart s.center s.inner s.outer) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ᵐ q ∂Γ, |TaggedForm.i u q| ≤ C)
    (g : MarkedSemigroup.FormDomain) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ᵐ q ∂Γ, |MarkedSemigroup.form.incl g q| ≤ M) :
    ∃ w : TaggedForm.FormSpace,
      ⇑(TaggedForm.i w) =ᵐ[Γ] (fun q => TaggedForm.i u q * MarkedSemigroup.form.incl g q) := by
  let B := C + 1
  have hB : 0 < B := by dsimp [B]; linarith
  have haux (v : TaggedForm.FormSpace) (hv : v ∈ LabPart s.center s.inner s.outer)
      (hvB : ∀ᵐ q ∂Γ, |TaggedForm.i v q| ≤ C) :
      ∃ w : TaggedForm.FormSpace, ⇑(TaggedForm.i w) =ᵐ[Γ]
        fun q => max 0 (TaggedForm.i v q) * MarkedSemigroup.form.incl g q := by
    obtain ⟨p,hp,_⟩ := marked_clip (B⁻¹ • v) (fun x => max 0 x) pos_lipschitz (max_self 0)
    have hps : ⇑(TaggedForm.i p) =ᵐ[Γ] fun q => max 0 (B⁻¹ * TaggedForm.i v q) := by
      rw [map_smul] at hp
      filter_upwards [hp,Lp.coeFn_smul B⁻¹ (TaggedForm.i v)] with q hp hv
      rw [hp,hv,Pi.smul_apply,smul_eq_mul]
    have hv₀ : ∀ᵐ q ∂Γ, q ∉ s.states → TaggedForm.i v q = 0 := hv
    let p' : LabPart s.center s.inner s.outer := ⟨p, by
      change ∀ᵐ q ∂Γ, q ∉ s.states → TaggedForm.i p q = 0
      filter_upwards [hps,hv₀] with q hq hz ho
      rw [hq,hz ho,mul_zero,max_self]⟩
    have hpBox : ∀ᵐ q ∂Γ, TaggedForm.i p'.val q ∈ Icc 0 1 := by
      filter_upwards [hps,hvB] with q hp hv
      change TaggedForm.i p q ∈ Icc 0 1
      rw [hp]
      refine ⟨le_max_left .., max_le zero_le_one ?_⟩
      apply (inv_mul_le_iff₀ hB).mpr
      dsimp [B]
      linarith [le_abs_self (TaggedForm.i v q)]
    obtain ⟨z,hz,_⟩ := killed_product_mem_markedPart s.center s.inner_pos s.inner_lt p' g hpBox hM hg
    refine ⟨B • z.val,?_⟩
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul B (TaggedForm.i z.val),hz,hps] with q hq hz hp
    change TaggedForm.i p q = _ at hp
    change TaggedForm.i z.val q = TaggedForm.i p q * MarkedSemigroup.form.incl g q at hz
    rw [hq,Pi.smul_apply,smul_eq_mul,hz,hp,← mul_assoc,
      mul_max_of_nonneg _ _ hB.le,mul_zero,← mul_assoc,mul_inv_cancel₀ hB.ne',one_mul]
  obtain ⟨p,hp⟩ := haux u hs hu
  have hnB : ∀ᵐ q ∂Γ, |TaggedForm.i (-u) q| ≤ C := by
    rw [map_neg]
    filter_upwards [hu,Lp.coeFn_neg (TaggedForm.i u)] with q h₁ h₂
    rw [h₂,Pi.neg_apply,abs_neg]
    exact h₁
  obtain ⟨n,hn⟩ := haux (-u) ((LabPart s.center s.inner s.outer).neg_mem hs) hnB
  refine ⟨p-n,?_⟩
  rw [map_sub,map_neg] at *
  filter_upwards [hp,hn,Lp.coeFn_neg (TaggedForm.i u),
    Lp.coeFn_sub (TaggedForm.i p) (TaggedForm.i n)] with q hp hn hneg hq
  rw [hq,Pi.sub_apply,hp,hn,hneg,Pi.neg_apply,← sub_mul]
  rcases le_total 0 (TaggedForm.i u q) with h|h
  · simp [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]
  · simp [max_eq_left h,max_eq_right (neg_nonneg.mpr h)]

theorem localCore_mul_row {u : TaggedForm.FormSpace} (hu : u ∈ localCore)
    (g : MarkedSemigroup.FormDomain) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ᵐ q ∂Γ, |MarkedSemigroup.form.incl g q| ≤ M) :
    ∃ w : TaggedForm.FormSpace,
      ⇑(TaggedForm.i w) =ᵐ[Γ] (fun q => TaggedForm.i u q * MarkedSemigroup.form.incl g q) := by
  induction hu using Submodule.span_induction with
  | mem u h =>
    obtain ⟨C,hC,hu⟩ := h.1
    obtain ⟨s,hs⟩ := h.2
    exact product_of_single_sheet s u hs hC hu g hM hg
  | zero =>
    refine ⟨0,?_⟩
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 Γ] with q hq
    rw [hq,Pi.zero_apply,zero_mul]
  | add u v _ _ ihu ihv =>
    obtain ⟨p,hp⟩ := ihu
    obtain ⟨z,hz⟩ := ihv
    refine ⟨p+z,?_⟩
    rw [map_add,map_add]
    filter_upwards [hp,hz,Lp.coeFn_add (TaggedForm.i p) (TaggedForm.i z),
      Lp.coeFn_add (TaggedForm.i u) (TaggedForm.i v)] with q hp hz h₁ h₂
    rw [h₁,h₂,Pi.add_apply,Pi.add_apply,hp,hz,add_mul]
  | smul c u _ ihu =>
    obtain ⟨p,hp⟩ := ihu
    refine ⟨c • p,?_⟩
    rw [map_smul,map_smul]
    filter_upwards [hp,Lp.coeFn_smul c (TaggedForm.i p),Lp.coeFn_smul c (TaggedForm.i u)]
      with q hp h₁ h₂
    rw [h₁,h₂,Pi.smul_apply,Pi.smul_apply,hp,smul_eq_mul,smul_eq_mul,mul_assoc]

end LocalProducts

section Embedding

private def restrictEmbed : localCore →ₗ[ℝ] MarkedSemigroup.FormDomain where
  toFun u := (localCore_row_form u.property).choose
  map_add' u v := by
    apply MarkedSemigroup.form.injective
    have h (w : localCore) : MarkedSemigroup.form.incl ((localCore_row_form w.property).choose) =
        TaggedForm.i w.val := (localCore_row_form w.property).choose_spec.1
    rw [map_add]
    change MarkedSemigroup.form.incl ((localCore_row_form (u+v).property).choose) = _
    rw [h (u+v), h u, h v]
    exact map_add TaggedForm.i u.val v.val
  map_smul' c u := by
    apply MarkedSemigroup.form.injective
    have h (w : localCore) : MarkedSemigroup.form.incl ((localCore_row_form w.property).choose) =
        TaggedForm.i w.val := (localCore_row_form w.property).choose_spec.1
    rw [map_smul]
    change MarkedSemigroup.form.incl ((localCore_row_form (c • u).property).choose) = _
    rw [h (c • u), h u]
    exact map_smul TaggedForm.i c u.val

private theorem restrictEmbed_value (u : localCore) :
    MarkedSemigroup.form.incl (restrictEmbed u) = TaggedForm.i u.val :=
  (localCore_row_form u.property).choose_spec.1

private theorem restrictEmbed_norm (u : localCore) :
    ‖restrictEmbed u‖ = ‖localCore.subtype u‖ := by
  have hv := MarkedSemigroup.form.graph_norm_sq (restrictEmbed u)
  have hu : ‖u.val‖ ^ 2 = ‖TaggedForm.i u.val‖ ^ 2 + TaggedForm.E u.val u.val :=
    TaggedForm.markedForm.graph_norm_sq u.val
  rw [restrictEmbed_value u] at hv
  have he : MarkedSemigroup.form.energy (restrictEmbed u) (restrictEmbed u) =
      TaggedForm.E u.val u.val := (localCore_row_form u.property).choose_spec.2
  rw [he] at hv
  change ‖restrictEmbed u‖ = ‖u.val‖
  nlinarith [norm_nonneg (restrictEmbed u), norm_nonneg u.val]

private theorem dense_subtype : DenseRange localCore.subtype := by
  have h : range localCore.subtype = (localCore : Set TaggedForm.FormSpace) :=
    congrArg (fun s : Submodule ℝ TaggedForm.FormSpace => (s : Set TaggedForm.FormSpace))
      localCore.range_subtype
  rw [DenseRange, h]
  exact dense_localCore

/-- The form-norm isometric inclusion of the pinned marked closure in the row form. -/
def formEmbedding : TaggedForm.FormSpace →ₗᵢ[ℝ] MarkedSemigroup.FormDomain :=
  restrictEmbed.extendOfIsometry dense_subtype restrictEmbed_norm

theorem formEmbedding_value (u : TaggedForm.FormSpace) :
    MarkedSemigroup.form.incl (formEmbedding u) = TaggedForm.markedForm.incl u := by
  have hclosed : IsClosed {u : TaggedForm.FormSpace |
      MarkedSemigroup.form.incl (formEmbedding u) = TaggedForm.markedForm.incl u} :=
    isClosed_eq (MarkedSemigroup.form.incl.continuous.comp formEmbedding.continuous)
      TaggedForm.markedForm.incl.continuous
  exact dense_subtype.induction_on (p := fun u =>
    MarkedSemigroup.form.incl (formEmbedding u) = TaggedForm.markedForm.incl u) u hclosed fun v => by
    change MarkedSemigroup.form.incl (formEmbedding (localCore.subtype v)) = TaggedForm.i v.val
    rw [formEmbedding, LinearMap.extendOfIsometry_eq, restrictEmbed_value]

theorem formEmbedding_energy (u : TaggedForm.FormSpace) :
    MarkedSemigroup.form.energy (formEmbedding u) (formEmbedding u) =
      TaggedForm.markedForm.energy u u := by
  have h₁ := MarkedSemigroup.form.graph_norm_sq (formEmbedding u)
  have h₂ := TaggedForm.markedForm.graph_norm_sq u
  rw [formEmbedding.norm_map, formEmbedding_value] at h₁
  linarith

theorem marked_domain_subset_row :
    TaggedForm.markedForm.domain ≤ MarkedSemigroup.form.domain := by
  rintro u ⟨v,rfl⟩
  exact ⟨formEmbedding v, formEmbedding_value v⟩

end Embedding

section Exhaustion

private def radius (n : ℕ) : ℝ := (n : ℝ) + 2

private theorem radius_one_lt (n : ℕ) : 1 < radius n := by
  unfold radius
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem radius_atTop : Tendsto radius atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- The recurrence tests with inner and outer radii `n+2` and `(n+2)^2`. -/
def logCoreSeq (n : ℕ) : LabD0 := logCore (radius n) (radius_one_lt n)

theorem logCoreSeq_unit (n : ℕ) (q : Lab) : (logCoreSeq n).val q ∈ Icc 0 1 :=
  logCore_unit _ _ q

theorem logCoreSeq_tendsto (q : Lab) : Tendsto (fun n => (logCoreSeq n).val q) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_atTop.mp radius_atTop ‖q.1‖] with n hn
  exact (logCore_one (radius_one_lt n) hn).symm

theorem logCoreSeq_marked_energy :
    Tendsto (fun n => labEnergy (logCoreSeq n) (logCoreSeq n)) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := ChartEnergy.exists_logStep_deriv_bound
  have hln := Real.tendsto_log_atTop.comp radius_atTop
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hln
  apply squeeze_zero (fun n => by
    rw [← TaggedForm.markedForm_core_energy]
    exact TaggedForm.markedForm.nonneg _)
      (fun n => logCore_energy_le (radius_one_lt n) hC)
  simpa only [mul_zero, div_eq_mul_inv, Function.comp_apply] using
    h.const_mul (Real.pi * Real.pi⁻¹ * C^2)

theorem logCoreSeq_row_energy :
    ∃ v : ℕ → MarkedSemigroup.FormDomain,
      (∀ n, MarkedSemigroup.form.incl (v n) = value (logCoreSeq n)) ∧
      Tendsto (fun n => MarkedSemigroup.form.energy (v n) (v n)) atTop (𝓝 0) := by
  choose v hv hE using fun n =>
    MarkedSemigroup.tagTest_in_form (NonCollision.logExhaust (radius n) (radius_one_lt n))
      (fun z => (NonCollision.logExhaust_mem_Icc (radius n) (radius_one_lt n) z).1)
  exact ⟨v, hv, squeeze_zero (fun n => MarkedSemigroup.form.nonneg (v n)) hE
    logCoreSeq_marked_energy⟩

/-- Uniform graph bounds pass to ambient limits of pinned marked values. -/
theorem marked_domain_of_bounded_approx {v : ℕ → TaggedForm.FormSpace} {f : LabH}
    {B : ℝ} (hB : ∀ n, ‖v n‖ ≤ B)
    (h : Tendsto (fun n => TaggedForm.markedForm.incl (v n)) atTop (𝓝 f)) :
    f ∈ TaggedForm.markedForm.domain := by
  obtain ⟨p, w, hp, hw⟩ := TaggedFormCalculus.bounded_weak_limit hB
  refine ⟨w, ?_⟩
  apply ext_inner_left ℝ
  intro z
  let L : TaggedForm.FormSpace →L[ℝ] ℝ :=
    ((InnerProductSpace.toDual ℝ LabH) z).comp TaggedForm.markedForm.incl
  apply tendsto_nhds_unique (hw L)
  have hz : Tendsto (fun n => ⟪z, TaggedForm.markedForm.incl (v n)⟫)
      (p : Filter ℕ) (𝓝 ⟪z, f⟫) :=
    (tendsto_const_nhds (x := z)).inner (h.mono_left hp)
  exact hz

end Exhaustion

section CutoffApproximation

private theorem localCore_has_finite_support {u : TaggedForm.FormSpace} (hu : u ∈ localCore) :
    ∃ S : Finset Sheet,
      ∀ᵐ q ∂Γ, (∀ s ∈ S, q ∉ s.states) → TaggedForm.i u q = 0 := by
  classical
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s,hs⟩ := hu.2
    refine ⟨{s},?_⟩
    change ∀ᵐ q ∂Γ, q ∉ s.states → TaggedForm.i u q = 0 at hs
    filter_upwards [hs] with q hq h
    exact hq (h s (Finset.mem_singleton_self s))
  | zero =>
    refine ⟨∅,?_⟩
    rw [map_zero]
    exact (Lp.coeFn_zero ℝ 2 Γ).mono fun q h _ => h
  | add u v _ _ hu hv =>
    obtain ⟨S,hS⟩ := hu
    obtain ⟨T,hT⟩ := hv
    refine ⟨S ∪ T,?_⟩
    rw [map_add]
    filter_upwards [hS,hT,Lp.coeFn_add (TaggedForm.i u) (TaggedForm.i v)] with q hS hT he hh
    rw [he,Pi.add_apply,hS (fun s hs => hh s (Finset.mem_union_left _ hs)),
      hT (fun s hs => hh s (Finset.mem_union_right _ hs)),add_zero]
  | smul c u _ hu =>
    obtain ⟨S,hS⟩ := hu
    refine ⟨S,?_⟩
    rw [map_smul]
    filter_upwards [hS,Lp.coeFn_smul c (TaggedForm.i u)] with q hh he hc
    rw [he,Pi.smul_apply,hh hc,smul_zero]

private theorem incl_norm_le (u : TaggedForm.FormSpace) : ‖TaggedForm.i u‖ ≤ ‖u‖ := by
  have h : ‖u‖ ^ 2 = ‖TaggedForm.i u‖ ^ 2 + TaggedForm.E u u :=
    TaggedForm.markedForm.graph_norm_sq u
  have hE : 0 ≤ TaggedForm.E u u := TaggedForm.markedForm.nonneg u
  nlinarith [norm_nonneg (TaggedForm.i u),norm_nonneg u]

private theorem energy_add_bound (u v : TaggedForm.FormSpace) :
    TaggedForm.E (u + v) (u + v) ≤ 2 * (TaggedForm.E u u + TaggedForm.E v v) := by
  have h : 0 ≤ TaggedForm.E (u-v) (u-v) := TaggedForm.markedForm.nonneg (u-v)
  simp only [map_sub,LinearMap.sub_apply] at h
  simp only [map_add,LinearMap.add_apply]
  linarith

private theorem exists_unitBox_local_approx (f : TaggedForm.FormSpace)
    (hf : ∀ᵐ q ∂Γ, TaggedForm.i f q ∈ Icc 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : TaggedForm.FormSpace, u ∈ localCore ∧
      (∀ᵐ q ∂Γ, TaggedForm.i u q ∈ Icc 0 1) ∧
      ‖TaggedForm.i u - TaggedForm.i f‖ ≤ ε ∧
      TaggedForm.E u u ≤ 2 * (TaggedForm.E f f + ε^2) := by
  obtain ⟨v,hclose,hv⟩ := Metric.dense_iff.mp dense_localCore f ε hε
  have hnorm : ‖v-f‖ < ε := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hclose
  have hfin := localCore_has_finite_support hv
  obtain ⟨u,hu,hE⟩ := TaggedFormCalculus.normalContraction_operates v (clip_lipschitz 1) (by norm_num)
  have hbox : ∀ᵐ q ∂Γ, TaggedForm.i u q ∈ Icc 0 1 := hu.mono fun q h => by
    rw [h]
    exact ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  have huLoc : u ∈ localCore := by
    obtain ⟨S,hS⟩ := hfin
    apply mem_localCore_of_finset S u
      ⟨1,zero_le_one,hbox.mono fun _ h => (abs_of_nonneg h.1).symm ▸ h.2⟩
    filter_upwards [hu,hS] with q h₁ h₂ hs
    rw [h₁,h₂ hs]
    norm_num
  refine ⟨u,huLoc,hbox,?_,?_⟩
  · have hL : ‖TaggedForm.i u - TaggedForm.i f‖ ≤ ‖TaggedForm.i (v-f)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      rw [map_sub]
      filter_upwards [hu,hf,Lp.coeFn_sub (TaggedForm.i u) (TaggedForm.i f),
        Lp.coeFn_sub (TaggedForm.i v) (TaggedForm.i f)] with q he hq h₁ h₂
      rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,he]
      have hc := (clip_lipschitz 1).dist_le_mul (TaggedForm.i v q) (TaggedForm.i f q)
      simpa only [dist_eq_norm,NNReal.coe_one,one_mul,min_eq_right hq.2,max_eq_right hq.1] using hc
    exact hL.trans ((incl_norm_le (v-f)).trans hnorm.le)
  · have hnormsq := pow_le_pow_left₀ (norm_nonneg (v-f)) hnorm.le 2
    have hgraph : ‖v-f‖ ^ 2 = ‖TaggedForm.i (v-f)‖ ^ 2 + TaggedForm.E (v-f) (v-f) :=
      TaggedForm.markedForm.graph_norm_sq (v-f)
    have he := energy_add_bound (v-f) f
    rw [sub_add_cancel] at he
    linarith [sq_nonneg ‖TaggedForm.i (v-f)‖]

end CutoffApproximation

section ReverseInclusion

private theorem row_product_energy {u w : TaggedForm.FormSpace} (g : MarkedSemigroup.FormDomain)
    {M : ℝ} (hf : ∀ᵐ q ∂Γ, TaggedForm.i u q ∈ Icc 0 1)
    (hg : ∀ᵐ q ∂Γ, |MarkedSemigroup.form.incl g q| ≤ M)
    (hw : ⇑(TaggedForm.i w) =ᵐ[Γ] fun q => TaggedForm.i u q * MarkedSemigroup.form.incl g q) :
    TaggedForm.E w w ≤ 2 * (MarkedSemigroup.form.energy g g + M^2 * TaggedForm.E u u) := by
  have hL := MarkedSemigroup.form_energy_tendsto (formEmbedding w) (formEmbedding w)
  simp only [formEmbedding_value, formEmbedding_energy] at hL
  change Filter.Tendsto (fun t => MarkedSemigroup.secant t (TaggedForm.i w) (TaggedForm.i w))
    _ _ at hL
  apply le_of_tendsto hL
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hU := MarkedSemigroup.FormDomain.secant_le_energy (formEmbedding u) ht'
  have hG := MarkedSemigroup.FormDomain.secant_le_energy g ht'
  change MarkedSemigroup.secant t (MarkedSemigroup.form.incl (formEmbedding u))
    (MarkedSemigroup.form.incl (formEmbedding u)) ≤
    MarkedSemigroup.form.energy (formEmbedding u) (formEmbedding u) at hU
  rw [formEmbedding_value, formEmbedding_energy] at hU
  exact (secant_product_le t _ _ _ M hf hg hw).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add hG (mul_le_mul_of_nonneg_left hU (sq_nonneg M))) (by norm_num))

private theorem bounded_row_mem_marked (g : MarkedSemigroup.FormDomain) {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ᵐ q ∂Γ, |MarkedSemigroup.form.incl g q| ≤ M) :
    MarkedSemigroup.form.incl g ∈ TaggedForm.markedForm.domain := by
  let f (n : ℕ) := TaggedForm.coreEmbed (logCoreSeq n)
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε n : 0 < ε n := by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simp only [ε,one_div]
    exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcoef n : ⇑(TaggedForm.i (f n)) =ᵐ[Γ] (logCoreSeq n).val := by
    rw [TaggedForm.i_coreEmbed]
    exact MemLp.coeFn_toLp _
  have hf n : ∀ᵐ q ∂Γ, TaggedForm.i (f n) q ∈ Icc 0 1 := by
    filter_upwards [hcoef n] with q hq
    rw [hq]
    exact logCoreSeq_unit n q
  choose u hu huBox huClose huE using fun n => exists_unitBox_local_approx (f n) (hf n) (hε n)
  choose w hw using fun n => localCore_mul_row (hu n) g hM hg
  have hdiff : Tendsto (fun n => TaggedForm.i (u n) - TaggedForm.i (f n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) huClose hε0
  obtain ⟨j,hj,hja⟩ := (tendstoInMeasure_of_tendsto_Lp hdiff).exists_seq_tendsto_ae
  have hut : ∀ᵐ q ∂Γ, Tendsto (fun n => TaggedForm.i (u (j n)) q) atTop (𝓝 1) := by
    filter_upwards [hja, Lp.coeFn_zero ℝ 2 Γ, ae_all_iff.mpr hcoef,
      ae_all_iff.mpr (fun n => Lp.coeFn_sub (TaggedForm.i (u n)) (TaggedForm.i (f n)))]
      with q ha hzero hc hd
    rw [hzero,Pi.zero_apply] at ha
    have hfc : Tendsto (fun n => TaggedForm.i (f (j n)) q) atTop (𝓝 1) :=
      ((logCoreSeq_tendsto q).comp hj.tendsto_atTop).congr' <|
        Eventually.of_forall fun n => (hc (j n)).symm
    convert ha.add hfc using 1
    · ext n
      rw [hd (j n),Pi.sub_apply,sub_add_cancel]
    · simp
  let v := MarkedSemigroup.form.incl g
  have hval : Tendsto (fun n => TaggedForm.i (w (j n))) atTop (𝓝 v) := by
    have h := Ginibre.Static.tendsto_toLp_of_dominated
      (fun n => Lp.memLp (TaggedForm.i (w (j n)))) (Lp.memLp v) (Lp.memLp v)
      (fun n => by
        filter_upwards [hw (j n),huBox (j n)] with q hq hbox
        change ‖TaggedForm.i (w (j n)) q - v q‖ ≤ ‖v q‖
        rw [hq, ← sub_one_mul, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (by
          rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hbox.2)]
          linarith [hbox.1]))
      (by
        filter_upwards [hut,ae_all_iff.mpr hw] with q hq hval
        simpa only [one_mul] using (hq.mul_const (v q)).congr'
          (Eventually.of_forall fun n => (hval (j n)).symm))
    simpa only [Lp.toLp_coeFn] using h
  have hEn : Tendsto (fun n => TaggedForm.E (u n) (u n)) atTop (𝓝 0) := by
    have hF : Tendsto (fun n => TaggedForm.E (f n) (f n)) atTop (𝓝 0) := by
      change Tendsto (fun n => TaggedForm.markedForm.energy
        (TaggedForm.coreEmbed (logCoreSeq n)) (TaggedForm.coreEmbed (logCoreSeq n))) atTop (𝓝 0)
      simpa only [TaggedForm.markedForm_core_energy] using logCoreSeq_marked_energy
    have hs : Tendsto (fun n => 2 * (TaggedForm.E (f n) (f n) + ε n ^ 2)) atTop (𝓝 0) := by
      simpa using (hF.add (hε0.pow 2)).const_mul (2 : ℝ)
    exact squeeze_zero (fun n => TaggedForm.markedForm.nonneg (u n)) huE hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hEn.eventually_lt_const (show (0 : ℝ) < 1 by norm_num))
  let k (n : ℕ) := j (n + N)
  have hk : Tendsto k atTop atTop := hj.tendsto_atTop.comp (tendsto_add_atTop_nat N)
  have hnk n : N ≤ k n := (Nat.le_add_left N n).trans (hj.id_le (n + N))
  apply marked_domain_of_bounded_approx
    (v := fun n => w (k n))
    (B := ‖v‖ + (2 * (MarkedSemigroup.form.energy g g + M^2) + 1))
  · intro n
    have hi : ‖TaggedForm.i (w (k n))‖ ≤ ‖v‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hw (k n), huBox (k n)] with q hq hb
      rw [hq,norm_mul,Real.norm_eq_abs,abs_of_nonneg hb.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hb.2
    have hE := (row_product_energy g (huBox (k n)) hg (hw (k n))).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left (hN _ (hnk n)).le (sq_nonneg M)) _)
        (show (0 : ℝ) ≤ 2 by norm_num))
    rw [mul_one] at hE
    have hnorm : ‖w (k n)‖ ^ 2 =
        ‖TaggedForm.i (w (k n))‖ ^ 2 + TaggedForm.E (w (k n)) (w (k n)) :=
      TaggedForm.markedForm.graph_norm_sq _
    have hB : 0 ≤ 2 * (MarkedSemigroup.form.energy g g + M^2) :=
      mul_nonneg (by norm_num) (add_nonneg (MarkedSemigroup.form.nonneg _) (sq_nonneg _))
    nlinarith [sq_nonneg (2 * (MarkedSemigroup.form.energy g g + M^2)),
      norm_nonneg (w (k n)), norm_nonneg v, norm_nonneg (TaggedForm.i (w (k n))),
      pow_le_pow_left₀ (norm_nonneg (TaggedForm.i (w (k n)))) hi 2,
      mul_nonneg hB (norm_nonneg v)]
  · exact hval.comp (tendsto_add_atTop_nat N)

/-- The row form lies in the pinned marked domain, by logarithmic exhaustion. -/
theorem row_domain_subset_marked :
    MarkedSemigroup.form.domain ≤ TaggedForm.markedForm.domain := by
  rintro v ⟨g,rfl⟩
  let φ (n : ℕ) (x : ℝ) := max (-(n : ℝ)) (min (n : ℝ) x)
  have hLip n : LipschitzWith 1 (φ n) :=
    (LipschitzWith.id.const_min (n : ℝ)).const_max (-(n : ℝ))
  have hφ n : φ n 0 = 0 := by
    simp [φ]
  choose gn hgn hgE using fun n : ℕ => MarkedSemigroup.normalContraction_operates g (φ n) (hLip n) (hφ n)
  have hgnB n : ∀ᵐ q ∂Γ, |MarkedSemigroup.form.incl (gn n) q| ≤ (n : ℝ) := by
    filter_upwards [hgn n] with q hq
    rw [hq,abs_le]
    exact ⟨le_max_left .., max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left ..)⟩
  choose w hw using fun n => bounded_row_mem_marked (gn n) (Nat.cast_nonneg (α := ℝ) n) (hgnB n)
  change ∀ n, TaggedForm.markedForm.incl (w n) = MarkedSemigroup.form.incl (gn n) at hw
  let v := MarkedSemigroup.form.incl g
  have hNorm (n : ℕ) : ‖TaggedForm.i (w n)‖ ≤ ‖v‖ := by
    change ‖TaggedForm.markedForm.incl (w n)‖ ≤ ‖v‖
    rw [hw n]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hgn n] with q hq
    rw [hq]
    simpa only [dist_eq_norm,NNReal.coe_one,one_mul,hφ n,sub_zero] using
      (hLip n).dist_le_mul (v q) 0
  have hE (n : ℕ) : TaggedForm.E (w n) (w n) ≤ MarkedSemigroup.form.energy g g := by
    have he : formEmbedding (w n) = gn n :=
      MarkedSemigroup.form.injective ((formEmbedding_value _).trans (hw n))
    have h := formEmbedding_energy (w n)
    rw [he] at h
    exact h.symm.trans_le (hgE n)
  apply marked_domain_of_bounded_approx (v := w)
    (B := ‖v‖ + MarkedSemigroup.form.energy g g + 1)
  · intro n
    have hnorm : ‖w n‖ ^ 2 = ‖TaggedForm.i (w n)‖ ^ 2 + TaggedForm.E (w n) (w n) :=
      TaggedForm.markedForm.graph_norm_sq _
    have hB := MarkedSemigroup.form.nonneg g
    nlinarith [sq_nonneg (MarkedSemigroup.form.energy g g),
      norm_nonneg (w n), norm_nonneg v, norm_nonneg (TaggedForm.i (w n)),
      pow_le_pow_left₀ (norm_nonneg (TaggedForm.i (w n))) (hNorm n) 2,
      mul_nonneg hB (norm_nonneg v),hE n]
  · have h := Ginibre.Static.tendsto_toLp_of_dominated
      (fun n => Lp.memLp (MarkedSemigroup.form.incl (gn n))) (Lp.memLp v) (Lp.memLp v)
      (fun n => by
        filter_upwards [hgn n] with q hq
        change ‖MarkedSemigroup.form.incl (gn n) q - v q‖ ≤ ‖v q‖
        rw [hq,Real.norm_eq_abs,Real.norm_eq_abs]
        by_cases hx : 0 ≤ v q
        · have hm : 0 ≤ φ n (v q) := by
            exact le_max_of_le_right (le_min (Nat.cast_nonneg _) hx)
          have hle : φ n (v q) ≤ v q :=
            max_le ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans hx) (min_le_right ..)
          rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonneg hx]
          linarith
        · have hle : v q ≤ φ n (v q) := by
            apply le_max_of_le_right
            exact le_min ((le_of_not_ge hx).trans (Nat.cast_nonneg _)) le_rfl
          have hm : φ n (v q) ≤ 0 :=
            max_le (neg_nonpos.mpr (Nat.cast_nonneg _)) ((min_le_right ..).trans (le_of_not_ge hx))
          rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonpos (le_of_not_ge hx)]
          linarith)
      (by
        filter_upwards [ae_all_iff.mpr hgn] with q hq
        apply tendsto_const_nhds.congr'
        filter_upwards [(tendsto_atTop.mp tendsto_natCast_atTop_atTop) |v q|] with n hn
        rw [hq n]
        have hh := abs_le.mp hn
        exact (show φ n (v q) = v q by simp [φ,min_eq_right hh.2,max_eq_right hh.1]).symm)
    simp only [Lp.toLp_coeFn] at h
    exact h.congr' (Eventually.of_forall fun n => (hw n).symm)

end ReverseInclusion

section Assembly

/-- A surjective graph isometry fixing the laboratory values identifies the
variational resolvents and therefore the associated semigroups. -/
theorem semigroup_eq_of_value_isometry
    (e : TaggedForm.FormSpace ≃ₗᵢ[ℝ] MarkedSemigroup.FormDomain)
    (he : ∀ u, MarkedSemigroup.form.incl (e u) = TaggedForm.markedForm.incl u) :
    MarkedSemigroup.QL2 = TaggedForm.markedForm.semigroup := by
  let F := TaggedForm.markedForm
  let G := MarkedSemigroup.form
  have henergy (u v : TaggedForm.FormSpace) : G.energy (e u) (e v) = F.energy u v := by
    have hn := e.norm_map (u + v)
    rw [map_add] at hn
    have ha := norm_add_sq_real (e u) (e v)
    have hb := norm_add_sq_real u v
    rw [hn, e.norm_map, e.norm_map] at ha
    have h : ⟪e u, e v⟫ = ⟪u, v⟫ := by linarith
    rw [G.graph_inner, F.graph_inner, he, he] at h
    linarith
  have hres (a : ℝ) (ha : 0 < a) (x : LabH) : G.resolvent a ha x = F.resolvent a ha x := by
    let u := F.solve a ha x
    have hsol : e u = G.solve a ha x := by
      apply G.solve_unique ha
      intro v
      obtain ⟨w, rfl⟩ := e.surjective v
      rw [he, he, henergy]
      exact F.solve_spec a ha x w
    change G.incl (G.solve a ha x) = F.incl u
    rw [← hsol, he]
  have h := MarkedSemigroup.form_isAssociated
  have h' : F.IsAssociated MarkedSemigroup.QL2 :=
    ⟨h.zero, h.add, h.bound, h.symm, h.strong,
      fun a ha x => (h.laplace a ha x).trans (hres a ha x)⟩
  exact F.associated_unique h' F.isAssociated

/-- The analytic closed marked form and the form of the tagged rows have the same domain. -/
theorem ginInf_marked_domain_eq :
    MarkedSemigroup.form.domain = TaggedForm.markedForm.domain :=
  le_antisymm row_domain_subset_marked marked_domain_subset_row

/-- The value-preserving linear isometric equivalence of the two marked graph spaces. -/
def formIso : TaggedForm.FormSpace ≃ₗᵢ[ℝ] MarkedSemigroup.FormDomain :=
  LinearIsometryEquiv.ofSurjective formEmbedding fun g => by
    have h : MarkedSemigroup.form.incl g ∈ MarkedSemigroup.form.domain := ⟨g,rfl⟩
    obtain ⟨u,hu⟩ := row_domain_subset_marked h
    exact ⟨u,MarkedSemigroup.form.injective ((formEmbedding_value u).trans hu)⟩

theorem formIso_value (u : TaggedForm.FormSpace) :
    MarkedSemigroup.form.incl (formIso u) = TaggedForm.markedForm.incl u :=
  formEmbedding_value u

theorem formIso_energy (u v : TaggedForm.FormSpace) :
    MarkedSemigroup.form.energy (formIso u) (formIso v) = TaggedForm.markedForm.energy u v := by
  have h := formIso.inner_map_map (𝕜 := ℝ) u v
  rw [MarkedSemigroup.form.graph_inner, TaggedForm.markedForm.graph_inner,
    formIso_value, formIso_value] at h
  linarith

/-- The pinned row form is exactly the dC1 closure, under their common laboratory values. -/
theorem ginInf_marked_forms_identified :
    MarkedSemigroup.form.domain = TaggedForm.markedForm.domain ∧
      (∀ u, MarkedSemigroup.form.incl (formIso u) = TaggedForm.markedForm.incl u) ∧
      (∀ u v, MarkedSemigroup.form.energy (formIso u) (formIso v) = TaggedForm.markedForm.energy u v) :=
  ⟨ginInf_marked_domain_eq, formIso_value, formIso_energy⟩

/-- The (L^2) operators of the pinned tagged rows are the semigroup of the dC1 closure. -/
theorem ginInf_marked_semigroup_eq (t : ℝ≥0) :
    MarkedSemigroup.QL2 t = TaggedForm.markedForm.semigroup t :=
  congrFun (semigroup_eq_of_value_isometry formIso formIso_value) t

end Assembly

end

end Ginibre.Dyn.MarkedIdentification
