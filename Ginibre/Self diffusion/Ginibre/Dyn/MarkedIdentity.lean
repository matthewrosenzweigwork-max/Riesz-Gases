import Ginibre.Dyn.MarkedIdentification
import Ginibre.Dyn.MarkedUniqueness
import Ginibre.Dyn.UnmarkedDiffusion

/-! Proper association of the pinned one-tag law on the laboratory Campbell space. -/

namespace Ginibre.Dyn.MarkedIdentity

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open Ginibre.ConfSpace
open Ginibre.Dirichlet DiffusionUniqueness
open Ginibre.Dyn.TaggedCore (Lab LabH Γ)
open Ginibre.Dyn.TaggedForm (FormSpace markedForm)

noncomputable section

local notation "Q" => MarkedCounted.Qgin
local notation "S" => MarkedCounted.Sgin
local notation "P" => GinConfKernel.P
local notation "U" => MarkedCharts.labSheet
local notation "K" => KilledRows.isolationSheet
local notation "avoid" => MarkedIdentification.markedAvoid
local notation "kill" => MarkedIdentification.markedKilledRow
local notation "hW" => NonCollision.equilibrium_WNE_eq_one

/-- The pinned marked good set for the carried law. -/
def goodStarts : Set Lab := MarkedLaw.kappa ⁻¹' S

/-- The pinned co-polar starts are invariant at every real time. -/
theorem good_Qgin : good markedForm Q goodStarts :=
  ⟨MarkedCounted.Sgin_spec.2.1.preimage MarkedLaw.measurable_kappa,
    MarkedChartsFull.cap_marked_Sgin_compl, fun q hq =>
      (MarkedLaw.Q_normal hW q).and (MarkedLaw.Q_stays hW hq)⟩

private theorem measurable_shift (t : ℝ≥0) :
    Measurable (shift (X := Lab) t) :=
  ContinuousMap.measurable_iff_eval.mpr fun s => ContinuousMap.measurable_eval (t + s)

/-- The deterministic whole-future identity on the Borel history of each marked row. -/
theorem Qgin_markov (q : Lab) (t : ℝ≥0) {A B : Set MarkedLaw.MarkPath}
    (hA : MeasurableSet[past t] A) (hB : MeasurableSet B) :
    Q q (A ∩ shift t ⁻¹' B) = ∫⁻ w in A, Q (ev t w) B ∂Q q := by
  open AugmentedFiltration FiltrationTransportGeneric in
  let F := GinConfFiltration.fixed (Q q)
  let τ : MarkedLaw.MarkPath → WithTop ℝ≥0 := fun _ => t
  have he : (Measure.dirac q).bind Q = Q q := Measure.dirac_bind MarkedCounted.Qgin.measurable q
  have h := (MarkedLaw.Q_fixed_laws hW (Measure.dirac q)).2
  change Whole ((Measure.dirac q).bind Q) Q ev shift
    (GinConfFiltration.fixed ((Measure.dirac q).bind Q)) at h
  rw [he] at h
  have hτ : IsStoppingTime F τ := isStoppingTime_const F _
  have hAraw : MeasurableSet A := (iSup_le fun s : Iic t => (show Measurable (ev (X := Lab) s.val) from ContinuousMap.measurable_eval _).comap_le) A hA
  have hU : StoppedEvent (ambient (Q q)) F τ A := by
    refine ⟨le_eventuallyMeasurableSpace A hAraw, fun s => ?_⟩
    by_cases hs : t ≤ s
    · have htA : MeasurableSet[F t] A := by
        change MeasurableSet[completeAt (Q q) (past t)] A
        exact le_eventuallyMeasurableSpace A hA
      have hset : {w | τ w ≤ s} = univ := eq_univ_of_forall fun _ => WithTop.coe_le_coe.mpr hs
      simpa only [hset, inter_univ] using F.mono hs A htA
    · have hset : {w | τ w ≤ s} = ∅ := eq_empty_iff_forall_notMem.mpr
        fun _ hn => hs (WithTop.coe_le_coe.mp hn)
      rw [hset,inter_empty]
      exact @MeasurableSet.empty _ (F s)
  have hb := h τ hτ A hU B hB
  simp only [τ, WithTop.coe_lt_top, WithTop.untopD_coe, Set.ofPred_true, inter_univ] at hb
  change _ = ∫⁻ w in A, Q (ev t w) B ∂completedLaw (Q q) at hb
  have hm : Measurable (fun w : MarkedLaw.MarkPath => Q (ev t w) B) :=
    (MarkedCounted.Qgin.measurable_coe hB).comp (ContinuousMap.measurable_eval t)
  have hi : @Measurable MarkedLaw.MarkPath MarkedLaw.MarkPath (ambient (Q q))
      inferInstance id := measurable_id'' le_eventuallyMeasurableSpace
  have hmap : @Measure.map MarkedLaw.MarkPath MarkedLaw.MarkPath (ambient (Q q)) inferInstance id
      ((completedLaw (Q q)).restrict A) = (Q q).restrict A := by
    ext T hT
    rw [Measure.map_apply hi hT, Measure.restrict_apply (hi hT), Measure.restrict_apply hT]
    exact Measure.completion_apply _ _
  have hlin := @lintegral_map MarkedLaw.MarkPath MarkedLaw.MarkPath (ambient (Q q)) inferInstance
    ((completedLaw (Q q)).restrict A) (fun w => Q (ev t w) B) id hm hi
  exact (Measure.completion_apply (Q q) _).symm.trans (hb.trans
    (hlin.symm.trans (congrArg (fun ν : Measure MarkedLaw.MarkPath => ∫⁻ w, Q (ev t w) B ∂ν) hmap)))

private theorem pt_apply (s : ℝ≥0) (q : Lab) : pt Q s q = (Q q).map (ev s) :=
  Kernel.map_apply MarkedCounted.Qgin (show Measurable (ev (X := Lab) s) from
    ContinuousMap.measurable_eval s) q

private theorem act_eq_pathIntegral (s : ℝ≥0) {f : Lab → ℝ} (hf : Measurable f) (q : Lab) :
    ClosedForm.act (pt Q s) f q = ∫ v : MarkedLaw.MarkPath, f (v s) ∂Q q := by
  have hev : Measurable (ev (X := Lab) s) := ContinuousMap.measurable_eval s
  rw [ClosedForm.act, pt_apply,
    integral_map hev.aemeasurable hf.aestronglyMeasurable]
  rfl

private theorem act_bound (s : ℝ≥0) {f : Lab → ℝ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ q, |f q| ≤ M) (q : Lab) : |ClosedForm.act (pt Q s) f q| ≤ M := by
  rw [act_eq_pathIntegral s hf]
  simpa [Real.norm_eq_abs, Measure.real] using
    (norm_integral_le_of_norm_le_const (μ := Q q) (C := M)
      (f := fun v : MarkedLaw.MarkPath => f (v s)) (ae_of_all _ fun v =>
        by simpa only [Real.norm_eq_abs] using hb (v s)))

private theorem act_add (s u : ℝ≥0) {f : Lab → ℝ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ q, |f q| ≤ M) (q : Lab) :
    ClosedForm.act (pt Q (s+u)) f q =
      ClosedForm.act (pt Q s) (ClosedForm.act (pt Q u) f) q := by
  let J := Kernel.const Unit (pt Q s q)
  have hev : Measurable (ev (X := Lab) s) := ContinuousMap.measurable_eval s
  have hmap : (Q ∘ₖ J) () = (Q q).map (shift s) := by
    ext B hB
    rw [Kernel.comp_apply' _ _ _ hB, Kernel.const_apply, Measure.map_apply (measurable_shift s) hB,
      pt_apply,
      lintegral_map (MarkedCounted.Qgin.measurable_coe hB) hev]
    exact (MarkedSemigroup.shift_row s q hB).symm
  have hval : Measurable (fun v : MarkedLaw.MarkPath => f (v u)) :=
    hf.comp (ContinuousMap.measurable_eval u)
  rw [act_eq_pathIntegral _ hf, act_eq_pathIntegral _ (ClosedForm.measurable_act _ hf),
    ← show ∫ v : MarkedLaw.MarkPath, f ((shift s v) u) ∂Q q =
        ∫ v : MarkedLaw.MarkPath, f (v (s+u)) ∂Q q from rfl,
    ← integral_map (measurable_shift s).aemeasurable hval.aestronglyMeasurable,
    ← hmap]
  have hi : Integrable (fun v : MarkedLaw.MarkPath => f (v u)) ((Q ∘ₖ J) ()) := by
    rw [hmap]
    have : IsProbabilityMeasure ((Q q).map (shift s)) :=
      ⟨by rw [Measure.map_apply (measurable_shift s) MeasurableSet.univ, preimage_univ, measure_univ]⟩
    apply Integrable.of_bound hval.aestronglyMeasurable M
    exact ae_of_all _ fun v => by simpa only [Real.norm_eq_abs] using hb (v u)
  rw [Kernel.integral_comp hi, Kernel.const_apply, pt_apply,
    integral_map hev.aemeasurable
      (hval.stronglyMeasurable.integral_kernel (κ := Q)).aestronglyMeasurable]
  simp only [act_eq_pathIntegral u hf, ev]

/-- Conditional on survival in the closed sheet, the restarted row approximates
the full row with error bounded by the actual exit probability. -/
theorem row_chart_error (a : ℂ) (r R : ℝ) (s u : ℝ≥0) {f : Lab → ℝ}
    (hf : Measurable f) {M : ℝ} (hb : ∀ q, |f q| ≤ M) (q : Lab) :
    |ClosedForm.act (pt Q (s+u)) f q - kill a r R s (ClosedForm.act (pt Q u) f) q| ≤
      M * (1 - kill a r R s 1 q) := by
  let g := ClosedForm.act (pt Q u) f
  let A := avoid a r R s
  have hA : MeasurableSet A := (MarkedIdentification.isClosed_markedAvoid a r R s).measurableSet
  have hg : Measurable g := ClosedForm.measurable_act _ hf
  have hgev : Measurable (fun v : MarkedLaw.MarkPath => g (v s)) :=
    hg.comp (ContinuousMap.measurable_eval s)
  have hi : Integrable (fun v : MarkedLaw.MarkPath => g (v s)) (Q q) :=
    Integrable.of_bound hgev.aestronglyMeasurable M
      (ae_of_all _ fun v => by simpa only [Real.norm_eq_abs] using act_bound u hf hb (v s))
  have hconst : 1 - kill a r R s 1 q = (Q q).real Aᶜ := by
    have h := integral_add_compl (μ := Q q) hA (integrable_const (1 : ℝ))
    change (∫ _ in A, (1 : ℝ) ∂Q q) + (∫ _ in Aᶜ, (1 : ℝ) ∂Q q) =
      (∫ _ : MarkedLaw.MarkPath, (1 : ℝ) ∂Q q) at h
    simp only [integral_const, Measure.restrict_apply_univ, smul_eq_mul, mul_one,
      Measure.real, measure_univ, ENNReal.toReal_one] at h
    unfold MarkedIdentification.markedKilledRow
    rw [show (fun v : MarkedLaw.MarkPath => (1 : Lab → ℝ) (v s)) = 1 from rfl]
    change 1 - (∫ _ in A, (1 : ℝ) ∂Q q) = (Q q).real Aᶜ
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
    linarith
  rw [act_add s u hf hb, act_eq_pathIntegral s hg, hconst]
  change |(∫ v : MarkedLaw.MarkPath, g (v s) ∂Q q) - ∫ v in A, g (v s) ∂Q q| ≤ _
  rw [← setIntegral_compl hA hi, ← Real.norm_eq_abs]
  simpa only [Measure.real, Measure.restrict_apply_univ] using
    (norm_integral_le_of_norm_le_const (μ := (Q q).restrict Aᶜ)
      (f := fun v : MarkedLaw.MarkPath => g (v s)) (C := M)
      (ae_of_all _ fun v => by simpa only [Real.norm_eq_abs] using act_bound u hf hb (v s)))

private theorem survival_tendsto (a : ℂ) (r R : ℝ) {q : Lab}
    (hq : q ∈ interior (U a r R)) {s : ℕ → ℝ≥0} (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => kill a r R (s n) 1 q) atTop (𝓝 1) := by
  let A n := avoid a r R (s n)
  let f (n : ℕ) := (A n).indicator (1 : MarkedLaw.MarkPath → ℝ)
  have hA n : MeasurableSet (A n) :=
    (MarkedIdentification.isClosed_markedAvoid a r R (s n)).measurableSet
  have ht := tendsto_integral_of_dominated_convergence (μ := Q q) (f := (1 : MarkedLaw.MarkPath → ℝ))
    (F := f) (fun _ => (1 : ℝ))
    (fun n => (measurable_const.indicator (hA n)).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun v => by
      by_cases hv : v ∈ A n <;> simp [f,hv])
    (by
      filter_upwards [MarkedLaw.Q_normal hW q] with v hv
      have hc : ∀ᶠ u in 𝓝 (0 : ℝ≥0), v u ∈ U a r R := by
        have he := (v.continuous.continuousAt (x := (0 : ℝ≥0))).tendsto
        change v 0 = q at hv
        rw [hv] at he
        exact he (mem_interior_iff_mem_nhds.mp hq)
      obtain ⟨d,hd,hdsub⟩ := Metric.mem_nhds_iff.mp hc
      apply tendsto_const_nhds.congr'
      have hsr : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 0) := NNReal.tendsto_coe.mpr hs
      filter_upwards [hsr.eventually_lt_const hd] with n hn
      have hmem : v ∈ A n := fun u hu => hdsub <| Metric.mem_ball.mpr (by
        rw [NNReal.dist_eq, NNReal.coe_zero,sub_zero,abs_of_nonneg u.coe_nonneg]
        exact lt_of_le_of_lt (NNReal.coe_le_coe.mpr hu) hn)
      exact (indicator_of_mem hmem _).symm)
  have he n : (∫ v, f n v ∂Q q) = kill a r R (s n) 1 q := integral_indicator (hA n)
  simpa only [he, Pi.one_def, integral_const, measure_univ, ENNReal.toReal_one,one_smul, Measure.real]
    using ht

private def lag (t : ℝ≥0) (n : ℕ) : ℝ≥0 := t / ((n : ℝ≥0) + 2)

private theorem lag_pos {t : ℝ≥0} (ht : 0 < t) (n : ℕ) : 0 < lag t n :=
  div_pos ht (by positivity)

private theorem lag_le (t : ℝ≥0) (n : ℕ) : lag t n ≤ t :=
  div_le_self bot_le ((by norm_num : (1 : ℝ≥0) ≤ 2).trans (le_add_of_nonneg_left bot_le))

private theorem lag_tendsto (t : ℝ≥0) : Tendsto (lag t) atTop (𝓝 0) := by
  apply NNReal.tendsto_coe.mp
  simpa only [lag, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat, NNReal.coe_zero]
    using (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).const_div_atTop (t : ℝ)

private theorem boundedKilledProxy (a : ℂ) {r R : ℝ} (hr : r < R) {s : ℝ≥0} (hs : 0 < s)
    {g : Lab → ℝ} (hg : Measurable g) {M : ℝ} (hb : ∀ q, |g q| ≤ M) :
    GinForm.ginForm.QuasiContinuous
      (KilledRows.row (K a r R)ᶜ s (g ∘ MarkedCharts.sheetInverse a hr)) :=
  let h := (hg.comp (MarkedCharts.measurable_sheetInverse a hr))
  (KilledRows.killedRow_isQRep (KilledRows.isClosed_isolationSheet a r R).isOpen_compl hs
    h (fun x => hb _) (MemLp.of_bound h.aestronglyMeasurable M (ae_of_all _ fun x =>
      by simpa only [Real.norm_eq_abs, Function.comp_apply] using hb (MarkedCharts.sheetInverse a hr x)))).2.1

private theorem open_cover {A : Set Lab} {ε : ℝ≥0∞} (h : markedForm.cap A < ε) :
    ∃ O : Set Lab, IsOpen O ∧ A ⊆ O ∧ markedForm.cap O < ε := by
  obtain ⟨O,hO⟩ := iInf_lt_iff.mp h
  exact ⟨O.val,O.property.1,O.property.2,
    (markedForm.cap_eq_capOpen O.property.1).trans_lt hO⟩

private theorem countable_deletion {ι : Type*} [Countable ι] (p : Set Lab → ι → Prop)
    (anti : ∀ {A B}, A ⊆ B → ∀ i, p A i → p B i)
    (small : ∀ i (ε : ℝ≥0∞), 0 < ε → ∃ O, IsOpen O ∧ markedForm.cap O < ε ∧ p O i)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ O, IsOpen O ∧ markedForm.cap O < ε ∧ ∀ i, p O i := by
  obtain ⟨δ,hδ,hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose T hT hcap hp using fun i => small i (δ i) (hδ i)
  refine ⟨⋃ i, T i, isOpen_iUnion hT, ?_, fun i => anti (subset_iUnion T i) i (hp i)⟩
  have h := measure_iUnion_le (μ := markedForm.capacityOuterMeasure
    TaggedFormCalculus.markedForm_isDirichlet) T
  exact h.trans_lt ((ENNReal.tsum_le_tsum fun i => (hcap i).le).trans_lt hsum)

private theorem qc_of_small_open {f : Lab → ℝ}
    (h : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ O : Set Lab, IsOpen O ∧ markedForm.cap O < ε ∧ ContinuousOn f Oᶜ) :
    markedForm.QuasiContinuous f := by
  let δ (n : ℕ) := ENNReal.ofReal (1 / ((n : ℝ) + 1))
  choose O ho hc hf using fun n => h (δ n) (ENNReal.ofReal_pos.mpr (by positivity))
  let T : ℕ → Set Lab := Nat.rec (O 0)ᶜ (fun n A => A ∪ (O (n+1))ᶜ)
  have hT (n : ℕ) : IsClosed (T n) ∧ ContinuousOn f (T n) ∧ (O n)ᶜ ⊆ T n := by
    induction n with
    | zero => exact ⟨(ho 0).isClosed_compl,hf 0,Subset.rfl⟩
    | succ n ih =>
      exact ⟨ih.1.union (ho (n+1)).isClosed_compl,
        ih.2.1.union_of_isClosed (hf (n+1)) ih.1 (ho (n+1)).isClosed_compl,subset_union_right⟩
  refine ⟨T,⟨monotone_nat_of_le_succ (fun _ => subset_union_left),
    fun n => (hT n).1,?_⟩,fun n => (hT n).2.1⟩
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ (fun _ => bot_le)
    (fun n => (markedForm.cap_mono (compl_subset_comm.mp (hT n).2.2)).trans (hc n).le)

private theorem chart_delete (c : MarkedIdentification.Sheet) {g₁ g₂ : Lab → ℝ}
    {s : ℝ≥0} (hs : 0 < s)
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) {M₁ M₂ : ℝ}
    (hb₁ : ∀ q, |g₁ q| ≤ M₁) (hb₂ : ∀ q, |g₂ q| ≤ M₂)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ O, IsOpen O ∧ markedForm.cap O < ε ∧ ∀ T : Set Lab, T ⊆ goodStarts → T ⊆ Oᶜ →
      ContinuousOn (kill c.center c.inner c.outer s g₁) (interior c.states ∩ T) ∧
      ContinuousOn (kill c.center c.inner c.outer s g₂) (interior c.states ∩ T) := by
  let a := c.center
  let r := c.inner
  let R := c.outer
  obtain ⟨L₁,hL₁,hc₁⟩ := boundedKilledProxy a c.inner_lt hs hg₁ hb₁
  obtain ⟨L₂,hL₂,hc₂⟩ := boundedKilledProxy a c.inner_lt hs hg₂ hb₂
  let D := ENNReal.ofReal ((‖(MarkedChartsFull.sheetCollar a r R c.inner_pos c.inner_lt).gate.Ltheta‖+1)^2)
  have hcap₀ := (GinForm.ginForm.capNest_inter GinForm.ginForm_isDirichlet hL₁ hL₂).2.2
  have hcap : Tendsto (fun n => D * GinForm.ginForm.cap (L₁ n ∩ L₂ n)ᶜ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := D) hcap₀
      (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨n,hn⟩ := (hcap.eventually_lt_const hε).exists
  let B := c.states ∩ MarkedCharts.kappa ⁻¹' (L₁ n ∩ L₂ n)ᶜ
  have hB : markedForm.cap B < ε :=
    (MarkedChartsFull.cap_on_labSheet a r R c.inner_pos c.inner_lt _).trans_lt hn
  obtain ⟨O,hO,hsub,hoc⟩ := open_cover hB
  refine ⟨O,hO,hoc,fun T hT hdis => ?_⟩
  have hmap : MapsTo MarkedCharts.kappa (interior c.states ∩ T) (L₁ n ∩ L₂ n) := by
    intro q hq
    by_contra hh
    exact hdis hq.2 (hsub ⟨interior_subset hq.1,hh⟩)
  have hk (q : Lab) (hq : q ∈ interior c.states ∩ T) (g : Lab → ℝ) (hg : Measurable g) :
      kill a r R s g q = (KilledRows.row (K a r R)ᶜ s
        (g ∘ MarkedCharts.sheetInverse a c.inner_lt) ∘ MarkedCharts.kappa) q :=
    MarkedIdentification.markedKilledRow_eq a c.inner_lt s hg (interior_subset hq.1) (hT hq.2)
  exact ⟨((hc₁ n).mono inter_subset_left |>.comp MarkedCharts.continuous_kappa.continuousOn hmap).congr
     (fun q hq => hk q hq g₁ hg₁),
    ((hc₂ n).mono inter_subset_right |>.comp MarkedCharts.continuous_kappa.continuousOn hmap).congr
     (fun q hq => hk q hq g₂ hg₂)⟩

private theorem sheet_cover : ∃ c : ℕ → MarkedIdentification.Sheet,
    goodStarts ⊆ ⋃ n, interior (c n).states := by
  have : Nonempty MarkedIdentification.Sheet :=
    ⟨⟨0,1,2,by norm_num,by norm_num⟩⟩
  apply (HereditarilyLindelofSpace.isLindelof goodStarts).indexed_countable_subcover
    (fun c : MarkedIdentification.Sheet => interior c.states) (fun _ => isOpen_interior)
  intro q hq
  have hs := (MarkedCounted.Sgin_spec.1 hq).1
  have hle : (MarkedLaw.kappa q).toMeasure {q.1} ≤ 1 := by
    rw [← Campbell.mult_cast]
    exact_mod_cast (hs q.1)
  rw [MarkedLaw.kappa_toMeasure, Measure.add_apply, Measure.dirac_apply_of_mem (by simp)] at hle
  have hzero : q.2.toMeasure {q.1} = 0 := by
    apply le_antisymm _ bot_le
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp
      (show _ ≤ (0 : ℝ≥0∞) + 1 by simpa only [zero_add] using hle)
  obtain ⟨R,hR,hball⟩ := Ginibre.ConfSpace.exists_outer q.2 q.1 0
  rw [Metric.closedBall_zero,hzero] at hball
  have hmem : q ∈ U q.1 (R/2) R := by
    refine ⟨Metric.mem_closedBall_self (by positivity),le_antisymm ?_ bot_le⟩
    exact (measure_mono Metric.ball_subset_closedBall).trans hball
  let l := MarkedChartsFull.sheetCollar q.1 (R/2) R (half_pos hR) (by linarith)
  refine mem_iUnion.mpr ⟨⟨q.1,l.inner,l.outer,(half_pos hR).trans l.r_inner,l.inner_outer⟩,
    mem_interior_iff_mem_nhds.mpr ?_⟩
  have hc := TaggedCutoff.continuous_of_mem_LabTensor l.gate.tensor
  apply Filter.mem_of_superset
    ((isOpen_ne.preimage hc).mem_nhds (show l.gate.θ q ≠ 0 by
      rw [show l.gate.θ q = 1 from l.one hmem]; exact one_ne_zero))
  intro p hp
  by_contra hn
  exact hp (l.support p hn)

private theorem row_continuousOn_chart (c : MarkedIdentification.Sheet)
    {t : ℝ≥0} {f : Lab → ℝ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ q, |f q| ≤ M) (T : Set Lab)
    (hcont : ∀ n : ℕ,
      ContinuousOn (kill c.center c.inner c.outer (lag t n)
        (ClosedForm.act (pt Q (t - lag t n)) f)) (interior c.states ∩ T) ∧
      ContinuousOn (kill c.center c.inner c.outer (lag t n) 1) (interior c.states ∩ T)) :
    ContinuousOn (ClosedForm.act (pt Q t) f) (interior c.states ∩ T) := by
  let g (n : ℕ) := kill c.center c.inner c.outer (lag t n)
    (ClosedForm.act (pt Q (t - lag t n)) f)
  let e (n : ℕ) (q : Lab) := M * (1 - kill c.center c.inner c.outer (lag t n) 1 q)
  let F := ClosedForm.act (pt Q t) f
  have herr (n : ℕ) (q : Lab) : |F q - g n q| ≤ e n q := by
    have hh := row_chart_error c.center c.inner c.outer (lag t n) (t - lag t n) hf hb q
    rwa [add_tsub_cancel_of_le (lag_le t n)] at hh
  intro q hq
  have hlim : Tendsto (fun n => e n q) atTop (𝓝 0) := by
    have h := survival_tendsto c.center c.inner c.outer hq.1 (lag_tendsto t)
    simpa only [e,sub_self,mul_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h).const_mul M
  apply Metric.continuousWithinAt_iff'.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (hlim.eventually_lt_const (show 0 < ε/4 by positivity)).exists
  have hge : ContinuousWithinAt (e n) (interior c.states ∩ T) q := by
    exact (continuousWithinAt_const.sub ((hcont n).2 q hq)).const_mul M
  have he : ∀ᶠ p in 𝓝[interior c.states ∩ T] q, e n p < ε/4 :=
    hge.tendsto.eventually_lt_const hn
  have hg : ∀ᶠ p in 𝓝[interior c.states ∩ T] q, dist (g n p) (g n q) < ε/4 :=
    Metric.continuousWithinAt_iff'.mp ((hcont n).1 q hq) _ (by positivity)
  filter_upwards [he,hg] with p hp heq
  rw [Real.dist_eq] at heq ⊢
  have htri := abs_add_le (F p - g n p) ((g n p - g n q) - (F q - g n q))
  have hmid := abs_sub (g n p - g n q) (F q - g n q)
  have hsplit : F p - F q = (F p - g n p) + ((g n p - g n q) - (F q - g n q)) := by ring
  rw [hsplit]
  linarith [herr n p,herr n q]

private theorem bounded_row_qc {t : ℝ≥0} (ht : 0 < t) {f : Lab → ℝ}
    (hf : Measurable f) {M : ℝ} (hb : ∀ q, |f q| ≤ M) :
    markedForm.QuasiContinuous (ClosedForm.act (pt Q t) f) := by
  apply qc_of_small_open
  intro ε hε
  obtain ⟨c,hcover⟩ := sheet_cover
  let p (O : Set Lab) (ij : ℕ × ℕ) :=
    ∀ T : Set Lab, T ⊆ goodStarts → T ⊆ Oᶜ →
      ContinuousOn (kill (c ij.1).center (c ij.1).inner (c ij.1).outer (lag t ij.2)
        (ClosedForm.act (pt Q (t - lag t ij.2)) f)) (interior (c ij.1).states ∩ T) ∧
      ContinuousOn (kill (c ij.1).center (c ij.1).inner (c ij.1).outer (lag t ij.2) 1)
        (interior (c ij.1).states ∩ T)
  have hhalf : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨O,hO,hOc,hOp⟩ := countable_deletion p
    (fun h i hA T hT hTC => hA T hT (hTC.trans (compl_subset_compl.mpr h)))
    (fun ij δ hδ => chart_delete (c ij.1) (lag_pos ht ij.2)
      (ClosedForm.measurable_act _ hf) (M₂ := 1) measurable_const (act_bound _ hf hb)
      (fun q => by change |(1 : ℝ)| ≤ 1; simp) δ hδ) (ε / 2) hhalf
  have hpol : markedForm.cap goodStartsᶜ < ε/2 := good_Qgin.2.1.trans_lt hhalf
  obtain ⟨B,hB,hsub,hBc⟩ := open_cover hpol
  let T := (O ∪ B)ᶜ
  have hT : T ⊆ goodStarts := fun q hq => not_not.mp (fun hn => hq (Or.inr (hsub hn)))
  have hOT : T ⊆ Oᶜ := fun _ hq h => hq (Or.inl h)
  refine ⟨O ∪ B,hO.union hB,?_,?_⟩
  · apply (markedForm.cap_union_le TaggedFormCalculus.markedForm_isDirichlet _ _).trans_lt
    have hsum : markedForm.cap O + markedForm.cap B < ε/2 + ε/2 :=
      ENNReal.add_lt_add hOc hBc
    simpa only [ENNReal.add_halves] using hsum
  · intro q hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover (hT hq))
    have hc := row_continuousOn_chart (t := t) (c i) hf hb T (fun n => hOp (i,n) T hT hOT)
      q ⟨hi,hq⟩
    rw [inter_comm] at hc
    exact (continuousWithinAt_inter (isOpen_interior.mem_nhds hi)).mp hc

/-- The actual bounded Borel test integrals of the pinned rows are
quasi-continuous representatives of the pinned marked semigroup. -/
theorem Qgin_representsQC (t : ℝ≥0) (ht : 0 < t) :
    markedForm.RepresentsQC (markedForm.semigroup t) (pt Q t) := by
  intro f hf hB hm
  obtain ⟨M,hM⟩ := hB
  refine ⟨ClosedForm.measurable_act _ hf,bounded_row_qc ht hf hM,?_⟩
  rw [← MarkedIdentification.ginInf_marked_semigroup_eq]
  have h := MemLp.coeFn_toLp hm
  have hr : ∀ᵐ q ∂Γ, ∀ᵐ y ∂pt Q t q, (hm.toLp f) y = f y := by
    apply Measure.ae_ae_of_ae_bind (pt Q t).aemeasurable
    change ∀ᵐ y ∂Γ.bind (MarkedSemigroup.transition t), (hm.toLp f) y = f y
    rwa [MarkedSemigroup.stationary]
  filter_upwards [MarkedSemigroup.QL2_apply t (hm.toLp f),hr] with q hq hq'
  exact hq.trans (integral_congr_ae hq')

/-- Finiteness quasi-everywhere and quasi-continuity of the actual row action
on nonnegative, possibly unbounded, square-integrable tests. -/
theorem Qgin_posRows : UnmarkedDiffusion.posRows markedForm Q := by
  intro t ht f hf hf₀ h
  let _ : IsMarkovKernel (pt Q t) := Kernel.IsMarkovKernel.map MarkedCounted.Qgin
    (show Measurable (ev (X := Lab) t) from ContinuousMap.measurable_eval t)
  let a (n : ℕ) (x : Lab) := min (f x) n
  have ha n : Measurable (a n) := hf.min measurable_const
  have hpos n x : 0 ≤ a n x := le_min (hf₀ x) n.cast_nonneg
  have hb n x : |a n x| ≤ (n : ℝ) := by
    rw [abs_of_nonneg (hpos n x)]
    exact min_le_right _ _
  have hp n : MemLp (a n) 2 Γ :=
    h.mono (ha n).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (hpos n x),Real.norm_of_nonneg (hf₀ x)]
      exact min_le_left _ _)
  have hpt x : Tendsto (fun n => a n x) atTop (𝓝 (f x)) := by
    apply tendsto_const_nhds.congr'
    obtain ⟨k,hk⟩ := exists_nat_ge (f x)
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (min_eq_left (hk.trans (Nat.cast_le.mpr hn))).symm
  have hLp : Tendsto (fun n => (hp n).toLp (a n)) atTop (𝓝 (h.toLp f)) :=
    Ginibre.Static.tendsto_toLp_of_dominated hp h h
      (fun n => .of_forall fun x => by
        rw [Real.norm_eq_abs,Real.norm_of_nonneg (hf₀ x),
          abs_of_nonpos (sub_nonpos.mpr (min_le_left _ _))]
        linarith [hpos n x]) (.of_forall hpt)
  obtain ⟨L,hL,_⟩ := markedForm.semigroup_smoothing t ht
  have hK := Qgin_representsQC t ht
  rw [← hL] at hK ⊢
  have hr n := hK (a n) (ha n) ⟨n,hb n⟩ (hp n)
  have hd : Dense {u : FormSpace | ∃ g : C(Lab, ℝ), markedForm.incl u =ᵐ[Γ] g} := by
    apply TaggedForm.denseRange_coreEmbed.mono
    rintro _ ⟨g,rfl⟩
    refine ⟨⟨g.1,TaggedQR.continuous_of_mem_LabTensor g.2.1⟩,?_⟩
    rw [TaggedForm.markedForm_incl_coreEmbed]
    exact MemLp.coeFn_toLp g.2.2.1
  let hD := TaggedFormCalculus.markedForm_isDirichlet
  obtain ⟨g,hg⟩ := markedForm.exists_qrep hD hd (L (h.toLp f))
  obtain ⟨j,hj,hbad⟩ := markedForm.exists_qe_tendsto_subseq hD ((L.continuous.tendsto _).comp hLp)
    (fun n => (hr n).2.1) hg.2.1 (fun n => (hr n).2.2) hg.2.2
  let I (q : Lab) := ∫⁻ y, ENNReal.ofReal (f y) ∂pt Q t q
  have hrow q : Tendsto (fun n => ENNReal.ofReal (ClosedForm.act (pt Q t) (a n) q)) atTop (𝓝 (I q)) := by
    have he n : ENNReal.ofReal (ClosedForm.act (pt Q t) (a n) q) =
        ∫⁻ y, ENNReal.ofReal (a n y) ∂pt Q t q :=
      ofReal_integral_eq_lintegral_ofReal
        (Integrable.of_bound (ha n).aestronglyMeasurable n
          (.of_forall fun y => by simpa only [Real.norm_eq_abs] using hb n y)) (.of_forall (hpos n))
    simp_rw [he]
    exact lintegral_tendsto_of_tendsto_of_monotone (fun n => (ha n).ennreal_ofReal.aemeasurable)
      (.of_forall fun x i k hik => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hik)))
      (.of_forall fun y => ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hpt y))
  let A := {q | ¬ Tendsto (fun n => ClosedForm.act (pt Q t) (a (j n)) q) atTop (𝓝 (g q))}
  have hid {q} (hq : q ∉ A) : I q = ENNReal.ofReal (g q) :=
    tendsto_nhds_unique ((hrow q).comp hj.tendsto_atTop)
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (not_not.mp hq))
  refine ⟨le_antisymm ((markedForm.cap_mono (show {q | I q = ⊤} ⊆ A from ?_)).trans hbad.le) bot_le,
    ClosedForm.IsQRep.congr_of_cap_eq_zero markedForm hD hbad hg ?_ ?_⟩
  · intro q htop
    by_contra hq
    exact ENNReal.ofReal_ne_top ((hid hq).symm.trans htop)
  · exact (hf.ennreal_ofReal.lintegral_kernel).ennreal_toReal
  · intro q hq
    change g q = (I q).toReal
    have hgpos : 0 ≤ g q := ge_of_tendsto' (not_not.mp hq)
      (fun n => integral_nonneg (hpos (j n)))
    rw [hid hq,ENNReal.toReal_ofReal hgpos]

/-- The carried laboratory law is a competitor of the pinned dC1 closure. -/
theorem ginInf_marked_competitor : competitor TaggedForm.markedForm MarkedCounted.Qgin :=
  ⟨inferInstance,goodStarts,good_Qgin,Qgin_representsQC,
    fun q _ t _ hA _ hB => Qgin_markov q t hA hB⟩

/-- The realized marked process clauses of the frozen dC3 contract. -/
def MarkedRealization (L : Kernel Lab MarkedLaw.MarkPath) : Prop :=
  IsMarkovKernel L ∧
  (∀ q, ∀ᵐ v ∂(L q), ev 0 v = q) ∧
  GinConfFiltration.CanonicalHunt L ∧
  (∀ t : ℝ≥0, 0 < t → markedForm.RepresentsQC (markedForm.semigroup t) (pt L t)) ∧
  UnmarkedDiffusion.posRows markedForm L

/-- The clauses involving one particular pair of unmarked starts and marked law. -/
def MarkedWitness (tagMap : Lab → Path Conf → MarkedLaw.MarkPath)
    (Y : Set Conf) (L : Kernel Lab MarkedLaw.MarkPath) : Prop :=
  Y ⊆ AtomBranches.Ssi ∧ good GinForm.ginForm P Y ∧
  markedForm.cap (MarkedLaw.kappa ⁻¹' Y)ᶜ = 0 ∧
  MarkedRealization L ∧
  (∀ q ∈ MarkedLaw.kappa ⁻¹' Y, ∀ᵐ w ∂(P (MarkedLaw.kappa q)), MarkedLaw.TaggedPath q w (tagMap q w)) ∧
  (∀ q ∈ MarkedLaw.kappa ⁻¹' Y, ∀ᵐ v ∂(L q), ∀ t, ev t v ∈ MarkedLaw.kappa ⁻¹' Y) ∧
  (∀ q ∈ MarkedLaw.kappa ⁻¹' Y, L q = (P (MarkedLaw.kappa q)).map (tagMap q)) ∧
  (∀ᵐ ξ ∂(UnmarkedCore.mu : Measure Conf), ξ ∈ Y ∧
    ∀ x : ℂ, 1 ≤ ξ.toMeasure {x} →
      L (MarkedLaw.atomLab ξ x) = (P ξ).map (tagMap (MarkedLaw.atomLab ξ x)))

/-- The original frozen contract, before adjoining the R1 uniqueness clause. -/
def FrozenMarkedIdentity (tagMap : Lab → Path Conf → MarkedLaw.MarkPath) : Prop :=
  Measurable (fun qw : Lab × Path Conf => tagMap qw.1 qw.2) ∧
  ∃ (Y : Set Conf) (L : Kernel Lab MarkedLaw.MarkPath), MarkedWitness tagMap Y L

/-- The frozen dC3 assertion with the reviewed R1 clause on that same marked law.
`MarkedUnique` includes the competitor property and equality of rows on a
common co-polar invariant set for each competing diffusion. -/
def Identity (tagMap : Lab → Path Conf → MarkedLaw.MarkPath) : Prop :=
  Measurable (fun qw : Lab × Path Conf => tagMap qw.1 qw.2) ∧
  ∃ (Y : Set Conf) (L : Kernel Lab MarkedLaw.MarkPath),
    MarkedWitness tagMap Y L ∧ MarkedUniqueness.MarkedUnique L

theorem Qgin_realization : MarkedRealization Q :=
  ⟨inferInstance,MarkedLaw.Q_normal hW,MarkedCounted.canonicalHunt_Qgin,
    Qgin_representsQC,Qgin_posRows⟩

/-- The original and R1 clauses on the named starts and law used downstream. -/
theorem ginInf_marked_identity_with_witness :
    MarkedWitness MarkedLaw.tagMap MarkedCounted.Sgin MarkedCounted.Qgin ∧
      MarkedUniqueness.MarkedUnique MarkedCounted.Qgin :=
  ⟨⟨MarkedCounted.Sgin_spec.1,MarkedCounted.Sgin_spec.2,MarkedChartsFull.cap_marked_Sgin_compl,
      Qgin_realization,
      fun _ hq => MarkedLaw.ae_taggedPath hW hq, fun _ hq => MarkedLaw.Q_stays hW hq,
      fun _ hq => MarkedCounted.Qgin_apply hq, MarkedCounted.ae_counted⟩,
    MarkedUniqueness.markedUnique ginInf_marked_competitor⟩

/-- [Tagged] Theorem 2.4 for one mark, via the substitute killed-form and
logarithmic-cutoff route (coordinator ruling R7). The counted clause follows
from the all-fibre identity. Lemma 7.3 and (5.5)–(5.6) are not used. -/
theorem ginInf_marked_identity : Identity MarkedLaw.tagMap :=
  ⟨MarkedLaw.measurable_tagMap,MarkedCounted.Sgin,MarkedCounted.Qgin,
    ginInf_marked_identity_with_witness⟩

theorem ginInf_marked_identity_frozen : FrozenMarkedIdentity MarkedLaw.tagMap :=
  ⟨MarkedLaw.measurable_tagMap,MarkedCounted.Sgin,MarkedCounted.Qgin,
    ginInf_marked_identity_with_witness.1⟩

/-- Forgetting the carried mark recovers the same unmarked row on the fibre. -/
theorem Qgin_reverse {q : Lab} (hq : q ∈ goodStarts) :
    (Q q).map MarkedLaw.forget = P (MarkedLaw.kappa q) :=
  MarkedLaw.Q_reverse hW hq

end

end Ginibre.Dyn.MarkedIdentity
