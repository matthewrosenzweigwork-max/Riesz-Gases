import Ginibre.Fluct.T3ContinuousDDS
import Ginibre.Fluct.MartingaleArray

/-! Event tests for the strict inverse of the rooted physical clock. -/

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace
open Ginibre.Dirichlet.FiltrationTransportGeneric (ambient)
open Ginibre.Dyn.JointCovariance (JointPath)
open Ginibre.Fluct (root rootCompleted pairPast IntervalSup)

namespace Ginibre.Fluct.T3

private theorem rightPast_congr (r : ℝ≥0) {V W : Set JointPath}
    (hm : MeasurableSet[rightPast r] V) (he : V =ᵐ[rootCompleted] W) :
    MeasurableSet[rightPast r] W :=
  MeasurableSpace.measurableSet_iInf.mpr fun j =>
    EventuallyMeasurableSet.congr
      (MeasurableSpace.measurableSet_iInf.mp hm j) (show W =ᵐ[root] V from he.symm)

private theorem tau_mono_ae {e : ℂ} {c : ClockData} (hc : FormClock e c) :
    ∀ᵐ w ∂rootCompleted, Monotone (fun v => tau e c v w) := by
  filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from clock_inverse_identities_ae hc]
    with w hw s t hst
  exact (hw.2 (tau e c s w) t).2 ((hw.1 s).trans_le (by exact_mod_cast hst))

/-- The actual stopped right histories form the clock-time filtration.
Monotonicity of the inverse is needed only almost surely because each past is complete. -/
def inverseClockFiltration {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) : Filtration ℝ≥0 (ambient root) where
  seq v := (isStoppingTime_coe_rightFiltration (tau_isStop hc hb v)).measurableSpace
  mono' s t hst U hU := by
    refine ⟨hU.1, fun r => ?_⟩
    have hUr := hU.2 r
    rw [rightFiltration_apply] at hUr ⊢
    apply rightPast_congr r (hUr.inter (tau_isStop hc hb t r))
    filter_upwards [tau_mono_ae hc] with w hw
    simp only [mem_inter_iff, mem_ofPred_eq, WithTop.coe_le_coe]
    exact propext ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (hw hst).trans h.2⟩, h.2⟩⟩
  le' v := (isStoppingTime_coe_rightFiltration (tau_isStop hc hb v)).measurableSpace_le

theorem inverseClockFiltration_event {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) (v : ℝ≥0) (U : Set JointPath) :
    MeasurableSet[inverseClockFiltration hc hb v] U ↔
      StoppedEvent rightPast (tau e c v) U := by
  let hs := isStoppingTime_coe_rightFiltration (tau_isStop hc hb v)
  change MeasurableSet[hs.measurableSpace] U ↔ _
  rw [hs.measurableSet]
  constructor
  · intro h
    exact ⟨iSup_le rightFiltration.le _ h.1, fun r => by
      rw [← rightFiltration_apply]
      simpa only [WithTop.coe_le_coe] using h.2 r⟩
  · intro h
    have he : U = ⋃ n : ℕ, U ∩ {w | tau e c v w ≤ (n : ℝ≥0)} := by
      ext w
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro hw
        obtain ⟨n, hn⟩ := exists_nat_ge (tau e c v w)
        exact ⟨n, hw, hn⟩
      · exact fun ⟨_, hw, _⟩ => hw
    refine ⟨?_, fun r => by
      rw [rightFiltration_apply]
      simpa only [WithTop.coe_le_coe] using h.2 r⟩
    rw [he]
    exact MeasurableSet.iUnion fun n =>
      le_iSup rightFiltration (n : ℝ≥0) _ (by rw [rightFiltration_apply]; exact h.2 n)

private theorem stop_const_dds (r : ℝ≥0) : IsStop rightPast (fun _ => r) :=
  fun _ => MeasurableSet.const _

private theorem stop_min_dds {σ τ : JointPath → ℝ≥0} (hσ : IsStop rightPast σ)
    (hτ : IsStop rightPast τ) : IsStop rightPast (fun w => min (σ w) (τ w)) := by
  intro r
  simpa only [min_le_iff, ← ofPred_or] using (hσ r).union (hτ r)

private theorem stop_max_dds {σ τ : JointPath → ℝ≥0} (hσ : IsStop rightPast σ)
    (hτ : IsStop rightPast τ) : IsStop rightPast (fun w => max (σ w) (τ w)) := by
  intro r
  simpa only [max_le_iff, ← ofPred_and] using (hσ r).inter (hτ r)

private theorem stop_paste_dds {σ τ : JointPath → ℝ≥0} {U : Set JointPath}
    (hσ : IsStop rightPast σ) (hτ : IsStop rightPast τ) (hle : σ ≤ τ)
    [DecidablePred (· ∈ U)] (hU : StoppedEvent rightPast σ U) : IsStop rightPast (U.piecewise τ σ) := by
  intro r
  have he : {w | U.piecewise τ σ w ≤ r} =
      ((U ∩ {w | σ w ≤ r}) ∩ {w | τ w ≤ r}) ∪
        ({w | σ w ≤ r} \ (U ∩ {w | σ w ≤ r})) := by
    ext w
    by_cases hw : w ∈ U
    · simp only [piecewise_eq_of_mem _ _ _ hw, mem_ofPred_eq, mem_union, mem_inter_iff,
        Set.mem_sdiff, hw, true_and, and_not_self, or_false]
      exact ⟨fun h => ⟨(hle w).trans h, h⟩, And.right⟩
    · simp [hw]
  rw [he]
  exact ((hU.2 r).inter (hτ r)).union ((hσ r).diff (hU.2 r))

private theorem memL_two_stopped {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) {σ : JointPath → ℝ≥0} (hσ : IsStop rightPast σ)
    (hAi : Integrable (fun w => A e c (σ w) w) rootCompleted) :
    MemLp (fun w => M c (σ w) w) 2 rootCompleted := by
  have hs := (clock_stops_isometry hc hb (stop_const_dds 0) hσ
    (fun _ => bot_le) hAi).1
  refine hs.ae_eq ?_
  filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from hc.2.2.2.2.2.1.2.2]
    with w hw
  rw [hw.1, sub_zero]

private theorem forget_clock_completion :
    @MeasurePreserving JointPath JointPath (ambient root) ContinuousMap.measurableSpace
      id rootCompleted root := by
  have hid : @Measurable JointPath JointPath (ambient root) ContinuousMap.measurableSpace id :=
    measurable_id.mono le_eventuallyMeasurableSpace le_rfl
  refine @MeasurePreserving.mk JointPath JointPath (ambient root)
    ContinuousMap.measurableSpace id rootCompleted root hid ?_
  ext A hA
  exact @Measure.map_apply _ _ (ambient root) ContinuousMap.measurableSpace rootCompleted id hid A hA

private theorem mean_stopped {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) {σ : JointPath → ℝ≥0} (hσ : IsStop rightPast σ)
    (hAi : Integrable (fun w => A e c (σ w) w) rootCompleted) :
    (∫ w, M c (σ w) w ∂rootCompleted) = 0 := by
  let : MeasurableSpace JointPath := ambient root
  let σn (n : ℕ) (w : JointPath) := min (σ w) (n : ℝ≥0)
  have hsn (n : ℕ) : IsStop rightPast (σn n) := stop_min_dds hσ (stop_const_dds n)
  have hevent (w : JointPath) : ∀ᶠ n : ℕ in atTop, σn n w = σ w :=
    ((tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually_ge_atTop (σ w)).mono
      (fun _ h => min_eq_left h)
  have hclock := (show ∀ᵐ w ∂rootCompleted, _ from hc.2.2.2.2.2.2.2.1)
  have hsq : Tendsto (fun n => ∫ w, (M c (σ w) w - M c (σn n w) w)^2 ∂rootCompleted)
      atTop (𝓝 0) := by
    have hiso n := clock_stops_isometry hc hb (hsn n) hσ (fun w => min_le_left _ _) hAi
    simp_rw [fun n => (hiso n).2]
    rw [← integral_zero (α := JointPath) (μ := rootCompleted) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hAi ?_ ?_
    · have hσnMe : Measurable (σn n) := by
        apply measurable_of_Iic
        intro r
        exact rightFiltration.le r _ (by rw [rightFiltration_apply]; exact hsn n r)
      have hcm : Measurable (fun w => c.clockPath w (σn n w)) :=
        (by fun_prop : Continuous (fun p : ScalarPath × ℝ≥0 => p.1 p.2)).measurable.comp
          ((hc.2.2.2.2.1.mono le_eventuallyMeasurableSpace le_rfl).prodMk hσnMe)
      apply hAi.aestronglyMeasurable.sub
      exact hcm.aestronglyMeasurable.congr
        ((show ∀ᵐ w ∂rootCompleted, _ from hc.2.2.2.2.2.2.1).mono
          fun w hw => ((hw (σn n w)).2.1).symm)
    · intro n
      filter_upwards [hclock] with w hw
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (hw.1 (min_le_left _ _)))]
      apply sub_le_self
      rw [← hw.2.1]
      exact hw.1 bot_le
    · exact .of_forall fun w => tendsto_const_nhds.congr' ((hevent w).mono
        fun n hn => by simp only [hn, sub_self])
  have hz (n : ℕ) : (∫ w, M c (σn n w) w ∂rootCompleted) = 0 := by
    let T : ℝ≥0 := n
    have hmax := (RelativeDynkin.continuous_martingale_maximal hc.2.2.2.2.2.1
      hc.2.2.2.1 (.of_forall fun _ _ => rfl) (T+1)).1
    have hm := hmax.comp_measurePreserving forget_clock_completion
    have hNull (r : ℝ≥0) (U : Set JointPath) (hU : rootCompleted U = 0) :
        MeasurableSet[rightFiltration r] U := by
      rw [rightFiltration_apply]
      exact rightPast_null r hU
    have h := Ginibre.Dirichlet.GeneratorMartingale.bounded_optional_sampling
      (formClock_right_martingales hc hb).1 hNull
      (.of_forall fun w => (c.martPath w).continuous) T (hm.integrable (by norm_num))
      (.of_forall fun w r hr => by
        rw [Real.norm_eq_abs]
        exact le_csSup
          ((isCompact_Icc.image ((c.martPath w).continuous.abs)).bddAbove)
          (mem_image_of_mem _ ⟨bot_le, hr⟩))
      (isStoppingTime_coe_rightFiltration (stop_const_dds 0))
      (isStoppingTime_coe_rightFiltration (hsn n))
      (fun _ => WithTop.coe_le_coe.mpr bot_le)
      (fun _ => WithTop.coe_le_coe.mpr (min_le_right _ _))
    have hh := integral_congr_ae h.2.2
    rw [integral_condExp (IsStoppingTime.measurableSpace_le _)] at hh
    change (∫ w, M c 0 w ∂rootCompleted) =
      ∫ w, M c (σn n w) w ∂rootCompleted at hh
    exact hh.symm.trans (integral_eq_zero_of_ae
      ((show ∀ᵐ w ∂rootCompleted, _ from hc.2.2.2.2.2.1.2.2).mono fun _ hw => hw.1))
  have hInt (n : ℕ) : Integrable (fun w => M c (σn n w) w) rootCompleted := by
    have hDiff := (bounded_clock_stops_isometry hc hb n (stop_const_dds 0) (hsn n)
      (fun _ => bot_le) (fun _ => min_le_right _ _)).1.integrable (by norm_num)
    exact hDiff.congr ((show ∀ᵐ w ∂rootCompleted, _ from hc.2.2.2.2.2.1.2.2).mono
      fun w hw => by simp only [hw.1, sub_zero])
  have hi := (memL_two_stopped hc hb hσ hAi).integrable (by norm_num)
  have hbound (n : ℕ) : |∫ w, M c (σ w) w ∂rootCompleted| ≤
      Real.sqrt (∫ w, (M c (σ w) w - M c (σn n w) w)^2 ∂rootCompleted) := by
    have hn := (clock_stops_isometry hc hb (hsn n) hσ (fun _ => min_le_left _ _) hAi).1
    let z := hn.toLp _
    have he : z =ᵐ[rootCompleted] _ := hn.coeFn_toLp
    have hsqeq : ‖z‖ ^ 2 = ∫ w, (M c (σ w) w - M c (σn n w) w)^2 ∂rootCompleted := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (he.mono fun _ hw => by simp only [Real.inner_apply, hw, pow_two])
    rw [← hsqeq, Real.sqrt_sq (norm_nonneg _)]
    have hnorm : |∫ w, z w ∂rootCompleted| ≤ ‖z‖ := by
      let oneLp : Lp ℝ 2 rootCompleted := MemLp.toLp (fun _ : JointPath => (1 : ℝ))
        (memLp_const (μ := rootCompleted) 1)
      have h1 : oneLp =ᵐ[rootCompleted] (fun _ => (1 : ℝ)) := MemLp.coeFn_toLp _
      have hone : ‖oneLp‖ = 1 := by
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        calc
          _ = ∫ _ : JointPath, (1 : ℝ) ∂rootCompleted :=
            integral_congr_ae (h1.mono fun w hw => by simp only [Real.inner_apply, hw, mul_one])
          _ = 1 ^ 2 := by simp
      have hp : inner ℝ oneLp z = ∫ w, z w ∂rootCompleted := by
        rw [L2.inner_def]
        exact integral_congr_ae (h1.mono fun _ hw => by
          simp only [Real.inner_apply, hw, one_mul])
      rw [← hp]
      simpa only [hone, one_mul] using abs_real_inner_le_norm oneLp z
    have hzint : (∫ w, z w ∂rootCompleted) =
        (∫ w, M c (σ w) w ∂rootCompleted) := by
      calc
        _ = ∫ w, M c (σ w) w - M c (σn n w) w ∂rootCompleted := integral_congr_ae he
        _ = _ := by rw [integral_sub hi (hInt n), hz n, sub_zero]
    simpa only [hzint] using hnorm
  have hlim := (Real.continuous_sqrt.tendsto _).comp hsq
  have hzero : |∫ w, M c (σ w) w ∂rootCompleted| ≤ 0 :=
    ge_of_tendsto (by simpa only [Real.sqrt_zero, Function.comp_def] using hlim) (.of_forall hbound)
  exact abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))

/-- The inverse-time path is square-integrable and has deterministic first
and second conditional increment moments, tested on the actual stopped right past. -/
theorem inverseClock_event_moments {e : ℂ} {c : ClockData} {B : JointPath → ScalarPath}
    (hc : FormClock e c) (hb : ContinuousBrackets e c) (hB : DDSPath e c B) :
    (∀ v : ℝ≥0, MemLp (fun w => B w v) 2 rootCompleted) ∧
    ∀ s t : ℝ≥0, s ≤ t → ∀ U : Set JointPath,
      StoppedEvent rightPast (tau e c s) U →
      (∫ w in U, (B w t - B w s) ∂rootCompleted) = 0 ∧
      (∫ w in U, (B w t - B w s)^2 ∂rootCompleted) =
        rootCompleted.real U * (↑t - ↑s) := by
  classical
  let : MeasurableSpace JointPath := ambient root
  have hpath := (show ∀ᵐ w ∂rootCompleted, _ from hB.2.2.1)
  have hAi (v : ℝ≥0) : Integrable (fun w => A e c (tau e c v w) w) rootCompleted :=
    (integrable_const (v : ℝ)).congr (hpath.mono fun _ hw => (hw.2.1 v).1.symm)
  refine ⟨fun v => (memL_two_stopped hc hb (hB.2.1 v) (hAi v)).ae_eq
    (hpath.mono fun _ hw => (hw.2.1 v).2.symm), ?_⟩
  intro s t hst U hU
  let σ := tau e c s
  let τ := U.piecewise (fun w => max (σ w) (tau e c t w)) σ
  have hs : IsStop rightPast σ := hB.2.1 s
  have hτ : IsStop rightPast τ :=
    stop_paste_dds hs (stop_max_dds hs (hB.2.1 t)) (fun w => le_max_left _ _) hU
  have hsτ : σ ≤ τ := by
    intro w
    by_cases hw : w ∈ U <;> simp [τ, hw]
  have hAeq : (fun w => A e c (τ w) w) =ᵐ[rootCompleted]
      U.piecewise (fun _ => (t : ℝ)) (fun _ => (s : ℝ)) := by
    filter_upwards [hpath, tau_mono_ae hc] with w hw hm
    by_cases h : w ∈ U
    · simpa [τ, σ, h, max_eq_right (hm hst)] using (hw.2.1 t).1
    · simpa [τ, σ, h] using (hw.2.1 s).1
  have hτi := (Integrable.piecewise hU.1 (integrable_const (t : ℝ)) (integrable_const (s : ℝ))).congr hAeq.symm
  have hM : (fun w => M c (τ w) w - M c (σ w) w) =ᵐ[rootCompleted]
      U.indicator (fun w => B w t - B w s) := by
    filter_upwards [hpath, tau_mono_ae hc] with w hw hm
    by_cases h : w ∈ U
    · simp [τ, σ, h, max_eq_right (hm hst), (hw.2.1 t).2, (hw.2.1 s).2]
    · simp [τ, h]
  have hA : (fun w => A e c (τ w) w - A e c (σ w) w) =ᵐ[rootCompleted]
      U.indicator (fun _ => ((t : ℝ) - (s : ℝ))) := by
    filter_upwards [hAeq, hpath] with w hw hp
    change A e c (τ w) w = _ at hw
    rw [hw, (hp.2.1 s).1]
    by_cases h : w ∈ U <;> simp [h]
  have hMean := (mean_stopped hc hb hτ hτi).trans (mean_stopped hc hb hs (hAi s)).symm
  have hIso := (clock_stops_isometry hc hb hs hτ hsτ hτi).2
  constructor
  · rw [← integral_indicator hU.1, ← integral_congr_ae hM,
      integral_sub ((memL_two_stopped hc hb hτ hτi).integrable (by norm_num))
        ((memL_two_stopped hc hb hs (hAi s)).integrable (by norm_num)), sub_eq_zero]
    exact hMean
  · have he : (fun w => (M c (τ w) w - M c (σ w) w)^2) =ᵐ[rootCompleted]
        U.indicator (fun w => (B w t - B w s)^2) := by
      filter_upwards [hM] with w hw
      change M c (τ w) w - M c (σ w) w = _ at hw
      rw [hw]
      by_cases hm : w ∈ U <;> simp [hm]
    rw [← integral_indicator hU.1, ← integral_congr_ae he, hIso, integral_congr_ae hA,
      integral_indicator hU.1, setIntegral_const, smul_eq_mul]

open private Ginibre.Fluct.RelativePathVersions.intervalPoint
  Ginibre.Fluct.RelativePathVersions.intervalGridMax
  Ginibre.Fluct.RelativePathVersions.intervalSup_eq_iSup
  Ginibre.Fluct.RelativePathVersions.gridMax_mono
  Ginibre.Fluct.RelativePathVersions.gridMax_le
  Ginibre.Fluct.RelativePathVersions.gridMax_nonneg
  Ginibre.Fluct.RelativePathVersions.finPeak_eq
  Ginibre.Fluct.RelativePathVersions.gridMax_measurable
  Ginibre.Fluct.RelativePathVersions.peak_memLp
  from Ginibre.Fluct.RelativePathVersions

private theorem inverseClock_sup_sq_integrable (F : Filtration ℝ≥0 (ambient root))
    {B : JointPath → ScalarPath} (hB : Measurable B)
    (hM : Martingale (fun t w => B w t) F rootCompleted)
    (hL : ∀ t : ℝ≥0, MemLp (fun w => B w t) 2 rootCompleted) (T : ℝ≥0) :
    Integrable (fun w => (IntervalSup B 0 T w)^2) rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  let K := 4 * ∫ w, (B w T)^2 ∂rootCompleted
  have hgrid (n : ℕ) :
      (∫⁻ w, ENNReal.ofReal ((Ginibre.Fluct.RelativePathVersions.intervalGridMax B 0 T n w)^2) ∂rootCompleted) ≤
        ENNReal.ofReal K := by
    let m := 2^n
    let q (k : ℕ) : ℝ≥0 :=
      Ginibre.Fluct.RelativePathVersions.intervalPoint 0 T n ⟨min k m, Nat.lt_succ_iff.mpr (min_le_right _ _)⟩
    have hq : Monotone q := by
      intro i j hij
      change 0 + (T-0) * (((min i m : ℕ) : ℝ≥0) / (m : ℝ≥0)) ≤
        0 + (T-0) * (((min j m : ℕ) : ℝ≥0) / (m : ℝ≥0))
      gcongr
    have hqT : q m = T := by simp [q, m, Ginibre.Fluct.RelativePathVersions.intervalPoint]
    let : MeasurableSpace JointPath := ambient root
    let U : ℕ → JointPath → ℝ := fun k w => B w (q k)
    let G : Filtration ℕ (ambient root) :=
      ⟨fun k => F (q k), fun _ _ hij => F.mono (hq hij), fun k => F.le (q k)⟩
    have hU : Martingale U G rootCompleted :=
      ⟨fun k => hM.stronglyAdapted (q k), fun _ _ hij => hM.condExp_ae_eq (hq hij)⟩
    have hLp (k : ℕ) : MemLp (U k) 2 rootCompleted := hL _
    have hp := Ginibre.Fluct.RelativePathVersions.peak_L2 hU hLp m
    have heq : Ginibre.Fluct.RelativePathVersions.intervalGridMax B 0 T n =
        Ginibre.Fluct.RelativePathVersions.peak U m := by
      funext w
      rw [← Ginibre.Fluct.RelativePathVersions.finPeak_eq]
      apply congrArg (iSup (ι := Fin (m+1)))
      funext k
      change |B w (Ginibre.Fluct.RelativePathVersions.intervalPoint 0 T n k)| = |B w (q k.val)|
      congr 2
      exact congrArg (Ginibre.Fluct.RelativePathVersions.intervalPoint 0 T n)
        (Fin.ext (min_eq_left (Nat.lt_succ_iff.mp k.2)).symm)
    have hi : Integrable (fun w => (Ginibre.Fluct.RelativePathVersions.intervalGridMax B 0 T n w)^2)
        rootCompleted := by
      rw [heq]
      exact (Ginibre.Fluct.RelativePathVersions.peak_memLp U hLp m).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _), heq]
    apply ENNReal.ofReal_le_ofReal
    simpa only [K, U, hqT] using hp
  have hbound : (∫⁻ w, ENNReal.ofReal ((IntervalSup B 0 T w)^2) ∂rootCompleted) ≤ ENNReal.ofReal K := by
    let y (n : ℕ) (w : JointPath) := Ginibre.Fluct.RelativePathVersions.intervalGridMax B 0 T n w
    let f (n : ℕ) (w : JointPath) := ENNReal.ofReal ((y n w)^2)
    have hf (n : ℕ) : Measurable (f n) :=
      (((Ginibre.Fluct.RelativePathVersions.gridMax_measurable hB 0 T n).mono
        le_eventuallyMeasurableSpace le_rfl).pow_const 2).ennreal_ofReal
    have hm : Monotone y := fun _ _ h w =>
      Ginibre.Fluct.RelativePathVersions.gridMax_mono B 0 T w h
    have hpos (n : ℕ) (w : JointPath) : 0 ≤ y n w :=
      Ginibre.Fluct.RelativePathVersions.gridMax_nonneg B 0 T n w
    have hfmono : Monotone f := fun n j h w =>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hpos n w) (hm h w) 2)
    have he (w : JointPath) : ENNReal.ofReal (IntervalSup B 0 T w ^ 2) = ⨆ n, f n w := by
      have hlim : Tendsto (fun n => y n w) atTop (𝓝 (IntervalSup B 0 T w)) := by
        rw [Ginibre.Fluct.RelativePathVersions.intervalSup_eq_iSup (zero_le : (0 : ℝ≥0) ≤ T) w]
        apply tendsto_atTop_ciSup (fun _ _ h => hm h w)
        exact ⟨IntervalSup B 0 T w, fun _ ⟨n, hn⟩ => hn ▸
          Ginibre.Fluct.RelativePathVersions.gridMax_le (zero_le : (0 : ℝ≥0) ≤ T) n w⟩
      exact tendsto_nhds_unique
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim.pow 2))
        (tendsto_atTop_iSup (fun _ _ h => hfmono h w))
    simp_rw [he]
    rw [lintegral_iSup (μ := rootCompleted) hf hfmono]
    exact iSup_le hgrid
  have hms : Measurable (IntervalSup B 0 T) :=
    (Ginibre.Fluct.RelativePathVersions.measurable_intervalSup hB 0 T).mono
      (show ContinuousMap.measurableSpace ≤ ambient root from le_eventuallyMeasurableSpace) le_rfl
  refine ⟨(hms.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hbound.trans_lt ENNReal.ofReal_lt_top


section Array

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

private def anyLarge (a : ℕ → Ω → ℝ) (ε : ℝ) (k : ℕ) : Set Ω :=
  ⋃ j : Fin k, {w | ε < |a j w|}

private theorem mem_anyLarge {a : ℕ → Ω → ℝ} {ε : ℝ} {k : ℕ} {w : Ω} :
    w ∈ anyLarge a ε k ↔ ∃ j < k, ε < |a j w| := by
  simp only [anyLarge, mem_iUnion, mem_ofPred_eq]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, j.2, hj⟩, fun ⟨j, hj, hjw⟩ => ⟨⟨j, hj⟩, hjw⟩⟩

private theorem anyLarge_measurable (F : Filtration ℕ m) {a : ℕ → Ω → ℝ}
    (ha : ∀ k, Measurable[F (k+1)] (a k)) (ε : ℝ) (k : ℕ) :
    MeasurableSet[F k] (anyLarge a ε k) :=
  MeasurableSet.iUnion fun j => by
    let : MeasurableSpace Ω := F k
    have hj : Measurable (a j) := (ha j).mono (F.mono (Nat.succ_le_of_lt j.isLt)) le_rfl
    exact measurableSet_lt measurable_const hj.abs

private theorem first_large_sum (a : ℕ → Ω → ℝ) (ε : ℝ) (N : ℕ)
    (w : Ω) (D : ℝ) (hD : ∀ k < N, (a k w)^2 ≤ D) :
    ∑ k ∈ Finset.range N, ({x | ε < |a k x|} \ anyLarge a ε k).indicator
        (fun x => (a k x)^2) w ≤ (anyLarge a ε N).indicator (fun _ => D) w := by
  classical
  by_cases hw : w ∈ anyLarge a ε N
  · obtain ⟨k, hk, hkw⟩ := mem_anyLarge.mp hw
    let j := Nat.find (show ∃ j, j < N ∧ ε < |a j w| from ⟨k, hk, hkw⟩)
    have hj : j < N ∧ ε < |a j w| := Nat.find_spec
      (show ∃ j, j < N ∧ ε < |a j w| from ⟨k, hk, hkw⟩)
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj.1)]
    · rw [indicator_of_mem hw]
      by_cases h : w ∈ {x | ε < |a j x|} \ anyLarge a ε j
      · rw [indicator_of_mem h]
        exact hD _ hj.1
      · rw [indicator_of_notMem h]
        exact (sq_nonneg _).trans (hD _ hj.1)
    · intro l hl hlj
      apply indicator_of_notMem
      intro h
      rcases lt_or_gt_of_ne hlj with hh | hh
      · exact Nat.find_min (show ∃ j, j < N ∧ ε < |a j w| from ⟨k, hk, hkw⟩)
          hh ⟨Finset.mem_range.mp hl, h.1⟩
      · exact h.2 (mem_anyLarge.mpr ⟨j, hh, hj.2⟩)
  · rw [indicator_of_notMem hw, Finset.sum_eq_zero]
    intro k hk
    exact indicator_of_notMem
      (fun h => hw (mem_anyLarge.mpr ⟨k, Finset.mem_range.mp hk, h.1⟩)) _

/-- The sum of squared large increments is controlled by the squared path
maximum on the rare event of any large increment, plus the predictable
variance budget on that event. The terms after the first large increment
use only the deterministic conditional second moment. -/
private theorem lindeberg_row_bound (F : Filtration ℕ m) {a : ℕ → Ω → ℝ}
    (ha : ∀ k, Measurable[F (k+1)] (a k)) (hL : ∀ k, MemLp (a k) 2 μ)
    {q : ℕ → ℝ} (hq : ∀ k, 0 ≤ q k)
    (hm : ∀ k V, MeasurableSet[F k] V →
      (∫ w in V, (a k w)^2 ∂μ) = μ.real V * q k)
    (N : ℕ) (ε : ℝ) {D : Ω → ℝ} (hD : Integrable D μ)
    (hbound : ∀ w k, k < N → (a k w)^2 ≤ D w) :
    (∑ k ∈ Finset.range N, ∫ w, ({x | ε < |a k x|} : Set Ω).indicator
      (fun x => (a k x)^2) w ∂μ) ≤
      (∫ w in anyLarge a ε N, D w ∂μ) + μ.real (anyLarge a ε N) * (∑ k ∈ Finset.range N, q k) := by
  classical
  let L (k : ℕ) : Set Ω := {w | ε < |a k w|}
  let C (k : ℕ) := anyLarge a ε k
  let f (k : ℕ) (w : Ω) := (a k w)^2
  have hLm (k : ℕ) : MeasurableSet (L k) :=
    measurableSet_lt measurable_const (((ha k).mono (F.le _) le_rfl).abs)
  have hCm (k : ℕ) : MeasurableSet (C k) :=
    F.le k _ (anyLarge_measurable F ha ε k)
  have hi (k : ℕ) : Integrable (f k) μ := (hL k).integrable_sq
  have hle (k : ℕ) : (L k).indicator (f k) ≤
      (L k \ C k).indicator (f k) + (C k).indicator (f k) := by
    intro w
    by_cases hp : w ∈ C k <;> by_cases hw : w ∈ L k <;> simp [hp, hw, f, sq_nonneg]
  calc
    _ ≤ ∑ k ∈ Finset.range N,
        ((∫ w, (L k \ C k).indicator (f k) w ∂μ) + μ.real (C N) * q k) := by
      apply Finset.sum_le_sum
      intro k hk
      have hh := integral_mono ((hi k).indicator (hLm k))
        (((hi k).indicator ((hLm k).diff (hCm k))).add ((hi k).indicator (hCm k))) (hle k)
      change (∫ w, (L k).indicator (f k) w ∂μ) ≤
        (∫ w, (L k \ C k).indicator (f k) w + (C k).indicator (f k) w ∂μ) at hh
      rw [integral_add ((hi k).indicator ((hLm k).diff (hCm k))) ((hi k).indicator (hCm k)),
        integral_indicator (hCm k), hm k _ (anyLarge_measurable F ha ε k)] at hh
      refine hh.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (hq k)) _)
      exact measureReal_mono (fun w hw => by
        obtain ⟨j, hj, he⟩ := mem_anyLarge.mp hw
        exact mem_anyLarge.mpr ⟨j, hj.trans (Finset.mem_range.mp hk), he⟩)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      apply add_le_add_left
      rw [← integral_indicator (hCm N), ← integral_finsetSum _ fun k _ =>
        (hi k).indicator ((hLm k).diff (hCm k))]
      exact integral_mono (integrable_finsetSum _ fun k _ => (hi k).indicator ((hLm k).diff (hCm k)))
        (hD.indicator (hCm N)) (fun w => first_large_sum a ε N w (D w) (hbound w))

end Array


private theorem condExp_constant_of_events {Ω : Type*} {m₁ m₀ : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} [IsFiniteMeasure μ] (hm : m₁ ≤ m₀) {f : Ω → ℝ} (hf : Integrable f μ)
    (a : ℝ) (h : ∀ U, MeasurableSet[m₁] U → (∫ w in U, f w ∂μ) = μ.real U * a) :
    μ[f | m₁] =ᵐ[μ] fun _ => a :=
  (ae_eq_condExp_of_forall_setIntegral_eq (m := m₁) (m₀ := m₀) (μ := μ) (g := fun _ => a) hm hf
    (fun U _ _ => (integrable_const a).integrableOn)
    (fun U _hU _ => by rw [setIntegral_const, smul_eq_mul, h U _hU])
    stronglyMeasurable_const.aestronglyMeasurable).symm

private def meshTime (s t : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  s + (t - s) * ((min k (n+1) : ℕ) / (n+1 : ℝ≥0))

private theorem meshTime_mono (s t : ℝ≥0) (n : ℕ) : Monotone (meshTime s t n) := by
  intro k l h
  unfold meshTime
  gcongr

private theorem meshTime_zero (s t : ℝ≥0) (n : ℕ) : meshTime s t n 0 = s := by
  simp [meshTime]

private theorem meshTime_last {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) : meshTime s t n (n+1) = t := by
  have hn : (n : ℝ≥0) + 1 ≠ 0 := by positivity
  simp [meshTime, hn, add_tsub_cancel_of_le hst]

private theorem meshTime_mem {s t : ℝ≥0} (hst : s ≤ t) (n k : ℕ) :
    meshTime s t n k ∈ Icc s t := by
  constructor
  · simpa [meshTime_zero] using meshTime_mono s t n (Nat.zero_le k)
  · calc
      meshTime s t n k = meshTime s t n (min k (n+1)) := by simp [meshTime]
      _ ≤ meshTime s t n (n+1) := meshTime_mono s t n (min_le_right _ _)
      _ = t := meshTime_last hst n

private theorem meshTime_gap {s t : ℝ≥0} (hst : s ≤ t) {n k : ℕ} (hk : k < n+1) :
    dist (meshTime s t n (k+1)) (meshTime s t n k) = ((t : ℝ) - ↑s) / (n+1) := by
  have hm := meshTime_mono s t n (Nat.le_succ k)
  have h0 : 0 ≤ (meshTime s t n (k+1) : ℝ) - (meshTime s t n k : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast hm)
  rw [NNReal.dist_eq, abs_of_nonneg h0]
  simp only [meshTime, min_eq_left (Nat.succ_le_of_lt hk), min_eq_left (Nat.le_of_lt hk),
    NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hst, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_one, Nat.cast_succ]
  ring

private theorem sum_clock_diff (x : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (x (k+1) - x k)) = x n - x 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private theorem scaled_restrict_isProbability {Ω : Type*} {m : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] {U : Set Ω} (hU : μ U ≠ 0) :
    IsProbabilityMeasure ((μ U)⁻¹ • μ.restrict U) := by
  constructor
  change (μ U)⁻¹ * μ.restrict U univ = 1
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
    ENNReal.inv_mul_cancel hU (measure_ne_top _ _)]

private theorem tendsto_rare_set_integral {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (C : ℕ → Set Ω) (hC : ∀ n, MeasurableSet (C n))
    (hrare : ∀ w, ∀ᶠ n in atTop, w ∉ C n) {D : Ω → ℝ} (hi : Integrable D μ) :
    Tendsto (fun n => ∫ w in C n, D w ∂μ) atTop (𝓝 0) := by
  simp_rw [← integral_indicator (hC _)]
  rw [← integral_zero (μ := μ) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun w => ‖D w‖)
    (fun n => (hi.indicator (hC n)).aestronglyMeasurable) hi.norm
    (fun n => .of_forall fun w => ?_) (.of_forall fun w => ?_)
  · by_cases hw : w ∈ C n <;> simp [hw]
  · exact tendsto_const_nhds.congr' ((hrare w).mono fun n hn => by simp [hn])

private theorem gaussian_of_exact_grid_rows {Ω : Type} {m : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ℕ → Filtration ℕ m)
    (N : ℕ → ℕ) (a : ℕ → ℕ → Ω → ℝ) (v : ℝ) (hv : 0 ≤ v)
    (ha : ∀ n k, Measurable[F n (k+1)] (a n k) ∧ MemLp (a n k) 2 μ ∧
      μ[a n k | F n k] =ᵐ[μ] 0)
    (hV : Ginibre.Fluct.InProb μ atTop (fun n w => ∑ k ∈ Finset.range (N n),
      (μ[(fun x => (a n k x)^2) | F n k]) w) v)
    (hL : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ∑ k ∈ Finset.range (N n),
      ∫ w, ({x | ε < |a n k x|} : Set Ω).indicator (fun x => (a n k x)^2) w ∂μ)
      atTop (𝓝 0)) {f : Ω → ℝ}
    (hs : ∀ n w, (∑ k ∈ Finset.range (N n), a n k w) = f w) :
    μ.map f = gaussianReal 0 v.toNNReal := by
  let P : ProbabilityMeasure Ω := ⟨μ, inferInstance⟩
  let Q : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v.toNNReal, inferInstance⟩
  have hl := @Ginibre.Fluct.martingaleArrayCLT Ω m μ inferInstance F N a v hv ha hV hL
  have hc : Tendsto (fun _ : ℕ => P.map f) atTop (𝓝 Q) :=
    hl.congr (fun n => congrArg P.map (funext (hs n)))
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique tendsto_const_nhds hc)

/-- A continuous scalar process with deterministic conditional increment
variance has the Gaussian increment law under any past-event restriction.
The array has a deterministic predictable variance, and the first-large-
increment estimate supplies the unconditional Lindeberg condition on each
normalized restriction. -/
private theorem clock_increment_law {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F : Filtration ℝ≥0 m) {Z : ℝ≥0 → Ω → ℝ}
    (hZ : ∀ t, Measurable[F t] (Z t)) (hL : ∀ t, MemLp (Z t) 2 μ)
    (hcont : ∀ w, Continuous (fun t => Z t w)) {s t : ℝ≥0} (hst : s ≤ t)
    {U : Set Ω} (hU : MeasurableSet[F s] U)
    {D : Ω → ℝ} (hD : Integrable D μ)
    (hDom : ∀ i j, i ≤ t → j ≤ t → ∀ w, (Z i w - Z j w)^2 ≤ D w)
    (hmom : ∀ i j, s ≤ i → i ≤ j → ∀ V, MeasurableSet[F i] V →
      (∫ w in V, (Z j w - Z i w) ∂μ) = 0 ∧
      (∫ w in V, (Z j w - Z i w)^2 ∂μ) = μ.real V * (↑j - ↑i)) :
    (μ.restrict U).map (fun w => Z t w - Z s w) = μ U • gaussianReal 0 (t-s) := by
  classical
  by_cases hU0 : μ U = 0
  · simp [Measure.restrict_eq_zero.mpr hU0, hU0]
  let ν := (μ U)⁻¹ • μ.restrict U
  let : IsProbabilityMeasure ν := scaled_restrict_isProbability μ hU0
  let z (n k : ℕ) := meshTime s t n k
  let a (n k : ℕ) (w : Ω) := Z (z n (k+1)) w - Z (z n k) w
  let q (n k : ℕ) : ℝ := ↑(z n (k+1)) - ↑(z n k)
  let G (n : ℕ) : Filtration ℕ m :=
    ⟨fun k => F (z n k), fun _ _ h => F.mono (meshTime_mono s t n h), fun k => F.le (z n k)⟩
  have hq (n k : ℕ) : 0 ≤ q n k := sub_nonneg.mpr (by exact_mod_cast meshTime_mono s t n (Nat.le_succ k))
  have hm (n k : ℕ) : Measurable[G n (k+1)] (a n k) :=
    (hZ _).sub ((hZ _).mono (F.mono (meshTime_mono s t n (Nat.le_succ k))) le_rfl)
  have hLp (n k : ℕ) : MemLp (a n k) 2 ν :=
    (((hL _).sub (hL _)).restrict U).smul_measure (by finiteness)
  have hUniform (n k : ℕ) (V : Set Ω) (hV : MeasurableSet[G n k] V) :
      (∫ w in V, a n k w ∂ν) = 0 ∧
      (∫ w in V, (a n k w)^2 ∂ν) = ν.real V * q n k := by
    have hVi : MeasurableSet[F (z n k)] V := hV
    have hUp : MeasurableSet[F (z n k)] U := F.mono (meshTime_mem hst n k).1 _ hU
    have h := hmom _ _ (meshTime_mem hst n k).1 (meshTime_mono s t n (Nat.le_succ k))
      _ (hVi.inter hUp)
    change (∫ w in V ∩ U, a n k w ∂μ) = 0 ∧
      (∫ w in V ∩ U, (a n k w)^2 ∂μ) = μ.real (V ∩ U) * q n k at h
    have hVa : MeasurableSet V := (G n).le k _ hV
    constructor
    · change (∫ w in V, _ ∂((μ U)⁻¹ • μ.restrict U)) = _
      rw [Measure.restrict_smul, integral_smul_measure, Measure.restrict_restrict hVa]
      rw [h.1, smul_zero]
    · change (∫ w in V, _ ∂((μ U)⁻¹ • μ.restrict U)) = _
      rw [Measure.restrict_smul, integral_smul_measure, Measure.restrict_restrict hVa]
      rw [h.2, smul_eq_mul, ← mul_assoc]
      change _ = (((μ U)⁻¹ • μ.restrict U) : Measure Ω).real V * q n k
      rw [measureReal_ennreal_smul_apply, measureReal_restrict_apply hVa]
  have hVar (n k : ℕ) : ν[(fun w => (a n k w)^2) | G n k] =ᵐ[ν] fun _ => q n k :=
    condExp_constant_of_events (m₀ := m) (m₁ := G n k) (μ := ν) ((G n).le k) (hLp n k).integrable_sq _ fun V hV => (hUniform n k V hV).2
  have hCent (n k : ℕ) : ν[a n k | G n k] =ᵐ[ν] 0 :=
    condExp_constant_of_events (m₀ := m) (m₁ := G n k) (μ := ν) ((G n).le k) ((hLp n k).integrable (by norm_num)) 0
      (fun V hV => by rw [(hUniform n k V hV).1, mul_zero])
  have hqSum (n : ℕ) : (∑ k ∈ Finset.range (n+1), q n k) = (t : ℝ) - ↑s := by
    rw [show (∑ k ∈ Finset.range (n+1), q n k) =
      (z n (n+1) : ℝ) - (z n 0 : ℝ) from sum_clock_diff (fun k => z n k) (n+1)]
    simp [z, meshTime_last hst, meshTime_zero]
  have hPred : Ginibre.Fluct.InProb ν atTop (fun n w =>
      ∑ k ∈ Finset.range (n+1), (ν[(fun x => (a n k x)^2) | G n k]) w) ((t : ℝ) - ↑s) := by
    intro ε hε
    have hn (n : ℕ) : ∀ᵐ w ∂ν, ∀ k : ℕ,
        (ν[(fun x => (a n k x)^2) | G n k]) w = q n k := ae_all_iff.mpr (hVar n)
    have hzero (n : ℕ) : ν {w | ε < |(∑ k ∈ Finset.range (n+1),
        (ν[(fun x => (a n k x)^2) | G n k]) w) - ((t : ℝ) - ↑s)|} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hn n] with w hw
      simp [hw, hqSum n, not_lt_of_ge hε.le]
    simp only [hzero, tendsto_const_nhds]
  have hLind (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n => ∑ k ∈ Finset.range (n+1),
      ∫ w, ({x | ε < |a n k x|} : Set Ω).indicator (fun x => (a n k x)^2) w ∂ν)
      atTop (𝓝 0) := by
    let C (n : ℕ) := anyLarge (a n) ε (n+1)
    have hCm (n : ℕ) : MeasurableSet (C n) :=
      (G n).le (n+1) _ (anyLarge_measurable (G n) (hm n) ε (n+1))
    have hrare (w : Ω) : ∀ᶠ n in atTop, w ∉ C n := by
      obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous (hcont w).continuousOn) ε hε
      have hmsh : Tendsto (fun n : ℕ => ((t : ℝ) - ↑s) / (n+1)) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, one_div, one_mul, mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((t : ℝ) - ↑s)
      filter_upwards [hmsh.eventually (gt_mem_nhds hδ)] with n hn
      intro hw
      obtain ⟨k, hk, he⟩ := mem_anyLarge.mp hw
      have hh := hmod _ (meshTime_mem hst n (k+1)) _ (meshTime_mem hst n k)
        ((meshTime_gap hst hk).trans_lt hn)
      exact (not_lt_of_ge he.le) (by simpa only [Real.dist_eq, a, z] using hh)
    have hDi : Integrable D ν := hD.integrableOn.smul_measure (by finiteness)
    have h1 := tendsto_rare_set_integral C hCm hrare hDi
    have h2 := (tendsto_rare_set_integral C hCm hrare (integrable_const (μ := ν) (1 : ℝ))).mul_const
      ((t : ℝ) - ↑s)
    have h2' : Tendsto (fun n => ν.real (C n) * ((t : ℝ) - ↑s)) atTop (𝓝 0) := by
      simpa only [setIntegral_const, smul_eq_mul, mul_one, zero_mul] using h2
    refine tendsto_const_nhds.squeeze (by simpa only [zero_add] using h1.add h2')
      (fun n => Finset.sum_nonneg fun k _ => integral_nonneg (MartingaleArray.tailEnergy_nonneg ε _)) ?_
    intro n
    rw [← hqSum n]
    exact lindeberg_row_bound (G n) (hm n) (hLp n) (hq n)
      (fun k V hV => (hUniform n k V hV).2) (n+1) ε hDi
      (fun w k _ => hDom _ _ (meshTime_mem hst n (k+1)).2 (meshTime_mem hst n k).2 w)
  have haSum (n : ℕ) (w : Ω) : (∑ k ∈ Finset.range (n+1), a n k w) = Z t w - Z s w := by
    change (∑ k ∈ Finset.range (n+1), (Z (z n (k+1)) w - Z (z n k) w)) = _
    rw [sum_clock_diff (fun k => Z (z n k) w)]
    simp [z, meshTime_last hst, meshTime_zero]
  have htime : ((t : ℝ) - ↑s).toNNReal = t-s := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr (by exact_mod_cast hst)), NNReal.coe_sub hst]
  have hgauss : ν.map (fun w => Z t w - Z s w) = gaussianReal 0 ((t : ℝ) - ↑s).toNNReal := by
    refine @gaussian_of_exact_grid_rows Ω m ν ‹IsProbabilityMeasure ν› G (fun n => n+1) a
      ((t : ℝ) - ↑s) (sub_nonneg.mpr (by exact_mod_cast hst))
      (fun n k => ⟨hm n k, hLp n k, hCent n k⟩) ?_ ?_ (fun w => Z t w - Z s w) haSum
    · exact hPred
    · exact hLind
  have he' : ν.map (fun w => Z t w - Z s w) = gaussianReal 0 (t-s) := htime ▸ hgauss
  have hmap : Measurable (fun w => Z t w - Z s w) :=
    ((hZ t).mono (F.le t) le_rfl).sub ((hZ s).mono (F.le s) le_rfl)
  change ((μ U)⁻¹ • μ.restrict U).map _ = _ at he'
  rw [Measure.map_smul _ hmap.aemeasurable] at he'
  have hScale := congrArg (fun ν' : Measure ℝ => μ U • ν') he'
  simpa only [smul_smul, ENNReal.mul_inv_cancel hU0 (measure_ne_top _ _), one_smul] using hScale

/-- The Brownian identification is on each event of the actual stopped right
history, with variance equal to the difference of the original clock levels. -/
theorem ginInf_dds_gaussianIncrements : DDSGaussianIncrementsOpen := by
  intro e c B hc hb hB s t hst U hU
  let : MeasurableSpace JointPath := ambient root
  let F := inverseClockFiltration hc hb
  have hMe (r : ℝ≥0) : Measurable[F r] (fun w => B w r) :=
    fun _ hV => (inverseClockFiltration_event hc hb _ _).mpr (hB.2.2.2 r _ hV)
  obtain ⟨hLp, hm⟩ := inverseClock_event_moments hc hb hB
  have hEv (i j : ℝ≥0) (hij : i ≤ j) (V : Set JointPath) (hV : MeasurableSet[F i] V) :=
    hm i j hij V ((inverseClockFiltration_event hc hb _ _).mp hV)
  have hMart : Martingale (fun r w => B w r) F rootCompleted := by
    refine ⟨fun r => (hMe r).stronglyMeasurable, fun i j hij => ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le i)
      ((hLp j).integrable (by norm_num)) (fun _ _ _ => ((hLp i).integrable (by norm_num)).integrableOn)
      (fun V hV _ => ?_) (hMe i).aestronglyMeasurable).symm
    have hh := (hEv i j hij V hV).1
    rw [integral_sub (((hLp j).integrable (by norm_num)).integrableOn)
      (((hLp i).integrable (by norm_num)).integrableOn), sub_eq_zero] at hh
    exact hh.symm
  let D (w : JointPath) := 4 * (IntervalSup B 0 t w)^2
  have hD : Integrable D rootCompleted := (inverseClock_sup_sq_integrable F hB.1 hMart hLp t).const_mul 4
  have hDom (i j : ℝ≥0) (hi : i ≤ t) (hj : j ≤ t) (w : JointPath) :
      (B w i - B w j)^2 ≤ D w := by
    have hf (r : ℝ≥0) (hr : r ≤ t) : |B w r| ≤ IntervalSup B 0 t w :=
      le_csSup ((isCompact_Icc.image (B w).continuous.abs).bddAbove)
        (mem_image_of_mem _ ⟨bot_le, hr⟩)
    have hl : |B w i - B w j| ≤ 2 * IntervalSup B 0 t w := by
      have habs := abs_sub_le (B w i) (0 : ℝ) (B w j)
      rw [sub_zero, zero_sub, abs_neg] at habs
      linarith only [habs, hf i hi, hf j hj]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs] at hs
    unfold D
    nlinarith only [hs]
  exact clock_increment_law F hMe hLp (fun w => (B w).continuous) hst
    ((inverseClockFiltration_event hc hb _ _).mpr hU) hD hDom (fun i j _ => hEv i j)

/-- Exact accepted DDS existence target. -/
theorem ginInf_ddsExistence : DDSExistence :=
  ddsExistence_iff_gaussianIncrements.mpr ginInf_dds_gaussianIncrements


theorem ginInf_ddsOptionalIsometry : DDSOptionalIsometry := dds_optional_isometry

end Ginibre.Fluct.T3
