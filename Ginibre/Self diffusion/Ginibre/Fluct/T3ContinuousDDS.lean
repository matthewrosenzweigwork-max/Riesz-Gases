import Ginibre.Fluct.T3ReferenceLaws
import Ginibre.Fluct.RootedMixedBracket
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Inversion of the physical bracket clock on the counted rooted law. -/

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology
open Ginibre.ConfSpace (Conf)
open Ginibre.Dyn.JointCovariance (JointPath)
open Ginibre.Dyn.RelativeForm (RelDom)
open GinibrePalm (palmLaw)
open Ginibre.Dirichlet.FiltrationTransportGeneric (ambient)
open Ginibre.Fluct (root rootCompleted pairPast QCPath SquareMartingale
  timeDensity EnvMartsQC PairMartingale IntervalSup)
open Ginibre.Fluct.RootedMixedBracket (slotPair ProductCompensator CovariationRep)

namespace Ginibre.Fluct.T3

def g (e : ℂ) (u : RelDom) : Conf → ℝ := slotPair e e u u

def A (e : ℂ) (c : ClockData) : RealProcess := timeDensity (g e c.u)
def M (c : ClockData) : RealProcess := fun t w => c.martPath w t
def N (c : ClockData) : RealProcess := fun t w => -2 * c.envMart c.h t w
def clockCross (e : ℂ) (c : ClockData) : Conf → ℝ :=
  fun η => -2 * slotPair e 0 c.u c.h η
def clockVar (c : ClockData) : Conf → ℝ := fun η => 4 * slotPair 0 0 c.h c.h η

def FormClock (e : ℂ) (c : ClockData) : Prop :=
  QCPath c.u c.uState c.uPath ∧ QCPath c.h c.hState c.hPath ∧
  EnvMartsQC c.envMart ∧ Measurable c.martPath ∧ Measurable c.clockPath ∧
  SquareMartingale (M c) ∧
  (∀ᵐ w ∂root, ∀ t : ℝ≥0,
    M c t w = scalarDisp e t w + c.uPath w t - c.uPath w 0 ∧
    A e c t w = c.clockPath w t ∧
    A e c t w - d * (t : ℝ) =
      2 * (c.hPath w t - c.hPath w 0 - c.envMart c.h t w)) ∧
  (∀ᵐ w ∂root, Monotone (fun t => A e c t w) ∧ A e c 0 w = 0 ∧
    Tendsto (fun t => A e c t w) atTop atTop) ∧
  (∫ η, g e c.u η ∂palmLaw) = d

def ContinuousBrackets (e : ℂ) (c : ClockData) : Prop :=
  ProductCompensator (M c) (M c) (g e c.u) ∧
  ProductCompensator (N c) (N c) (clockVar c) ∧
  ProductCompensator (M c) (N c) (clockCross e c) ∧
  CovariationRep (M c) (M c) (g e c.u) ∧
  CovariationRep (N c) (N c) (clockVar c) ∧
  CovariationRep (M c) (N c) (clockCross e c) ∧
  (∫ η, clockVar c η ∂palmLaw) = 8 * K c ∧
  (∫ η, clockCross e c η ∂palmLaw) = 0

abbrev rightPast (t : ℝ≥0) : MeasurableSpace JointPath :=
  ⨅ s : Ioi t, pairPast s.val

def IsStop (F : ℝ≥0 → MeasurableSpace JointPath) (τ : JointPath → ℝ≥0) : Prop :=
  ∀ t : ℝ≥0, MeasurableSet[F t] {w | τ w ≤ t}

def StoppedEvent (F : ℝ≥0 → MeasurableSpace JointPath) (τ : JointPath → ℝ≥0)
    (U : Set JointPath) : Prop :=
  MeasurableSet[ambient root] U ∧
    ∀ t : ℝ≥0, MeasurableSet[F t] (U ∩ {w | τ w ≤ t})

def tau (e : ℂ) (c : ClockData) (v : ℝ≥0) (w : JointPath) : ℝ≥0 :=
  sInf {t : ℝ≥0 | (v : ℝ) < A e c t w}

def DDS (e : ℂ) (c : ClockData) (B : JointPath → ScalarPath) : Prop :=
  Measurable B ∧
  (∀ v : ℝ≥0, IsStop rightPast (tau e c v)) ∧
  (∀ᵐ w ∂root, B w 0 = 0 ∧
    (∀ v : ℝ≥0, A e c (tau e c v w) w = v ∧ B w v = M c (tau e c v w) w) ∧
    ∀ t : ℝ≥0, M c t w = B w (A e c t w).toNNReal) ∧
  (∀ v : ℝ≥0, ∀ U : Set ℝ, MeasurableSet U →
    StoppedEvent rightPast (tau e c v) ((fun w => B w v) ⁻¹' U)) ∧
  ∀ s t : ℝ≥0, s ≤ t → ∀ U : Set JointPath,
    StoppedEvent rightPast (tau e c s) U →
    @Measure.map JointPath ℝ (ambient root) _ (fun w => B w t - B w s) (rootCompleted.restrict U) =
      rootCompleted U • ProbabilityTheory.gaussianReal 0 (t-s)

def DDSExistence : Prop :=
  ∀ (e : ℂ) (c : ClockData), FormClock e c → ContinuousBrackets e c →
    ∃ B : JointPath → ScalarPath, DDS e c B

def DDSOptionalIsometry : Prop :=
  ∀ (e : ℂ) (c : ClockData) (B : JointPath → ScalarPath),
    FormClock e c → ContinuousBrackets e c → DDS e c B →
    ∀ (t v : ℝ≥0),
      MemLp (fun w => M c t w - B w v) 2 root ∧
      (∫ w, (M c t w - B w v)^2 ∂root) = ∫ w, |A e c t w - (v : ℝ)| ∂root

/-- The path and stopped-measurability clauses of the DDS contract. -/
def DDSPath (e : ℂ) (c : ClockData) (B : JointPath → ScalarPath) : Prop :=
  Measurable B ∧
  (∀ v : ℝ≥0, IsStop rightPast (tau e c v)) ∧
  (∀ᵐ w ∂root, B w 0 = 0 ∧
    (∀ v : ℝ≥0, A e c (tau e c v w) w = v ∧ B w v = M c (tau e c v w) w) ∧
    ∀ t : ℝ≥0, M c t w = B w (A e c t w).toNNReal) ∧
  (∀ v : ℝ≥0, ∀ U : Set ℝ, MeasurableSet U →
    StoppedEvent rightPast (tau e c v) ((fun w => B w v) ⁻¹' U))

/-- Mathlib's right continuation of the completed pair history. -/
abbrev rightFiltration : Filtration ℝ≥0 (ambient root) :=
  RelativeDynkin.history.rightCont

theorem rightFiltration_apply (t : ℝ≥0) : rightFiltration t = rightPast t := by
  rw [Filtration.rightCont_eq]
  rw [rightPast, iInf_subtype]
  rfl

theorem pairPast_le_rightPast (t : ℝ≥0) : pairPast t ≤ rightPast t := by
  rw [← rightFiltration_apply]
  exact RelativeDynkin.history.le_rightCont t

theorem rightFiltration_isRightContinuous : rightFiltration.IsRightContinuous := inferInstance

theorem rightPast_null (t : ℝ≥0) {U : Set JointPath} (hU : root U = 0) :
    MeasurableSet[rightPast t] U := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro s
  have he : Uᶜ ∈ ae root := ae_iff.mpr (by simpa using hU)
  let rawPast := Ginibre.Dirichlet.DiffusionUniqueness.past
    (X := Ginibre.Dyn.TaggedCore.Lab) s.val
  refine ⟨∅, @MeasurableSet.empty JointPath rawPast, ?_⟩
  filter_upwards [he] with w hw
  simp [show w ∉ U from hw]

/-- Strict inverse of a nonnegative clock, with times in the physical half-line. -/
def strictClockInverse (a : ℝ≥0 → ℝ) (v : ℝ≥0) : ℝ≥0 :=
  sInf {t : ℝ≥0 | (v : ℝ) < a t}

private theorem clock_crossing_nonempty {a : ℝ≥0 → ℝ} (hUnbounded : Tendsto a atTop atTop) (v : ℝ≥0) :
    {t : ℝ≥0 | (v : ℝ) < a t}.Nonempty :=
  (hUnbounded.eventually_gt_atTop (v : ℝ)).exists

/-- The strict inverse takes the level at the right edge of its level set,
including level zero when the clock initially stays flat. -/
theorem clock_at_strictInverse {a : ℝ≥0 → ℝ} (ha : Continuous a) (h0 : a 0 = 0)
    (hUnbounded : Tendsto a atTop atTop) (v : ℝ≥0) :
    a (strictClockInverse a v) = v := by
  let S : Set ℝ≥0 := {t | (v : ℝ) < a t}
  have hS := clock_crossing_nonempty hUnbounded v
  let u := strictClockInverse a v
  change a u = _
  have hle : (v : ℝ) ≤ a u := by
    have hC : IsClosed (a ⁻¹' Ici (v : ℝ)) := isClosed_Ici.preimage ha
    exact closure_minimal (fun t ht => (show (v : ℝ) < a t from ht).le) hC
      (csInf_mem_closure hS (OrderBot.bddBelow S))
  refine le_antisymm ?_ hle
  by_cases hu : u = 0
  · rw [hu, h0]
    exact v.property
  · have hne : (Iio u).Nonempty := ⟨0, pos_iff_ne_zero.mpr hu⟩
    have hC : IsClosed (a ⁻¹' Iic (v : ℝ)) := isClosed_Iic.preimage ha
    have hsub : Iio u ⊆ a ⁻¹' Iic (v : ℝ) := by
      intro t ht
      change a t ≤ (v : ℝ)
      apply le_of_not_gt
      intro h
      exact not_le_of_gt (show t < u from ht) (csInf_le (OrderBot.bddBelow S) h)
    exact closure_minimal hsub hC (by rw [closure_Iio' hne]; exact mem_Iic.mpr le_rfl)

/-- A time is on or before the right endpoint of the clock level exactly
when its clock value is at most that level. -/
theorem le_strictClockInverse_iff {a : ℝ≥0 → ℝ} (ha : Continuous a) (hm : Monotone a)
    (h0 : a 0 = 0) (hUnbounded : Tendsto a atTop atTop) (v t : ℝ≥0) :
    t ≤ strictClockInverse a v ↔ a t ≤ v := by
  constructor
  · intro h
    exact (hm h).trans_eq (clock_at_strictInverse ha h0 hUnbounded v)
  · intro h
    by_contra! hlt
    obtain ⟨r, hr, hrt⟩ := exists_lt_of_csInf_lt (clock_crossing_nonempty hUnbounded v) hlt
    exact (not_le_of_gt hr) ((hm hrt.le).trans h)

theorem strictClockInverse_lt_iff {a : ℝ≥0 → ℝ} (ha : Continuous a) (hm : Monotone a)
    (h0 : a 0 = 0) (hUnbounded : Tendsto a atTop atTop) (v t : ℝ≥0) :
    strictClockInverse a v < t ↔ (v : ℝ) < a t :=
  lt_iff_lt_of_le_iff_le (le_strictClockInverse_iff ha hm h0 hUnbounded v t)

/-- The inverse identities for the actual time integral hold on one full
measure set, uniformly over levels and physical times. -/
theorem clock_inverse_identities_ae {e : ℂ} {c : ClockData} (hc : FormClock e c) :
    ∀ᵐ w ∂root, (∀ v : ℝ≥0, A e c (tau e c v w) w = v) ∧
      (∀ t v : ℝ≥0, t ≤ tau e c v w ↔ A e c t w ≤ v) := by
  obtain ⟨_, _, _, _, _, _, hpath, hclock, _⟩ := hc
  filter_upwards [hpath, hclock] with w hw hA
  have hcont : Continuous (fun t => A e c t w) := by
    simp only [funext fun t => (hw t).2.1]
    exact (c.clockPath w).continuous
  exact ⟨clock_at_strictInverse hcont hA.2.1 hA.2.2,
    fun t v => le_strictClockInverse_iff hcont hA.1 hA.2.1 hA.2.2 v t⟩

private theorem inverse_isStop {a : RealProcess} (v : ℝ≥0)
    (ha : ∀ r, Measurable[pairPast r] (a r))
    (hcut : ∀ᵐ w ∂root, ∀ t : ℝ≥0, t ≤ strictClockInverse (fun r => a r w) v ↔ a t w ≤ v) :
    IsStop rightPast (fun w => strictClockInverse (fun r => a r w) v) := by
  intro t
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro u
  obtain ⟨D, hD, hdense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let I := D ∩ Ioo t u.val
  have hI : I.Countable := hD.mono inter_subset_left
  let : Countable I := hI.to_subtype
  have hm : MeasurableSet[pairPast u.val] (⋂ r : I, {w | (v : ℝ) < a r.val w}) := by
    apply MeasurableSet.iInter
    intro r
    exact measurableSet_lt measurable_const
      ((ha r.val).mono
        (RelativeDynkin.history.mono r.property.2.2.le) le_rfl)
  apply EventuallyMeasurableSet.congr hm
  filter_upwards [hcut] with w hw
  simp only [mem_ofPred_eq, mem_iInter]
  apply propext
  constructor
  · intro ht r
    have htr : strictClockInverse (fun r => a r w) v < r.val := ht.trans_lt r.property.2.1
    exact lt_of_not_ge (fun hr => (not_le_of_gt htr) ((hw r.val).mpr hr))
  · intro ht
    by_contra! hn
    obtain ⟨r, hrD, hr⟩ := hdense.exists_between (lt_min hn u.property)
    have hru : r < u.val := hr.2.trans_le (min_le_right _ _)
    have hrτ : r ≤ strictClockInverse (fun r => a r w) v := hr.2.le.trans (min_le_left _ _)
    exact (not_lt_of_ge ((hw r).mp hrτ)) (ht ⟨r, hrD, hr.1, hru⟩)

/-- The strict inverse of the actual clock is a stopping time in the
right-continuous completed history. -/
theorem tau_isStop {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) (v : ℝ≥0) : IsStop rightPast (tau e c v) :=
  inverse_isStop v (RootedMixedBracket.timeDensity_history hb.1.1)
    ((clock_inverse_identities_ae hc).mono fun _ hw t => hw.2 t v)

/-- A deterministic physical time gives a stopped clock value in the
inverse-time history. This includes equality at a flat level. -/
theorem clock_sublevel_stoppedEvent {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) (t v : ℝ≥0) :
    StoppedEvent rightPast (tau e c v) {w | A e c t w ≤ v} := by
  have hA : MeasurableSet[pairPast t] {w | A e c t w ≤ (v : ℝ)} :=
    measurableSet_le (RootedMixedBracket.timeDensity_history hb.1.1 t)
      (measurable_const (a := (v : ℝ)))
  refine ⟨RelativeDynkin.history.le t _ hA, fun r => ?_⟩
  by_cases hr : t ≤ r
  · have hAt : MeasurableSet[rightPast r] {w | A e c t w ≤ (v : ℝ)} :=
      pairPast_le_rightPast r _ (RelativeDynkin.history.mono hr _ hA)
    exact hAt.inter (tau_isStop hc hb v r)
  · apply rightPast_null
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [clock_inverse_identities_ae hc] with w hw
    rintro ⟨h, hτ⟩
    exact hr (((hw.2 t v).mpr h).trans hτ)

/-- The actual clock has the deterministic first moment used for truncation. -/
theorem integral_clock_eq {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) (t : ℝ≥0) :
    (∫ w, A e c t w ∂rootCompleted) = (t : ℝ) * d := by
  have h := RootedMixedBracket.integral_timeDensity hb.1.1 hb.1.2.1 t
  rw [hc.2.2.2.2.2.2.2.2] at h
  exact h

/-- Constancy on the clock fibres is sufficient for a continuous time change,
even if the strict inverse itself jumps across flat intervals. -/
theorem continuous_comp_strictClockInverse {a : ℝ≥0 → ℝ} (ha : Continuous a)
    (hm : Monotone a) (h0 : a 0 = 0) (hUnbounded : Tendsto a atTop atTop)
    {m : ℝ≥0 → ℝ} (hmCont : Continuous m)
    (hflat : ∀ s t : ℝ≥0, a s = a t → m s = m t) :
    Continuous (fun v => m (strictClockInverse a v)) := by
  have hn (t : ℝ≥0) : 0 ≤ a t := by rw [← h0]; exact hm (show 0 ≤ t from bot_le)
  let α : ℝ≥0 → ℝ≥0 := fun t => (a t).toNNReal
  have hα : Continuous α := continuous_real_toNNReal.comp ha
  have hsurj : Function.Surjective α := by
    intro v
    refine ⟨strictClockInverse a v, ?_⟩
    simp [α, clock_at_strictInverse ha h0 hUnbounded v]
  have hp : IsProperMap α := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hα, fun {C} hC => ?_⟩
    obtain ⟨v, hv⟩ := hC.bddAbove
    refine (isCompact_Icc (a := (0 : ℝ≥0)) (b := strictClockInverse a v)).of_isClosed_subset
      (hC.isClosed.preimage hα) ?_
    intro t ht
    refine ⟨bot_le, (le_strictClockInverse_iff ha hm h0 hUnbounded v t).mpr ?_⟩
    have h : α t ≤ v := hv (show α t ∈ C from ht)
    simpa only [α, NNReal.coe_le_coe.symm, Real.coe_toNNReal _ (hn t)] using h
  apply (hp.isClosedMap.isQuotientMap hα hsurj).continuous_iff.mpr
  convert hmCont using 1
  ext t
  apply hflat
  rw [clock_at_strictInverse ha h0 hUnbounded]
  exact Real.coe_toNNReal _ (hn t)

/-- An event-tested martingale survives the right continuation whenever its
right limits can be passed under the integral by a local horizon bound. -/
theorem martingale_rightFiltration_of_dominated {Z : RealProcess}
    (hZ : PairMartingale Z)
    (hC : ∀ᵐ w ∂rootCompleted, ∀ s : ℝ≥0, ContinuousWithinAt (fun r => Z r w) (Ioi s) s)
    (hbound : ∀ H : ℝ≥0, ∃ V : JointPath → ℝ, Integrable V rootCompleted ∧
      ∀ᵐ w ∂rootCompleted, ∀ r ≤ H, ‖Z r w‖ ≤ V w) :
    Martingale Z rightFiltration rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  have hm (r : ℝ≥0) : Measurable[rightFiltration r] (Z r) := by
    rw [rightFiltration_apply]
    exact (hZ.1 r).1.mono (pairPast_le_rightPast r) le_rfl
  refine ⟨fun r => (hm r).stronglyMeasurable, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (rightFiltration.le s) (hZ.1 t).2
    (fun _ _ _ => (hZ.1 s).2.integrableOn) (fun U hU _ => ?_)
    (hm s).stronglyMeasurable.aestronglyMeasurable).symm
  obtain hlt | rfl := hst.lt_or_eq
  · obtain ⟨V, hV, hVZ⟩ := hbound t
    have hrU (r : ℝ≥0) (hsr : s < r) : MeasurableSet[pairPast r] U :=
      MeasurableSpace.measurableSet_iInf.mp (rightFiltration_apply s ▸ hU) ⟨r, hsr⟩
    have hei : ∀ᶠ r in 𝓝[>] s, r ∈ Ioo s t := Ioo_mem_nhdsGT hlt
    have hlim := tendsto_integral_filter_of_dominated_convergence
      (μ := rootCompleted.restrict U) (F := Z) (f := Z s) V
      (Eventually.of_forall fun r => (hZ.1 r).2.integrableOn.aestronglyMeasurable)
      (hei.mono fun r hr => ae_restrict_of_ae (hVZ.mono fun w hw => hw r hr.2.le))
      hV.integrableOn (ae_restrict_of_ae (hC.mono fun w hw => hw s))
    have heq : (fun r => ∫ w in U, Z r w ∂rootCompleted) =ᶠ[𝓝[>] s]
        (fun _ => ∫ w in U, Z t w ∂rootCompleted) :=
      hei.mono fun r hr => (hZ.2 r t hr.2.le U (hrU r hr.1)).symm
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' heq.symm)
  · rfl

private theorem completion_forget_map :
    @Measure.map JointPath JointPath (ambient root) ContinuousMap.measurableSpace
      id rootCompleted = root := by
  have hi : Measurable[ambient root] (id : JointPath → JointPath) :=
    measurable_id'' le_eventuallyMeasurableSpace
  apply @Measure.ext JointPath ContinuousMap.measurableSpace
  intro U hU
  exact (@Measure.map_apply JointPath JointPath (ambient root)
    ContinuousMap.measurableSpace rootCompleted id hi U hU).trans rfl

private theorem completion_forget_preserving :
    @MeasurePreserving JointPath JointPath (ambient root) ContinuousMap.measurableSpace
      id rootCompleted root :=
  @MeasurePreserving.mk JointPath JointPath (ambient root) ContinuousMap.measurableSpace
    id rootCompleted root (measurable_id'' le_eventuallyMeasurableSpace) completion_forget_map

private theorem completion_forget_ae :
    @AEMeasurable JointPath JointPath ContinuousMap.measurableSpace (ambient root)
      id rootCompleted :=
  ⟨id, measurable_id'' le_eventuallyMeasurableSpace, EventuallyEq.rfl⟩

private theorem norm_martPath_le_sup (c : ClockData) {r T : ℝ≥0} (hr : r ≤ T)
    (w : JointPath) : ‖M c r w‖ ≤ IntervalSup c.martPath 0 T w := by
  rw [Real.norm_eq_abs]
  exact le_csSup
    ((isCompact_Icc.image ((c.martPath w).continuous.abs)).bddAbove)
    (mem_image_of_mem _ ⟨bot_le, hr⟩)

private theorem martPath_sup_memLp {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (T : ℝ≥0) : MemLp (IntervalSup c.martPath 0 T) 2 rootCompleted :=
  ((RelativeDynkin.continuous_martingale_maximal hc.2.2.2.2.2.1 hc.2.2.2.1
    (Eventually.of_forall fun _ _ => rfl) T).1).comp_measurePreserving completion_forget_preserving

private theorem clock_compensated_continuous_ae {e : ℂ} {c : ClockData} (hc : FormClock e c) :
    ∀ᵐ w ∂rootCompleted, Continuous (fun t => (M c t w)^2 - A e c t w) := by
  obtain ⟨_, _, _, _, _, _, hpath, _, _⟩ := hc
  filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from hpath] with w hw
  have hEq : (fun t => M c t w ^ 2 - A e c t w) =
      ((c.martPath w : ℝ≥0 → ℝ)^2 - (c.clockPath w : ℝ≥0 → ℝ)) := by
    funext t
    exact congrArg ((M c t w)^2 - ·) ((hw t).2.1)
  rw [hEq]
  exact ((c.martPath w).continuous.pow 2).sub (c.clockPath w).continuous

private theorem compensated_horizon {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) (T : ℝ≥0) :
    Integrable (fun w => (IntervalSup c.martPath 0 T w)^2 + A e c T w) rootCompleted ∧
      ∀ᵐ w ∂rootCompleted, ∀ r ≤ T,
        ‖(M c r w)^2 - A e c r w‖ ≤ (IntervalSup c.martPath 0 T w)^2 + A e c T w := by
  have hclock := hc.2.2.2.2.2.2.2.1
  refine ⟨(martPath_sup_memLp hc T).integrable_sq.add
    (RootedMixedBracket.timeDensity_integrable hb.1.1 hb.1.2.1 T), ?_⟩
  filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from hclock] with w hw r hr
  have hA0 : 0 ≤ A e c r w := by rw [← hw.2.1]; exact hw.1 bot_le
  calc
    ‖(M c r w)^2 - A e c r w‖ ≤ ‖(M c r w)^2‖ + ‖A e c r w‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_pow, Real.norm_of_nonneg hA0]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_martPath_le_sup c hr w) 2)
        (hw.1 hr)

/-- The physical martingale and its compensated square are martingales in the
completed right-continuous pair filtration. -/
theorem formClock_right_martingales {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) :
    Martingale (M c) rightFiltration rootCompleted ∧
    Martingale (fun t w => (M c t w)^2 - A e c t w) rightFiltration rootCompleted := by
  have hM := hc.2.2.2.2.2.1
  constructor
  · apply martingale_rightFiltration_of_dominated hM.1
      (Eventually.of_forall fun w t => (c.martPath w).continuous.continuousWithinAt)
    intro T
    exact ⟨_, (martPath_sup_memLp hc T).integrable (by norm_num),
      .of_forall fun w r hr => norm_martPath_le_sup c hr w⟩
  · apply martingale_rightFiltration_of_dominated
    · simpa only [A, pow_two] using hb.1.2.2.2
    · exact (clock_compensated_continuous_ae hc).mono fun _ h _ => h.continuousWithinAt
    · exact fun T => ⟨_, compensated_horizon hc hb T⟩

theorem isStoppingTime_coe_rightFiltration {σ : JointPath → ℝ≥0}
    (hσ : IsStop rightPast σ) :
    IsStoppingTime rightFiltration (fun w => (σ w : WithTop ℝ≥0)) := by
  intro t
  rw [rightFiltration_apply]
  simpa only [WithTop.coe_le_coe] using hσ t

private theorem rightFiltration_null (t : ℝ≥0) (U : Set JointPath)
    (hU : rootCompleted U = 0) : MeasurableSet[rightFiltration t] U := by
  rw [rightFiltration_apply]
  exact rightPast_null t hU

private theorem prog_martPath {e : ℂ} {c : ClockData} (hc : FormClock e c) :
    IsStronglyProgressive rightFiltration (M c) :=
  (Ginibre.Dirichlet.AugmentedFiltration.progressive_of_adapted_rightContinuous
    (fun t => by
      rw [rightFiltration_apply]
      exact (hc.2.2.2.2.2.1.1.1 t).1.mono (pairPast_le_rightPast t) le_rfl)
    (fun w => (c.martPath w).continuous.isRightContinuous)).isStronglyProgressive

private theorem stoppedValue_coe_time (Z : RealProcess) (η : JointPath → ℝ≥0) :
    stoppedValue Z (fun w => (η w : WithTop ℝ≥0)) = fun w => Z (η w) w := by
  funext w
  change Z ((η w : WithTop ℝ≥0).untopA) w = _
  rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]
  rfl

private theorem bounded_stopped_isometry {Ω : Type*} {m : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 m} {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z C : ℝ≥0 → Ω → ℝ}
    (hZ : Martingale Z F μ) (hC : Martingale (fun t w => (Z t w)^2 - C t w) F μ)
    (hNull : ∀ t : ℝ≥0, ∀ U : Set Ω, μ U = 0 → MeasurableSet[F t] U)
    (hCont : ∀ w, Continuous (fun t => Z t w))
    (hContC : ∀ᵐ w ∂μ, Continuous (fun t => (Z t w)^2 - C t w))
    (T : ℝ≥0) {P Q : Ω → ℝ}
    (hP : MemLp P 2 μ) (hPZ : ∀ᵐ w ∂μ, ∀ r ≤ T+1, ‖Z r w‖ ≤ P w)
    (hQint : Integrable Q μ) (hQC : ∀ᵐ w ∂μ, ∀ r ≤ T+1, ‖(Z r w)^2 - C r w‖ ≤ Q w)
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ) (hτ : IsStoppingTime F τ)
    (hστ : σ ≤ τ) (hτT : ∀ w, τ w ≤ ↑T) :
    MemLp (fun w => stoppedValue Z τ w - stoppedValue Z σ w) 2 μ ∧
    (∫ w, (stoppedValue Z τ w - stoppedValue Z σ w)^2 ∂μ) =
      ∫ w, stoppedValue C τ w - stoppedValue C σ w ∂μ := by
  have hProg : IsStronglyProgressive F Z :=
    (Ginibre.Dirichlet.AugmentedFiltration.progressive_of_adapted_rightContinuous
      (fun t => (hZ.stronglyMeasurable t).measurable)
      (fun w => (hCont w).isRightContinuous)).isStronglyProgressive
  let U := stoppedValue (Z) σ
  let V := stoppedValue (Z) τ
  have hU : Measurable[hσ.measurableSpace] U := measurable_stoppedValue hProg hσ
  have hV : Measurable[hτ.measurableSpace] V := measurable_stoppedValue hProg hτ
  have hms := hσ.measurableSpace_le_of_le (fun w => (hστ w).trans (hτT w))
  have hmt := hτ.measurableSpace_le_of_le hτT
  have hU2 : MemLp U 2 μ :=
    hP.of_le (hU.mono hms le_rfl).aestronglyMeasurable (by
      filter_upwards [hPZ] with w hw
      exact (hw _ ((WithTop.untopA_le ((hστ w).trans (hτT w))).trans le_self_add)).trans
        (Real.le_norm_self _))
  have hV2 : MemLp V 2 μ :=
    hP.of_le (hV.mono hmt le_rfl).aestronglyMeasurable (by
      filter_upwards [hPZ] with w hw
      exact (hw _ ((WithTop.untopA_le (hτT w)).trans le_self_add)).trans
        (Real.le_norm_self _))
  have hS := Ginibre.Dirichlet.GeneratorMartingale.bounded_optional_sampling hZ hNull
    (.of_forall hCont) T (hP.integrable (by norm_num)) hPZ hσ hτ hστ hτT
  have hQ := Ginibre.Dirichlet.GeneratorMartingale.bounded_optional_sampling hC hNull
    hContC T hQint hQC hσ hτ hστ hτT
  have hUV : Integrable (U * V) μ := hU2.integrable_mul hV2
  have hcross : (∫ w, U w * V w ∂μ) = ∫ w, (U w)^2 ∂μ := by
    have hco := condExp_mul_of_stronglyMeasurable_left hU.stronglyMeasurable hUV hS.2.1
    have h := integral_congr_ae (hco.trans (hS.2.2.symm.mono fun w hw => by
      change U w * _ = (U w)^2
      rw [hw, pow_two]))
    rw [integral_condExp hms] at h
    exact h
  have hcomp := integral_congr_ae hQ.2.2
  rw [integral_condExp hms] at hcomp
  let aσ := fun w => stoppedValue C σ w
  let aτ := fun w => stoppedValue C τ w
  have hqσ : Integrable (fun w => (U w)^2 - aσ w) μ := by
    exact hQ.1
  have hqτ : Integrable (fun w => (V w)^2 - aτ w) μ := by
    exact hQ.2.1
  have hiσ : Integrable aσ μ :=
    (hU2.integrable_sq.sub hqσ).congr (.of_forall fun w => by simp [aσ])
  have hiτ : Integrable aτ μ :=
    (hV2.integrable_sq.sub hqτ).congr (.of_forall fun w => by simp [aτ])
  change (∫ w, (U w)^2 - aσ w ∂μ) =
    (∫ w, (V w)^2 - aτ w ∂μ) at hcomp
  rw [integral_sub hU2.integrable_sq hiσ, integral_sub hV2.integrable_sq hiτ] at hcomp
  have he : (fun w => (V w - U w)^2) =
      fun w => ((V w)^2 - 2 * (U w * V w)) + (U w)^2 := by
    ext w
    ring
  refine ⟨hV2.sub hU2, ?_⟩
  rw [he, integral_add (f := fun w => (V w)^2 - 2 * (U w * V w))
      (g := fun w => (U w)^2) (hV2.integrable_sq.sub (hUV.const_mul 2)) hU2.integrable_sq,
    integral_sub (f := fun w => (V w)^2) (g := fun w => 2 * (U w * V w))
      hV2.integrable_sq (hUV.const_mul 2), integral_const_mul, hcross,
    integral_sub (f := aτ) (g := aσ) hiτ hiσ]
  linarith only [hcomp]


/-- The physical martingale increments satisfy the bracket isometry between
ordered bounded stopping times in the completed right history. -/
theorem bounded_clock_stops_isometry {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) (T : ℝ≥0) {σ τ : JointPath → ℝ≥0}
    (hσ : IsStop rightPast σ) (hτ : IsStop rightPast τ)
    (hστ : σ ≤ τ) (hτT : ∀ w, τ w ≤ T) :
    MemLp (fun w => M c (τ w) w - M c (σ w) w) 2 rootCompleted ∧
    (∫ w, (M c (τ w) w - M c (σ w) w)^2 ∂rootCompleted) =
      ∫ w, A e c (τ w) w - A e c (σ w) w ∂rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  have hm := formClock_right_martingales hc hb
  have h := bounded_stopped_isometry hm.1 hm.2 rightFiltration_null
    (fun w => (c.martPath w).continuous) (clock_compensated_continuous_ae hc) T
    (martPath_sup_memLp hc (T+1)) (.of_forall fun w _ hr => norm_martPath_le_sup c hr w)
    (compensated_horizon hc hb (T+1)).1 (compensated_horizon hc hb (T+1)).2
    (isStoppingTime_coe_rightFiltration hσ) (isStoppingTime_coe_rightFiltration hτ)
    (fun w => WithTop.coe_le_coe.mpr (hστ w)) (fun w => WithTop.coe_le_coe.mpr (hτT w))
  simpa only [stoppedValue_coe_time] using h

private theorem stop_const (r : ℝ≥0) : IsStop rightPast (fun _ => r) := by
  intro t
  by_cases h : r ≤ t
  · have e : {w : JointPath | r ≤ t} = univ := by simp [h]
    rw [e]
    exact @MeasurableSet.univ JointPath (rightPast t)
  · have e : {w : JointPath | r ≤ t} = ∅ := by simp [h]
    rw [e]
    exact @MeasurableSet.empty JointPath (rightPast t)

private theorem stop_min {σ τ : JointPath → ℝ≥0} (hσ : IsStop rightPast σ)
    (hτ : IsStop rightPast τ) : IsStop rightPast (fun w => min (σ w) (τ w)) := by
  intro t
  simpa only [min_le_iff, ← ofPred_or] using (hσ t).union (hτ t)

private theorem stop_max {σ τ : JointPath → ℝ≥0} (hσ : IsStop rightPast σ)
    (hτ : IsStop rightPast τ) : IsStop rightPast (fun w => max (σ w) (τ w)) := by
  intro t
  simpa only [max_le_iff, ← ofPred_and] using (hσ t).inter (hτ t)

private theorem stop_measurable {σ : JointPath → ℝ≥0} (hσ : IsStop rightPast σ) :
    Measurable[ambient root] σ := by
  let : MeasurableSpace JointPath := ambient root
  apply measurable_of_Iic
  intro t
  exact rightFiltration.le t _ (rightFiltration_apply t ▸ hσ t)

private theorem stoppedClock_measurable_ae {e : ℂ} {c : ClockData} (hc : FormClock e c)
    {σ : JointPath → ℝ≥0} (hσ : IsStop rightPast σ) :
    @AEStronglyMeasurable JointPath ℝ _ (ambient root) (ambient root)
      (fun w => A e c (σ w) w) rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  have hm : Measurable (fun w => c.clockPath w (σ w)) :=
    (by fun_prop : Continuous (fun p : ScalarPath × ℝ≥0 => p.1 p.2)).measurable.comp
      ((hc.2.2.2.2.1.mono le_eventuallyMeasurableSpace le_rfl).prodMk (stop_measurable hσ))
  have hpath := hc.2.2.2.2.2.2.1
  exact hm.aestronglyMeasurable.congr
    ((show ∀ᵐ w ∂rootCompleted, _ from hpath).mono fun w hw => ((hw (σ w)).2.1).symm)

private theorem centeredClock_mono {a : ℝ≥0 → ℝ} (ha : Monotone a) (s : ℝ≥0) :
    Monotone (fun t => a t - a (min t s)) := by
  intro x y hxy
  change a x - a (min x s) ≤ a y - a (min y s)
  by_cases hx : x ≤ s
  · rw [min_eq_left hx, sub_self]
    exact sub_nonneg.mpr (ha (min_le_left _ _))
  · have hx' := (le_of_not_ge hx)
    simpa only [min_eq_right hx', min_eq_right (hx'.trans hxy)] using
      sub_le_sub_right (ha hxy) (a s)

private theorem clock_flat_at_fixed_times {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) (s t : ℝ≥0) (hst : s ≤ t) :
    ∀ᵐ w ∂root, A e c s w = A e c t w → M c s w = M c t w := by
  let : MeasurableSpace JointPath := ambient root
  let C : Set JointPath := {w | A e c s w = A e c t w}
  have hAmeas (r : ℝ≥0) : Measurable[pairPast r] (A e c r) :=
    RootedMixedBracket.timeDensity_history hb.1.1 r
  have hAP (r : ℝ≥0) : Measurable[ambient root] (A e c r) :=
    (hAmeas r).mono (RelativeDynkin.history.le r) le_rfl
  have hC : MeasurableSet C := measurableSet_eq_fun (hAP s) (hAP t)
  let F : JointPath → ℝ := C.indicator (fun w => (M c t w - M c s w)^2)
  have hF : Integrable F rootCompleted :=
    (bounded_clock_stops_isometry hc hb t (stop_const s) (stop_const t)
      (fun _ => hst) (fun _ => le_rfl)).1.integrable_sq.indicator hC
  have hF0 : ∀ w, 0 ≤ F w := fun w => indicator_nonneg (fun _ _ => sq_nonneg _) w
  have hpaths : ∀ᵐ w ∂root, Continuous (fun r => A e c r w) ∧
      Monotone (fun r => A e c r w) ∧ Tendsto (fun r => A e c r w) atTop atTop := by
    filter_upwards [hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1] with w hw hm
    have he : (fun r => A e c r w) = c.clockPath w := funext fun r => (hw r).2.1
    exact ⟨he.symm ▸ (c.clockPath w).continuous, hm.1, hm.2.2⟩
  have hbound (ε : ℝ) (hε : 0 < ε) : ∫ w, F w ∂rootCompleted ≤ ε := by
    let a : RealProcess := fun r w => A e c r w - A e c (min r s) w
    let v := ε.toNNReal
    have hv : (v : ℝ) = ε := Real.coe_toNNReal _ hε.le
    have ha : ∀ r, Measurable[pairPast r] (a r) :=
      fun r => (hAmeas r).sub ((hAmeas (min r s)).mono
        (RelativeDynkin.history.mono (min_le_left _ _)) le_rfl)
    let inv (w : JointPath) := strictClockInverse (fun r => a r w) v
    have hcut : ∀ᵐ w ∂root, ∀ r, r ≤ inv w ↔ a r w ≤ ε := by
      filter_upwards [hpaths] with w hw r
      have hCont : Continuous (fun z => a z w) :=
        hw.1.sub (hw.1.comp (continuous_id.min continuous_const))
      have hzero : a 0 w = 0 := by simp [a]
      have hT : Tendsto (fun z => a z w) atTop atTop := by
        have he : (fun z => A e c z w - A e c s w) =ᶠ[atTop] (fun z => a z w) :=
          (eventually_ge_atTop s).mono fun z hz => by simp [a, min_eq_right hz]
        exact (tendsto_atTop_add_const_right atTop (-A e c s w) hw.2.2).congr'
          (he.mono fun z hz => by simpa only [sub_eq_add_neg] using hz)
      rw [← hv]
      exact le_strictClockInverse_iff hCont (centeredClock_mono hw.2.1 s) hzero hT v r
    have hstop : IsStop rightPast inv :=
      inverse_isStop v ha (hcut.mono fun _ hw r => by rw [hv]; exact hw r)
    let σ (w : JointPath) := min t (max s (inv w))
    have hsstop : IsStop rightPast σ := stop_min (stop_const t) (stop_max (stop_const s) hstop)
    have hs (w : JointPath) : s ≤ σ w := le_min hst (le_max_left _ _)
    have ht (w : JointPath) : σ w ≤ t := min_le_left _ _
    have hσ := bounded_clock_stops_isometry hc hb t (stop_const s) hsstop hs ht
    have hle : ∀ᵐ w ∂rootCompleted, A e c (σ w) w - A e c s w ≤ ε := by
      filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from hcut] with w hw
      have hinv : s ≤ inv w := (hw s).mpr (by simp [a, hε.le])
      have hσinv : σ w ≤ inv w := by simp [σ, max_eq_right hinv]
      have hε' := (hw (σ w)).mp hσinv
      simpa only [a, min_eq_right (hs w)] using hε'
    have hmul : ∀ᵐ w ∂rootCompleted, F w ≤ (M c (σ w) w - M c s w)^2 := by
      filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from hcut] with w hw
      by_cases hmem : w ∈ C
      · have hmem' : A e c s w = A e c t w := hmem
        have hit : t ≤ inv w := (hw t).mpr (by simp [a, min_eq_right hst, ← hmem', hε.le])
        have hEq : σ w = t := min_eq_left (hit.trans (le_max_right _ _))
        simp only [F, indicator_of_mem hmem, hEq, le_refl]
      · simp only [F, indicator_of_notMem hmem]
        exact sq_nonneg _
    have hAi (r : JointPath → ℝ≥0) (hr : IsStop rightPast r) (hrT : ∀ w, r w ≤ t) :
        Integrable (fun w => A e c (r w) w) rootCompleted := by
      refine (RootedMixedBracket.timeDensity_integrable hb.1.1 hb.1.2.1 t).mono'
        (stoppedClock_measurable_ae hc hr) ?_
      filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from hc.2.2.2.2.2.2.2.1] with w hw
      have h0 : 0 ≤ A e c (r w) w := by rw [← hw.2.1]; exact hw.1 bot_le
      rw [Real.norm_of_nonneg h0]
      exact hw.1 (hrT w)
    calc
      _ ≤ ∫ w, (M c (σ w) w - M c s w)^2 ∂rootCompleted :=
        integral_mono_ae hF hσ.1.integrable_sq hmul
      _ = ∫ w, A e c (σ w) w - A e c s w ∂rootCompleted := hσ.2
      _ ≤ ∫ _ : JointPath, ε ∂rootCompleted :=
        integral_mono_ae ((hAi σ hsstop ht).sub (hAi _ (stop_const s) (fun _ => hst)))
          (integrable_const _) hle
      _ = ε := by
        have hOne : rootCompleted univ = 1 := (show root univ = 1 from measure_univ)
        simp [integral_const, measureReal_def, hOne]
  have hzero : ∫ w, F w ∂rootCompleted = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using hbound ε hε)
      (integral_nonneg hF0)
  have hFzero := (integral_eq_zero_iff_of_nonneg hF0 hF).mp hzero
  filter_upwards [show ∀ᵐ w ∂root, F w = 0 from hFzero] with w hw hEq
  have hmem : w ∈ C := hEq
  have hsub : M c t w - M c s w = 0 := by
    have hsq : (M c t w - M c s w)^2 = 0 := by simpa [F, hmem] using hw
    simpa using hsq
  exact (sub_eq_zero.mp hsub).symm

/-- The martingale is constant on every clock fibre, on one common
full-measure set. The countable dense interval tests include the endpoints by
continuity. -/
theorem clock_fibreConstancy_ae {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) :
    ∀ᵐ w ∂root, ∀ s t : ℝ≥0, A e c s w = A e c t w → M c s w = M c t w := by
  obtain ⟨D, hD, hDense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let : Countable D := hD.to_subtype
  have hFixed (s t : D) : ∀ᵐ w ∂root, A e c s.val w = A e c t.val w →
      M c s.val w = M c t.val w := by
    rcases le_total s.val t.val with h | h
    · exact clock_flat_at_fixed_times hc hb _ _ h
    · exact (clock_flat_at_fixed_times hc hb _ _ h).mono fun _ hw hEq => (hw hEq.symm).symm
  have hCount : ∀ᵐ w ∂root, ∀ s t : D, A e c s.val w = A e c t.val w →
      M c s.val w = M c t.val w :=
    ae_all_iff.mpr fun s => ae_all_iff.mpr fun t => hFixed s t
  filter_upwards [hCount, hc.2.2.2.2.2.2.2.1] with w hw hA
  have hordered (s t : ℝ≥0) (hst : s < t) (hEq : A e c s w = A e c t w) :
      M c s w = M c t w := by
    obtain ⟨r, hrD, hr⟩ := hDense.exists_between hst
    let L : Set ℝ≥0 := {x | M c x w = M c r w}
    have hL : IsClosed L := isClosed_eq (c.martPath w).continuous continuous_const
    have hsub : D ∩ Ioo s t ⊆ L := by
      intro x hx
      have hclock (a : ℝ≥0) (ha : a ∈ Ioo s t) : A e c a w = A e c s w :=
        ((hA.1 ha.2.le).trans_eq hEq.symm).antisymm (hA.1 ha.1.le)
      exact hw ⟨x, hx.1⟩ ⟨r, hrD⟩ ((hclock x hx.2).trans (hclock r hr).symm)
    have hfull : Icc s t ⊆ L := by
      rw [← closure_Ioo hst.ne]
      exact (closure_mono (hDense.open_subset_closure_inter isOpen_Ioo)).trans
        (closure_minimal (closure_minimal (inter_comm D (Ioo s t) ▸ hsub) hL) hL)
    exact (hfull ⟨le_rfl, hst.le⟩).trans (hfull ⟨hst.le, le_rfl⟩).symm
  intro s t hEq
  rcases lt_trichotomy s t with h | rfl | h
  · exact hordered s t h hEq
  · rfl
  · exact (hordered t s h hEq.symm).symm

private theorem lp_norm_sq_eq {u : Lp ℝ 2 rootCompleted} {f : JointPath → ℝ}
    (h : u =ᵐ[rootCompleted] f) :
    ‖u‖^2 = ∫ w, (f w)^2 ∂rootCompleted := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (h.mono fun _ hw => by simp only [Real.inner_apply, hw, pow_two])

private theorem eventually_min_nat (t : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop, min t (n : ℝ≥0) = t :=
  ((tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually_ge_atTop t).mono
    (fun _ h => min_eq_left h)

private theorem stoppedMart_truncation_L2 {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) {σ : JointPath → ℝ≥0} (hσ : IsStop rightPast σ)
    (hi : Integrable (fun w => A e c (σ w) w) rootCompleted) :
    ∃ f : ℕ → Lp ℝ 2 rootCompleted, ∃ v : Lp ℝ 2 rootCompleted,
      (∀ n, f n =ᵐ[rootCompleted] fun w => M c (min (σ w) (n : ℝ≥0)) w) ∧
      v =ᵐ[rootCompleted] (fun w => M c (σ w) w) ∧ Tendsto f atTop (𝓝 v) := by
  let : MeasurableSpace JointPath := ambient root
  let σn (n : ℕ) (w : JointPath) : ℝ≥0 := min (σ w) (n : ℝ≥0)
  let a (n : ℕ) (w : JointPath) := A e c (σn n w) w
  let j (n : ℕ) := ∫ w, a n w ∂rootCompleted
  let J := ∫ w, A e c (σ w) w ∂rootCompleted
  have hstop (n : ℕ) : IsStop rightPast (σn n) := stop_min hσ (stop_const _)
  have hclock := (show ∀ᵐ w ∂rootCompleted, _ from hc.2.2.2.2.2.2.2.1)
  have hdom : ∀ n, ∀ᵐ w ∂rootCompleted, |a n w| ≤ A e c (σ w) w := by
    intro n
    filter_upwards [hclock] with w hw
    have hn : 0 ≤ a n w := by rw [← hw.2.1]; exact hw.1 bot_le
    rw [abs_of_nonneg hn]
    exact hw.1 (min_le_left _ _)
  have ha (n : ℕ) := stoppedClock_measurable_ae hc (hstop n)
  have hia (n : ℕ) : Integrable (a n) rootCompleted :=
    hi.mono' (ha n) (by simpa only [Real.norm_eq_abs] using hdom n)
  have hj : Tendsto j atTop (𝓝 J) := by
    apply tendsto_integral_of_dominated_convergence (μ := rootCompleted) _ ha hi
    · simpa only [Real.norm_eq_abs] using hdom
    · exact Eventually.of_forall fun w => tendsto_const_nhds.congr'
        ((eventually_min_nat (σ w)).mono fun n hn => by simp [σn, hn])
  have hle (n : ℕ) : j n ≤ J := by
    apply integral_mono_ae (hia n) hi
    filter_upwards [hclock] with w hw
    exact hw.1 (min_le_left _ _)
  have hM0 : ∀ᵐ w ∂rootCompleted, M c 0 w = 0 :=
    hc.2.2.2.2.2.1.2.2.mono fun _ hw => hw.1
  have hmem (n : ℕ) : MemLp (fun w => M c (σn n w) w) 2 rootCompleted :=
    MemLp.ae_eq (hM0.mono fun w hw => by rw [hw, sub_zero])
      (bounded_clock_stops_isometry hc hb n (stop_const 0) (hstop n)
        (fun _ => bot_le) (fun _ => min_le_right _ _)).1
  let f (n : ℕ) := (hmem n).toLp _
  have hf (n : ℕ) : f n =ᵐ[rootCompleted] fun w => M c (σn n w) w :=
    (hmem n).coeFn_toLp
  have hdist (n m : ℕ) (hnm : n ≤ m) : dist (f m) (f n)^2 = j m - j n := by
    have hs : σn n ≤ σn m := fun w => min_le_min_left _ (by exact_mod_cast hnm)
    have hdiff : f m - f n =ᵐ[rootCompleted]
        fun w => M c (σn m w) w - M c (σn n w) w :=
      (Lp.coeFn_sub (f m) (f n)).trans ((hf m).sub (hf n))
    rw [dist_eq_norm, lp_norm_sq_eq hdiff,
      (bounded_clock_stops_isometry hc hb m (hstop n) (hstop m) hs
        (fun _ => min_le_right _ _)).2]
    exact integral_sub (hia m) (hia n)
  have hC : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have he : ∀ᶠ n in atTop, J - ε^2 < j n :=
      hj.eventually (lt_mem_nhds (sub_lt_self J (sq_pos_of_pos hε)))
    obtain ⟨N, hN⟩ := eventually_atTop.mp he
    have hordered (n m : ℕ) (hn : N ≤ n) (hnm : n ≤ m) : dist (f m) (f n) < ε := by
      have h := hdist n m hnm
      nlinarith [hN n hn, hle m, dist_nonneg (x := f m) (y := f n)]
    refine ⟨N, ?_⟩
    intro n hn m hm
    rcases le_total n m with h | h
    · rw [dist_comm]
      exact hordered n m hn h
    · exact hordered m n hm h
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨f, v, hf, ?_, hv⟩
  have hconv := tendstoInMeasure_of_tendsto_Lp hv
  have hPt : ∀ᵐ w ∂rootCompleted,
      Tendsto (fun n : ℕ => M c (σn n w) w) atTop (𝓝 (M c (σ w) w)) :=
    Eventually.of_forall fun w => tendsto_const_nhds.congr'
      ((eventually_min_nat (σ w)).mono fun n hn => by simp [σn, hn])
  have hPt' := tendstoInMeasure_of_tendsto_ae (fun n => (hmem n).aestronglyMeasurable) hPt
  exact tendstoInMeasure_ae_unique (hconv.congr_left hf) hPt'

/-- The stopped isometry extends to finite stops with integrable stopped
clock. Truncation converges in the physical (L^2) space. -/
theorem clock_stops_isometry {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) {σ τ : JointPath → ℝ≥0}
    (hσ : IsStop rightPast σ) (hτ : IsStop rightPast τ) (hστ : σ ≤ τ)
    (hi : Integrable (fun w => A e c (τ w) w) rootCompleted) :
    MemLp (fun w => M c (τ w) w - M c (σ w) w) 2 rootCompleted ∧
    (∫ w, (M c (τ w) w - M c (σ w) w)^2 ∂rootCompleted) =
      ∫ w, A e c (τ w) w - A e c (σ w) w ∂rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  have hclock := (show ∀ᵐ w ∂rootCompleted, _ from hc.2.2.2.2.2.2.2.1)
  have hσi : Integrable (fun w => A e c (σ w) w) rootCompleted := by
    refine hi.mono' (stoppedClock_measurable_ae hc hσ) ?_
    filter_upwards [hclock] with w hw
    have hn : 0 ≤ A e c (σ w) w := by rw [← hw.2.1]; exact hw.1 bot_le
    rw [Real.norm_of_nonneg hn]
    exact hw.1 (hστ w)
  obtain ⟨f, u, hf, hu, hfu⟩ := stoppedMart_truncation_L2 hc hb hσ hσi
  obtain ⟨k, v, hk, hv, hkv⟩ := stoppedMart_truncation_L2 hc hb hτ hi
  have hfinal : v - u =ᵐ[rootCompleted] fun w => M c (τ w) w - M c (σ w) w :=
    (Lp.coeFn_sub v u).trans (hv.sub hu)
  have hL : MemLp (⇑(v - u)) 2 rootCompleted := MeasureTheory.Lp.memLp (v - u)
  refine ⟨MemLp.ae_eq hfinal hL, ?_⟩
  let fClock (n : ℕ) (w : JointPath) :=
    A e c (min (τ w) (n : ℝ≥0)) w - A e c (min (σ w) (n : ℝ≥0)) w
  have hmatch (n : ℕ) : ‖k n - f n‖^2 = ∫ w, fClock n w ∂rootCompleted := by
    have hcoe : k n - f n =ᵐ[rootCompleted] (fun w =>
        M c (min (τ w) (n : ℝ≥0)) w - M c (min (σ w) (n : ℝ≥0)) w) :=
      (Lp.coeFn_sub (k n) (f n)).trans ((hk n).sub (hf n))
    rw [lp_norm_sq_eq hcoe]
    exact (bounded_clock_stops_isometry hc hb n (stop_min hσ (stop_const _))
      (stop_min hτ (stop_const _)) (fun w => min_le_min_right _ (hστ w))
      (fun _ => min_le_right _ _)).2
  have hlim : Tendsto (fun n => ∫ w, fClock n w ∂rootCompleted) atTop
      (𝓝 (∫ w, A e c (τ w) w - A e c (σ w) w ∂rootCompleted)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hi (fun n => ?_) ?_
    · exact (stoppedClock_measurable_ae hc (stop_min hτ (stop_const _))).sub
        (stoppedClock_measurable_ae hc (stop_min hσ (stop_const _)))
    · filter_upwards [hclock] with w hw
      have hn : 0 ≤ fClock n w := sub_nonneg.mpr (hw.1 (min_le_min_right _ (hστ w)))
      have hσn : 0 ≤ A e c (min (σ w) (n : ℝ≥0)) w := by
        rw [← hw.2.1]
        exact hw.1 bot_le
      rw [Real.norm_of_nonneg hn]
      exact (sub_le_self _ hσn).trans (hw.1 (min_le_left _ _))
    · refine Eventually.of_forall fun w => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_min_nat (σ w), eventually_min_nat (τ w)] with n hn hm
      simp only [fClock, hn, hm]
  rw [← lp_norm_sq_eq hfinal]
  exact tendsto_nhds_unique ((hkv.sub hfu).norm.pow 2)
    (hlim.congr (fun n => (hmatch n).symm))

private theorem raw_memLp_of_completion {f : JointPath → ℝ} (hf : Measurable f)
    (hL : MemLp f 2 rootCompleted) : MemLp f 2 root := by
  let P := @Measure.map JointPath JointPath (ambient root) ContinuousMap.measurableSpace
    id rootCompleted
  have hp : P = root := completion_forget_map
  have hm : @AEStronglyMeasurable JointPath ℝ _ ContinuousMap.measurableSpace
      ContinuousMap.measurableSpace f P := by rw [hp]; exact hf.aestronglyMeasurable
  have h := (@memLp_map_measure_iff JointPath (ambient root) 2 rootCompleted ℝ _ _
    JointPath ContinuousMap.measurableSpace id f hm
    completion_forget_ae).mpr hL
  change MemLp f 2 P at h
  rwa [hp] at h

private theorem integral_completion_forget {f : JointPath → ℝ} (hf : Measurable f) :
    (∫ w, f w ∂rootCompleted) = ∫ w, f w ∂root := by
  let P := @Measure.map JointPath JointPath (ambient root) ContinuousMap.measurableSpace
    id rootCompleted
  have hp : P = root := completion_forget_map
  have hm : @AEStronglyMeasurable JointPath ℝ _ ContinuousMap.measurableSpace
      ContinuousMap.measurableSpace f P := by rw [hp]; exact hf.aestronglyMeasurable
  have h := (@integral_map JointPath ℝ _ _ (ambient root) rootCompleted JointPath
    ContinuousMap.measurableSpace id completion_forget_ae f hm).symm
  calc
    _ = ∫ w, f w ∂P := h
    _ = _ := by rw [hp]

/-- Comparison with the time-changed coordinate at a deterministic clock
level, using the path and stopping-time fields alone. -/
theorem dds_path_optional_isometry {e : ℂ} {c : ClockData} {B : JointPath → ScalarPath}
    (hc : FormClock e c) (hb : ContinuousBrackets e c) (hd : DDSPath e c B)
    (t v : ℝ≥0) :
    MemLp (fun w => M c t w - B w v) 2 root ∧
      (∫ w, (M c t w - B w v)^2 ∂root) = ∫ w, |A e c t w - (v : ℝ)| ∂root := by
  let σ (w : JointPath) := min t (tau e c v w)
  let τ (w : JointPath) := max t (tau e c v w)
  have ht := hd.2.1 v
  have hpath := hd.2.2.1
  have hmono := hc.2.2.2.2.2.2.2.1
  have hclockMax : (fun w => A e c (τ w) w) =ᵐ[rootCompleted]
      fun w => max (A e c t w) (v : ℝ) := by
    filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from hmono,
      show ∀ᵐ w ∂rootCompleted, _ from hpath] with w hw hbw
    change A e c (max t (tau e c v w)) w = _
    rw [hw.1.map_max, (hbw.2.1 v).1]
  have hAv := RootedMixedBracket.timeDensity_integrable hb.1.1 hb.1.2.1 t
  have hi : Integrable (fun w => A e c (τ w) w) rootCompleted :=
    (hAv.sup (integrable_const (v : ℝ))).congr hclockMax.symm
  obtain ⟨hMem, hEq⟩ := clock_stops_isometry hc hb (stop_min (stop_const t) ht)
    (stop_max (stop_const t) ht) (fun w => (min_le_left _ _).trans (le_max_left _ _)) hi
  have hAbs : (fun w => |M c t w - B w v|) =ᵐ[rootCompleted]
      fun w => |M c (τ w) w - M c (σ w) w| := by
    filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from hpath] with w hw
    rw [(hw.2.1 v).2]
    rcases le_total t (tau e c v w) with h | h
    · simpa only [τ, σ, min_eq_left h, max_eq_right h] using
        abs_sub_comm (M c t w) (M c (tau e c v w) w)
    · simp only [τ, σ, min_eq_right h, max_eq_left h]
  have hRaw : Measurable (fun w => M c t w - B w v) :=
    ((ContinuousMap.measurable_eval t).comp hc.2.2.2.1).sub
      ((ContinuousMap.measurable_eval v).comp hd.1)
  have hL : MemLp (fun w => M c t w - B w v) 2 rootCompleted := by
    refine hMem.of_le (hRaw.mono le_eventuallyMeasurableSpace le_rfl).aestronglyMeasurable ?_
    exact hAbs.mono fun w hw => by simpa only [Real.norm_eq_abs] using hw.le
  refine ⟨raw_memLp_of_completion hRaw hL, ?_⟩
  have hsquare : (fun w => (M c t w - B w v)^2) =ᵐ[rootCompleted]
      fun w => (M c (τ w) w - M c (σ w) w)^2 :=
    hAbs.mono fun w hw => by
      change (M c t w - B w v)^2 = (M c (τ w) w - M c (σ w) w)^2
      exact (sq_abs _).symm.trans ((congrArg (· ^ 2 : ℝ → ℝ) hw).trans (sq_abs _))
  have hclock : (fun w => A e c (τ w) w - A e c (σ w) w) =ᵐ[rootCompleted]
      fun w => |A e c t w - (v : ℝ)| := by
    filter_upwards [hclockMax, show ∀ᵐ w ∂rootCompleted, _ from hmono,
      show ∀ᵐ w ∂rootCompleted, _ from hpath] with w hmax hw hbw
    change A e c (τ w) w - A e c (min t (tau e c v w)) w = _
    rw [hmax, hw.1.map_min, (hbw.2.1 v).1, max_sub_min_eq_abs, abs_sub_comm]
  have hclockRaw : (fun w => |A e c t w - (v : ℝ)|) =ᵐ[root]
      fun w => |c.clockPath w t - (v : ℝ)| :=
    hc.2.2.2.2.2.2.1.mono fun w hw => congrArg (fun x : ℝ => |x - (v : ℝ)|) ((hw t).2.1)
  have hmeas : Measurable (fun w => |c.clockPath w t - (v : ℝ)|) :=
    (((ContinuousMap.measurable_eval t).comp hc.2.2.2.2.1).sub measurable_const).abs
  rw [← integral_completion_forget (hRaw.pow_const 2), integral_congr_ae hsquare, hEq,
    integral_congr_ae hclock, integral_congr_ae (show _ =ᵐ[rootCompleted] _ from hclockRaw),
    integral_completion_forget hmeas, ← integral_congr_ae hclockRaw]

/-- Optional isometry in exactly the accepted DDS contract. -/
theorem dds_optional_isometry : DDSOptionalIsometry :=
  fun _ _ _ hc hb hd => dds_path_optional_isometry hc hb
    ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1⟩

/-- Remaining identification of the time-changed increments as Gaussian on
each event of the actual stopped right history. -/
def DDSGaussianIncrementsOpen : Prop :=
  ∀ (e : ℂ) (c : ClockData) (B : JointPath → ScalarPath),
    FormClock e c → ContinuousBrackets e c → DDSPath e c B →
    ∀ s t : ℝ≥0, s ≤ t → ∀ U : Set JointPath,
    StoppedEvent rightPast (tau e c s) U →
    @Measure.map JointPath ℝ (ambient root) _ (fun w => B w t - B w s) (rootCompleted.restrict U) =
      rootCompleted U • ProbabilityTheory.gaussianReal 0 (t-s)

private theorem stoppedEvent_timeChange {e : ℂ} {c : ClockData} (hc : FormClock e c)
    {v : ℝ≥0} (hv : IsStop rightPast (tau e c v)) {B : JointPath → ScalarPath}
    (hm : Measurable B) (hpath : (fun w => B w v) =ᵐ[root] fun w => M c (tau e c v w) w)
    {U : Set ℝ} (hU : MeasurableSet U) :
    StoppedEvent rightPast (tau e c v) ((fun w => B w v) ⁻¹' U) := by
  refine ⟨le_eventuallyMeasurableSpace _ ((ContinuousMap.measurable_eval v).comp hm hU), ?_⟩
  intro t
  have hstop := isStoppingTime_coe_rightFiltration hv
  have h := measurableSet_preimage_stoppedValue_inter (prog_martPath hc) hstop hU t
  rw [rightFiltration_apply, stoppedValue_coe_time] at h
  simp only [WithTop.coe_le_coe] at h
  have he : ((fun w => B w v) ⁻¹' U ∩ {w | tau e c v w ≤ t}) =ᵐ[root]
      ((fun w => M c (tau e c v w) w) ⁻¹' U ∩ {w | tau e c v w ≤ t}) :=
    hpath.mono fun w hw => by simp only [mem_inter_iff, mem_preimage, hw]
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro r
  exact EventuallyMeasurableSet.congr (MeasurableSpace.measurableSet_iInf.mp h r) he

/-- A Borel continuous path for the actual inverse-clock coupling. One
full-measure set carries all path identities, including over flat levels. -/
theorem dds_path_exists {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) : ∃ B : JointPath → ScalarPath, DDSPath e c B := by
  classical
  let good (w : JointPath) :=
    (∀ t : ℝ≥0, A e c t w = c.clockPath w t) ∧
    Monotone (fun t => A e c t w) ∧ A e c 0 w = 0 ∧
    Tendsto (fun t => A e c t w) atTop atTop ∧ M c 0 w = 0 ∧
    ∀ s t : ℝ≥0, A e c s w = A e c t w → M c s w = M c t w
  have hgood : ∀ᵐ w ∂root, good w := by
    filter_upwards [hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.1.2.2,
      clock_fibreConstancy_ae hc hb] with w hw ha hm hf
    exact ⟨fun t => (hw t).2.1, ha.1, ha.2.1, ha.2.2, hm.1, hf⟩
  let S := (toMeasurable root {w : JointPath | ¬ good w})ᶜ
  have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hSfull : ∀ᵐ w ∂root, w ∈ S := by
    apply ae_iff.mpr
    simpa only [S, mem_compl_iff, not_not, ofPred_mem_eq, measure_toMeasurable] using ae_iff.mp hgood
  have hg (w : JointPath) (hw : w ∈ S) : good w :=
    not_not.mp fun h => hw (subset_toMeasurable root _ h)
  have hcontA (w : JointPath) (hw : w ∈ S) : Continuous (fun t => A e c t w) := by
    rw [funext (hg w hw).1]
    exact (c.clockPath w).continuous
  let B (w : JointPath) : ScalarPath :=
    if hw : w ∈ S then
      ⟨fun v => M c (tau e c v w) w,
        continuous_comp_strictClockInverse (hcontA w hw) (hg w hw).2.1 (hg w hw).2.2.1
          (hg w hw).2.2.2.1 (c.martPath w).continuous (hg w hw).2.2.2.2.2⟩
    else 0
  have hB (w : JointPath) (hw : w ∈ S) (v : ℝ≥0) : B w v = M c (tau e c v w) w := by
    simp only [B, dite_eq_left hw]
    rfl
  have ht (v : ℝ≥0) : IsStop rightPast (tau e c v) := tau_isStop hc hb v
  have hBmeas : Measurable B := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro v
    let inv := S.piecewise (tau e c v) (fun _ => 0)
    have hInv : Measurable inv := by
      apply measurable_of_Iio
      intro t
      have he : inv ⁻¹' Iio t =
          (S ∩ {w | (v : ℝ) < c.clockPath w t}) ∪ (Sᶜ ∩ {w | (0 : ℝ≥0) < t}) := by
        ext w
        by_cases hw : w ∈ S
        · have ha := hg w hw
          have hi := strictClockInverse_lt_iff (hcontA w hw) ha.2.1 ha.2.2.1 ha.2.2.2.1 v t
          rw [ha.1 t] at hi
          simpa [inv, hw, tau, strictClockInverse] using hi
        · simp [inv, hw]
      rw [he]
      exact (hS.inter (measurableSet_lt measurable_const
        ((ContinuousMap.measurable_eval t).comp hc.2.2.2.2.1))).union
        (hS.compl.inter (MeasurableSet.const _))
    have hMe : Measurable (fun w => c.martPath w (inv w)) :=
      (by fun_prop : Continuous (fun p : ScalarPath × ℝ≥0 => p.1 p.2)).measurable.comp
        (hc.2.2.2.1.prodMk hInv)
    have hPiece : Measurable (S.piecewise (fun w => c.martPath w (inv w)) (fun _ => (0 : ℝ))) :=
      hMe.piecewise hS measurable_const
    convert hPiece using 1
    ext w
    by_cases hw : w ∈ S
    · simp [hB w hw, inv, hw, M]
    · simp [B, hw]
  refine ⟨B, hBmeas, ht, ?_, ?_⟩
  · filter_upwards [hSfull, clock_inverse_identities_ae hc] with w hw hlevels
    have h := hg w hw
    have hnonneg (t : ℝ≥0) : 0 ≤ A e c t w := by rw [← h.2.2.1]; exact h.2.1 bot_le
    refine ⟨?_, fun v => ⟨hlevels.1 v, hB w hw v⟩, fun t => ?_⟩
    · rw [hB w hw 0, h.2.2.2.2.2 _ 0 ((hlevels.1 0).trans h.2.2.1.symm)]
      exact h.2.2.2.2.1
    · rw [hB w hw]
      exact h.2.2.2.2.2 _ _ ((hlevels.1 _).trans (Real.coe_toNNReal _ (hnonneg t))).symm
  · intro v U hU
    exact stoppedEvent_timeChange hc (ht v) hBmeas (hSfull.mono fun w hw => hB w hw v) hU

/-- The outstanding Gaussian law is exactly the remaining existence
obligation. Any two paths satisfying the inverse identity agree almost surely. -/
theorem ddsExistence_iff_gaussianIncrements :
    DDSExistence ↔ DDSGaussianIncrementsOpen := by
  constructor
  · intro hex e c B hc hb hB s t hst U hU
    obtain ⟨B', hB'⟩ := hex e c hc hb
    let : MeasurableSpace JointPath := ambient root
    have hEq : ∀ᵐ w ∂rootCompleted, ∀ v : ℝ≥0, B w v = B' w v := by
      filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from hB.2.2.1,
        show ∀ᵐ w ∂rootCompleted, _ from hB'.2.2.1] with w hw hw'
      exact fun v => ((hw.2.1 v).2).trans ((hw'.2.1 v).2).symm
    have he : (fun w => B w t - B w s) =ᵐ[rootCompleted.restrict U]
        fun w => B' w t - B' w s :=
      ae_restrict_of_ae (hEq.mono fun _ hw => congrArg₂ Sub.sub (hw t) (hw s))
    exact (Measure.map_congr he).trans (hB'.2.2.2.2 s t hst U hU)
  · intro h e c hc hb
    obtain ⟨B, hB⟩ := dds_path_exists hc hb
    exact ⟨B, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2, h e c B hc hb hB⟩

end Ginibre.Fluct.T3
