import Ginibre.Dirichlet.DiffusionUniqueness
import Ginibre.Dirichlet.FiltrationTransportGeneric
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! The generator-domain integral identity and Dynkin martingales on a stationary
continuous-path realization. The generator uses the Markov (nonpositive) sign. -/

noncomputable section

namespace Ginibre.Dirichlet.GeneratorMartingale

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

section Analytic

variable {V D : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]

/-- Generator graph of a closed form, using the nonpositive sign convention. -/
def GeneratorPair (G : ClosedForm V D) (u b : V) : Prop :=
  ∃ d : D, G.incl d = u ∧ ∀ v : D, G.energy d v = -inner ℝ b (G.incl v)

theorem generatorPair_iff_resolvent (G : ClosedForm V D) (u b : V) :
    GeneratorPair G u b ↔ G.resolvent 1 zero_lt_one (u - b) = u := by
  constructor
  · rintro ⟨d, rfl, hd⟩
    have h := G.solve_unique zero_lt_one (u := d) (f := G.incl d - b)
      (fun v => by rw [hd, inner_sub_left]; ring)
    exact congrArg G.incl h.symm
  · intro h
    let d := G.solve 1 zero_lt_one (u - b)
    refine ⟨d, h, fun v => ?_⟩
    have hv := G.solve_spec 1 zero_lt_one (u - b) v
    change G.energy d v + 1 * inner ℝ (G.incl d) (G.incl v) =
      inner ℝ (u - b) (G.incl v) at hv
    rw [show G.incl d = u from h, inner_sub_left] at hv
    linarith

open private Ginibre.Dirichlet.ClosedForm.deriv_one from Ginibre.Dirichlet.FormSemigroup

/-- The Bochner integral on the value Hilbert space. -/
theorem semigroup_sub_eq_integral (G : ClosedForm V D) {u b : V}
    (h : GeneratorPair G u b) (t : ℝ≥0) :
    G.semigroup t u - u = ∫ r : ℝ in 0..(t : ℝ), G.semigroup r.toNNReal b := by
  have hr := (generatorPair_iff_resolvent G u b).mp h
  have hd (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun r : ℝ => G.semigroup r.toNNReal u) (G.semigroup s.toNNReal b) s := by
    have hz := Ginibre.Dirichlet.ClosedForm.deriv_one G.isAssociated hs (u - b)
    rwa [hr, sub_sub_cancel] at hz
  have hu : Continuous (fun r : ℝ => G.semigroup r.toNNReal u) :=
    (G.semigroup_continuous u).comp continuous_real_toNNReal
  have hb : Continuous (fun r : ℝ => G.semigroup r.toNNReal b) :=
    (G.semigroup_continuous b).comp continuous_real_toNNReal
  symm
  simpa [G.semigroup_zero] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2 hu.continuousOn
      (fun s hs => hd s hs.1) (hb.intervalIntegrable 0 (t : ℝ)))

end Analytic

section Paths

open DiffusionUniqueness (Path ev pt shift)
open FiltrationTransportGeneric (ambient completeAt completedLaw fixedHistory Whole history_eval)
open AugmentedFiltration (StoppedEvent)

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The stationary mixture on raw continuous paths. -/
abbrev law (m : Measure X) (P : Kernel X (Path X)) := m.bind P

/-- Natural histories completed under the full stationary path law. -/
abbrev filtration (m : Measure X) (P : Kernel X (Path X)) :=
  fixedHistory (law m P) ev (fun t => ContinuousMap.measurable_eval t)

/-- One-time marginals under the stationary mixture. -/
def Stationary (m : Measure X) (P : Kernel X (Path X)) : Prop :=
  ∀ t : ℝ≥0, (law m P).map (ev t) = m

/-- Deterministic Markov identity for the completed natural histories. -/
def DeterministicMarkov (m : Measure X) (P : Kernel X (Path X)) : Prop :=
  let : MeasurableSpace (Path X) := ambient (law m P)
  ∀ (s r : ℝ≥0) (A : Set (Path X)), MeasurableSet[filtration m P s] A →
    ((completedLaw (law m P)).restrict A).map (ev (s+r)) =
    (((completedLaw (law m P)).restrict A).map (ev s)).bind (pt P r)

private theorem past_measurable (m : Measure X) (P : Kernel X (Path X))
    {s t : ℝ≥0} (hs : s ≤ t) : Measurable[filtration m P t] (ev s) :=
  (history_eval ev hs).mono (fun A hA => ⟨A,hA,.rfl⟩) le_rfl

private theorem ambient_measurable (m : Measure X) (P : Kernel X (Path X)) (t : ℝ≥0) :
    Measurable[ambient (law m P)] (ev t) :=
  (past_measurable m P le_rfl).mono ((filtration m P).le t) le_rfl

theorem measurePreserving_eval {m : Measure X} {P : Kernel X (Path X)}
    (h : Stationary m P) (t : ℝ≥0) :
    @MeasurePreserving (Path X) X (ambient (law m P)) _ (ev t) (completedLaw (law m P)) m := by
  let : MeasurableSpace (Path X) := ambient (law m P)
  refine ⟨ambient_measurable m P t, ?_⟩
  ext B hB
  rw [Measure.map_apply (ambient_measurable m P t) hB]
  change law m P (ev t ⁻¹' B) = m B
  calc
    _ = (@Measure.map (Path X) X ContinuousMap.measurableSpace _ (ev t) (law m P)) B :=
      (@Measure.map_apply (Path X) X ContinuousMap.measurableSpace _ _ _
      (ContinuousMap.measurable_eval t) B hB).symm
    _ = m B := congrArg (fun ν : Measure X => ν B) (h t)

/-- Use the existing completed whole-future identity only at a deterministic time. -/
theorem deterministicMarkov_of_whole {m : Measure X} {P : Kernel X (Path X)}
    (h : Whole (law m P) P ev shift (filtration m P)) : DeterministicMarkov m P := by
  let : MeasurableSpace (Path X) := ambient (law m P)
  intro s r A hA
  have hstop : StoppedEvent (ambient (law m P)) (filtration m P) (fun _ => (s : WithTop ℝ≥0)) A := by
    refine ⟨(filtration m P).le s _ hA, fun t => ?_⟩
    by_cases ht : s ≤ t
    · simpa only [WithTop.coe_le_coe,ht,ofPred_true,inter_univ] using (filtration m P).mono ht A hA
    · simp only [WithTop.coe_le_coe,ht,ofPred_false,inter_empty,MeasurableSet.empty]
  let M := completedLaw (law m P)
  ext B hB
  have hE := h _ (isStoppingTime_const (filtration m P) s) A hstop
    (ev r ⁻¹' B) (ContinuousMap.measurable_eval r hB)
  have he : (M.restrict A).map (ev (s+r)) B =
      M (A ∩ {w | shift s w ∈ ev r ⁻¹' B}) := by
    rw [Measure.map_apply (ambient_measurable m P _) hB,
      Measure.restrict_apply (ambient_measurable m P _ hB), inter_comm]
    rfl
  rw [he, Measure.bind_apply hB (pt P r).aemeasurable,
    lintegral_map ((pt P r).measurable_coe hB) (ambient_measurable m P s)]
  have hk (w : Path X) : pt P r (ev s w) B = P (ev s w) (ev r ⁻¹' B) :=
    Kernel.map_apply' P (ContinuousMap.measurable_eval r) _ hB
  simp_rw [hk]
  simpa only [WithTop.coe_lt_top, ofPred_true, inter_univ, WithTop.untopD_coe] using hE

/-- Completion preserves the deterministic Markov identity. A completed past
event may be replaced by its raw representative under the full path law. -/
theorem deterministicMarkov_of_raw {m : Measure X} {P : Kernel X (Path X)}
    (h : ∀ (s r : ℝ≥0) (A : Set (Path X)), MeasurableSet[DiffusionUniqueness.past s] A →
      ((law m P).restrict A).map (ev (s+r)) = (((law m P).restrict A).map (ev s)).bind (pt P r)) :
    DeterministicMarkov m P := by
  let : MeasurableSpace (Path X) := ambient (law m P)
  rintro s r A ⟨B,hB,hAB⟩
  let M₀ : @Measure (Path X) ContinuousMap.measurableSpace := law m P
  let M := completedLaw M₀
  have he (t : ℝ≥0) : (M.restrict A).map (ev t) =
      (@Measure.map (Path X) X ContinuousMap.measurableSpace _ (ev t)
        (@Measure.restrict (Path X) ContinuousMap.measurableSpace M₀ B)) := by
    ext C hC
    let U := ev t ⁻¹' C
    have hU : @MeasurableSet (Path X) ContinuousMap.measurableSpace U :=
      ContinuousMap.measurable_eval t hC
    calc
      _ = M (U ∩ A) := by rw [Measure.map_apply (ambient_measurable m P t) hC,
        Measure.restrict_apply (ambient_measurable m P t hC)]
      _ = M₀ (U ∩ B) := by
        change M₀ (U ∩ A) = M₀ (U ∩ B)
        exact measure_congr (hAB.mono fun _ hw => by simp only [mem_inter_iff, hw])
      _ = (@Measure.restrict (Path X) ContinuousMap.measurableSpace M₀ B) U :=
        (@Measure.restrict_apply (Path X) ContinuousMap.measurableSpace M₀ B U hU).symm
      _ = _ := (@Measure.map_apply (Path X) X ContinuousMap.measurableSpace _ _ (ev t)
        (ContinuousMap.measurable_eval t) C hC).symm
  exact (he (s+r)).trans ((h s r B hB).trans (congrArg (fun ν => ν.bind (pt P r)) (he s).symm))

end Paths

section TimeIntegral

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {M : Measure Ω} {m : Measure X} {x : ℝ≥0 → Ω → X} {b : X → ℝ}

/-- The drift integral along a trajectory, using Lebesgue time. -/
def drift (x : ℝ≥0 → Ω → X) (b : X → ℝ) (t : ℝ≥0) (w : Ω) : ℝ :=
  ∫ r : ℝ in 0..(t : ℝ), b (x r.toNNReal w)

omit [MeasurableSpace Ω] [MeasurableSpace X] in
private theorem drift_eq_setIntegral (t : ℝ≥0) (w : Ω) :
    drift x b t w = ∫ r in Ioc (0 : ℝ) (t : ℝ), b (x r.toNNReal w) :=
  intervalIntegral.integral_of_le (f := fun r : ℝ => b (x r.toNNReal w)) t.2

private theorem measurable_time_eval [TopologicalSpace X] [PseudoMetrizableSpace X] [BorelSpace X]
    {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hx : IsProgressive F x) :
    Measurable (fun p : ℝ × Ω => x p.1.toNNReal p.2) :=
  (AugmentedFiltration.measurable_uncurry_of_progressive hx).comp
    ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)

private theorem drift_stronglyAdapted {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hx : IsProgressive F x) (hb : Measurable b) :
    StronglyAdapted F (drift x b) := by
  intro t
  let : MeasurableSpace Ω := F t
  let c (r : ℝ) : Iic t := ⟨min r.toNNReal t, mem_Iic.mpr (min_le_right _ _)⟩
  have hc : Measurable c := (continuous_real_toNNReal.measurable.min measurable_const).subtype_mk
  have h : Measurable (fun p : ℝ × Ω => b (x (c p.1) p.2)) :=
    hb.comp ((hx t).comp ((hc.comp measurable_fst).prodMk measurable_snd))
  have hEq (w : Ω) : drift x b t w = ∫ r in Ioc 0 (t : ℝ), b (x (c r) w) := by
    rw [drift_eq_setIntegral]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hr' : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
    simp only [c, min_eq_left hr']
  rw [funext hEq]
  exact h.stronglyMeasurable.integral_prod_left'

private theorem integrable_time_prod [IsFiniteMeasure M] {f : X → ℝ}
    (hm : Measurable (fun p : ℝ × Ω => x p.1.toNNReal p.2))
    (hs : ∀ t, MeasurePreserving (x t) M m) (hf : Measurable f) (hi : Integrable f m)
    (a b : ℝ) :
    Integrable (fun p : ℝ × Ω => f (x p.1.toNNReal p.2))
      ((volume.restrict (Ioc a b)).prod M) := by
  apply (integrable_prod_iff (hf.comp hm).aestronglyMeasurable).2
  refine ⟨.of_forall fun r => ?_, ?_⟩
  · exact ((hs r.toNNReal).map_eq.symm ▸ hi).comp_measurable (hs r.toNNReal).measurable
  · change Integrable (fun r : ℝ => ∫ w, ‖f (x r.toNNReal w)‖ ∂M) _
    have he (r : ℝ) : (∫ w, ‖f (x r.toNNReal w)‖ ∂M) = ∫ y, ‖f y‖ ∂m := by
      rw [← integral_map (hs r.toNNReal).measurable.aemeasurable
        hf.norm.aestronglyMeasurable, (hs r.toNNReal).map_eq]
    rw [funext he]
    exact integrable_const _

private theorem ae_integrable_drift_horizon [IsFiniteMeasure M]
    (hm : Measurable (fun p : ℝ × Ω => x p.1.toNNReal p.2))
    (hs : ∀ t, MeasurePreserving (x t) M m) (hb : Measurable b) (hi : Integrable b m) :
    ∀ᵐ w ∂M, ∀ n : ℕ, IntegrableOn (fun r : ℝ => b (x r.toNNReal w)) (Ioc 0 n) := by
  rw [ae_all_iff]
  intro n
  exact (integrable_time_prod hm hs hb hi 0 n).prod_left_ae

/-- A single full event carries local time integrability and the continuity of
the accumulated drift. This is independent of any generator or Markov condition. -/
theorem ae_continuous_drift [IsFiniteMeasure M]
    (hm : Measurable (fun p : ℝ × Ω => x p.1.toNNReal p.2))
    (hs : ∀ t, MeasurePreserving (x t) M m) (hb : Measurable b) (hi : Integrable b m) :
    ∀ᵐ w ∂M, Continuous (fun t => drift x b t w) := by
  filter_upwards [ae_integrable_drift_horizon hm hs hb hi] with w hw
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
  have hz : IntegrableOn (fun r : ℝ => b (x r.toNNReal w)) (Icc 0 n) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).mpr (hw n)
  have hcont := intervalIntegral.continuousOn_primitive hz
  have ht : Tendsto (fun s : ℝ≥0 => (s : ℝ)) (𝓝 t) (𝓝[Icc 0 n] (t : ℝ)) := by
    apply tendsto_nhdsWithin_iff.2
    have hc : Tendsto (fun s : ℝ≥0 => (s : ℝ)) (𝓝 t) (𝓝 (t : ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto
    exact ⟨hc, (hc.eventually (gt_mem_nhds hn)).mono fun s hs =>
      mem_Icc.mpr ⟨s.2, (mem_Iio.mp hs).le⟩⟩
  rw [show (fun s => drift x b s w) =
      (fun s : ℝ≥0 => ∫ r in Ioc (0 : ℝ) (s : ℝ), b (x r.toNNReal w)) from
    funext fun s => drift_eq_setIntegral s w]
  exact (hcont (t : ℝ) (mem_Icc.mpr ⟨t.2,hn.le⟩)).tendsto.comp ht

private theorem integral_sq_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsFiniteMeasure ν] {g : Y → ℝ} (hg : MemLp g 2 ν) :
    ‖∫ y, g y ∂ν‖ ^ 2 ≤ ν.real univ * (∫ y, ‖g y‖ ^ 2 ∂ν) := by
  have hp : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have h1 : MemLp (fun _ : Y => (1 : ℝ)) 2 ν := memLp_const _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (.of_forall fun y : Y => norm_nonneg (g y)) (.of_forall fun _ : Y => zero_le_one)
    (by simpa using hg.norm : MemLp (fun y => ‖g y‖) (ENNReal.ofReal 2) ν)
    (by simpa using h1 : MemLp (fun _ => (1 : ℝ)) (ENNReal.ofReal 2) ν)
  simp only [mul_one, Real.rpow_two, one_pow, integral_const, smul_eq_mul, ← Real.sqrt_eq_rpow] at h
  have hA : 0 ≤ ∫ y, ‖g y‖ ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ ν.real univ := measureReal_nonneg
  have hw := pow_le_pow_left₀ (norm_nonneg (∫ y, g y ∂ν))
    ((norm_integral_le_integral_norm _).trans h) 2
  have he : √(∫ y, ‖g y‖ ^ 2 ∂ν) ^ 2 = ∫ y, ‖g y‖ ^ 2 ∂ν := Real.sq_sqrt hA
  have he' : √(ν.real univ) ^ 2 = ν.real univ := Real.sq_sqrt hB
  rw [mul_pow] at hw
  exact hw.trans_eq ((congrArg₂ (· * ·) he he').trans (mul_comm _ _))

/-- Stationarity and Cauchy–Schwarz give a square-integrable time integral. -/
theorem memLp_drift [IsFiniteMeasure M]
    (hm : Measurable (fun p : ℝ × Ω => x p.1.toNNReal p.2))
    (hs : ∀ t, MeasurePreserving (x t) M m) (hb : Measurable b) (hi : MemLp b 2 m)
    (t : ℝ≥0) : MemLp (drift x b t) 2 M := by
  let ν := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  have hprod := integrable_time_prod hm hs (hb.norm.pow_const 2)
    ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi) 0 t
  have hmaj := hprod.integral_prod_right.const_mul (ν.real univ)
  have hmDrift : StronglyMeasurable (drift x b t) := by
    rw [show drift x b t = (fun w => ∫ r in Ioc (0 : ℝ) (t : ℝ),
      b (x r.toNNReal w)) from funext (drift_eq_setIntegral t)]
    exact (hb.comp hm).stronglyMeasurable.integral_prod_left'
  apply (memLp_two_iff_integrable_sq_norm hmDrift.aestronglyMeasurable).mpr
  refine hmaj.mono' (hmDrift.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards [hprod.prod_left_ae] with w hw
  rw [Real.norm_of_nonneg (sq_nonneg _), drift_eq_setIntegral]
  exact integral_sq_le ((memLp_two_iff_integrable_sq_norm
    ((hb.comp hm).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr hw)

end TimeIntegral

section Pairing

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {M : Measure Ω} [IsFiniteMeasure M] {m : Measure X} [IsFiniteMeasure m]

/-- The integral of a value-space vector evaluated at one time, on a past event.
Continuity in L² follows from the measure-preserving marginal. -/
def eventFunctional {x : Ω → X} (hx : MeasurePreserving x M m)
    {A : Set Ω} (hA : MeasurableSet A) : Lp ℝ 2 m →L[ℝ] ℝ :=
  (innerSL ℝ (indicatorConstLp 2 hA (measure_ne_top M A) (1 : ℝ))).comp
    (Lp.compMeasurePreservingₗᵢ ℝ x hx).toContinuousLinearMap

omit [IsFiniteMeasure m] in
theorem eventFunctional_eq {x : Ω → X} (hx : MeasurePreserving x M m)
    {A : Set Ω} (hA : MeasurableSet A) {f : X → ℝ}
    {u : Lp ℝ 2 m} (he : (u : X → ℝ) =ᵐ[m] f) :
    eventFunctional hx hA u = ∫ w in A, f (x w) ∂M := by
  change inner ℝ (indicatorConstLp 2 hA (measure_ne_top M A) (1 : ℝ))
    (Lp.compMeasurePreserving x hx u) = _
  rw [L2.inner_indicatorConstLp_one hA (measure_ne_top M A)]
  exact setIntegral_congr_ae hA
    (((Lp.coeFn_compMeasurePreserving u hx).trans (hx.quasiMeasurePreserving.ae_eq_comp he)).mono
      fun _ hw _ => hw)

private theorem exists_bounded_approx {f : X → ℝ} (hf : Measurable f) (hp : MemLp f 2 m) :
    ∃ (g : ℕ → X → ℝ) (hg : ∀ n, MemLp (g n) 2 m),
      (∀ n, Measurable (g n) ∧ ∃ C : ℝ, ∀ y, |g n y| ≤ C) ∧
      Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 (hp.toLp f)) := by
  let g (n : ℕ) (x : X) := max (-(n : ℝ)) (min (f x) n)
  have hm n : Measurable (g n) := measurable_const.max (hf.min measurable_const)
  have hB n x : |g n x| ≤ (n : ℝ) := abs_le.mpr
    ⟨le_max_left _ _, max_le (neg_le_self (Nat.cast_nonneg _)) (min_le_right _ _)⟩
  have hdom n x : |g n x| ≤ |f x| := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · exact le_trans (le_min (neg_abs_le _) ((neg_nonpos.mpr (abs_nonneg _)).trans
        (Nat.cast_nonneg _))) (le_max_right _ _)
    · exact max_le ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (abs_nonneg _))
        ((min_le_left _ _).trans (le_abs_self _))
  have hLp n : MemLp (g n) 2 m :=
    MemLp.of_bound (hm n).aestronglyMeasurable n (.of_forall (hB n))
  refine ⟨g, hLp, fun n => ⟨hm n, n, hB n⟩, ?_⟩
  have hpt x : Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    apply tendsto_const_nhds.congr'
    obtain ⟨k, hk⟩ := exists_nat_ge |f x|
    filter_upwards [eventually_ge_atTop k] with n hn
    have hab := abs_le.mp (hk.trans (Nat.cast_le.mpr hn))
    simp [g, min_eq_left hab.2, max_eq_right hab.1]
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hLp f hp]
  refine tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
    (fun n => (hLp n).aestronglyMeasurable) hp ?_ (.of_forall hpt)
  refine (unifIntegrable_const (ι := ℕ) (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (by norm_num) hp).ae_mono (fun n => (hLp n).aestronglyMeasurable) (fun n => .of_forall fun x => ?_)
  simpa only [enorm_le_iff_norm_le, Real.norm_eq_abs] using hdom n x

end Pairing

section ContinuousPathsPairing

open DiffusionUniqueness (Path ev pt shift)
open FiltrationTransportGeneric (ambient completedLaw Whole)

variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure X} [IsProbabilityMeasure m] {P : Kernel X (Path X)} [IsMarkovKernel P]
  (G : ClosedForm (Lp ℝ 2 m) D)

private instance completed_finite : IsFiniteMeasure (completedLaw (law m P)) :=
  ⟨by
    change law m P univ < ⊤
    rw [Measure.bind_apply MeasurableSet.univ P.aemeasurable]
    simp⟩

/-- The stationary path pairing with one event. Its domain is the form's
value space, and its measure is the completion of the path law. -/
def pathEventFunctional (hs : Stationary m P) (s t : ℝ≥0) {A : Set (Path X)}
    (hA : MeasurableSet[filtration m P s] A) : Lp ℝ 2 m →L[ℝ] ℝ :=
  letI : MeasurableSpace (Path X) := ambient (law m P)
  eventFunctional (measurePreserving_eval hs t) ((filtration m P).le s A hA)

private theorem event_pair_bounded (hM : DeterministicMarkov m P) (hs : Stationary m P)
    (hS : ∀ r : ℝ≥0, 0 < r → G.RepresentsQC (G.semigroup r) (pt P r))
    (s r : ℝ≥0) {A : Set (Path X)} (hA : MeasurableSet[filtration m P s] A)
    {f : X → ℝ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ y, |f y| ≤ C)
    (hLp : MemLp f 2 m) :
    pathEventFunctional hs s (s+r) hA (hLp.toLp f) =
      pathEventFunctional hs s s hA (G.semigroup r (hLp.toLp f)) := by
  let : MeasurableSpace (Path X) := ambient (law m P)
  rcases eq_or_ne r 0 with rfl | hr
  · simp [G.semigroup_zero]
  let M := completedLaw (law m P)
  have : IsFiniteMeasure M := completed_finite
  let K := pt P r
  let N := (M.restrict A).map (ev s)
  have : IsMarkovKernel K := Kernel.IsMarkovKernel.map P (ContinuousMap.measurable_eval r)
  have : IsFiniteMeasure N := Measure.isFiniteMeasure_map _ _
  unfold pathEventFunctional
  rw [eventFunctional_eq (measurePreserving_eval hs _) _ hLp.coeFn_toLp]
  have hRep := hS r (pos_iff_ne_zero.mpr hr) f hf hb hLp
  rw [eventFunctional_eq (measurePreserving_eval hs s) _ hRep.2.2]
  change (∫ w in A, f (ev (s+r) w) ∂M) =
    ∫ w in A, ClosedForm.act K f (ev s w) ∂M
  rw [← integral_map (ambient_measurable m P _).aemeasurable hf.aestronglyMeasurable,
    hM s r A hA, ← integral_map (ambient_measurable m P _).aemeasurable
      (ClosedForm.measurable_act K hf).aestronglyMeasurable]
  change (∫ y, f y ∂(K ∘ₘ N)) = ∫ x, ClosedForm.act K f x ∂N
  obtain ⟨C, hC⟩ := hb
  have hi : Integrable f (K ∘ₘ N) :=
    Integrable.of_bound hf.aestronglyMeasurable C (.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hC y)
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi]
  rfl

/-- An event in the completed past tests the L² semigroup orbit at every
later time. Only the bounded-test association is required. -/
theorem event_pair (hM : DeterministicMarkov m P) (hs : Stationary m P)
    (hS : ∀ r : ℝ≥0, 0 < r → G.RepresentsQC (G.semigroup r) (pt P r))
    (s r : ℝ≥0) {A : Set (Path X)} (hA : MeasurableSet[filtration m P s] A)
    {f : X → ℝ} (hf : Measurable f) (hp : MemLp f 2 m) :
    pathEventFunctional hs s (s+r) hA (hp.toLp f) =
      pathEventFunctional hs s s hA (G.semigroup r (hp.toLp f)) := by
  obtain ⟨g, hLp, hb, ht⟩ := exists_bounded_approx hf hp
  let a := pathEventFunctional hs s (s+r) hA
  let b := (pathEventFunctional hs s s hA).comp (G.semigroup r)
  exact tendsto_nhds_unique ((a.continuous.tendsto _).comp ht)
    (((b.continuous.tendsto _).comp ht).congr (fun n =>
      event_pair_bounded G hM hs hS s r hA (hb n).1 (hb n).2 (hLp n) |>.symm))

end ContinuousPathsPairing

section Dynkin

variable {Ω X : Type*}

/-- Dynkin's martingale candidate, with (b = Lf) in the Markov sign. -/
def dynkin (x : ℝ≥0 → Ω → X) (f b : X → ℝ) (t : ℝ≥0) (w : Ω) : ℝ :=
  f (x t w) - f (x 0 w) - drift x b t w

private theorem integral_sub_sub_eq [MeasurableSpace Ω] {M : Measure Ω} {f g h : Ω → ℝ}
    (hf : Integrable f M) (hg : Integrable g M) (hh : Integrable h M) :
    (∫ w, f w - g w - h w ∂M) =
      (∫ w, f w ∂M) - (∫ w, g w ∂M) - ∫ w, h w ∂M := by
  calc
    _ = (∫ w, f w - g w ∂M) - ∫ w, h w ∂M := integral_sub (hf.sub hg) hh
    _ = _ := congrArg (fun q : ℝ => q - ∫ w, h w ∂M) (integral_sub hf hg)

end Dynkin

section StationaryDynkin

open DiffusionUniqueness (Path ev pt shift)
open FiltrationTransportGeneric (ambient completedLaw Whole)

variable {X D : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure X} [IsProbabilityMeasure m] {P : Kernel X (Path X)} [IsMarkovKernel P]
  (G : ClosedForm (Lp ℝ 2 m) D)

omit [IsProbabilityMeasure m] [IsMarkovKernel P] in
private theorem eval_progressive :
    IsProgressive (filtration m P) (ev (X := X)) :=
  AugmentedFiltration.progressive_of_adapted_rightContinuous
    (fun _ => past_measurable m P le_rfl)
    (fun w => w.continuous.isRightContinuous)

private theorem drift_pair (hM : DeterministicMarkov m P) (hs : Stationary m P)
    (hS : ∀ r : ℝ≥0, 0 < r → G.RepresentsQC (G.semigroup r) (pt P r))
    {b : X → ℝ} (hb : Measurable b) (hp : MemLp b 2 m)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set (Path X)} (hA : MeasurableSet[filtration m P s] A) :
    letI : MeasurableSpace (Path X) := ambient (law m P)
    (∫ w in A, drift ev b t w - drift ev b s w ∂completedLaw (law m P)) =
      pathEventFunctional hs s s hA
        (∫ r : ℝ in 0..((t-s : ℝ≥0) : ℝ), G.semigroup r.toNNReal (hp.toLp b)) := by
  let : MeasurableSpace (Path X) := ambient (law m P)
  let M := completedLaw (law m P)
  let a := pathEventFunctional hs s s hA
  let g : ℝ → Path X → ℝ := fun r w => b (ev r.toNNReal w)
  have hAi : MeasurableSet A := (filtration m P).le s A hA
  have hm := measurable_time_eval (eval_progressive (m := m) (P := P))
  have hi := hp.integrable (by norm_num)
  have hrow (r : ℝ≥0) :
      (∫ w in A, b (ev (s+r) w) ∂M) = a (G.semigroup r (hp.toLp b)) :=
    (eventFunctional_eq (measurePreserving_eval hs _) hAi hp.coeFn_toLp).symm.trans
      (event_pair G hM hs hS s r hA hb hp)
  have ht : (s : ℝ) ≤ (t : ℝ) := hst
  obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
  have hlocal : ∀ᵐ w ∂M, IntegrableOn (fun r => g r w) (Ioc 0 n) := by
    filter_upwards [ae_integrable_drift_horizon hm (measurePreserving_eval hs) hb hi] with w hw
    exact hw n
  have he : (∫ w in A, drift ev b t w - drift ev b s w ∂M) =
      ∫ w in A, (∫ r in (s : ℝ)..(t : ℝ), g r w) ∂M := by
    apply setIntegral_congr_ae hAi
    filter_upwards [hlocal] with w hw _
    have h₁ : IntervalIntegrable (fun r => g r w) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le s.2).mpr
        (hw.mono_set (Ioc_subset_Ioc_right (ht.trans hn)))
    have h₂ : IntervalIntegrable (fun r => g r w) volume s t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
        (hw.mono_set (Ioc_subset_Ioc s.2 hn))
    change (∫ r in 0..(t : ℝ), g r w) - (∫ r in 0..(s : ℝ), g r w) =
      ∫ r in (s : ℝ)..(t : ℝ), g r w
    rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, add_sub_cancel_left]
  have hF :
      Integrable (uncurry g) ((volume.restrict (uIoc (s : ℝ) (t : ℝ))).prod (M.restrict A)) := by
    rw [uIoc_of_le ht]
    exact (integrable_time_prod hm (measurePreserving_eval hs) hb hi (s : ℝ) (t : ℝ)).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [he, ← intervalIntegral_integral_swap hF]
  let k : ℝ → ℝ := fun u => ∫ w in A, g u w ∂M
  have hShift : (∫ r : ℝ in 0..((t-s : ℝ≥0) : ℝ), k (r + (s : ℝ))) =
      ∫ r in (s : ℝ)..(t : ℝ), k r := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, NNReal.coe_sub hst, sub_add_cancel]
  change (∫ r in (s : ℝ)..(t : ℝ), k r) = a _
  rw [← hShift, ← a.intervalIntegral_comp_comm
    (f := fun r : ℝ => G.semigroup r.toNNReal (hp.toLp b))
    (((G.semigroup_continuous (hp.toLp b)).comp continuous_real_toNNReal).intervalIntegrable
      0 ((t-s : ℝ≥0) : ℝ))]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (show 0 ≤ ((t-s : ℝ≥0) : ℝ) from (t-s).2)] at hr
  have hsub : (r + (s : ℝ)).toNNReal = s + r.toNNReal := by
    calc
      _ = r.toNNReal + (s : ℝ).toNNReal := Real.toNNReal_add hr.1 s.2
      _ = _ := by simp [add_comm]
  simp only [k,g,hsub, hrow r.toNNReal]

/-- Under stationarity, the generator martingale lives in L² at each time
and is a martingale for the completed natural history. -/
theorem dynkin_martingale (hM : DeterministicMarkov m P) (hs : Stationary m P)
    (hS : ∀ r : ℝ≥0, 0 < r → G.RepresentsQC (G.semigroup r) (pt P r))
    {f b : X → ℝ} (hf : Measurable f) (hb : Measurable b)
    (hfp : MemLp f 2 m) (hbp : MemLp b 2 m)
    (hg : GeneratorPair G (hfp.toLp f) (hbp.toLp b)) :
    letI : MeasurableSpace (Path X) := ambient (law m P)
    Martingale (dynkin ev f b) (filtration m P) (completedLaw (law m P)) ∧
      ∀ t : ℝ≥0, MemLp (dynkin ev f b t) 2 (completedLaw (law m P)) := by
  let : MeasurableSpace (Path X) := ambient (law m P)
  let M := completedLaw (law m P)
  let F := filtration m P
  let z := dynkin ev f b
  have hm := measurable_time_eval (eval_progressive (m := m) (P := P))
  have hmLp (t : ℝ≥0) : MemLp (z t) 2 M :=
    ((hfp.comp_measurePreserving (measurePreserving_eval hs t)).sub
      (hfp.comp_measurePreserving (measurePreserving_eval hs 0))).sub
      (memLp_drift hm (measurePreserving_eval hs) hb hbp t)
  have ha : StronglyAdapted F z := by
    intro t
    have h't := (hf.comp (past_measurable m P (s := t) (t := t) le_rfl)).stronglyMeasurable
    have h'0 := (hf.comp (past_measurable m P (s := 0) (t := t) zero_le)).stronglyMeasurable
    exact (h't.sub h'0).sub (drift_stronglyAdapted eval_progressive hb t)
  refine ⟨⟨ha, fun s t hst => ?_⟩, hmLp⟩
  have hi (r : ℝ≥0) : Integrable (z r) M := (hmLp r).integrable (by norm_num)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) (fun A hA _ => ?_) (ha s).aestronglyMeasurable).symm
  have hAi := F.le s A hA
  have hft (r : ℝ≥0) : Integrable (fun w => f (ev r w)) M :=
    (hfp.comp_measurePreserving (measurePreserving_eval hs r)).integrable (by norm_num)
  have hbt (r : ℝ≥0) : Integrable (drift ev b r) M :=
    (memLp_drift hm (measurePreserving_eval hs) hb hbp r).integrable (by norm_num)
  have hdiff : (∫ w in A, f (ev t w) - f (ev s w) ∂M) =
      ∫ w in A, drift ev b t w - drift ev b s w ∂M := by
    have h := event_pair G hM hs hS s (t-s) hA hf hfp
    rw [show s+(t-s) = t by rw [add_comm, tsub_add_cancel_of_le hst]] at h
    have h₁ := eventFunctional_eq (measurePreserving_eval hs t) hAi hfp.coeFn_toLp
    have h₂ := eventFunctional_eq (measurePreserving_eval hs s) hAi hfp.coeFn_toLp
    rw [integral_sub (hft t).integrableOn (hft s).integrableOn, ← h₁, ← h₂]
    change pathEventFunctional hs s t hA (hfp.toLp f) -
      pathEventFunctional hs s s hA (hfp.toLp f) = _
    rw [h, ← map_sub, semigroup_sub_eq_integral G hg, drift_pair G hM hs hS hb hbp hst hA]
  rw [integral_sub (hft t).integrableOn (hft s).integrableOn,
    integral_sub (hbt t).integrableOn (hbt s).integrableOn] at hdiff
  have hsep (r : ℝ≥0) : (∫ w in A, z r w ∂M) =
      (∫ w in A, f (ev r w) ∂M) - (∫ w in A, f (ev 0 w) ∂M) - ∫ w in A, drift ev b r w ∂M :=
    integral_sub_sub_eq (hft r).integrableOn (hft 0).integrableOn (hbt r).integrableOn
  rw [hsep, hsep]
  linarith

end StationaryDynkin

section OptionalSampling

open AugmentedFiltration (dyadicStop upperDyadic upperDyadic_lt_le dyadicStop_finite
  dyadicStop_isStoppingTime dyadicStop_countable dyadicStop_tendsto)

variable {Ω : Type*} [MeasurableSpace Ω] {M : Measure Ω} [IsFiniteMeasure M]
  {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {z : ℝ≥0 → Ω → ℝ}

omit [MeasurableSpace Ω] in
private theorem dyadic_bound {τ : Ω → WithTop ℝ≥0} {T : ℝ≥0}
    (hτT : ∀ w, τ w ≤ ↑T) (n : ℕ) (w : Ω) :
    dyadicStop τ n w ≤ ↑(T+1) := by
  have hfin : τ w < ⊤ := (hτT w).trans_lt (WithTop.coe_lt_top T)
  lift τ w to ℝ≥0 using hfin.ne with t ht
  have htT : t ≤ T := WithTop.coe_le_coe.mp (ht ▸ hτT w)
  rw [dyadicStop, ← ht, WithTop.map_coe, WithTop.coe_le_coe]
  exact (upperDyadic_lt_le n t).2.trans
    (add_le_add htT (pow_le_one₀ (by positivity) (by norm_num)))

omit [IsFiniteMeasure M] in
private theorem integrable_stopped {τ : Ω → WithTop ℝ≥0}
    (hz : IsStronglyProgressive F z) (hτ : IsStoppingTime F τ)
    {H : ℝ≥0} (hτH : ∀ w, τ w ≤ ↑H) {B : Ω → ℝ}
    (hB : Integrable B M) (hb : ∀ᵐ w ∂M, ∀ t ≤ H, ‖z t w‖ ≤ B w) :
    Integrable (stoppedValue z τ) M :=
  hB.mono' ((measurable_stoppedValue hz hτ).mono (hτ.measurableSpace_le_of_le hτH)
    le_rfl).aestronglyMeasurable (hb.mono fun w hw =>
      hw _ (WithTop.untopA_le (hτH w)))

private theorem stopped_eq_condExp_horizon (hz : Martingale z F M)
    (hc : ∀ w, Continuous (fun t => z t w)) (T : ℝ≥0)
    {B : Ω → ℝ} (hB : Integrable B M) (hbd : ∀ᵐ w ∂M, ∀ t ≤ T+1, ‖z t w‖ ≤ B w)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) (hτT : ∀ w, τ w ≤ ↑T) :
    Integrable (stoppedValue z τ) M ∧
      stoppedValue z τ =ᵐ[M] M[z (T+1) | hτ.measurableSpace] := by
  have hprog : IsStronglyProgressive F z :=
    (AugmentedFiltration.progressive_of_adapted_rightContinuous
      (fun t => (hz.stronglyMeasurable t).measurable) (fun w => (hc w).isRightContinuous)).isStronglyProgressive
  have hle (w : Ω) : τ w ≤ ↑(T+1) := (hτT w).trans (WithTop.coe_le_coe.mpr (le_add_of_nonneg_right zero_le_one))
  have hi := integrable_stopped hprog hτ hle hB hbd
  refine ⟨hi, ae_eq_condExp_of_forall_setIntegral_eq (hτ.measurableSpace_le_of_le hτT)
    (hz.integrable _) (fun _ _ _ => hi.integrableOn) (fun A hA _ => ?_)
    ((measurable_stoppedValue hprog hτ).stronglyMeasurable.aestronglyMeasurable)⟩
  let δ := dyadicStop τ
  have hδ (n : ℕ) : IsStoppingTime F (δ n) := dyadicStop_isStoppingTime hτ n
  have hδT (n : ℕ) (w : Ω) : δ n w ≤ ↑(T+1) := dyadic_bound hτT n w
  have hA₀ := hτ.measurableSpace_le_of_le hτT A hA
  have hI (n : ℕ) : (∫ w in A, stoppedValue z (δ n) w ∂M) = ∫ w in A, z (T+1) w ∂M := by
    have hτδ (w : Ω) : τ w ≤ δ n w :=
      (dyadicStop_finite n w ((hτT w).trans_lt (WithTop.coe_lt_top T))).1.le
    have hA' : MeasurableSet[(hδ n).measurableSpace] A :=
      (hτ.measurableSpace_mono (hδ n) hτδ) A hA
    have h := hz.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (hδ n) (hδT n) (dyadicStop_countable τ n)
    calc
      _ = ∫ w in A, M[z (T+1) | (hδ n).measurableSpace] w ∂M :=
        setIntegral_congr_ae hA₀ (h.mono fun _ hw _ => hw)
      _ = _ := setIntegral_condExp ((hδ n).measurableSpace_le_of_le (hδT n)) (hz.integrable _) hA'
  have hl (w : Ω) : Tendsto (fun n => stoppedValue z (δ n) w) atTop (𝓝 (stoppedValue z τ w)) :=
    (hc w).continuousAt.tendsto.comp
      ((WithTop.tendsto_untopA ((hτT w).trans_lt (WithTop.coe_lt_top T)).ne).comp (dyadicStop_tendsto τ w))
  have hm (n : ℕ) : AEStronglyMeasurable (stoppedValue z (δ n)) (M.restrict A) :=
    ((measurable_stoppedValue hprog (hδ n)).mono
      ((hδ n).measurableSpace_le_of_le (hδT n)) le_rfl).aestronglyMeasurable
  have hlim := tendsto_integral_of_dominated_convergence (μ := M.restrict A) B hm hB.integrableOn
    (fun n => ae_restrict_of_ae (hbd.mono fun w hw =>
      hw _ (WithTop.untopA_le (hδT n w)))) (.of_forall hl)
  exact tendsto_nhds_unique hlim (by simpa only [hI] using tendsto_const_nhds)

/-- Continuous-time optional sampling from the countable-range theorem,
using upper dyadics and one integrable horizon bound. Changing values on a
single null set is permitted by the completed past at every time. -/
theorem bounded_optional_sampling (hz : Martingale z F M)
    (hnull : ∀ t : ℝ≥0, ∀ A : Set Ω, M A = 0 → MeasurableSet[F t] A)
    (hc : ∀ᵐ w ∂M, Continuous (fun t => z t w))
    (T : ℝ≥0) {B : Ω → ℝ} (hB : Integrable B M)
    (hbd : ∀ᵐ w ∂M, ∀ t ≤ T+1, ‖z t w‖ ≤ B w)
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ) (hτ : IsStoppingTime F τ)
    (hστ : σ ≤ τ) (hτT : ∀ w, τ w ≤ ↑T) :
    Integrable (stoppedValue z σ) M ∧ Integrable (stoppedValue z τ) M ∧
      stoppedValue z σ =ᵐ[M] M[stoppedValue z τ | hσ.measurableSpace] := by
  let A := {w | Continuous (fun t => z t w)}
  have hzero : M Aᶜ = 0 := measure_eq_zero_iff_ae_notMem.mpr (by simpa [A] using hc)
  have hA (t : ℝ≥0) : MeasurableSet[F t] A := (hnull t Aᶜ hzero).of_compl
  let z' (t : ℝ≥0) := A.indicator (z t)
  have hz' : Martingale z' F M :=
    hz.congr (fun t => (hz.stronglyMeasurable t).indicator (hA t))
      (fun t => hc.mono fun w hw => (indicator_of_mem (show w ∈ A from hw) (z t)).symm)
  have hc' (w : Ω) : Continuous (fun t => z' t w) := by
    by_cases hw : w ∈ A
    · have hw' : Continuous (fun t => z t w) := hw
      simpa only [z', indicator_of_mem hw] using hw'
    · simp only [z', indicator_of_notMem hw, continuous_const]
  have hbd' : ∀ᵐ w ∂M, ∀ t ≤ T+1, ‖z' t w‖ ≤ B w := by
    filter_upwards [hbd,hc] with w hw hcw t ht
    change ‖A.indicator (z t) w‖ ≤ B w
    rw [indicator_of_mem (show w ∈ A from hcw)]
    exact hw t ht
  have hσT (w : Ω) := (hστ w).trans (hτT w)
  obtain ⟨hiσ, heσ⟩ := stopped_eq_condExp_horizon hz' hc' T hB hbd' hσ hσT
  obtain ⟨hiτ, heτ⟩ := stopped_eq_condExp_horizon hz' hc' T hB hbd' hτ hτT
  have he (θ : Ω → WithTop ℝ≥0) : stoppedValue z' θ =ᵐ[M] stoppedValue z θ :=
    hc.mono fun w hw => indicator_of_mem (show w ∈ A from hw) (z (θ w).untopA)
  refine ⟨hiσ.congr (he σ), hiτ.congr (he τ), ?_⟩
  have hτle := hτ.measurableSpace_le_of_le hτT
  have hab := hσ.measurableSpace_mono hτ hστ
  calc
    _ =ᵐ[M] stoppedValue z' σ := (he σ).symm
    _ =ᵐ[M] M[z' (T+1) | hσ.measurableSpace] := heσ
    _ =ᵐ[M] M[M[z' (T+1) | hτ.measurableSpace] | hσ.measurableSpace] :=
      (condExp_condExp_of_le hab hτle).symm
    _ =ᵐ[M] M[stoppedValue z τ | hσ.measurableSpace] :=
      condExp_congr_ae (heτ.symm.trans (he τ))

end OptionalSampling

section PathStopping

open DiffusionUniqueness (Path ev pt shift)
open FiltrationTransportGeneric (ambient completedLaw Whole)

variable {X D : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure X} [IsProbabilityMeasure m] {P : Kernel X (Path X)} [IsMarkovKernel P]
  (G : ClosedForm (Lp ℝ 2 m) D)

/-- A continuous observable gives an almost surely continuous Dynkin process. -/
theorem ae_continuous_dynkin (hs : Stationary m P) {f b : X → ℝ}
    (hf : Continuous f) (hb : Measurable b) (hbp : MemLp b 2 m) :
    letI : MeasurableSpace (Path X) := ambient (law m P)
    ∀ᵐ w ∂completedLaw (law m P), Continuous (fun t => dynkin ev f b t w) := by
  let : MeasurableSpace (Path X) := ambient (law m P)
  have hm := measurable_time_eval (eval_progressive (m := m) (P := P))
  filter_upwards [ae_continuous_drift hm (measurePreserving_eval hs) hb (hbp.integrable (by norm_num))]
    with w hw
  exact ((hf.comp w.continuous).sub continuous_const).sub hw

/-- On each horizon the Dynkin process has one square-integrable majorant.
The factor (2C) accounts for the two endpoint observable values. -/
theorem dynkin_horizon_bound (hs : Stationary m P) {f b : X → ℝ} {C : ℝ}
    (hC : ∀ y, ‖f y‖ ≤ C) (hb : Measurable b) (hbp : MemLp b 2 m) (T : ℝ≥0) :
    letI : MeasurableSpace (Path X) := ambient (law m P)
    let M := completedLaw (law m P)
    let B := fun w => 2*C + drift ev (fun y => ‖b y‖) T w
    MemLp B 2 M ∧ ∀ᵐ w ∂M, ∀ t ≤ T, ‖dynkin ev f b t w‖ ≤ B w := by
  let : MeasurableSpace (Path X) := ambient (law m P)
  let M := completedLaw (law m P)
  have hm := measurable_time_eval (eval_progressive (m := m) (P := P))
  refine ⟨(memLp_const (2*C)).add (memLp_drift hm (measurePreserving_eval hs) hb.norm hbp.norm T), ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (T : ℝ)
  filter_upwards [ae_integrable_drift_horizon hm (measurePreserving_eval hs) hb.norm
    (hbp.integrable (by norm_num)).norm] with w hw t ht
  have hi := hw n
  have hle : (t : ℝ) ≤ (T : ℝ) := ht
  have hIn : Ioc (0 : ℝ) (T : ℝ) ⊆ Ioc 0 (n : ℝ) := Ioc_subset_Ioc_right hn
  have hm' : (∫ r in Ioc (0 : ℝ) (t : ℝ), ‖b (ev r.toNNReal w)‖) ≤
      ∫ r in Ioc (0 : ℝ) (T : ℝ), ‖b (ev r.toNNReal w)‖ :=
    setIntegral_mono_set (hi.mono_set hIn) (.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right hle))
  have hd : ‖drift ev b t w‖ ≤ drift ev (fun y => ‖b y‖) T w := by
    rw [drift_eq_setIntegral, drift_eq_setIntegral]
    exact (norm_integral_le_integral_norm _).trans hm'
  calc
    ‖dynkin ev f b t w‖ ≤ ‖f (ev t w)‖ + ‖f (ev 0 w)‖ + ‖drift ev b t w‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by
      linarith [hC (ev t w), hC (ev 0 w)]




theorem dynkin_bounded_optional_sampling
    (hM : DeterministicMarkov m P) (hs : Stationary m P)
    (hS : ∀ r : ℝ≥0, 0 < r → G.RepresentsQC (G.semigroup r) (pt P r))
    {f b : X → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C)
    (hb : Measurable b) (hbp : MemLp b 2 m)
    (hg : GeneratorPair G ((MemLp.of_bound hf.measurable.aestronglyMeasurable C
      (.of_forall hC)).toLp f) (hbp.toLp b))
    (T : ℝ≥0) {σ τ : Path X → WithTop ℝ≥0}
    (hσ : IsStoppingTime (filtration m P) σ) (hτ : IsStoppingTime (filtration m P) τ)
    (hστ : σ ≤ τ) (hτT : ∀ w, τ w ≤ ↑T) :
    letI : MeasurableSpace (Path X) := ambient (law m P)
    let M := completedLaw (law m P)
    let z := dynkin ev f b
    Integrable (stoppedValue z σ) M ∧ Integrable (stoppedValue z τ) M ∧
      stoppedValue z σ =ᵐ[M] M[stoppedValue z τ | hσ.measurableSpace] := by
  let : MeasurableSpace (Path X) := ambient (law m P)
  let M := completedLaw (law m P)
  have hfp : MemLp f 2 m := MemLp.of_bound hf.measurable.aestronglyMeasurable C (.of_forall hC)
  have hz := (dynkin_martingale G hM hs hS hf.measurable hb hfp hbp hg).1
  have hnull (t : ℝ≥0) (A : Set (Path X)) (hA : M A = 0) : MeasurableSet[filtration m P t] A := by
    refine ⟨∅, @MeasurableSet.empty _ (FiltrationTransportGeneric.history ev t), ?_⟩
    exact (measure_eq_zero_iff_ae_notMem.mp (show law m P A = 0 from hA)).mono fun _ hw => by simp [hw]
  have hc := ae_continuous_dynkin hs hf hb hbp
  obtain ⟨hB,hbd⟩ := dynkin_horizon_bound hs hC hb hbp (T+1)
  exact bounded_optional_sampling hz hnull hc T (hB.integrable (by norm_num)) hbd
    hσ hτ hστ hτT

end PathStopping

end Ginibre.Dirichlet.GeneratorMartingale
