import Ginibre.Fluct.T3ClockTight
import Ginibre.Fluct.T3DDSLevy
import Ginibre.Fluct.T2ChartSegment

/-! Moving-window estimates and same-clock error moments for T3. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology RealInnerProductSpace
open Ginibre.Dyn.JointCovariance (JointPath)
open Ginibre.Dyn.RelativeForm (RelDom relativeForm)
open Ginibre.Dirichlet.FiltrationTransportGeneric (ambient)
open Ginibre.ConfSpace (Conf)
open GinibrePalm (palmLaw)

namespace Ginibre.Fluct.T3

local notation "value" => relativeForm.incl

def H6 (L : T2.ModeData) (c : ClockData) : Prop := 0 < K c ∧ L.K = K c

def W1 (e : ℂ) (c : ClockData) (B : JointPath → ScalarPath)
    (P : ProbabilityMeasure PlanarPath) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ≥0), Function.Injective t → (∀ j, 0 < t j) →
    ∀ a b : ℝ, a ≤ b →
      Tendsto (fun T : ℝ≥0 => rootProb.map (fun w =>
        (macroPath e c T w, fun j => localError e B T (t j) a b w))) atTop
        (𝓝 (windowLimit c P t a b))

def CentreErrors (e : ℂ) (c : ClockData) (B : JointPath → ScalarPath)
    (P : ProbabilityMeasure PlanarPath) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ≥0), Function.Injective t → (∀ j, 0 < t j) →
    Tendsto (fun T : ℝ≥0 => rootProb.map (fun w =>
      (macroPath e c T w, fun j => (quarterPow T)⁻¹ * rawError e B (T*t j) w))) atTop
      (𝓝 (centreLimit c P t))

def NoTightSubsequence (e : ℂ) (B : JointPath → ScalarPath) : Prop :=
  ∀ a b : ℝ≥0, 0 < a → a < b → ∀ T : ℕ → ℝ≥0, Tendsto T atTop atTop →
    ¬ IsTightMeasureSet (Set.range (fun j =>
      ((rootProb.map (errorOn e B (T j) a b)) : Measure (TimeWindow a b))))

def errorMeanSquare (e : ℂ) (B : JointPath → ScalarPath) (T t : ℝ≥0) : ℝ :=
  ∫ w, (rawError e B (T*t) w)^2 ∂root

def ErrorMSD (e : ℂ) (c : ClockData) (B : JointPath → ScalarPath) : Prop :=
  ∀ t : ℝ≥0, 0 < t →
    (∀ T : ℝ≥0, MemLp (rawError e B (T*t)) 2 root) ∧
    Tendsto (fun T : ℝ≥0 => (halfPow T)⁻¹ * errorMeanSquare e B T t)
      atTop (𝓝 (4 * Real.sqrt (K c * (t : ℝ) / Real.pi)))

def RMSLimit (e : ℂ) (B : JointPath → ScalarPath) : Prop :=
  ∀ t : ℝ≥0, 0 < t →
    (∀ᶠ T : ℝ≥0 in atTop, 0 < errorMeanSquare e B T t) ∧
    Tendsto (fun T : ℝ≥0 => rootProb.map (fun w =>
      rawError e B (T*t) w / Real.sqrt (errorMeanSquare e B T t))) atTop
      (𝓝 StandardizedLaw)

def W2 (e : ℂ) (c : ClockData) (B : JointPath → ScalarPath)
    (P : ProbabilityMeasure PlanarPath) : Prop :=
  CentreErrors e c B P ∧ NoTightSubsequence e B ∧ ErrorMSD e c B ∧
    RMSLimit e B ∧ StandardizedMoments

set_option linter.dupNamespace false in
def T3 : Prop :=
  ∃ P : ProbabilityMeasure PlanarPath, IsFullPlanarWiener P ∧ WindowCovariance ∧
  ∃ L : T2.ModeData, ∀ e : ℂ, ‖e‖ = 1 →
    ∃ (c : ClockData) (B : JointPath → ScalarPath),
      ClockCorrector L e c ∧ FormClock e c ∧ ContinuousBrackets e c ∧ DDS e c B ∧
      H6 L c ∧ H8 e c P ∧ W1 e c B P ∧ W2 e c B P

def T3WithGraphPlanarClause : Prop := T3 ∧ Ginibre.Fluct.CompactPath

open private Ginibre.Fluct.T2.energy_left_eq_zero from Ginibre.Fluct.T2Assembly

/-- The energy of the clock corrector is strictly positive on the actual
directionwise clock data. H5 applies directly to this corrector. -/
theorem h6_of_clockCorrector {L : T2.ModeData} {e : ℂ} {c : ClockData}
    (he : ‖e‖ = 1) (hc : ClockCorrector L e c) : H6 L c := by
  refine ⟨?_, hc.2.2.2.2.2.2.2.1⟩
  by_contra! hK
  have hh : relativeForm.energy c.h c.h = 0 :=
    le_antisymm hK (relativeForm.nonneg c.h)
  have hdensity := T2.densityPinAll e c.u
  have hr : ∀ᵐ η ∂palmLaw, T2.rateDensity e c.u η - d = 0 := by
    apply T2.ginInf_determiningTests (fun η => T2.rateDensity e c.u η - d)
      (hdensity.2.1.sub (integrable_const d))
    intro j hj
    have hz := hc.2.2.2.2.2.2.2.2 j hj
    rw [Ginibre.Fluct.T2.energy_left_eq_zero hh j, mul_zero] at hz
    have hI : (∫ η, (T2.rateDensity e c.u η - d) * value j η ∂palmLaw) =
        ∫ η, (g e c.u η - d) * value j η ∂palmLaw :=
      integral_congr_ae ((ginInf_rateDensityAE e c.u).mono fun η hη => by dsimp; rw [hη])
    linarith only [hz, hI]
  have hd : 0 ≤ d := le_trans Ginibre.Static.DS0.staticDS0.1.le
    Ginibre.Static.DS0.staticDS0.2.2.2.1
  have hlt : d < 1 := by
    have h := Ginibre.Static.DS0.dCoef_le_41_47_uncond
    change d ≤ 41 / 47 at h
    linarith only [h]
  apply T2.ginInf_H5 e c.u he hdensity
  refine ⟨Real.sqrt d, Real.sqrt_nonneg _, (Real.sqrt_lt' (by norm_num)).2 (by norm_num; exact hlt), ?_⟩
  rw [Real.sq_sqrt hd]
  exact hr.mono fun η hη => le_of_eq (sub_eq_zero.mp hη)

/-- Uniform small-window clock averaging on the original occupation clock,
for an arbitrary deterministic origin at each scale. -/
theorem moving_clock_average {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (a : ℝ≥0 → ℝ≥0) (R : ℝ≥0) :
    InProb root atTop (fun (r : ℝ≥0) w =>
      sSup ((fun t : ℝ≥0 => |(r : ℝ)⁻¹ * (A e c (a r + r*t) w - A e c (a r) w) -
        (t : ℝ) * d|) '' Icc 0 R)) 0 := by
  simpa only [hc.2.2.2.2.2.2.2.2, A] using
    ginInf_clockL1Averages (g e c.u) (clockDensity_measurable e c.u)
      (clockDensity_integrable e c.u) a R

private theorem toLp_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ w, (f w)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ hw => by simp only [Real.inner_apply, hw, pow_two])

private theorem toLp_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = Real.sqrt (∫ w, (f w)^2 ∂μ) := by
  rw [← toLp_norm_sq hf, Real.sqrt_sq (norm_nonneg _)]

private theorem rooted_qc_L2 {j : RelDom} {f : Conf → ℝ} {v : JointPath → ScalarPath}
    (hv : QCPath j f v) (t : ℝ≥0) :
    ∃ h : MemLp (fun w => v w t) 2 root, ‖h.toLp _‖ = ‖value j‖ := by
  have he : (fun w => v w t) =ᵐ[root] fun w => value j (Y t w) := by
    have hval := (DiscreteCorrector.measurePreserving_Y t).quasiMeasurePreserving.ae
      (show f =ᵐ[palmLaw] value j from hv.1.2.2.symm)
    filter_upwards [hv.2.2.1,hval] with w hw hw'
    exact (hw t).trans hw'
  have hm := ((Lp.memLp (value j)).comp_measurePreserving (DiscreteCorrector.measurePreserving_Y t)).ae_eq he.symm
  refine ⟨hm,?_⟩
  rw [toLp_norm hm]
  have hsq : (∫ w, (v w t)^2 ∂root) = ‖value j‖^2 := by
    rw [integral_congr_ae (he.mono fun _ hw => congrArg (fun x : ℝ => x^2) hw)]
    rw [← integral_map (DiscreteCorrector.measurePreserving_Y t).measurable.aemeasurable
      ((Lp.stronglyMeasurable (value j)).measurable.pow_const 2).aestronglyMeasurable,
      (DiscreteCorrector.measurePreserving_Y t).map_eq]
    rw [← toLp_norm_sq (Lp.memLp (value j)), Lp.toLp_coeFn]
  rw [hsq, Real.sqrt_sq (norm_nonneg _)]

private def harmonicError (c : ClockData) (B : JointPath → ScalarPath) (t : ℝ≥0) (w : JointPath) : ℝ :=
  M c t w - B w (d.toNNReal*t)

private theorem raw_harmonic_error_difference {e : ℂ} {c : ClockData}
    (hc : FormClock e c) {B : JointPath → ScalarPath} (s : ℝ≥0) :
    rawError e B s =ᵐ[root] harmonicError c B s - (fun w => c.uPath w s - c.uPath w 0) := by
  filter_upwards [hc.2.2.2.2.2.2.1] with w hw
  simp only [rawError, harmonicError, Pi.sub_apply, (hw s).1]
  ring

/-- The physical error is in L² at every physical time, and its L² norm
differs from the harmonic error norm by at most twice the stationary corrector norm. -/
theorem error_norm_comparison {e : ℂ} {c : ClockData} {B : JointPath → ScalarPath}
    (hc : FormClock e c) (hb : ContinuousBrackets e c) (hB : DDS e c B) (s : ℝ≥0) :
    MemLp (rawError e B s) 2 root ∧
    |Real.sqrt (∫ w, (rawError e B s w)^2 ∂root) -
      Real.sqrt (∫ w, |A e c s w - (d.toNNReal*s : ℝ≥0)| ∂root)| ≤ 2 * ‖value c.u‖ := by
  obtain ⟨hu,huN⟩ := rooted_qc_L2 hc.1 s
  obtain ⟨hu0,hu0N⟩ := rooted_qc_L2 hc.1 0
  obtain ⟨hm,hmI⟩ := ginInf_ddsOptionalIsometry e c B hc hb hB s (d.toNNReal*s)
  have hdif := raw_harmonic_error_difference (B := B) hc s
  have hx := (hm.sub (hu.sub hu0)).ae_eq hdif.symm
  refine ⟨hx,?_⟩
  have he : hx.toLp _ = hm.toLp _ - (hu.toLp _ - hu0.toLp _) := by
    apply Lp.ext
    exact hx.coeFn_toLp.trans (hdif.trans
      ((Lp.coeFn_sub _ _).trans (hm.coeFn_toLp.sub
        ((Lp.coeFn_sub _ _).trans (hu.coeFn_toLp.sub hu0.coeFn_toLp)))).symm)
  rw [← toLp_norm hx, ← hmI, ← toLp_norm hm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [he]
  have eq : hm.toLp _ - (hu.toLp _ - hu0.toLp _) - hm.toLp _ =
      -(hu.toLp _ - hu0.toLp _) := by abel
  rw [eq, norm_neg]
  exact (norm_sub_le _ _).trans_eq (by rw [huN,hu0N]; ring)

open private Ginibre.Fluct.T3.forget_clock_completion
  from Ginibre.Fluct.T3DDSLevy

private theorem map_back_L2 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {p : Ω → Ω'} (hp : MeasurePreserving p μ ν)
    {f : Ω' → ℝ} (hf : AEStronglyMeasurable f ν) (h : MemLp (f ∘ p) 2 μ) :
    MemLp f 2 ν ∧ (∫ w, (f w)^2 ∂ν) = ∫ w, (f (p w))^2 ∂μ := by
  rw [← hp.map_eq] at hf ⊢
  refine ⟨(memLp_map_measure_iff hf hp.measurable.aemeasurable).mpr h, ?_⟩
  exact integral_map hp.measurable.aemeasurable
    (show AEStronglyMeasurable (fun w => (f w)^2) _ from by
      have he : (fun w => (f w)^2) = f*f := by
        funext w
        exact pow_two _
      rw [he]
      exact hf.mul hf)

private theorem rooted_env_secondMoment {c : ClockData} {e : ℂ} (hc : FormClock e c)
    (s : ℝ≥0) : ∃ h : MemLp (c.envMart c.h s) 2 root,
      ‖h.toLp _‖ = Real.sqrt (2*(s:ℝ)*K c) := by
  let hC := (hc.2.2.1.1 c.h).2.1 s
  have he : AEStronglyMeasurable (c.envMart c.h s) root := by
    -- Under the clock identity, the environment martingale has a Borel representative.
    have hrep : c.envMart c.h s =ᵐ[root]
        fun w => c.hPath w s - c.hPath w 0 - (c.clockPath w s - d*(s:ℝ))/2 := by
      filter_upwards [hc.2.2.2.2.2.2.1] with w hw
      have h := (hw s).2.2
      rw [(hw s).2.1] at h
      linarith only [h]
    exact (((((ContinuousMap.measurable_eval s).comp hc.2.1.2.1).sub
      ((ContinuousMap.measurable_eval 0).comp hc.2.1.2.1)).sub
      ((((ContinuousMap.measurable_eval s).comp hc.2.2.2.2.1).sub measurable_const).div_const 2)
      ).aestronglyMeasurable.congr hrep.symm)
  obtain ⟨hm, h⟩ := @map_back_L2 JointPath JointPath (ambient root) ContinuousMap.measurableSpace
    rootCompleted root id Ginibre.Fluct.T3.forget_clock_completion _ he hC
  refine ⟨hm,?_⟩
  rw [toLp_norm hm, h]
  congr 1
  let : MeasurableSpace JointPath := ambient root
  change (∫ w, (c.envMart c.h s w)^2 ∂rootCompleted) = 2 * (s:ℝ) * E c.h c.h
  simp only [pow_two]
  exact hc.2.2.1.2.2 c.h c.h s

/-- The macroscopic centered clock at a single observation time. -/
def scaledClockAt (c : ClockData) (T t : ℝ≥0) (w : JointPath) : ℝ :=
  (halfPow T)⁻¹ * (c.clockPath w (T*t) - d*((T*t:ℝ≥0):ℝ))

private theorem scaledClockAt_measurable {e : ℂ} {c : ClockData} (hc : FormClock e c) (T t : ℝ≥0) :
    Measurable (scaledClockAt c T t) :=
  (((ContinuousMap.measurable_eval _).comp hc.2.2.2.2.1).sub measurable_const).const_mul _

private theorem scaledClockAt_moment_bound {e : ℂ} {c : ClockData}
    (hc : FormClock e c) (T t : ℝ≥0) (hT : 1 ≤ T) :
    ∃ h : MemLp (scaledClockAt c T t) 2 root,
      ‖h.toLp _‖ ≤ 4 * ‖value c.h‖ + 2 * Real.sqrt (2*(t:ℝ)*K c) := by
  obtain ⟨hh,hhN⟩ := rooted_qc_L2 hc.2.1 (T*t)
  obtain ⟨h0,h0N⟩ := rooted_qc_L2 hc.2.1 0
  obtain ⟨hm,hmN⟩ := rooted_env_secondMoment hc (T*t)
  let f := (fun w => c.hPath w (T*t)) - (fun w => c.hPath w 0) - c.envMart c.h (T*t)
  have hf : MemLp f 2 root := (hh.sub h0).sub hm
  let a := 2*(halfPow T)⁻¹
  have hEq : scaledClockAt c T t =ᵐ[root] a • f := by
    filter_upwards [hc.2.2.2.2.2.2.1] with w hw
    simp only [scaledClockAt, ← (hw (T*t)).2.1, (hw (T*t)).2.2,
      a, f, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have h : MemLp (scaledClockAt c T t) 2 root := (hf.const_smul a).ae_eq hEq.symm
  refine ⟨h,?_⟩
  have he : h.toLp _ = a • (hh.toLp _ - h0.toLp _ - hm.toLp _) := by
    apply Lp.ext
    exact h.coeFn_toLp.trans (hEq.trans ((Lp.coeFn_smul a _).trans
      (((Lp.coeFn_sub _ _).trans (((Lp.coeFn_sub _ _).trans (hh.coeFn_toLp.sub h0.coeFn_toLp)).sub
        hm.coeFn_toLp)).const_smul a)).symm)
  have hD : 0 ≤ 2 * (t:ℝ) * K c := by positivity [relativeForm.nonneg c.h]
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hS : 1 ≤ halfPow T := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using hT')
  have ha : 0 ≤ a := by dsimp [a,halfPow]; positivity
  have h₁ : (halfPow T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS
  have h₂ : Real.sqrt (2 * ((T*t:ℝ≥0):ℝ) * K c) = halfPow T * Real.sqrt (2*(t:ℝ)*K c) := by
    rw [NNReal.coe_mul, show 2 * ((T:ℝ)*(t:ℝ)) * K c = (T:ℝ)*(2*(t:ℝ)*K c) by ring,
      Real.sqrt_mul (NNReal.coe_nonneg T)]
    rfl
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  have htri : ‖hh.toLp _ - h0.toLp _ - hm.toLp _‖ ≤
      ‖hh.toLp _‖ + ‖h0.toLp _‖ + ‖hm.toLp _‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  refine (mul_le_mul_of_nonneg_left htri ha).trans ?_
  rw [hhN,h0N,hmN,h₂]
  have hcancel : (halfPow T)⁻¹ * halfPow T = 1 := inv_mul_cancel₀ (by linarith)
  have hbd := mul_le_mul_of_nonneg_right h₁ (norm_nonneg (value c.h))
  dsimp only [a]
  nlinarith only [hbd, hcancel,
    congrArg (fun x : ℝ => x * Real.sqrt (2*(t:ℝ)*K c)) hcancel]

open private Ginibre.Fluct.T3.macroStepTest Ginibre.Fluct.T3.reference_macro_zero_ae
  from Ginibre.Fluct.T3ClockCLT

private theorem macroClock_pointLaw {P : ProbabilityMeasure PlanarPath} (hP : IsFullPlanarWiener P)
    (c : ClockData) (s : ℝ≥0) :
    (macroLaw P c : Measure MacroPath).map (fun w => (w s).2) =
      gaussianReal 0 (8*K c*(s:ℝ)).toNNReal := by
  let t : Fin 2 → ℝ≥0 := ![0,s]
  have ht : Monotone t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [t]
  have hh := macroStepTest_reference hP c t ht rfl (fun _ => 0) (fun _ => 1)
  have he : Ginibre.Fluct.T3.macroStepTest t (fun _ => 0) (fun _ => 1) =ᵐ[(macroLaw P c : Measure MacroPath)]
      (fun w => (w s).2) := by
    filter_upwards [Ginibre.Fluct.T3.reference_macro_zero_ae hP c] with w hw
    simp [Ginibre.Fluct.T3.macroStepTest, t, hw]
  rw [← Measure.map_congr he]
  simpa [t, mul_comm] using hh

open private Ginibre.Fluct.T3.stdGaussian_abs_first from Ginibre.Fluct.T3ReferenceLaws

private theorem gaussian_abs_first (v : ℝ≥0) :
    (∫ x, |x| ∂gaussianReal 0 v) = 2 * Real.sqrt (v:ℝ) / Real.sqrt (2*Real.pi) := by
  have hScale : (gaussianReal 0 1).map (fun x => Real.sqrt (v:ℝ) * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr
    exact Real.sq_sqrt v.2
  rw [← hScale, integral_map (by fun_prop) continuous_abs.aestronglyMeasurable]
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), integral_const_mul,
    Ginibre.Fluct.T3.stdGaussian_abs_first]
  ring

private def clippedAbs (R : ℝ) (hR : 0 ≤ R) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => min |x| R, continuous_abs.min continuous_const⟩
    R (fun x y => by
      have h (z : ℝ) : 0 ≤ min |z| R := le_min (abs_nonneg _) hR
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [min_le_right |y| R, h x], by linarith [min_le_right |x| R, h y]⟩)

/-- The second-moment bound makes truncation of the first absolute moment uniform. -/
private theorem abs_integral_clip {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : MemLp (id : ℝ → ℝ) 2 μ) {R : ℝ} (hR : 0 < R) :
    dist (∫ x, |x| ∂μ) (∫ x, clippedAbs R hR.le x ∂μ) ≤ (∫ x, x^2 ∂μ) / R := by
  have hi : Integrable (fun x : ℝ => |x|) μ := (h.integrable (by norm_num)).abs
  have hc := (clippedAbs R hR.le).integrable (μ := μ)
  have hEq : (∫ x, |x| ∂μ) - (∫ x, clippedAbs R hR.le x ∂μ) =
      ∫ x, |x| - clippedAbs R hR.le x ∂μ := (integral_sub hi hc).symm
  rw [Real.dist_eq,hEq, abs_of_nonneg (integral_nonneg fun x => sub_nonneg.mpr (min_le_left _ _)),
    ← integral_div]
  apply integral_mono (hi.sub hc) (h.integrable_sq.div_const R)
  intro x
  change |x| - min |x| R ≤ x^2 / R
  by_cases hx : |x| ≤ R
  · rw [min_eq_left hx, sub_self]; positivity
  · rw [min_eq_right (le_of_not_ge hx)]
    have hs := mul_le_mul_of_nonneg_left (le_of_not_ge hx) (abs_nonneg x)
    rw [← pow_two, sq_abs] at hs
    exact (sub_le_self _ hR.le).trans ((le_div_iff₀ hR).mpr hs)

private theorem tendsto_absolute_moments {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (ht : Tendsto μ l (𝓝 ν)) (hν : MemLp (id : ℝ → ℝ) 2 (ν : Measure ℝ))
    {C : ℝ} (hC : 0 ≤ C) (hμ : ∀ᶠ i in l, MemLp (id : ℝ → ℝ) 2 (μ i : Measure ℝ) ∧
      (∫ x, x^2 ∂(μ i : Measure ℝ)) ≤ C) :
    Tendsto (fun i => ∫ x, |x| ∂(μ i : Measure ℝ)) l (𝓝 (∫ x, |x| ∂(ν : Measure ℝ))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let D := C + (∫ x, x^2 ∂(ν : Measure ℝ))
  have hd : 0 ≤ D := add_nonneg hC (integral_nonneg fun _ => sq_nonneg _)
  let R := 4*(D+1)/ε
  have hR : 0 < R := by dsimp [R]; positivity
  have hDR : D/R ≤ ε/4 := by
    apply (div_le_iff₀ hR).mpr
    dsimp [R]
    field_simp
    linarith
  have hclip := ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (clippedAbs R hR.le)).continuousAt.tendsto.comp ht)
  filter_upwards [hμ, Metric.tendsto_nhds.mp hclip (ε/2) (by positivity)] with i hi hc
  have ha := abs_integral_clip hi.1 hR
  have hb := abs_integral_clip hν hR
  have hh := dist_triangle4 (∫ x, |x| ∂(μ i : Measure ℝ))
    (∫ x, clippedAbs R hR.le x ∂(μ i : Measure ℝ))
    (∫ x, clippedAbs R hR.le x ∂(ν : Measure ℝ))
    (∫ x, |x| ∂(ν : Measure ℝ))
  rw [dist_comm (∫ x, clippedAbs R hR.le x ∂(ν : Measure ℝ))
    (∫ x, |x| ∂(ν : Measure ℝ))] at hh
  have hB := ha.trans (div_le_div_of_nonneg_right hi.2 hR.le)
  have he : C/R + (∫ x, x^2 ∂(ν : Measure ℝ))/R = D/R := (add_div _ _ _).symm
  exact (hh.trans (add_le_add (add_le_add hB hc.le) hb)).trans_lt (by linarith only [hDR,he,hε])

private theorem scaledClockAt_abs_moment {P : ProbabilityMeasure PlanarPath} (hP : IsFullPlanarWiener P)
    {e : ℂ} {c : ClockData} (hc : FormClock e c) (hm : H8 e c P) (t : ℝ≥0) :
    Tendsto (fun T => ∫ w, |scaledClockAt c T t w| ∂root) atTop
      (𝓝 (4 * Real.sqrt (K c * (t:ℝ) / Real.pi))) := by
  let μ (T : ℝ≥0) := rootProb.map (scaledClockAt c T t)
  let v := (8*K c*(t:ℝ)).toNNReal
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v,inferInstance⟩
  let ev (w : MacroPath) := (w t).2
  have he : Continuous ev := (continuous_eval_const t).snd
  have hν : (macroLaw P c).map ev = ν := ProbabilityMeasure.toMeasure_injective (macroClock_pointLaw hP c t)
  have hM := (borelPathMaps.1 e c · hc.2.2.2.2.1)
  have hμ (T : ℝ≥0) : (rootProb.map (macroPath e c T)).map ev = μ T := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [μ,ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map he.measurable (hM T)]
    rfl
  have hl := ((ProbabilityMeasure.continuous_map he).continuousAt.tendsto.comp hm).congr hμ
  rw [hν] at hl
  let C := (4 * ‖value c.h‖ + 2 * Real.sqrt (2*(t:ℝ)*K c))^2
  have hsq : ∀ᶠ T in atTop, MemLp (id : ℝ → ℝ) 2 (μ T : Measure ℝ) ∧
      (∫ x, x^2 ∂(μ T : Measure ℝ)) ≤ C := by
    filter_upwards [eventually_ge_atTop (1:ℝ≥0)] with T hT
    obtain ⟨hh,hhN⟩ := scaledClockAt_moment_bound hc T t hT
    have hMeas := scaledClockAt_measurable hc T t
    simp only [μ, ProbabilityMeasure.toMeasure_map]
    refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id hMeas.aemeasurable).mpr hh, ?_⟩
    rw [integral_map hMeas.aemeasurable (by fun_prop)]
    change (∫ w, (scaledClockAt c T t w)^2 ∂root) ≤ C
    rw [← toLp_norm_sq hh]
    exact pow_le_pow_left₀ (norm_nonneg _) hhN 2
  have hlim := tendsto_absolute_moments hl (memLp_id_gaussianReal (p := 2)) (sq_nonneg _) hsq
  have hI (T : ℝ≥0) : (∫ x, |x| ∂(μ T : Measure ℝ)) = ∫ w, |scaledClockAt c T t w| ∂root := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map (scaledClockAt_measurable hc T t).aemeasurable
      continuous_abs.aestronglyMeasurable]
    rfl
  simp_rw [hI] at hlim
  have hK : 0 ≤ K c := relativeForm.nonneg c.h
  have hv : (v:ℝ) = 8*(K c*(t:ℝ)) := by
    change ((8*K c*(t:ℝ)).toNNReal:ℝ) = _
    rw [Real.coe_toNNReal _ (by positivity)]
    ring
  have hn : (∫ x, |x| ∂(ν : Measure ℝ)) = 4 * Real.sqrt (K c * (t:ℝ) / Real.pi) := by
    change (∫ x, |x| ∂gaussianReal 0 v) = _
    rw [gaussian_abs_first v, hv, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8), Real.sqrt_div (by positivity),
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8:ℝ) = 4*2 by norm_num, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
      norm_num
    rw [h8]
    field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne']
    ring
  rwa [hn] at hlim


private theorem positive_d : 0 < d :=
  Ginibre.Static.DS0.staticDS0.1.trans_le Ginibre.Static.DS0.staticDS0.2.2.2.1

private theorem quarterPow_inv_tendsto : Tendsto (fun T : ℝ≥0 => (quarterPow T)⁻¹) atTop (𝓝 0) := by
  have hT : Tendsto (fun T : ℝ≥0 => (T:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hT))

/-- The sharp second-moment limit uses H8, the same-clock optional isometry
and stationary L² bounds. No moving-window limit is needed for this clause. -/
theorem errorMSD_of_h8 {P : ProbabilityMeasure PlanarPath} (hP : IsFullPlanarWiener P)
    {e : ℂ} {c : ClockData} {B : JointPath → ScalarPath}
    (hc : FormClock e c) (hb : ContinuousBrackets e c) (hB : DDS e c B) (h8 : H8 e c P) :
    ErrorMSD e c B := by
  intro t _
  refine ⟨fun T => (error_norm_comparison hc hb hB (T*t)).1,?_⟩
  let f (T : ℝ≥0) := (halfPow T)⁻¹ * errorMeanSquare e B T t
  let q (T : ℝ≥0) := ∫ w, |scaledClockAt c T t w| ∂root
  have hq := scaledClockAt_abs_moment hP hc h8 t
  have hEq (T : ℝ≥0) : q T = (halfPow T)⁻¹ *
      (∫ w, |A e c (T*t) w - (d.toNNReal*(T*t):ℝ≥0)| ∂root) := by
    have hnn : 0 ≤ (halfPow T)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    simp only [q,scaledClockAt,abs_mul, abs_of_nonneg hnn,
      integral_const_mul, NNReal.coe_mul, Real.coe_toNNReal _ positive_d.le]
    congr 1
    apply integral_congr_ae
    filter_upwards [hc.2.2.2.2.2.2.1] with w hw
    rw [(hw (T*t)).2.1]
  have hS (T : ℝ≥0) (x : ℝ) :
      Real.sqrt ((halfPow T)⁻¹*x) = (quarterPow T)⁻¹*Real.sqrt x := by
    unfold quarterPow halfPow
    rw [Real.sqrt_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)), Real.sqrt_inv]
  have hdist : Tendsto (fun T => dist (Real.sqrt (q T)) (Real.sqrt (f T))) atTop (𝓝 0) := by
    have ht : Tendsto (fun T => (quarterPow T)⁻¹ * (2*‖value c.u‖)) atTop (𝓝 0) := by
      simpa only [zero_mul] using quarterPow_inv_tendsto.mul_const (2*‖value c.u‖)
    refine tendsto_const_nhds.squeeze ht (fun _ => dist_nonneg) fun T => ?_
    change dist (Real.sqrt (q T)) (Real.sqrt (f T)) ≤ _
    rw [dist_comm, Real.dist_eq, hEq T]
    dsimp only [f]
    have hq' : 0 ≤ (quarterPow T)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    simp only [hS, ← mul_sub, abs_mul, abs_of_nonneg hq']
    exact mul_le_mul_of_nonneg_left (error_norm_comparison hc hb hB (T*t)).2
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hf := hq.sqrt.congr_dist hdist
  have hNonneg : ∀ T, 0 ≤ f T := fun _ => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (integral_nonneg fun _ => sq_nonneg _)
  have hlim : 0 ≤ 4 * Real.sqrt (K c * (t:ℝ) / Real.pi) := by positivity
  simpa only [Real.sq_sqrt (hNonneg _), Real.sq_sqrt hlim] using hf.pow 2

/-- Strict positivity of the asymptotic mean-square coefficient gives eventual
positivity of the exact physical second moment in the RMS contract. -/
theorem errorMeanSquare_eventually_pos {L : T2.ModeData} {e : ℂ} {c : ClockData}
    {B : JointPath → ScalarPath} (hK : H6 L c) (hE : ErrorMSD e c B)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᶠ T : ℝ≥0 in atTop, 0 < errorMeanSquare e B T t := by
  have h : 0 < 4 * Real.sqrt (K c * (t:ℝ) / Real.pi) :=
    mul_pos (by norm_num) (Real.sqrt_pos_of_pos (div_pos (mul_pos hK.1 (NNReal.coe_pos.mpr ht)) Real.pi_pos))
  filter_upwards [(hE t ht).2.eventually (lt_mem_nhds h)] with T hT
  exact pos_of_mul_pos_right hT (inv_nonneg.mpr (Real.sqrt_nonneg _))


private theorem sqrtNNReal_atTop : Tendsto NNReal.sqrt atTop atTop := by
  apply NNReal.tendsto_coe_atTop.mp
  simpa only [Function.comp_def, id_eq, Real.coe_sqrt] using
    (Real.tendsto_sqrt_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id))

/-- The centered local clock increment after subtracting its mean slope. -/
def movingClockDeviation (e : ℂ) (c : ClockData) (T t : ℝ≥0)
    (w : JointPath) (x : ℝ) : ℝ :=
  (halfPow T)⁻¹ * (A e c (localTime T t x) w - A e c (T*t) w) - d*x

/-- Uniform affine approximation of the bracket around a positive macroscopic
centre, on a two-sided physical window of width proportional to `sqrt T`. -/
theorem moving_centered_clock_approx {e : ℂ} {c : ClockData} (hc : FormClock e c)
    {t : ℝ≥0} (ht : 0 < t) (R : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℝ≥0 => root {w | ∃ x ∈ Icc (-(R:ℝ)) (R:ℝ),
      ε < |movingClockDeviation e c T t w x|}) atTop (𝓝 0) := by
  let a (r : ℝ≥0) := r^2*t-r*R
  let Q (r : ℝ≥0) (s : ℝ≥0) (w : JointPath) :=
    (r:ℝ)⁻¹ * (A e c (a r+r*s) w - A e c (a r) w) - (s:ℝ)*d
  let S (r : ℝ≥0) (w : JointPath) := sSup ((fun s => |Q r s w|) '' Icc 0 (R+R))
  have hprob : Tendsto (fun r => root {w | ε/2 < |S r w|}) atTop (𝓝 0) := by
    simpa only [S,Q,sub_zero] using moving_clock_average hc a (R+R) (ε/2) (by positivity)
  have hR : ∀ᶠ r : ℝ≥0 in atTop, r*R ≤ r^2*t := by
    filter_upwards [eventually_ge_atTop (R/t)] with r hr
    rw [pow_two, mul_assoc]
    gcongr
    exact (div_le_iff₀ ht).mp hr
  have hest : ∀ᶠ r : ℝ≥0 in atTop,
      root {w | ∃ x ∈ Icc (-(R:ℝ)) (R:ℝ), ε < |movingClockDeviation e c (r^2) t w x|} ≤
        root {w | ε/2 < |S r w|} := by
    filter_upwards [hR] with r hr
    apply measure_mono_ae
    filter_upwards [hc.2.2.2.2.2.2.1] with w hw
    rintro ⟨x,hx,hbad⟩
    let s := (x+(R:ℝ)).toNNReal
    have hs : (s:ℝ) = x+(R:ℝ) := Real.coe_toNNReal _ (by linarith [hx.1])
    have hsR : s ≤ R+R := by
      apply NNReal.coe_le_coe.mp
      rw [hs,NNReal.coe_add]
      linarith [hx.2]
    have hA : Continuous (fun u => A e c u w) := by
      have hp : (fun u => A e c u w) = c.clockPath w := funext fun u => (hw u).2.1
      rw [hp]
      exact (c.clockPath w).continuous
    have hQ : Continuous (fun u => |Q r u w|) := by unfold Q; fun_prop
    have hb := ((isCompact_Icc : IsCompact (Icc 0 (R+R))).image hQ).bddAbove
    have hsB : |Q r s w| ≤ S r w := le_csSup hb (mem_image_of_mem _ ⟨bot_le,hsR⟩)
    have hRB : |Q r R w| ≤ S r w := le_csSup hb (mem_image_of_mem _ ⟨bot_le,le_self_add⟩)
    have hHalf : halfPow (r^2) = (r:ℝ) := by
      change Real.sqrt ((r^2:ℝ≥0):ℝ) = _
      exact Real.coe_sqrt.symm.trans (congrArg (fun r : ℝ≥0 => (r:ℝ)) (NNReal.sqrt_sq r))
    have hC : a r + r*R = r^2*t := tsub_add_cancel_of_le hr
    have hLoc : localTime (r^2) t x = a r+r*s := by
      have hn : 0 ≤ (((r^2*t:ℝ≥0):ℝ)+(r:ℝ)*x) := by
        have hx' : -((R:ℝ)*(r:ℝ)) ≤ (r:ℝ)*x := by
          nlinarith only [mul_le_mul_of_nonneg_left hx.1 (NNReal.coe_nonneg r)]
        have hr' := NNReal.coe_le_coe.mpr hr
        push_cast at hr' ⊢
        nlinarith only [hr',hx']
      apply NNReal.coe_injective
      rw [localTime,hHalf,Real.coe_toNNReal _ hn,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_mul,hs]
      change _ = (((r^2*t-r*R:ℝ≥0):ℝ)) + _
      rw [NNReal.coe_sub hr,NNReal.coe_mul,NNReal.coe_mul]
      ring
    have hd : movingClockDeviation e c (r^2) t w x = Q r s w - Q r R w := by
      unfold movingClockDeviation Q
      rw [hHalf,hLoc,hC,hs]
      ring
    rw [hd] at hbad
    have h := hbad.trans_le ((abs_sub _ _).trans (add_le_add hsB hRB))
    exact lt_of_lt_of_le (by linarith only [h]) (le_abs_self _)
  have h := tendsto_const_nhds.squeeze' hprob (Eventually.of_forall fun _ => bot_le) hest
  simpa only [Function.comp_def, NNReal.sq_sqrt] using h.comp sqrtNNReal_atTop


private def windowCentre {n : ℕ} (p : MacroPath × (Fin n → OffsetPath 0 0)) :
    MacroPath × (Fin n → ℝ) := (p.1,fun j => p.2 j ⟨0,le_rfl,le_rfl⟩)

private theorem windowCentre_continuous (n : ℕ) :
    Continuous (@windowCentre n) :=
  continuous_fst.prodMk (continuous_pi fun i =>
    (continuous_eval_const _).comp ((continuous_apply i).comp continuous_snd))

private theorem orientedCentre_map {P : ProbabilityMeasure PlanarPath}
    (hP : IsFullPlanarWiener P) (s : ℝ) :
    (twoSided P : Measure TwoSidedPath).map (fun b => oriented b s 0) =
      (normal01 : Measure ℝ).map (fun x => Real.sqrt |s| * x) := by
  have hh := gaussianReal_const_mul (twoSided_incrementLaw hP 0 (0-s/d)) (Real.sqrt d)
  change (twoSided P : Measure TwoSidedPath).map
    (fun b => Real.sqrt d * (b 0 - b (0-s/d))) = _
  rw [hh.map_eq]
  change _ = (gaussianReal 0 1).map (fun x => Real.sqrt |s| * x)
  rw [gaussianReal_map_const_mul, mul_one, mul_zero, mul_zero]
  congr 1
  apply NNReal.coe_injective
  change Real.sqrt d ^ 2 * (|(0:ℝ)-(0-s/d)|.toNNReal:ℝ) = Real.sqrt |s| ^ 2
  rw [Real.coe_toNNReal _ (abs_nonneg _), Real.sq_sqrt positive_d.le,
    Real.sq_sqrt (abs_nonneg _), sub_sub_cancel, abs_div, abs_of_pos positive_d]
  field_simp [positive_d.ne']

private theorem windowCentre_reference {P : ProbabilityMeasure PlanarPath}
    (hP : IsFullPlanarWiener P) (c : ClockData) {n : ℕ} (t : Fin n → ℝ≥0) :
    (windowLimit c P t 0 0).map windowCentre = centreLimit c P t := by
  let F (w : MacroPath × (Fin n → TwoSidedPath)) :=
    (w.1, fun j => oriented (w.2 j) ((w.1 (t j)).2) 0)
  let G (w : MacroPath × (Fin n → ℝ)) :=
    (w.1, fun j => Real.sqrt |(w.1 (t j)).2| * w.2 j)
  have hW := borelPathMaps.2.2.2.2 n t 0 0
  have hF : Measurable F := (windowCentre_continuous n).measurable.comp hW
  have hG : Measurable G := by unfold G; fun_prop
  apply ProbabilityMeasure.toMeasure_injective
  simp only [windowLimit,centreLimit,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (windowCentre_continuous n).measurable hW]
  change ((macroLaw P c : Measure MacroPath).prod (iidLaw n (twoSided P))).map F =
    ((macroLaw P c : Measure MacroPath).prod (iidLaw n normal01)).map G
  let μ := (macroLaw P c : Measure MacroPath)
  let ν := (iidLaw n (twoSided P) : Measure (Fin n → TwoSidedPath))
  let η := (iidLaw n normal01 : Measure (Fin n → ℝ))
  have hrow (w : MacroPath) :
      ν.map (fun b j => oriented (b j) ((w (t j)).2) 0) =
      η.map (fun b j => Real.sqrt |(w (t j)).2| * b j) := by
    change (Measure.pi fun _ : Fin n => (twoSided P : Measure TwoSidedPath)).map _ =
      (Measure.pi fun _ : Fin n => (normal01 : Measure ℝ)).map _
    have hf (j : Fin n) : Measurable (fun b : TwoSidedPath => oriented b ((w (t j)).2) 0) := by
      unfold oriented
      fun_prop
    have hg (j : Fin n) : Measurable (fun x : ℝ => Real.sqrt |(w (t j)).2| * x) := by fun_prop
    let (j : Fin n) : IsProbabilityMeasure
        ((twoSided P : Measure TwoSidedPath).map (fun b => oriented b ((w (t j)).2) 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hf j).aemeasurable).mpr inferInstance
    let (j : Fin n) : IsProbabilityMeasure
        ((normal01 : Measure ℝ).map (fun x => Real.sqrt |(w (t j)).2| * x)) :=
      (Measure.isProbabilityMeasure_map_iff (hg j).aemeasurable).mpr inferInstance
    rw [Measure.pi_map_pi (fun j => (hf j).aemeasurable),
      Measure.pi_map_pi (fun j => (hg j).aemeasurable)]
    simp_rw [orientedCentre_map hP]
  change (μ.prod ν).map F = (μ.prod η).map G
  have : IsProbabilityMeasure ((μ.prod ν).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  apply Measure.ext_prod
  intro U V hU hV
  rw [Measure.map_apply hF (hU.prod hV), Measure.map_apply hG (hU.prod hV),
    Measure.prod_apply (hF (hU.prod hV)), Measure.prod_apply (hG (hU.prod hV))]
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ U
  · have hfw : Measurable (fun (b : Fin n → TwoSidedPath) j => oriented (b j) ((w (t j)).2) 0) := by
      apply Measurable.of_eval
      intro j
      unfold oriented
      fun_prop
    have hgw : Measurable (fun b : Fin n → ℝ => fun j => Real.sqrt |(w (t j)).2| * b j) := by
      apply Measurable.of_eval
      intro j
      fun_prop
    change ν (Prod.mk w ⁻¹' (F ⁻¹' (U ×ˢ V))) = η (Prod.mk w ⁻¹' (G ⁻¹' (U ×ˢ V)))
    have hfS : Prod.mk w ⁻¹' (F ⁻¹' (U ×ˢ V)) =
        (fun b j => oriented (b j) ((w (t j)).2) 0) ⁻¹' V := by ext b; simp [F,hw]
    have hgS : Prod.mk w ⁻¹' (G ⁻¹' (U ×ˢ V)) =
        (fun b : Fin n → ℝ => fun j => Real.sqrt |(w (t j)).2| * b j) ⁻¹' V := by
      ext b; simp [G,hw]
    rw [hfS,hgS,← Measure.map_apply hfw hV, ← Measure.map_apply hgw hV,hrow]
  · have hfS : Prod.mk w ⁻¹' (F ⁻¹' (U ×ˢ V)) = ∅ := by ext b; simp [F,hw]
    have hgS : Prod.mk w ⁻¹' (G ⁻¹' (U ×ˢ V)) = ∅ := by ext b; simp [G,hw]
    rw [hfS,hgS,measure_empty,measure_empty]

/-- Exact centre evaluation of W1. The independent normals in the reference
are obtained by computing each conditional Gaussian row. -/
theorem centreErrors_of_windows {e : ℂ} {c : ClockData} {B : JointPath → ScalarPath}
    {P : ProbabilityMeasure PlanarPath} (hP : IsFullPlanarWiener P)
    (hc : FormClock e c) (hB : DDS e c B) (hW : W1 e c B P) :
    CentreErrors e c B P := by
  intro n t hinj hpos
  have h := (ProbabilityMeasure.continuous_map (windowCentre_continuous n)).continuousAt.tendsto.comp
    (hW n t hinj hpos 0 0 le_rfl)
  rw [windowCentre_reference hP c t] at h
  refine h.congr fun T => ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_map]
  have hL : Measurable (fun w => (macroPath e c T w, fun j => localError e B T (t j) 0 0 w)) :=
    (borelPathMaps.1 e c T hc.2.2.2.2.1).prodMk
      (Measurable.of_eval fun j => borelPathMaps.2.1 e B T (t j) 0 0 hB.1)
  rw [Measure.map_map (windowCentre_continuous n).measurable hL]
  congr 1
  funext w
  refine Prod.ext ?_ ?_
  · rfl
  funext j
  change (quarterPow T)⁻¹ * rawError e B (localTime T (t j) 0) w =
    (quarterPow T)⁻¹ * rawError e B (T*t j) w
  rw [show localTime T (t j) 0 = T*t j by simp only [localTime,mul_zero,add_zero, Real.toNNReal_coe]]


/-- On the original H8 witnesses one can also take the same-path DDS
realization, strict clock variance and the sharp physical error second moment. -/
theorem ginInf_H8_DDS_ErrorMSD :
    ∃ P : ProbabilityMeasure PlanarPath, IsFullPlanarWiener P ∧ WindowCovariance ∧
    ∃ L : T2.ModeData, ∀ e : ℂ, ‖e‖ = 1 →
      ∃ (c : ClockData) (B : JointPath → ScalarPath),
        ClockCorrector L e c ∧ FormClock e c ∧ ContinuousBrackets e c ∧ DDS e c B ∧
        H6 L c ∧ H8 e c P ∧ ErrorMSD e c B := by
  obtain ⟨L, _, _, _, h⟩ := ginInf_H8
  refine ⟨planarWiener,isFullPlanarWiener_planarWiener,windowCovariance,L,?_⟩
  intro e he
  obtain ⟨c,hc,hF,hb,h8⟩ := h e he
  obtain ⟨B,hB⟩ := ginInf_ddsExistence e c hF hb
  have hlim := h8 planarWiener isFullPlanarWiener_planarWiener
  exact ⟨c,B,hc,hF,hb,hB,h6_of_clockCorrector he hc,hlim,
    errorMSD_of_h8 isFullPlanarWiener_planarWiener hF hb hB hlim⟩


/-- The strict inverse of the linear-clock level, in local offset units. -/
def inverseWindowOffset (e : ℂ) (c : ClockData) (T t : ℝ≥0)
    (w : JointPath) (x : ℝ) : ℝ :=
  (((tau e c (d.toNNReal * localTime T t x) w):ℝ) - ((T*t:ℝ≥0):ℝ)) / halfPow T

private theorem localTime_window_cast {T t : ℝ≥0} {R : ℝ} {x : ℝ}
    (h : halfPow T * R ≤ ((T*t:ℝ≥0):ℝ)) (hx : -R ≤ x) :
    (localTime T t x:ℝ) = ((T*t:ℝ≥0):ℝ) + halfPow T*x := by
  unfold localTime
  refine Real.coe_toNNReal _ ?_
  have hR := mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg (T:ℝ))
  dsimp only [halfPow] at h ⊢
  nlinarith only [hR,h]

/-- On a window where the occupation clock is close to its affine approximation,
the strict inverse is uniformly close to the shifted offset forced by the
macroscopic clock value. This estimate permits flat clock intervals. -/
theorem moving_inverse_bound {e : ℂ} {c : ClockData} (hc : FormClock e c) :
    ∀ᵐ w ∂root, ∀ (T t : ℝ≥0) (R : ℝ≥0) (x δ : ℝ),
      0 < T → 0 < δ → halfPow T*(R:ℝ) ≤ ((T*t:ℝ≥0):ℝ) →
      x ∈ Icc (-(R:ℝ)) (R:ℝ) →
      |x - scaledClockAt c T t w/d| + δ ≤ (R:ℝ) →
      (∀ y ∈ Icc (-(R:ℝ)) (R:ℝ), |movingClockDeviation e c T t w y| < d*δ) →
      |inverseWindowOffset e c T t w x - (x-scaledClockAt c T t w/d)| ≤ δ := by
  filter_upwards [hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1] with w hw hm
  intro T t R x δ hT hδ hR hx hy hdev
  let r := halfPow T
  let m := ((T*t:ℝ≥0):ℝ)
  let a := fun q => A e c q w
  let z := scaledClockAt c T t w
  let y := x-z/d
  let v := d.toNNReal * localTime T t x
  have hr : 0 < r := Real.sqrt_pos_of_pos (NNReal.coe_pos.mpr hT)
  have hz : a (T*t) = d*m+r*z := by
    dsimp only [z,scaledClockAt,a,m,r]
    rw [← (hw (T*t)).2.1]
    field_simp [show halfPow T ≠ 0 from hr.ne']
    ring
  have hY : |y| ≤ (R:ℝ)-δ := by linarith only [hy]
  have hleft : y-δ ∈ Icc (-(R:ℝ)) (R:ℝ) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hY
    exact ⟨by linarith only [h₁],by linarith only [h₂,hδ]⟩
  have hright : y+δ ∈ Icc (-(R:ℝ)) (R:ℝ) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hY
    exact ⟨by linarith only [h₁,hδ],by linarith only [h₂]⟩
  have ha : Continuous a := ((c.clockPath w).continuous.congr fun q => (hw q).2.1.symm)
  have hv : (v:ℝ) = d*(m + r*x) := by
    rw [show (v:ℝ) = (d.toNNReal:ℝ) * (localTime T t x:ℝ) from NNReal.coe_mul _ _,
      Real.coe_toNNReal _ positive_d.le, localTime_window_cast hR hx.1]
  have hyEq : z+d*y = d*x := by
    dsimp only [y]
    field_simp [positive_d.ne']
    ring
  have hStep (q : ℝ) (hq : q ∈ Icc (-(R:ℝ)) (R:ℝ)) :
      |a (localTime T t q) - (a (T*t)+r*d*q)| < r*d*δ := by
    have hh := hdev q hq
    have hEq : a (localTime T t q) - (a (T*t)+r*d*q) =
        r * movingClockDeviation e c T t w q := by
      dsimp only [a,movingClockDeviation,r]
      field_simp [show halfPow T ≠ 0 from hr.ne']
      ring
    rw [hEq,abs_mul,abs_of_pos hr]
    exact (mul_lt_mul_of_pos_left hh hr).trans_eq (mul_assoc _ _ _).symm
  have hEqL : a (T*t) + r*d*(y-δ) = (v:ℝ)-r*d*δ := by
    rw [hz,hv]
    nlinarith only [hyEq, congrArg (fun x : ℝ => r*x) hyEq]
  have hEqU : a (T*t) + r*d*(y+δ) = (v:ℝ)+r*d*δ := by
    rw [hz,hv]
    nlinarith only [hyEq, congrArg (fun x : ℝ => r*x) hyEq]
  have hl := hStep (y-δ) hleft
  have hu := hStep (y+δ) hright
  rw [hEqL] at hl
  rw [hEqU] at hu
  exact window_inverse_sandwich ha hm.1 hm.2.1 hm.2.2 v
    (localTime T t (y-δ)) (localTime T t (y+δ)) hr
    (localTime_window_cast hR hleft.1) (localTime_window_cast hR hright.1) hl hu


private theorem centre_single_map {P : ProbabilityMeasure PlanarPath} (hP : IsFullPlanarWiener P)
    (c : ClockData) (t : ℝ≥0) :
    (centreLimit c P (fun _ : Fin 1 => t)).map (fun w => w.2 0) =
      (productLaw normal01 normal01).map
        (fun z => Real.sqrt (Real.sqrt (8*K c*(t:ℝ))) * Real.sqrt |z.1| * z.2) := by
  apply ProbabilityMeasure.toMeasure_injective
  let G (p : MacroPath × (Fin 1 → ℝ)) : MacroPath × (Fin 1 → ℝ) :=
    (p.1, fun j => Real.sqrt |(p.1 t).2| * p.2 j)
  have hG : Measurable G := by unfold G; fun_prop
  have hEval : Measurable (fun p : MacroPath × (Fin 1 → ℝ) => p.2 0) := by fun_prop
  let J (z : ℝ × ℝ) := Real.sqrt |z.1| * z.2
  have hJ : Measurable J := by unfold J; fun_prop
  let F (p : MacroPath × (Fin 1 → ℝ)) := ((p.1 t).2, p.2 0)
  have hF : Measurable F := by unfold F; fun_prop
  change (↑(((productLaw (macroLaw P c) (iidLaw 1 normal01)).map G).map
    (fun w => w.2 0)) : Measure ℝ) = _
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hEval hG]
  change ((macroLaw P c : Measure MacroPath).prod (iidLaw 1 normal01 : Measure (Fin 1 → ℝ))).map (J ∘ F) =
    ((normal01 : Measure ℝ).prod (normal01 : Measure ℝ)).map _
  rw [← Measure.map_map hJ hF]
  change (((macroLaw P c : Measure MacroPath).prod (iidLaw 1 normal01 : Measure (Fin 1 → ℝ))).map
    (Prod.map (fun w : MacroPath => (w t).2) (fun b : Fin 1 → ℝ => b 0))).map J = _
  rw [← Measure.map_prod_map _ _ ((ContinuousMap.measurable_eval t).snd) (measurable_pi_apply 0),
    macroClock_pointLaw hP]
  have hN : (iidLaw 1 normal01 : Measure (Fin 1 → ℝ)).map (fun a => a 0) =
      (normal01 : Measure ℝ) := (measurePreserving_eval (fun _ : Fin 1 => (normal01 : Measure ℝ)) 0).map_eq
  rw [hN]
  let k := Real.sqrt (8*K c*(t:ℝ))
  have hK : 0 ≤ K c := relativeForm.nonneg c.h
  have hkn : 0 ≤ k := Real.sqrt_nonneg _
  have hKLaw : gaussianReal 0 (8*K c*(t:ℝ)).toNNReal =
      (normal01 : Measure ℝ).map (fun z => k*z) := by
    change gaussianReal 0 _ = (gaussianReal 0 1).map _
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.coe_injective
    change ((8*K c*(t:ℝ)).toNNReal:ℝ) = k^2
    rw [Real.coe_toNNReal _ (by positivity), Real.sq_sqrt (by positivity)]
  rw [hKLaw, ← show (normal01 : Measure ℝ).map id = normal01 from Measure.map_id,
    Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_map hJ (by fun_prop)]
  simp only [Measure.map_id]
  congr 1
  funext z
  change Real.sqrt |k*z.1| * z.2 = _
  rw [abs_mul, abs_of_nonneg hkn, Real.sqrt_mul hkn]

private theorem rms_limit_ratio {q : ℝ} (hq : 0 < q) :
    Real.sqrt (Real.sqrt (8*q)) / Real.sqrt (4*Real.sqrt (q/Real.pi)) =
      Real.sqrt (Real.sqrt (Real.pi/2)) := by
  rw [← Real.sqrt_div (Real.sqrt_nonneg _)]
  congr 1
  let a := Real.sqrt (8*q)
  let b := 4*Real.sqrt (q/Real.pi)
  let c := Real.sqrt (Real.pi/2)
  change a/b = c
  have hb : 0 < b := mul_pos (by norm_num) (Real.sqrt_pos_of_pos (div_pos hq Real.pi_pos))
  apply (div_eq_iff hb.ne').mpr
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (show 0 ≤ c*b from mul_nonneg (Real.sqrt_nonneg _) hb.le)).mp
  rw [mul_pow]
  dsimp [a,b,c]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_pos.ne']
  ring

/-- The RMS normalization follows once the joint centre errors are identified.
The normalizing moment is the exact physical error moment. -/
theorem rmsLimit_of_centres {L : T2.ModeData} {e : ℂ} {c : ClockData}
    {B : JointPath → ScalarPath} {P : ProbabilityMeasure PlanarPath}
    (hP : IsFullPlanarWiener P) (hc : FormClock e c) (hB : DDS e c B) (hK : H6 L c)
    (hE : ErrorMSD e c B) (hCentres : CentreErrors e c B P) : RMSLimit e B := by
  intro t ht
  refine ⟨errorMeanSquare_eventually_pos hK hE ht, ?_⟩
  let ρ := (productLaw normal01 normal01 : ProbabilityMeasure (ℝ × ℝ))
  let q := Real.sqrt (Real.sqrt (8*K c*(t:ℝ)))
  let z (p : ℝ × ℝ) := q * Real.sqrt |p.1| * p.2
  let x (T : ℝ≥0) (w : JointPath) := (quarterPow T)⁻¹ * rawError e B (T*t) w
  let y (T : ℝ≥0) := Real.sqrt ((halfPow T)⁻¹ * errorMeanSquare e B T t)
  let r := Real.sqrt (4*Real.sqrt (K c*(t:ℝ)/Real.pi))
  have hx (T : ℝ≥0) : Measurable (x T) := by
    have hl := borelPathMaps.2.1 e B T t 0 0 hB.1
    have hm := (ContinuousMap.measurable_eval (⟨0,le_rfl,le_rfl⟩ : Icc (0:ℝ) 0)).comp hl
    convert hm using 1
    funext w
    change _ = (quarterPow T)⁻¹ * rawError e B (localTime T t 0) w
    rw [show localTime T t 0 = T*t by simp only [localTime,mul_zero,add_zero, Real.toNNReal_coe]]
  have hZ : Measurable z := by unfold z; fun_prop
  have hX : Tendsto (fun T => rootProb.map (x T)) atTop (𝓝 (ρ.map z)) := by
    have hC := hCentres 1 (fun _ => t) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => ht)
    have hEv : Continuous (fun p : MacroPath × (Fin 1 → ℝ) => p.2 0) :=
      (continuous_apply 0).comp continuous_snd
    have h := (ProbabilityMeasure.continuous_map hEv).continuousAt.tendsto.comp hC
    rw [centre_single_map hP] at h
    refine h.congr fun T => ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Function.comp_apply,ProbabilityMeasure.toMeasure_map]
    have hm : Measurable (fun w => (macroPath e c T w, fun _ : Fin 1 => x T w)) :=
      (borelPathMaps.1 e c T hc.2.2.2.2.1).prodMk (Measurable.of_eval fun _ => hx T)
    rw [Measure.map_map hEv.measurable hm]
    rfl
  have hDist : TendstoInDistribution x atTop z (fun _ => root) ρ :=
    ⟨fun T => (hx T).aemeasurable,hZ.aemeasurable,hX⟩
  have hy : Tendsto y atTop (𝓝 r) := (hE t ht).2.sqrt
  have hFinal := hDist.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop)
    (Y := fun T _ => (y T)⁻¹) (c := r⁻¹)
    (by
      have hr : 0 < r := Real.sqrt_pos_of_pos (mul_pos (by norm_num)
        (Real.sqrt_pos_of_pos (div_pos (mul_pos hK.1 (NNReal.coe_pos.mpr ht)) Real.pi_pos)))
      rw [tendstoInMeasure_iff_dist]
      intro ε hε
      apply tendsto_const_nhds.congr'
      filter_upwards [Metric.tendsto_nhds.mp (hy.inv₀ hr.ne') ε hε] with T hT
      simp [not_le.mpr hT])
    (fun _ => aemeasurable_const)
  have hmap : ρ.map (fun w => z w * r⁻¹) = StandardizedLaw := by
    unfold StandardizedLaw
    congr 1
    funext w
    have hq : q/r = Real.sqrt (Real.sqrt (Real.pi/2)) := by
      simpa only [q,r,show 8*K c*(t:ℝ) = 8*(K c*(t:ℝ)) by ring]
        using rms_limit_ratio (mul_pos hK.1 (NNReal.coe_pos.mpr ht))
    rw [← hq]
    simp only [z, div_eq_mul_inv]
    ring
  have hh := hFinal.tendsto
  change Tendsto (fun T => rootProb.map (fun w => x T w * (y T)⁻¹)) atTop
    (𝓝 (ρ.map (fun w => z w * r⁻¹))) at hh
  rw [hmap] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ≥0)] with T hT
  congr 1
  funext w
  have hq : 0 < quarterPow T := Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos (NNReal.coe_pos.mpr hT))
  have hS : y T = (quarterPow T)⁻¹ * Real.sqrt (errorMeanSquare e B T t) := by
    simp only [y,quarterPow,Real.sqrt_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)),Real.sqrt_inv,halfPow]
  rw [hS]
  simp only [x,div_eq_mul_inv,mul_inv_rev,inv_inv]
  calc
    _ = (((quarterPow T)⁻¹ * quarterPow T) * rawError e B (T*t) w) *
        (Real.sqrt (errorMeanSquare e B T t))⁻¹ := by ring
    _ = _ := by rw [inv_mul_cancel₀ hq.ne',one_mul]


open private Ginibre.Fluct.T3.density_increment_shift Ginibre.Fluct.T3.abs_density_bound
  Ginibre.Fluct.T3.raw_density_measurable Ginibre.Fluct.T3.integral_preserving
  from Ginibre.Fluct.T3ContinuousArray

private theorem density_window_L1 {f : Conf → ℝ} (hf : Measurable f) (hi : Integrable f palmLaw)
    {a b : ℝ≥0} (hab : a ≤ b) :
    (∫ w, |timeDensity f b w - timeDensity f a w| ∂root) ≤
      ((b-a:ℝ≥0):ℝ) * ∫ η, |f η| ∂palmLaw := by
  have h := Ginibre.Fluct.T3.density_increment_shift hf hi a (b-a)
  rw [add_tsub_cancel_of_le hab] at h
  rw [integral_congr_ae (h.mono fun w hw => congrArg (fun x : ℝ => |x|) hw)]
  let shift := Ginibre.Dyn.SegmentLaw.centeredFuture a
  change (∫ w, (fun z => |timeDensity f (b-a) z|) (shift w) ∂root) ≤ _
  rw [Ginibre.Fluct.T3.integral_preserving (DiscreteCorrector.measurePreserving_centeredFuture a)
    (Ginibre.Fluct.T3.raw_density_measurable hf (b-a)).abs]
  exact Ginibre.Fluct.T3.abs_density_bound hf hi (b-a)

/-- A macro/local cross term integrated over an overlap of width
`O(sqrt T)` vanishes in L¹ at the product normalization. -/
theorem mixed_window_bracket_vanish {f : Conf → ℝ} (hf : Measurable f) (hi : Integrable f palmLaw)
    (a b : ℝ≥0 → ℝ≥0) (hab : ∀ T, a T ≤ b T)
    (hwidth : ∃ C : ℝ≥0, ∀ᶠ T in atTop, b T - a T ≤ C * NNReal.sqrt T) :
    Tendsto (fun T : ℝ≥0 => ∫ w,
      |(halfPow T * quarterPow T)⁻¹ * (timeDensity f (b T) w - timeDensity f (a T) w)| ∂root)
      atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hwidth
  have hlim : Tendsto (fun T => (quarterPow T)⁻¹ * ((C:ℝ)*∫ η, |f η| ∂palmLaw)) atTop (𝓝 0) := by
    simpa only [zero_mul] using quarterPow_inv_tendsto.mul_const ((C:ℝ)*∫ η, |f η| ∂palmLaw)
  refine tendsto_const_nhds.squeeze' hlim
    (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [hC,eventually_gt_atTop (0:ℝ≥0)] with T hT hpos
  have hhalf : 0 < halfPow T := Real.sqrt_pos_of_pos (NNReal.coe_pos.mpr hpos)
  have hquart : 0 ≤ quarterPow T := Real.sqrt_nonneg _
  have hInv : 0 ≤ (halfPow T*quarterPow T)⁻¹ := inv_nonneg.mpr (mul_nonneg hhalf.le hquart)
  simp only [abs_mul,abs_of_nonneg hInv,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (density_window_L1 hf hi (hab T)) hInv).trans ?_
  have h'C : ((b T-a T:ℝ≥0):ℝ) ≤ (C:ℝ)*halfPow T := by
    have h := NNReal.coe_le_coe.mpr hT
    simpa only [NNReal.coe_mul,Real.coe_sqrt,halfPow] using h
  have hE : (halfPow T*quarterPow T)⁻¹ * ((C:ℝ)*halfPow T*(∫ η, |f η| ∂palmLaw)) =
      (quarterPow T)⁻¹ * ((C:ℝ)*(∫ η, |f η| ∂palmLaw)) := by
    rw [mul_inv_rev]
    have hcancel := inv_mul_cancel₀ hhalf.ne'
    calc
      _ = (halfPow T)⁻¹ * halfPow T *
          ((quarterPow T)⁻¹ * ((C:ℝ)*(∫ η, |f η| ∂palmLaw))) := by ring
      _ = _ := by rw [hcancel,one_mul]
  rw [← hE]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h'C
    (integral_nonneg fun _ => abs_nonneg _)) hInv


private def unitWave (x : ℝ) : ℂ := Complex.exp ((x:ℂ) * Complex.I)

private theorem unitWave_continuous : Continuous unitWave := by unfold unitWave; fun_prop

private theorem norm_unitWave (x : ℝ) : ‖unitWave x‖ = 1 := by
  simp [unitWave,Complex.norm_exp,Complex.mul_re]

private theorem gaussian_wave (v : ℝ≥0) :
    (∫ x, unitWave x ∂gaussianReal 0 v) = (Real.exp (-(v:ℝ)/2) : ℂ) := by
  rw [show (∫ x, unitWave x ∂gaussianReal 0 v) = charFun (gaussianReal 0 v) 1 by
    rw [charFun_apply_real]; simp [unitWave], charFun_gaussianReal]
  push_cast
  simp [neg_div]

private def pairDifference (x : Fin 2 → ℝ) := x 1 - x 0

private theorem pairDifference_continuous : Continuous pairDifference := (continuous_apply 1).sub (continuous_apply 0)

private theorem centre_pair_wave {P : ProbabilityMeasure PlanarPath} (c : ClockData)
    (t : Fin 2 → ℝ≥0) :
    (∫ z, unitWave (pairDifference z.2) ∂(centreLimit c P t : Measure (MacroPath × (Fin 2 → ℝ)))) =
      ∫ w, (Real.exp (-(|(w (t 0)).2| + |(w (t 1)).2|)/2):ℂ) ∂(macroLaw P c : Measure MacroPath) := by
  let Q := (iidLaw 2 normal01 : Measure (Fin 2 → ℝ))
  let H (w : MacroPath) (b : Fin 2 → ℝ) :=
    fun j => Real.sqrt |(w (t j)).2| * b j
  let G (w : MacroPath × (Fin 2 → ℝ)) := (w.1,H w.1 w.2)
  have hG : Measurable G := by unfold G H; fun_prop
  have hF : Continuous (fun z : MacroPath × (Fin 2 → ℝ) => unitWave (pairDifference z.2)) :=
    unitWave_continuous.comp (pairDifference_continuous.comp continuous_snd)
  change (∫ z, unitWave (pairDifference z.2) ∂((productLaw (macroLaw P c) (iidLaw 2 normal01)).map G).toMeasure) = _
  rw [ProbabilityMeasure.toMeasure_map, integral_map hG.aemeasurable hF.aestronglyMeasurable]
  change (∫ z, unitWave (pairDifference (H z.1 z.2)) ∂((macroLaw P c : Measure MacroPath).prod Q)) = _
  have hI : Integrable (fun z : MacroPath × (Fin 2 → ℝ) => unitWave (pairDifference (H z.1 z.2)))
      ((macroLaw P c : Measure MacroPath).prod Q) :=
    (integrable_const (1:ℝ)).mono' ((hF.measurable.comp hG).aestronglyMeasurable)
      (.of_forall fun _ => (norm_unitWave _).le)
  rw [integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards [] with w
  let a : Fin 2 → ℝ := ![-Real.sqrt |(w (t 0)).2|,Real.sqrt |(w (t 1)).2|]
  let L (b : Fin 2 → ℝ) := ∑ j, a j * b j
  have hL : Measurable L := Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).const_mul _
  have hEq (b : Fin 2 → ℝ) : pairDifference (H w b) = L b := by
    simp [pairDifference,H,L,a,Fin.sum_univ_two]; ring
  simp_rw [hEq]
  rw [← integral_map hL.aemeasurable unitWave_continuous.aestronglyMeasurable]
  change (∫ x, unitWave x ∂((Measure.pi fun _ : Fin 2 => gaussianReal 0 1).map L)) = _
  rw [show (Measure.pi fun _ : Fin 2 => gaussianReal 0 1).map L =
      gaussianReal 0 (∑ j : Fin 2, (a j ^ 2).toNNReal * 1) from
    FDD.gaussianProduct_map_weightedSum _ a, gaussian_wave]
  congr 2
  rw [Fin.sum_univ_two]
  simp only [mul_one,NNReal.coe_add,a,
    Matrix.cons_val_zero,Matrix.cons_val_one,neg_sq,Real.sq_sqrt (abs_nonneg _),
    Real.coe_toNNReal _ (abs_nonneg _)]

private def waveCeiling (P : ProbabilityMeasure PlanarPath) (c : ClockData) (t : ℝ≥0) : ℝ :=
  ∫ w, Real.exp (-|(w t).2|/2) ∂(macroLaw P c : Measure MacroPath)

private theorem waveCeiling_lt_one {P : ProbabilityMeasure PlanarPath} (hP : IsFullPlanarWiener P)
    {c : ClockData} (hK : 0 < K c) {t : ℝ≥0} (ht : 0 < t) :
    waveCeiling P c t < 1 := by
  let ν := (macroLaw P c : Measure MacroPath)
  let f (w : MacroPath) := Real.exp (-|(w t).2|/2)
  have hF : Continuous f := by unfold f; fun_prop
  have hbd (w : MacroPath) : f w ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (by norm_num))
  have hi : Integrable f ν := (integrable_const (1:ℝ)).mono' hF.aestronglyMeasurable
    (.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_pos (show 0 < f w from Real.exp_pos _)]; exact hbd w)
  have hv : (8*K c*(t:ℝ)).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr
    (mul_pos (mul_pos (by norm_num) hK) (NNReal.coe_pos.mpr ht))).ne'
  have hMeas : Measurable (fun w : MacroPath => (w t).2) := (ContinuousMap.measurable_eval t).snd
  have hNs : ∀ᵐ w ∂ν, (w t).2 ≠ 0 := by
    let := nullSingletonClass_gaussianReal (μ := 0) hv
    rw [ae_iff]
    simp only [not_not]
    change ν ((fun w : MacroPath => (w t).2) ⁻¹' {0}) = 0
    rw [← Measure.map_apply hMeas (measurableSet_singleton 0),macroClock_pointLaw hP,measure_singleton]
  have hf : ∀ᵐ w ∂ν, f w < 1 := hNs.mono fun w hw =>
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (abs_pos.mpr hw)) (by norm_num))
  have hJ : Integrable (fun w => 1 - f w) ν := (integrable_const _).sub hi
  have hnonneg : 0 ≤ (∫ w, (1 - f w) ∂ν) := integral_nonneg fun w => sub_nonneg.mpr (hbd w)
  have hne : (∫ w, (1 - f w) ∂ν) ≠ 0 := by
    intro hz
    have hEq := (integral_eq_zero_iff_of_nonneg (fun w => show 0 ≤ 1 - f w from sub_nonneg.mpr (hbd w)) hJ).mp hz
    obtain ⟨w,hw,hw'⟩ := (hf.and hEq).exists
    simp only [Pi.zero_apply] at hw'
    exact (ne_of_gt (sub_pos.mpr hw)) hw'
  have hp := lt_of_le_of_ne hnonneg (Ne.symm hne)
  rw [integral_sub (integrable_const _) hi] at hp
  simpa [waveCeiling, f, ν, measureReal_def] using hp

private theorem centre_pair_wave_le {P : ProbabilityMeasure PlanarPath} (c : ClockData)
    (t : Fin 2 → ℝ≥0) :
    ‖∫ z, unitWave (pairDifference z.2) ∂(centreLimit c P t : Measure (MacroPath × (Fin 2 → ℝ)))‖
      ≤ waveCeiling P c (t 0) := by
  rw [centre_pair_wave c t]
  refine (norm_integral_le_integral_norm _).trans ?_
  let f (w : MacroPath) := Real.exp (-(|(w (t 0)).2|+|(w (t 1)).2|)/2)
  let h (w : MacroPath) := Real.exp (-|(w (t 0)).2|/2)
  have hf : Continuous f := by unfold f; fun_prop
  have hh : Continuous h := by unfold h; fun_prop
  have hp (w : MacroPath) : f w ≤ h w := Real.exp_le_exp.mpr (by linarith only [abs_nonneg ((w (t 1)).2)])
  have hb (w : MacroPath) : h w ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (by norm_num))
  have hi : Integrable h (macroLaw P c : Measure MacroPath) :=
    (integrable_const (1:ℝ)).mono' hh.aestronglyMeasurable (.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_pos (show 0 < h w from Real.exp_pos _)]; exact hb w)
  have hj : Integrable f (macroLaw P c : Measure MacroPath) :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_pos (show 0 < f w from Real.exp_pos _)]; exact (hp w).trans (hb w))
  change (∫ w, ‖(f w : ℂ)‖ ∂(macroLaw P c : Measure MacroPath)) ≤ ∫ w, h w ∂(macroLaw P c : Measure MacroPath)
  have hpos (w : MacroPath) : 0 < f w := Real.exp_pos _
  simp only [Complex.norm_real,Real.norm_eq_abs, abs_of_pos (hpos _)]
  exact integral_mono hj hi hp

/-- The two-point conditional normals force stochastic discontinuity at
every positive time, ruling out tightness along any diverging scale sequence. -/
theorem noTightSubsequence_of_centres {L : T2.ModeData} {e : ℂ} {c : ClockData}
    {B : JointPath → ScalarPath} {P : ProbabilityMeasure PlanarPath}
    (hP : IsFullPlanarWiener P) (hc : FormClock e c) (hB : DDS e c B)
    (hK : H6 L c) (hCentres : CentreErrors e c B P) :
    NoTightSubsequence e B := by
  intro a b ha hab T hT htight
  let μ (n : ℕ) := rootProb.map (errorOn e B (T n) a b)
  have hm : IsCompact (closure (range μ)) := isCompact_closure_of_isTightMeasureSet (by
    have hE : {((p : ProbabilityMeasure (TimeWindow a b)) : Measure (TimeWindow a b)) | p ∈ range μ} =
        range (fun n => (μ n : Measure (TimeWindow a b))) := by ext x; simp
    exact hE ▸ htight)
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨ν, -, hν : Tendsto _ _ _⟩ :=
    hm.ultrafilter_le_nhds (U.map μ)
      ((by simp : (U.map μ : Filter (ProbabilityMeasure (TimeWindow a b))) ≤ 𝓟 (range μ)).trans
        (monotone_principal subset_closure))
  let s₀ : Icc a b := ⟨a,le_rfl,hab.le⟩
  let s (k : ℕ) : Icc a b := ⟨a+(b-a)/(k+1),le_self_add,
    (add_le_add_right (div_le_self (bot_le : (0:ℝ≥0) ≤ b-a)
      (le_add_of_nonneg_left (bot_le : (0:ℝ≥0) ≤ k))) a).trans_eq
      (add_tsub_cancel_of_le hab.le)⟩
  have hs (k : ℕ) : s₀ < s k := lt_add_of_pos_right _ (div_pos (tsub_pos_of_lt hab) (by positivity))
  have hsLim : Tendsto s atTop (𝓝 s₀) := by
    apply tendsto_subtype_rng.mpr
    apply NNReal.tendsto_coe.mp
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [s,s₀,NNReal.coe_add,NNReal.coe_div,NNReal.coe_sub hab.le,
      NNReal.coe_natCast,NNReal.coe_one,NNReal.coe_mul,NNReal.coe_inv,one_div,div_eq_mul_inv,one_mul,mul_zero,add_zero]
      using (tendsto_const_nhds (x := (a:ℝ))).add (h.const_mul ((b:ℝ)-(a:ℝ)))
  have hrow (k : ℕ) :
      ‖∫ w, unitWave (w (s k) - w s₀) ∂(ν : Measure (TimeWindow a b))‖ ≤ waveCeiling P c a := by
    let t : Fin 2 → ℝ≥0 := ![a,(s k).val]
    have hInj : Function.Injective t := by
      intro i j hij
      have h : a < ((s k):ℝ≥0) := hs k
      fin_cases i <;> fin_cases j <;> simp_all [t, h.ne, h.ne']
    have hp : ∀ i, 0 < t i := by intro i; fin_cases i <;> simp [t,ha,ha.trans_le (s k).2.1]
    let ev (w : TimeWindow a b) : Fin 2 → ℝ := ![w s₀,w (s k)]
    have hEV : Continuous ev := continuous_pi fun i => by
      fin_cases i <;> exact continuous_eval_const _
    have hL := (hCentres 2 t hInj hp).comp hT
    have hS : Continuous (Prod.snd : MacroPath × (Fin 2 → ℝ) → Fin 2 → ℝ) := continuous_snd
    have hR := ((ProbabilityMeasure.continuous_map hS).continuousAt.tendsto.comp hL).mono_left hU
    have heq (n : ℕ) : (μ n).map ev = (rootProb.map (fun w =>
        (macroPath e c (T n) w, fun j => (quarterPow (T n))⁻¹ * rawError e B (T n*t j) w))).map Prod.snd := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [μ,ProbabilityMeasure.toMeasure_map]
      have hBorel : Measurable (errorOn e B (T n) a b) := borelPathMaps.2.2.1 e B (T n) a b hB.1
      have hRight : Measurable (fun w =>
          (macroPath e c (T n) w, fun j => (quarterPow (T n))⁻¹ * rawError e B (T n*t j) w)) :=
        (borelPathMaps.1 e c (T n) hc.2.2.2.2.1).prodMk (Measurable.of_eval fun j => by
          have h := (ContinuousMap.measurable_eval
            (⟨0,le_rfl,le_rfl⟩ : Icc (0:ℝ) 0)).comp (borelPathMaps.2.1 e B (T n) (t j) 0 0 hB.1)
          change Measurable (fun w => (quarterPow (T n))⁻¹ * rawError e B (localTime (T n) (t j) 0) w) at h
          rw [show localTime (T n) (t j) 0 = T n*t j by
            simp only [localTime,mul_zero,add_zero,Real.toNNReal_coe]] at h
          exact h)
      rw [Measure.map_map hEV.measurable hBorel,Measure.map_map hS.measurable hRight]
      congr 1
      funext w j
      fin_cases j <;> rfl
    have hEq : ν.map ev = (centreLimit c P t).map Prod.snd := tendsto_nhds_unique
      (((ProbabilityMeasure.continuous_map hEV).continuousAt.tendsto.comp hν).congr heq) hR
    have hw : (∫ w, unitWave (w (s k)-w s₀) ∂(ν : Measure (TimeWindow a b))) =
        ∫ z, unitWave (pairDifference z.2) ∂(centreLimit c P t : Measure (MacroPath × (Fin 2 → ℝ))) := by
      have hW := unitWave_continuous.comp pairDifference_continuous
      conv_lhs => change ∫ w, (unitWave ∘ pairDifference) (ev w) ∂(ν : Measure (TimeWindow a b))
      rw [← integral_map hEV.measurable.aemeasurable hW.aestronglyMeasurable,
        ← ProbabilityMeasure.toMeasure_map, hEq, ProbabilityMeasure.toMeasure_map,
        integral_map hS.measurable.aemeasurable hW.aestronglyMeasurable]
      rfl
    rw [hw]
    exact centre_pair_wave_le c t
  have hConv : Tendsto (fun k => ∫ w, unitWave (w (s k)-w s₀) ∂(ν : Measure (TimeWindow a b))) atTop (𝓝 1) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := (ν : Measure (TimeWindow a b))) (f := fun _ => (1:ℂ)) (fun _ => (1:ℝ))
      (.of_forall fun k => (unitWave_continuous.comp
        ((continuous_eval_const (s k)).sub (continuous_eval_const s₀))).aestronglyMeasurable)
      (.of_forall fun _ => .of_forall fun w => (norm_unitWave _).le)
      (integrable_const _) (.of_forall fun w => by
        have h := unitWave_continuous.continuousAt.tendsto.comp
          (((w.continuous.continuousAt.tendsto.comp hsLim).sub tendsto_const_nhds) :
            Tendsto (fun k => w (s k)-w s₀) atTop (𝓝 (w s₀-w s₀)))
        simpa [unitWave,Function.comp_def] using h)
    simpa using h
  have hOne : 1 ≤ waveCeiling P c a := by
    simpa using le_of_tendsto hConv.norm (.of_forall hrow)
  exact (not_le_of_gt (waveCeiling_lt_one hP hK.1 ha)) hOne


private theorem window_secondMoment_tail {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (t : ℝ≥0) {F : ℝ} (hF : 0 < F) :
    ∀ᶠ T : ℝ≥0 in atTop, root {w | F < |scaledClockAt c T t w|} ≤
      ENNReal.ofReal ((4 * ‖value c.h‖ + 2 * Real.sqrt (2*(t:ℝ)*K c))^2 / F^2) := by
  filter_upwards [eventually_ge_atTop (1:ℝ≥0)] with T hT
  obtain ⟨h,hN⟩ := scaledClockAt_moment_bound hc T t hT
  let f (w : JointPath) := ENNReal.ofReal ((scaledClockAt c T t w)^2)
  have hm : AEMeasurable f root := by
    unfold f
    exact ((scaledClockAt_measurable hc T t).pow_const 2).ennreal_ofReal.aemeasurable
  have hp : 0 < F^2 := pow_pos hF 2
  have hSub : {w | F < |scaledClockAt c T t w|} ⊆ {w | ENNReal.ofReal (F^2) ≤ f w} := by
    intro w hw
    change F < |scaledClockAt c T t w| at hw
    change ENNReal.ofReal (F^2) ≤ ENNReal.ofReal ((scaledClockAt c T t w)^2)
    apply ENNReal.ofReal_le_ofReal
    simpa only [sq_abs] using pow_le_pow_left₀ hF.le hw.le 2
  refine (measure_mono hSub).trans ((meas_ge_le_lintegral_div hm (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top).trans ?_)
  dsimp only [f]
  rw [← ofReal_integral_eq_lintegral_ofReal h.integrable_sq
    (.of_forall fun _ => by positivity), ← ENNReal.ofReal_div_of_pos hp, ← toLp_norm_sq h]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hN 2) hp.le)

private theorem eventually_start_inside (t : ℝ≥0) (ht : 0 < t) (R : ℝ≥0) :
    ∀ᶠ T : ℝ≥0 in atTop, halfPow T * (R:ℝ) ≤ ((T*t:ℝ≥0):ℝ) := by
  filter_upwards [sqrtNNReal_atTop.eventually (eventually_ge_atTop (R/t))] with T hT
  have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mp hT) (show 0 ≤ NNReal.sqrt T from bot_le)
  rw [← mul_assoc, ← pow_two, NNReal.sq_sqrt] at h
  simpa only [NNReal.coe_mul, Real.coe_sqrt, halfPow] using NNReal.coe_le_coe.mpr h

/-- The actual inverse clock has the shifted offset predicted by the
macroscopic clock, uniformly in a compact offset interval in probability. -/
theorem moving_inverse_convergence {e : ℂ} {c : ClockData} (hc : FormClock e c)
    {t : ℝ≥0} (ht : 0 < t) (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℝ≥0 => root {w | ∃ x ∈ Icc a b, ε <
      |inverseWindowOffset e c T t w x - (x-scaledClockAt c T t w/d)|}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ζ hζ
  let η := (min ζ 1).toReal
  have hη : 0 < η := ENNReal.toReal_pos (ne_of_gt (lt_min hζ zero_lt_one))
    (ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top))
  have hz : ENNReal.ofReal η ≤ ζ := by
    dsimp only [η]
    rw [ENNReal.ofReal_toReal (ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top))]
    exact min_le_left _ _
  let C := (4 * ‖value c.h‖ + 2 * Real.sqrt (2*(t:ℝ)*K c))^2
  let F := 1+C/(η/2)
  have hF : 0 < F := by dsimp only [F,C]; positivity
  have hF1 : 1 ≤ F := le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by positivity))
  have hF2 : C/F^2 ≤ η/2 := by
    apply (div_le_iff₀ (pow_pos hF 2)).mpr
    have h₁ : C ≤ η/2*F := by unfold F; field_simp; linarith
    exact h₁.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hF1) (mul_nonneg hη.le hF.le)])
  let R : ℝ≥0 := (|a| + |b| + F/d + ε).toNNReal
  have hR : (R:ℝ) = |a| + |b| + F/d + ε := Real.coe_toNNReal _ (by positivity [positive_d])
  have hCl := moving_centered_clock_approx hc ht R
    (show 0 < d*ε/2 by positivity [positive_d])
  filter_upwards [window_secondMoment_tail hc t hF, eventually_start_inside t ht R,
    eventually_gt_atTop (0:ℝ≥0), hCl.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (show 0 < η/2 by positivity)))]
    with T hTail hStart hT hClose
  let U := {w | F < |scaledClockAt c T t w|}
  let V := {w | ∃ x ∈ Icc (-(R:ℝ)) (R:ℝ), d*ε/2 < |movingClockDeviation e c T t w x|}
  have hSub : ∀ᵐ w ∂root, (∃ x ∈ Icc a b, ε <
      |inverseWindowOffset e c T t w x - (x-scaledClockAt c T t w/d)|) → w ∈ U ∪ V := by
    filter_upwards [moving_inverse_bound hc] with w hw
    rintro ⟨x,hX,hbad⟩
    by_contra hNo
    have hU : |scaledClockAt c T t w| ≤ F := le_of_not_gt fun h => hNo (Or.inl h)
    have hDe : ∀ y ∈ Icc (-(R:ℝ)) (R:ℝ), |movingClockDeviation e c T t w y| < d*ε := by
      intro y hy
      exact (le_of_not_gt fun h => hNo (Or.inr ⟨y,hy,h⟩)).trans_lt (by linarith [mul_pos positive_d hε])
    have hx : |x| ≤ |a| + |b| := abs_le.mpr
      ⟨by linarith only [hX.1,neg_abs_le a,abs_nonneg b],
        by linarith only [hX.2,le_abs_self b,abs_nonneg a]⟩
    have hD : 0 ≤ F/d := div_nonneg hF.le positive_d.le
    have hxR : x ∈ Icc (-(R:ℝ)) (R:ℝ) := abs_le.mp (hx.trans (by rw [hR]; linarith))
    have hY : |x - scaledClockAt c T t w/d| + ε ≤ (R:ℝ) := by
      rw [hR]
      have hh := abs_sub x (scaledClockAt c T t w/d)
      rw [abs_div, abs_of_pos positive_d] at hh
      linarith only [hh,hx,div_le_div_of_nonneg_right hU positive_d.le]
    exact not_lt_of_ge (hw T t R x ε hT hε hStart hxR hY hDe) hbad
  refine ((measure_mono_ae hSub).trans (measure_union_le U V)).trans ?_
  refine (add_le_add ((show root U ≤ ENNReal.ofReal (C/F^2) from hTail).trans
    (ENNReal.ofReal_le_ofReal hF2)) (show root V ≤ ENNReal.ofReal (η/2) from hClose.le)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  exact hz

/-- All W2 conclusions follow on the same witnesses from the moving-window
limit, the already constructed H8 law, and strict clock variance. -/
theorem w2_of_windows {L : T2.ModeData} {e : ℂ} {c : ClockData}
    {B : JointPath → ScalarPath} {P : ProbabilityMeasure PlanarPath}
    (hP : IsFullPlanarWiener P) (hc : FormClock e c) (hb : ContinuousBrackets e c)
    (hB : DDS e c B) (hK : H6 L c) (h8 : H8 e c P) (hW : W1 e c B P) :
    W2 e c B P := by
  have hCentres := centreErrors_of_windows hP hc hB hW
  have hE := errorMSD_of_h8 hP hc hb hB h8
  exact ⟨hCentres,noTightSubsequence_of_centres hP hc hB hK hCentres,hE,
    rmsLimit_of_centres hP hc hB hK hE hCentres,standardizedMoments⟩

/-- Remaining existence obligation. All the stipulated laws must use the
same directionwise clock and the same DDS path. -/
def GinibreWindowLimitOpen : Prop :=
  ∃ P : ProbabilityMeasure PlanarPath, IsFullPlanarWiener P ∧
  ∃ L : T2.ModeData, ∀ e : ℂ, ‖e‖ = 1 →
    ∃ (c : ClockData) (B : JointPath → ScalarPath),
      ClockCorrector L e c ∧ FormClock e c ∧ ContinuousBrackets e c ∧ DDS e c B ∧
      H8 e c P ∧ W1 e c B P

/-- The remaining window limit is equivalent to the T3 endpoint. -/
theorem t3_iff_window_limit : T3 ↔ GinibreWindowLimitOpen := by
  constructor
  · rintro ⟨P,hP,_,L,h⟩
    refine ⟨P,hP,L,?_⟩
    intro e he
    obtain ⟨c,B,hC,hF,hb,hB,_,h8,hW,_⟩ := h e he
    exact ⟨c,B,hC,hF,hb,hB,h8,hW⟩
  · rintro ⟨P,hP,L,h⟩
    refine ⟨P,hP,windowCovariance,L,?_⟩
    intro e he
    obtain ⟨c,B,hC,hF,hb,hB,h8,hW⟩ := h e he
    have hK := h6_of_clockCorrector he hC
    exact ⟨c,B,hC,hF,hb,hB,hK,h8,hW,w2_of_windows hP hF hb hB hK h8 hW⟩

theorem t3WithGraphPlanarClause_iff_window_limit : T3WithGraphPlanarClause ↔ GinibreWindowLimitOpen :=
  ⟨fun h => t3_iff_window_limit.mp h.1, fun h => ⟨t3_iff_window_limit.mpr h, FDD.ginInf_H7a⟩⟩

end Ginibre.Fluct.T3
