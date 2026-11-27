import Ginibre.Dyn.PalmVarianceCoefficient
import Ginibre.Dyn.FullEnvironmentIdentification
import Ginibre.Dyn.LabelOccupation

/-! Physical displacement and force moments at the counted Palm root. -/

set_option autoImplicit false

noncomputable section

namespace Ginibre.Dyn.PhysicalEndpointVariance

open Filter MeasureTheory Set
open scoped NNReal ENNReal RealInnerProductSpace Topology

open GinibrePalm (palmLaw)
open Ginibre.ConfSpace (Conf)
open JointCovariance (JointPath)
open RootLaw (rootLaw countedWindow)
open RootedReversal (Dcoord Acoord measurable_Dcoord measurable_Acoord measurable_bDir)
open PalmVarianceCoefficient (sigma zeta dDir)
open RelativeForm (relativeForm forceLp)
open Ginibre.Static
open Ginibre.Dirichlet.BoundedResolventSpectrum (HalfGraph)

private abbrev time (T : ℝ≥0) : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))

local instance (T : ℝ≥0) : IsFiniteMeasure (time T) where
  measure_univ_lt_top := by simp [time, Real.volume_Ioc]

private def forceEval (e : ℂ) (s : ℝ) (w : JointPath) : ℝ :=
  Force2.bDir e (w s.toNNReal).2

private theorem measurable_envTime :
    Measurable (fun p : ℝ × JointPath => (p.2 p.1.toNNReal).2) :=
  FullEnvironmentIdentification.measurable_Y.comp
    ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)

private theorem measurable_forceEval (e : ℂ) : Measurable (Function.uncurry (forceEval e)) :=
  (measurable_bDir e).comp measurable_envTime

private theorem envTime_preserving (s : ℝ) :
    MeasurePreserving (fun w : JointPath => (w s.toNNReal).2) rootLaw palmLaw :=
  ⟨(ContinuousMap.measurable_eval _).snd, RootedEndpoints.ginInf_rootLaw.2.2.1 _⟩

/-- The physical vector force accumulated by the carried tag on the rooted path. -/
def forceTime (T : ℝ≥0) (w : JointPath) : ℂ :=
  ∫ s in (0 : ℝ)..(T : ℝ), Force2.b (w s.toNNReal).2

theorem ae_forceTime_integrable (T : ℝ≥0) :
    ∀ᵐ w ∂rootLaw, IntervalIntegrable (fun s : ℝ => Force2.b (w s.toNNReal).2) volume 0 T := by
  let g (p : ℝ × JointPath) := Force2.b (p.2 p.1.toNNReal).2
  have hm : Measurable g := LabelOccupation.measurable_b.comp measurable_envTime
  have hi : Integrable Force2.b palmLaw := Force2.b_memLp.integrable one_le_two
  have h : Integrable g ((time T).prod rootLaw) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨.of_forall fun s => (envTime_preserving s).integrable_comp_of_integrable hi, ?_⟩
    have hnorm (s : ℝ) :
        (∫ w, ‖g (s,w)‖ ∂rootLaw) = ∫ η, ‖Force2.b η‖ ∂palmLaw :=
      calc
        _ = ∫ η, ‖Force2.b η‖ ∂rootLaw.map (fun w : JointPath => (w s.toNNReal).2) :=
          (integral_map (envTime_preserving s).measurable.aemeasurable
            LabelOccupation.measurable_b.norm.aestronglyMeasurable).symm
        _ = _ := by rw [(envTime_preserving s).map_eq]
    simp_rw [hnorm]
    exact integrable_const _
  filter_upwards [h.prod_left_ae] with w hw
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr hw

/-- The drift used by rooted reversal is the directional projection of the
physical vector force integral, on the full-measure integrability set. -/
theorem ae_Acoord_eq_physical (T : ℝ≥0) :
    ∀ᵐ w ∂rootLaw, ∀ e : ℂ, Acoord e T w = inner ℝ e (forceTime T w) := by
  filter_upwards [ae_forceTime_integrable T] with w hw
  intro e
  let L : ℂ →L[ℝ] ℝ := (innerSL ℝ) e
  change (∫ s in (0 : ℝ)..(T : ℝ), L (Force2.b (w s.toNNReal).2)) =
    L (∫ s in (0 : ℝ)..(T : ℝ), Force2.b (w s.toNNReal).2)
  rw [intervalIntegral.integral_of_le T.coe_nonneg, intervalIntegral.integral_of_le T.coe_nonneg]
  exact L.integral_comp_comm hw.1

/-- Projection of the physical driver after subtracting the accumulated force. -/
def driver (e : ℂ) (T : ℝ≥0) (w : JointPath) : ℝ := Dcoord e T w - Acoord e T w

def reverseDriver (e : ℂ) (T : ℝ≥0) (w : JointPath) : ℝ :=
  -Dcoord e T w - Acoord e T w

theorem ae_driver_eq_physical (e : ℂ) (T : ℝ≥0) :
    driver e T =ᵐ[rootLaw] fun w =>
      inner ℝ e ((w T).1 - (w 0).1 - forceTime T w) := by
  filter_upwards [ae_Acoord_eq_physical T] with w hw
  rw [inner_sub_right, ← hw e]
  rfl

private theorem measurable_driver (e : ℂ) (T : ℝ≥0) : Measurable (driver e T) :=
  (measurable_Dcoord e T).sub (measurable_Acoord e T)

private theorem measurable_reverseDriver (e : ℂ) (T : ℝ≥0) :
    Measurable (reverseDriver e T) :=
  (measurable_Dcoord e T).neg.sub (measurable_Acoord e T)

/-- Reversal provides the law of the second driver without any independence assumption. -/
theorem driver_eq_reverse_in_law (e : ℂ) (T : ℝ≥0) :
    rootLaw.map (driver e T) = rootLaw.map (reverseDriver e T) := by
  have hm : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := measurable_fst.sub measurable_snd
  have h := congrArg (Measure.map (fun p : ℝ × ℝ => p.1 - p.2))
    (RootedEndpoints.ginInf_rootedPathReversal.2 e T)
  have hm' : Measurable (fun w => (-Dcoord e T w, Acoord e T w)) :=
    ((measurable_Dcoord e T).neg).prodMk (measurable_Acoord e T)
  rw [Measure.map_map hm ((measurable_Dcoord e T).prodMk (measurable_Acoord e T)),
    Measure.map_map hm hm'] at h
  exact h

def v (e : ℂ) (T : ℝ≥0) : ℝ := ∫ w, (Dcoord e T w)^2 ∂rootLaw
def forceSecond (e : ℂ) (T : ℝ≥0) : ℝ := ∫ w, (Acoord e T w)^2 ∂rootLaw

/-- The exact two-time conclusion at the ordinary closed relative form. -/
def TwoTimeTarget : Prop :=
  countedWindow (Metric.ball (0 : ℂ) 1) = rootLaw ∧ IsProbabilityMeasure rootLaw ∧
  (∀ s : ℝ≥0, rootLaw.map (fun w : JointPath => (w s).2) = palmLaw) ∧
  ∀ (f g : RelativeForm.V) (s t : ℝ≥0), s ≤ t →
    Integrable (fun w : JointPath => f (w s).2 * g (w t).2) rootLaw ∧
    (∫ w : JointPath, f (w s).2 * g (w t).2 ∂rootLaw) =
      inner ℝ f (relativeForm.semigroup (t-s) g)

/-- The two moments of the rooted scalar Brownian driver that E4 uses from E3. -/
def RootedDriverMoments : Prop :=
  ∀ (e : ℂ), ‖e‖ = 1 → ∀ T : ℝ≥0,
    Integrable (fun w => (driver e T w)^2) rootLaw ∧
    (∫ w, (driver e T w)^2 ∂rootLaw) = (T : ℝ) ∧
    Integrable (fun w => (driver e T w)^4) rootLaw ∧
    (∫ w, (driver e T w)^4 ∂rootLaw) = 3 * (T : ℝ)^2

private theorem integral_reverse_pow (e : ℂ) (T : ℝ≥0) (n : ℕ)
    (h : Integrable (fun w => (driver e T w)^n) rootLaw) :
    Integrable (fun w => (reverseDriver e T w)^n) rootLaw ∧
    (∫ w, (reverseDriver e T w)^n ∂rootLaw) = ∫ w, (driver e T w)^n ∂rootLaw := by
  have hm : Measurable (fun x : ℝ => x^n) := measurable_id.pow_const n
  have hd := measurable_driver e T
  have hr := measurable_reverseDriver e T
  refine ⟨?_, ?_⟩
  · apply (integrable_map_measure hm.aestronglyMeasurable hr.aemeasurable).mp
    rw [← driver_eq_reverse_in_law]
    exact (integrable_map_measure hm.aestronglyMeasurable hd.aemeasurable).mpr h
  · rw [← integral_map hr.aemeasurable hm.aestronglyMeasurable,
      ← driver_eq_reverse_in_law, integral_map hd.aemeasurable hm.aestronglyMeasurable]

private theorem fourth_sub_half_le (x y : ℝ) :
    ((x-y)/2)^4 ≤ (x^4 + y^4)/2 := by
  have h : ((x-y)/2)^2 ≤ (x^2 + y^2)/2 := by
    nlinarith only [sq_nonneg (x+y)]
  have h' := pow_le_pow_left₀ (sq_nonneg ((x-y)/2)) h 2
  nlinarith only [h', sq_nonneg (x^2-y^2)]

/-- The physical variance identity follows from reversal and the driver's
second moment. -/
theorem endpoint_second_of_driver (e : ℂ) (T : ℝ≥0)
    (hb₂ : Integrable (fun w => (driver e T w)^2) rootLaw)
    (hm₂ : (∫ w, (driver e T w)^2 ∂rootLaw) = (T : ℝ)) :
    Integrable (fun w => (Dcoord e T w)^2) rootLaw ∧
    Integrable (fun w => (Acoord e T w)^2) rootLaw ∧
    v e T = (T : ℝ) - forceSecond e T := by
  obtain ⟨hr₂, hrm₂⟩ := integral_reverse_pow e T 2 hb₂
  let b := driver e T
  let c := reverseDriver e T
  have hsum (w : JointPath) :
      (Dcoord e T w)^2 + (Acoord e T w)^2 = (b w ^ 2 + c w ^ 2) / 2 := by
    dsimp [b, c, driver, reverseDriver]
    ring
  have hi₂ := (hb₂.add hr₂).div_const 2
  have hiD : Integrable (fun w => (Dcoord e T w)^2) rootLaw :=
    hi₂.mono' ((measurable_Dcoord e T).pow_const 2).aestronglyMeasurable
      (.of_forall fun w => by
        change ‖Dcoord e T w ^ 2‖ ≤ (b w ^ 2 + c w ^ 2) / 2
        rw [Real.norm_of_nonneg (sq_nonneg _), ← hsum]
        linarith only [sq_nonneg (Acoord e T w)])
  have hiA : Integrable (fun w => (Acoord e T w)^2) rootLaw :=
    hi₂.mono' ((measurable_Acoord e T).pow_const 2).aestronglyMeasurable
      (.of_forall fun w => by
        change ‖Acoord e T w ^ 2‖ ≤ (b w ^ 2 + c w ^ 2) / 2
        rw [Real.norm_of_nonneg (sq_nonneg _), ← hsum]
        linarith only [sq_nonneg (Dcoord e T w)])
  refine ⟨hiD, hiA, ?_⟩
  have hh := integral_congr_ae (μ := rootLaw) (.of_forall hsum)
  rw [integral_add hiD hiA, integral_div, integral_add hb₂ hr₂, hrm₂, hm₂] at hh
  dsimp [v, forceSecond]
  linarith

/-- Reversal and convexity transfer the directional fourth-moment bound from
the physical driver to the displacement. -/
theorem endpoint_fourth_of_driver (e : ℂ) (T : ℝ≥0)
    (hb₄ : Integrable (fun w => (driver e T w)^4) rootLaw)
    (hm₄ : (∫ w, (driver e T w)^4 ∂rootLaw) ≤ 3 * (T : ℝ)^2) :
    Integrable (fun w => (Dcoord e T w)^4) rootLaw ∧
    (∫ w, (Dcoord e T w)^4 ∂rootLaw) ≤ 3 * (T : ℝ)^2 := by
  obtain ⟨hr₄, hrm₄⟩ := integral_reverse_pow e T 4 hb₄
  let b := driver e T
  let c := reverseDriver e T
  have h4 (w : JointPath) : Dcoord e T w ^ 4 ≤ (b w ^ 4 + c w ^ 4) / 2 := by
    have hh : Dcoord e T w = (b w - c w) / 2 := by
      dsimp [b, c, driver, reverseDriver]
      ring
    nth_rw 1 [hh]
    exact fourth_sub_half_le _ _
  have hi₄ := (hb₄.add hr₄).div_const 2
  have hiD4 : Integrable (fun w => (Dcoord e T w)^4) rootLaw :=
    hi₄.mono' ((measurable_Dcoord e T).pow_const 4).aestronglyMeasurable
      (.of_forall fun w => by
        change ‖Dcoord e T w ^ 4‖ ≤ (b w ^ 4 + c w ^ 4) / 2
        rw [Real.norm_of_nonneg (by positivity)]
        exact h4 w)
  refine ⟨hiD4, ?_⟩
  have hh := integral_mono hiD4 hi₄ h4
  change (∫ w, Dcoord e T w ^ 4 ∂rootLaw) ≤
    ∫ w, (driver e T w ^ 4 + reverseDriver e T w ^ 4) / 2 ∂rootLaw at hh
  rw [integral_div, integral_add hb₄ hr₄, hrm₄] at hh
  linarith

private theorem forceSq_eval_integrable (e : ℂ) (s : ℝ) :
    Integrable (fun w => forceEval e s w ^ 2) rootLaw := by
  have hf : MemLp (forceEval e s) 2 rootLaw :=
    (Force2.bDir_memLp e).comp_measurePreserving (envTime_preserving s)
  exact MemLp.integrable_sq hf

private theorem integral_forceSq_eval (e : ℂ) (s : ℝ) :
    (∫ w, forceEval e s w ^ 2 ∂rootLaw) = ∫ η, Force2.bDir e η ^ 2 ∂palmLaw := by
  have hm := (envTime_preserving s).measurable
  calc
    _ = ∫ η, Force2.bDir e η ^ 2 ∂rootLaw.map (fun w : JointPath => (w s.toNNReal).2) :=
      (integral_map hm.aemeasurable ((measurable_bDir e).pow_const 2).aestronglyMeasurable).symm
    _ = _ := by rw [(envTime_preserving s).map_eq]

private theorem abs_mul_le_avg (x y : ℝ) : ‖x*y‖ ≤ (x^2+y^2)/2 := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith only [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]

private def forcePair (e : ℂ) (p : ℝ × ℝ) (w : JointPath) : ℝ :=
  forceEval e p.1 w * forceEval e p.2 w

private theorem forceSquare_integrable_comp (e : ℂ) (T : ℝ≥0)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Integrable (fun p : (ℝ × ℝ) × JointPath => forceEval e (f p.1) p.2 ^ 2)
      (((time T).prod (time T)).prod rootLaw) := by
  have hcomp : Measurable (fun p : (ℝ × ℝ) × JointPath => (f p.1, p.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  have hm : Measurable (fun p : (ℝ × ℝ) × JointPath => forceEval e (f p.1) p.2 ^ 2) :=
    ((measurable_forceEval e).comp hcomp).pow_const 2
  refine (integrable_prod_iff (μ := (time T).prod (time T)) (ν := rootLaw)
    hm.aestronglyMeasurable).mpr ⟨.of_forall fun p => forceSq_eval_integrable e (f p), ?_⟩
  change Integrable (fun p : ℝ × ℝ => ∫ w, ‖forceEval e (f p) w ^ 2‖ ∂rootLaw)
    ((time T).prod (time T))
  simp only [Real.norm_of_nonneg (sq_nonneg _), integral_forceSq_eval]
  exact integrable_const _

private theorem forcePair_integrable (e : ℂ) (T : ℝ≥0) :
    Integrable (Function.uncurry (forcePair e)) (((time T).prod (time T)).prod rootLaw) := by
  have h₁ : Measurable (fun p : (ℝ × ℝ) × JointPath => (p.1.1, p.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have h₂ : Measurable (fun p : (ℝ × ℝ) × JointPath => (p.1.2, p.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  have hm := ((measurable_forceEval e).comp h₁).mul ((measurable_forceEval e).comp h₂)
  exact ((forceSquare_integrable_comp e T measurable_fst).add
      (forceSquare_integrable_comp e T measurable_snd)).div_const 2 |>.mono'
        hm.aestronglyMeasurable (.of_forall fun p => abs_mul_le_avg _ _)

private theorem time_integral_mul (e : ℂ) (T : ℝ≥0) (w : JointPath) :
    (∫ p, forcePair e p w ∂(time T).prod (time T)) = Acoord e T w ^ 2 := by
  unfold Acoord
  rw [intervalIntegral.integral_of_le T.coe_nonneg]
  change (∫ p : ℝ × ℝ, forceEval e p.1 w * forceEval e p.2 w ∂(time T).prod (time T)) =
    (∫ s, forceEval e s w ∂time T)^2
  simpa only [pow_two] using
    (integral_prod_mul (μ := time T) (ν := time T) (fun s => forceEval e s w)
      (fun s => forceEval e s w))

theorem integrable_forceSecond (e : ℂ) (T : ℝ≥0) :
    Integrable (fun w => Acoord e T w ^ 2) rootLaw :=
  ((forcePair_integrable e T).integral_prod_right).congr (.of_forall (time_integral_mul e T))

private theorem forceSecond_fubini (e : ℂ) (T : ℝ≥0) :
    forceSecond e T =
      ∫ p, (∫ w, forcePair e p w ∂rootLaw) ∂(time T).prod (time T) := by
  calc
    _ = ∫ w, ∫ p, forcePair e p w ∂(time T).prod (time T) ∂rootLaw :=
      integral_congr_ae (.of_forall fun w => (time_integral_mul e T w).symm)
    _ = _ := (integral_integral_swap (forcePair_integrable e T)).symm

/-- Stationarity and square integrability of the force give the finite-time
bound before any semigroup identification. -/
theorem forceSecond_le_timeSq (e : ℂ) (T : ℝ≥0) :
    forceSecond e T ≤ (T : ℝ)^2 * ‖forceLp e‖^2 := by
  let μ := (time T).prod (time T)
  let g (p : (ℝ × ℝ) × JointPath) :=
    (forceEval e p.1.1 p.2 ^ 2 + forceEval e p.1.2 p.2 ^ 2) / 2
  have hg : Integrable g (μ.prod rootLaw) :=
    ((forceSquare_integrable_comp e T measurable_fst).add
      (forceSquare_integrable_comp e T measurable_snd)).div_const 2
  rw [forceSecond_fubini]
  calc
    _ ≤ ∫ p, ∫ w, g (p,w) ∂rootLaw ∂μ := by
      change (∫ p, ∫ w, Function.uncurry (forcePair e) (p,w) ∂rootLaw ∂μ) ≤ _
      rw [← integral_prod _ (forcePair_integrable e T), ← integral_prod _ hg]
      exact integral_mono (forcePair_integrable e T) hg fun p =>
        (Real.le_norm_self _).trans (abs_mul_le_avg _ _)
    _ = _ := by
      have hconst (p : ℝ × ℝ) : (∫ w, g (p,w) ∂rootLaw) = ‖forceLp e‖ ^ 2 := by
        dsimp [g]
        rw [integral_div, integral_add (forceSq_eval_integrable e p.1)
          (forceSq_eval_integrable e p.2), integral_forceSq_eval, integral_forceSq_eval]
        have hnorm : ‖forceLp e‖^2 = ∫ η, Force2.bDir e η ^ 2 ∂palmLaw := by
          simpa only [forceLp, Real.norm_eq_abs, sq_abs] using
            Force.norm_toLp_sq_eq_integral (Force2.bDir_memLp e)
        rw [hnorm]
        ring
      simp_rw [hconst, integral_const, smul_eq_mul]
      have hμ : μ.real univ = (T : ℝ)^2 := by
        change ((time T).prod (time T)).real univ = _
        rw [← univ_prod_univ, measureReal_prod_prod]
        simp [time, measureReal_def, Real.volume_Ioc, pow_two]
      rw [hμ]

private theorem signed_covariance (hTwo : TwoTimeTarget) (e : ℂ)
    {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hle : s ≤ u) :
    (∫ w, forcePair e (s,u) w ∂rootLaw) =
      ∫ r, r * Real.exp (-|s-u| * r) ∂sigma e := by
  have h := hTwo.2.2.2 (forceLp e) (forceLp e) s.toNNReal u.toNNReal
    (Real.toNNReal_mono hle)
  have hrepr := (Force2.bDir_memLp e).coeFn_toLp
  have hra (a : ℝ) := (envTime_preserving a).quasiMeasurePreserving.ae_eq_comp hrepr
  have hrew : (fun w : JointPath => forcePair e (s,u) w) =ᵐ[rootLaw]
      fun w => forceLp e (w s.toNNReal).2 * forceLp e (w u.toNNReal).2 := by
    filter_upwards [hra s, hra u] with w hw hz
    exact congrArg₂ (· * ·) hw.symm hz.symm
  rw [integral_congr_ae hrew, h.2, PalmVarianceCoefficient.force_semigroup_eq_weighted_integral]
  have hlag : ((u.toNNReal - s.toNNReal : ℝ≥0) : ℝ) = |s-u| := by
    rw [NNReal.coe_sub (Real.toNNReal_mono hle), Real.coe_toNNReal _ hs,
      Real.coe_toNNReal _ hu, abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  simp_rw [hlag]

private theorem covariance (hTwo : TwoTimeTarget) (e : ℂ) {s u : ℝ}
    (hs : 0 ≤ s) (hu : 0 ≤ u) :
    (∫ w, forcePair e (s,u) w ∂rootLaw) =
      ∫ r, r * Real.exp (-|s-u| * r) ∂sigma e := by
  rcases le_total s u with h | h
  · exact signed_covariance hTwo e hs hu h
  · simpa only [forcePair, Prod.fst, Prod.snd, mul_comm (forceEval e u _),
      abs_sub_comm u s] using signed_covariance hTwo e hu hs h

private def spectralPair (p : ℝ × ℝ) (r : ℝ) : ℝ :=
  r * Real.exp (-|p.1-p.2| * r)

private theorem ae_sigma_pos (e : ℂ) : ∀ᵐ r ∂sigma e, 0 < r := by
  rw [ae_iff]
  have h : {r : ℝ | ¬ 0 < r} = Iic 0 := by ext r; simp
  rw [h]
  exact PalmVarianceCoefficient.sigma_nonpositive_null e

private theorem spectralPair_integrable (e : ℂ) (T : ℝ≥0) :
    Integrable (Function.uncurry spectralPair) (((time T).prod (time T)).prod (sigma e)) := by
  have hm : Continuous (Function.uncurry spectralPair) := by unfold spectralPair Function.uncurry; fun_prop
  have hib := (PalmVarianceCoefficient.sigma_firstMoment e).1.norm
  have hb : ∀ p : ℝ × ℝ, ∀ᵐ r ∂sigma e, ‖spectralPair p r‖ ≤ ‖r‖ := by
    intro p
    filter_upwards [ae_sigma_pos e] with r hr
    rw [spectralPair, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) hr.le)
  refine (integrable_prod_iff hm.measurable.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact .of_forall fun p => hib.mono' (hm.measurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable (hb p)
  · apply (integrable_const (∫ r, ‖r‖ ∂sigma e)).mono'
      hm.measurable.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    refine .of_forall fun p => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact integral_mono_ae (hib.mono' (hm.measurable.comp
      (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
      ((hb p).mono fun _ h => by rwa [norm_norm])) hib (hb p)

private theorem forceSecond_spectralSquare (hTwo : TwoTimeTarget) (e : ℂ) (T : ℝ≥0) :
    forceSecond e T =
      ∫ r, (∫ p, spectralPair p r ∂(time T).prod (time T)) ∂sigma e := by
  rw [forceSecond_fubini]
  calc
    _ = ∫ p, (∫ r, spectralPair p r ∂sigma e) ∂(time T).prod (time T) := by
      apply integral_congr_ae
      simp only [time, Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      exact covariance hTwo e hp.1.1.le hp.2.1.le
    _ = _ := integral_integral_swap (spectralPair_integrable e T)

/-- The normalized scalar integration kernel of the frozen variance contract. -/
def Fkernel (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(1 : ℝ), 1 - Real.exp (-u*x)

private theorem inner_exponential_integral (T s r : ℝ) (hs : 0 ≤ s) (hst : s ≤ T) :
    (∫ u in (0 : ℝ)..T, r * Real.exp (-|s-u| * r)) =
      (1 - Real.exp (-s*r)) + (1 - Real.exp (-(T-s)*r)) := by
  let f : ℝ → ℝ := fun u => r * Real.exp (-|s-u| * r)
  have hf : Continuous f := by unfold f; fun_prop
  change (∫ u in (0 : ℝ)..T, f u) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 s) (hf.intervalIntegrable s T)]
  have hleft : (∫ u in (0 : ℝ)..s, f u) = 1 - Real.exp (-s*r) := by
    calc
      _ = ∫ u in (0 : ℝ)..s, r * Real.exp ((u-s)*r) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hs] at hu
        dsimp [f]
        rw [abs_of_nonneg (sub_nonneg.mpr hu.2), neg_sub]
      _ = _ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u => Real.exp ((u-s)*r)) ?_ ((by fun_prop : Continuous
            (fun u : ℝ => r * Real.exp ((u-s)*r))).intervalIntegrable _ _)]
        · simp [neg_mul]
        · intro u _
          simpa only [id_eq, one_mul, mul_one, mul_comm] using
            (((hasDerivAt_id u).sub_const s).mul_const r).exp
  have hright : (∫ u in s..T, f u) = 1 - Real.exp (-(T-s)*r) := by
    calc
      _ = ∫ u in s..T, r * Real.exp (-(u-s)*r) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hst] at hu
        dsimp [f]
        rw [abs_of_nonpos (sub_nonpos.mpr hu.1), neg_neg, neg_sub]
      _ = _ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u => -Real.exp (-(u-s)*r)) ?_ ((by fun_prop : Continuous
            (fun u : ℝ => r * Real.exp (-(u-s)*r))).intervalIntegrable _ _)]
        · simp [sub_eq_add_neg, add_comm]
        · intro u _
          have hd : HasDerivAt (fun x : ℝ => -(x-s)*r) (-r) u := by
            simpa only [id_eq, Pi.neg_apply, neg_mul, one_mul] using
              (((hasDerivAt_id u).sub_const s).neg).mul_const r
          convert hd.exp.neg using 1
          ring
  rw [hleft, hright]

private theorem integrated_spectralPair (T : ℝ≥0) (r : ℝ) :
    (∫ p, spectralPair p r ∂(time T).prod (time T)) =
      2 * (T : ℝ) * Fkernel ((T : ℝ)*r) := by
  let g : ℝ → ℝ := fun s => 1 - Real.exp (-s*r)
  have hg : Continuous g := by unfold g; fun_prop
  have hgp : Continuous (fun s : ℝ => g ((T : ℝ)-s)) := by fun_prop
  have hrows : Integrable (fun p : ℝ × ℝ => spectralPair p r) ((time T).prod (time T)) := by
    simp only [time, Measure.prod_restrict]
    exact (show Continuous (fun p : ℝ × ℝ => spectralPair p r) by
      unfold spectralPair; fun_prop).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [integral_prod _ hrows]
  have he :
      (∫ s, ∫ u, spectralPair (s,u) r ∂time T ∂time T) =
      ∫ s in (0 : ℝ)..(T : ℝ), g s + g ((T : ℝ)-s) := by
    rw [intervalIntegral.integral_of_le T.coe_nonneg]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with s hs
    change (∫ u, r * Real.exp (-(|s - u|) * r) ∂time T) = _
    change (∫ u in Ioc (0 : ℝ) (T : ℝ), r * Real.exp (-(|s - u|) * r)) = _
    rw [← intervalIntegral.integral_of_le T.coe_nonneg]
    exact inner_exponential_integral T s r hs.1.le hs.2
  rw [he, intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hgp.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left g (T : ℝ), sub_self, sub_zero]
  have hscale :
      (∫ s in (0 : ℝ)..(T : ℝ), g s) = (T : ℝ) * Fkernel ((T : ℝ)*r) := by
    have hh := intervalIntegral.smul_integral_comp_mul_left
      (a := (0 : ℝ)) (b := (1 : ℝ)) g (T : ℝ)
    simp only [mul_zero, mul_one, smul_eq_mul] at hh
    rw [← hh, Fkernel]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [g]
    congr 2
    ring
  rw [hscale]
  ring

/-- The time square splits at the diagonal into the two lag triangles. The
coefficient and the decay measure come from the very form in the two-time identity. -/
theorem forceSecond_eq_spectral (hTwo : TwoTimeTarget) (e : ℂ) (T : ℝ≥0) :
    forceSecond e T = 2 * (T : ℝ) * ∫ r, Fkernel ((T : ℝ)*r) ∂sigma e := by
  rw [forceSecond_spectralSquare hTwo, ← integral_const_mul]
  exact integral_congr_ae (.of_forall (integrated_spectralPair T))

private theorem measurable_Fkernel : Measurable Fkernel := by
  have hm : Continuous (fun p : ℝ × ℝ => 1 - Real.exp (-p.2*p.1)) := by fun_prop
  unfold Fkernel
  simpa only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
    (hm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable

private theorem Fkernel_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Fkernel x ∧ Fkernel x ≤ 1 := by
  have h : Continuous (fun u : ℝ => 1 - Real.exp (-u*x)) := by fun_prop
  have hc := h.intervalIntegrable (μ := volume) (0 : ℝ) 1
  constructor
  · apply intervalIntegral.integral_nonneg zero_le_one
    intro u hu
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.1) hx))
  · calc
      _ ≤ ∫ _ in (0 : ℝ)..(1 : ℝ), (1 : ℝ) := by
        apply intervalIntegral.integral_mono_on zero_le_one hc intervalIntegrable_const
        intro u _
        linarith [Real.exp_pos (-u*x)]
      _ = _ := by simp

private theorem Fkernel_mono : Monotone Fkernel := by
  intro x y hxy
  have hi (r : ℝ) : Continuous (fun u : ℝ => 1 - Real.exp (-u*r)) := by fun_prop
  apply intervalIntegral.integral_mono_on zero_le_one ((hi x).intervalIntegrable _ _)
    ((hi y).intervalIntegrable _ _)
  intro u hu
  exact sub_le_sub_left (Real.exp_le_exp.mpr (by
    have := mul_le_mul_of_nonneg_left hxy hu.1
    linarith)) _

private theorem Fkernel_tendsto_one (r : ℝ) (hr : 0 < r) :
    Tendsto (fun t : ℝ => Fkernel (t*r)) atTop (𝓝 1) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := time 1)
    (l := (atTop : Filter ℝ)) (f := fun _ => (1 : ℝ)) (F := fun (t : ℝ) u => 1 - Real.exp (-u*(t*r)))
    (fun _ => 1)
  have hu : ∀ᵐ u ∂time 1, 0 < u :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ h => h.1
  specialize h (.of_forall fun t => (show Continuous
    (fun u : ℝ => 1 - Real.exp (-u*(t*r))) by fun_prop).aestronglyMeasurable)
  specialize h ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hu.mono fun u hu => by
    have hnonpos : -u * (t*r) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) (mul_nonneg ht hr.le)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hnonpos))]
    linarith [Real.exp_nonneg (-u * (t*r))])
  specialize h (integrable_const _) (hu.mono fun u hu => by
    have hneg : -(u*r) < 0 := neg_neg_of_pos (mul_pos hu hr)
    have hexp := Real.tendsto_exp_atBot.comp
      ((tendsto_mul_const_atBot_of_neg hneg).mpr tendsto_id)
    simpa only [Function.comp_def, id_eq, sub_zero, show ∀ t : ℝ, t * -(u*r) = -u*(t*r) from
      fun t => by ring] using tendsto_const_nhds.sub hexp)
  simpa [Fkernel, intervalIntegral.integral_of_le zero_le_one, time, measureReal_def,
    Real.volume_Ioc] using h

private def integratedKernel (e : ℂ) (T : ℝ≥0) : ℝ :=
  ∫ r, Fkernel ((T : ℝ)*r) ∂sigma e

private theorem integratedKernel_integrable (e : ℂ) (T : ℝ≥0) :
    Integrable (fun r => Fkernel ((T : ℝ)*r)) (sigma e) := by
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_Fkernel.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  filter_upwards [ae_sigma_pos e] with r hr
  obtain ⟨h0, h1⟩ := Fkernel_bounds (mul_nonneg T.coe_nonneg hr.le)
  change ‖Fkernel ((T : ℝ)*r)‖ ≤ 1
  rwa [Real.norm_of_nonneg h0]

private theorem integratedKernel_bounds (e : ℂ) (T : ℝ≥0) :
    0 ≤ integratedKernel e T ∧ integratedKernel e T ≤ ‖zeta e‖ ^ 2 := by
  refine ⟨integral_nonneg_of_ae ((ae_sigma_pos e).mono fun r hr =>
    (Fkernel_bounds (mul_nonneg T.coe_nonneg hr.le)).1), ?_⟩
  calc
    _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂sigma e := by
      apply integral_mono_ae (integratedKernel_integrable e T) (integrable_const _)
      exact (ae_sigma_pos e).mono fun r hr => (Fkernel_bounds (mul_nonneg T.coe_nonneg hr.le)).2
    _ = _ := by
      rw [integral_const, smul_eq_mul, mul_one, measureReal_def,
        PalmVarianceCoefficient.sigma_mass, ENNReal.toReal_ofReal (sq_nonneg _)]

private theorem integratedKernel_mono (e : ℂ) : Monotone (integratedKernel e) := by
  intro s t hst
  apply integral_mono_ae (integratedKernel_integrable e s) (integratedKernel_integrable e t)
  exact (ae_sigma_pos e).mono fun r hr => Fkernel_mono (by gcongr)

private theorem integratedKernel_limit (e : ℂ) :
    Tendsto (integratedKernel e) atTop (𝓝 (‖zeta e‖ ^ 2)) := by
  have h := Ginibre.Dirichlet.BoundedResolventSpectrum.integral_spectral_tendsto_mass relativeForm
    (zeta e) (PalmVarianceCoefficient.zeta_orthogonal e)
    (fun t r => Fkernel ((max 0 t)*r)) 1
    (fun _ => measurable_Fkernel.comp (measurable_const.mul measurable_id))
    (fun t r hr => by
      obtain ⟨h0, h1⟩ := Fkernel_bounds (mul_nonneg (le_max_left 0 t) hr.le)
      rwa [Real.norm_of_nonneg h0])
    (fun r hr => (Fkernel_tendsto_one r hr).congr' ((eventually_ge_atTop (0 : ℝ)).mono
      fun t ht => by simp only [max_eq_right ht]))
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  exact (h.comp hcoe).congr' (.of_forall fun t => by
    change (∫ r, Fkernel (max 0 (t : ℝ)*r) ∂sigma e) = integratedKernel e t
    simp only [max_eq_right t.coe_nonneg, integratedKernel])

/-- The vector integral uses the same moving-frame force along each counted
label as the pre-rooted physical primitive. -/
theorem forceTime_on_carried_label (w : PathLift.W) (i : ℕ) (T : ℝ≥0) :
    forceTime T
        (RootLaw.physicalPath (Ginibre.ConfSpace.Labeling.labelAt i (w.val 0)) (w.val 0) w.val) =
      LabelOccupation.forceTime i T w.val := by
  unfold forceTime LabelOccupation.forceTime
  congr 1
  funext r
  change Force2.b (CoupledCoordinates.I
    (MarkedLaw.tagMap (MarkedCounted.labelMark i (w.val 0)) w.val r.toNNReal)).2 =
      Force2.b (LabelOccupation.labelY i r.toNNReal w.val)
  rw [MarkedCounted.tagMap_lpath]
  simp only [LabelOccupation.labelY, LabelOccupation.labelX, PathLift.extend_coe]

/-- Force part of the variance calculation, including its normalized limit.
The input is precisely the two-time identity at the ordinary form. -/
theorem forceSecond_normalized_limit (hTwo : TwoTimeTarget) (e : ℂ) :
    Tendsto (fun T : ℝ≥0 => forceSecond e T / (T : ℝ)) atTop
      (𝓝 (2 * ‖zeta e‖ ^ 2)) := by
  apply (tendsto_const_nhds.mul (integratedKernel_limit e)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T hT
  have ht : (T : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hT.ne'
  have h := forceSecond_eq_spectral hTwo e T
  change forceSecond e T = 2 * (T : ℝ) * integratedKernel e T at h
  change 2 * integratedKernel e T = forceSecond e T / (T : ℝ)
  rw [h]
  field_simp [ht]

/-- The physical endpoint assertions, using the fixed E4-Q analytic witnesses. -/
def EndpointTarget : Prop :=
  ∀ (e : ℂ), ‖e‖ = 1 →
    (∀ T : ℝ≥0,
      Integrable (fun w => (Dcoord e T w)^2) rootLaw ∧
      Integrable (fun w => (Acoord e T w)^2) rootLaw ∧
      Integrable (fun w => (Dcoord e T w)^4) rootLaw ∧
      v e T = (T : ℝ) - forceSecond e T ∧
      forceSecond e T = 2 * (T : ℝ) * (∫ r, Fkernel ((T : ℝ)*r) ∂sigma e) ∧
      DS0.dCoef * (T : ℝ) ≤ v e T ∧ v e T ≤ (T : ℝ) ∧
      (∫ w, (Dcoord e T w)^4 ∂rootLaw) ≤ 3 * (T : ℝ)^2) ∧
    AntitoneOn (fun T : ℝ≥0 => v e T / (T : ℝ)) (Ioi 0) ∧
    Tendsto (fun T : ℝ≥0 => v e T / (T : ℝ)) atTop (𝓝 DS0.dCoef)

theorem endpointTarget_of_twoTime (hTwo : TwoTimeTarget) :
    RootedDriverMoments → EndpointTarget := by
  intro hBrown e he
  have hc : DS0.dCoef = 1 - 2 * ‖zeta e‖ ^ 2 :=
    (PalmVarianceCoefficient.dDir_eq_dCoef e he).symm.trans (PalmVarianceCoefficient.dDir_unit e he)
  have hformula (T : ℝ≥0) : v e T = (T : ℝ) - 2 * (T : ℝ) * integratedKernel e T := by
    obtain ⟨h₂, hm₂, _, _⟩ := hBrown e he T
    rw [(endpoint_second_of_driver e T h₂ hm₂).2.2, forceSecond_eq_spectral hTwo]
    rfl
  have hratio (T : ℝ≥0) (hT : 0 < T) : v e T / (T : ℝ) = 1 - 2 * integratedKernel e T := by
    rw [hformula]
    field_simp [NNReal.coe_ne_zero.mpr hT.ne']
  refine ⟨fun T => ?_, ?_, ?_⟩
  · obtain ⟨h₂, hm₂, h₄, hm₄⟩ := hBrown e he T
    obtain ⟨hi₂, hiA, hvar⟩ := endpoint_second_of_driver e T h₂ hm₂
    obtain ⟨hi₄, hfourth⟩ := endpoint_fourth_of_driver e T h₄ hm₄.le
    have hb := integratedKernel_bounds e T
    refine ⟨hi₂, hiA, hi₄, hvar, forceSecond_eq_spectral hTwo e T, ?_, ?_, hfourth⟩
    · rw [hformula, hc]
      nlinarith only [mul_le_mul_of_nonneg_left hb.2 T.coe_nonneg]
    · rw [hformula]
      nlinarith only [mul_nonneg T.coe_nonneg hb.1]
  · intro s hs t ht hst
    change v e t / (t : ℝ) ≤ v e s / (s : ℝ)
    rw [hratio s hs, hratio t ht]
    linarith only [integratedKernel_mono e hst]
  · rw [hc]
    apply (tendsto_const_nhds.sub (tendsto_const_nhds.mul (integratedKernel_limit e))).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T hT
    exact (hratio T hT).symm

/-- The frozen E4 endpoint on the counted rooted law and the ordinary form. -/
def VarianceEndpoint : Prop :=
  ∃ (K : RelativeForm.V →ₗ.[ℝ] RelativeForm.V)
    (ζ : ℂ →ₗ[ℝ] RelativeForm.V) (σ : ℂ → Measure ℝ),
    HalfGraph relativeForm K ∧
    (∀ e : ℂ, ∃ h : ζ e ∈ K.domain,
      K ⟨ζ e, h⟩ = (Force2.bDir_memLp e).toLp (Force2.bDir e) ∧
      ∀ u : K.domain, K u = 0 → inner ℝ (ζ e) (u : RelativeForm.V) = 0) ∧
    (∀ e : ℂ, IsFiniteMeasure (σ e) ∧ σ e (Iic 0) = 0 ∧
      σ e univ = ENNReal.ofReal (‖ζ e‖^2) ∧
      ∀ t : ℝ≥0, inner ℝ (ζ e) (relativeForm.semigroup t (ζ e)) =
        ∫ r, Real.exp (-(t : ℝ)*r) ∂(σ e)) ∧
    (∀ a : ℂ, dDir a = DS0.quad (PalmVarianceCoefficient.varianceMat ζ) a) ∧
    (∀ e : ℂ, ‖e‖ = 1 →
      dDir e = 1 - 2 * ‖ζ e‖^2 ∧
      (∀ t : ℝ≥0,
        Integrable (fun w => (Dcoord e t w)^2) rootLaw ∧
        Integrable (fun w => (Acoord e t w)^2) rootLaw ∧
        Integrable (fun w => (Dcoord e t w)^4) rootLaw ∧
        v e t = (t : ℝ) - forceSecond e t ∧
        forceSecond e t =
          2 * (t : ℝ) * (∫ r, Fkernel ((t : ℝ)*r) ∂(σ e)) ∧
        dDir e * (t : ℝ) ≤ v e t ∧ v e t ≤ (t : ℝ) ∧
        (∫ w, (Dcoord e t w)^4 ∂rootLaw) ≤ 3 * (t : ℝ)^2) ∧
      AntitoneOn (fun t : ℝ≥0 => v e t / (t : ℝ)) (Ioi 0) ∧
      Tendsto (fun t : ℝ≥0 => v e t / (t : ℝ)) atTop (𝓝 (dDir e)))

/-- The sole analytic identification input is the exact ordinary two-time
contract. The remaining implication takes the E3 moments of the rooted driver. -/
theorem ginInf_variance_endpoint_of_twoTime (hTwo : TwoTimeTarget) :
    RootedDriverMoments → VarianceEndpoint := by
  intro hBrown
  obtain ⟨hK, hζ, hσ, hquad, hDir, _⟩ := PalmVarianceCoefficient.ordinary_variance_data
  refine ⟨PalmVarianceCoefficient.K, zeta, sigma, hK, hζ, hσ, hquad, fun e he => ?_⟩
  refine ⟨hDir e he, ?_⟩
  rw [PalmVarianceCoefficient.dDir_eq_dCoef e he]
  exact endpointTarget_of_twoTime hTwo hBrown e he

end Ginibre.Dyn.PhysicalEndpointVariance
