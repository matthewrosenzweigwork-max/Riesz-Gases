import Ginibre.Dyn.LabelOccupation
import Ginibre.Dyn.ProbeGenerator
import Ginibre.Dirichlet.GeneratorMartingale
import Mathlib.Probability.Process.HittingTime

/-! Finite-label isolation charts and their unmarked generator martingales. -/

noncomputable section
namespace Ginibre.Dyn.LabelChartMartingale

open Filter Function Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal ContDiff CompactlySupported RealInnerProductSpace
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Dirichlet
open ProbeGenerator
open LabelOccupation (ConfigPath equilibrium labelX labelY)
open UnmarkedCore (mu)
open GinConfKernel (P)
open GinForm (ginForm)
open DiffusionUniqueness (ev past)
open FiltrationTransportGeneric (ambient completedLaw)

abbrev BallCode := (ℚ × ℚ) × ℚ × ℚ

def center (b : BallCode) : ℂ := ⟨b.1.1, b.1.2⟩
def innerRadius (b : BallCode) : ℝ := b.2.1
def outerRadius (b : BallCode) : ℝ := b.2.2
def small (b : BallCode) := Metric.ball (center b) (innerRadius b)
def large (b : BallCode) := Metric.closedBall (center b) (outerRadius b)

def Admissible {n : ℕ} (c : Fin n → BallCode) : Prop :=
  (∀ i, 0 < innerRadius (c i) ∧ innerRadius (c i) < outerRadius (c i)) ∧
    Pairwise (fun i j => Disjoint (large (c i)) (large (c j)))

abbrev Chart (n : ℕ) := {c : Fin n → BallCode // Admissible c}

def domain {n : ℕ} (c : Chart n) : Set (Conf × (Fin n → ℂ)) :=
  {p | ∀ i, p.2 i ∈ small (c.val i) ∧ p.1.toMeasure (large (c.val i)) < 2}

private theorem isOpen_count_lt_two {K : Set ℂ} (hK : IsCompact K) :
    IsOpen {ξ : Conf | ξ.toMeasure K < 2} := by
  apply isOpen_iff_mem_nhds.mpr
  intro ξ hξ
  obtain ⟨U, hKU, hUopen, hUm⟩ := K.exists_isOpen_lt_of_lt (μ := ξ.toMeasure) _ hξ
  obtain ⟨f, hf1, hf0, hfI⟩ := exists_cc_between hK hUopen hKU
  have hξ' : ξ.stat f < 2 := by
    refine (stat_le_measure ξ hUopen.measurableSet hfI hf0
      (hUm.trans_le le_top).ne).trans_lt ?_
    simpa using ENNReal.toReal_strict_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hUm
  filter_upwards [(isOpen_Iio.preimage (continuous_stat f)).mem_nhds hξ'] with η hη
  by_contra! hn
  have hc := measure_le_stat η hK hfI hf1
  have hle : (2 : ℝ) ≤ (η.toMeasure K).toReal := by
    simpa using ENNReal.toReal_mono hK.measure_lt_top.ne hn
  exact (not_lt_of_ge (hle.trans hc)) hη

theorem isOpen_domain {n : ℕ} (c : Chart n) : IsOpen (domain c) := by
  have he : domain c = ⋂ i : Fin n,
      (fun p : Conf × (Fin n → ℂ) => p.2 i) ⁻¹' small (c.val i) ∩
        Prod.fst ⁻¹' {ξ : Conf | ξ.toMeasure (large (c.val i)) < 2} := by
    ext p
    simp [domain]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  exact (Metric.isOpen_ball.preimage ((continuous_apply i).comp continuous_snd)).inter
    ((isOpen_count_lt_two (isCompact_closedBall _ _)).preimage continuous_fst)

private theorem dense_rational_center :
    DenseRange (fun q : ℚ × ℚ => (⟨q.1, q.2⟩ : ℂ)) := by
  let e := Complex.equivRealProdCLM.symm.toHomeomorph
  exact e.surjective.denseRange.comp (Rat.denseRange_cast.prodMap Rat.denseRange_cast) e.continuous

private theorem exists_ballCode (x : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : BallCode, 0 < innerRadius b ∧ innerRadius b < outerRadius b ∧
      x ∈ small b ∧ large b ⊆ Metric.ball x δ := by
  obtain ⟨q,hq⟩ := Metric.denseRange_iff.mp dense_rational_center x (δ/8) (by positivity)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show δ/4 < δ/3 by linarith)
  obtain ⟨R, hR1, hR2⟩ := exists_rat_btwn (show δ/2 < 3*δ/4 by linarith)
  let b : BallCode := (q,r,R)
  change dist x (center b) < δ / 8 at hq
  have hr : (r : ℝ) = innerRadius b := rfl
  have hR : (R : ℝ) = outerRadius b := rfl
  refine ⟨b, by linarith, by linarith, ?_, ?_⟩
  · change dist x (center b) < innerRadius b
    linarith
  · intro y hy
    change dist y (center b) ≤ outerRadius b at hy
    change dist y x < δ
    have hd := dist_triangle y (center b) x
    rw [dist_comm (center b) x] at hd
    linarith

theorem exists_chart {n : ℕ} {ξ : Conf} {x : Fin n → ℂ}
    (hx : Injective x) (hocc : ∀ i, ξ.toMeasure {x i} = 1) :
    ∃ c : Chart n, (ξ,x) ∈ domain c := by
  classical
  have hrs (i : Fin n) : ∃ δ > 0, ξ.toMeasure (Metric.ball (x i) δ) ≤ 1 ∧
      ∀ j, i ≠ j → δ < dist (x i) (x j) / 3 := by
    obtain ⟨r,hr,hcount⟩ := exists_outer ξ (x i) 0
    rw [Metric.closedBall_zero, hocc i] at hcount
    let U := Metric.ball (x i) r ∩ ⋂ j : {j : Fin n // i ≠ j},
      Metric.ball (x i) (dist (x i) (x j.val) / 3)
    have hU : IsOpen U := Metric.isOpen_ball.inter (isOpen_iInter_of_finite fun _ => Metric.isOpen_ball)
    have hi : x i ∈ U := by
      refine ⟨Metric.mem_ball_self hr, mem_iInter.mpr fun j => ?_⟩
      exact Metric.mem_ball_self (div_pos (dist_pos.mpr (hx.ne j.property)) (by norm_num))
    obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp hU (x i) hi
    refine ⟨d/2, by positivity, ?_, ?_⟩
    · exact (measure_mono ((Metric.ball_subset_ball (by linarith : d/2 ≤ d)).trans
        (hsub.trans (inter_subset_left.trans Metric.ball_subset_closedBall)))).trans hcount
    · intro j hij
      have hinc : Metric.ball (x i) d ⊆ Metric.ball (x i) (dist (x i) (x j) / 3) :=
        hsub.trans (inter_subset_right.trans
          (iInter_subset (fun j : {j : Fin n // i ≠ j} =>
            Metric.ball (x i) (dist (x i) (x j.val) / 3)) ⟨j,hij⟩))
      have he : dist (x i + ((d/2 : ℝ) : ℂ)) (x i) = d/2 := by
        rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hp : x i + ((d/2 : ℝ) : ℂ) ∈ Metric.ball (x i) d := by
        rw [Metric.mem_ball, he]
        linarith
      simpa only [Metric.mem_ball, he] using hinc hp
  choose δ hδ hcount hsep using hrs
  choose b hpos hlt hmem hsub using fun i => exists_ballCode (x i) (hδ i)
  have hdis : Pairwise (fun i j => Disjoint (large (b i)) (large (b j))) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun z hi hj => ?_
    have hzi := Metric.mem_ball.mp (hsub i hi)
    have hzj := Metric.mem_ball.mp (hsub j hj)
    have h := dist_triangle (x i) z (x j)
    rw [dist_comm (x i) z] at h
    have h' := hsep j i hij.symm
    rw [dist_comm (x j) (x i)] at h'
    linarith [hsep i j hij, dist_nonneg (x := x i) (y := x j)]
  refine ⟨⟨b, fun i => ⟨hpos i,hlt i⟩, hdis⟩, fun i => ⟨hmem i, ?_⟩⟩
  exact ((measure_mono (hsub i)).trans (hcount i)).trans_lt (by norm_num)

theorem exists_buffered_chart {n : ℕ} {ξ : Conf} {x : Fin n → ℂ}
    (hx : Injective x) (hocc : ∀ i, ξ.toMeasure {x i} = 1) :
    ∃ c : Chart n, ∃ U : Set (Conf × (Fin n → ℂ)),
      IsOpen U ∧ (ξ,x) ∈ U ∧ closure U ⊆ domain c := by
  obtain ⟨c,hc⟩ := exists_chart hx hocc
  obtain ⟨K,hK,hclosed,hsub⟩ := exists_mem_nhds_isClosed_subset ((isOpen_domain c).mem_nhds hc)
  obtain ⟨U,hUK,hU,hp⟩ := mem_nhds_iff.mp hK
  exact ⟨c,U,hU,hp,(closure_minimal hUK hclosed).trans hsub⟩

theorem stationary : GeneratorMartingale.Stationary mu P :=
  LabelOccupation.equilibrium_eval

theorem deterministicMarkov : GeneratorMartingale.DeterministicMarkov mu P := by
  let v : ProbabilityMeasure Conf := ⟨mu, inferInstance⟩
  exact GeneratorMartingale.deterministicMarkov_of_whole (GinConfFiltration.conf_fixed_laws v).2

abbrev completedEquilibrium := completedLaw equilibrium
abbrev history := GeneratorMartingale.filtration mu P

theorem probe_generatorPair {n : ℕ} (p : ProbeFamily n) :
    GeneratorMartingale.GeneratorPair ginForm (p.eval_memLp.toLp p.eval)
      (p.occurrenceGenerator_memLp.toLp (occurrenceGenerator p.eval)) := by
  exact ⟨UnmarkedForm.coreEmbed p.core, rfl, p.form_pairing⟩

theorem probe_martingale {n : ℕ} (p : ProbeFamily n) :
    letI : MeasurableSpace ConfigPath := ambient equilibrium
    Martingale (GeneratorMartingale.dynkin ev p.eval (occurrenceGenerator p.eval))
      history completedEquilibrium :=
  (GeneratorMartingale.dynkin_martingale ginForm deterministicMarkov stationary
    GinConfAssociation.P_representsQC p.eval_mem_Csector.1
    (measurable_occurrenceGenerator p.eval_mem_Csector)
    p.eval_memLp p.occurrenceGenerator_memLp (probe_generatorPair p)).1


/-! ## Globally smooth chart observables -/

def phase {n : ℕ} (θ x : Fin n → ℂ) : ℝ := ∑ j, inner ℝ (θ j) (x j)

def trig (imag : Bool) (r : ℝ) : ℝ := if imag then Real.sin r else Real.cos r
def dTrig (imag : Bool) (r : ℝ) : ℝ := if imag then Real.cos r else -Real.sin r

private theorem trig_smooth (imag : Bool) : ContDiff ℝ ∞ (trig imag) := by
  cases imag
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

private theorem abs_trig_le_one (imag : Bool) (r : ℝ) : |trig imag r| ≤ 1 := by
  cases imag
  · exact Real.abs_cos_le_one r
  · exact Real.abs_sin_le_one r

private def cutoffBump (b : BallCode) (h : 0 < innerRadius b ∧ innerRadius b < outerRadius b) :
    ContDiffBump (center b) :=
  ⟨innerRadius b, (innerRadius b + outerRadius b) / 2, h.1, by linarith [h.2]⟩

private def shiftA (b : BallCode) (θ : ℂ) : ℝ := 1 + outerRadius b * ‖θ‖
private def affine (b : BallCode) (θ z : ℂ) : ℝ := shiftA b θ + inner ℝ θ (z - center b)

private theorem affine_nonneg {b : BallCode} {θ z : ℂ}
    (hz : dist z (center b) ≤ outerRadius b) : 0 ≤ affine b θ z := by
  have hd : ‖z - center b‖ ≤ outerRadius b := by rwa [← dist_eq_norm]
  have hu : |inner ℝ θ (z - center b)| ≤ ‖θ‖ * outerRadius b :=
    (abs_real_inner_le_norm θ (z - center b)).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  have hn := (abs_le.mp hu).1
  unfold affine shiftA
  linarith only [hn, mul_comm ‖θ‖ (outerRadius b)]

private theorem affine_le {b : BallCode} {θ z : ℂ}
    (hz : dist z (center b) ≤ outerRadius b) : affine b θ z ≤ 2 * shiftA b θ := by
  have hd : ‖z - center b‖ ≤ outerRadius b := by rwa [← dist_eq_norm]
  have hu : |inner ℝ θ (z - center b)| ≤ ‖θ‖ * outerRadius b :=
    (abs_real_inner_le_norm θ (z - center b)).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  have hn := (abs_le.mp hu).2
  unfold affine shiftA
  linarith only [hn, mul_comm ‖θ‖ (outerRadius b),
    mul_nonneg (norm_nonneg θ) (show 0 ≤ outerRadius b from dist_nonneg.trans hz)]

private theorem affine_smooth (b : BallCode) (θ : ℂ) : ContDiff ℝ ∞ (affine b θ) :=
  contDiff_const.add ((InnerProductSpace.toDual ℝ ℂ θ).contDiff.comp
    (contDiff_id.sub contDiff_const))

private def chartBump (b : BallCode) (h : 0 < innerRadius b ∧ innerRadius b < outerRadius b)
    (θ : ℂ) : C_c(ℂ, ℝ) :=
  ⟨⟨fun z => cutoffBump b h z * affine b θ z,
      (cutoffBump b h).continuous.mul (affine_smooth b θ).continuous⟩,
    (cutoffBump b h).hasCompactSupport.mul_right⟩

private theorem chartBump_smooth (b : BallCode)
    (h : 0 < innerRadius b ∧ innerRadius b < outerRadius b) (θ : ℂ) :
    ContDiff ℝ ∞ (chartBump b h θ : ℂ → ℝ) :=
  (cutoffBump b h).contDiff.mul (affine_smooth b θ)

private theorem chartBump_zero (b : BallCode) (h : 0 < innerRadius b ∧ innerRadius b < outerRadius b)
    (θ : ℂ) {z : ℂ} (hz : z ∉ large b) : chartBump b h θ z = 0 := by
  change ¬ dist z (center b) ≤ outerRadius b at hz
  have he : cutoffBump b h z = 0 := (cutoffBump b h).zero_of_le_dist
    (show (innerRadius b + outerRadius b) / 2 ≤ dist z (center b) by
      linarith [h.2, lt_of_not_ge hz])
  change cutoffBump b h z * affine b θ z = 0
  rw [he, zero_mul]

private theorem chartBump_nonneg (b : BallCode)
    (h : 0 < innerRadius b ∧ innerRadius b < outerRadius b) (θ z : ℂ) :
    0 ≤ chartBump b h θ z := by
  by_cases hz : z ∈ large b
  · exact mul_nonneg ((cutoffBump b h).nonneg) (affine_nonneg hz)
  · rw [chartBump_zero b h θ hz]

private theorem chartBump_affine (b : BallCode)
    (h : 0 < innerRadius b ∧ innerRadius b < outerRadius b) (θ : ℂ)
    {z : ℂ} (hz : z ∈ small b) : chartBump b h θ z = affine b θ z := by
  change cutoffBump b h z * affine b θ z = _
  rw [(cutoffBump b h).one_of_mem_closedBall (Metric.ball_subset_closedBall hz), one_mul]

/-- A smooth logarithm on all of ℝ agreeing with log on a prescribed positive interval. -/
theorem exists_smoothLog (a : ℝ) (ha : 0 < a) (_ha' : a ≤ 1) :
    ∃ L : ℝ → ℝ, ContDiff ℝ ∞ L ∧ EqOn L Real.log (Icc a 1) := by
  let c := (a + 1) / 2
  let b : ContDiffBump c := ⟨1 / 2, 1 / 2 + a / 4, by norm_num, by linarith⟩
  refine ⟨fun x => b x * Real.log x, contDiff_iff_contDiffAt.mpr fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x = 0
    · subst x
      have h : ∀ᶠ y : ℝ in 𝓝 0, b.rOut < dist y c := by
        apply ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds)
        change (1 / 2 : ℝ) + a / 4 < dist (0 : ℝ) c
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (show 0 < c by dsimp [c]; linarith)]
        dsimp [c]
        linarith
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [h] with y hy
      rw [b.zero_of_le_dist hy.le, zero_mul]
    · exact b.contDiff.contDiffAt.mul (Real.contDiffAt_log.mpr hx)
  · have hm : x ∈ Metric.closedBall c b.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      change -(1/2 : ℝ) ≤ x - c ∧ x - c ≤ 1/2
      dsimp [c]
      constructor <;> linarith [hx.1, hx.2]
    change b x * Real.log x = Real.log x
    rw [b.one_of_mem_closedBall hm, one_mul]

private def lower (b : BallCode) (θ : ℂ) : ℝ := Real.exp (-(2 * shiftA b θ))
private theorem lower_pos (b : BallCode) (θ : ℂ) : 0 < lower b θ := Real.exp_pos _
private theorem lower_le_one (b : BallCode)
    (h : 0 < innerRadius b ∧ innerRadius b < outerRadius b) (θ : ℂ) : lower b θ ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have ho : 0 ≤ outerRadius b := (h.1.trans h.2).le
  change -(2 * (1 + outerRadius b * ‖θ‖)) ≤ 0
  have hp : 0 ≤ outerRadius b * ‖θ‖ := mul_nonneg ho (norm_nonneg θ)
  linarith

private def chartLog (b : BallCode)
    (h : 0 < innerRadius b ∧ innerRadius b < outerRadius b) (θ : ℂ) : ℝ → ℝ :=
  (exists_smoothLog _ (lower_pos b θ) (lower_le_one b h θ)).choose

private theorem chartLog_smooth (b : BallCode)
    (h : 0 < innerRadius b ∧ innerRadius b < outerRadius b) (θ : ℂ) :
    ContDiff ℝ ∞ (chartLog b h θ) :=
  (exists_smoothLog _ (lower_pos b θ) (lower_le_one b h θ)).choose_spec.1

private theorem chartLog_exp (b : BallCode)
    (h : 0 < innerRadius b ∧ innerRadius b < outerRadius b) (θ : ℂ)
    {z : ℂ} (hz : z ∈ small b) :
    chartLog b h θ (Real.exp (-affine b θ z)) = -affine b θ z := by
  have hz' : dist z (center b) ≤ outerRadius b :=
    (Metric.mem_ball.mp hz).le.trans h.2.le
  have hm : Real.exp (-affine b θ z) ∈ Icc (lower b θ) 1 :=
    ⟨Real.exp_le_exp.mpr (neg_le_neg (affine_le hz')),
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (affine_nonneg hz'))⟩
  unfold chartLog
  rw [(exists_smoothLog _ (lower_pos b θ) (lower_le_one b h θ)).choose_spec.2 hm,
    Real.log_exp]

def chartProbe {n : ℕ} (c : Chart n) (θ : Fin n → ℂ) (imag : Bool) : ProbeFamily n where
  φ i := chartBump (c.val i) (c.property.1 i) (θ i)
  smooth i := chartBump_smooth (c.val i) (c.property.1 i) (θ i)
  nonneg i := chartBump_nonneg (c.val i) (c.property.1 i) (θ i)
  outer := fun p => trig imag (∑ i,
    (-chartLog (c.val i) (c.property.1 i) (θ i) (p i) -
      shiftA (c.val i) (θ i) + inner ℝ (θ i) (center (c.val i))))
  outer_smooth := (trig_smooth imag).comp
    (ContDiff.sum fun j _ =>
      (((chartLog_smooth (c.val j) (c.property.1 j) (θ j)).comp
        (contDiff_apply ℝ ℝ j)).neg.sub contDiff_const).add contDiff_const)

theorem chartProbe_outer_smooth {n : ℕ} (c : Chart n) (θ : Fin n → ℂ) (imag : Bool) :
    ContDiff ℝ ∞ (chartProbe c θ imag).outer := (chartProbe c θ imag).outer_smooth

theorem chartProbe_bound {n : ℕ} (c : Chart n) (θ : Fin n → ℂ) (imag : Bool) (ξ : Conf) :
    ‖(chartProbe c θ imag).eval ξ‖ ≤ 1 := abs_trig_le_one _ _

private theorem stat_add {f : C_c(ℂ, ℝ)} (ζ : Conf) (z : ℂ) :
    (MarkedCharts.kappa (z, ζ)).stat f = ζ.stat f + f z := by
  change (∫ y, f y ∂(ζ.toMeasure + Measure.dirac z)) = _
  rw [integral_add_measure (ζ.integrable f) (integrable_dirac (by simp)), integral_dirac]
  rfl

private theorem selected_count {b : BallCode}
    (h : 0 < innerRadius b ∧ innerRadius b < outerRadius b)
    {ξ : Conf} {z : ℂ} (hz : z ∈ small b)
    (hocc : 1 ≤ ξ.toMeasure {z}) (hcount : ξ.toMeasure (large b) < 2) :
    (eraseAt ξ z).toMeasure (large b) = 0 := by
  have hzLarge : z ∈ large b := (Metric.closedBall_subset_closedBall h.2.le)
    (Metric.ball_subset_closedBall hz)
  obtain ⟨k,hk⟩ := count_closedBall ξ (center b) (outerRadius b)
  change ξ.toMeasure (large b) = (k : ℝ≥0∞) at hk
  have hge : (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞) :=
    (hocc.trans (measure_mono (singleton_subset_iff.2 hzLarge))).trans_eq hk
  have hlt : (k : ℝ≥0∞) < 2 := hk.symm.trans_lt hcount
  have he : k = 1 := by
    have hl₁ : 1 ≤ k := by exact_mod_cast hge
    have hl₂ : k < 2 := by exact_mod_cast hlt
    omega
  rw [eraseAt_apply ξ z (show MeasurableSet (large b) from Metric.isClosed_closedBall.measurableSet), ite_eq_left hocc, hk, he]
  simp [hzLarge]

private theorem stat_chartBump_zero (b : BallCode)
    (h : 0 < innerRadius b ∧ innerRadius b < outerRadius b) (θ : ℂ)
    (ζ : Conf) (hζ : ζ.toMeasure (large b) = 0) :
    ζ.stat (chartBump b h θ) = 0 := by
  apply integral_eq_zero_of_ae
  have he : ∀ᵐ z ∂ζ.toMeasure, z ∉ large b := measure_eq_zero_iff_ae_notMem.mp hζ
  exact he.mono fun _ hz => chartBump_zero b h θ hz

private theorem stat_chartBump_at_atom {b : BallCode}
    (h : 0 < innerRadius b ∧ innerRadius b < outerRadius b)
    (θ : ℂ) {ξ : Conf} {z : ℂ} (hz : z ∈ small b) (hocc : 1 ≤ ξ.toMeasure {z})
    (hcount : ξ.toMeasure (large b) < 2) :
    ξ.stat (chartBump b h θ) = affine b θ z := by
  calc
    _ = (MarkedCharts.kappa (MarkedCharts.atomLab ξ z)).stat (chartBump b h θ) := by
      rw [MarkedCharts.kappa_atomLab hocc]
    _ = _ := by
      rw [show MarkedCharts.atomLab ξ z = (z, eraseAt ξ z) from rfl, stat_add,
        stat_chartBump_zero b h θ _ (selected_count h hz hocc hcount), zero_add,
        chartBump_affine b h θ hz]

private theorem chartProbe_of_stats {n : ℕ} (c : Chart n) (θ : Fin n → ℂ) (imag : Bool)
    {ξ : Conf} {x : Fin n → ℂ} (hx : ∀ j, x j ∈ small (c.val j))
    (hstat : ∀ j, ξ.stat (chartBump (c.val j) (c.property.1 j) (θ j)) =
      affine (c.val j) (θ j) (x j)) :
    (chartProbe c θ imag).eval ξ = trig imag (phase θ x) := by
  change trig imag (∑ j,
    (-chartLog (c.val j) (c.property.1 j) (θ j)
        (Real.exp (-ξ.stat (chartBump (c.val j) (c.property.1 j) (θ j)))) -
        shiftA (c.val j) (θ j) + inner ℝ (θ j) (center (c.val j)))) = _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hstat j, chartLog_exp _ _ _ (hx j)]
  simp [affine, inner_sub_right]

theorem chartProbe_eq_trig {n : ℕ} (c : Chart n) (θ : Fin n → ℂ) (imag : Bool)
    {ξ : Conf} {x : Fin n → ℂ} (h : (ξ,x) ∈ domain c)
    (hocc : ∀ j, 1 ≤ ξ.toMeasure {x j}) :
    (chartProbe c θ imag).eval ξ = trig imag (phase θ x) :=
  chartProbe_of_stats c θ imag (fun j => (h j).1) fun j =>
    stat_chartBump_at_atom (c.property.1 j) (θ j) (h j).1 (hocc j) (h j).2

private theorem small_subset_large {n : ℕ} (c : Chart n) (j : Fin n) :
    small (c.val j) ⊆ large (c.val j) :=
  Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (c.property.1 j).2.le)

private theorem no_other_atom {n : ℕ} {c : Chart n} {ξ : Conf} {x : Fin n → ℂ}
    (h : (ξ,x) ∈ domain c) (hocc : ∀ j, 1 ≤ ξ.toMeasure {x j})
    {z : ℂ} (hz : 1 ≤ ξ.toMeasure {z}) {j : Fin n}
    (hzj : z ∈ large (c.val j)) : z = x j := by
  by_contra hne
  have hs := selected_count (c.property.1 j) (h j).1 (hocc j) (h j).2
  have e := congrArg (fun m : Measure ℂ => m {z}) (eraseAt_add ξ (x j) (hocc j))
  have hd : Measure.dirac (x j) ({z} : Set ℂ) = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    exact indicator_of_notMem (show x j ∉ ({z} : Set ℂ) from fun hz => hne (mem_singleton_iff.mp hz).symm) _
  rw [Measure.add_apply, hd, add_zero] at e
  exact not_le_of_gt (by norm_num : (0 : ℝ≥0∞) < 1)
    (hz.trans (e.trans_le ((measure_mono (singleton_subset_iff.mpr hzj)).trans_eq hs)))

private theorem phase_update {n : ℕ} (θ x : Fin n → ℂ) (j : Fin n) (y : ℂ) :
    phase θ (Function.update x j y) = phase θ x + inner ℝ (θ j) (y - x j) := by
  classical
  have he : phase θ (Function.update x j y) - phase θ x = inner ℝ (θ j) (y - x j) := by
    unfold phase
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp [inner_sub_right]
    · intro i _ hi
      simp [Function.update_of_ne hi]
    · simp
  linarith only [he]

private theorem selected_germ {n : ℕ} (c : Chart n) (θ : Fin n → ℂ) (imag : Bool)
    {ξ : Conf} {x : Fin n → ℂ} (h : (ξ,x) ∈ domain c)
    (hocc : ∀ j, 1 ≤ ξ.toMeasure {x j}) (j : Fin n) :
    (fun y => reinsert (chartProbe c θ imag).eval (y, eraseAt ξ (x j))) =ᶠ[𝓝 (x j)]
      (fun y => trig imag (phase θ x + inner ℝ (θ j) (y - x j))) := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (h j).1] with y hy
  change y ∈ small (c.val j) at hy
  change (chartProbe c θ imag).eval (MarkedCharts.kappa (y, eraseAt ξ (x j))) = _
  rw [← phase_update]
  apply chartProbe_of_stats
  · intro k
    by_cases e : k = j
    · subst k
      simpa only [Function.update_self] using hy
    · simpa only [Function.update_of_ne e] using (h k).1
  · intro k
    rw [stat_add]
    by_cases e : k = j
    · subst k
      rw [stat_chartBump_zero _ _ _ _ (selected_count (c.property.1 j) (h j).1 (hocc j) (h j).2),
        zero_add, chartBump_affine _ _ _ hy, Function.update_self]
    · have hne (z : ℂ) (hz : z ∈ small (c.val j)) : z ∉ large (c.val k) :=
        fun hk => Set.disjoint_left.mp (c.property.2 (Ne.symm e)) (small_subset_large c j hz) hk
      have hl := stat_add (f := chartBump (c.val k) (c.property.1 k) (θ k)) (eraseAt ξ (x j)) (x j)
      rw [show MarkedCharts.kappa (x j, eraseAt ξ (x j)) = ξ from MarkedCharts.kappa_atomLab (hocc j),
        chartBump_zero _ _ _ (hne _ (h j).1), add_zero,
        stat_chartBump_at_atom (c.property.1 k) (θ k) (h k).1 (hocc k) (h k).2] at hl
      rw [chartBump_zero _ _ _ (hne _ hy), add_zero, Function.update_of_ne e, ← hl]

private theorem unselected_germ {n : ℕ} (c : Chart n) (θ : Fin n → ℂ) (imag : Bool)
    {ξ : Conf} {x : Fin n → ℂ} (h : (ξ,x) ∈ domain c)
    (hocc : ∀ j, 1 ≤ ξ.toMeasure {x j}) {z : ℂ} (hz : 1 ≤ ξ.toMeasure {z})
    (hne : ∀ j, z ≠ x j) :
    (fun y => reinsert (chartProbe c θ imag).eval (y, eraseAt ξ z)) =ᶠ[𝓝 z]
      (fun _ => trig imag (phase θ x)) := by
  have hout (j : Fin n) : z ∉ large (c.val j) :=
    fun hzj => hne j (no_other_atom h hocc hz hzj)
  have ho : IsOpen (⋂ j : Fin n, (large (c.val j))ᶜ) :=
    isOpen_iInter_of_finite fun _ => Metric.isClosed_closedBall.isOpen_compl
  filter_upwards [ho.mem_nhds (mem_iInter.mpr hout)] with y hy
  change (chartProbe c θ imag).eval (MarkedCharts.kappa (y, eraseAt ξ z)) = _
  apply chartProbe_of_stats c θ imag (fun j => (h j).1)
  intro j
  have hl := stat_add (f := chartBump (c.val j) (c.property.1 j) (θ j)) (eraseAt ξ z) z
  rw [show MarkedCharts.kappa (z, eraseAt ξ z) = ξ from MarkedCharts.kappa_atomLab hz,
    chartBump_zero _ _ _ (hout j), add_zero,
    stat_chartBump_at_atom (c.property.1 j) (θ j) (h j).1 (hocc j) (h j).2] at hl
  rw [stat_add, chartBump_zero _ _ _ (mem_iInter.mp hy j), add_zero, ← hl]


/-! ## First and second derivatives of the chart germs -/

private theorem hasFDerivAt_trig {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (imag : Bool) {g : E → ℝ} {g' : E →L[ℝ] ℝ} {z : E} (h : HasFDerivAt g g' z) :
    HasFDerivAt (trig imag ∘ g) (dTrig imag (g z) • g') z := by
  cases imag
  · exact h.cos
  · exact h.sin

private theorem hasFDerivAt_dTrig {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (imag : Bool) {g : E → ℝ} {g' : E →L[ℝ] ℝ} {z : E} (h : HasFDerivAt g g' z) :
    HasFDerivAt (dTrig imag ∘ g) (-trig imag (g z) • g') z := by
  cases imag
  · change HasFDerivAt (fun x => -Real.sin (g x)) ((-Real.cos (g z)) • g') z
    have hd : HasDerivAt (fun r : ℝ => -Real.sin r) (-Real.cos (g z)) (g z) :=
      (Real.hasDerivAt_sin (g z)).neg
    exact hd.comp_hasFDerivAt z h
  · exact h.cos

private theorem partials_of_germ {f : Conf → ℝ} {ζ : Conf} {z θ e : ℂ} {r : ℝ} {imag : Bool}
    (h : (fun y => reinsert f (y,ζ)) =ᶠ[𝓝 z]
      (fun y => trig imag (r + inner ℝ θ (y - z)))) :
    tagPartial e (reinsert f) (z,ζ) = dTrig imag r * inner ℝ θ e ∧
      tagPartial e (tagPartial e (reinsert f)) (z,ζ) =
        -trig imag r * (inner ℝ θ e) ^ 2 := by
  let L := InnerProductSpace.toDual ℝ ℂ θ
  let g (y : ℂ) := r + inner ℝ θ (y - z)
  have hg (y : ℂ) : HasFDerivAt g L y := by
    simpa only [ContinuousLinearMap.comp_id, g, Function.comp_def, id_eq, L,
      InnerProductSpace.toDual_apply_apply] using
      (L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const z)).const_add r
  have hgz : g z = r := by simp [g]
  have he (y : ℂ) : fderiv ℝ (trig imag ∘ g) y e = dTrig imag (g y) * inner ℝ θ e := by
    rw [(hasFDerivAt_trig imag (hg y)).fderiv, smul_apply, smul_eq_mul]
    rfl
  have hh : (fun y => tagPartial e (reinsert f) (y,ζ)) =ᶠ[𝓝 z]
      (fun y => dTrig imag (g y) * inner ℝ θ e) := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    exact (congrArg (fun k : ℂ →L[ℝ] ℝ => k e) hy).trans (he y)
  refine ⟨by simpa only [hgz] using hh.eq_of_nhds, ?_⟩
  change fderiv ℝ (fun y => tagPartial e (reinsert f) (y,ζ)) z e = _
  rw [hh.fderiv_eq]
  have hd := ((hasFDerivAt_dTrig imag (hg z)).mul_const (inner ℝ θ e)).fderiv
  simp only [Function.comp_def] at hd
  rw [hd]
  simp only [hgz, smul_apply, smul_eq_mul, L,
    InnerProductSpace.toDual_apply_apply]
  ring

private theorem partials_of_const_germ {f : Conf → ℝ} {ζ : Conf} {z e : ℂ} {r : ℝ}
    (h : (fun y => reinsert f (y,ζ)) =ᶠ[𝓝 z] fun _ => r) :
    tagPartial e (reinsert f) (z,ζ) = 0 ∧ tagPartial e (tagPartial e (reinsert f)) (z,ζ) = 0 := by
  have hh : (fun y => tagPartial e (reinsert f) (y,ζ)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    change fderiv ℝ (fun u => reinsert f (u,ζ)) y e = 0
    simp only [hy, fderiv_const_apply, zero_apply]
  exact ⟨hh.eq_of_nhds, by
    change fderiv ℝ (fun y => tagPartial e (reinsert f) (y,ζ)) z e = _
    simp only [hh.fderiv_eq, fderiv_const_apply, zero_apply]⟩

private theorem inner_axes (a b : ℂ) :
    inner ℝ a (1 : ℂ) * inner ℝ (1 : ℂ) b +
      inner ℝ a Complex.I * inner ℝ Complex.I b = inner ℝ a b := by
  simp [Complex.inner, Complex.mul_re, mul_comm]

private theorem norm_axes (a : ℂ) :
    (inner ℝ a (1 : ℂ)) ^ 2 + (inner ℝ a Complex.I) ^ 2 = ‖a‖ ^ 2 := by
  simpa only [← real_inner_comm a (1 : ℂ), ← real_inner_comm a Complex.I, pow_two,
    real_inner_self_eq_norm_sq] using inner_axes a a

theorem tagGenerator_selected {n : ℕ} (c : Chart n) (θ : Fin n → ℂ) (imag : Bool)
    {ξ : Conf} {x : Fin n → ℂ} (h : (ξ,x) ∈ domain c)
    (hocc : ∀ j, 1 ≤ ξ.toMeasure {x j}) (j : Fin n) :
    tagGenerator (chartProbe c θ imag).eval (MarkedCharts.atomLab ξ (x j)) =
      dTrig imag (phase θ x) *
        inner ℝ (θ j) (bLab (MarkedCharts.atomLab ξ (x j))) -
      (1 / 2 : ℝ) * trig imag (phase θ x) * ‖θ j‖ ^ 2 := by
  have hp (e : ℂ) := partials_of_germ (e := e) (selected_germ c θ imag h hocc j)
  rw [tagGenerator_eq_components (chartProbe c θ imag).eval_mem_Csector,
    d_b_eq_two_bLab, real_inner_smul_right, real_inner_smul_right]
  simp only [MarkedCharts.atomLab]
  rw [(hp 1).1, (hp 1).2, (hp Complex.I).1, (hp Complex.I).2]
  have hinner := inner_axes (θ j) (bLab (x j, eraseAt ξ (x j)))
  have hnorm := norm_axes (θ j)
  linear_combination dTrig imag (phase θ x) * hinner -
    (1 / 2 : ℝ) * trig imag (phase θ x) * hnorm

theorem tagGenerator_unselected {n : ℕ} (c : Chart n) (θ : Fin n → ℂ) (imag : Bool)
    {ξ : Conf} {x : Fin n → ℂ} (h : (ξ,x) ∈ domain c)
    (hocc : ∀ j, 1 ≤ ξ.toMeasure {x j}) {z : ℂ} (hz : 1 ≤ ξ.toMeasure {z})
    (hne : ∀ j, z ≠ x j) :
    tagGenerator (chartProbe c θ imag).eval (MarkedCharts.atomLab ξ z) = 0 := by
  have hp (e : ℂ) := partials_of_const_germ (e := e) (unselected_germ c θ imag h hocc hz hne)
  rw [tagGenerator_eq_components (chartProbe c θ imag).eval_mem_Csector]
  simp only [MarkedCharts.atomLab, (hp 1).1, (hp 1).2, (hp Complex.I).1, (hp Complex.I).2,
    zero_mul, add_zero, mul_zero]


private theorem mult_pos_of_one_le {ξ : Conf} {z : ℂ} (h : 1 ≤ ξ.toMeasure {z}) :
    0 < mult ξ z := by
  rw [← mult_cast] at h
  exact lt_of_lt_of_le Nat.zero_lt_one (by exact_mod_cast h)

private theorem one_le_of_occ {ξ : Conf} (o : Occ ξ) : 1 ≤ ξ.toMeasure {o.1} := by
  rw [← mult_cast]
  exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_le o.2.val |>.trans_lt o.2.isLt))

def varianceRate {n : ℕ} (θ : Fin n → ℂ) : ℝ := ∑ j, ‖θ j‖ ^ 2

def driftRate {n : ℕ} (θ : Fin n → ℂ) (ξ : Conf) (x : Fin n → ℂ) : ℝ :=
  ∑ j, inner ℝ (θ j) (bLab (MarkedCharts.atomLab ξ (x j)))

theorem occurrenceGenerator_chart {n : ℕ} (c : Chart n) (θ : Fin n → ℂ) (imag : Bool)
    {ξ : Conf} {x : Fin n → ℂ} (h : (ξ,x) ∈ domain c) (hs : GinibreLimit.Simple.simple ξ)
    (hx : Injective x) (hocc : ∀ j, 1 ≤ ξ.toMeasure {x j}) :
    occurrenceGenerator (chartProbe c θ imag).eval ξ =
      dTrig imag (phase θ x) * driftRate θ ξ x -
        (1 / 2 : ℝ) * trig imag (phase θ x) * varianceRate θ := by
  classical
  let a (j : Fin n) : Occ ξ := ⟨x j, ⟨0,mult_pos_of_one_le (hocc j)⟩⟩
  let E : Fin n ↪ Occ ξ := ⟨a, fun _ _ h => hx (congrArg Sigma.fst h)⟩
  let p := chartProbe c θ imag
  rw [p.occurrenceGenerator_eq_tsum]
  have ho (o : Occ ξ) (hn : o ∉ Finset.univ.map E) : ∀ j, o.1 ≠ x j := by
    intro j he
    have ha : o = E j := by
      apply Sigma.ext he
      have hle : mult ξ (o.1) ≤ 1 := hs o.1
      have hle' : mult ξ (x j) ≤ 1 := hs (x j)
      have hz : o.2.val = 0 := by omega
      exact (Fin.heq_ext_iff (congrArg (mult ξ) he)).2 hz
    exact hn (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,ha.symm⟩)
  rw [tsum_eq_sum (s := Finset.univ.map E) (fun o hn =>
    tagGenerator_unselected c θ imag h hocc (one_le_of_occ o) (ho o hn)),
    Finset.sum_map]
  change (∑ j, tagGenerator p.eval (MarkedCharts.atomLab ξ (x j))) = _
  simp_rw [show p = chartProbe c θ imag from rfl, tagGenerator_selected c θ imag h hocc,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  rfl

def phaseExp {n : ℕ} (θ x : Fin n → ℂ) : ℂ := Complex.exp (Complex.I * ↑(phase θ x))

/-- The two real probe generators recover the complex joint symbol, with the
factor one half and the sum of squared real planar frequencies. -/
theorem chart_symbol {n : ℕ} (c : Chart n) (θ : Fin n → ℂ)
    {ξ : Conf} {x : Fin n → ℂ} (h : (ξ,x) ∈ domain c) (hs : GinibreLimit.Simple.simple ξ)
    (hx : Injective x) (hocc : ∀ j, 1 ≤ ξ.toMeasure {x j}) :
    (↑(occurrenceGenerator (chartProbe c θ false).eval ξ) : ℂ) +
      Complex.I * ↑(occurrenceGenerator (chartProbe c θ true).eval ξ) =
      phaseExp θ x * (Complex.I * ↑(driftRate θ ξ x) - ↑(varianceRate θ / 2)) := by
  rw [occurrenceGenerator_chart c θ false h hs hx hocc,
    occurrenceGenerator_chart c θ true h hs hx hocc]
  have he : phaseExp θ x = (↑(Real.cos (phase θ x)) : ℂ) +
      ↑(Real.sin (phase θ x)) * Complex.I := by
    rw [phaseExp, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [he]
  apply Complex.ext <;>
    simp only [trig, dTrig, Bool.false_eq_true, ite_false, ite_true,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] <;> ring

theorem chartProbe_continuous {n : ℕ} (c : Chart n) (θ : Fin n → ℂ) (imag : Bool) :
    Continuous (chartProbe c θ imag).eval :=
  ConfQuasiRegular.continuous_of_mem_Csector (chartProbe c θ imag).eval_mem_Csector

theorem chartProbe_optional_sampling {n : ℕ} (c : Chart n) (θ : Fin n → ℂ) (imag : Bool)
    (T : ℝ≥0) {σ τ : ConfigPath → WithTop ℝ≥0}
    (hσ : IsStoppingTime history σ) (hτ : IsStoppingTime history τ)
    (hστ : σ ≤ τ) (hτT : ∀ w, τ w ≤ ↑T) :
    letI : MeasurableSpace ConfigPath := ambient equilibrium
    let z := GeneratorMartingale.dynkin ev (chartProbe c θ imag).eval
      (occurrenceGenerator (chartProbe c θ imag).eval)
    Integrable (stoppedValue z σ) completedEquilibrium ∧
      Integrable (stoppedValue z τ) completedEquilibrium ∧
      stoppedValue z σ =ᵐ[completedEquilibrium]
        completedEquilibrium[stoppedValue z τ | hσ.measurableSpace] := by
  let p := chartProbe c θ imag
  have hpair : GeneratorMartingale.GeneratorPair ginForm
      ((MemLp.of_bound (chartProbe_continuous c θ imag).measurable.aestronglyMeasurable 1
        (.of_forall (chartProbe_bound c θ imag))).toLp p.eval)
      (p.occurrenceGenerator_memLp.toLp (occurrenceGenerator p.eval)) :=
    probe_generatorPair p
  exact GeneratorMartingale.dynkin_bounded_optional_sampling ginForm deterministicMarkov stationary
    GinConfAssociation.P_representsQC (chartProbe_continuous c θ imag) (chartProbe_bound c θ imag)
    (measurable_occurrenceGenerator p.eval_mem_Csector) p.occurrenceGenerator_memLp hpair
    T hσ hτ hστ hτT


/-! ## The pinned trajectory and finite chart selection -/

def state {n : ℕ} (a : Fin n ↪ ℕ) (t : ℝ≥0) (w : ConfigPath) :
    Conf × (Fin n → ℂ) := (w t, fun j => labelX (a j) t w)

theorem continuous_state {n : ℕ} (a : Fin n ↪ ℕ) (w : ConfigPath) :
    Continuous (fun t => state a t w) :=
  w.continuous.prodMk (continuous_pi fun j => LabelOccupation.continuous_labelX (a j) w)

theorem progressive_state {n : ℕ} (a : Fin n ↪ ℕ) :
    letI : MeasurableSpace ConfigPath := ambient equilibrium
    IsProgressive history (state a) := by
  have hw : IsProgressive history (ev (X := Conf)) :=
    AugmentedFiltration.progressive_of_adapted_rightContinuous
      (fun _ => (FiltrationTransportGeneric.history_eval ev le_rfl).eventuallyMeasurable)
      (fun w _ => w.continuous.continuousAt.continuousWithinAt)
  intro t
  let _ : MeasurableSpace ConfigPath := history t
  have hx : Measurable (fun p : Iic t × ConfigPath => fun j : Fin n => labelX (a j) p.1 p.2) :=
    measurable_pi_iff.mpr fun j =>
      (LabelOccupation.progressive_label_of_ae_WNE equilibrium NonCollision.ae_WNE (a j)).1 t
  exact (hw t).prodMk hx

private theorem label_simple_occ {w : ConfigPath} (hw : w ∈ AtomBranches.WNE)
    (i : ℕ) (t : ℝ≥0) :
    (w t).toMeasure {labelX i t w} = 1 := by
  let u : PathLift.W := ⟨w, hw⟩
  have hi : Measure.dirac (labelX i t w) ≤ (w t).toMeasure := by
    rw [LabelOccupation.labelX, PathLift.extend_coe _ u, ← PathLift.lpath_unlabel u t]
    exact Measure.le_sum (fun j : ℕ => Measure.dirac (PathLift.lpath u t j)) i
  have hs : (w t).toMeasure {labelX i t w} ≤ 1 := by
    rw [← mult_cast]
    exact_mod_cast (hw.1 t).1 (labelX i t w)
  exact le_antisymm hs (by simpa using hi ({labelX i t w} : Set ℂ))

private theorem label_injective {w : ConfigPath} (hw : w ∈ AtomBranches.WNE) (t : ℝ≥0) :
    Injective (fun i => labelX i t w) := by
  classical
  intro i j hij
  by_contra hne
  let u : PathLift.W := ⟨w, hw⟩
  let z := labelX i t w
  have hsum := congrArg (fun m : Measure ℂ => m {z}) (PathLift.lpath_unlabel u t)
  change Measure.sum (fun i : ℕ => Measure.dirac (PathLift.lpath u t i)) {z} =
    (w t).toMeasure {z} at hsum
  rw [Measure.sum_apply _ (measurableSet_singleton _), label_simple_occ hw i t] at hsum
  have hi : PathLift.lpath u t i = z := by
    change PathLift.lpath u t i = PathLift.extend PathLift.lpath u.val t i
    rw [PathLift.extend_coe]
  have hj : PathLift.lpath u t j = z := by
    calc
      _ = labelX j t w := by
        change PathLift.lpath u t j = PathLift.extend PathLift.lpath u.val t j
        rw [PathLift.extend_coe]
      _ = z := hij.symm
  have hle := ENNReal.sum_le_tsum (f := fun k => Measure.dirac (PathLift.lpath u t k) {z}) {i,j}
  rw [hsum, Finset.sum_insert (by simpa using hne), Finset.sum_singleton, hi, hj] at hle
  norm_num at hle

theorem chart_cover_trace {n : ℕ} (a : Fin n ↪ ℕ) {w : ConfigPath}
    (hw : w ∈ AtomBranches.WNE) (t : ℝ≥0) :
    ∃ c : Chart n, state a t w ∈ domain c :=
  exists_chart ((label_injective hw t).comp a.injective) (fun j => label_simple_occ hw (a j) t)

theorem chart_symbol_trace {n : ℕ} (a : Fin n ↪ ℕ) (c : Chart n) (θ : Fin n → ℂ)
    {w : ConfigPath} (hw : w ∈ AtomBranches.WNE) (t : ℝ≥0)
    (h : state a t w ∈ domain c) :
    (↑(occurrenceGenerator (chartProbe c θ false).eval (w t)) : ℂ) +
      Complex.I * ↑(occurrenceGenerator (chartProbe c θ true).eval (w t)) =
      phaseExp θ (fun j => labelX (a j) t w) *
        (Complex.I * ↑(∑ j, inner ℝ (θ j) (Force2.b (labelY (a j) t w))) -
          ↑(varianceRate θ / 2)) := by
  exact chart_symbol c θ h (hw.1 t).1 ((label_injective hw t).comp a.injective)
    (fun j => (label_simple_occ hw (a j) t).ge)

theorem exists_finite_chart_cover {n : ℕ} (a : Fin n ↪ ℕ) {w : ConfigPath}
    (hw : w ∈ AtomBranches.WNE) (T : ℝ≥0) :
    ∃ A : Finset (Chart n), ∀ t ≤ T, state a t w ∈ ⋃ c ∈ A, domain c := by
  have hI : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
  have hK := hI.image (continuous_state a w)
  have hcover : (fun t => state a t w) '' Iic T ⊆ ⋃ c : Chart n, domain c := by
    rintro _ ⟨t, _, rfl⟩
    obtain ⟨c,hc⟩ := chart_cover_trace a hw t
    exact mem_iUnion.mpr ⟨c,hc⟩
  obtain ⟨A,hA⟩ := hK.elim_finite_subcover domain isOpen_domain hcover
  exact ⟨A,fun t ht => hA ⟨t,ht,rfl⟩⟩

open Classical in
def firstIndex {Ω : Type*} (U : ℕ → Set Ω) (w : Ω) : ℕ :=
  if h : ∃ n, w ∈ U n then Nat.find h + 1 else 0

private theorem measurable_find {Ω : Type*} {m : MeasurableSpace Ω}
    (U : ℕ → Set Ω) (hU : ∀ n, MeasurableSet (U n)) :
    Measurable (firstIndex U) := by
  classical
  unfold firstIndex
  apply measurable_to_countable'
  intro k
  cases k with
  | zero =>
      have he : (fun w => if h : ∃ n, w ∈ U n then Nat.find h + 1 else 0) ⁻¹' {0} =
          (⋃ n, U n)ᶜ := by
        ext w
        simp
      rw [he]
      exact (MeasurableSet.iUnion hU).compl
  | succ k =>
      have he : (fun w => if h : ∃ n, w ∈ U n then Nat.find h + 1 else 0) ⁻¹' {k+1} =
          U k ∩ ⋂ j : ℕ, if j < k then (U j)ᶜ else univ := by
        ext w
        change (if h : ∃ n, w ∈ U n then Nat.find h + 1 else 0) = k+1 ↔
          w ∈ U k ∧ w ∈ ⋂ j : ℕ, if j < k then (U j)ᶜ else univ
        simp only [mem_iInter]
        by_cases h : ∃ n, w ∈ U n
        · rw [dite_eq_left h, Nat.add_right_cancel_iff]
          constructor
          · intro e
            refine ⟨e ▸ Nat.find_spec h, fun j => ?_⟩
            split_ifs with hj
            · exact Nat.find_min h (e.symm ▸ hj)
            · exact mem_univ _
          · rintro ⟨hk,hj⟩
            apply le_antisymm (Nat.find_min' h hk)
            by_contra! hh
            exact (by simpa [hh] using hj (Nat.find h) : w ∉ U (Nat.find h)) (Nat.find_spec h)
        · simp only [dite_eq_right h, Nat.zero_ne_add_one, false_iff, not_and]
          exact fun hk => (h ⟨k,hk⟩).elim
      rw [he]
      exact (hU k).inter (MeasurableSet.iInter fun j => by
        split_ifs
        · exact (hU j).compl
        · exact MeasurableSet.univ)

open AugmentedFiltration (valueAtStop stoppedEvent_valueAtStop)

theorem stopped_chart_selection {n : ℕ} (a : Fin n ↪ ℕ)
    {τ : ConfigPath → WithTop ℝ≥0} (hτ : IsStoppingTime history τ)
    {T : ℝ≥0} (hτT : ∀ w, τ w ≤ ↑T)
    (U : ℕ → Set (Conf × (Fin n → ℂ))) (hU : ∀ j, MeasurableSet (U j)) :
    Measurable[hτ.measurableSpace, _] (firstIndex
      (fun j => valueAtStop (state a) τ 0 ⁻¹' U j)) := by
  apply measurable_find
  intro j
  obtain ⟨_,hrestrict⟩ := stoppedEvent_valueAtStop (progressive_state a) hτ (hU j)
  refine ⟨?_,hrestrict⟩
  have he : (valueAtStop (state a) τ 0 ⁻¹' U j) ∩ {w | τ w ≤ ↑T} =
      valueAtStop (state a) τ 0 ⁻¹' U j := inter_eq_left.mpr (fun w _ => hτT w)
  exact (le_iSup (fun s => history s) T) _ (he ▸ hrestrict T)


/-! ## Bounded displacement stops -/

section Displacement

variable {Ω Z : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}
  [PseudoMetricSpace Z]

def moveStop (X : ℝ≥0 → Ω → Z) (σ : Ω → WithTop ℝ≥0) (δ : ℝ) (T : ℝ≥0) :
    Ω → WithTop ℝ≥0 := fun w => min (↑T)
  (hittingAfter (fun t w => dist (X t w) (valueAtStop X σ 0 w)) (Ioi δ) ((σ w).untopD 0) w)

theorem moveStop_le_horizon (X : ℝ≥0 → Ω → Z) (σ : Ω → WithTop ℝ≥0)
    (δ : ℝ) (T : ℝ≥0) (w : Ω) :
    moveStop X σ δ T w ≤ ↑T := min_le_left _ _

private theorem coe_stop_time (s : WithTop ℝ≥0) (hs : s ≠ ⊤) :
    (↑(s.untopD 0) : WithTop ℝ≥0) = s := by
  lift s to ℝ≥0 using hs
  rfl

theorem start_le_moveStop (X : ℝ≥0 → Ω → Z) {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0}
    (hσT : ∀ w, σ w ≤ ↑T) (δ : ℝ) : σ ≤ moveStop X σ δ T := by
  intro w
  have he : (↑((σ w).untopD 0) : WithTop ℝ≥0) = σ w :=
    coe_stop_time _ ((hσT w).trans_lt (WithTop.coe_lt_top _)).ne
  refine le_min (hσT w) ?_
  exact he ▸ (le_hittingAfter (u := fun t p => dist (X t p) (valueAtStop X σ 0 p))
    (s := Ioi δ) (n := (σ w).untopD 0) w)

private def rationalTime (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

private theorem dense_rationalTime : DenseRange rationalTime :=
  (show Surjective Real.toNNReal from fun t => ⟨t,by simp⟩).denseRange.comp
    Rat.denseRange_cast continuous_real_toNNReal

theorem isStoppingTime_moveStop [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [F.IsRightContinuous] {X : ℝ≥0 → Ω → Z}
    (hprog : IsProgressive F X) (hcont : ∀ w, Continuous (fun t => X t w))
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ) {T : ℝ≥0}
    (hσT : ∀ w, σ w ≤ ↑T) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsStoppingTime F (moveStop X σ δ T) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  classical
  by_cases ht : T < t
  · have he : {w | moveStop X σ δ T w < ↑t} = univ :=
      eq_univ_of_forall fun w => (moveStop_le_horizon X σ δ T w).trans_lt (WithTop.coe_lt_coe.mpr ht)
    rw [he]
    exact MeasurableSet.univ
  · have he : {w | moveStop X σ δ T w < ↑t} =
        ⋃ q : ℚ, if rationalTime q < t then
          {w | σ w ≤ (rationalTime q : WithTop ℝ≥0) ∧
            δ < dist (X (rationalTime q) w) (valueAtStop X σ 0 w)}
        else ∅ := by
      ext w
      have hσw : (↑((σ w).untopD 0) : WithTop ℝ≥0) = σ w :=
        coe_stop_time _ ((hσT w).trans_lt (WithTop.coe_lt_top _)).ne
      have hmin : ¬ (↑T : WithTop ℝ≥0) < ↑t := fun h => ht (WithTop.coe_lt_coe.mp h)
      simp only [mem_iUnion, mem_ofPred_eq, moveStop, min_lt_iff, hmin, false_or,
        hittingAfter_lt_iff, mem_Ico, mem_Ioi]
      constructor
      · rintro ⟨r, ⟨hlo,hhi⟩, hr⟩
        have hlt : (σ w).untopD 0 < r := by
          apply lt_of_le_of_ne hlo
          rintro rfl
          simp [valueAtStop, not_lt_of_ge hδ] at hr
        let V : Set ℝ≥0 := Ioo ((σ w).untopD 0) t ∩
          {u | δ < dist (X u w) (valueAtStop X σ 0 w)}
        have hV : IsOpen V := isOpen_Ioo.inter
          (isOpen_lt continuous_const ((hcont w).dist continuous_const))
        obtain ⟨q,hq⟩ := dense_rationalTime.exists_mem_open hV ⟨r,⟨hlt,hhi⟩,hr⟩
        refine ⟨q, ?_⟩
        rw [ite_eq_left hq.1.2]
        exact ⟨hσw ▸ (WithTop.coe_le_coe.mpr hq.1.1.le),hq.2⟩
      · rintro ⟨q,hq⟩
        split_ifs at hq with htq
        · refine ⟨rationalTime q, ⟨WithTop.coe_le_coe.mp ?_,htq⟩,hq.2⟩
          rw [hσw]
          exact hq.1
        · exact (notMem_empty _ hq).elim
    rw [he]
    apply MeasurableSet.iUnion
    intro q
    split_ifs with hq
    · let r := rationalTime q
      let _ : MeasurableSpace Ω := F r
      let a (w : Ω) := (min (σ w) (↑r : WithTop ℝ≥0)).untopD 0
      have ha : Measurable a := ((hσ.min_const r).measurable_of_le (fun _ => min_le_right _ _)).untopD 0
      have hal (w : Ω) : a w ≤ r := WithTop.untopD_le (min_le_right _ _)
      have hb : Measurable (fun w => X (a w) w) :=
        (hprog r).comp ((ha.codRestrict hal).prodMk measurable_id)
      have hc : MeasurableSet {w | δ < dist (X r w) (X (a w) w)} :=
        measurableSet_lt measurable_const ((hprog.adapted r).dist hb)
      have hd : {w | σ w ≤ (r : WithTop ℝ≥0) ∧ δ < dist (X r w) (valueAtStop X σ 0 w)} =
          {w | σ w ≤ (r : WithTop ℝ≥0)} ∩ {w | δ < dist (X r w) (X (a w) w)} := by
        ext w
        change (σ w ≤ ↑r ∧ δ < dist (X r w) (valueAtStop X σ 0 w)) ↔
          σ w ≤ ↑r ∧ δ < dist (X r w) (X (a w) w)
        constructor <;> rintro ⟨hs,hd⟩ <;>
          exact ⟨hs, by simpa only [valueAtStop, add_zero, a, min_eq_left hs] using hd⟩
      rw [hd]
      exact F.mono hq.le _ ((hσ.measurableSet_le r).inter hc)
    · exact @MeasurableSet.empty _ (F t)

theorem dist_le_before_moveStop {X : ℝ≥0 → Ω → Z} {σ : Ω → WithTop ℝ≥0}
    {δ : ℝ} {T r : ℝ≥0} {w : Ω} (hlo : (σ w).untopD 0 ≤ r)
    (hhi : (r : WithTop ℝ≥0) < moveStop X σ δ T w) :
    dist (X r w) (valueAtStop X σ 0 w) ≤ δ :=
  le_of_not_gt (notMem_of_lt_hittingAfter
    (u := fun t p => dist (X t p) (valueAtStop X σ 0 p)) (s := Ioi δ)
    (hhi.trans_le (min_le_right _ _)) hlo)

def moveChain (X : ℝ≥0 → Ω → Z) (δ : ℝ) (T : ℝ≥0) : ℕ → Ω → WithTop ℝ≥0
  | 0 => fun _ => 0
  | k + 1 => moveStop X (moveChain X δ T k) δ T

theorem moveChain_le_horizon (X : ℝ≥0 → Ω → Z) (δ : ℝ) (T : ℝ≥0)
    (k : ℕ) (w : Ω) : moveChain X δ T k w ≤ ↑T := by
  cases k
  · exact WithTop.coe_le_coe.mpr zero_le
  · exact moveStop_le_horizon _ _ _ _ _

theorem monotone_moveChain (X : ℝ≥0 → Ω → Z) (δ : ℝ) (T : ℝ≥0) :
    Monotone (moveChain X δ T) :=
  monotone_nat_of_le_succ fun k =>
    start_le_moveStop X (moveChain_le_horizon X δ T k) δ

theorem isStoppingTime_moveChain [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [F.IsRightContinuous] {X : ℝ≥0 → Ω → Z}
    (hprog : IsProgressive F X) (hcont : ∀ w, Continuous (fun t => X t w))
    {δ : ℝ} (hδ : 0 ≤ δ) (T : ℝ≥0) (k : ℕ) :
    IsStoppingTime F (moveChain X δ T k) := by
  induction k with
  | zero => exact isStoppingTime_const F 0
  | succ k ih =>
      exact isStoppingTime_moveStop hprog hcont ih (moveChain_le_horizon X δ T k) hδ

end Displacement


/-! ## Pathwise termination and chart margins -/

section MetricGeometry

variable {Ω Z : Type*} [PseudoMetricSpace Z]

theorem displacement_of_moveStop_lt {X : ℝ≥0 → Ω → Z} {σ : Ω → WithTop ℝ≥0}
    {T : ℝ≥0} {δ : ℝ} {w : Ω}
    (hc : Continuous (fun r => X r w)) (hτ : moveStop X σ δ T w < ↑T) :
    δ ≤ dist (X ((moveStop X σ δ T w).untopD 0) w) (valueAtStop X σ 0 w) := by
  let f (r : ℝ≥0) := dist (X r w) (valueAtStop X σ 0 w)
  let U : Set ℝ≥0 := {r | (σ w).untopD 0 ≤ r ∧ δ < f r}
  let V : Set ℝ≥0 := {r | δ ≤ f r}
  have hv : IsClosed V := isClosed_le continuous_const (hc.dist continuous_const)
  have huv : U ⊆ V := fun _ hr => hr.2.le
  let H := hittingAfter (fun r p => dist (X r p) (valueAtStop X σ 0 p))
    (Ioi δ) ((σ w).untopD 0) w
  have hmin : min (↑T) H < (↑T : WithTop ℝ≥0) := hτ
  have hH : H < ↑T := (min_lt_iff.mp hmin).resolve_left (lt_irrefl _)
  have hne : U.Nonempty := by
    by_contra hn
    have he : H = ⊤ := hittingAfter_eq_top_iff.mpr fun r hr hmem => hn ⟨r,hr,hmem⟩
    rw [he] at hH
    exact (not_lt_of_ge le_top) hH
  have he : H = ↑(sInf U) := by
    unfold H
    simp only [hittingAfter_def]
    have hex : ∃ r, (σ w).untopD 0 ≤ r ∧
        dist (X r w) (valueAtStop X σ 0 w) ∈ Ioi δ := hne
    rw [ite_eq_left hex]
    rfl
  have hu : sInf U ∈ V := closure_minimal huv hv (csInf_mem_closure hne (OrderBot.bddBelow _))
  change δ ≤ f ((min (↑T) H).untopD 0)
  rw [min_eq_right hH.le, he, WithTop.untopD_coe]
  exact hu

theorem moveChain_reaches_horizon {X : ℝ≥0 → Ω → Z} {δ : ℝ} (hδ : 0 < δ)
    (T : ℝ≥0) (w : Ω) (hc : Continuous (fun r => X r w)) :
    ∃ k : ℕ, moveChain X δ T k w = ↑T := by
  by_contra! h
  let τ (k : ℕ) := (moveChain X δ T k w).untopD 0
  have hlt (k : ℕ) : moveChain X δ T k w < ↑T :=
    (moveChain_le_horizon X δ T k w).lt_of_ne (h k)
  have hcoe (k : ℕ) : (↑(τ k) : WithTop ℝ≥0) = moveChain X δ T k w :=
    coe_stop_time _ ((hlt k).trans (WithTop.coe_lt_top _)).ne
  have hT (k : ℕ) : τ k ≤ T := WithTop.untopD_le (moveChain_le_horizon X δ T k w)
  have hmono (k : ℕ) : τ k ≤ τ (k+1) := by
    rw [← WithTop.coe_le_coe, hcoe, hcoe]
    exact monotone_moveChain X δ T (by omega : k ≤ k+1) w
  have hd (k : ℕ) : δ ≤ dist (X (τ (k+1)) w) (X (τ k) w) := by
    simpa only [τ, moveChain, valueAtStop, add_zero] using
      displacement_of_moveStop_lt hc (hlt (k+1))
  have hI : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
  have hunif := hI.uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨ε,hε,he⟩ := Metric.uniformContinuousOn_iff.mp hunif δ hδ
  have hsep (k : ℕ) : (τ k : ℝ) + ε ≤ τ (k+1) := by
    have hn : ε ≤ dist (τ (k+1)) (τ k) := by
      by_contra! hx
      exact (not_lt_of_ge (hd k)) (he _ (hT (k+1)) _ (hT k) hx)
    have hh : (τ k : ℝ) ≤ τ (k+1) := hmono k
    change ε ≤ |(τ (k+1) : ℝ) - (τ k : ℝ)| at hn
    rw [abs_of_nonneg (sub_nonneg.mpr hh)] at hn
    linarith
  have hb (k : ℕ) : (k : ℝ) * ε ≤ τ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        push_cast
        linarith [hsep k]
  obtain ⟨k,hk⟩ := exists_nat_gt ((T : ℝ) / ε)
  have hk' := (div_lt_iff₀ hε).mp hk
  have hTk : (τ k : ℝ) ≤ T := hT k
  linarith [hb k]

theorem dist_le_through_moveStop {X : ℝ≥0 → Ω → Z} {σ : Ω → WithTop ℝ≥0}
    {δ : ℝ} (hδ : 0 ≤ δ) {T r : ℝ≥0} {w : Ω}
    (hc : Continuous (fun q => X q w)) (hlo : (σ w).untopD 0 ≤ r)
    (hhi : (r : WithTop ℝ≥0) ≤ moveStop X σ δ T w) :
    dist (X r w) (valueAtStop X σ 0 w) ≤ δ := by
  by_cases hr : (σ w).untopD 0 = r
  · simp [← hr, valueAtStop, hδ]
  let H : Set ℝ≥0 := {q | dist (X q w) (valueAtStop X σ 0 w) ≤ δ}
  have hH : IsClosed H := isClosed_le (hc.dist continuous_const) continuous_const
  have hsub : Ico ((σ w).untopD 0) r ⊆ H := fun q hq =>
    dist_le_before_moveStop hq.1 ((WithTop.coe_lt_coe.mpr hq.2).trans_le hhi)
  apply closure_minimal hsub hH
  rw [closure_Ico hr]
  exact ⟨hlo,le_rfl⟩

/-- Closed metric buffers at distance at least twice the movement threshold. -/
def buffered (U : Set Z) (δ : ℝ) : Set Z :=
  {z | ENNReal.ofReal (2 * δ) ≤ Metric.infEDist z Uᶜ}

theorem isClosed_buffered (U : Set Z) (δ : ℝ) : IsClosed (buffered U δ) :=
  isClosed_le continuous_const Metric.continuous_infEDist

theorem mem_chart_of_buffer {U : Set Z} {δ : ℝ} (hδ : 0 < δ) {x y : Z}
    (hx : x ∈ buffered U δ) (hxy : dist y x ≤ δ) : y ∈ U := by
  by_contra hy
  have hle : ENNReal.ofReal (2*δ) ≤ ENNReal.ofReal δ := by
    have hd := Metric.infEDist_le_edist_of_mem (x := x) (show y ∈ Uᶜ from hy)
    rw [edist_comm x y, edist_dist] at hd
    exact hx.trans (hd.trans (ENNReal.ofReal_le_ofReal hxy))
  have hlt : ENNReal.ofReal δ < ENNReal.ofReal (2 * δ) :=
    (ENNReal.ofReal_lt_ofReal_iff (show 0 < 2 * δ by positivity)).mpr (by linarith)
  exact hlt.not_ge hle

end MetricGeometry


/-! ## The chart chain for the actual stationary filtration -/

section PinnedChain

local instance stateMetric (n : ℕ) : PseudoMetricSpace (Conf × (Fin n → ℂ)) :=
  TopologicalSpace.pseudoMetrizableSpacePseudoMetric _

private theorem history_rightContinuous : history.IsRightContinuous := by
  let v : ProbabilityMeasure Conf := ⟨mu, inferInstance⟩
  exact (GinConfFiltration.conf_fixed_laws v).1

def chartTimes {n : ℕ} (a : Fin n ↪ ℕ) (δ : ℝ) (T : ℝ≥0) :
    ℕ → ConfigPath → WithTop ℝ≥0 := moveChain (state a) δ T

theorem chartTimes_stopping {n : ℕ} (a : Fin n ↪ ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (T : ℝ≥0) (k : ℕ) :
    IsStoppingTime history (chartTimes a δ T k) := by
  let _ : history.IsRightContinuous := history_rightContinuous
  exact isStoppingTime_moveChain (progressive_state a) (continuous_state a) hδ T k

theorem chartTimes_reaches_horizon {n : ℕ} (a : Fin n ↪ ℕ) {δ : ℝ} (hδ : 0 < δ)
    (T : ℝ≥0) (w : ConfigPath) :
    ∃ k, chartTimes a δ T k w = ↑T :=
  moveChain_reaches_horizon hδ T w (continuous_state a w)

/-- Code zero is unused when some chart in the finite list has sufficient margin.
Positive codes are one plus the index in the fixed list. -/
def chartChoice {n : ℕ} (a : Fin n ↪ ℕ) (list : ℕ → Chart n) (N : ℕ)
    (δ : ℝ) (T : ℝ≥0) (k : ℕ) : ConfigPath → ℕ :=
  firstIndex (fun j => valueAtStop (state a) (chartTimes a δ T k) 0 ⁻¹'
    (if j < N then buffered (domain (list j)) δ else ∅))

theorem chartChoice_measurable {n : ℕ} (a : Fin n ↪ ℕ) (list : ℕ → Chart n) (N : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (T : ℝ≥0) (k : ℕ) :
    Measurable[(chartTimes_stopping a hδ T k).measurableSpace, _] (chartChoice a list N δ T k) :=
  stopped_chart_selection a (chartTimes_stopping a hδ T k)
    (moveChain_le_horizon (state a) δ T k) _ (fun j => by
      split_ifs
      · exact (isClosed_buffered (domain (list j)) δ).measurableSet
      · exact MeasurableSet.empty)

theorem chartChoice_stays {n : ℕ} (a : Fin n ↪ ℕ) (list : ℕ → Chart n) (N : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) (k j : ℕ) {w : ConfigPath}
    (hj : chartChoice a list N δ T k w = j+1) {r : ℝ≥0}
    (hlo : (chartTimes a δ T k w).untopD 0 ≤ r)
    (hhi : (r : WithTop ℝ≥0) ≤ chartTimes a δ T (k+1) w) :
    j < N ∧ state a r w ∈ domain (list j) := by
  classical
  let U (j : ℕ) := valueAtStop (state a) (chartTimes a δ T k) 0 ⁻¹'
    (if j < N then buffered (domain (list j)) δ else ∅)
  have hU : w ∈ U j := by
    change firstIndex U w = j+1 at hj
    unfold firstIndex at hj
    split_ifs at hj with he
    exact (Nat.add_right_cancel hj) ▸ Nat.find_spec he
  change valueAtStop (state a) (chartTimes a δ T k) 0 w ∈
    (if j < N then buffered (domain (list j)) δ else ∅) at hU
  split_ifs at hU with hJ
  · exact ⟨hJ,mem_chart_of_buffer hδ hU
      (dist_le_through_moveStop hδ.le (continuous_state a w) hlo hhi)⟩
  · exact (notMem_empty _ hU).elim

def stageRadius (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem stageRadius_pos (k : ℕ) : 0 < stageRadius k := by unfold stageRadius; positivity

private theorem stageRadius_antitone : Antitone stageRadius := by
  intro i j h
  unfold stageRadius
  gcongr

private theorem eventually_buffered {n : ℕ} (c : Chart n)
    {z : Conf × (Fin n → ℂ)} (hz : z ∈ domain c) :
    ∃ k : ℕ, ENNReal.ofReal (2 * stageRadius k) < Metric.infEDist z (domain c)ᶜ := by
  have hn : z ∉ closure (domain c)ᶜ := by
    rwa [(isOpen_domain c).isClosed_compl.closure_eq, mem_compl_iff, not_not]
  obtain ⟨ε,hε,he⟩ := Metric.exists_real_pos_lt_infEDist_of_notMem_closure hn
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨k, ?_⟩
  apply (ENNReal.ofReal_le_ofReal ?_).trans_lt he
  change 2 * (1 / ((k : ℝ) + 1)) ≤ ε
  linarith

theorem exists_uniform_buffer_cover {n : ℕ} (a : Fin n ↪ ℕ) {w : ConfigPath}
    (hw : w ∈ AtomBranches.WNE) (T : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ A : Finset (Chart n),
      ∀ t ≤ T, ∃ c ∈ A, state a t w ∈ buffered (domain c) δ := by
  classical
  let U (p : Chart n × ℕ) : Set (Conf × (Fin n → ℂ)) :=
    {z | ENNReal.ofReal (2 * stageRadius p.2) < Metric.infEDist z (domain p.1)ᶜ}
  have hI : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
  have hK := hI.image (continuous_state a w)
  have hcover : (fun t => state a t w) '' Iic T ⊆ ⋃ p, U p := by
    rintro _ ⟨t,_,rfl⟩
    obtain ⟨c,hc⟩ := chart_cover_trace a hw t
    obtain ⟨k,hk⟩ := eventually_buffered c hc
    exact mem_iUnion.mpr ⟨(c,k),hk⟩
  obtain ⟨K,hKcov⟩ := hK.elim_finite_subcover U
    (fun _ => isOpen_lt continuous_const Metric.continuous_infEDist) hcover
  let k := K.sup Prod.snd
  refine ⟨stageRadius k,stageRadius_pos k,K.image Prod.fst,fun t ht => ?_⟩
  have ht' := hKcov ⟨t,ht,rfl⟩
  obtain ⟨p, hp⟩ := mem_iUnion.mp ht'
  obtain ⟨hpK,hm⟩ := mem_iUnion.mp hp
  have hpk : p.2 ≤ k := Finset.le_sup (f := Prod.snd) hpK
  refine ⟨p.1,Finset.mem_image.mpr ⟨p,hpK,rfl⟩,?_⟩
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (stageRadius_antitone hpk)
    (by norm_num))).trans (show _ < _ from hm).le

theorem chart_countable (n : ℕ) : Countable (Chart n) := inferInstance

private theorem chart_nonempty (n : ℕ) : Nonempty (Chart n) := by
  obtain ⟨w,hw⟩ := NonCollision.ae_WNE.exists
  let a : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  obtain ⟨c,_⟩ := chart_cover_trace a hw 0
  exact ⟨c⟩

private abbrev chartEncoding (n : ℕ) : Encodable (Chart n) := Encodable.ofCountable _

def chartList (n : ℕ) (k : ℕ) : Chart n :=
  let _ : Encodable (Chart n) := chartEncoding n
  (Encodable.decode (α := Chart n) k).getD (Classical.choice (chart_nonempty n))

theorem chartList_surjective (n : ℕ) : Surjective (chartList n) := by
  let _ : Encodable (Chart n) := chartEncoding n
  intro c
  exact ⟨Encodable.encode c, by simp [chartList]⟩

/-- The deterministic finite chart lists eventually cover each compact
label trace with the buffers of their own stage. -/
theorem chartList_eventually_covers_trace {n : ℕ} (a : Fin n ↪ ℕ) {w : ConfigPath}
    (hw : w ∈ AtomBranches.WNE) (T : ℝ≥0) :
    ∀ᶠ N : ℕ in atTop, ∀ t ≤ T, ∃ j < N,
      state a t w ∈ buffered (domain (chartList n j)) (stageRadius N) := by
  classical
  obtain ⟨δ,hδ,A,hA⟩ := exists_uniform_buffer_cover a hw T
  choose index hindex using chartList_surjective n
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  let N₀ := max m (A.sup index + 1)
  filter_upwards [eventually_ge_atTop N₀] with N hN t ht
  obtain ⟨c,hc,hres⟩ := hA t ht
  have hle : m ≤ N := (le_max_left _ _).trans hN
  have hlt : index c < N :=
    (Nat.lt_succ_of_le (Finset.le_sup hc)).trans_le ((le_max_right _ _).trans hN)
  refine ⟨index c,hlt,?_⟩
  rw [hindex]
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (((stageRadius_antitone hle).trans hm.le)) (by norm_num))).trans hres

private def failureStop {n : ℕ} (a : Fin n ↪ ℕ) (N : ℕ) (T : ℝ≥0) (k : ℕ)
    (w : ConfigPath) : WithTop ℝ≥0 :=
  if chartChoice a (chartList n) N (stageRadius N) T k w = 0
  then chartTimes a (stageRadius N) T k w else ↑T

private theorem failureStop_stopping {n : ℕ} (a : Fin n ↪ ℕ) (N : ℕ) (T : ℝ≥0)
    (k : ℕ) : IsStoppingTime history (failureStop a N T k) := by
  let R := stageRadius N
  let C : Set ConfigPath := {w | chartChoice a (chartList n) N R T k w = 0}
  have hσ := chartTimes_stopping a (stageRadius_pos N).le T k
  have hC : MeasurableSet[hσ.measurableSpace] C :=
    chartChoice_measurable a (chartList n) N (stageRadius_pos N).le T k (measurableSet_singleton _)
  intro t
  by_cases ht : T ≤ t
  · have he : {w | failureStop a N T k w ≤ ↑t} = univ := by
      apply eq_univ_of_forall
      intro w
      change failureStop a N T k w ≤ _
      unfold failureStop
      split_ifs
      · exact (moveChain_le_horizon (state a) R T k w).trans (WithTop.coe_le_coe.mpr ht)
      · exact WithTop.coe_le_coe.mpr ht
    rw [he]
    exact @MeasurableSet.univ _ (history t)
  · have he : {w | failureStop a N T k w ≤ ↑t} =
        C ∩ {w | chartTimes a R T k w ≤ ↑t} := by
      ext w
      by_cases h : w ∈ C
      · have hz : chartChoice a (chartList n) N R T k w = 0 := h
        simp only [failureStop, show stageRadius N = R from rfl, ite_eq_left hz,
          mem_ofPred_eq, mem_inter_iff, h, true_and]
      · have hz : chartChoice a (chartList n) N R T k w ≠ 0 := h
        simp only [failureStop, show stageRadius N = R from rfl, ite_eq_right hz,
          mem_ofPred_eq, WithTop.coe_le_coe, ht, mem_inter_iff, h, false_and]
    rw [he]
    exact (hσ.measurableSet C).mp hC |>.2 t

/-- Localize at the first displacement restart at which the finite list has
no buffered chart. The horizon is used when the list never fails. -/
def firstChartFailure {n : ℕ} (a : Fin n ↪ ℕ) (N : ℕ) (T : ℝ≥0) (w : ConfigPath) :
    WithTop ℝ≥0 := ⨅ k, failureStop a N T k w

theorem firstChartFailure_stopping {n : ℕ} (a : Fin n ↪ ℕ) (N : ℕ) (T : ℝ≥0) :
    IsStoppingTime history (firstChartFailure a N T) := by
  let _ : history.IsRightContinuous := history_rightContinuous
  exact IsStoppingTime.iInf (failureStop_stopping a N T)

theorem firstChartFailure_eventually_eq_horizon {n : ℕ} (a : Fin n ↪ ℕ)
    {w : ConfigPath} (hw : w ∈ AtomBranches.WNE) (T : ℝ≥0) :
    ∀ᶠ N : ℕ in atTop, firstChartFailure a N T w = ↑T := by
  filter_upwards [chartList_eventually_covers_trace a hw T] with N hN
  have he (k : ℕ) : failureStop a N T k w = ↑T := by
    let s := (chartTimes a (stageRadius N) T k w).untopD 0
    have hle := moveChain_le_horizon (state a) (stageRadius N) T k w
    obtain ⟨j,hj,hm⟩ := hN s (WithTop.untopD_le hle)
    have hm' : ∃ i : ℕ, w ∈ valueAtStop (state a) (chartTimes a (stageRadius N) T k) 0 ⁻¹'
        (if i < N then buffered (domain (chartList n i)) (stageRadius N) else ∅) := by
      refine ⟨j,?_⟩
      simpa only [mem_preimage, ite_eq_left hj, valueAtStop, add_zero, s] using hm
    simp only [failureStop, chartChoice, firstIndex, dite_eq_left hm', Nat.add_one_ne_zero, ite_false]
  simp only [firstChartFailure, he, iInf, Set.range_const, csInf_singleton]

theorem chartChoice_ne_zero_before_failure {n : ℕ} (a : Fin n ↪ ℕ)
    (N : ℕ) (T : ℝ≥0) (k : ℕ) (w : ConfigPath)
    (h : chartTimes a (stageRadius N) T k w < firstChartFailure a N T w) :
    chartChoice a (chartList n) N (stageRadius N) T k w ≠ 0 := by
  intro hz
  have hle : firstChartFailure a N T w ≤ failureStop a N T k w :=
    ciInf_le (OrderBot.bddBelow _) k
  rw [failureStop, ite_eq_left hz] at hle
  exact h.not_ge hle

theorem clippedChartTimes_stopping {n : ℕ} (a : Fin n ↪ ℕ) (N : ℕ) (T : ℝ≥0) (k : ℕ) :
    IsStoppingTime history (fun w =>
      min (chartTimes a (stageRadius N) T k w) (firstChartFailure a N T w)) :=
  (chartTimes_stopping a (stageRadius_pos N).le T k).min (firstChartFailure_stopping a N T)

/-- The stopped Dynkin identity tested by any event in the earlier stopped history. -/
theorem chartProbe_stopped_increment {n : ℕ} (c : Chart n) (θ : Fin n → ℂ) (imag : Bool)
    (T : ℝ≥0) {σ τ : ConfigPath → WithTop ℝ≥0}
    (hσ : IsStoppingTime history σ) (hτ : IsStoppingTime history τ)
    (hστ : σ ≤ τ) (hτT : ∀ w, τ w ≤ ↑T)
    {A : Set ConfigPath} (hA : MeasurableSet[hσ.measurableSpace] A) :
    letI : MeasurableSpace ConfigPath := ambient equilibrium
    let z := GeneratorMartingale.dynkin ev (chartProbe c θ imag).eval
      (occurrenceGenerator (chartProbe c θ imag).eval)
    ∫ w in A, (stoppedValue z τ w - stoppedValue z σ w) ∂completedEquilibrium = 0 := by
  let _ : MeasurableSpace ConfigPath := ambient equilibrium
  let z := GeneratorMartingale.dynkin ev (chartProbe c θ imag).eval
    (occurrenceGenerator (chartProbe c θ imag).eval)
  obtain ⟨hσi,hτi,hce⟩ := chartProbe_optional_sampling c θ imag T hσ hτ hστ hτT
  have hle : hσ.measurableSpace ≤ ambient equilibrium :=
    hσ.measurableSpace_le
  let _ : IsFiniteMeasure completedEquilibrium := ⟨by
    change equilibrium univ < ⊤
    exact measure_lt_top equilibrium univ⟩
  let _ : IsFiniteMeasure (completedEquilibrium.trim hle) := isFiniteMeasure_trim hle
  have heq : (∫ w in A, stoppedValue z σ w ∂completedEquilibrium) =
      ∫ w in A, stoppedValue z τ w ∂completedEquilibrium := by
    calc
      _ = ∫ w in A, (completedEquilibrium[stoppedValue z τ | hσ.measurableSpace]) w
          ∂completedEquilibrium := integral_congr_ae (ae_restrict_of_ae hce)
      _ = _ := setIntegral_condExp hle hτi hA
  change (∫ w in A, (stoppedValue z τ w - stoppedValue z σ w) ∂completedEquilibrium) = 0
  have h₁ : Integrable (stoppedValue z τ) completedEquilibrium := hτi
  have h₂ : Integrable (stoppedValue z σ) completedEquilibrium := hσi
  rw [integral_sub h₁.integrableOn h₂.integrableOn, heq, sub_self]


/-- Sum the optional-sampling identities for the first finitely many
selected chart intervals. Each integral uses the event selecting that chart
at the beginning of the interval. -/
theorem finite_chart_chain_zero_test {n : ℕ} (a : Fin n ↪ ℕ) (list : ℕ → Chart n)
    (θ : Fin n → ℂ) (imag : Bool) (N K : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (T : ℝ≥0)
    {A : Set ConfigPath} (hA : MeasurableSet[history 0] A) :
    letI : MeasurableSpace ConfigPath := ambient equilibrium
    (∑ k ∈ Finset.range K, ∑ j ∈ Finset.range N,
      let z := GeneratorMartingale.dynkin ev (chartProbe (list j) θ imag).eval
        (occurrenceGenerator (chartProbe (list j) θ imag).eval)
      ∫ w in A ∩ {w | chartChoice a list N δ T k w = j+1},
        (stoppedValue z (chartTimes a δ T (k+1)) w -
          stoppedValue z (chartTimes a δ T k) w) ∂completedEquilibrium) = 0 := by
  let _ : MeasurableSpace ConfigPath := ambient equilibrium
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro j _
  let hσ := chartTimes_stopping a hδ T k
  let hτ := chartTimes_stopping a hδ T (k+1)
  have hc : MeasurableSet[hσ.measurableSpace] {w | chartChoice a list N δ T k w = j+1} :=
    chartChoice_measurable a list N hδ T k (measurableSet_singleton _)
  have hp : (fun _ : ConfigPath => (0 : WithTop ℝ≥0)) ≤ chartTimes a δ T k :=
    fun _ => bot_le
  have hm₀ : MeasurableSet[(isStoppingTime_const history (0 : ℝ≥0)).measurableSpace] A :=
    (IsStoppingTime.measurableSpace_const history (0 : ℝ≥0)).symm ▸ hA
  have hm : MeasurableSet[hσ.measurableSpace] A :=
    (isStoppingTime_const history 0).measurableSpace_mono hσ hp _ hm₀
  exact chartProbe_stopped_increment (list j) θ imag T hσ hτ
    (monotone_moveChain (state a) δ T (by omega : k ≤ k+1))
    (moveChain_le_horizon (state a) δ T (k+1)) (hm.inter hc)


end PinnedChain

def trigValue {n : ℕ} (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (imag : Bool)
    (t : ℝ≥0) (w : ConfigPath) : ℝ :=
  trig imag (phase θ (fun j => labelX (a j) t w))

def trigRate {n : ℕ} (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (imag : Bool)
    (t : ℝ≥0) (w : ConfigPath) : ℝ :=
  let p := phase θ (fun j => labelX (a j) t w)
  dTrig imag p * (∑ j, inner ℝ (θ j) (Force2.b (labelY (a j) t w))) -
    (1/2 : ℝ) * trig imag p * varianceRate θ

theorem chart_value_rate_trace {n : ℕ} (a : Fin n ↪ ℕ) (c : Chart n) (θ : Fin n → ℂ)
    (imag : Bool) {w : ConfigPath} (hw : w ∈ AtomBranches.WNE) (t : ℝ≥0)
    (h : state a t w ∈ domain c) :
    (chartProbe c θ imag).eval (w t) = trigValue a θ imag t w ∧
      occurrenceGenerator (chartProbe c θ imag).eval (w t) = trigRate a θ imag t w := by
  have hocc (j : Fin n) := (label_simple_occ hw (a j) t).ge
  exact ⟨chartProbe_eq_trig c θ imag h hocc, occurrenceGenerator_chart c θ imag h (hw.1 t).1
    ((label_injective hw t).comp a.injective) hocc⟩

open private ae_integrable_drift_horizon measurable_time_eval eval_progressive
  from Ginibre.Dirichlet.GeneratorMartingale in
private theorem ae_probe_time_integrable {m : ℕ} (p : ProbeFamily m) (T : ℝ≥0) :
    letI : MeasurableSpace ConfigPath := ambient equilibrium
    ∀ᵐ w ∂completedEquilibrium, IntegrableOn
      (fun r : ℝ => occurrenceGenerator p.eval (w r.toNNReal)) (Icc 0 (T : ℝ)) := by
  let _ : MeasurableSpace ConfigPath := ambient equilibrium
  let _ : IsFiniteMeasure completedEquilibrium := ⟨by
    change equilibrium univ < ⊤
    exact measure_lt_top equilibrium univ⟩
  have hm := measurable_time_eval (eval_progressive (m := mu) (P := P))
  obtain ⟨k,hk⟩ := exists_nat_ge (T : ℝ)
  filter_upwards [ae_integrable_drift_horizon hm
    (GeneratorMartingale.measurePreserving_eval stationary)
    (measurable_occurrenceGenerator p.eval_mem_Csector)
    (p.occurrenceGenerator_memLp.integrable (by norm_num))] with w hw
  have hi := (hw k).mono_set (Ioc_subset_Ioc_right hk)
  exact (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hi

private theorem untopA_eq_untopD {x : WithTop ℝ≥0} (hx : x ≠ ⊤) :
    x.untopA = x.untopD 0 := by
  lift x to ℝ≥0 using hx
  rfl

/-- The stopped increment on a single verified chart interval rewritten with
the physical label phase and the exact real component of the symbol. -/
theorem physical_chart_stopped_increment {n : ℕ} (a : Fin n ↪ ℕ) (c : Chart n)
    (θ : Fin n → ℂ) (imag : Bool) (T : ℝ≥0) {σ τ : ConfigPath → WithTop ℝ≥0}
    (hσ : IsStoppingTime history σ) (hτ : IsStoppingTime history τ)
    (hστ : σ ≤ τ) (hτT : ∀ w, τ w ≤ ↑T)
    {A : Set ConfigPath} (hA : MeasurableSet[hσ.measurableSpace] A)
    (hchart : letI : MeasurableSpace ConfigPath := ambient equilibrium
      ∀ᵐ w ∂completedEquilibrium.restrict A, w ∈ AtomBranches.WNE ∧
        ∀ r : ℝ≥0, (σ w).untopD 0 ≤ r → r ≤ (τ w).untopD 0 → state a r w ∈ domain c) :
    letI : MeasurableSpace ConfigPath := ambient equilibrium
    (∫ w in A, (trigValue a θ imag ((τ w).untopD 0) w - trigValue a θ imag ((σ w).untopD 0) w -
      ∫ r in (((σ w).untopD 0 : ℝ≥0) : ℝ)..(((τ w).untopD 0 : ℝ≥0) : ℝ),
        trigRate a θ imag r.toNNReal w) ∂completedEquilibrium) = 0 := by
  let _ : MeasurableSpace ConfigPath := ambient equilibrium
  let p := chartProbe c θ imag
  let z := GeneratorMartingale.dynkin ev p.eval (occurrenceGenerator p.eval)
  have hbase := chartProbe_stopped_increment c θ imag T hσ hτ hστ hτT hA
  rw [← hbase]
  apply integral_congr_ae
  filter_upwards [hchart, ae_restrict_of_ae (ae_probe_time_integrable p T)] with w hw hi
  let s := (σ w).untopD 0
  let t := (τ w).untopD 0
  have hτfinite : τ w ≠ ⊤ := ((hτT w).trans_lt (WithTop.coe_lt_top _)).ne
  have hσfinite : σ w ≠ ⊤ := ((hστ w).trans_lt ((hτT w).trans_lt (WithTop.coe_lt_top _))).ne
  have hs : (↑s : WithTop ℝ≥0) = σ w := coe_stop_time _ hσfinite
  have ht : (↑t : WithTop ℝ≥0) = τ w := coe_stop_time _ hτfinite
  have hst : s ≤ t := WithTop.coe_le_coe.mp (hs.symm ▸ ht.symm ▸ hστ w)
  have htT : (t : ℝ) ≤ T := WithTop.untopD_le (hτT w)
  have hsval := (chart_value_rate_trace a c θ imag hw.1 s (hw.2 s le_rfl hst)).1
  have htval := (chart_value_rate_trace a c θ imag hw.1 t (hw.2 t hst le_rfl)).1
  let b (r : ℝ) := occurrenceGenerator p.eval (w r.toNNReal)
  have hi₁ : IntervalIntegrable b volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le s.coe_nonneg).mpr
      (hi.mono_set (Icc_subset_Icc_right ((show (s : ℝ) ≤ t from hst).trans htT)))
  have hi₂ : IntervalIntegrable b volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (show (s : ℝ) ≤ t from hst)).mpr
      (hi.mono_set (Icc_subset_Icc s.coe_nonneg htT))
  have he : (∫ r in (s : ℝ)..(t : ℝ), trigRate a θ imag r.toNNReal w) =
      ∫ r in (s : ℝ)..(t : ℝ), b r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (show (s : ℝ) ≤ t from hst)] at hr
    have hr' : 0 ≤ r := s.coe_nonneg.trans hr.1
    have hr₁ : s ≤ r.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr']
      exact hr.1
    have hr₂ : r.toNNReal ≤ t := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr']
      exact hr.2
    exact (chart_value_rate_trace a c θ imag hw.1 _ (hw.2 _ hr₁ hr₂)).2.symm
  change trigValue a θ imag t w - trigValue a θ imag s w -
      (∫ r in (s : ℝ)..(t : ℝ), trigRate a θ imag r.toNNReal w) =
    stoppedValue z τ w - stoppedValue z σ w
  rw [he, stoppedValue, stoppedValue, untopA_eq_untopD hσfinite, untopA_eq_untopD hτfinite]
  change _ = (p.eval (w t) - p.eval (w 0) - ∫ r in (0 : ℝ)..(t : ℝ), b r) -
    (p.eval (w s) - p.eval (w 0) - ∫ r in (0 : ℝ)..(s : ℝ), b r)
  rw [hsval, htval, ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  ring


section PinnedPhysical

attribute [local instance] stateMetric

/-- The exact physical phase increment for one step of the measurable
chain, restricted to a positive chart code and an earlier stopped event. -/
theorem selected_physical_chart_increment {n : ℕ} (a : Fin n ↪ ℕ) (list : ℕ → Chart n)
    (θ : Fin n → ℂ) (imag : Bool) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0)
    (k j : ℕ) {A : Set ConfigPath}
    (hA : MeasurableSet[(chartTimes_stopping a hδ.le T k).measurableSpace] A) :
    letI : MeasurableSpace ConfigPath := ambient equilibrium
    let s (w : ConfigPath) := (chartTimes a δ T k w).untopD 0
    let t (w : ConfigPath) := (chartTimes a δ T (k+1) w).untopD 0
    ∫ w in A ∩ {w | chartChoice a list N δ T k w = j+1},
      (trigValue a θ imag (t w) w - trigValue a θ imag (s w) w -
        ∫ r in ((s w : ℝ≥0) : ℝ)..((t w : ℝ≥0) : ℝ), trigRate a θ imag r.toNNReal w)
        ∂completedEquilibrium = 0 := by
  let _ : MeasurableSpace ConfigPath := ambient equilibrium
  let σ := chartTimes a δ T k
  let τ := chartTimes a δ T (k+1)
  let hσ := chartTimes_stopping a hδ.le T k
  let hτ := chartTimes_stopping a hδ.le T (k+1)
  have hτT : ∀ w, τ w ≤ ↑T := moveChain_le_horizon (state a) δ T (k+1)
  have hchoice : MeasurableSet[hσ.measurableSpace] {w | chartChoice a list N δ T k w = j+1} :=
    chartChoice_measurable a list N hδ.le T k (measurableSet_singleton _)
  have hC := hA.inter hchoice
  have hφ := physical_chart_stopped_increment a (list j) θ imag T hσ hτ
    (monotone_moveChain (state a) δ T (by omega : k ≤ k+1)) hτT hC
  apply hφ
  have hwne : ∀ᵐ w ∂completedEquilibrium, w ∈ AtomBranches.WNE :=
    NonCollision.ae_WNE
  filter_upwards [ae_restrict_of_ae hwne, ae_restrict_mem (hσ.measurableSpace_le _ hC)]
    with w hw hmem
  refine ⟨hw,fun r hlo hhi => ?_⟩
  have he : (↑((τ w).untopD 0) : WithTop ℝ≥0) = τ w :=
    coe_stop_time _ ((hτT w).trans_lt (WithTop.coe_lt_top _)).ne
  have hhi' : (↑r : WithTop ℝ≥0) ≤ τ w := (WithTop.coe_le_coe.mpr hhi).trans_eq he
  exact (chartChoice_stays a list N hδ T k j hmem.2 hlo hhi').2

end PinnedPhysical

/-! ## The compensated exponential on the completed configuration history -/

def labelDriver (i : ℕ) (t : ℝ≥0) (w : ConfigPath) : ℂ :=
  labelX i t w - labelX i 0 w - LabelOccupation.forceTime i t w

def compensatedExp {n : ℕ} (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (t : ℝ≥0) (w : ConfigPath) : ℂ :=
  Complex.exp (Complex.I * ↑(phase θ (fun j => labelDriver (a j) t w)) +
    ↑((t : ℝ) * varianceRate θ / 2))

theorem norm_compensatedExp {n : ℕ} (a : Fin n ↪ ℕ) (θ : Fin n → ℂ)
    (t : ℝ≥0) (w : ConfigPath) :
    ‖compensatedExp a θ t w‖ = Real.exp ((t : ℝ) * varianceRate θ / 2) := by
  rw [compensatedExp, Complex.norm_exp]
  simp [Complex.mul_re]

theorem compensatedExp_adapted {n : ℕ} (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) :
    letI : MeasurableSpace ConfigPath := ambient equilibrium
    Adapted history (compensatedExp a θ) := by
  intro t
  let _ : MeasurableSpace ConfigPath := history t
  have hd (i : ℕ) : Measurable (labelDriver i t) := by
    have h0 := (LabelOccupation.label_past_equilibrium i 0).1
    exact (((LabelOccupation.label_past_equilibrium i t).1).sub
      (h0.mono (history.mono (zero_le : 0 ≤ t)) le_rfl)).sub
      (LabelOccupation.forceTime_past_equilibrium i t)
  have hc : Continuous (phase θ) := continuous_finsetSum _ fun j _ =>
    continuous_const.inner (continuous_apply j)
  have hp : Measurable (fun w => phase θ (fun j => labelDriver (a j) t w)) :=
    hc.measurable.comp (measurable_pi_iff.mpr fun j => hd (a j))
  exact Complex.continuous_exp.measurable.comp
    (((Complex.continuous_ofReal.measurable.comp hp).const_mul Complex.I).add_const _)

theorem compensatedExp_integrable {n : ℕ} (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (t : ℝ≥0) :
    letI : MeasurableSpace ConfigPath := ambient equilibrium
    Integrable (compensatedExp a θ t) completedEquilibrium := by
  let _ : MeasurableSpace ConfigPath := ambient equilibrium
  let _ : IsFiniteMeasure completedEquilibrium := ⟨by
    change equilibrium univ < ⊤
    exact measure_lt_top equilibrium univ⟩
  have hm : Measurable (compensatedExp a θ t) :=
    (compensatedExp_adapted a θ t).mono (history.le t) le_rfl
  have h := MemLp.of_bound (μ := completedEquilibrium) (p := (2 : ℝ≥0∞))
    hm.aestronglyMeasurable (Real.exp ((t : ℝ) * varianceRate θ / 2))
      (Eventually.of_forall fun w => (norm_compensatedExp a θ t w).le)
  exact h.integrable (by norm_num)

end Ginibre.Dyn.LabelChartMartingale
