import Ginibre.Dyn.LabelChartMartingale
import Ginibre.Dirichlet.CharacteristicBrownian

/-! The joint phase equation on the completed stationary configuration history. -/
noncomputable section

namespace Ginibre.Dyn.LabelChartMartingaleGlobal

open Filter Function Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal RealInnerProductSpace
open Ginibre.ConfSpace Ginibre.Dirichlet
open FiltrationTransportGeneric (ambient)
open DiffusionUniqueness (ev)
open LabelOccupation (ConfigPath equilibrium labelX labelY forceTime)
open LabelChartMartingale
open ProbeGenerator (occurrenceGenerator measurable_occurrenceGenerator)

local instance : MeasurableSpace ConfigPath := ambient equilibrium

local instance : IsFiniteMeasure completedEquilibrium := ⟨by
  change equilibrium univ < ⊤
  exact measure_lt_top equilibrium univ⟩

variable {n : ℕ}

local instance stateMetric (m : ℕ) : PseudoMetricSpace (Conf × (Fin m → ℂ)) :=
  TopologicalSpace.pseudoMetrizableSpacePseudoMetric _


/-- Stop at the first stage failure, with a fixed deterministic horizon. -/
def stageStop (a : Fin n ↪ ℕ) (N : ℕ) (T : ℝ≥0) (w : ConfigPath) : ℝ≥0 :=
  (firstChartFailure a N T w).untopD 0

open private failureStop stageRadius_pos from Ginibre.Dyn.LabelChartMartingale

private theorem failure_le (a : Fin n ↪ ℕ) (N : ℕ) (T : ℝ≥0) (w : ConfigPath) :
    firstChartFailure a N T w ≤ ↑T := by
  unfold firstChartFailure
  refine (ciInf_le (OrderBot.bddBelow _) 0).trans ?_
  unfold failureStop
  split_ifs
  · exact moveChain_le_horizon _ _ _ _ _
  · exact le_rfl

private theorem stageStop_coe (a : Fin n ↪ ℕ) (N : ℕ) (T : ℝ≥0) (w : ConfigPath) :
    (↑(stageStop a N T w) : WithTop ℝ≥0) = firstChartFailure a N T w := by
  have h := failure_le a N T w
  unfold stageStop
  generalize firstChartFailure a N T w = x at h ⊢
  have hn : x ≠ ⊤ := (h.trans_lt (WithTop.coe_lt_top _)).ne
  lift x to ℝ≥0 using hn
  rfl

theorem stageStop_le (a : Fin n ↪ ℕ) (N : ℕ) (T : ℝ≥0) (w : ConfigPath) :
    stageStop a N T w ≤ T :=
  WithTop.untopD_le (failure_le a N T w)

theorem stageStop_eventually (a : Fin n ↪ ℕ) {w : ConfigPath}
    (hw : w ∈ AtomBranches.WNE) (T : ℝ≥0) :
    ∀ᶠ N : ℕ in atTop, stageStop a N T w = T := by
  filter_upwards [firstChartFailure_eventually_eq_horizon a hw T] with N hN
  simp only [stageStop, hN, WithTop.untopD_coe]

private abbrev rawStop (a : Fin n ↪ ℕ) (N : ℕ) (T : ℝ≥0) :=
  chartTimes a (stageRadius N) T

private theorem raw_bound (a : Fin n ↪ ℕ) (N : ℕ) (T : ℝ≥0) (k : ℕ) (w : ConfigPath) :
    rawStop a N T k w ≤ ↑T :=
  moveChain_le_horizon (state a) (stageRadius N) T k w

private theorem raw_mono (a : Fin n ↪ ℕ) (N : ℕ) (T : ℝ≥0) :
    Monotone (rawStop a N T) :=
  monotone_moveChain (state a) (stageRadius N) T

private theorem raw_stopping (a : Fin n ↪ ℕ) (N : ℕ) (T : ℝ≥0) (k : ℕ) :
    IsStoppingTime history (rawStop a N T k) :=
  chartTimes_stopping a (stageRadius_pos N).le T k

private abbrev choice (a : Fin n ↪ ℕ) (N : ℕ) (T : ℝ≥0) :=
  chartChoice a (chartList n) N (stageRadius N) T

private theorem chart_before_stage (a : Fin n ↪ ℕ) (N : ℕ) (T : ℝ≥0)
    (w : ConfigPath) {r : ℝ≥0} (hr : r < stageStop a N T w) :
    ∃ j < N, state a r w ∈ domain (chartList n j) := by
  have hrT : (↑r : WithTop ℝ≥0) < ↑T :=
    WithTop.coe_lt_coe.mpr (hr.trans_le (stageStop_le a N T w))
  have hr' : (↑r : WithTop ℝ≥0) < firstChartFailure a N T w := by
    rw [← stageStop_coe]
    exact WithTop.coe_lt_coe.mpr hr
  have hex : ∃ k, (↑r : WithTop ℝ≥0) < rawStop a N T k w := by
    obtain ⟨k,hk⟩ := chartTimes_reaches_horizon a (stageRadius_pos N) T w
    exact ⟨k, by change _ < chartTimes a (stageRadius N) T k w; rw [hk]; exact hrT⟩
  let m := Nat.find hex
  have hm : (↑r : WithTop ℝ≥0) < rawStop a N T m w := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro he
    rw [he] at hm
    have hup : (↑r : WithTop ℝ≥0) < 0 := hm
    exact (not_lt_of_ge bot_le) hup
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hlo : rawStop a N T k w ≤ (↑r : WithTop ℝ≥0) :=
    le_of_not_gt (Nat.find_min hex (show k < m by omega))
  have hneq := chartChoice_ne_zero_before_failure a N T k w (hlo.trans_lt hr')
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hneq
  exact ⟨j, chartChoice_stays a (chartList n) N (stageRadius_pos N) T k j hj
    (WithTop.untopD_le hlo) (by simpa only [hk] using hm.le)⟩

/-- Clamp each original restart to the part of the chart interval visible
between a deterministic past time and the chosen future time. -/
def sliceStop (a : Fin n ↪ ℕ) (N : ℕ) (T s t : ℝ≥0) (k : ℕ) (w : ConfigPath) :
    WithTop ℝ≥0 :=
  max (↑s) (min (↑t) (min (firstChartFailure a N T w) (rawStop a N T k w)))

theorem slice_stopping (a : Fin n ↪ ℕ) (N : ℕ) (T s t : ℝ≥0) (k : ℕ) :
    IsStoppingTime history (sliceStop a N T s t k) :=
  (isStoppingTime_const history s).max
    ((isStoppingTime_const history t).min ((firstChartFailure_stopping a N T).min
      (raw_stopping a N T k)))

private theorem slice_bound (a : Fin n ↪ ℕ) (N : ℕ) (T : ℝ≥0) {s t : ℝ≥0}
    (hst : s ≤ t) (k : ℕ) (w : ConfigPath) : sliceStop a N T s t k w ≤ ↑t :=
  max_le (WithTop.coe_le_coe.mpr hst) (min_le_left _ _)

private theorem slice_mono (a : Fin n ↪ ℕ) (N : ℕ) (T s t : ℝ≥0) :
    Monotone (sliceStop a N T s t) :=
  fun _ _ h w => max_le_max_left _ (min_le_min_left _ (min_le_min_left _ (raw_mono a N T h w)))

private theorem slice_progress_bounds (a : Fin n ↪ ℕ) (N : ℕ) (T s t : ℝ≥0) (k : ℕ)
    (w : ConfigPath) (h : sliceStop a N T s t k w < sliceStop a N T s t (k+1) w) :
    rawStop a N T k w ≤ sliceStop a N T s t k w ∧
      sliceStop a N T s t (k+1) w ≤ rawStop a N T (k+1) w ∧
      sliceStop a N T s t (k+1) w ≤ firstChartFailure a N T w := by
  let S := sliceStop a N T s t k w
  let Q := min (↑t : WithTop ℝ≥0) (min (firstChartFailure a N T w) (rawStop a N T (k+1) w))
  have hS : (↑s : WithTop ℝ≥0) ≤ S := le_max_left _ _
  have hQ : S < Q := lt_of_not_ge fun hb =>
    h.not_ge (show max (↑s) Q ≤ S from max_le hS hb)
  have ht : S < ↑t := hQ.trans_le (min_le_left _ _)
  have hf : S < firstChartFailure a N T w :=
    hQ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr : rawStop a N T k w ≤ S := by
    by_contra! hh
    exact (lt_min ht (lt_min hf hh)).not_ge (show _ ≤ S from le_max_right _ _)
  have he : sliceStop a N T s t (k+1) w = Q := max_eq_right (hS.trans hQ.le)
  exact ⟨hr, he ▸ (min_le_right _ _).trans (min_le_right _ _),
    he ▸ (min_le_right _ _).trans (min_le_left _ _)⟩

private theorem finite_coe {x : WithTop ℝ≥0} {t : ℝ≥0} (h : x ≤ ↑t) :
    (↑(x.untopD 0) : WithTop ℝ≥0) = x := by
  have hn : x ≠ ⊤ := (h.trans_lt (WithTop.coe_lt_top _)).ne
  lift x to ℝ≥0 using hn
  rfl

theorem active_slice_chart (a : Fin n ↪ ℕ) (N : ℕ) (T : ℝ≥0) {s t : ℝ≥0}
    (hst : s ≤ t) (k : ℕ) (w : ConfigPath)
    (h : sliceStop a N T s t k w < sliceStop a N T s t (k+1) w) :
    ∃ j < N, choice a N T k w = j+1 ∧
      ∀ r : ℝ≥0, (sliceStop a N T s t k w).untopD 0 ≤ r →
        r ≤ (sliceStop a N T s t (k+1) w).untopD 0 →
        state a r w ∈ domain (chartList n j) := by
  obtain ⟨h₁,h₂,h₃⟩ := slice_progress_bounds a N T s t k w h
  have hne := chartChoice_ne_zero_before_failure a N T k w (h₁.trans_lt (h.trans_le h₃))
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have ha (r : ℝ≥0) (hl : (sliceStop a N T s t k w).untopD 0 ≤ r)
      (hu : r ≤ (sliceStop a N T s t (k+1) w).untopD 0) :
      j < N ∧ state a r w ∈ domain (chartList n j) := by
    apply chartChoice_stays a (chartList n) N (stageRadius_pos N) T k j hj
    · apply le_trans ?_ hl
      exact (WithTop.untopD_le (h₁.trans_eq (finite_coe (slice_bound a N T hst k w)).symm))
    · exact (WithTop.coe_le_coe.mpr hu).trans
        ((finite_coe (slice_bound a N T hst (k+1) w)).le.trans h₂)
  have hab : (sliceStop a N T s t k w).untopD 0 ≤ (sliceStop a N T s t (k+1) w).untopD 0 := by
    apply WithTop.untopD_le
    exact h.le.trans_eq (finite_coe (slice_bound a N T hst (k+1) w)).symm
  exact ⟨j,(ha _ le_rfl hab).1,hj,fun r hl hu => (ha r hl hu).2⟩


private theorem gin_stationary : GeneratorMartingale.Stationary UnmarkedCore.mu GinConfKernel.P :=
  LabelOccupation.equilibrium_eval

private theorem gin_deterministicMarkov :
    GeneratorMartingale.DeterministicMarkov UnmarkedCore.mu GinConfKernel.P := by
  let v : ProbabilityMeasure Conf := ⟨UnmarkedCore.mu, inferInstance⟩
  exact GeneratorMartingale.deterministicMarkov_of_whole (GinConfFiltration.conf_fixed_laws v).2

private theorem gin_probe_pair {m : ℕ} (p : ProbeGenerator.ProbeFamily m) :
    GeneratorMartingale.GeneratorPair GinForm.ginForm (p.eval_memLp.toLp p.eval)
      (p.occurrenceGenerator_memLp.toLp (occurrenceGenerator p.eval)) :=
  ⟨UnmarkedForm.coreEmbed p.core, rfl, p.form_pairing⟩

def forceRate (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (r : ℝ≥0) (w : ConfigPath) : ℝ :=
  ∑ j, inner ℝ (θ j) (Force2.b (labelY (a j) r w))

def coefficient (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (r : ℝ≥0) (w : ConfigPath) : ℂ :=
  Complex.I * ↑(forceRate a θ r w) - ↑(varianceRate θ / 2)

def jointPhase (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (r : ℝ≥0) (w : ConfigPath) : ℂ :=
  phaseExp θ (fun j => labelX (a j) r w)

def stoppedPhase (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (N : ℕ) (T r : ℝ≥0)
    (w : ConfigPath) : ℂ :=
  jointPhase a θ (min r (stageStop a N T w)) w

def stoppedCoefficient (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (N : ℕ) (T r : ℝ≥0)
    (w : ConfigPath) : ℂ :=
  if r < stageStop a N T w then coefficient a θ r w else 0

private theorem phase_parts (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (r : ℝ≥0) (w : ConfigPath) :
    (jointPhase a θ r w).re = trigValue a θ false r w ∧
      (jointPhase a θ r w).im = trigValue a θ true r w := by
  unfold jointPhase phaseExp trigValue trig
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  constructor <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add,
      add_zero, Bool.false_eq_true, ite_false, ite_true]

private theorem product_parts (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (r : ℝ≥0) (w : ConfigPath) :
    (coefficient a θ r w * jointPhase a θ r w).re = trigRate a θ false r w ∧
      (coefficient a θ r w * jointPhase a θ r w).im = trigRate a θ true r w := by
  obtain ⟨hx,hy⟩ := phase_parts a θ r w
  unfold coefficient
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hx, hy,
    trigValue, trigRate, dTrig, trig, Bool.false_eq_true, ite_true, ite_false, forceRate]
  constructor <;> ring

private theorem norm_jointPhase (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (r : ℝ≥0) (w : ConfigPath) :
    ‖jointPhase a θ r w‖ = 1 := by
  unfold jointPhase phaseExp
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

private theorem continuous_jointPhase (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (w : ConfigPath) :
    Continuous (fun r => jointPhase a θ r w) := by
  have hp : Continuous (fun r => phase θ (fun j => labelX (a j) r w)) :=
    continuous_finsetSum _ fun j _ => continuous_const.inner (LabelOccupation.continuous_labelX _ _)
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hp))

private theorem progressive_forceRate (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) :
    IsProgressive history (forceRate a θ) := by
  intro t
  let _ : MeasurableSpace ConfigPath := history t
  apply Finset.measurable_sum
  intro i _
  exact (continuous_const.inner (continuous_id : Continuous (id : ℂ → ℂ))).measurable.comp
    (LabelOccupation.measurable_b.comp
      ((LabelOccupation.progressive_label_of_ae_WNE equilibrium NonCollision.ae_WNE (a i)).2 t))

private theorem progressive_coefficient (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) :
    IsProgressive history (coefficient a θ) := by
  intro t
  exact ((Complex.continuous_ofReal.measurable.comp (progressive_forceRate a θ t)).const_mul
    Complex.I).sub measurable_const

private theorem progressive_phase (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) :
    IsProgressive history (jointPhase a θ) := by
  have had : Adapted history (jointPhase a θ) := by
    intro t
    let _ : MeasurableSpace ConfigPath := history t
    have hf : Measurable (fun w => phase θ (fun j => labelX (a j) t w)) :=
      Finset.measurable_sum _ fun j _ =>
        (continuous_const.inner (continuous_id : Continuous (id : ℂ → ℂ))).measurable.comp
          (LabelOccupation.label_past_equilibrium (a j) t).1
    exact Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hf).const_mul Complex.I)
  exact AugmentedFiltration.progressive_of_adapted_rightContinuous had
    (fun w _ => (continuous_jointPhase a θ w).continuousAt.continuousWithinAt)

private theorem stoppedPhase_adapted (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (N : ℕ) (T : ℝ≥0) :
    StronglyAdapted history (stoppedPhase a θ N T) := by
  intro t
  let σ (w : ConfigPath) := min (firstChartFailure a N T w) (↑t : WithTop ℝ≥0)
  have hs : IsStoppingTime history σ := (firstChartFailure_stopping a N T).min_const t
  have hb (w : ConfigPath) : σ w ≤ ↑t := min_le_right _ _
  have hg := stronglyMeasurable_stoppedValue_of_le
    (progressive_phase a θ).isStronglyProgressive hs hb
  have he : stoppedValue (jointPhase a θ) σ = stoppedPhase a θ N T t := by
    funext w
    simp only [stoppedValue, σ, ← stageStop_coe, ← WithTop.coe_min, stoppedPhase, min_comm]
    rfl
  exact he ▸ hg

private theorem progressive_stoppedCoefficient (a : Fin n ↪ ℕ) (θ : Fin n → ℂ)
    (N : ℕ) (T : ℝ≥0) : IsProgressive history (stoppedCoefficient a θ N T) := by
  intro t
  let _ : MeasurableSpace ConfigPath := history t
  let σ := firstChartFailure a N T
  have hs := firstChartFailure_stopping a N T
  let leStop : Set (Iic t × ConfigPath) := {p | stageStop a N T p.2 ≤ p.1.val}
  have hle : MeasurableSet leStop := by
    have he : leStop = Prod.snd ⁻¹' {w | σ w ≤ ↑t} ∩
        {p : Iic t × ConfigPath | (min (σ p.2) (↑t : WithTop ℝ≥0)).untopD 0 ≤ p.1.val} := by
      ext p
      have he₀ := stageStop_coe a N T p.2
      change stageStop a N T p.2 ≤ p.1.val ↔
        σ p.2 ≤ ↑t ∧ (min (σ p.2) (↑t : WithTop ℝ≥0)).untopD 0 ≤ p.1.val
      by_cases hσ : σ p.2 ≤ ↑t
      · simp only [hσ, min_eq_left hσ, true_and]
        rfl
      · have hn : ¬stageStop a N T p.2 ≤ p.1.val := fun hq =>
          hσ (show firstChartFailure a N T p.2 ≤ ↑t from
            he₀ ▸ WithTop.coe_le_coe.mpr (hq.trans p.1.property))
        exact iff_of_false hn (fun h => hσ h.1)
    rw [he]
    have hm : Measurable (fun w => (min (σ w) (↑t : WithTop ℝ≥0)).untopD 0) :=
      ((hs.min_const t).measurable_of_le (fun _ => min_le_right _ _)).untopD 0
    exact (measurable_snd (hs.measurableSet_le t)).inter
      (measurableSet_le (hm.comp measurable_snd) (measurable_subtype_coe.comp measurable_fst))
  have he : (fun p : Iic t × ConfigPath => stoppedCoefficient a θ N T p.1.val p.2) =
      leStopᶜ.indicator (fun p => coefficient a θ p.1.val p.2) := by
    ext p
    simp [stoppedCoefficient, leStop, Set.indicator, not_le]
  rw [he]
  exact (progressive_coefficient a θ t).indicator hle.compl


/-- On a fixed finite stage, full-space probe generators give an integrable
envelope for the coefficient. Both real components enter the bound. -/
def envelope (θ : Fin n → ℂ) (N : ℕ) (ξ : Conf) : ℝ :=
  ∑ j ∈ Finset.range N,
    (|occurrenceGenerator (chartProbe (chartList n j) θ false).eval ξ| +
      |occurrenceGenerator (chartProbe (chartList n j) θ true).eval ξ|)

private theorem env_nonneg (θ : Fin n → ℂ) (N : ℕ) (ξ : Conf) : 0 ≤ envelope θ N ξ :=
  Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem env_measurable (θ : Fin n → ℂ) (N : ℕ) : Measurable (envelope θ N) := by
  apply Finset.measurable_sum
  intro j _
  exact ((measurable_occurrenceGenerator (chartProbe (chartList n j) θ false).eval_mem_Csector).abs).add
    (measurable_occurrenceGenerator (chartProbe (chartList n j) θ true).eval_mem_Csector).abs

private theorem env_integrable (θ : Fin n → ℂ) (N : ℕ) :
    Integrable (envelope θ N) UnmarkedCore.mu := by
  apply integrable_finsetSum
  intro j _
  exact (((chartProbe (chartList n j) θ false).occurrenceGenerator_memLp.integrable
    (by norm_num)).abs).add
    (((chartProbe (chartList n j) θ true).occurrenceGenerator_memLp.integrable (by norm_num)).abs)

set_option maxHeartbeats 1200000 in
theorem stoppedCoefficient_bound (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (N : ℕ) (T r : ℝ≥0)
    {w : ConfigPath} (hw : w ∈ AtomBranches.WNE) :
    ‖stoppedCoefficient a θ N T r w‖ ≤ envelope θ N (w r) := by
  by_cases hr : r < stageStop a N T w
  · obtain ⟨j,hj,hc⟩ := chart_before_stage a N T w hr
    have hab := chart_value_rate_trace a (chartList n j) θ false hw r hc
    have hai := chart_value_rate_trace a (chartList n j) θ true hw r hc
    have hparts := product_parts a θ r w
    rw [stoppedCoefficient, ite_eq_left hr]
    calc
      _ = ‖coefficient a θ r w * jointPhase a θ r w‖ := by
        rw [norm_mul, norm_jointPhase, mul_one]
      _ ≤ |(coefficient a θ r w * jointPhase a θ r w).re| +
          |(coefficient a θ r w * jointPhase a θ r w).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := by
        unfold envelope
        rw [hparts.1,hparts.2, ← hab.2, ← hai.2]
        exact Finset.single_le_sum (f := fun k =>
          |occurrenceGenerator (chartProbe (chartList n k) θ false).eval (w r)| +
          |occurrenceGenerator (chartProbe (chartList n k) θ true).eval (w r)|)
          (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_range.mpr hj)
  · simpa only [stoppedCoefficient, ite_eq_right hr, norm_zero] using env_nonneg θ N (w r)

open private measurable_time_eval eval_progressive integrable_time_prod
  from Ginibre.Dirichlet.GeneratorMartingale

private theorem env_time_integrable (θ : Fin n → ℂ) (N : ℕ) (l u : ℝ) :
    Integrable (fun p : ℝ × ConfigPath => envelope θ N (p.2 p.1.toNNReal))
      ((volume.restrict (Ioc l u)).prod completedEquilibrium) :=
  integrable_time_prod (measurable_time_eval (eval_progressive (m := UnmarkedCore.mu)
    (P := GinConfKernel.P))) (GeneratorMartingale.measurePreserving_eval gin_stationary)
      (env_measurable θ N) (env_integrable θ N) l u

private theorem stoppedCoeff_time_integrable (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (N : ℕ)
    (T : ℝ≥0) (l u : ℝ) :
    Integrable (fun p : ℝ × ConfigPath => stoppedCoefficient a θ N T p.1.toNNReal p.2)
      ((volume.restrict (Ioc l u)).prod completedEquilibrium) := by
  have hm := (AugmentedFiltration.measurable_uncurry_of_progressive
    (progressive_stoppedCoefficient a θ N T)).comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
  refine (env_time_integrable θ N l u).mono' hm.aestronglyMeasurable ?_
  have hwne : ∀ᵐ w ∂completedEquilibrium, w ∈ AtomBranches.WNE := NonCollision.ae_WNE
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hwne] with p hp
  exact stoppedCoefficient_bound a θ N T p.1.toNNReal hp

private theorem stage_abs_integrable (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (N : ℕ) (T s t : ℝ≥0) :
    Integrable (fun w => ∫ r in (s : ℝ)..(t : ℝ), ‖stoppedCoefficient a θ N T r.toNNReal w‖)
      completedEquilibrium := by
  rcases le_total s t with h | h
  · simpa only [intervalIntegral.integral_of_le (show (s:ℝ) ≤ t from h)] using
      (stoppedCoeff_time_integrable a θ N T s t).norm.integral_prod_right
  · rw [show (fun w => ∫ r in (s:ℝ)..(t:ℝ), ‖stoppedCoefficient a θ N T r.toNNReal w‖) =
        -(fun w => ∫ r in Ioc (t:ℝ) (s:ℝ), ‖stoppedCoefficient a θ N T r.toNNReal w‖) from
      funext fun w => intervalIntegral.integral_of_ge (show (t:ℝ) ≤ s from h)]
    exact (stoppedCoeff_time_integrable a θ N T t s).norm.integral_prod_right.neg

private theorem ae_stage_intervalIntegrable (a : Fin n ↪ ℕ) (θ : Fin n → ℂ)
    (N : ℕ) (T : ℝ≥0) :
    ∀ᵐ w ∂completedEquilibrium, ∀ s t : ℝ≥0,
      IntervalIntegrable (fun r => stoppedCoefficient a θ N T r.toNNReal w) volume s t := by
  have h : ∀ᵐ w ∂completedEquilibrium, ∀ k : ℕ,
      IntegrableOn (fun r : ℝ => stoppedCoefficient a θ N T r.toNNReal w) (Ioc 0 (k : ℝ)) := by
    rw [ae_all_iff]
    exact fun k => (stoppedCoeff_time_integrable a θ N T 0 k).prod_left_ae
  filter_upwards [h] with w hw s t
  obtain ⟨k,hk⟩ := exists_nat_ge (max (s : ℝ) (t : ℝ))
  apply intervalIntegrable_iff.mpr
  exact (hw k).mono_set (Ioc_subset_Ioc (le_min s.2 t.2) hk)

def stoppedProduct (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (N : ℕ) (T r : ℝ≥0)
    (w : ConfigPath) : ℂ :=
  stoppedCoefficient a θ N T r w * stoppedPhase a θ N T r w

private theorem progressive_stoppedProduct (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (N : ℕ) (T : ℝ≥0) :
    IsProgressive history (stoppedProduct a θ N T) := by
  have hp : IsProgressive history (stoppedPhase a θ N T) :=
    AugmentedFiltration.progressive_of_adapted_rightContinuous
      (stoppedPhase_adapted a θ N T).adapted (fun w _ =>
        (((continuous_jointPhase a θ w).comp
          (continuous_id.min (continuous_const (y := stageStop a N T w)))).continuousAt).continuousWithinAt)
  intro t
  exact (progressive_stoppedCoefficient a θ N T t).mul (hp t)

private theorem norm_stoppedProduct (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (N : ℕ) (T r : ℝ≥0)
    (w : ConfigPath) :
    ‖stoppedProduct a θ N T r w‖ = ‖stoppedCoefficient a θ N T r w‖ := by
  rw [stoppedProduct, norm_mul, stoppedPhase, norm_jointPhase, mul_one]

private theorem stoppedProduct_time_integrable (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (N : ℕ)
    (T : ℝ≥0) (l u : ℝ) :
    Integrable (fun p : ℝ × ConfigPath => stoppedProduct a θ N T p.1.toNNReal p.2)
      ((volume.restrict (Ioc l u)).prod completedEquilibrium) := by
  have hm := (AugmentedFiltration.measurable_uncurry_of_progressive
    (progressive_stoppedProduct a θ N T)).comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
  exact (stoppedCoeff_time_integrable a θ N T l u).norm.mono' hm.aestronglyMeasurable
    (.of_forall fun p => (norm_stoppedProduct a θ N T p.1.toNNReal p.2).le)

private theorem ae_stage_product_integrable (a : Fin n ↪ ℕ) (θ : Fin n → ℂ)
    (N : ℕ) (T : ℝ≥0) :
    ∀ᵐ w ∂completedEquilibrium, ∀ s t : ℝ≥0,
      IntervalIntegrable (fun r => stoppedProduct a θ N T r.toNNReal w) volume s t := by
  have h : ∀ᵐ w ∂completedEquilibrium, ∀ k : ℕ,
      IntegrableOn (fun r : ℝ => stoppedProduct a θ N T r.toNNReal w) (Ioc 0 (k : ℝ)) := by
    rw [ae_all_iff]
    exact fun k => (stoppedProduct_time_integrable a θ N T 0 k).prod_left_ae
  filter_upwards [h] with w hw s t
  obtain ⟨k,hk⟩ := exists_nat_ge (max (s : ℝ) (t : ℝ))
  apply intervalIntegrable_iff.mpr
  exact (hw k).mono_set (Ioc_subset_Ioc (le_min s.2 t.2) hk)

/-- The stopped global phase minus its generator integral. -/
def phaseMart (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (N : ℕ) (T t : ℝ≥0) (w : ConfigPath) : ℂ :=
  stoppedPhase a θ N T t w - ∫ r in (0 : ℝ)..(t:ℝ), stoppedProduct a θ N T r.toNNReal w

private theorem phaseMart_adapted (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (N : ℕ) (T : ℝ≥0) :
    StronglyAdapted history (phaseMart a θ N T) :=
  (stoppedPhase_adapted a θ N T).sub
    (CharacteristicBrownian.primitive_stronglyAdapted (progressive_stoppedProduct a θ N T))

private def sliceEvent (a : Fin n ↪ ℕ) (N : ℕ) (T s t : ℝ≥0) (k j : ℕ) :
    Set ConfigPath :=
  {w | sliceStop a N T s t k w < sliceStop a N T s t (k+1) w} ∩
    ({w | choice a N T k w = j+1} ∩ {w | rawStop a N T k w ≤ sliceStop a N T s t k w})

private theorem sliceEvent_at_stop (a : Fin n ↪ ℕ) (N : ℕ) (T s t : ℝ≥0) (k j : ℕ) :
    MeasurableSet[(slice_stopping a N T s t k).measurableSpace] (sliceEvent a N T s t k j) := by
  let hu := slice_stopping a N T s t k
  let hv := slice_stopping a N T s t (k+1)
  let hr := raw_stopping a N T k
  have hfirst : MeasurableSet[hu.measurableSpace]
      {w | sliceStop a N T s t k w < sliceStop a N T s t (k+1) w} := by
    simpa only [Set.compl_ofPred, not_le] using (hv.measurableSet_stopping_time_le hu).compl
  have hcode : MeasurableSet[hr.measurableSpace] {w | choice a N T k w = j+1} :=
    chartChoice_measurable a (chartList n) N (stageRadius_pos N).le T k (measurableSet_singleton _)
  exact hfirst.inter ((hr.min hu).measurableSpace_mono hu (fun _ => min_le_right _ _)
    _ (hr.measurableSet_inter_le hu _ hcode))

private abbrev probeDynkin (c : Chart n) (θ : Fin n → ℂ) (imag : Bool) :=
  GeneratorMartingale.dynkin ev (chartProbe c θ imag).eval
    (occurrenceGenerator (chartProbe c θ imag).eval)

private def rawDiff (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (imag : Bool)
    (N : ℕ) (T s t : ℝ≥0) (k j : ℕ) (w : ConfigPath) : ℝ :=
  stoppedValue (probeDynkin (chartList n j) θ imag) (sliceStop a N T s t (k+1)) w -
    stoppedValue (probeDynkin (chartList n j) θ imag) (sliceStop a N T s t k) w

private theorem rawDiff_integrable (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (imag : Bool)
    (N : ℕ) (T : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) (k j : ℕ) :
    Integrable (rawDiff a θ imag N T s t k j) completedEquilibrium := by
  let p := chartProbe (chartList n j) θ imag
  have hpair : GeneratorMartingale.GeneratorPair GinForm.ginForm
      ((MemLp.of_bound (chartProbe_continuous (chartList n j) θ imag).measurable.aestronglyMeasurable 1
        (.of_forall (chartProbe_bound (chartList n j) θ imag))).toLp p.eval)
      (p.occurrenceGenerator_memLp.toLp (occurrenceGenerator p.eval)) :=
    gin_probe_pair p
  obtain ⟨hlo,hhi,_⟩ := GeneratorMartingale.dynkin_bounded_optional_sampling
    GinForm.ginForm gin_deterministicMarkov gin_stationary GinConfAssociation.P_representsQC
    (chartProbe_continuous (chartList n j) θ imag) (chartProbe_bound (chartList n j) θ imag)
    (measurable_occurrenceGenerator p.eval_mem_Csector) p.occurrenceGenerator_memLp hpair t
    (slice_stopping a N T s t k) (slice_stopping a N T s t (k+1))
    (slice_mono a N T s t k.le_succ) (slice_bound a N T hst (k+1))
  exact hhi.sub hlo

private theorem tested_rawDiff (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (imag : Bool)
    (N : ℕ) (T : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) (k j : ℕ)
    {A : Set ConfigPath} (hA : MeasurableSet[history s] A) :
    (∫ w in A, (sliceEvent a N T s t k j).indicator (rawDiff a θ imag N T s t k j) w
      ∂completedEquilibrium) = 0 := by
  let hu := slice_stopping a N T s t k
  have hE := sliceEvent_at_stop a N T s t k j
  have hE' : MeasurableSet (sliceEvent a N T s t k j) := hu.measurableSpace_le _ hE
  rw [setIntegral_indicator hE']
  have hA' : MeasurableSet[hu.measurableSpace] A := by
    apply (isStoppingTime_const history s).measurableSpace_mono hu (fun _ => le_max_left _ _) A
    rwa [IsStoppingTime.measurableSpace_const history s]
  exact chartProbe_stopped_increment (chartList n j) θ imag t hu (slice_stopping a N T s t (k+1))
    (slice_mono a N T s t k.le_succ) (slice_bound a N T hst (k+1)) (hA'.inter hE)

private def proj (imag : Bool) : ℂ →L[ℝ] ℝ :=
  if imag then Complex.imCLM else Complex.reCLM

private theorem proj_phase (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (imag : Bool) (t : ℝ≥0)
    (w : ConfigPath) : proj imag (jointPhase a θ t w) = trigValue a θ imag t w := by
  cases imag
  · exact (phase_parts a θ t w).1
  · exact (phase_parts a θ t w).2

private theorem proj_product (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (imag : Bool) (t : ℝ≥0)
    (w : ConfigPath) : proj imag (coefficient a θ t w * jointPhase a θ t w) =
      trigRate a θ imag t w := by
  cases imag
  · exact (product_parts a θ t w).1
  · exact (product_parts a θ t w).2

open private untopA_eq_untopD ae_probe_time_integrable from Ginibre.Dyn.LabelChartMartingale

set_option maxHeartbeats 1600000 in
private theorem rawDiff_eq_phaseDiff (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (imag : Bool)
    (N : ℕ) (T : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) (k j : ℕ)
    {w : ConfigPath} (hw : w ∈ AtomBranches.WNE) (he : w ∈ sliceEvent a N T s t k j)
    (hi : IntegrableOn (fun r : ℝ => occurrenceGenerator (chartProbe (chartList n j) θ imag).eval
      (w r.toNNReal)) (Icc 0 (t : ℝ)))
    (hI : ∀ l u : ℝ≥0, IntervalIntegrable
      (fun r => stoppedProduct a θ N T r.toNNReal w) volume l u) :
    rawDiff a θ imag N T s t k j w =
      proj imag (phaseMart a θ N T (sliceStop a N T s t (k+1) w |>.untopD 0) w -
        phaseMart a θ N T (sliceStop a N T s t k w |>.untopD 0) w) := by
  let l := (sliceStop a N T s t k w).untopD 0
  let u := (sliceStop a N T s t (k+1) w).untopD 0
  have hl := finite_coe (slice_bound a N T hst k w)
  have hu := finite_coe (slice_bound a N T hst (k+1) w)
  have hlu : l ≤ u := WithTop.coe_le_coe.mp (hl.symm ▸ hu.symm ▸ he.1.le)
  have hut : (u : ℝ) ≤ t := WithTop.untopD_le (slice_bound a N T hst (k+1) w)
  have hcap : u ≤ stageStop a N T w := by
    apply WithTop.untopD_le
    rw [stageStop_coe]
    exact (slice_progress_bounds a N T s t k w he.1).2.2
  obtain ⟨j',_,hj',hc⟩ := active_slice_chart a N T hst k w he.1
  have hed : j' = j := Nat.succ.inj (hj'.symm.trans he.2.1)
  subst j'
  let p := chartProbe (chartList n j) θ imag
  let b (r : ℝ) := occurrenceGenerator p.eval (w r.toNNReal)
  have hb (v : ℝ≥0) (hv : (v : ℝ) ≤ t) : IntervalIntegrable b volume 0 v :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le v.2).mpr
      (hi.mono_set (Icc_subset_Icc_right hv))
  have hbl : IntervalIntegrable b volume l u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (show (l : ℝ) ≤ u from hlu)).mpr
      (hi.mono_set (Icc_subset_Icc l.2 hut))
  have hint : (∫ r in (l : ℝ)..(u : ℝ), b r) =
      proj imag (∫ r in (l : ℝ)..(u : ℝ), stoppedProduct a θ N T r.toNNReal w) := by
    rw [← (proj imag).intervalIntegral_comp_comm (hI l u)]
    rw [intervalIntegral.integral_of_le (show (l : ℝ) ≤ u from hlu),
      intervalIntegral.integral_of_le (show (l : ℝ) ≤ u from hlu)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne (stageStop a N T w : ℝ))] with r hr hn
    have hnon : 0 ≤ r := l.2.trans hr.1.le
    have h₁ : l ≤ r.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnon]
      exact hr.1.le
    have h₂ : r.toNNReal ≤ u := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnon]
      exact hr.2
    have h₃ : r.toNNReal < stageStop a N T w := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hnon]
      exact lt_of_le_of_ne (hr.2.trans hcap) hn
    change b r = proj imag (stoppedProduct a θ N T r.toNNReal w)
    rw [stoppedProduct, stoppedCoefficient, ite_eq_left h₃, stoppedPhase, min_eq_left h₃.le,
      proj_product]
    exact (chart_value_rate_trace a _ θ imag hw _ (hc _ h₁ h₂)).2
  have hval (v : ℝ≥0) (hv₁ : l ≤ v) (hv₂ : v ≤ u) :
      p.eval (w v) = proj imag (stoppedPhase a θ N T v w) := by
    rw [stoppedPhase, min_eq_left (hv₂.trans hcap), proj_phase]
    exact (chart_value_rate_trace a _ θ imag hw _ (hc _ hv₁ hv₂)).1
  have hσf := ((slice_bound a N T hst k w).trans_lt (WithTop.coe_lt_top t)).ne
  have hτf := ((slice_bound a N T hst (k+1) w).trans_lt (WithTop.coe_lt_top t)).ne
  rw [rawDiff, stoppedValue, stoppedValue, untopA_eq_untopD hσf, untopA_eq_untopD hτf]
  change (p.eval (w u) - p.eval (w 0) - ∫ r in (0 : ℝ)..(u:ℝ), b r) -
    (p.eval (w l) - p.eval (w 0) - ∫ r in (0 : ℝ)..(l:ℝ), b r) =
    proj imag (phaseMart a θ N T u w - phaseMart a θ N T l w)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hb l (hlu.trans hut)) hbl,
    hint, hval u hlu le_rfl, hval l le_rfl hlu]
  unfold phaseMart
  have h0 : IntervalIntegrable (fun r => stoppedProduct a θ N T r.toNNReal w) volume 0 l := hI 0 l
  rw [← intervalIntegral.integral_add_adjacent_intervals h0 (hI l u)]
  simp only [map_sub,map_add]
  ring

private theorem stoppedPhase_norm (a : Fin n ↪ ℕ) (θ : Fin n → ℂ)
    (N : ℕ) (T t : ℝ≥0) (w : ConfigPath) :
    ‖stoppedPhase a θ N T t w‖ = 1 := norm_jointPhase a θ _ w

private theorem phaseMart_integrable (a : Fin n ↪ ℕ) (θ : Fin n → ℂ)
    (N : ℕ) (T t : ℝ≥0) :
    Integrable (phaseMart a θ N T t) completedEquilibrium := by
  apply Integrable.sub
  · exact Integrable.of_bound (((stoppedPhase_adapted a θ N T t).mono
      (history.le t)).aestronglyMeasurable) 1 (.of_forall fun w => (stoppedPhase_norm a θ N T t w).le)
  · simpa only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ t from t.2)] using
      (stoppedProduct_time_integrable a θ N T 0 t).integral_prod_right

private theorem phaseMart_inc_bound (a : Fin n ↪ ℕ) (θ : Fin n → ℂ)
    (N : ℕ) (T : ℝ≥0) (w : ConfigPath)
    (hI : ∀ l u : ℝ≥0, IntervalIntegrable
      (fun r => stoppedProduct a θ N T r.toNNReal w) volume l u)
    {s u t : ℝ≥0} (hsu : s ≤ u) (hut : u ≤ t) :
    ‖phaseMart a θ N T u w - phaseMart a θ N T s w‖ ≤
      2 + ∫ r in (0 : ℝ)..(t : ℝ), ‖stoppedCoefficient a θ N T r.toNNReal w‖ := by
  have h0 : IntervalIntegrable (fun r => stoppedProduct a θ N T r.toNNReal w) volume 0 s := hI 0 s
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0 (hI s u)
  have he : phaseMart a θ N T u w - phaseMart a θ N T s w =
      (stoppedPhase a θ N T u w - stoppedPhase a θ N T s w) -
        ∫ r in (s : ℝ)..(u : ℝ), stoppedProduct a θ N T r.toNNReal w := by
    unfold phaseMart
    rw [← hadd]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [stoppedPhase_norm, one_add_one_eq_two] using
      norm_sub_le (stoppedPhase a θ N T u w) (stoppedPhase a θ N T s w)
  · apply (intervalIntegral.norm_integral_le_integral_norm (show (s:ℝ) ≤ u from hsu)).trans
    simp only [norm_stoppedProduct]
    apply intervalIntegral.integral_mono_interval (μ := volume) s.2
      (show (s:ℝ) ≤ u from hsu) (show (u:ℝ) ≤ t from hut) (.of_forall fun _ => norm_nonneg _)
    simpa only [norm_stoppedProduct, NNReal.coe_zero] using (hI 0 t).norm

private theorem phaseMart_eq_of_stageStop_le (a : Fin n ↪ ℕ) (θ : Fin n → ℂ)
    (N : ℕ) (T : ℝ≥0) (w : ConfigPath)
    (hI : ∀ l u : ℝ≥0, IntervalIntegrable
      (fun r => stoppedProduct a θ N T r.toNNReal w) volume l u)
    {u t : ℝ≥0} (hcap : stageStop a N T w ≤ u) (hut : u ≤ t) :
    phaseMart a θ N T t w = phaseMart a θ N T u w := by
  have hz : (∫ r in (u : ℝ)..(t : ℝ), stoppedProduct a θ N T r.toNNReal w) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (show (u : ℝ) ≤ t from hut)] at hr
    have hre : stageStop a N T w ≤ r.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (u.2.trans hr.1)]
      exact (show (stageStop a N T w : ℝ) ≤ u from hcap).trans hr.1
    simp only [stoppedProduct, stoppedCoefficient, ite_eq_right hre.not_gt, zero_mul]
  have h0 : IntervalIntegrable (fun r => stoppedProduct a θ N T r.toNNReal w) volume 0 u := hI 0 u
  simp only [phaseMart, stoppedPhase, min_eq_right hcap, min_eq_right (hcap.trans hut),
    ← intervalIntegral.integral_add_adjacent_intervals h0 (hI u t), hz, add_zero]

set_option maxHeartbeats 1500000 in
private theorem finite_telescoping (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (imag : Bool)
    (N : ℕ) (T : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) (K : ℕ) {w : ConfigPath}
    (hw : w ∈ AtomBranches.WNE)
    (hi : ∀ j, IntegrableOn (fun r : ℝ => occurrenceGenerator
      (chartProbe (chartList n j) θ imag).eval (w r.toNNReal)) (Icc 0 (t : ℝ)))
    (hI : ∀ l u : ℝ≥0, IntervalIntegrable
      (fun r => stoppedProduct a θ N T r.toNNReal w) volume l u) :
    (∑ k ∈ Finset.range K, ∑ j ∈ Finset.range N,
      (sliceEvent a N T s t k j).indicator (rawDiff a θ imag N T s t k j) w) =
      proj imag (phaseMart a θ N T ((sliceStop a N T s t K w).untopD 0) w -
        phaseMart a θ N T s w) := by
  let x (k : ℕ) := proj imag (phaseMart a θ N T ((sliceStop a N T s t k w).untopD 0) w)
  have hx (k : ℕ) :
      (∑ j ∈ Finset.range N,
        (sliceEvent a N T s t k j).indicator (rawDiff a θ imag N T s t k j) w) = x (k+1) - x k := by
    by_cases h : sliceStop a N T s t k w < sliceStop a N T s t (k+1) w
    · obtain ⟨j,hj,hcode,_⟩ := active_slice_chart a N T hst k w h
      have hej : w ∈ sliceEvent a N T s t k j :=
        ⟨h,hcode,(slice_progress_bounds a N T s t k w h).1⟩
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj), indicator_of_mem hej,
        rawDiff_eq_phaseDiff a θ imag N T hst k j hw hej (hi j) hI, map_sub]
      exact fun j' _ hj' => indicator_of_notMem (fun hh =>
        hj' (Nat.succ.inj (hh.2.1.symm.trans hcode))) _
    · have he := le_antisymm (slice_mono a N T s t k.le_succ w) (not_lt.mp h)
      simp only [x, ← he, sub_self]
      exact Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun hh => h hh.1) _
  have h0 : sliceStop a N T s t 0 w = ↑s := by
    change max (↑s) (min (↑t) (min (firstChartFailure a N T w) 0)) = (↑s : WithTop ℝ≥0)
    exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans bot_le))
  simp_rw [hx]
  rw [Finset.sum_range_sub, map_sub]
  simp only [x, h0, WithTop.untopD_coe]

private theorem slice_eventually (a : Fin n ↪ ℕ) (N : ℕ) (T s t : ℝ≥0) (w : ConfigPath) :
    ∀ᶠ K : ℕ in atTop, (sliceStop a N T s t K w).untopD 0 =
      max s (min t (stageStop a N T w)) := by
  obtain ⟨k,hk⟩ := chartTimes_reaches_horizon a (stageRadius_pos N) T w
  filter_upwards [eventually_ge_atTop k] with K hK
  have hr : rawStop a N T K w = ↑T := le_antisymm (raw_bound a N T K w)
    ((show rawStop a N T k w = ↑T from hk) ▸ raw_mono a N T hK w)
  simp only [sliceStop, hr, ← stageStop_coe, min_eq_left (stageStop_le a N T w),
    ← WithTop.coe_min, ← WithTop.coe_max, WithTop.untopD_coe]

set_option maxHeartbeats 1900000 in
/-- The finite-stage global phase solves the compensated generator equation
against every deterministic past event of the completed equilibrium law. -/
theorem phaseMart_martingale (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (N : ℕ) (T : ℝ≥0) :
    Martingale (phaseMart a θ N T) history completedEquilibrium := by
  refine ⟨phaseMart_adapted a θ N T, fun s t hst => ?_⟩
  have hle : (history s : MeasurableSpace ConfigPath) ≤ ambient equilibrium := history.le s
  let _ : IsFiniteMeasure (completedEquilibrium.trim hle) := isFiniteMeasure_trim hle
  refine (ae_eq_condExp_of_forall_setIntegral_eq (μ := completedEquilibrium) hle
      (phaseMart_integrable a θ N T t)
      (fun _ _ _ => (phaseMart_integrable a θ N T s).integrableOn) (fun A hA _ => ?_)
      (phaseMart_adapted a θ N T s).aestronglyMeasurable).symm
  have hzero (imag : Bool) : (∫ w in A,
      proj imag (phaseMart a θ N T t w - phaseMart a θ N T s w) ∂completedEquilibrium) = 0 := by
    let f (K : ℕ) (w : ConfigPath) := ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range N,
      (sliceEvent a N T s t k j).indicator (rawDiff a θ imag N T s t k j) w
    have hi (K : ℕ) : Integrable (f K) completedEquilibrium :=
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ =>
        (rawDiff_integrable a θ imag N T hst k j).indicator
          ((slice_stopping a N T s t k).measurableSpace_le _ (sliceEvent_at_stop a N T s t k j))
    have he (K : ℕ) : (∫ w in A, f K w ∂completedEquilibrium) = 0 := by
      unfold f
      rw [integral_finsetSum _ (fun k _ => (integrable_finsetSum _ fun j _ =>
        (rawDiff_integrable a θ imag N T hst k j).indicator
          ((slice_stopping a N T s t k).measurableSpace_le _
            (sliceEvent_at_stop a N T s t k j))).restrict)]
      apply Finset.sum_eq_zero
      intro k _
      rw [integral_finsetSum _ (fun j _ => ((rawDiff_integrable a θ imag N T hst k j).indicator
        ((slice_stopping a N T s t k).measurableSpace_le _ (sliceEvent_at_stop a N T s t k j))).restrict)]
      exact Finset.sum_eq_zero fun j _ => tested_rawDiff a θ imag N T hst k j hA
    have hp : ∀ᵐ w ∂completedEquilibrium, ∀ j : ℕ,
        IntegrableOn (fun r : ℝ => occurrenceGenerator
          (chartProbe (chartList n j) θ imag).eval (w r.toNNReal)) (Icc 0 (t : ℝ)) :=
      ae_all_iff.mpr fun j => ae_probe_time_integrable (chartProbe (chartList n j) θ imag) t
    have hwne : ∀ᵐ w ∂completedEquilibrium, w ∈ AtomBranches.WNE := NonCollision.ae_WNE
    let bound (w : ConfigPath) := ‖proj imag‖ *
      (2 + ∫ r in (0 : ℝ)..(t : ℝ), ‖stoppedCoefficient a θ N T r.toNNReal w‖)
    have hib : Integrable bound completedEquilibrium :=
      ((integrable_const (2 : ℝ)).add (stage_abs_integrable a θ N T 0 t)).const_mul _
    have hb (K : ℕ) : ∀ᵐ w ∂completedEquilibrium, ‖f K w‖ ≤ bound w := by
      filter_upwards [hwne,hp,ae_stage_product_integrable a θ N T] with w hw hp hI
      rw [show f K w = _ from finite_telescoping a θ imag N T hst K hw hp hI]
      refine ((proj imag).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (phaseMart_inc_bound a θ N T w hI ?_ ?_) (norm_nonneg _))
      · exact WithTop.coe_le_coe.mp ((le_max_left _ _ : (↑s : WithTop ℝ≥0) ≤
          sliceStop a N T s t K w).trans_eq (finite_coe (slice_bound a N T hst K w)).symm)
      · exact WithTop.untopD_le (slice_bound a N T hst K w)
    have hlim : ∀ᵐ w ∂completedEquilibrium, Tendsto (fun K => f K w) atTop
        (𝓝 (proj imag (phaseMart a θ N T t w - phaseMart a θ N T s w))) := by
      filter_upwards [hwne,hp,ae_stage_product_integrable a θ N T] with w hw hp hI
      apply tendsto_const_nhds.congr'
      filter_upwards [slice_eventually a N T s t w] with K hK
      rw [show f K w = _ from finite_telescoping a θ imag N T hst K hw hp hI, hK]
      by_cases hc : t ≤ stageStop a N T w
      · rw [min_eq_left hc, max_eq_right hst]
      · rw [min_eq_right (le_of_not_ge hc),
          phaseMart_eq_of_stageStop_le a θ N T w hI (le_max_right _ _)
            (max_le hst (le_of_not_ge hc))]
    exact tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
      (μ := completedEquilibrium.restrict A) bound (fun K => (hi K).aestronglyMeasurable.restrict)
      hib.restrict (fun K => ae_restrict_of_ae (hb K)) (ae_restrict_of_ae hlim))
      (tendsto_const_nhds.congr fun K => (he K).symm)
  have hi : Integrable (fun w => phaseMart a θ N T t w - phaseMart a θ N T s w)
      (completedEquilibrium.restrict A) :=
    ((phaseMart_integrable a θ N T t).sub (phaseMart_integrable a θ N T s)).restrict
  have hproj (imag : Bool) :
      proj imag (∫ w in A, phaseMart a θ N T t w - phaseMart a θ N T s w
        ∂completedEquilibrium) = 0 :=
    ((proj imag).integral_comp_comm hi).symm.trans (hzero imag)
  have hzero' : (∫ w in A, phaseMart a θ N T t w - phaseMart a θ N T s w
      ∂completedEquilibrium) = 0 :=
    Complex.ext (hproj false) (hproj true)
  rw [integral_sub (phaseMart_integrable a θ N T t).restrict
    (phaseMart_integrable a θ N T s).restrict, sub_eq_zero] at hzero'
  exact hzero'.symm

private theorem variance_nonneg (θ : Fin n → ℂ) : 0 ≤ varianceRate θ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem continuous_stoppedPhase (a : Fin n ↪ ℕ) (θ : Fin n → ℂ)
    (N : ℕ) (T : ℝ≥0) (w : ConfigPath) :
    Continuous (fun r => stoppedPhase a θ N T r w) :=
  (continuous_jointPhase a θ w).comp (continuous_id.min continuous_const)

def factoredPhase (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (N : ℕ) (T t : ℝ≥0)
    (w : ConfigPath) : ℂ :=
  star (jointPhase a θ 0 w) *
    (CharacteristicBrownian.factor (fun r => stoppedCoefficient a θ N T r.toNNReal) t w *
      stoppedPhase a θ N T t w)

theorem factoredPhase_martingale (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (N : ℕ) (T : ℝ≥0) :
    Martingale (factoredPhase a θ N T) history completedEquilibrium := by
  have hM := CharacteristicBrownian.exponential_integrating_factor
    (P := completedEquilibrium) (F := history)
    (stoppedPhase_adapted a θ N T) (phaseMart_martingale a θ N T)
    (CharacteristicBrownian.primitive_stronglyAdapted (progressive_stoppedCoefficient a θ N T))
    (div_nonneg (variance_nonneg θ) (by norm_num : (0 : ℝ) ≤ 2))
    (fun _ => ⟨1,zero_le_one,.of_forall fun w r _ => (stoppedPhase_norm a θ N T r w).le⟩)
    (stage_abs_integrable a θ N T) ?_
  · exact CharacteristicBrownian.martingale_mul_timeZero (P := completedEquilibrium) (F := history) hM
      (continuous_star.comp_stronglyMeasurable
        ((progressive_phase a θ).adapted 0).stronglyMeasurable)
      (.of_forall fun w => by rw [norm_star, norm_jointPhase])
  · filter_upwards [ae_stage_intervalIntegrable a θ N T,ae_stage_product_integrable a θ N T]
      with w hI hP
    refine ⟨continuous_stoppedPhase a θ N T w,hI,fun r _ => ?_,fun s t _ => ?_⟩
    · unfold stoppedCoefficient
      split_ifs
      · simp [coefficient, Complex.mul_re]
      · simpa using div_nonneg (variance_nonneg θ) (by norm_num : (0 : ℝ) ≤ 2)
    · have h0 : IntervalIntegrable (fun r => stoppedProduct a θ N T r.toNNReal w)
          volume 0 s := hP 0 s
      unfold phaseMart
      rw [← intervalIntegral.integral_add_adjacent_intervals h0 (hP s t)]
      change _ = _ + ∫ r in (s:ℝ)..(t:ℝ), stoppedProduct a θ N T r.toNNReal w
      abel

private theorem ae_force_interval :
    ∀ᵐ w ∂completedEquilibrium, ∀ (i : ℕ) (s t : ℝ≥0),
      IntervalIntegrable (fun r => Force2.b (labelY i r.toNNReal w)) volume s t := by
  have hh : ∀ᵐ w ∂completedEquilibrium, ∀ (i : ℕ) (T : ℝ≥0),
      MemLp (fun r : ℝ => Force2.b (labelY i r.toNNReal w)) 2
        (volume.restrict (Icc 0 (T : ℝ))) :=
    LabelOccupation.ae_allLabel_memLp_time LabelOccupation.measurable_b Force2.b_memLp
  filter_upwards [hh] with w hw i s t
  apply intervalIntegrable_iff.mpr
  have hi : IntegrableOn (fun r => Force2.b (labelY i r.toNNReal w)) (Icc 0 (↑(max s t) : ℝ)) :=
    (hw i (max s t)).integrable (by norm_num)
  exact hi.mono_set (fun _ h => ⟨(le_min s.2 t.2).trans h.1.le, h.2⟩)

private theorem integral_forceRate (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (w : ConfigPath)
    (hI : ∀ (i : ℕ) (s t : ℝ≥0),
      IntervalIntegrable (fun r => Force2.b (labelY i r.toNNReal w)) volume s t) (t : ℝ≥0) :
    (∫ r in (0 : ℝ)..(t : ℝ), forceRate a θ r.toNNReal w) =
      phase θ (fun j => forceTime (a j) t w) := by
  let b (i : Fin n) : ℂ →L[ℝ] ℝ := InnerProductSpace.toDual ℝ ℂ (θ i)
  have hb (i : Fin n) : IntervalIntegrable (fun r => Force2.b (labelY (a i) r.toNNReal w))
      volume 0 t := hI (a i) 0 t
  change (∫ r in (0 : ℝ)..(t : ℝ), ∑ j, b j (Force2.b (labelY (a j) r.toNNReal w))) =
    ∑ j, b j (forceTime (a j) t w)
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    ⟨(b i).integrable_comp (hb i).1, (b i).integrable_comp (hb i).2⟩)]
  exact Finset.sum_congr rfl fun i _ => (b i).intervalIntegral_comp_comm (hb i)

private theorem uncappedCoefficient_primitive (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) (w : ConfigPath)
    (hI : ∀ (i : ℕ) (s t : ℝ≥0),
      IntervalIntegrable (fun r => Force2.b (labelY i r.toNNReal w)) volume s t)
    (t : ℝ≥0) :
    (∫ r in (0 : ℝ)..(t : ℝ), coefficient a θ r.toNNReal w) =
      Complex.I * ↑(phase θ (fun j => forceTime (a j) t w)) - ↑((t : ℝ) * (varianceRate θ / 2)) := by
  let b (i : Fin n) : ℂ →L[ℝ] ℝ := InnerProductSpace.toDual ℝ ℂ (θ i)
  have hi : IntervalIntegrable (fun r => forceRate a θ r.toNNReal w) volume 0 t := by
    have hb (i : Fin n) : IntervalIntegrable (fun r => Force2.b (labelY (a i) r.toNNReal w))
        volume 0 t := hI (a i) 0 t
    refine ⟨integrable_finsetSum _ (fun i _ => (b i).integrable_comp (hb i).1),
      integrable_finsetSum _ (fun i _ => (b i).integrable_comp (hb i).2)⟩
  have hic : IntervalIntegrable (fun r => (forceRate a θ r.toNNReal w : ℂ)) volume 0 t :=
    ⟨Complex.ofRealCLM.integrable_comp hi.1, Complex.ofRealCLM.integrable_comp hi.2⟩
  unfold coefficient
  rw [intervalIntegral.integral_sub (hic.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_forceRate a θ w hI t, intervalIntegral.integral_const, sub_zero,
    Complex.real_smul, ← Complex.ofReal_mul]

private theorem stoppedCoefficient_primitive (a : Fin n ↪ ℕ) (θ : Fin n → ℂ)
    (N : ℕ) (T t : ℝ≥0) (w : ConfigPath)
    (hI : ∀ (s t : ℝ≥0), IntervalIntegrable
      (fun r => stoppedCoefficient a θ N T r.toNNReal w) volume s t) :
    (∫ r in (0 : ℝ)..(t : ℝ), stoppedCoefficient a θ N T r.toNNReal w) =
      ∫ r in (0 : ℝ)..(min t (stageStop a N T w) : ℝ), coefficient a θ r.toNNReal w := by
  let u := min t (stageStop a N T w)
  have h0 : IntervalIntegrable (fun r => stoppedCoefficient a θ N T r.toNNReal w)
      volume 0 u := hI 0 u
  rw [← intervalIntegral.integral_add_adjacent_intervals h0 (hI u t)]
  have hz : (∫ r in (u : ℝ)..(t : ℝ), stoppedCoefficient a θ N T r.toNNReal w) = 0 := by
    rcases le_total t (stageStop a N T w) with h | h
    · simp [u, min_eq_left h]
    · have hut : (u : ℝ) ≤ t := min_le_left _ _
      rw [← intervalIntegral.integral_zero, intervalIntegral.integral_of_le hut,
        intervalIntegral.integral_of_le hut]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hcap : stageStop a N T w ≤ r.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (u.2.trans hr.1.le)]
        simpa only [u, min_eq_right h] using hr.1.le
      exact ite_eq_right hcap.not_gt
  rw [hz,add_zero]
  change (∫ r in (0 : ℝ)..(u : ℝ), stoppedCoefficient a θ N T r.toNNReal w) =
    ∫ r in (0 : ℝ)..(u : ℝ), coefficient a θ r.toNNReal w
  rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ u from u.2),
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ u from u.2)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (volume.ae_ne (stageStop a N T w : ℝ))] with r hr hn
  have hh : r.toNNReal < stageStop a N T w := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr.1.le]
    exact lt_of_le_of_ne (hr.2.trans (show (u : ℝ) ≤ stageStop a N T w from min_le_right _ _)) hn
  exact ite_eq_left hh

private theorem factoredPhase_eq_stopped (a : Fin n ↪ ℕ) (θ : Fin n → ℂ)
    (N : ℕ) (T : ℝ≥0) :
    ∀ᵐ w ∂completedEquilibrium, ∀ t,
      factoredPhase a θ N T t w = compensatedExp a θ (min t (stageStop a N T w)) w := by
  filter_upwards [ae_force_interval, ae_stage_intervalIntegrable a θ N T] with w hF hI t
  let u := min t (stageStop a N T w)
  have hphase : phase θ (fun j => labelDriver (a j) u w) =
      phase θ (fun j => labelX (a j) u w) - phase θ (fun j => labelX (a j) 0 w) -
        phase θ (fun j => forceTime (a j) u w) := by
    simp only [phase, labelDriver, inner_sub_right, Finset.sum_sub_distrib]
  rw [factoredPhase, CharacteristicBrownian.factor, stoppedCoefficient_primitive a θ N T t w hI]
  change star (jointPhase a θ 0 w) *
    (Complex.exp (-(∫ r in (0 : ℝ)..(u : ℝ), coefficient a θ r.toNNReal w)) *
      jointPhase a θ u w) = compensatedExp a θ u w
  rw [uncappedCoefficient_primitive a θ w hF u, jointPhase, jointPhase, phaseExp,
    phaseExp, show star (Complex.exp (Complex.I * ↑(phase θ (fun j => labelX (a j) 0 w)))) =
      Complex.exp (star (Complex.I * ↑(phase θ (fun j => labelX (a j) 0 w)))) from
      (Complex.exp_conj _).symm, ← Complex.exp_add, ← Complex.exp_add,
    compensatedExp, hphase]
  congr 1
  simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

/-- The variance-compensated characteristic exponential is a true
martingale, for every finite ordered subfamily of the labels. -/
theorem compensatedExp_martingale (a : Fin n ↪ ℕ) (θ : Fin n → ℂ) :
    Martingale (compensatedExp a θ) history completedEquilibrium := by
  have hcl (T : ℝ≥0) :
      Martingale (fun t => compensatedExp a θ (min t T)) history completedEquilibrium := by
    apply CharacteristicBrownian.martingale_of_bounded_ae_limit
      (P := completedEquilibrium) (F := history) (fun N => factoredPhase_martingale a θ N T)
    · exact fun t => ((compensatedExp_adapted a θ (min t T)).mono
        (history.mono (min_le_left _ _)) le_rfl).stronglyMeasurable
    · intro t
      filter_upwards [show ∀ᵐ w ∂completedEquilibrium, w ∈ AtomBranches.WNE from NonCollision.ae_WNE,
        ae_all_iff.mpr (fun N => factoredPhase_eq_stopped a θ N T)] with w hw he
      apply tendsto_const_nhds.congr'
      filter_upwards [stageStop_eventually a hw T] with N hN
      rw [he N, hN]
    · intro t
      refine ⟨Real.exp ((t : ℝ) * varianceRate θ / 2), ?_⟩
      filter_upwards [ae_all_iff.mpr (fun N => factoredPhase_eq_stopped a θ N T)] with w hw N
      rw [hw N, norm_compensatedExp]
      gcongr
      · exact variance_nonneg θ
      · exact min_le_left _ _
  refine ⟨fun t => (compensatedExp_adapted a θ t).stronglyMeasurable, fun s t hst => ?_⟩
  simpa only [min_eq_left hst, min_self] using (hcl t).condExp_ae_eq hst


theorem labelDriver_adapted (i : ℕ) : Adapted history (labelDriver i) := by
  intro t
  let _ : MeasurableSpace ConfigPath := history t
  exact (((LabelOccupation.label_past_equilibrium i t).1).sub
    (((LabelOccupation.label_past_equilibrium i 0).1).mono (history.mono zero_le) le_rfl)).sub
    (LabelOccupation.forceTime_past_equilibrium i t)

theorem ae_labelDriver_continuous_start :
    ∀ᵐ w ∂completedEquilibrium, ∀ i, labelDriver i 0 w = 0 ∧
      Continuous (fun t => labelDriver i t w) := by
  filter_upwards [ae_force_interval] with w hI i
  refine ⟨by simp [labelDriver, forceTime], ?_⟩
  have hf : Continuous (fun t => forceTime i t w) := by
    rw [continuous_iff_continuousAt]
    intro t
    let u : ℝ≥0 := t+1
    have ht : (t : ℝ) < u := by simp [u]
    have hi : IntervalIntegrable (fun r => Force2.b (labelY i r.toNNReal w)) volume 0 u :=
      hI i 0 u
    have hw : ContinuousOn (fun x : ℝ => ∫ r in (0 : ℝ)..x, Force2.b (labelY i r.toNNReal w))
        (Icc 0 (u : ℝ)) := by
      have hw := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
      rwa [uIcc_of_le (show (0 : ℝ) ≤ (u : ℝ) from u.2)] at hw
    have hv : Tendsto (fun x : ℝ≥0 => (x : ℝ)) (𝓝 t) (𝓝 (t : ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto
    have hw' := tendsto_nhdsWithin_iff.mpr ⟨hv, (hv.eventually (gt_mem_nhds ht)).mono
      (fun x hx => show (x : ℝ) ∈ Icc 0 (u:ℝ) from ⟨x.2,(mem_Iio.mp hx).le⟩)⟩
    exact (hw _ ⟨t.2,ht.le⟩).tendsto.comp hw'
  exact ((LabelOccupation.continuous_labelX i w).sub continuous_const).sub hf

private theorem compensatedExp_eq_array (A : Finset ℕ)
    (ϑ : (A × Fin 2) → ℝ) (t : ℝ≥0) (w : ConfigPath) :
    let e := (Fintype.equivFin A).symm
    let a := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
    let θ : Fin (Fintype.card A) → ℂ := fun j => ⟨ϑ (e j, 0),ϑ (e j, 1)⟩
    compensatedExp a θ t w =
      CharacteristicBrownian.exponential (CharacteristicBrownian.array labelDriver A) ϑ t w := by
  let e := (Fintype.equivFin A).symm
  let a := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  let θ : Fin (Fintype.card A) → ℂ := fun j => ⟨ϑ (e j, 0),ϑ (e j, 1)⟩
  have hp : phase θ (fun j => labelDriver (a j) t w) =
      CharacteristicBrownian.frequency ϑ (CharacteristicBrownian.array labelDriver A t w) := by
    unfold phase CharacteristicBrownian.frequency
    rw [Fintype.sum_prod_type, ← e.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_two]
    simp [θ, a, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      CharacteristicBrownian.array, CharacteristicBrownian.coord]
    ring
  have hv : varianceRate θ / 2 = CharacteristicBrownian.halfSq ϑ := by
    unfold varianceRate CharacteristicBrownian.halfSq
    congr 1
    rw [Fintype.sum_prod_type, ← e.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
    simp only [θ]
    ring
  change compensatedExp a θ t w = _
  rw [compensatedExp, CharacteristicBrownian.exponential, hp, ← hv, mul_div_assoc,
    Complex.ofReal_mul, mul_comm Complex.I, CharacteristicBrownian.phase,
    Complex.exp_add, mul_comm]

/-- The finite-label martingale hypothesis in brownianFamily_of_exponential
for the physical drift-subtracted Ginibre labels. -/
theorem labelDriver_array_martingale (A : Finset ℕ) (ϑ : (A × Fin 2) → ℝ) :
    Martingale (CharacteristicBrownian.exponential (CharacteristicBrownian.array labelDriver A) ϑ)
      history completedEquilibrium := by
  let e := (Fintype.equivFin A).symm
  let a := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  let θ : Fin (Fintype.card A) → ℂ := fun j => ⟨ϑ (e j, 0),ϑ (e j, 1)⟩
  have he : compensatedExp a θ =
      CharacteristicBrownian.exponential (CharacteristicBrownian.array labelDriver A) ϑ :=
    funext fun t => funext fun w => compensatedExp_eq_array A ϑ t w
  rw [← he]
  exact compensatedExp_martingale a θ

/-- The joint conditional characteristic identity on the completed
configuration filtration under the stationary Ginibre law. -/
theorem labelDriver_increment_condExp (A : Finset ℕ) (ϑ : (A × Fin 2) → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    completedEquilibrium[(fun w => CharacteristicBrownian.phase ϑ
      (CharacteristicBrownian.array labelDriver A t w -
        CharacteristicBrownian.array labelDriver A s w)) | history s] =ᵐ[completedEquilibrium]
      fun _ => Complex.exp (-((t-s : ℝ≥0) : ℂ) * (CharacteristicBrownian.halfSq ϑ : ℝ)) :=
  CharacteristicBrownian.increment_condExp (P := completedEquilibrium) (F := history)
    (CharacteristicBrownian.array_adapted labelDriver_adapted A)
    (labelDriver_array_martingale A) ϑ hst

/-- The exact joint finite-label Brownian law under completed equilibrium. -/
theorem labelDriver_brownianFamily :
    CharacteristicBrownian.BrownianFamily completedEquilibrium history labelDriver :=
  CharacteristicBrownian.brownianFamily_of_exponential
    (P := completedEquilibrium) (F := history) labelDriver_adapted
    ae_labelDriver_continuous_start labelDriver_array_martingale

end Ginibre.Dyn.LabelChartMartingaleGlobal
