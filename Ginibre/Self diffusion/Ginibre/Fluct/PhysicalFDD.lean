import Ginibre.Fluct.CompactWiener
import Ginibre.Fluct.PhysicalTightness
import Ginibre.Fluct.MartingaleArray
import Ginibre.Fluct.DiscreteCorrector
import Ginibre.Fluct.PalmCovarianceAverage
import Mathlib.Probability.CramerWold
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecificLimits.Basic

/-! Finite-dimensional limits on the counted rooted Ginibre law. -/

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open Ginibre.ConfSpace (Conf)
open GinibrePalm (palmLaw)
open Ginibre.Dyn
open JointCovariance (JointPath)
open Ginibre.Fluct

namespace Ginibre.Fluct.FDD

def SequentialFDD : Prop :=
  ∀ (R : ℝ≥0) (h : ∃! W : ProbabilityMeasure (BoxPath R), IsPlanarWiener R W)
    (T : ℕ → ℝ≥0), (∀ n, 0 < T n) → Tendsto T atTop atTop →
    ∀ (k : ℕ) (t : Fin k → TimeBox R),
      Tendsto (fun n => rootProb.map (evalArray t ∘ tagScale R (T n))) atTop
        (𝓝 (((Wiener R h).map (spatialScale (Real.sqrt d))).map (evalArray t)))

def SequentialReduction : Prop := SequentialFDD → RealScaleFDD

/-- Testing every positive divergent sequence suffices for the real scale. -/
theorem sequentialReduction : SequentialReduction := by
  intro h R hW k t
  apply tendsto_iff_seq_tendsto.2
  intro T hT
  let U (n : ℕ) := max (1 : ℝ≥0) (T n)
  have hU : Tendsto U atTop atTop := by
    apply hT.congr'
    filter_upwards [hT.eventually (eventually_ge_atTop (1 : ℝ≥0))] with n hn
    exact (max_eq_right hn).symm
  apply (h R hW U (fun n => zero_lt_one.trans_le (le_max_left _ _)) hU k t).congr'
  filter_upwards [hT.eventually (eventually_ge_atTop (1 : ℝ≥0))] with n hn
  simp [Function.comp_def, U, max_eq_right hn]

/-- The number of full microscopic steps before a scaled observation. -/
def floorClock (T t : ℝ≥0) : ℕ := ⌊(t : ℝ) * (T : ℝ)⌋₊

theorem floorClock_le (T t : ℝ≥0) : (floorClock T t : ℝ) ≤ (t : ℝ) * (T : ℝ) :=
  Nat.floor_le (mul_nonneg t.coe_nonneg T.coe_nonneg)

theorem lt_floorClock_add_one (T t : ℝ≥0) : (t : ℝ) * (T : ℝ) < (floorClock T t : ℝ) + 1 :=
  Nat.lt_floor_add_one _

theorem floorClock_mono (T : ℝ≥0) : Monotone (floorClock T) := by
  intro a b h
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) T.coe_nonneg)

theorem floorClock_div_tendsto {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop) (t : ℝ≥0) :
    Tendsto (fun n => (floorClock (T n) t : ℝ) / (T n : ℝ)) atTop (𝓝 (t : ℝ)) :=
  (tendsto_nat_floor_mul_div_atTop t.coe_nonneg).comp (NNReal.tendsto_coe_atTop.2 hT)

theorem floorClock_tendsto {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop) {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun n => floorClock (T n) t) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((NNReal.tendsto_coe_atTop.2 hT).const_mul_atTop
    (NNReal.coe_pos.2 ht))

private abbrev sampleSum (f : Conf → ℝ) (j : ℕ) (w : JointPath) : ℝ :=
  ∑ k ∈ Finset.range j, f (Y (k : ℝ≥0) w)

private theorem sampleSum_integrable {f : Conf → ℝ} (hf : Integrable f palmLaw) (j : ℕ) :
    Integrable (sampleSum f j) root := by
  have hk (k : ℕ) : Integrable (fun w => f (Y (k : ℝ≥0) w)) root :=
    (DiscreteCorrector.measurePreserving_Y (k : ℝ≥0)).integrable_comp_of_integrable hf
  exact integrable_finsetSum (Finset.range j) fun k _ => hk k

/-- A prefix of the occupation sum, with the physical horizon in its denominator. -/
theorem tendsto_scaled_prefix {f : Conf → ℝ} (hf : Measurable f) (hfi : Integrable f palmLaw)
    {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop) (t : ℝ≥0) :
    Tendsto (fun n => ∫ w, |(T n : ℝ)⁻¹ *
      (∑ k ∈ Finset.range (floorClock (T n) t), f (Y (k : ℝ≥0) w)) -
        (t : ℝ) * ∫ η, f η ∂palmLaw| ∂root) atTop (𝓝 0) := by
  by_cases ht : t = 0
  · subst t
    simp [floorClock]
  have hnt := floorClock_tendsto hT (pos_iff_ne_zero.mpr ht)
  let j n := floorClock (T n) t
  let q (n : ℕ) : ℝ := (j n : ℝ) / (T n : ℝ)
  let c : ℝ := ∫ η, f η ∂palmLaw
  let g (n : ℕ) (w : JointPath) := (j n : ℝ)⁻¹ * sampleSum f (j n) w - c
  have hg : Tendsto (fun n => ∫ w, |g n w| ∂root) atTop (𝓝 0) :=
    (CovAvg.ginInf_l1Averages f hf hfi).comp hnt
  have hq : Tendsto q atTop (𝓝 (t : ℝ)) := floorClock_div_tendsto hT t
  have hbound : Tendsto (fun n => q n * (∫ w, |g n w| ∂root) + |(q n - (t : ℝ)) * c|)
      atTop (𝓝 0) := by
    simpa using (hq.mul hg).add ((hq.sub_const (t : ℝ)).mul_const c).abs
  refine (tendsto_const_nhds (x := (0 : ℝ))).squeeze' hbound
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [hnt.eventually (eventually_gt_atTop 0),
    hT.eventually (eventually_gt_atTop (0 : ℝ≥0))] with n hn htn
  have htn0 : (T n : ℝ) ≠ 0 := (NNReal.coe_pos.2 htn).ne'
  have hn0 : (j n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hi : Integrable (g n) root :=
    ((sampleSum_integrable hfi (j n)).const_mul ((j n : ℝ)⁻¹)).sub (integrable_const c)
  have he (w : JointPath) : (T n : ℝ)⁻¹ * sampleSum f (j n) w - (t : ℝ) * c =
      q n * g n w + (q n - (t : ℝ)) * c := by
    change _ = ((j n : ℝ) / (T n : ℝ)) * ((j n : ℝ)⁻¹ * sampleSum f (j n) w - c) + _
    unfold q
    field_simp [hn0, htn0]
    ring
  calc
    _ ≤ ∫ w, q n * |g n w| + |(q n - (t : ℝ)) * c| ∂root := by
      have hu : Integrable (fun w => (T n : ℝ)⁻¹ * sampleSum f (j n) w - (t : ℝ) * c) root :=
        ((sampleSum_integrable hfi (j n)).const_mul ((T n : ℝ)⁻¹)).sub (integrable_const _)
      have hv : Integrable (fun w => q n * |g n w| + |(q n - (t : ℝ)) * c|) root :=
        (hi.abs.const_mul (q n)).add (integrable_const _)
      apply integral_mono hu.abs hv
      intro w
      change |(T n : ℝ)⁻¹ * sampleSum f (j n) w - (t : ℝ) * c| ≤ _
      rw [he]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (by unfold q; positivity)])
    _ = _ := by
      rw [integral_add (hi.abs.const_mul (q n)) (integrable_const _), integral_const_mul,
        integral_const]
      simp


/-- Expected Lindeberg from an identical square-integrable envelope and a bounded
number of steps per unit physical time. -/
theorem expectedLindeberg_of_stationary_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : Ω → ℂ} (hm : MemLp m 2 μ) (hmm : Measurable m)
    {sh : ℕ → Ω → Ω} (hsh : ∀ k, MeasurePreserving (sh k) μ μ)
    {T : ℕ → ℝ} (hTp : ∀ n, 0 < T n) (hT : Tendsto T atTop atTop)
    {N : ℕ → ℕ} {R C : ℝ} (hC : 0 < C)
    (hN : ∀ n, (N n : ℝ) ≤ R * T n)
    {a : ℕ → ℕ → Ω → ℝ} (ha : ∀ n k, Measurable (a n k))
    (hbound : ∀ n k w, |a n k w| ≤ C * ‖m (sh k w)‖ / Real.sqrt (T n)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ∑ k ∈ Finset.range (N n),
      ∫ w, ({x | ε < |a n k x|} : Set Ω).indicator (fun x => (a n k x)^2) w ∂μ)
      atTop (𝓝 0) := by
  intro ε hε
  let c (n : ℕ) := ε * Real.sqrt (T n) / C
  let g (n : ℕ) (w : Ω) := if c n < ‖m w‖ then ‖m w‖^2 else 0
  have hct : Tendsto c atTop atTop := by
    simpa only [c, Function.comp_def, div_eq_mul_inv, mul_assoc, mul_comm (C⁻¹ : ℝ)] using
      ((Real.tendsto_sqrt_atTop.comp hT).const_mul_atTop (show 0 < ε * C⁻¹ by positivity))
  have hm2 : Integrable (fun w => ‖m w‖^2) μ := hm.norm.integrable_sq
  have hg (n : ℕ) : Measurable (g n) :=
    (hmm.norm.pow_const 2).ite (measurableSet_lt measurable_const hmm.norm) measurable_const
  have hgn (n : ℕ) (w : Ω) : 0 ≤ g n w := by
    dsimp [g]; split <;> positivity
  have hgl (n : ℕ) (w : Ω) : g n w ≤ ‖m w‖^2 := by
    dsimp [g]; split
    · exact le_rfl
    · positivity
  have hgi (n : ℕ) : Integrable (g n) μ :=
    hm2.mono (hg n).aestronglyMeasurable (Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (hgn n w), Real.norm_of_nonneg (sq_nonneg _)]; exact hgl n w)
  have htail : Tendsto (fun n => ∫ w, g n w ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero]
    refine tendsto_integral_of_dominated_convergence (fun w => ‖m w‖^2)
      (fun n => (hg n).aestronglyMeasurable) hm2 (fun n => ?_) ?_
    · exact Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (hgn n w)]
        exact hgl n w
    · exact Eventually.of_forall fun w => by
        apply tendsto_const_nhds.congr'
        filter_upwards [hct.eventually (eventually_ge_atTop ‖m w‖)] with n hn
        simp [g, not_lt.mpr hn]
  have hrow (n k : ℕ) :
      (∫ w, ({x | ε < |a n k x|} : Set Ω).indicator (fun x => (a n k x)^2) w ∂μ) ≤
        (C^2 / T n) * ∫ w, g n w ∂μ := by
    let u : Ω → ℝ := ({x | ε < |a n k x|} : Set Ω).indicator (fun x => (a n k x)^2)
    let v (w : Ω) := (C^2 / T n) * g n (sh k w)
    have humeas : Measurable u := ((ha n k).pow_const 2).indicator
      (measurableSet_lt measurable_const (ha n k).abs)
    have hvi : Integrable v μ := ((hsh k).integrable_comp_of_integrable (hgi n)).const_mul _
    have hu0 (w : Ω) : 0 ≤ u w := by
      by_cases hw : ε < |a n k w| <;> simp [u, hw, sq_nonneg]
    have huv (w : Ω) : u w ≤ v w := by
      by_cases hw : ε < |a n k w|
      · have hs := Real.sqrt_pos.2 (hTp n)
        have ht : c n < ‖m (sh k w)‖ := by
          apply (div_lt_iff₀ hC).2
          have h := (lt_div_iff₀ hs).1 (hw.trans_le (hbound n k w))
          exact h.trans_eq (mul_comm _ _)
        simp only [u, Set.indicator_of_mem (show w ∈ {x | ε < |a n k x|} from hw), v, g, ite_eq_left ht]
        have hp := pow_le_pow_left₀ (abs_nonneg _) (hbound n k w) 2
        rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt (hTp n).le] at hp
        simpa only [div_mul_eq_mul_div] using hp
      · have hnon : 0 ≤ v w := mul_nonneg (div_nonneg (sq_nonneg _) (hTp n).le) (hgn n _)
        simpa [u, hw] using hnon
    have hui := hvi.mono humeas.aestronglyMeasurable (Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (hu0 w), Real.norm_of_nonneg ((hu0 w).trans (huv w))]
      exact huv w)
    have hvmap : AEStronglyMeasurable (g n) (μ.map (sh k)) :=
      (hsh k).map_eq.symm ▸ (hg n).aestronglyMeasurable
    calc
      _ ≤ ∫ w, v w ∂μ := integral_mono hui hvi huv
      _ = _ := by
        dsimp only [v]
        rw [integral_const_mul, ← integral_map (hsh k).measurable.aemeasurable hvmap, (hsh k).map_eq]
  have hzero : Tendsto (fun n => R * C^2 * ∫ w, g n w ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using htail.const_mul (R * C^2)
  refine (tendsto_const_nhds (x := (0 : ℝ))).squeeze' hzero
    (Eventually.of_forall fun n => Finset.sum_nonneg fun k _ => integral_nonneg fun w => by
      by_cases hw : ε < |a n k w| <;> simp [hw, sq_nonneg]) ?_
  refine Eventually.of_forall fun n => (Finset.sum_le_sum fun k _ => hrow n k).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcoef : (N n : ℝ) * (C^2 / T n) ≤ R * C^2 := by
    calc
      _ ≤ (R * T n) * (C^2 / T n) := mul_le_mul_of_nonneg_right (hN n) (div_nonneg (sq_nonneg _) (hTp n).le)
      _ = _ := by field_simp [(hTp n).ne']
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoef (integral_nonneg (hgn n))


private theorem tendstoInMeasure_of_moment {Ω E : Type*}
    [MeasurableSpace Ω] [SeminormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : ℕ → Ω → E} {p : ℕ}
    (hfi : ∀ n, Integrable (fun w => ‖f n w‖^p) μ)
    (hf : Tendsto (fun n => ∫ w, ‖f n w‖^p ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hεp : 0 < ε^p := pow_pos hε _
  have hlim : Tendsto (fun n => (∫ w, ‖f n w‖^p ∂μ) / ε^p) atTop (𝓝 0) := by
    simpa only [zero_div] using hf.div_const (ε^p)
  refine (tendsto_const_nhds (x := (0 : ℝ))).squeeze' hlim
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) (Eventually.of_forall fun n => ?_)
  apply (le_div_iff₀ hεp).2
  have hle : μ.real {w | ε ≤ ‖f n w - (0 : Ω → E) w‖} ≤
      μ.real {w | ε^p ≤ ‖f n w‖^p} := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro w hw
    exact pow_le_pow_left₀ hε.le (by simpa using hw) p
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hle hεp.le).trans
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => by positivity) (hfi n) _)

/-- Physical endpoint contribution on the final fractional microscopic step. -/
def fractionalError (T t : ℝ≥0) (w : JointPath) : ℂ :=
  (Real.sqrt (T : ℝ))⁻¹ • (X (T*t) w - X (floorClock T t : ℝ≥0) w)

/-- The fractional step has vanishing fourth moment at diffusive scale. -/
theorem fractionalError_fourth (T t : ℝ≥0) (hT : 0 < T) :
    Integrable (fun w => ‖fractionalError T t w‖^4) root ∧
    (∫ w, ‖fractionalError T t w‖^4 ∂root) ≤ 12 * ((T : ℝ)⁻¹)^2 := by
  let u : ℝ≥0 := (floorClock T t : ℝ≥0) / T
  have hu : u ≤ t := by
    apply (div_le_iff₀ hT).2
    exact NNReal.coe_le_coe.1 (by simpa using floorClock_le T t)
  let s : TimeBox t := ⟨u, zero_le, hu⟩
  let r : TimeBox t := ⟨t, zero_le, le_rfl⟩
  have he : (fun w => tagScale t T w r - tagScale t T w s) = fractionalError T t := by
    funext w
    change (Real.sqrt (T : ℝ))⁻¹ • (X (T*t) w - X 0 w) -
        (Real.sqrt (T : ℝ))⁻¹ • (X (T*u) w - X 0 w) = _
    have htu : T * u = (floorClock T t : ℝ≥0) := by
      unfold u
      rw [mul_comm, div_mul_cancel₀ _ hT.ne']
    rw [htu, ← smul_sub, sub_sub_sub_cancel_right]
    rfl
  obtain ⟨hi, hb⟩ := dyadicMoment t T s r
  have hnorm : (fun w => ‖tagScale t T w r - tagScale t T w s‖^4) =
      fun w => ‖fractionalError T t w‖^4 := by
    funext w
    rw [congrFun he w]
  rw [hnorm] at hi hb
  refine ⟨hi, hb.trans ?_⟩
  change 12 * |(t : ℝ) - (u : ℝ)|^2 ≤ _
  have hu' : (u : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.2 hu
  rw [abs_of_nonneg (sub_nonneg.mpr hu')]
  have hup : (t : ℝ) - (u : ℝ) ≤ (T : ℝ)⁻¹ := by
    have hp : 0 < (T : ℝ) := NNReal.coe_pos.2 hT
    change (t : ℝ) - (floorClock T t : ℝ) / (T : ℝ) ≤ (T : ℝ)⁻¹
    apply (sub_le_iff_le_add).2
    rw [← one_div, ← add_div, le_div_iff₀ hp, mul_comm (t : ℝ)]
    simpa [mul_comm, add_comm] using (lt_floorClock_add_one T t).le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hu') hup _) (by norm_num)

theorem fractionalError_tendsto {T : ℕ → ℝ≥0} (hTp : ∀ n, 0 < T n)
    (hT : Tendsto T atTop atTop) (t : ℝ≥0) :
    TendstoInMeasure root (fun n => fractionalError (T n) t) atTop 0 := by
  refine tendstoInMeasure_of_moment (p := 4)
    (fun n => (fractionalError_fourth (T n) t (hTp n)).1) ?_
  have hlim : Tendsto (fun n => 12 * ((T n : ℝ)⁻¹)^2) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.2 hT)).pow 2).const_mul (12 : ℝ)
  exact (tendsto_const_nhds (x := (0 : ℝ))).squeeze hlim
    (fun _ => integral_nonneg fun _ => by positivity)
    (fun n => (fractionalError_fourth (T n) t (hTp n)).2)


section RootedArray

open Ginibre.Dirichlet.DiffusionUniqueness (past)
open Ginibre.Dirichlet.CharacteristicBrownian (coord)
open private rawPast_le completed_setIntegral_eq from Ginibre.Fluct.DiscreteCorrector

/-- Integer-time restriction of the raw joint history on the counted root law. -/
def stepHistory : Filtration ℕ (inferInstance : MeasurableSpace JointPath) where
  seq k := past (X := TaggedCore.Lab) (k : ℝ≥0)
  mono' := fun _i _j h => iSup_mono' fun t =>
    ⟨⟨t.val, Set.mem_Iic.mpr ((Set.mem_Iic.mp t.property).trans (Nat.cast_le.mpr h))⟩, le_rfl⟩
  le' k := rawPast_le k

/-- A deterministic linear projection of each physical martingale step.
Entries outside the active row are zero. -/
def linearRow (T : ℕ → ℝ≥0) (N : ℕ → ℕ) (L : ℕ → ℕ → ℂ →L[ℝ] ℝ)
    (m : JointPath → ℂ) (n k : ℕ) (w : JointPath) : ℝ :=
  if k < N n then (Real.sqrt (T n : ℝ))⁻¹ *
    L n k (m (SegmentLaw.centeredFuture (k : ℝ≥0) w)) else 0

theorem linearRow_zero_of_ge (T : ℕ → ℝ≥0) (N : ℕ → ℕ)
    (L : ℕ → ℕ → ℂ →L[ℝ] ℝ) (m : JointPath → ℂ) {n k : ℕ} (hk : N n ≤ k) :
    linearRow T N L m n k = 0 := by
  funext w
  simp [linearRow, not_lt.mpr hk]

private theorem shiftedStep_measurable {m : JointPath → ℂ}
    (hm : Measurable[past (X := TaggedCore.Lab) 1] m) (k : ℕ) :
    Measurable[stepHistory (k+1)] (fun w => m (SegmentLaw.centeredFuture (k : ℝ≥0) w)) := by
  change Measurable[past (X := TaggedCore.Lab) ((k+1 : ℕ) : ℝ≥0)]
    (fun w => m (SegmentLaw.centeredFuture (k : ℝ≥0) w))
  rw [Nat.cast_succ]
  exact hm.comp (DiscreteCorrector.measurable_centeredFuture_past k 1)

private theorem rooted_rawStep_zero {m : JointPath → ℂ}
    (hm : Measurable[past (X := TaggedCore.Lab) 1] m) (hz : DiscreteCorrector.StepMeanZero m)
    (k : ℕ) (A : Set JointPath) (hA : MeasurableSet[stepHistory k] A) :
    (∫ w in A, m (SegmentLaw.centeredFuture (k : ℝ≥0) w) ∂root) = 0 := by
  have hcomp : MeasurableSet[pairPast (k : ℝ≥0)] A :=
    le_eventuallyMeasurableSpace A (show MeasurableSet[past (X := TaggedCore.Lab) (k : ℝ≥0)] A from hA)
  rw [← completed_setIntegral_eq
    ((shiftedStep_measurable hm k).mono (stepHistory.le (k+1)) le_rfl).stronglyMeasurable
    (stepHistory.le k A hA)]
  exact hz k A hcomp

/-- The actual zero-extended scalar rows are adapted, square-integrable martingale differences. -/
theorem linearRow_martingale {m : JointPath → ℂ}
    (hm : Measurable[past (X := TaggedCore.Lab) 1] m) (hL2 : MemLp m 2 root)
    (hz : DiscreteCorrector.StepMeanZero m) (T : ℕ → ℝ≥0) (N : ℕ → ℕ)
    (L : ℕ → ℕ → ℂ →L[ℝ] ℝ) (n k : ℕ) :
    Measurable[stepHistory (k+1)] (linearRow T N L m n k) ∧
      MemLp (linearRow T N L m n k) 2 root ∧
      root[linearRow T N L m n k | stepHistory k] =ᵐ[root] 0 := by
  by_cases hk : k < N n
  · let z := fun w => m (SegmentLaw.centeredFuture (k : ℝ≥0) w)
    have hrow : linearRow T N L m n k = fun w =>
        (Real.sqrt (T n : ℝ))⁻¹ * L n k (z w) := by
      funext w
      simp [linearRow, hk, z]
    rw [hrow]
    have hzm : Measurable[stepHistory (k+1)] z := shiftedStep_measurable hm k
    have hzL : MemLp z 2 root := hL2.comp_measurePreserving
      (DiscreteCorrector.measurePreserving_centeredFuture k)
    have hi := ((L n k).comp_memLp' hzL).const_mul (Real.sqrt (T n : ℝ))⁻¹
    refine ⟨((L n k).continuous.measurable.comp hzm).const_mul _, hi, ?_⟩
    apply EventuallyEq.symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (stepHistory.le k)
      (hi.integrable (by norm_num)) (fun _ _ _ => (integrable_zero _ _ _).integrableOn) ?_
      stronglyMeasurable_zero.aestronglyMeasurable
    intro A hA _
    have h := (L n k).integral_comp_comm
      ((hzL.integrable (by norm_num)).integrableOn (s := A))
    change (∫ w in A, (0 : ℝ) ∂root) =
      ∫ w in A, (Real.sqrt (T n : ℝ))⁻¹ * L n k (z w) ∂root
    rw [integral_zero, integral_const_mul, h]
    change 0 = _ * L n k (∫ w in A, m (SegmentLaw.centeredFuture (k : ℝ≥0) w) ∂root)
    rw [rooted_rawStep_zero hm hz k A hA, map_zero, mul_zero]
  · rw [linearRow_zero_of_ge T N L m (Nat.le_of_not_gt hk)]
    exact ⟨measurable_const, MemLp.zero, condExp_zero.eventuallyEq⟩

/-- Expected Lindeberg on the pinned law for uniformly bounded row projections. -/
theorem linearRow_expectedLindeberg {m : JointPath → ℂ}
    (hm : Measurable[past (X := TaggedCore.Lab) 1] m) (hL2 : MemLp m 2 root)
    {T : ℕ → ℝ≥0} (hTp : ∀ n, 0 < T n) (hT : Tendsto T atTop atTop) (R : ℝ≥0)
    (L : ℕ → ℕ → ℂ →L[ℝ] ℝ) {C : ℝ} (hC : 0 < C) (hL : ∀ n k, ‖L n k‖ ≤ C) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ∑ k ∈ Finset.range (floorClock (T n) R),
      ∫ w, ({x | ε < |linearRow T (fun n => floorClock (T n) R) L m n k x|} : Set JointPath).indicator
        (fun x => (linearRow T (fun n => floorClock (T n) R) L m n k x)^2) w ∂root)
      atTop (𝓝 0) := by
  let N n := floorClock (T n) R
  apply expectedLindeberg_of_stationary_bound (N := N) (a := linearRow T N L m)
    hL2 (hm.mono (rawPast_le _) le_rfl)
    (fun k : ℕ => DiscreteCorrector.measurePreserving_centeredFuture (k : ℝ≥0))
    (fun n => NNReal.coe_pos.2 (hTp n)) (NNReal.tendsto_coe_atTop.2 hT) hC
    (fun n => floorClock_le (T n) R)
  · intro n k
    by_cases hk : k < N n
    · have hzm := (shiftedStep_measurable hm k).mono (stepHistory.le (k+1)) le_rfl
      have he : linearRow T N L m n k = fun w => (Real.sqrt (T n : ℝ))⁻¹ *
          L n k (m (SegmentLaw.centeredFuture (k : ℝ≥0) w)) := by
        funext w
        simp [linearRow, hk]
      rw [he]
      exact ((L n k).continuous.measurable.comp hzm).const_mul (Real.sqrt (T n : ℝ))⁻¹
    · rw [linearRow_zero_of_ge T N L m (Nat.le_of_not_gt hk)]
      exact measurable_const
  · intro n k w
    by_cases hk : k < N n
    · simp only [linearRow, ite_eq_left hk, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      rw [← div_eq_inv_mul]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      rw [← Real.norm_eq_abs]
      exact ((L n k).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hL n k) (norm_nonneg _))
    · simp only [linearRow, ite_eq_right hk, abs_zero]
      positivity

end RootedArray


/-- The contribution of the integer-time step approximation to an observation error. -/
def integerError (m : JointPath → ℂ) (T t : ℝ≥0) (w : JointPath) : ℂ :=
  (Real.sqrt (T : ℝ))⁻¹ • (X (floorClock T t : ℝ≥0) w - X 0 w -
    ∑ k ∈ Finset.range (floorClock T t), m (SegmentLaw.centeredFuture (k : ℝ≥0) w))

/-- The pinned discrete approximation controls the integer endpoint also along real clock sequences. -/
theorem integerError_tendsto {m : JointPath → ℂ} (hm : MemLp m 2 root)
    (hstep : DiscreteCorrector.StepError m) {T : ℕ → ℝ≥0}
    (hTp : ∀ n, 0 < T n) (hT : Tendsto T atTop atTop) (t : ℝ≥0) :
    TendstoInMeasure root (fun n => integerError m (T n) t) atTop 0 := by
  let j (n : ℕ) := floorClock (T n) t
  let err (p : ℕ) (w : JointPath) := X (p : ℝ≥0) w - X 0 w -
    ∑ k ∈ Finset.range p, m (SegmentLaw.centeredFuture (k : ℝ≥0) w)
  have hmj (p : ℕ) : MemLp (err p) 2 root := by
    have hs (k : ℕ) : MemLp (fun w => m (SegmentLaw.centeredFuture (k : ℝ≥0) w)) 2 root :=
      hm.comp_measurePreserving (DiscreteCorrector.measurePreserving_centeredFuture k)
    exact (DiscreteCorrector.physicalDisp_memLp p).sub
      (memLp_finsetSum (Finset.range p) fun k _ => hs k)
  have hi (n : ℕ) : Integrable (fun w => ‖integerError m (T n) t w‖^2) root := by
    exact (memLp_two_iff_integrable_sq_norm
      ((hmj (j n)).const_smul ((Real.sqrt (T n : ℝ))⁻¹)).aestronglyMeasurable).mp
      ((hmj (j n)).const_smul ((Real.sqrt (T n : ℝ))⁻¹))
  refine tendstoInMeasure_of_moment (p := 2) hi ?_
  by_cases ht : t = 0
  · subst t
    simp [integerError, floorClock]
  have hJ : Tendsto j atTop atTop := floorClock_tendsto hT (pos_iff_ne_zero.mpr ht)
  have heq := (floorClock_div_tendsto hT t).mul (hstep.comp hJ)
  rw [mul_zero] at heq
  apply heq.congr'
  filter_upwards [hJ.eventually (eventually_gt_atTop 0)] with n hjn
  have hTn : 0 < (T n : ℝ) := NNReal.coe_pos.2 (hTp n)
  have hj0 : (j n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hjn)
  change (j n : ℝ) / (T n : ℝ) * ((j n : ℝ)⁻¹ * ∫ w, ‖err (j n) w‖^2 ∂root) = _
  have he (w : JointPath) : ‖integerError m (T n) t w‖^2 =
      (T n : ℝ)⁻¹ * ‖err (j n) w‖^2 := by
    change ‖(Real.sqrt (T n : ℝ))⁻¹ • err (j n) w‖^2 = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt hTn.le]
  simp_rw [he, integral_const_mul]
  field_simp [hTn.ne', hj0]


section ConditionalCovariance

open Ginibre.Dirichlet.DiffusionUniqueness (past)
open Ginibre.Dirichlet.CharacteristicBrownian (coord)
open private completed_setIntegral_eq raw_eval from Ginibre.Fluct.DiscreteCorrector

/-- Conditional covariance information supplied with the pinned discrete step witness. -/
def StepCovariance (m : JointPath → ℂ) (c : Fin 2 × Fin 2 → Conf → ℝ) : Prop :=
  ∀ ij, Measurable (c ij) ∧ Integrable (c ij) palmLaw ∧
    (∫ η, c ij η ∂palmLaw) = squareMatrixEntry ij ∧
    ∀ k : ℕ, ∀ A : Set JointPath, MeasurableSet[pairPast (k : ℝ≥0)] A →
      (∫ w in A, coord ij.1 (m (SegmentLaw.centeredFuture (k : ℝ≥0) w)) *
        coord ij.2 (m (SegmentLaw.centeredFuture (k : ℝ≥0) w)) ∂rootCompleted) =
      ∫ w in A, c ij (Y (k : ℝ≥0) w) ∂rootCompleted

/-- Conditional covariance in the raw history used by the array CLT. -/
theorem rawCondCovariance {m : JointPath → ℂ} {c : Fin 2 × Fin 2 → Conf → ℝ}
    (hm : Measurable[past (X := TaggedCore.Lab) 1] m) (hL2 : MemLp m 2 root)
    (hc : StepCovariance m c) (k : ℕ) (ij : Fin 2 × Fin 2) :
    root[(fun w => DiscreteCorrector.coordStep m ij.1 k w *
      DiscreteCorrector.coordStep m ij.2 k w) | stepHistory k] =ᵐ[root]
        fun w => c ij (Y (k : ℝ≥0) w) := by
  let f : JointPath → ℝ := fun w => DiscreteCorrector.coordStep m ij.1 k w *
    DiscreteCorrector.coordStep m ij.2 k w
  let g : JointPath → ℝ := fun w => c ij (Y (k : ℝ≥0) w)
  have fL (i : Fin 2) : MemLp (DiscreteCorrector.coordStep m i k) 2 root :=
    (DiscreteCorrector.coord_memLp i hL2).comp_measurePreserving
      (DiscreteCorrector.measurePreserving_centeredFuture k)
  have hf : Integrable f root := (fL ij.1).integrable_mul (fL ij.2)
  have hg : Integrable g root :=
    (DiscreteCorrector.measurePreserving_Y k).integrable_comp_of_integrable (hc ij).2.1
  have hgm : Measurable[stepHistory k] g := by
    change Measurable[past (X := TaggedCore.Lab) (k : ℝ≥0)]
      (fun w => c ij ((w (k : ℝ≥0)).2))
    exact (hc ij).1.comp (raw_eval (show (k : ℝ≥0) ≤ (k : ℝ≥0) from le_rfl)).snd
  have hzm := (shiftedStep_measurable hm k).mono (stepHistory.le (k+1)) le_rfl
  have hfm : Measurable f :=
    ((Ginibre.Dirichlet.CharacteristicBrownian.measurable_coord ij.1).comp hzm).mul
      ((Ginibre.Dirichlet.CharacteristicBrownian.measurable_coord ij.2).comp hzm)
  change root[f | stepHistory k] =ᵐ[root] g
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (stepHistory.le k) hf
    (fun _ _ _ => hg.integrableOn) ?_ hgm.stronglyMeasurable.aestronglyMeasurable
  intro A hA _
  have hcomp : MeasurableSet[pairPast (k : ℝ≥0)] A :=
    le_eventuallyMeasurableSpace A (show MeasurableSet[past (X := TaggedCore.Lab) (k : ℝ≥0)] A from hA)
  have ha : MeasurableSet A := stepHistory.le k A hA
  change (∫ w in A, g w ∂root) = ∫ w in A, f w ∂root
  rw [← completed_setIntegral_eq (hgm.mono (stepHistory.le k) le_rfl).stronglyMeasurable ha,
    ← completed_setIntegral_eq hfm.stronglyMeasurable ha]
  exact ((hc ij).2.2.2 k A hcomp).symm

/-- Contracting the raw covariance matrix gives the conditional square of a scalar step. -/
theorem rawCondLinearSquare {m : JointPath → ℂ} {c : Fin 2 × Fin 2 → Conf → ℝ}
    (hm : Measurable[past (X := TaggedCore.Lab) 1] m) (hL2 : MemLp m 2 root)
    (hc : StepCovariance m c) (k : ℕ) (b : Fin 2 → ℝ) :
    root[(fun w => (∑ i, b i * DiscreteCorrector.coordStep m i k w)^2) | stepHistory k] =ᵐ[root]
      fun w => ∑ ij : Fin 2 × Fin 2, b ij.1 * b ij.2 * c ij (Y (k : ℝ≥0) w) := by
  let f (ij : Fin 2 × Fin 2) (w : JointPath) :=
    DiscreteCorrector.coordStep m ij.1 k w * DiscreteCorrector.coordStep m ij.2 k w
  let a (ij : Fin 2 × Fin 2) := b ij.1 * b ij.2
  have hL (i : Fin 2) : MemLp (DiscreteCorrector.coordStep m i k) 2 root :=
    (DiscreteCorrector.coord_memLp i hL2).comp_measurePreserving
      (DiscreteCorrector.measurePreserving_centeredFuture k)
  have hf (ij : Fin 2 × Fin 2) : Integrable (a ij • f ij) root :=
    ((hL ij.1).integrable_mul (hL ij.2)).smul (a ij)
  have he : (fun w => (∑ i, b i * DiscreteCorrector.coordStep m i k w)^2) =
      ∑ ij : Fin 2 × Fin 2, a ij • f ij := by
    funext w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [pow_two, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [a, f]
    ring
  rw [he]
  refine (condExp_finsetSum (fun ij _ => hf ij) (stepHistory k)).trans ?_
  have hpair (ij : Fin 2 × Fin 2) :
      root[a ij • f ij | stepHistory k] =ᵐ[root]
        fun w => a ij * c ij (Y (k : ℝ≥0) w) :=
    (condExp_smul (a ij) (f ij) (stepHistory k)).trans
      ((rawCondCovariance hm hL2 hc k ij).const_smul (a ij))
  filter_upwards [ae_all_iff.mpr hpair] with w hw
  simp only [Finset.sum_apply, hw, a]

end ConditionalCovariance


/-- Scalar projections of the frozen finite-dimensional limit, before applying Cramér–Wold. -/
def SequentialProjectionFDD : Prop :=
  ∀ (R : ℝ≥0) (h : ∃! W : ProbabilityMeasure (BoxPath R), IsPlanarWiener R W)
    (T : ℕ → ℝ≥0), (∀ n, 0 < T n) → Tendsto T atTop atTop →
    ∀ (k : ℕ) (t : Fin k → TimeBox R) (L : (Fin k → ℂ) →L[ℝ] ℝ),
      Tendsto (fun n => rootProb.map (L ∘ evalArray t ∘ tagScale R (T n))) atTop
        (𝓝 ((Wiener R h).map (L ∘ evalArray t ∘ spatialScale (Real.sqrt d))))

section Projection

private theorem continuous_evaluations {R : ℝ≥0} {k : ℕ} (t : Fin k → TimeBox R) :
    Continuous (evalArray t) :=
  continuous_pi fun i => continuous_eval_const (t i)

private theorem map_map_borel {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] (P : ProbabilityMeasure Ω) {f : Ω → E} {g : E → F}
    (hf : Measurable f) (hg : Measurable g) :
    (P.map f).map g = P.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

private def toEuclidean (k : ℕ) : (Fin k → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin k) :=
  (WithLp.linearEquiv 2 ℝ (Fin k → ℂ)).symm.toLinearMap.toContinuousLinearMap

private def fromEuclidean (k : ℕ) : EuclideanSpace ℂ (Fin k) →L[ℝ] (Fin k → ℂ) :=
  (WithLp.linearEquiv 2 ℝ (Fin k → ℂ)).toLinearMap.toContinuousLinearMap

/-- The scalar projection criterion is equivalent to the frozen sequential FDD. -/
theorem sequentialFDD_iff_projections : SequentialFDD ↔ SequentialProjectionFDD := by
  constructor
  · intro h R hW T hTp hT k t L
    have hm (n : ℕ) : Measurable (evalArray t ∘ tagScale R (T n)) :=
      (continuous_evaluations t).measurable.comp (measurable_tagScale _ _)
    have hs : Measurable (spatialScale (R := R) (Real.sqrt d)) := measurable_spatialScale _
    have hW' := (ProbabilityMeasure.continuous_map L.continuous).continuousAt.tendsto.comp
      (h R hW T hTp hT k t)
    change Tendsto (fun n => (rootProb.map (evalArray t ∘ tagScale R (T n))).map L) atTop
      (𝓝 ((((Wiener R hW).map (spatialScale (Real.sqrt d))).map (evalArray t)).map L)) at hW'
    rw [map_map_borel _ hs (continuous_evaluations t).measurable,
      map_map_borel _ ((continuous_evaluations t).measurable.comp hs) L.continuous.measurable] at hW'
    exact hW'.congr fun n => map_map_borel rootProb (hm n) L.continuous.measurable
  · intro h R hW T hTp hT k t
    let P := Wiener R hW
    let f (n : ℕ) := evalArray t ∘ tagScale R (T n)
    let g := evalArray t ∘ spatialScale (Real.sqrt d)
    have hf (n : ℕ) : Measurable (f n) :=
      (continuous_evaluations t).measurable.comp (measurable_tagScale _ _)
    have hg : Measurable g :=
      (continuous_evaluations t).measurable.comp (measurable_spatialScale _)
    let U := toEuclidean k
    let V := fromEuclidean k
    let f' (n : ℕ) := U ∘ f n
    let g' := U ∘ g
    have hf' (n : ℕ) : AEMeasurable (f' n) root := (U.continuous.measurable.comp (hf n)).aemeasurable
    have hg' : AEMeasurable g' (P : Measure _) := (U.continuous.measurable.comp hg).aemeasurable
    have hcw : TendstoInDistribution f' atTop g' (fun _ => root) (P : Measure _) := by
      apply (tendstoInDistribution_iff_tendstoInDistribution_inner hg' hf').2
      intro a
      let L : (Fin k → ℂ) →L[ℝ] ℝ := (innerSL ℝ a).comp U
      have hproj := h R hW T hTp hT k t L
      refine ⟨fun n => ((hf' n).inner aemeasurable_const),
        hg'.inner aemeasurable_const, ?_⟩
      change Tendsto (fun n => rootProb.map (fun w => inner ℝ (f' n w) a)) atTop
        (𝓝 (P.map (fun w => inner ℝ (g' w) a)))
      simpa only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm a,
        f', g', f, g, P, Function.comp_def] using hproj
    have hback := (hcw.continuous_comp V.continuous).tendsto
    change Tendsto (fun n => rootProb.map (V ∘ U ∘ f n)) atTop (𝓝 (P.map (V ∘ U ∘ g))) at hback
    have hVU : (V ∘ U) = id := by
      funext v
      exact (WithLp.linearEquiv 2 ℝ (Fin k → ℂ)).apply_symm_apply v
    simp_rw [← Function.comp_assoc, hVU, id_comp] at hback
    rw [map_map_borel _ (measurable_spatialScale _) (continuous_evaluations t).measurable]
    exact hback

end Projection


private theorem tendstoInMeasure_add_zero {Ω E : Type*}
    [MeasurableSpace Ω] [SeminormedAddCommGroup E] {μ : Measure Ω}
    {f g : ℕ → Ω → E}
    (hf : TendstoInMeasure μ f atTop 0) (hg : TendstoInMeasure μ g atTop 0) :
    TendstoInMeasure μ (fun n w => f n w + g n w) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  simp only [Pi.zero_apply, sub_zero] at hf hg ⊢
  intro ε hε
  have hp : 0 < ε / 2 := by positivity
  have hh := (hf (ε/2) hp).add (hg (ε/2) hp)
  simp only [add_zero] at hh
  apply (tendsto_const_nhds (x := (0 : ℝ≥0∞))).squeeze hh (fun _ => zero_le) ?_
  intro n
  refine (measure_mono (t := {w | ε/2 ≤ ‖f n w‖} ∪ {w | ε/2 ≤ ‖g n w‖}) ?_).trans
    (measure_union_le _ _)
  intro w hw
  by_contra hc
  have h1 : ‖f n w‖ < ε/2 := lt_of_not_ge fun h => hc (Or.inl h)
  have h2 : ‖g n w‖ < ε/2 := lt_of_not_ge fun h => hc (Or.inr h)
  exact not_lt_of_ge hw ((norm_add_le _ _).trans_lt (by linarith))

private theorem tendstoInMeasure_finite_vector {Ω E ι : Type*}
    [MeasurableSpace Ω] [SeminormedAddCommGroup E] [Fintype ι] {μ : Measure Ω}
    {f : ℕ → Ω → ι → E} (h : ∀ i, TendstoInMeasure μ (fun n w => f n w i) atTop 0) :
    TendstoInMeasure μ f atTop 0 := by
  simp only [tendstoInMeasure_iff_norm, Pi.zero_apply, sub_zero] at h ⊢
  intro ε hε
  have hsum : Tendsto (fun n => ∑ i : ι, μ {w | ε ≤ ‖f n w i‖}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => h i ε hε)
  apply (tendsto_const_nhds (x := (0 : ℝ≥0∞))).squeeze hsum (fun _ => zero_le) ?_
  intro n
  change μ {w | ε ≤ ‖f n w‖} ≤ ∑ i : ι, μ {w | ε ≤ ‖f n w i‖}
  rw [← tsum_fintype (L := SummationFilter.unconditional ι)]
  refine (measure_mono (t := ⋃ i : ι, {w | ε ≤ ‖f n w i‖}) ?_).trans (measure_iUnion_le _)
  intro w hw
  by_contra hc
  exact (not_lt_of_ge hw) ((pi_norm_lt_iff hε).2 fun i =>
    lt_of_not_ge fun hi => hc (mem_iUnion.mpr ⟨i, hi⟩))

/-- The approximating endpoint array from all full steps preceding each observation. -/
def stepArray {R : ℝ≥0} {k : ℕ} (m : JointPath → ℂ) (T : ℝ≥0) (t : Fin k → TimeBox R)
    (w : JointPath) (i : Fin k) : ℂ :=
  (Real.sqrt (T : ℝ))⁻¹ • ∑ l ∈ Finset.range (floorClock T (t i).val),
    m (SegmentLaw.centeredFuture (l : ℝ≥0) w)

/-- The whole physical evaluation array differs from its step array by a term vanishing in probability. -/
theorem stepArray_error {m : JointPath → ℂ} (hm : MemLp m 2 root)
    (hstep : DiscreteCorrector.StepError m) {T : ℕ → ℝ≥0}
    (hTp : ∀ n, 0 < T n) (hT : Tendsto T atTop atTop) {R : ℝ≥0} {k : ℕ}
    (t : Fin k → TimeBox R) :
    TendstoInMeasure root (fun n w =>
      evalArray t (tagScale R (T n) w) - stepArray m (T n) t w) atTop 0 := by
  apply tendstoInMeasure_finite_vector
  intro i
  refine (tendstoInMeasure_add_zero (fractionalError_tendsto hTp hT (t i).val)
    (integerError_tendsto hm hstep hTp hT (t i).val)).congr_left ?_
  intro n
  apply Eventually.of_forall
  intro w
  unfold fractionalError integerError stepArray evalArray
  change _ = ((Real.sqrt (T n : ℝ))⁻¹ • (X (T n * (t i).val) w - X 0 w)) - _
  dsimp only
  rw [← smul_add, ← smul_sub]
  congr 1
  abel


section StepLimitReduction

open Ginibre.Dirichlet.DiffusionUniqueness (past)
open private rawPast_le from Ginibre.Fluct.DiscreteCorrector

/-- The raw step witness and all of its covariance data from StepApproximation. -/
def PhysicalStepWitness (m : JointPath → ℂ) : Prop :=
  Measurable[past (X := TaggedCore.Lab) 1] m ∧ MemLp m 2 root ∧
    DiscreteCorrector.StepMeanZero m ∧ DiscreteCorrector.StepError m ∧
    ∃ c, StepCovariance m c

theorem exists_physicalStepWitness : ∃ m, PhysicalStepWitness m := ginInf_stepApproximation

theorem stepArray_measurable {m : JointPath → ℂ}
    (hm : Measurable[past (X := TaggedCore.Lab) 1] m) (T : ℝ≥0) {R : ℝ≥0} {k : ℕ}
    (t : Fin k → TimeBox R) :
    Measurable (stepArray m T t) := by
  have hm' := hm.mono (rawPast_le 1) le_rfl
  refine measurable_pi_iff.2 fun i => ?_
  change Measurable (fun w => (Real.sqrt (T : ℝ))⁻¹ • ∑ l ∈ Finset.range (floorClock T (t i).val),
    m (SegmentLaw.centeredFuture (l : ℝ≥0) w))
  have hs : Measurable (fun w => ∑ l ∈ Finset.range (floorClock T (t i).val),
      m (SegmentLaw.centeredFuture (l : ℝ≥0) w)) :=
    Finset.measurable_sum _ fun l _ => hm'.comp (SegmentLaw.measurable_centeredFuture _)
  exact hs.const_smul ((Real.sqrt (T : ℝ))⁻¹ : ℝ)

/-- The remaining weak-convergence task for the martingale sums at the given observation times. -/
def SequentialStepFDD : Prop :=
  ∃ m, PhysicalStepWitness m ∧
    ∀ (R : ℝ≥0) (h : ∃! W : ProbabilityMeasure (BoxPath R), IsPlanarWiener R W)
      (T : ℕ → ℝ≥0), (∀ n, 0 < T n) → Tendsto T atTop atTop →
        ∀ (k : ℕ) (t : Fin k → TimeBox R),
          Tendsto (fun n => rootProb.map (stepArray m (T n) t)) atTop
            (𝓝 (((Wiener R h).map (spatialScale (Real.sqrt d))).map (evalArray t)))

private theorem law_limit_iff_of_difference {Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (P : ProbabilityMeasure Ω) (Q : ProbabilityMeasure Ω') {f g : ℕ → Ω → E} {Z : Ω' → E}
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n)) (hz : Measurable Z)
    (h : TendstoInMeasure (P : Measure Ω) (fun n w => g n w - f n w) atTop 0) :
    Tendsto (fun n => P.map (f n)) atTop (𝓝 (Q.map Z)) ↔
      Tendsto (fun n => P.map (g n)) atTop (𝓝 (Q.map Z)) := by
  have hrev : TendstoInMeasure (P : Measure Ω) (fun n w => f n w - g n w) atTop 0 := by
    rw [tendstoInMeasure_iff_norm] at h ⊢
    simpa only [Pi.zero_apply, sub_zero, norm_sub_rev (g _ _) (f _ _)] using h
  constructor
  · intro hF
    have hdist : TendstoInDistribution f atTop Z (fun _ => (P : Measure Ω)) (Q : Measure Ω') :=
      ⟨fun n => (hf n).aemeasurable, hz.aemeasurable, hF⟩
    exact (tendstoInDistribution_of_tendstoInMeasure_sub g Z hdist h
      (fun n => (hg n).aemeasurable)).tendsto
  · intro hG
    have hdist : TendstoInDistribution g atTop Z (fun _ => (P : Measure Ω)) (Q : Measure Ω') :=
      ⟨fun n => (hg n).aemeasurable, hz.aemeasurable, hG⟩
    exact (tendstoInDistribution_of_tendstoInMeasure_sub f Z hdist hrev
      (fun n => (hf n).aemeasurable)).tendsto

private theorem step_comparison {m : JointPath → ℂ} (hm : PhysicalStepWitness m)
    (R : ℝ≥0) (h : ∃! W : ProbabilityMeasure (BoxPath R), IsPlanarWiener R W)
    (T : ℕ → ℝ≥0) (hTp : ∀ n, 0 < T n) (hT : Tendsto T atTop atTop)
    (k : ℕ) (t : Fin k → TimeBox R) :
    Tendsto (fun n => rootProb.map (stepArray m (T n) t)) atTop
      (𝓝 (((Wiener R h).map (spatialScale (Real.sqrt d))).map (evalArray t))) ↔
    Tendsto (fun n => rootProb.map (evalArray t ∘ tagScale R (T n))) atTop
      (𝓝 (((Wiener R h).map (spatialScale (Real.sqrt d))).map (evalArray t))) := by
  have hsp : Measurable (spatialScale (R := R) (Real.sqrt d)) := measurable_spatialScale _
  rw [map_map_borel _ hsp (continuous_evaluations t).measurable]
  exact law_limit_iff_of_difference rootProb (Wiener R h)
    (fun n => stepArray_measurable hm.1 (T n) t)
    (fun n => (continuous_evaluations t).measurable.comp (measurable_tagScale _ _))
    ((continuous_evaluations t).measurable.comp hsp)
    (stepArray_error hm.2.1 hm.2.2.2.1 hTp hT t)

/-- Slutsky's theorem reduces the frozen sequential FDD to the martingale step laws. -/
theorem sequentialFDD_iff_step : SequentialFDD ↔ SequentialStepFDD := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exists_physicalStepWitness
    exact ⟨m, hm, fun R hW T hTp hT k t =>
      (step_comparison hm R hW T hTp hT k t).2 (h R hW T hTp hT k t)⟩
  · rintro ⟨m, hm, h⟩ R hW T hTp hT k t
    exact (step_comparison hm R hW T hTp hT k t).1 (h R hW T hTp hT k t)

end StepLimitReduction


/-- Two endpoint projections overlap on the shorter microscopic prefix. -/
theorem sum_prefix_products {ι : Type*} [Fintype ι] (N : ℕ) (j : ι → ℕ)
    (hj : ∀ i, j i ≤ N) (a b : ι → ℝ) (f : ℕ → ℝ) :
    (∑ l ∈ Finset.range N,
      (∑ i, if l < j i then a i else 0) * (∑ i, if l < j i then b i else 0) * f l) =
      ∑ i, ∑ i', (a i * b i') * ∑ l ∈ Finset.range (min (j i) (j i')), f l := by
  simp_rw [Finset.sum_mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  have hr : (Finset.range N).filter (fun l => l < min (j i) (j i')) =
      Finset.range (min (j i) (j i')) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le ((min_le_left _ _).trans (hj i)), h⟩⟩
  calc
    _ = ∑ l ∈ Finset.range N, if l < min (j i) (j i') then (a i * b i') * f l else 0 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h : l < j i <;> by_cases h' : l < j i' <;> simp [h, h', lt_min_iff]
    _ = _ := by rw [← Finset.sum_filter, hr, Finset.mul_sum]


private theorem integral_abs_finsetSum_tendsto {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → ℕ → Ω → ℝ}
    (hfi : ∀ i ∈ s, ∀ n, Integrable (f i n) μ)
    (hf : ∀ i ∈ s, Tendsto (fun n => ∫ w, |f i n w| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, |∑ i ∈ s, f i n w| ∂μ) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => ∑ i ∈ s, ∫ w, |f i n w| ∂μ) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum s hf
  apply (tendsto_const_nhds (x := (0 : ℝ))).squeeze hu
    (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro n
  change (∫ w, |∑ i ∈ s, f i n w| ∂μ) ≤ ∑ i ∈ s, ∫ w, |f i n w| ∂μ
  rw [← integral_finsetSum s (fun i hi => (hfi i hi n).abs)]
  have hi := integrable_finsetSum s (fun i hi => hfi i hi n)
  have hj := integrable_finsetSum s (fun i hi => (hfi i hi n).abs)
  exact integral_mono hi.abs hj fun w => Finset.abs_sum_le_sum_abs (fun i => f i n w) s

/-- The deterministic coefficient of each coordinate of a step in a scalar test of the endpoints. -/
def prefixWeight {k : ℕ} (T : ℝ≥0) (t : Fin k → ℝ≥0) (a : Fin k → Fin 2 → ℝ)
    (l : ℕ) (j : Fin 2) : ℝ :=
  ∑ i, if l < floorClock T (t i) then a i j else 0

/-- The integrated conditional covariance after expanding a scalar projection into endpoint pairs. -/
def weightedCovariance {k : ℕ} (c : Fin 2 × Fin 2 → Conf → ℝ)
    (T : ℝ≥0) (t : Fin k → ℝ≥0) (a : Fin k → Fin 2 → ℝ) (w : JointPath) : ℝ :=
  ∑ ij : Fin 2 × Fin 2, ∑ i : Fin k, ∑ i' : Fin k,
    (a i ij.1 * a i' ij.2) * ((T : ℝ)⁻¹ *
        ∑ l ∈ Finset.range (floorClock T (min (t i) (t i'))), c ij (Y (l : ℝ≥0) w))

/-- The limiting scalar rate associated with the overlapping endpoint tests. -/
def weightedCovarianceLimit {k : ℕ} (t : Fin k → ℝ≥0) (a : Fin k → Fin 2 → ℝ) : ℝ :=
  ∑ ij : Fin 2 × Fin 2, ∑ i : Fin k, ∑ i' : Fin k,
    (a i ij.1 * a i' ij.2) * ((min (t i) (t i') : ℝ≥0) : ℝ) * squareMatrixEntry ij

/-- The deterministic expression for the candidate variance converges in L¹. -/
theorem weightedCovariance_tendsto {m : JointPath → ℂ} {c : Fin 2 × Fin 2 → Conf → ℝ}
    (hc : StepCovariance m c) {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop)
    {k : ℕ} (t : Fin k → ℝ≥0) (a : Fin k → Fin 2 → ℝ) :
    Tendsto (fun n => ∫ w, |weightedCovariance c (T n) t a w - weightedCovarianceLimit t a| ∂root)
      atTop (𝓝 0) := by
  let ε (ij : Fin 2 × Fin 2) (i i' : Fin k) (n : ℕ) (w : JointPath) :=
    (a i ij.1 * a i' ij.2) *
      ((T n : ℝ)⁻¹ * (∑ l ∈ Finset.range (floorClock (T n) (min (t i) (t i'))), c ij (Y (l : ℝ≥0) w)) -
        ((min (t i) (t i') : ℝ≥0) : ℝ) * squareMatrixEntry ij)
  have he (n : ℕ) (w : JointPath) :
      weightedCovariance c (T n) t a w - weightedCovarianceLimit t a =
        ∑ ij, ∑ i, ∑ i', ε ij i i' n w := by
    unfold weightedCovariance weightedCovarianceLimit
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ij _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun i' _ => ?_
    unfold ε
    ring
  have hi (ij : Fin 2 × Fin 2) (i i' : Fin k) (n : ℕ) :
      Integrable (ε ij i i' n) root := by
    let j := floorClock (T n) (min (t i) (t i'))
    have hf (l : ℕ) : Integrable (fun w => c ij (Y (l : ℝ≥0) w)) root :=
      (DiscreteCorrector.measurePreserving_Y l).integrable_comp_of_integrable (hc ij).2.1
    have hs : Integrable (fun w => ∑ l ∈ Finset.range j, c ij (Y (l : ℝ≥0) w)) root :=
      integrable_finsetSum (Finset.range j) (fun l _ => hf l)
    exact ((hs.const_mul _).sub (integrable_const _)).const_mul _
  have ht (ij : Fin 2 × Fin 2) (i i' : Fin k) :
      Tendsto (fun n => ∫ w, |ε ij i i' n w| ∂root) atTop (𝓝 0) := by
    have h := tendsto_scaled_prefix (hc ij).1 (hc ij).2.1 hT (min (t i) (t i'))
    rw [(hc ij).2.2.1] at h
    simp only [ε, abs_mul, integral_const_mul]
    simpa only [abs_mul, mul_zero] using h.const_mul |a i ij.1 * a i' ij.2|
  simp_rw [he]
  refine integral_abs_finsetSum_tendsto Finset.univ (fun ij _ n => ?_) (fun ij _ => ?_)
  · exact integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun i' _ => hi ij i i' n
  · refine integral_abs_finsetSum_tendsto Finset.univ (fun i _ n => ?_) (fun i _ => ?_)
    · exact integrable_finsetSum Finset.univ fun i' _ => hi ij i i' n
    · exact integral_abs_finsetSum_tendsto Finset.univ (fun i' _ => hi ij i i') (fun i' _ => ht ij i i')


private theorem floorClock_min (T a b : ℝ≥0) :
    floorClock T (min a b) = min (floorClock T a) (floorClock T b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (floorClock_mono T h)]
  · rw [min_eq_right h, min_eq_right (floorClock_mono T h)]

/-- The candidate variance is precisely the sum of the weighted covariance rows. -/
theorem weightedCovariance_eq_sum {k : ℕ} (c : Fin 2 × Fin 2 → Conf → ℝ)
    (T R : ℝ≥0) (t : Fin k → ℝ≥0) (ht : ∀ i, t i ≤ R) (a : Fin k → Fin 2 → ℝ)
    (w : JointPath) :
    weightedCovariance c T t a w =
      ∑ l ∈ Finset.range (floorClock T R),
        (T : ℝ)⁻¹ * ∑ ij : Fin 2 × Fin 2, prefixWeight T t a l ij.1 *
          prefixWeight T t a l ij.2 * c ij (Y (l : ℝ≥0) w) := by
  let N := floorClock T R
  let f (ij : Fin 2 × Fin 2) (l : ℕ) := c ij (Y (l : ℝ≥0) w)
  have hs (ij : Fin 2 × Fin 2) :=
    sum_prefix_products N (fun i => floorClock T (t i)) (fun i => floorClock_mono T (ht i))
      (fun i => a i ij.1) (fun i => a i ij.2) (f ij)
  calc
    _ = ∑ ij : Fin 2 × Fin 2, (T : ℝ)⁻¹ * ∑ i : Fin k, ∑ i' : Fin k,
        (a i ij.1 * a i' ij.2) * ∑ l ∈ Finset.range
          (min (floorClock T (t i)) (floorClock T (t i'))), f ij l := by
      unfold weightedCovariance
      refine Finset.sum_congr rfl fun ij _ => ?_
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [floorClock_min]
      simp only [f]
      ring
    _ = ∑ ij : Fin 2 × Fin 2, (T : ℝ)⁻¹ * ∑ l ∈ Finset.range N,
        prefixWeight T t a l ij.1 * prefixWeight T t a l ij.2 * f ij l := by
      simp_rw [← hs, prefixWeight]
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]


open Ginibre.Dirichlet.DiffusionUniqueness (past)

private def planarTest (b : Fin 2 → ℝ) : ℂ →L[ℝ] ℝ :=
  ∑ i, b i • DiscreteCorrector.coordinate i

private theorem planarTest_apply (b : Fin 2 → ℝ) (z : ℂ) :
    planarTest b z = ∑ i, b i * Ginibre.Dirichlet.CharacteristicBrownian.coord i z := by
  simp [planarTest, DiscreteCorrector.coordinate_apply, smul_eq_mul]

/-- Scalar array corresponding to a linear combination of the endpoint coordinates. -/
def endpointRow {k : ℕ} (m : JointPath → ℂ) (T : ℕ → ℝ≥0) (R : ℝ≥0)
    (t : Fin k → ℝ≥0) (a : Fin k → Fin 2 → ℝ) : ℕ → ℕ → JointPath → ℝ :=
  linearRow T (fun n => floorClock (T n) R) (fun n l => planarTest (prefixWeight (T n) t a l)) m

/-- The actual predictable conditional variance has the weighted prefix representation. -/
theorem endpointRow_variance {m : JointPath → ℂ} (hm : PhysicalStepWitness m)
    {c : Fin 2 × Fin 2 → Conf → ℝ} (hc : StepCovariance m c)
    (T : ℕ → ℝ≥0) (R : ℝ≥0) {k : ℕ} (t : Fin k → ℝ≥0) (ht : ∀ i, t i ≤ R)
    (a : Fin k → Fin 2 → ℝ) (n : ℕ) :
    (fun w => ∑ l ∈ Finset.range (floorClock (T n) R),
      (root[(fun x => (endpointRow m T R t a n l x)^2) | stepHistory l]) w) =ᵐ[root]
        weightedCovariance c (T n) t a := by
  let N := floorClock (T n) R
  let u := (Real.sqrt (T n : ℝ))⁻¹
  let b l := prefixWeight (T n) t a l
  have h (l : ℕ) (hl : l ∈ Finset.range N) :
      root[(fun w => (endpointRow m T R t a n l w)^2) | stepHistory l] =ᵐ[root]
        fun w => (T n : ℝ)⁻¹ * ∑ ij : Fin 2 × Fin 2, b l ij.1 * b l ij.2 *
          c ij (Y (l : ℝ≥0) w) := by
    have he : endpointRow m T R t a n l = fun w =>
        ∑ i, (u * b l i) * DiscreteCorrector.coordStep m i l w := by
      funext w
      unfold endpointRow linearRow
      rw [ite_eq_left (Finset.mem_range.mp hl), planarTest_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc]
      rfl
    rw [he]
    refine (rawCondLinearSquare hm.1 hm.2.1 hc l (fun i => u * b l i)).trans ?_
    refine Eventually.of_forall fun w => ?_
    have hul : u^2 = (T n : ℝ)⁻¹ := by
      dsimp [u]
      rw [inv_pow, Real.sq_sqrt (T n).coe_nonneg]
    dsimp only
    rw [Finset.mul_sum, ← hul]
    refine Finset.sum_congr rfl fun ij _ => ?_
    ring
  have hall : ∀ᵐ w ∂root, ∀ l : {l // l ∈ Finset.range N},
      (root[(fun x => (endpointRow m T R t a n l x)^2) | stepHistory l]) w =
        (T n : ℝ)⁻¹ * ∑ ij : Fin 2 × Fin 2, b l ij.1 * b l ij.2 * c ij (Y (l.1 : ℝ≥0) w) :=
    ae_all_iff.mpr fun l => h l.1 l.2
  filter_upwards [hall] with w hw
  rw [weightedCovariance_eq_sum c (T n) R t ht a w]
  exact Finset.sum_congr rfl fun l hl => hw ⟨l, hl⟩


private theorem weightedCovariance_integrable {m : JointPath → ℂ} {c : Fin 2 × Fin 2 → Conf → ℝ}
    (hc : StepCovariance m c) {k : ℕ} (T : ℝ≥0) (t : Fin k → ℝ≥0) (a : Fin k → Fin 2 → ℝ) :
    Integrable (weightedCovariance c T t a) root := by
  unfold weightedCovariance
  refine integrable_finsetSum Finset.univ fun ij _ =>
    integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun i' _ => ?_
  have hs : Integrable (fun w => ∑ l ∈ Finset.range (floorClock T (min (t i) (t i'))),
      c ij (Y (l : ℝ≥0) w)) root :=
    integrable_finsetSum (Finset.range _) fun l _ =>
      (DiscreteCorrector.measurePreserving_Y l).integrable_comp_of_integrable (hc ij).2.1
  exact (hs.const_mul ((T : ℝ)⁻¹)).const_mul (a i ij.1 * a i' ij.2)

private theorem weightedCovariance_inProb {m : JointPath → ℂ} {c : Fin 2 × Fin 2 → Conf → ℝ}
    (hc : StepCovariance m c) {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop)
    {k : ℕ} (t : Fin k → ℝ≥0) (a : Fin k → Fin 2 → ℝ) :
    InProb root atTop (fun n => weightedCovariance c (T n) t a) (weightedCovarianceLimit t a) := by
  let f (n : ℕ) (w : JointPath) := weightedCovariance c (T n) t a w - weightedCovarianceLimit t a
  have hm : TendstoInMeasure root f atTop 0 :=
    tendstoInMeasure_of_moment (p := 1) (fun n => by
      simpa only [pow_one, f, Pi.sub_apply] using
        ((weightedCovariance_integrable hc (T n) t a).sub
          (integrable_const (weightedCovarianceLimit t a))).norm)
      (by simpa only [pow_one, Real.norm_eq_abs] using weightedCovariance_tendsto hc hT t a)
  intro ε hε
  have h := (tendstoInMeasure_iff_norm.mp hm) ε hε
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, f] at h
  exact (tendsto_const_nhds (x := (0 : ℝ≥0∞))).squeeze h (fun _ => zero_le)
    (fun n => measure_mono (Set.ofPred_subset_ofPred.mpr fun _ hw => le_of_lt hw))

private theorem planarTest_norm_bound {k : ℕ} (T : ℝ≥0) (t : Fin k → ℝ≥0)
    (a : Fin k → Fin 2 → ℝ) (l : ℕ) :
    ‖planarTest (prefixWeight T t a l)‖ ≤ ∑ j : Fin 2, ∑ i : Fin k, |a i j| := by
  have hweight (j : Fin 2) : |prefixWeight T t a l j| ≤ ∑ i : Fin k, |a i j| := by
    unfold prefixWeight
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun i _ => by
      by_cases hi : l < floorClock T (t i) <;> simp [hi, abs_nonneg]
  have hcoord (j : Fin 2) (z : ℂ) :
      |Ginibre.Dirichlet.CharacteristicBrownian.coord j z| ≤ ‖z‖ := by
    fin_cases j
    · exact Complex.abs_re_le_norm z
    · exact Complex.abs_im_le_norm z
  apply (planarTest (prefixWeight T t a l)).opNorm_le_bound (by positivity)
  intro z
  rw [planarTest_apply, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hweight j) (hcoord j z) (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Each scalar endpoint row has its Gaussian limit with the explicit covariance rate. -/
theorem endpointRow_CLT {m : JointPath → ℂ} (hm : PhysicalStepWitness m)
    {T : ℕ → ℝ≥0} (hTp : ∀ n, 0 < T n) (hT : Tendsto T atTop atTop)
    (R : ℝ≥0) {k : ℕ} (t : Fin k → ℝ≥0) (ht : ∀ i, t i ≤ R) (a : Fin k → Fin 2 → ℝ) :
    Tendsto (fun n => rootProb.map (fun w => ∑ l ∈ Finset.range (floorClock (T n) R),
      endpointRow m T R t a n l w)) atTop
      (𝓝 (⟨gaussianReal 0 (weightedCovarianceLimit t a).toNNReal, inferInstance⟩ :
        ProbabilityMeasure ℝ)) := by
  obtain ⟨c, hc⟩ := hm.2.2.2.2
  let N n := floorClock (T n) R
  let v := weightedCovarianceLimit t a
  let S (n : ℕ) (w : JointPath) :=
    ∑ l ∈ Finset.range (N n), (root[(fun x => (endpointRow m T R t a n l x)^2) | stepHistory l]) w
  have he (n : ℕ) : S n =ᵐ[root] weightedCovariance c (T n) t a :=
    endpointRow_variance hm hc T R t ht a n
  have hnonneg (n : ℕ) : ∀ᵐ w ∂root, 0 ≤ weightedCovariance c (T n) t a w := by
    have hp : ∀ᵐ w ∂root, ∀ l : ℕ,
        0 ≤ root[(fun x => (endpointRow m T R t a n l x)^2) | stepHistory l] w :=
      ae_all_iff.mpr fun l => condExp_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    filter_upwards [hp, he n] with w hw hwe
    rw [← hwe]
    exact Finset.sum_nonneg fun l _ => hw l
  have hv : 0 ≤ v := by
    suffices h : -v ≤ 0 by linarith
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds (weightedCovariance_tendsto hc hT t a)
    intro n
    have hi := ((weightedCovariance_integrable hc (T n) t a).sub (integrable_const v)).abs
    calc
      -v = ∫ _w : JointPath, -v ∂root := by simp
      _ ≤ _ := integral_mono_ae (integrable_const _) hi <|
        (hnonneg n).mono fun w hw => (by
          change -v ≤ |weightedCovariance c (T n) t a w - v|
          simpa only [zero_sub] using (sub_le_sub_right hw v).trans (le_abs_self _))
  refine martingaleArrayCLT root (fun _ => stepHistory) N (endpointRow m T R t a) v hv
    (fun n l => linearRow_martingale hm.1 hm.2.1 hm.2.2.1 _ _ _ n l) ?_ ?_
  · intro ε hε
    apply (weightedCovariance_inProb hc hT t a ε hε).congr
    intro n
    apply measure_congr
    filter_upwards [he n] with w hw
    change (ε < |weightedCovariance c (T n) t a w - v|) =
      (ε < |S n w - v|)
    rw [hw]
  · let C : ℝ := 1 + ∑ j : Fin 2, ∑ i : Fin k, |a i j|
    exact linearRow_expectedLindeberg hm.1 hm.2.1 hTp hT R
      (fun n l => planarTest (prefixWeight (T n) t a l))
      (show 0 < C by unfold C; positivity)
      (fun n l => (planarTest_norm_bound (T n) t a l).trans (by unfold C; linarith))


open Ginibre.Dirichlet.CharacteristicBrownian (coord)

private theorem sum_weighted_row {k : ℕ} (N : ℕ) (j : Fin k → ℕ) (hj : ∀ i, j i ≤ N)
    (a : Fin k → ℝ) (f : ℕ → ℝ) :
    (∑ l ∈ Finset.range N, (∑ i, if l < j i then a i else 0) * f l) =
      ∑ i, a i * ∑ l ∈ Finset.range (j i), f l := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (Finset.range N).filter (· < j i) = Finset.range (j i) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hl => ⟨hl.trans_le (hj i), hl⟩⟩
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter, h, Finset.mul_sum]

/-- Scalar contraction of a finite list of planar endpoints. -/
def coordinateTest {k : ℕ} (a : Fin k → Fin 2 → ℝ) (z : Fin k → ℂ) : ℝ :=
  ∑ i, ∑ j, a i j * coord j (z i)

theorem endpointRow_sum (m : JointPath → ℂ) (T : ℕ → ℝ≥0) {R : ℝ≥0} {k : ℕ}
    (t : Fin k → TimeBox R) (a : Fin k → Fin 2 → ℝ) (n : ℕ) (w : JointPath) :
    (∑ l ∈ Finset.range (floorClock (T n) R), endpointRow m T R (fun i => (t i).val) a n l w) =
      coordinateTest a (stepArray m (T n) t w) := by
  let u := (Real.sqrt (T n : ℝ))⁻¹
  let N := floorClock (T n) R
  let p i := floorClock (T n) (t i).val
  let f (j : Fin 2) (l : ℕ) := DiscreteCorrector.coordStep m j l w
  have hp (i : Fin k) : p i ≤ N := floorClock_mono _ (t i).property.2
  have hex : ∀ l ∈ Finset.range N, endpointRow m T R (fun i => (t i).val) a n l w =
      u * ∑ j, (∑ i, if l < p i then a i j else 0) * f j l := by
    intro l hl
    unfold endpointRow linearRow
    rw [ite_eq_left (Finset.mem_range.mp hl), planarTest_apply]
    rfl
  rw [Finset.sum_congr rfl hex, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [sum_weighted_row N p hp]
  rw [Finset.sum_comm, coordinateTest, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [stepArray, ← DiscreteCorrector.coordinate_apply, map_smul, map_sum, smul_eq_mul]
  simp only [DiscreteCorrector.coordinate_apply, f, DiscreteCorrector.coordStep, p, u]
  ring


private def coordinateTestCLM {k : ℕ} (a : Fin k → Fin 2 → ℝ) : (Fin k → ℂ) →L[ℝ] ℝ :=
  ∑ i, ∑ j, a i j • ((DiscreteCorrector.coordinate j).comp (ContinuousLinearMap.proj i))

private theorem coordinateTestCLM_apply {k : ℕ} (a : Fin k → Fin 2 → ℝ) (z : Fin k → ℂ) :
    coordinateTestCLM a z = coordinateTest a z := by
  simp [coordinateTestCLM, coordinateTest, DiscreteCorrector.coordinate_apply, smul_eq_mul]

theorem exists_coordinateTest_of_clm {k : ℕ} (L : (Fin k → ℂ) →L[ℝ] ℝ) :
    ∃ a : Fin k → Fin 2 → ℝ, ⇑L = coordinateTest a := by
  let e (j : Fin 2) : ℂ := if j = 0 then 1 else Complex.I
  let a (i : Fin k) (j : Fin 2) := L (Pi.single i (e j))
  have hdecomp (z : ℂ) : (∑ j, coord j z • e j) = z := by
    rw [Fin.sum_univ_two]
    change z.re • (1 : ℂ) + z.im • Complex.I = z
    apply Complex.ext <;> simp
  refine ⟨a, funext fun z => ?_⟩
  have hs : (∑ i : Fin k, ∑ j : Fin 2, coord j (z i) • Pi.single i (e j)) = z := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simpa using hdecomp (z i)
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  calc
    L z = L (∑ i : Fin k, ∑ j : Fin 2, coord j (z i) • Pi.single i (e j)) := by rw [hs]
    _ = _ := by simp [map_sum, a, coordinateTest, smul_eq_mul, mul_comm]

private theorem tendstoInMeasure_clm_zero {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    {μ : Measure Ω} {f : ℕ → Ω → E} (h : TendstoInMeasure μ f atTop 0) (L : E →L[ℝ] F) :
    TendstoInMeasure μ (fun n w => L (f n w)) atTop 0 := by
  simp only [tendstoInMeasure_iff_norm, Pi.zero_apply, sub_zero] at h ⊢
  intro ε hε
  have hC : 0 < ‖L‖ + 1 := by positivity
  have hl := h (ε / (‖L‖ + 1)) (div_pos hε hC)
  apply (tendsto_const_nhds (x := (0 : ℝ≥0∞))).squeeze hl (fun _ => zero_le) ?_
  intro n
  apply measure_mono
  intro w hw
  change ε ≤ ‖L (f n w)‖ at hw
  change ε / (‖L‖ + 1) ≤ ‖f n w‖
  apply (div_le_iff₀ hC).2
  exact (hw.trans (L.le_opNorm _)).trans (by
    rw [mul_comm ‖f n w‖]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- All scalar coordinate tests of the actual rescaled tag have the Gaussian limits of the step array. -/
theorem physical_coordinateTest_CLT {T : ℕ → ℝ≥0} (hTp : ∀ n, 0 < T n)
    (hT : Tendsto T atTop atTop) {R : ℝ≥0} {k : ℕ} (t : Fin k → TimeBox R)
    (a : Fin k → Fin 2 → ℝ) :
    Tendsto (fun n => rootProb.map (coordinateTest a ∘ evalArray t ∘ tagScale R (T n))) atTop
      (𝓝 (⟨gaussianReal 0 (weightedCovarianceLimit (fun i => (t i).val) a).toNNReal,
        inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  obtain ⟨m, hm⟩ := exists_physicalStepWitness
  let Q : ProbabilityMeasure ℝ := ⟨gaussianReal 0
    (weightedCovarianceLimit (fun i => (t i).val) a).toNNReal, inferInstance⟩
  let f (n : ℕ) := coordinateTest a ∘ stepArray m (T n) t
  let g (n : ℕ) := coordinateTest a ∘ evalArray t ∘ tagScale R (T n)
  have hL : Measurable (coordinateTest a) := by
    have h := (coordinateTestCLM a).continuous.measurable
    exact (show (⇑(coordinateTestCLM a)) = coordinateTest a from
      funext (coordinateTestCLM_apply a)) ▸ h
  have hG : Tendsto (fun n => rootProb.map (f n)) atTop (𝓝 Q) := by
    apply (endpointRow_CLT hm hTp hT R (fun i => (t i).val) (fun i => (t i).property.2) a).congr
    intro n
    congr 1
    exact funext (endpointRow_sum m T t a n)
  have hM := tendstoInMeasure_clm_zero (stepArray_error hm.2.1 hm.2.2.2.1 hTp hT t)
    (coordinateTestCLM a)
  have hD : TendstoInMeasure root (fun n w => g n w - f n w) atTop 0 :=
    hM.congr_left fun n => Eventually.of_forall fun w => by rw [map_sub]; simp [coordinateTestCLM_apply, g, f]
  have hQ : Q.map id = Q := Subtype.ext Measure.map_id
  change Tendsto (fun n => rootProb.map (g n)) atTop (𝓝 Q)
  rw [← hQ] at hG ⊢
  exact (law_limit_iff_of_difference rootProb Q
    (fun n => hL.comp (stepArray_measurable hm.1 (T n) t))
    (fun n => hL.comp ((continuous_evaluations t).measurable.comp (measurable_tagScale _ _)))
    measurable_id hD).1 hG

/-- Identification of the projected Wiener evaluation laws with the scalar Gaussian limits. -/
def WienerProjectionLaw : Prop :=
  ∀ (R : ℝ≥0) (h : ∃! W : ProbabilityMeasure (BoxPath R), IsPlanarWiener R W)
    (k : ℕ) (t : Fin k → TimeBox R) (a : Fin k → Fin 2 → ℝ),
    (Wiener R h).map (coordinateTest a ∘ evalArray t ∘ spatialScale (Real.sqrt d)) =
      (⟨gaussianReal 0 (weightedCovarianceLimit (fun i => (t i).val) a).toNNReal,
        inferInstance⟩ : ProbabilityMeasure ℝ)

/-- The scalar CLTs give the frozen sequential FDD via the Gaussian identification. -/
theorem sequentialFDD_iff_wienerProjectionLaw : SequentialFDD ↔ WienerProjectionLaw := by
  rw [sequentialFDD_iff_projections]
  constructor
  · intro h R hW k t a
    let T (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1
    have hTp (n : ℕ) : 0 < T n := by positivity
    have hT : Tendsto T atTop atTop := by
      unfold T
      exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ 1 from zero_le))
        (tendsto_natCast_atTop_atTop (R := ℝ≥0))
    have hp := h R hW T hTp hT k t (coordinateTestCLM a)
    simp only [Function.comp_def, coordinateTestCLM_apply] at hp
    exact tendsto_nhds_unique hp (physical_coordinateTest_CLT hTp hT t a)
  · intro h R hW T hTp hT k t L
    obtain ⟨a, he⟩ := exists_coordinateTest_of_clm L
    rw [he, h R hW k t a]
    exact physical_coordinateTest_CLT hTp hT t a

/-- Linear combinations of coordinates of a finite centered Gaussian product. -/
theorem gaussianProduct_map_weightedSum {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (b : ι → ℝ) :
    (Measure.pi fun i => gaussianReal 0 (v i)).map (fun x => ∑ i, b i * x i) =
      gaussianReal 0 (∑ i, (b i ^ 2).toNNReal * v i) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun i => gaussianReal 0 (v i)
  let F (x : ι → ℝ) := ∑ i, b i * x i
  have hF : Measurable F := Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _
  change μ.map F = _
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, integral_map hF.aemeasurable (by fun_prop), charFun_gaussianReal]
  calc
    _ = ∫ x, ∏ i, Complex.exp ((t * b i) * x i * Complex.I) ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      dsimp only
      rw [← Complex.exp_sum]
      congr 1
      simp only [F, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = ∏ i, Complex.exp (-(v i : ℂ) * (t * b i)^2 / 2) := by
      unfold μ
      rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) =>
        Complex.exp ((↑t * ↑(b i)) * ↑x * Complex.I))]
      refine Finset.prod_congr rfl fun i _ => ?_
      simpa [charFun_apply_real, neg_div] using charFun_gaussianReal (μ := 0) (v := v i) (t * b i)
    _ = _ := by
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      simp only [mul_zero, zero_mul, zero_sub]
      rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.coe_toNNReal' (b i ^ 2), max_eq_left (sq_nonneg (b i))]
      push_cast
      ring

/-- Telescoping along an ordered finite grid, including the empty prefix. -/
private theorem sum_gridDifferences {E : Type*} [AddCommGroup E] {N : ℕ}
    (f : Fin (N + 1) → E) (i : Fin (N + 1)) :
    (∑ l : Fin N, if l.val < i.val then f l.succ - f l.castSucc else 0) = f i - f 0 := by
  let v (j : ℕ) := f ⟨min N j, Nat.lt_succ_of_le (min_le_left _ _)⟩
  have he (l : Fin N) : f l.succ - f l.castSucc = v (l.val+1) - v l.val := by
    have hs : l.succ = (⟨min N (l.val + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩ :
        Fin (N+1)) := Fin.ext (min_eq_right (Nat.succ_le_of_lt l.isLt)).symm
    have hc : l.castSucc = (⟨min N l.val, Nat.lt_succ_of_le (min_le_left _ _)⟩ :
        Fin (N+1)) := Fin.ext (min_eq_right l.isLt.le).symm
    simp only [hs, hc, v]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => if l < i.val then v (l+1) - v l else 0)]
  have h : (Finset.range N).filter (fun l => l < i.val) = Finset.range i.val := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le (Nat.le_of_lt_succ i.isLt), h⟩⟩
  rw [← Finset.sum_filter, h, Finset.sum_range_sub]
  simp [v, min_eq_right (Nat.le_of_lt_succ i.isLt)]

/-- Covariance of a finite grid projection, computed by overlap of prefixes. -/
private theorem gridVariance {R : ℝ≥0} {N k : ℕ} (u : Fin (N+1) → TimeBox R)
    (hu : Monotone u) (hu0 : (u 0).val = 0) (j : Fin k → Fin (N+1))
    (a : Fin k → Fin 2 → ℝ) :
    (∑ lj : Fin N × Fin 2,
          (Real.sqrt d * (∑ i, if lj.1.val < (j i).val then a i lj.2 else 0)) ^ 2 *
          (((u lj.1.succ).val - (u lj.1.castSucc).val : ℝ≥0) : ℝ)) =
      weightedCovarianceLimit (fun i => (u (j i)).val) a := by
  have hd : 0 ≤ d := Ginibre.Static.DS0.dCoef_nonneg
  let Δ (l : ℕ) : ℝ := if h : l < N then
    ((u (⟨l,h⟩ : Fin N).succ).val : ℝ) - ((u (⟨l,h⟩ : Fin N).castSucc).val : ℝ) else 0
  have hΔ (l : Fin N) :
      (((u l.succ).val - (u l.castSucc).val : ℝ≥0) : ℝ) = Δ l.val := by
    rw [NNReal.coe_sub (hu (by exact Nat.le_succ _))]
    unfold Δ
    rw [dite_eq_left l.isLt]
  have hprefix (i : Fin (N+1)) : ∑ l ∈ Finset.range i.val, Δ l = (u i).val := by
    have he := sum_gridDifferences (fun l => ((u l).val : ℝ)) i
    simp only [hu0, NNReal.coe_zero, sub_zero] at he
    have hΔ' (l : Fin N) :
        ((u l.succ).val : ℝ) - ((u l.castSucc).val : ℝ) = Δ l.val := by
      rw [← NNReal.coe_sub (hu (by exact Nat.le_succ _))]
      exact hΔ l
    simp_rw [hΔ'] at he
    rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => if l < i.val then Δ l else 0),
      ← Finset.sum_filter] at he
    have hf : (Finset.range N).filter (fun l => l < i.val) = Finset.range i.val := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun h => ⟨h.trans_le (Nat.le_of_lt_succ i.isLt), h⟩⟩
    rwa [hf] at he
  have hoverlap (i i' : Fin k) :
      ∑ l ∈ Finset.range (min (j i).val (j i').val), Δ l =
        ((min (u (j i)).val (u (j i')).val : ℝ≥0) : ℝ) := by
    rcases le_total (j i) (j i') with h | h
    · rw [min_eq_left (show (j i).val ≤ (j i').val from h),
        min_eq_left (show (u (j i)).val ≤ (u (j i')).val from hu h), hprefix]
    · rw [min_eq_right (show (j i').val ≤ (j i).val from h),
        min_eq_right (show (u (j i')).val ≤ (u (j i)).val from hu h), hprefix]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ = ∑ s : Fin 2, d * (∑ l ∈ Finset.range N,
        (∑ i, if l < (j i).val then a i s else 0) *
        (∑ i, if l < (j i).val then a i s else 0) * Δ l) := by
      apply Finset.sum_congr rfl
      intro s _
      simp_rw [hΔ, mul_pow, Real.sq_sqrt hd, pow_two]
      let c (l : ℕ) := ∑ i, if l < (j i).val then a i s else 0
      change (∑ l : Fin N, d * (c l.val * c l.val) * Δ l.val) =
        d * ∑ l ∈ Finset.range N, c l * c l * Δ l
      rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => d * (c l * c l) * Δ l), Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ s : Fin 2, d * ∑ i, ∑ i',
        (a i s * a i' s) * (∑ l ∈ Finset.range (min (j i).val (j i').val), Δ l) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [sum_prefix_products N (fun i => (j i).val) (fun i => Nat.le_of_lt_succ (j i).isLt)]
    _ = _ := by
      unfold weightedCovarianceLimit
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp_rw [hoverlap, Finset.mul_sum]
      rw [Finset.sum_eq_single s]
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
        simp [squareMatrixEntry]
        ring
      · intro s' _ hs'
        simp [squareMatrixEntry, Ne.symm hs']
      · simp

/-- The Gaussian law of each real linear projection of the pinned, scaled Wiener evaluations. -/
theorem wienerProjectionLaw : WienerProjectionLaw := by
  classical
  intro R h k t a
  let S := insert (⟨0, zero_le, zero_le⟩ : TimeBox R) (Finset.univ.image t)
  have hz : (⟨0, zero_le, zero_le⟩ : TimeBox R) ∈ S := Finset.mem_insert_self _ _
  obtain ⟨N,hN⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.Nonempty.card_ne_zero ⟨_, hz⟩)
  let e : Fin (N+1) ≃o S := S.orderIsoOfFin hN
  let u : Fin (N+1) → TimeBox R := fun i => (e i).val
  have hu : Monotone u := fun _ _ hij => e.monotone hij
  have hu0 : (u 0).val = 0 := by
    have hle := hu (show (0 : Fin (N+1)) ≤ e.symm ⟨_, hz⟩ from Fin.zero_le _)
    change (u 0).val ≤ (e (e.symm ⟨_, hz⟩)).val.val at hle
    exact le_antisymm (by simpa only [OrderIso.apply_symm_apply] using hle) zero_le
  let j (i : Fin k) : Fin (N+1) :=
    e.symm ⟨t i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem t (Finset.mem_univ i))⟩
  have hj (i : Fin k) : u (j i) = t i := by simp [u, j]
  let b (l : Fin N × Fin 2) : ℝ :=
    Real.sqrt d * ∑ i, if l.1.val < (j i).val then a i l.2 else 0
  let v (l : Fin N × Fin 2) : ℝ≥0 := (u l.1.succ).val - (u l.1.castSucc).val
  let F (x : Fin N × Fin 2 → ℝ) : ℝ := ∑ l, b l * x l
  have hF : Measurable F := Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).const_mul _
  have hW : IsPlanarWiener R (Wiener R h) := Classical.choose_spec h.exists
  have hproj : ∀ᵐ w ∂(Wiener R h : Measure (BoxPath R)),
      (coordinateTest a ∘ evalArray t ∘ spatialScale (Real.sqrt d)) w =
      F (planarIncrementArray u w) := by
    filter_upwards [hW.1] with w hw
    have hx (i : Fin k) (s : Fin 2) :
        coord s (w (t i)) =
          ∑ l : Fin N, if l.val < (j i).val then planarIncrementArray u w (l,s) else 0 := by
      have hz' : coord s 0 = 0 := by simp [coord]
      symm
      simpa only [planarIncrementArray, Ginibre.Dirichlet.CharacteristicBrownian.coord_sub,
        hj, hw _ hu0, hz', sub_zero] using sum_gridDifferences (fun l => coord s (w (u l))) (j i)
    have hsmul (s : Fin 2) (z : ℂ) :
        coord s (Real.sqrt d • z) = Real.sqrt d * coord s z := by
      by_cases h0 : s = 0 <;> simp [coord, h0]
    simp only [Function.comp_apply, coordinateTest, evalArray, spatialScale,
      ContinuousMap.coe_mk, hsmul, hx, F, Fintype.sum_prod_type, b, Finset.sum_mul,
      Finset.mul_sum]
    trans ∑ s : Fin 2, ∑ i : Fin k, ∑ l : Fin N,
        (Real.sqrt d * (if l.val < (j i).val then a i s else 0)) *
          planarIncrementArray u w (l,s)
    · conv_lhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun l _ => by split <;> ring
    · trans ∑ s : Fin 2, ∑ l : Fin N, ∑ i : Fin k,
          (Real.sqrt d * (if l.val < (j i).val then a i s else 0)) *
            planarIncrementArray u w (l,s)
      · exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
      · exact Finset.sum_comm
  have hvar : (∑ l, (b l ^ 2).toNNReal * v l) =
      (weightedCovarianceLimit (fun i => (t i).val) a).toNNReal := by
    have hg := gridVariance u hu hu0 j a
    simp only [hj] at hg
    have hc : ((∑ l, (b l ^ 2).toNNReal * v l : ℝ≥0) : ℝ) =
        weightedCovarianceLimit (fun i => (t i).val) a := by
      push_cast
      simp_rw [Real.coe_toNNReal', max_eq_left (sq_nonneg _)]
      exact hg
    rw [← hc, Real.toNNReal_coe]
  apply Subtype.ext
  change (Wiener R h : Measure (BoxPath R)).map _ = _
  rw [Measure.map_congr (show _ =ᵐ[(Wiener R h : Measure _)] F ∘ planarIncrementArray u from hproj),
    ← Measure.map_map hF (measurable_planarIncrementArray u),
    hW.2 N u hu hu0]
  change (Measure.pi fun l => gaussianReal 0 (v l)).map (fun x => ∑ l, b l * x l) = _
  rw [gaussianProduct_map_weightedSum, hvar]

/-- Finite-dimensional convergence of the counted rooted tag along every positive diverging sequence. -/
theorem ginInf_sequentialFDD : SequentialFDD :=
  sequentialFDD_iff_wienerProjectionLaw.mpr wienerProjectionLaw

/-- Finite-dimensional convergence of the counted rooted tag as the real scale tends to infinity. -/
theorem ginInf_realScaleFDD : RealScaleFDD := sequentialReduction ginInf_sequentialFDD

/-- Weak convergence of the counted rooted tag on every compact time interval. -/
theorem ginInf_compactPath : CompactPath := compactPath_of_realScaleFDD ginInf_realScaleFDD

/-- The literal H7a compact path limit. -/
theorem ginInf_H7a : CompactPath := ginInf_compactPath

end Ginibre.Fluct.FDD
