import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Predictable variance truncation and estimates for the scalar martingale-array CLT. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace Ginibre.Fluct

def InProb {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    (m : Measure Ω) (l : Filter ι) (f : ι → Ω → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun i => m {w | ε < |f i w - a|}) l (𝓝 0)

/-- Scalar FDD engine; variance and conditional Lindeberg are hypotheses of this
generic implication, and must be proved at the instantiated rows. -/
def MartingaleArrayCLT : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (F : ℕ → Filtration ℕ mΩ) (N : ℕ → ℕ) (a : ℕ → ℕ → Ω → ℝ) (v : ℝ),
    0 ≤ v →
    (∀ n k, Measurable[F n (k+1)] (a n k) ∧ MemLp (a n k) 2 m ∧
      m[a n k | F n k] =ᵐ[m] 0) →
    InProb m atTop (fun n w => ∑ k ∈ Finset.range (N n),
      (m[(fun x => (a n k x)^2) | F n k]) w) v →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => ∑ k ∈ Finset.range (N n),
      ∫ w, ({x | ε < |a n k x|} : Set Ω).indicator (fun x => (a n k x)^2) w ∂m)
      atTop (𝓝 0)) →
    Tendsto (fun n : ℕ => ProbabilityMeasure.map (⟨m, inferInstance⟩ : ProbabilityMeasure Ω)
      (fun w => ∑ k ∈ Finset.range (N n), a n k w)) atTop
      (𝓝 (⟨ProbabilityTheory.gaussianReal 0 v.toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ))

namespace MartingaleArray

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Sum of the predictable variance increments through the first `j` terms. -/
def variancePrefix (q : ℕ → Ω → ℝ) (j : ℕ) (w : Ω) : ℝ :=
  ∑ k ∈ Finset.range j, q k w

/-- Keep an increment if its inclusion leaves the raw variance prefix within the cap. -/
def keep (q : ℕ → Ω → ℝ) (K : ℝ) (k : ℕ) : Set Ω :=
  {w | variancePrefix q (k + 1) w ≤ K}

/-- A row truncated using its predictable variances. -/
def truncate (q a : ℕ → Ω → ℝ) (K : ℝ) (k : ℕ) : Ω → ℝ :=
  (keep q K k).indicator (a k)

theorem variancePrefix_measurable (F : Filtration ℕ mΩ) {q : ℕ → Ω → ℝ}
    (hq : ∀ k, Measurable[F k] (q k)) (j l : ℕ) (hjl : j ≤ l + 1) :
    Measurable[F l] (variancePrefix q j) := by
  unfold variancePrefix
  exact Finset.measurable_sum _ fun k hk =>
    (hq k).mono (F.mono (by have := Finset.mem_range.mp hk; omega)) le_rfl

theorem keep_measurable (F : Filtration ℕ mΩ) {q : ℕ → Ω → ℝ}
    (hq : ∀ k, Measurable[F k] (q k)) (K : ℝ) (k : ℕ) :
    MeasurableSet[F k] (keep q K k) :=
  measurableSet_le (variancePrefix_measurable F hq (k + 1) k le_rfl) measurable_const

theorem variancePrefix_mono {q : ℕ → Ω → ℝ} {w : Ω} (hq : ∀ k, 0 ≤ q k w) :
    Monotone (fun j => variancePrefix q j w) := by
  apply monotone_nat_of_le_succ
  intro k
  unfold variancePrefix
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (hq k)

theorem truncate_eq_of_variancePrefix_le {q a : ℕ → Ω → ℝ} {w : Ω}
    (hq : ∀ k, 0 ≤ q k w) {K : ℝ} {N k : ℕ} (h : variancePrefix q N w ≤ K)
    (hk : k < N) : truncate q a K k w = a k w := by
  have hm : w ∈ keep q K k := (variancePrefix_mono hq (Nat.succ_le_of_lt hk)).trans h
  exact indicator_of_mem hm (a k)

theorem variancePrefix_truncate_le {q : ℕ → Ω → ℝ} {w : Ω} (hq : ∀ k, 0 ≤ q k w)
    {K : ℝ} (hK : 0 ≤ K) (N : ℕ) :
    variancePrefix (truncate q q K) N w ≤ K := by
  induction N with
  | zero => simpa [variancePrefix] using hK
  | succ n ih =>
    unfold variancePrefix at ih ⊢
    rw [Finset.sum_range_succ]
    by_cases hw : w ∈ keep q K n
    · calc
        _ ≤ (∑ k ∈ Finset.range n, q k w) + q n w := by
          apply add_le_add
          · exact Finset.sum_le_sum fun k _ => indicator_apply_le' (fun _ => le_rfl) (fun _ => hq k)
          · exact le_of_eq (indicator_of_mem hw (q n))
        _ ≤ K := by
          rw [← Finset.sum_range_succ (f := fun k => q k w)]
          exact hw
    · simpa only [truncate, indicator_of_notMem hw, add_zero] using ih

/-- The stopped row preserves adaptedness, square integrability, zero conditional mean
and the variance formula with the same predictable indicator. -/
theorem truncate_step (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (a : ℕ → Ω → ℝ)
    (K : ℝ) (k : ℕ) (ha : Measurable[F (k+1)] (a k)) (ha2 : MemLp (a k) 2 μ)
    (hzero : μ[a k | F k] =ᵐ[μ] 0) :
    let q : ℕ → Ω → ℝ := fun j => μ[(fun w => (a j w)^2) | F j]
    let b := truncate q a K k
    Measurable[F (k+1)] b ∧ MemLp b 2 μ ∧ μ[b | F k] =ᵐ[μ] 0 ∧
      μ[(fun w => (b w)^2) | F k] =ᵐ[μ] truncate q q K k := by
  intro q b
  have hkeep : MeasurableSet[F k] (keep q K k) :=
    keep_measurable F (fun _ => stronglyMeasurable_condExp.measurable) K k
  have hbase : MeasurableSet (keep q K k) := F.le k _ hkeep
  refine ⟨ha.indicator (F.mono (Nat.le_succ k) _ hkeep), ha2.indicator hbase, ?_, ?_⟩
  · refine (condExp_indicator (ha2.integrable (by norm_num)) hkeep).trans ?_
    filter_upwards [hzero] with w hw
    by_cases h : w ∈ keep q K k <;> simp [h, hw]
  · have heq : (fun w => (b w)^2) = (keep q K k).indicator (fun w => (a k w)^2) := by
      funext w
      by_cases hw : w ∈ keep q K k <;> simp [b, truncate, hw]
    rw [heq]
    exact condExp_indicator ha2.integrable_sq hkeep

/-- Nonnegative predictable variance increments are bounded by the cutoff squared
plus the conditional tail energy. -/
theorem condVariance_le_threshold (μ : Measure Ω) [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {a : Ω → ℝ} (hameas : Measurable[mΩ] a) (ha : MemLp a 2 μ) (ε : ℝ) :
    μ[(fun w => (a w)^2) | m] ≤ᵐ[μ]
      fun w => ε^2 + μ[({x | ε < |a x|} : Set Ω).indicator (fun x => (a x)^2) | m] w := by
  let t := ({x | ε < |a x|} : Set Ω).indicator (fun x => (a x)^2)
  have ht : Integrable t μ :=
    ha.integrable_sq.indicator (measurableSet_lt measurable_const (continuous_abs.measurable.comp hameas))
  have hc : Integrable (fun _ : Ω => ε^2) μ := integrable_const _
  have hle : ∀ w, (a w)^2 ≤ ε^2 + t w := by
    intro w
    by_cases hw : w ∈ {x | ε < |a x|}
    · rw [show t w = (a w)^2 from indicator_of_mem hw _]
      nlinarith [sq_nonneg ε]
    · rw [show t w = 0 from indicator_of_notMem hw _, add_zero, ← sq_abs (a w)]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hw) _
  have hmono := condExp_mono (m := m) ha.integrable_sq (hc.add ht) (Eventually.of_forall hle)
  filter_upwards [hmono, condExp_add hc ht m] with w h₁ h₂
  simpa only [Pi.add_apply, Function.const_apply, h₂, condExp_const (μ := μ) hm (ε^2)] using h₁

/-- Squared increment on the event that its magnitude exceeds the threshold. -/
def tailEnergy (ε : ℝ) (a : Ω → ℝ) : Ω → ℝ :=
  ({w | ε < |a w|} : Set Ω).indicator (fun w => (a w)^2)

theorem tailEnergy_nonneg (ε : ℝ) (a : Ω → ℝ) (w : Ω) : 0 ≤ tailEnergy ε a w :=
  indicator_nonneg (fun w _ => sq_nonneg (a w)) w

theorem tailEnergy_integrable (μ : Measure Ω) {a : Ω → ℝ} (hameas : Measurable[mΩ] a)
    (ha : MemLp a 2 μ) (ε : ℝ) : Integrable (tailEnergy ε a) μ :=
  ha.integrable_sq.indicator (measurableSet_lt measurable_const (continuous_abs.measurable.comp hameas))

theorem tailEnergy_truncate_le (q a : ℕ → Ω → ℝ) (K : ℝ) (k : ℕ) (ε : ℝ) (w : Ω) :
    tailEnergy ε (truncate q a K k) w ≤ tailEnergy ε (a k) w := by
  by_cases hw : w ∈ keep q K k
  · have he := indicator_of_mem hw (a k)
    by_cases h : ε < |a k w| <;> simp [tailEnergy, truncate, hw, h]
  · have he := indicator_of_notMem hw (a k)
    change tailEnergy ε ((keep q K k).indicator (a k)) w ≤ _
    have hz : tailEnergy ε ((keep q K k).indicator (a k)) w = 0 := by
      by_cases h : ε < (0 : ℝ) <;> simp [tailEnergy, he, h]
    rw [hz]
    exact tailEnergy_nonneg _ _ _

/-- Squared predictable variances are controlled by the cap and conditional tails. -/
theorem sum_sq_condVariance_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (a : ℕ → Ω → ℝ)
    (N : ℕ) (K ε : ℝ)
    (ha : ∀ k, Measurable[F (k + 1)] (a k)) (ha2 : ∀ k, MemLp (a k) 2 μ)
    (hcap : ∀ᵐ w ∂μ, variancePrefix (fun k => μ[(fun x => (a k x)^2) | F k]) N w ≤ K) :
    ∫ w, (∑ k ∈ Finset.range N, (μ[(fun x => (a k x)^2) | F k] w)^2) ∂μ ≤
      K * (ε^2 + ∑ k ∈ Finset.range N, ∫ w, tailEnergy ε (a k) w ∂μ) := by
  let q : ℕ → Ω → ℝ := fun k => μ[(fun x => (a k x)^2) | F k]
  let r : ℕ → Ω → ℝ := fun k => μ[tailEnergy ε (a k) | F k]
  have hq : ∀ᵐ w ∂μ, ∀ k, 0 ≤ q k w :=
    ae_all_iff.mpr fun k => condExp_nonneg (Eventually.of_forall fun w => sq_nonneg (a k w))
  have hr : ∀ᵐ w ∂μ, ∀ k, 0 ≤ r k w :=
    ae_all_iff.mpr fun k => condExp_nonneg
      (Eventually.of_forall (tailEnergy_nonneg ε (a k)))
  have hqr : ∀ᵐ w ∂μ, ∀ k, q k w ≤ ε^2 + r k w :=
    ae_all_iff.mpr fun k => condVariance_le_threshold μ (F.le k)
      ((ha k).mono (F.le (k + 1)) (le_rfl : (borel ℝ) ≤ borel ℝ)) (ha2 k) ε
  have hbound : ∀ᵐ w ∂μ, (∑ k ∈ Finset.range N, (q k w)^2) ≤
      K * (ε^2 + ∑ k ∈ Finset.range N, r k w) := by
    filter_upwards [hq, hr, hqr, hcap] with w hqw hrw hqrw hcw
    have hC : 0 ≤ ε^2 + ∑ k ∈ Finset.range N, r k w :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ => hrw k)
    calc
      _ ≤ ∑ k ∈ Finset.range N, q k w * (ε^2 + ∑ j ∈ Finset.range N, r j w) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [pow_two]
        apply mul_le_mul_of_nonneg_left _ (hqw k)
        exact (hqrw k).trans (add_le_add_right
          (Finset.single_le_sum (fun j _ => hrw j) hk) _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hcw hC
  have hir : ∀ k, Integrable (r k) μ := fun _ => integrable_condExp
  have his : Integrable (fun w => K * (ε^2 + ∑ k ∈ Finset.range N, r k w)) μ :=
    ((integrable_const _).add (integrable_finsetSum _ fun k _ => hir k)).const_mul K
  calc
    _ ≤ ∫ w, K * (ε^2 + ∑ k ∈ Finset.range N, r k w) ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun w =>
        Finset.sum_nonneg fun k _ => sq_nonneg (q k w)) his hbound
    _ = _ := by
      rw [integral_const_mul, integral_add (integrable_const _)
        (integrable_finsetSum _ fun k _ => hir k), integral_const,
        integral_finsetSum _ (fun k _ => hir k)]
      simp only [measureReal_def]
      congr 1
      congr 1
      · simp only [smul_eq_mul]
        simp
      · apply Finset.sum_congr rfl
        intro k _
        exact integral_condExp (F.le k)


/-- Entire quadratic remainder on the imaginary axis. -/
def phaseRemainder (x : ℝ) : ℂ :=
  Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I + (x^2 / 2 : ℝ)

theorem phaseRemainder_small {x : ℝ} (hx : |x| ≤ 1) :
    ‖phaseRemainder x‖ ≤ Real.exp 1 * |x|^3 := by
  let z : ℂ := (x : ℂ) * Complex.I
  have hz : ‖z‖ = |x| := by simp [z, Real.norm_eq_abs]
  have hpoly : (∑ j ∈ Finset.range 3, z ^ j / (j.factorial : ℂ)) =
      1 + z - (x^2 / 2 : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial, z, mul_pow, Complex.I_sq]
    ring
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
  rw [hpoly, hz] at h
  have hr : phaseRemainder x = Complex.exp z - (1 + z - (x^2 / 2 : ℝ)) := by
    unfold phaseRemainder z
    ring
  rw [hr]
  simpa only [mul_comm] using h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (by positivity))

/-- A global quadratic estimate avoids requiring third moments of the array increments. -/
theorem phaseRemainder_global (x : ℝ) : ‖phaseRemainder x‖ ≤ (4 + Real.exp 1) * x^2 := by
  have hsq : |x|^2 = x^2 := sq_abs x
  by_cases hx : |x| ≤ 1
  · have hcube : |x|^3 ≤ x^2 := by
      rw [pow_succ, hsq]
      simpa using mul_le_mul_of_nonneg_left hx (sq_nonneg x)
    calc
      _ ≤ Real.exp 1 * x^2 :=
        (phaseRemainder_small hx).trans (mul_le_mul_of_nonneg_left hcube (Real.exp_pos _).le)
      _ ≤ _ := by gcongr; linarith
  · have hlarge : 1 ≤ |x| := (lt_of_not_ge hx).le
    have hsq1 : 1 ≤ x^2 := by nlinarith [sq_nonneg (|x| - 1)]
    have hsq2 : |x| ≤ x^2 := by nlinarith [sq_nonneg (|x| - 1)]
    have hhalf : ‖((x^2 / 2 : ℝ) : ℂ)‖ = x^2 / 2 :=
      by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ‖Complex.exp ((x : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ +
          ‖(x : ℂ) * Complex.I‖ + ‖((x^2 / 2 : ℝ) : ℂ)‖ :=
        calc
          _ ≤ ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I‖ +
              ‖((x^2 / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
          _ ≤ (‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ + ‖(x : ℂ) * Complex.I‖) +
              ‖((x^2 / 2 : ℝ) : ℂ)‖ := add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ _ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ _ := by
        rw [Complex.norm_exp_ofReal_mul_I, norm_one, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, hhalf]
        have := mul_nonneg (Real.exp_pos 1).le (sq_nonneg x)
        nlinarith

/-- Taylor estimate at frequency `θ` with a direct Lindeberg tail term. -/
theorem phaseRemainder_le_tail (θ x ε : ℝ) (hε : 0 ≤ ε) (hsmall : |θ| * ε ≤ 1) :
    ‖phaseRemainder (θ * x)‖ ≤
      Real.exp 1 * |θ|^3 * ε * x^2 +
        (4 + Real.exp 1) * θ^2 * tailEnergy ε (fun y : ℝ => y) x := by
  by_cases hx : x ∈ {y : ℝ | ε < |y|}
  · have ht : tailEnergy ε (fun y : ℝ => y) x = x^2 :=
      indicator_of_mem hx (fun y : ℝ => y^2)
    rw [ht]
    calc
      _ ≤ (4 + Real.exp 1) * (θ * x)^2 := phaseRemainder_global _
      _ ≤ _ := by rw [mul_pow]; nlinarith [show 0 ≤ Real.exp 1 * |θ|^3 * ε * x^2 by positivity]
  · have hx' : |x| ≤ ε := le_of_not_gt hx
    have hθ : |θ * x| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hx' (abs_nonneg _)).trans hsmall
    have hcube : |x|^3 ≤ ε * x^2 := by
      rw [pow_succ, sq_abs, mul_comm ε]
      exact mul_le_mul_of_nonneg_left hx' (sq_nonneg _)
    have ht : tailEnergy ε (fun y : ℝ => y) x = 0 := indicator_of_notMem hx _
    rw [ht, mul_zero, add_zero]
    calc
      _ ≤ Real.exp 1 * |θ * x|^3 := phaseRemainder_small hθ
      _ = (Real.exp 1 * |θ|^3) * |x|^3 := by rw [abs_mul, mul_pow, mul_assoc]
      _ ≤ _ := by
        simpa only [mul_assoc] using
          (mul_le_mul_of_nonneg_left hcube (show 0 ≤ Real.exp 1 * |θ|^3 by positivity))


/-- Integrating a bounded predictable multiple commutes with conditioning. -/
theorem integral_mul_condExp (μ : Measure Ω) [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {W g : Ω → ℂ}
    (hW : StronglyMeasurable[m] W) (hg : Integrable g μ) (C : ℝ)
    (hC : ∀ᵐ w ∂μ, ‖W w‖ ≤ C) :
    (∫ w, W w * μ[g | m] w ∂μ) = ∫ w, W w * g w ∂μ := by
  have hcond := condExp_stronglyMeasurable_bilin_of_bound
    (ContinuousLinearMap.mul ℝ ℂ) hm hW hg C hC
  exact (integral_congr_ae hcond.symm).trans (integral_condExp hm)

private theorem integrable_mul_left_bounded (μ : Measure Ω)
    {W g : Ω → ℂ} (hW : AEStronglyMeasurable W μ) (hg : Integrable g μ) (C : ℝ)
    (hC : ∀ᵐ w ∂μ, ‖W w‖ ≤ C) :
    Integrable (fun w => W w * g w) μ :=
  (ContinuousLinearMap.mul ℝ ℂ).integrable_of_bilin_of_bdd_left C hW hC hg

/-- Integrated conditional characteristic-function Taylor bound against any bounded
predictable complex multiplier. It uses only second moments and the Lindeberg tails. -/
theorem weighted_phase_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {W : Ω → ℂ}
    (hW : StronglyMeasurable[m] W) (C : ℝ) (hC : 0 ≤ C)
    (hWb : ∀ᵐ w ∂μ, ‖W w‖ ≤ C)
    {a : Ω → ℝ} (ham : Measurable[mΩ] a) (ha : MemLp a 2 μ)
    (h0 : μ[a | m] =ᵐ[μ] 0) (θ ε : ℝ) (hε : 0 ≤ ε) (hθε : |θ| * ε ≤ 1) :
    ‖∫ w, W w * (Complex.exp ((θ * a w : ℝ) * Complex.I) - 1 +
          (θ^2 / 2 * μ[(fun x => (a x)^2) | m] w : ℝ)) ∂μ‖ ≤
      C * (Real.exp 1 * |θ|^3 * ε * (∫ w, (a w)^2 ∂μ) +
        (4 + Real.exp 1) * θ^2 * (∫ w, tailEnergy ε a w ∂μ)) := by
  let q := μ[(fun w => (a w)^2) | m]
  let R := fun w => phaseRemainder (θ * a w)
  let L : ℝ →L[ℝ] ℂ := (θ * Complex.I : ℂ) • Complex.ofRealCLM
  let Q : ℝ →L[ℝ] ℂ := (θ^2 / 2 : ℂ) • Complex.ofRealCLM
  have ha1 : Integrable a μ := ha.integrable (by norm_num)
  have ha2 := ha.integrable_sq
  have hqi : Integrable q μ := integrable_condExp
  have hW' := (hW.mono hm).aestronglyMeasurable (μ := μ)
  have hmul {f : Ω → ℂ} (hf : Integrable f μ) :
      Integrable (fun w => W w * f w) μ :=
    integrable_mul_left_bounded μ hW' hf C hWb
  have hlin : (∫ w, W w * L (a w) ∂μ) = 0 := by
    have hce := (L.comp_condExp_comm (m := m) ha1).symm
    apply (integral_mul_condExp μ hm hW (L.integrable_comp ha1) C hWb).symm.trans
    apply integral_eq_zero_of_ae
    filter_upwards [hce, h0] with w hw hz
    change μ[a | m] w = 0 at hz
    change W w * μ[L ∘ a | m] w = 0
    rw [hw]
    simp [Function.comp_apply, hz]
  have hquad : (∫ w, W w * Q ((a w)^2) ∂μ) = ∫ w, W w * Q (q w) ∂μ := by
    have hce := (Q.comp_condExp_comm (m := m) ha2).symm
    apply (integral_mul_condExp μ hm hW (Q.integrable_comp ha2) C hWb).symm.trans
    exact integral_congr_ae (hce.mono fun w hw => congrArg (W w * ·) hw)
  let D := Real.exp 1 * |θ|^3 * ε
  let E := (4 + Real.exp 1) * θ^2
  have ht := tailEnergy_integrable μ ham ha ε
  have hboundi : Integrable (fun w => D * (a w)^2 + E * tailEnergy ε a w) μ :=
    (ha2.const_mul D).add (ht.const_mul E)
  have hbound (w : Ω) : ‖R w‖ ≤ D * (a w)^2 + E * tailEnergy ε a w := by
    simpa only [R, D, E, tailEnergy, Set.indicator, Set.mem_ofPred_eq] using
      phaseRemainder_le_tail θ (a w) ε hε hθε
  have hRm : Measurable[mΩ] R := by
    unfold R phaseRemainder
    fun_prop
  have hRi : Integrable R μ :=
    hboundi.mono' hRm.aestronglyMeasurable (Eventually.of_forall hbound)
  have heq (w : Ω) :
      W w * (Complex.exp ((θ * a w : ℝ) * Complex.I) - 1 + (θ^2 / 2 * q w : ℝ)) =
        W w * R w + W w * L (a w) - W w * Q ((a w)^2) + W w * Q (q w) := by
    simp only [R, phaseRemainder, L, Q, smul_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  simp_rw [show μ[(fun w => (a w)^2) | m] = q from rfl, heq]
  change ‖∫ w, (((fun x => W x * R x) + (fun x => W x * L (a x))) -
    (fun x => W x * Q ((a x)^2)) + (fun x => W x * Q (q x))) w ∂μ‖ ≤ _
  rw [integral_add' (((hmul hRi).add (hmul (L.integrable_comp ha1))).sub
      (hmul (Q.integrable_comp ha2))) (hmul (Q.integrable_comp hqi)),
    integral_sub' ((hmul hRi).add (hmul (L.integrable_comp ha1))) (hmul (Q.integrable_comp ha2)),
    integral_add' (hmul hRi) (hmul (L.integrable_comp ha1)), hlin, hquad, add_zero,
    sub_add_cancel]
  have hprod : ∀ᵐ w ∂μ, ‖W w * R w‖ ≤ C * (D * (a w)^2 + E * tailEnergy ε a w) := by
    filter_upwards [hWb] with w hw
    rw [norm_mul]
    exact mul_le_mul hw (hbound w) (norm_nonneg _) hC
  calc
    _ ≤ ∫ w, C * (D * (a w)^2 + E * tailEnergy ε a w) ∂μ :=
      norm_integral_le_of_norm_le (hboundi.const_mul C) hprod
    _ = _ := by
      rw [integral_const_mul, integral_add (ha2.const_mul D) (ht.const_mul E),
        integral_const_mul, integral_const_mul]


/-- The cutoff bounds the stopped variance, and preserves both the row sum and
its variance on the event that the original row fits within the cap. -/
theorem truncate_row (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (a : ℕ → Ω → ℝ) (N : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (ha : ∀ k, Measurable[F (k+1)] (a k) ∧ MemLp (a k) 2 μ ∧ μ[a k | F k] =ᵐ[μ] 0) :
    let q : ℕ → Ω → ℝ := fun k => μ[(fun w => (a k w)^2) | F k]
    let b := truncate q a K
    let p : ℕ → Ω → ℝ := fun k => μ[(fun w => (b k w)^2) | F k]
    ∀ᵐ w ∂μ, variancePrefix p N w ≤ K ∧
      (variancePrefix q N w ≤ K →
        variancePrefix b N w = variancePrefix a N w ∧
        variancePrefix p N w = variancePrefix q N w) := by
  intro q b p
  have hq : ∀ᵐ w ∂μ, ∀ k, 0 ≤ q k w :=
    ae_all_iff.mpr fun k => condExp_nonneg (Eventually.of_forall fun w => sq_nonneg (a k w))
  have hp : ∀ᵐ w ∂μ, ∀ k, p k w = truncate q q K k w :=
    ae_all_iff.mpr fun k => (truncate_step μ F a K k (ha k).1 (ha k).2.1 (ha k).2.2).2.2.2
  filter_upwards [hq, hp] with w hqw hpw
  have hpre : variancePrefix p N w = variancePrefix (truncate q q K) N w := by
    unfold variancePrefix
    exact Finset.sum_congr rfl fun k _ => hpw k
  rw [hpre]
  refine ⟨variancePrefix_truncate_le hqw hK N, fun h => ⟨?_, ?_⟩⟩
  · unfold variancePrefix
    exact Finset.sum_congr rfl fun k hk =>
      truncate_eq_of_variancePrefix_le hqw h (Finset.mem_range.mp hk)
  · unfold variancePrefix
    exact Finset.sum_congr rfl fun k hk =>
      truncate_eq_of_variancePrefix_le hqw h (Finset.mem_range.mp hk)

/-- A variance cap above the limiting variance is exceeded with vanishing probability. -/
theorem tendsto_measure_over_cap (μ : Measure Ω) {V : ℕ → Ω → ℝ} {v K : ℝ}
    (h : InProb μ atTop V v) (hK : v < K) :
    Tendsto (fun n => μ {w | K < V n w}) atTop (𝓝 0) := by
  refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).squeeze
    (h (K-v) (by linarith)) (fun _ => zero_le) (fun n => measure_mono ?_)
  intro w hw
  change K < V n w at hw
  change K - v < |V n w - v|
  exact (sub_lt_sub_right hw v).trans_le (le_abs_self _)

/-- Replacing a sequence by an almost-surely equal sequence outside events of
vanishing probability preserves the specified convergence in probability. -/
theorem inProb_of_eq_off_events (μ : Measure Ω) {V V' : ℕ → Ω → ℝ} {v : ℝ}
    {B : ℕ → Set Ω} (hB : Tendsto (fun n => μ (B n)) atTop (𝓝 0))
    (hEq : ∀ n, ∀ᵐ w ∂μ, w ∉ B n → V' n w = V n w)
    (h : InProb μ atTop V v) :
    InProb μ atTop V' v := by
  intro ε hε
  refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).squeeze
    (by simpa using (h ε hε).add hB) (fun _ => zero_le) ?_
  intro n
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hEq n] with w hw hbad
  by_cases hb : w ∈ B n
  · exact Or.inr hb
  · left
    change ε < |V n w - v|
    rw [← hw hb]
    exact hbad


private theorem abs_exp_neg_sub_linear_le {x B : ℝ} (hx : 0 ≤ x) (hB : x ≤ B) :
    |Real.exp (-x) - (1 - x)| ≤ x^2 * Real.exp B := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (-(x : ℂ)) 2
  have hp : (∑ k ∈ Finset.range 2, (-(x : ℂ))^k / (k.factorial : ℂ)) =
      ((1 - x : ℝ) : ℂ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [hp, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg hx] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB) (sq_nonneg _))

/-- The variance-compensated characteristic function before taking expectations. -/
def compensatedPhase (θ : ℝ) (a q : ℕ → Ω → ℝ) (j : ℕ) (w : Ω) : ℂ :=
  (Real.exp (θ^2 / 2 * variancePrefix q j w) : ℂ) *
    Complex.exp ((θ * variancePrefix a j w : ℝ) * Complex.I)

/-- Quantitative product estimate for a finite row whose total predictable variance is capped. -/
theorem compensated_phase_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (a : ℕ → Ω → ℝ) (N : ℕ) (K θ ε : ℝ)
    (hε : 0 ≤ ε) (hθε : |θ| * ε ≤ 1)
    (ha : ∀ k, Measurable[F (k+1)] (a k) ∧ MemLp (a k) 2 μ ∧ μ[a k | F k] =ᵐ[μ] 0)
    (hcap : ∀ᵐ w ∂μ, variancePrefix (fun k => μ[(fun x => (a k x)^2) | F k]) N w ≤ K) :
    let q : ℕ → Ω → ℝ := fun k => μ[(fun w => (a k w)^2) | F k]
    let c := θ^2 / 2
    ‖(∫ w, compensatedPhase θ a q N w ∂μ) - 1‖ ≤
      Real.exp (c*K) * (Real.exp 1 * |θ|^3 * ε * K +
        (4 + Real.exp 1) * θ^2 * (∑ k ∈ Finset.range N, ∫ w, tailEnergy ε (a k) w ∂μ)) +
      Real.exp (c*K) * Real.exp (c*K) * c^2 *
        (∫ w, (∑ k ∈ Finset.range N, (q k w)^2) ∂μ) := by
  intro q c
  let z := compensatedPhase θ a q
  let H := Real.exp (c*K)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hq : ∀ᵐ w ∂μ, ∀ k, 0 ≤ q k w :=
    ae_all_iff.mpr fun k => condExp_nonneg (Eventually.of_forall fun w => sq_nonneg (a k w))
  have hqb (k : ℕ) (hk : k < N) : ∀ᵐ w ∂μ, q k w ≤ K := by
    filter_upwards [hq, hcap] with w h₁ h₂
    exact (Finset.single_le_sum (fun j _ => h₁ j) (Finset.mem_range.mpr hk)).trans h₂
  have hq2 (k : ℕ) (hk : k < N) : Integrable (fun w => (q k w)^2) μ := by
    apply Integrable.of_bound
      (((stronglyMeasurable_condExp.mono (F.le k)).pow 2).aestronglyMeasurable) (K^2)
    filter_upwards [hq, hqb k hk] with w h₁ h₂
    change ‖(q k w)^2‖ ≤ K^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (h₁ k) h₂ 2
  have hpref (k : ℕ) : Measurable[F k] (variancePrefix a k) := by
    unfold variancePrefix
    exact Finset.measurable_sum _ fun j hj =>
      ((ha j).1).mono (F.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) le_rfl
  have hqpref (k : ℕ) : Measurable[F k] (variancePrefix q (k+1)) :=
    variancePrefix_measurable F (fun _ => stronglyMeasurable_condExp.measurable) (k+1) k le_rfl
  have hz_norm (j : ℕ) (w : Ω) : ‖z j w‖ = Real.exp (c * variancePrefix q j w) := by
    unfold z compensatedPhase
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_bound (j : ℕ) (hj : j ≤ N) : ∀ᵐ w ∂μ, ‖z j w‖ ≤ H := by
    filter_upwards [hq, hcap] with w h₁ h₂
    rw [hz_norm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((variancePrefix_mono h₁ hj).trans h₂) hc)
  have hz_meas (j : ℕ) : Measurable[F j] (z j) := by
    have hp := hpref j
    have hqj := variancePrefix_measurable F (q := q) (fun _ => stronglyMeasurable_condExp.measurable)
      j j (Nat.le_succ _)
    unfold z compensatedPhase
    fun_prop
  have hzi (j : ℕ) (hj : j ≤ N) : Integrable (z j) μ :=
    Integrable.of_bound ((hz_meas j).mono (F.le j) le_rfl).aestronglyMeasurable H (hz_bound j hj)
  have hstep (k : ℕ) (hk : k < N) :
      dist (∫ w, z k w ∂μ) (∫ w, z (k+1) w ∂μ) ≤
      H * (Real.exp 1 * |θ|^3 * ε * (∫ w, (a k w)^2 ∂μ) +
        (4 + Real.exp 1) * θ^2 * (∫ w, tailEnergy ε (a k) w ∂μ)) +
      H * H * c^2 * (∫ w, (q k w)^2 ∂μ) := by
    let W := fun w => (Real.exp (c * variancePrefix q (k+1) w) : ℂ) *
      Complex.exp ((θ * variancePrefix a k w : ℝ) * Complex.I)
    let A := fun w => W w * (Complex.exp ((θ * a k w : ℝ) * Complex.I) - 1 +
      (c * q k w : ℝ))
    let B := fun w => W w * ((1 - c * q k w - Real.exp (-(c * q k w)) : ℝ) : ℂ)
    have hW : Measurable[F k] W := by
      have h₁ := hqpref k
      have h₂ := hpref k
      unfold W
      fun_prop
    have hWb : ∀ᵐ w ∂μ, ‖W w‖ ≤ H := by
      filter_upwards [hz_bound (k+1) (Nat.succ_le_of_lt hk)] with w hw
      rw [hz_norm] at hw
      unfold W
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hAi : Integrable A μ := by
      have hbase := (hW.mono (F.le k) le_rfl).aestronglyMeasurable (μ := μ)
      have hphase : Integrable (fun w => Complex.exp ((θ * a k w : ℝ) * Complex.I)) μ := by
        apply Integrable.of_bound _ 1 (Eventually.of_forall fun w =>
          le_of_eq (Complex.norm_exp_ofReal_mul_I (θ * a k w)))
        have hm : Measurable (a k) := ((ha k).1).mono (F.le _) le_rfl
        exact (show Measurable (fun w => Complex.exp ((θ * a k w : ℝ) * Complex.I))
          by fun_prop).aestronglyMeasurable
      have hlin : Integrable (fun w => ((c * q k w : ℝ) : ℂ)) μ :=
        Complex.ofRealCLM.integrable_comp ((integrable_condExp (f := fun w => (a k w)^2)
          (m := F k) (μ := μ)).const_mul c)
      exact integrable_mul_left_bounded μ hbase ((hphase.sub (integrable_const 1)).add hlin) H hWb
    have hB_bound : ∀ᵐ w ∂μ, ‖B w‖ ≤ H * H * c^2 * (q k w)^2 := by
      filter_upwards [hq, hqb k hk, hWb] with w hn hqk hw
      have h := abs_exp_neg_sub_linear_le (mul_nonneg hc (hn k))
        (mul_le_mul_of_nonneg_left hqk hc)
      change ‖W w * ((1 - c * q k w - Real.exp (-(c * q k w)) : ℝ) : ℂ)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      calc
        _ ≤ H * ((c * q k w)^2 * Real.exp (c*K)) :=
          mul_le_mul hw h (abs_nonneg _) (Real.exp_pos _).le
        _ = _ := by dsimp [H]; ring
    have hBi : Integrable B μ := by
      have hm : Measurable (q k) := (stronglyMeasurable_condExp.mono (F.le k)).measurable
      have hW' : Measurable W := hW.mono (F.le k) le_rfl
      have hBm : Measurable B := by unfold B; fun_prop
      exact ((hq2 k hk).const_mul (H*H*c^2)).mono' hBm.aestronglyMeasurable hB_bound
    have heq (w : Ω) : z (k+1) w - z k w = A w + B w := by
      have hpre : variancePrefix q (k+1) w = variancePrefix q k w + q k w :=
        Finset.sum_range_succ _ k
      have hpre' : variancePrefix a (k+1) w = variancePrefix a k w + a k w :=
        Finset.sum_range_succ _ k
      have hcancel : W w * (Real.exp (-(c * q k w)) : ℂ) = z k w := by
        dsimp [W, z, compensatedPhase]
        rw [hpre, mul_add, Real.exp_add]
        have h' : ((Real.exp (c * q k w) : ℝ) : ℂ) * ↑(Real.exp (-(c * q k w))) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
        calc
          _ = (↑(Real.exp (c * variancePrefix q k w)) *
              Complex.exp ((θ * variancePrefix a k w : ℝ) * Complex.I)) *
              ((↑(Real.exp (c * q k w)) : ℂ) * ↑(Real.exp (-(c * q k w)))) := by
                push_cast only [Complex.ofReal_mul]
                ring
          _ = _ := by rw [h', mul_one]
      have hnext : z (k+1) w = W w * Complex.exp ((θ * a k w : ℝ) * Complex.I) := by
        dsimp [z, compensatedPhase, W]
        rw [hpre', mul_add, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]
      rw [hnext, ← hcancel]
      dsimp [A, B]
      push_cast
      ring
    rw [dist_comm, dist_eq_norm, ← integral_sub (hzi (k+1) (Nat.succ_le_of_lt hk)) (hzi k hk.le)]
    simp_rw [heq]
    rw [integral_add hAi hBi]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact weighted_phase_error μ (F.le k) hW.stronglyMeasurable H (Real.exp_pos _).le hWb
        (((ha k).1).mono (F.le _) le_rfl) (ha k).2.1 (ha k).2.2 θ ε hε hθε
    · exact (norm_integral_le_of_norm_le ((hq2 k hk).const_mul _) hB_bound).trans_eq
        (integral_const_mul _ _)
  have hsum_energy : (∑ k ∈ Finset.range N, ∫ w, (a k w)^2 ∂μ) ≤ K := by
    calc
      _ = ∫ w, variancePrefix q N w ∂μ := by
        unfold variancePrefix
        rw [integral_finsetSum _ (fun _ _ => integrable_condExp)]
        apply Finset.sum_congr rfl
        intro k _
        exact (integral_condExp (F.le k)).symm
      _ ≤ _ := by
        simpa only [integral_const, probReal_univ, one_smul] using
          (integral_mono_ae (integrable_finsetSum _ fun _ _ => integrable_condExp)
            (integrable_const K) hcap)
  have hbase : (∫ w, z 0 w ∂μ) = 1 := by
    simp [z, compensatedPhase, variancePrefix]
  have htel := dist_le_range_sum_of_dist_le (f := fun j => ∫ w, z j w ∂μ) N
    (fun {k} hk => hstep k hk)
  rw [hbase, dist_comm, dist_eq_norm] at htel
  refine htel.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    integral_finsetSum _ (fun k hk => hq2 k (Finset.mem_range.mp hk))]
  gcongr


/-- A bounded integrand that is small off a small event has small expectation. -/
theorem norm_integral_le_of_bound_off_event (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℂ} {B : Set Ω} (hB : MeasurableSet B) {C δ : ℝ} (hδ : 0 ≤ δ)
    (hlarge : ∀ᵐ w ∂μ, ‖f w‖ ≤ C) (hsmall : ∀ᵐ w ∂μ, w ∉ B → ‖f w‖ ≤ δ) :
    ‖∫ w, f w ∂μ‖ ≤ δ + C * μ.real B := by
  let g := B.indicator (fun _ : Ω => C)
  have hg : Integrable g μ := (integrable_const C).indicator hB
  have hb : ∀ᵐ w ∂μ, ‖f w‖ ≤ δ + g w := by
    filter_upwards [hlarge, hsmall] with w hL hS
    by_cases hw : w ∈ B
    · rw [show g w = C from indicator_of_mem hw _]
      linarith
    · rw [show g w = 0 from indicator_of_notMem hw _, add_zero]
      exact hS hw
  calc
    _ ≤ ∫ w, δ + g w ∂μ := norm_integral_le_of_norm_le ((integrable_const δ).add hg) hb
    _ = _ := by
      rw [integral_add (integrable_const δ) hg, integral_const, probReal_univ, one_smul]
      simp [g, integral_indicator hB, smul_eq_mul, mul_comm]

/-- The bounded-test characteristic function is stable under row-sum changes on
events whose probabilities converge to zero. -/
theorem tendsto_phase_of_eq_off_events (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S S' : ℕ → Ω → ℝ} (hS : ∀ n, Measurable (S n)) (hS' : ∀ n, Measurable (S' n))
    {B : ℕ → Set Ω} (hBm : ∀ n, MeasurableSet (B n))
    (hB : Tendsto (fun n => μ (B n)) atTop (𝓝 0))
    (heq : ∀ n, ∀ᵐ w ∂μ, w ∉ B n → S n w = S' n w)
    (θ : ℝ) {l : ℂ}
    (h : Tendsto (fun n => ∫ w, Complex.exp ((θ * S' n w : ℝ) * Complex.I) ∂μ) atTop (𝓝 l)) :
    Tendsto (fun n => ∫ w, Complex.exp ((θ * S n w : ℝ) * Complex.I) ∂μ) atTop (𝓝 l) := by
  let P := fun (s : ℝ) => Complex.exp ((θ * s : ℝ) * Complex.I)
  have hP : ∀ s, ‖P s‖ = 1 := fun s => Complex.norm_exp_ofReal_mul_I _
  have hPm : Measurable P := by unfold P; fun_prop
  have hI {f : Ω → ℝ} (hf : Measurable f) : Integrable (fun w => P (f w)) μ :=
    Integrable.of_bound (hPm.comp hf).aestronglyMeasurable 1
      (Eventually.of_forall fun w => (hP (f w)).le)
  have hdiff (n : ℕ) : ‖(∫ w, P (S n w) ∂μ) - ∫ w, P (S' n w) ∂μ‖ ≤
      2 * μ.real (B n) := by
    rw [← integral_sub (hI (hS n)) (hI (hS' n))]
    simpa only [zero_add] using norm_integral_le_of_bound_off_event μ (hBm n) (le_refl 0)
      (C := 2) (Eventually.of_forall fun w =>
        (norm_sub_le _ _).trans (by rw [hP, hP]; norm_num))
      ((heq n).mono fun w hw hn => by rw [hw hn, sub_self, norm_zero])
  have hreal : Tendsto (fun n => μ.real (B n)) atTop (𝓝 0) := by
    simpa [measureReal_def, Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hB
  have hnorm := (tendsto_const_nhds (x := (0 : ℝ))).squeeze
    (by simpa using hreal.const_mul 2) (fun _ => norm_nonneg _) hdiff
  have hzero := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  change Tendsto (fun n => ∫ w, P (S' n w) ∂μ) atTop (𝓝 l) at h
  simpa only [sub_add_cancel, zero_add] using hzero.add h

/-- Remove the variance compensation once the bounded variance converges in probability
and the compensated expectations converge to one. -/
theorem tendsto_phase_of_compensated (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S V : ℕ → Ω → ℝ} (hS : ∀ n, Measurable (S n)) (hV : ∀ n, Measurable (V n))
    {v K θ : ℝ} (hv : 0 ≤ v)
    (hb : ∀ n, ∀ᵐ w ∂μ, 0 ≤ V n w ∧ V n w ≤ K)
    (hprob : InProb μ atTop V v)
    (hcomp : Tendsto (fun n => ∫ w,
      (Real.exp (θ^2 / 2 * V n w) : ℂ) * Complex.exp ((θ * S n w : ℝ) * Complex.I) ∂μ)
      atTop (𝓝 1)) :
    Tendsto (fun n => ∫ w, Complex.exp ((θ * S n w : ℝ) * Complex.I) ∂μ)
      atTop (𝓝 (Real.exp (-(θ^2 / 2 * v)) : ℂ)) := by
  let c := θ^2 / 2
  let H := Real.exp (c * K)
  let E := fun x : ℝ => Real.exp (-(c * x))
  let P := fun n w => Complex.exp ((θ * S n w : ℝ) * Complex.I)
  let Z := fun n w => (Real.exp (c * V n w) : ℂ) * P n w
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hH : 0 < H := Real.exp_pos _
  have hnP (n : ℕ) (w : Ω) : ‖P n w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hPm (n : ℕ) : Measurable (P n) := by
    have := hS n
    unfold P
    fun_prop
  have hZm (n : ℕ) : Measurable (Z n) := by
    have := hV n
    have := hPm n
    unfold Z
    fun_prop
  have hZn (n : ℕ) : ∀ᵐ w ∂μ, ‖Z n w‖ ≤ H := by
    filter_upwards [hb n] with w hw
    unfold Z
    rw [norm_mul, hnP, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw.2 hc)
  have hPi (n : ℕ) : Integrable (P n) μ :=
    Integrable.of_bound (hPm n).aestronglyMeasurable 1
      (Eventually.of_forall fun w => (hnP n w).le)
  have hZi (n : ℕ) : Integrable (Z n) μ :=
    Integrable.of_bound (hZm n).aestronglyMeasurable H (hZn n)
  have heq (n : ℕ) (w : Ω) :
      P n w - (E v : ℂ) * Z n w = Z n w * ((E (V n w) - E v : ℝ) : ℂ) := by
    have hE : (Real.exp (c * V n w) : ℂ) * (E (V n w) : ℂ) = 1 := by
      unfold E
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    have hcancel : Z n w * (E (V n w) : ℂ) = P n w := by
      change (↑(Real.exp (c * V n w)) * P n w) * ↑(E (V n w)) = P n w
      rw [mul_right_comm, hE, one_mul]
    rw [Complex.ofReal_sub, mul_sub, hcancel, mul_comm (Z n w) (E v : ℂ)]
  have hnorm : Tendsto (fun n => ‖(∫ w, P n w ∂μ) - (E v : ℂ) * ∫ w, Z n w ∂μ‖)
      atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hcont : Continuous E := by unfold E; fun_prop
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := v))
      (ε / (2 * H)) (by positivity)
    let B := fun n => {w | δ/2 < |V n w - v|}
    have ht := hprob (δ/2) (by positivity)
    have htReal : Tendsto (fun n => μ.real (B n)) atTop (𝓝 0) := by
      simpa [measureReal_def, B, Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
    have hsmall : ∀ᶠ n in atTop, (2*H) * μ.real (B n) < ε/2 :=
      (by simpa using htReal.const_mul (2*H) : Tendsto (fun n => (2*H) * μ.real (B n))
        atTop (𝓝 0)).eventually_lt_const (half_pos hε)
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hsmall
    refine ⟨n₀, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← integral_const_mul,
      ← integral_sub (hPi n) ((hZi n).const_mul _)]
    simp_rw [heq n]
    have hBm : MeasurableSet (B n) :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hV n).sub_const v))
    have hbig : ∀ᵐ w ∂μ, ‖Z n w * ((E (V n w) - E v : ℝ) : ℂ)‖ ≤ 2*H := by
      filter_upwards [hb n, hZn n] with w hw hzw
      have hv1 : E v ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc hv))
      have hw1 : E (V n w) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc hw.1))
      have hv0 : 0 ≤ E v := (Real.exp_pos _).le
      have hw0 : 0 ≤ E (V n w) := (Real.exp_pos _).le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm 2 H]
      exact mul_le_mul hzw (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) hH.le
    have hsm : ∀ᵐ w ∂μ, w ∉ B n →
        ‖Z n w * ((E (V n w) - E v : ℝ) : ℂ)‖ ≤ ε/2 := by
      filter_upwards [hZn n] with w hzw hw
      have hdx : dist (V n w) v < δ := by
        rw [Real.dist_eq]
        exact (le_of_not_gt hw).trans_lt (half_lt_self hδ)
      have hdy := hclose (x := V n w) hdx
      rw [Real.dist_eq] at hdy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ H * (ε/(2*H)) := mul_le_mul hzw hdy.le (abs_nonneg _) hH.le
        _ = ε/2 := by field_simp
    have hbound := norm_integral_le_of_bound_off_event μ hBm (half_pos hε).le hbig hsm
    exact hbound.trans_lt (by have := hn₀ n hn; linarith)
  change Tendsto (fun n => ∫ w, Z n w ∂μ) atTop (𝓝 1) at hcomp
  have hl := (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm).add (hcomp.const_mul (E v : ℂ))
  simpa only [sub_add_cancel, mul_one, zero_add] using hl


/-- Lindeberg forces the capped row's compensated characteristic function to tend to one. -/
theorem tendsto_compensated_phase_of_capped (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℕ → Filtration ℕ mΩ) (a : ℕ → ℕ → Ω → ℝ) (N : ℕ → ℕ) (K θ : ℝ)
    (ha : ∀ n k, Measurable[F n (k+1)] (a n k) ∧ MemLp (a n k) 2 μ ∧ μ[a n k | F n k] =ᵐ[μ] 0)
    (hcap : ∀ n, ∀ᵐ w ∂μ,
      variancePrefix (fun k => μ[(fun x => (a n k x)^2) | F n k]) (N n) w ≤ K)
    (hL : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ∑ k ∈ Finset.range (N n),
      ∫ w, tailEnergy ε (a n k) w ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, compensatedPhase θ (a n)
      (fun k => μ[(fun x => (a n k x)^2) | F n k]) (N n) w ∂μ) atTop (𝓝 1) := by
  let c := θ^2 / 2
  let H := Real.exp (c * K)
  let A := H * (Real.exp 1 * |θ|^3 * K)
  let B := H * H * c^2 * K
  let C := H * ((4 + Real.exp 1) * θ^2) + B
  let e := fun ε n => ∑ k ∈ Finset.range (N n), ∫ w, tailEnergy ε (a n k) w ∂μ
  let z := fun n => ∫ w, compensatedPhase θ (a n)
    (fun k => μ[(fun x => (a n k x)^2) | F n k]) (N n) w ∂μ
  have hB : 0 ≤ H * H * c^2 := by dsimp [H]; positivity
  have hest (n : ℕ) (η : ℝ) (hη : 0 ≤ η) (hθη : |θ| * η ≤ 1) :
      ‖z n - 1‖ ≤ A*η + B*η^2 + C * e η n := by
    have hp := compensated_phase_bound μ (F n) (a n) (N n) K θ η
      hη hθη (ha n) (hcap n)
    have hs := sum_sq_condVariance_le μ (F n) (a n) (N n) K η
      (fun k => (ha n k).1) (fun k => (ha n k).2.1) (hcap n)
    change ‖z n - 1‖ ≤ _ at hp
    refine hp.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hB)).trans_eq ?_)
    dsimp [A, B, C, H, c, e]
    ring
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hcont : Continuous (fun η : ℝ => A*η + B*η^2) := by fun_prop
  have H₁ : Tendsto (fun η : ℝ => A*η + B*η^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have H₂ : Tendsto (fun η : ℝ => |θ| * η) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Continuous (fun η : ℝ => |θ| * η) := continuous_const.mul continuous_id
    simpa using (hmul.tendsto 0).mono_left nhdsWithin_le_nhds
  have H₃ : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η, hηε, hθη, hη⟩ := ((H₁.eventually_lt_const (half_pos hε)).and
    ((H₂.eventually_lt_const (zero_lt_one : (0 : ℝ) < 1)).and H₃)).exists
  have htail : Tendsto (fun n => C * e η n) atTop (𝓝 0) := by
    simpa [e] using (hL η hη).const_mul C
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (htail.eventually_lt_const (half_pos hε))
  refine ⟨n₀, fun n hn => ?_⟩
  change dist (z n) 1 < ε
  rw [dist_eq_norm]
  exact (hest n η hη.le hθη.le).trans_lt (by have := hn₀ n hn; linarith)

end MartingaleArray

open MartingaleArray in
/-- A scalar triangular-array CLT under convergence of the predictable variance and
the (L^1) Lindeberg condition. -/
theorem martingaleArrayCLT : MartingaleArrayCLT := by
  intro Ω mΩ μ hμ F N a v hv ha hV hL
  let K := v+1
  have hK : 0 ≤ K := by dsimp [K]; linarith
  let q : ℕ → ℕ → Ω → ℝ := fun n k => μ[(fun x => (a n k x)^2) | F n k]
  let b := fun n => truncate (q n) (a n) K
  let p : ℕ → ℕ → Ω → ℝ := fun n k => μ[(fun x => (b n k x)^2) | F n k]
  let V := fun n => variancePrefix (q n) (N n)
  let V' := fun n => variancePrefix (p n) (N n)
  let S := fun n => variancePrefix (a n) (N n)
  let S' := fun n => variancePrefix (b n) (N n)
  let B := fun n => {w | K < V n w}
  have hb (n k : ℕ) : Measurable[F n (k+1)] (b n k) ∧ MemLp (b n k) 2 μ ∧
      μ[b n k | F n k] =ᵐ[μ] 0 := by
    have hh := truncate_step μ (F n) (a n) K k (ha n k).1 (ha n k).2.1 (ha n k).2.2
    exact ⟨hh.1, hh.2.1, hh.2.2.1⟩
  have hrow (n : ℕ) : ∀ᵐ w ∂μ, V' n w ≤ K ∧
      (V n w ≤ K → S' n w = S n w ∧ V' n w = V n w) :=
    truncate_row μ (F n) (a n) (N n) K hK (ha n)
  have hcap (n : ℕ) : ∀ᵐ w ∂μ, 0 ≤ V' n w ∧ V' n w ≤ K := by
    have hp : ∀ᵐ w ∂μ, ∀ k, 0 ≤ p n k w :=
      ae_all_iff.mpr fun k => condExp_nonneg (Eventually.of_forall fun w => sq_nonneg (b n k w))
    filter_upwards [hrow n, hp] with w hw hwp
    exact ⟨Finset.sum_nonneg fun k _ => hwp k, hw.1⟩
  have hBm (n : ℕ) : MeasurableSet (B n) := by
    have hVm : Measurable (V n) :=
      (variancePrefix_measurable (F n) (q := q n)
        (fun _ => stronglyMeasurable_condExp.measurable) (N n) (N n) (Nat.le_succ _)).mono
        ((F n).le _) le_rfl
    exact measurableSet_lt measurable_const hVm
  have hB : Tendsto (fun n => μ (B n)) atTop (𝓝 0) :=
    tendsto_measure_over_cap μ (V := V) hV (by dsimp [K]; linarith)
  have hVp : InProb μ atTop V' v :=
    inProb_of_eq_off_events μ hB
      (fun n => (hrow n).mono fun w hw h => (hw.2 (le_of_not_gt h)).2) hV
  have hLb (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => ∑ k ∈ Finset.range (N n), ∫ w, tailEnergy ε (b n k) w ∂μ) atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0 : ℝ))).squeeze (hL ε hε) ?_ ?_
    · exact fun n => Finset.sum_nonneg fun k _ => integral_nonneg (tailEnergy_nonneg ε (b n k))
    · intro n
      apply Finset.sum_le_sum
      intro k _
      exact integral_mono_of_nonneg (Eventually.of_forall (tailEnergy_nonneg ε (b n k)))
        (tailEnergy_integrable μ ((ha n k).1.mono ((F n).le _) le_rfl) (ha n k).2.1 ε)
        (Eventually.of_forall (tailEnergy_truncate_le (q n) (a n) K k ε))
  have hSm (n : ℕ) : Measurable (S n) :=
    Finset.measurable_sum _ fun k _ => (ha n k).1.mono ((F n).le _) le_rfl
  have hS'm (n : ℕ) : Measurable (S' n) :=
    Finset.measurable_sum _ fun k _ => (hb n k).1.mono ((F n).le _) le_rfl
  have hV'm (n : ℕ) : Measurable (V' n) :=
    (variancePrefix_measurable (F n) (q := p n)
      (fun _ => stronglyMeasurable_condExp.measurable) (N n) (N n) (Nat.le_succ _)).mono
      ((F n).le _) le_rfl
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro θ
  have hphase := tendsto_phase_of_compensated μ hS'm hV'm (θ := θ) hv hcap hVp
    (tendsto_compensated_phase_of_capped μ F b N K θ hb (fun n => (hcap n).mono fun _ h => h.2) hLb)
  have hphase' := tendsto_phase_of_eq_off_events μ hSm hS'm hBm hB
    (fun n => (hrow n).mono fun w hw h => (hw.2 (le_of_not_gt h)).1.symm) θ hphase
  have hchar (n : ℕ) :
      charFun (ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) (S n)) θ =
        ∫ w, Complex.exp ((θ * S n w : ℝ) * Complex.I) ∂μ := by
    change charFun (μ.map (S n)) θ = _
    rw [charFun_apply_real, integral_map (hSm n).aemeasurable]
    · apply integral_congr_ae
      exact Eventually.of_forall fun w => by push_cast; rfl
    · exact (show Continuous (fun x : ℝ => Complex.exp ((θ : ℂ) * x * Complex.I)) by
        fun_prop).aestronglyMeasurable
  have hgauss :
      charFun (gaussianReal 0 v.toNNReal) θ = (Real.exp (-(θ^2 / 2 * v)) : ℂ) := by
    rw [charFun_gaussianReal, Complex.ofReal_exp]
    have hvCast : ((v.toNNReal : ℝ) : ℂ) = (v : ℂ) :=
      congrArg Complex.ofReal (Real.coe_toNNReal v hv)
    congr 1
    push_cast
    rw [hvCast]
    ring
  change Tendsto (fun n => charFun (ProbabilityMeasure.map
    (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) (S n)) θ) atTop
    (𝓝 (charFun (gaussianReal 0 v.toNNReal) θ))
  simpa only [hchar, hgauss] using hphase'

end Ginibre.Fluct
