import Ginibre.Dyn.Force
import Mathlib.Probability.Distributions.Poisson.Basic

/-! The scalar Poisson estimate and the reduced Ginibre Palm force in L². -/

namespace Ginibre.Dyn.Force2

open MeasureTheory Filter Set ProbabilityTheory ComplexConjugate
open Ginibre.Finite Ginibre.ConfSpace GinibrePalm Ginibre.Dyn.Force
open scoped ENNReal NNReal Topology

noncomputable section

private def poissonWeight (m : ℝ≥0) (k : ℕ) : ℝ :=
  Real.exp (-(m : ℝ)) * (m : ℝ) ^ k / k.factorial

private theorem poissonWeight_nonneg (m : ℝ≥0) (k : ℕ) : 0 ≤ poissonWeight m k := by
  unfold poissonWeight
  positivity

private theorem hasSum_poissonWeight (m : ℝ≥0) : HasSum (poissonWeight m) 1 :=
  hasSum_one_poissonMeasure m

private theorem norm_phi_sq (j : ℕ) (z : ℂ) :
    ‖phi j z‖ ^ 2 =
      (Real.pi * (j.factorial : ℝ))⁻¹ * (‖z‖ ^ (2 * j) * Real.exp (-‖z‖ ^ 2)) := by
  rw [Gaudin.phi_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Gaudin.cphi_pos j), abs_of_pos (Real.exp_pos _), mul_pow, mul_pow,
    Gaudin.cphi_sq, ← Real.exp_nat_mul, ← pow_mul, mul_comm j 2]
  rw [show ((2 : ℕ) : ℝ) * (-‖z‖ ^ 2 / 2) = -‖z‖ ^ 2 by push_cast; ring]
  ring

/-- Radial change of variables t = |z|² for the disk mass of one orbital. -/
theorem orbitalDiskMass_eq_gamma {r : ℝ} (hr : 0 < r) (j : ℕ) :
    orbitalDiskMass r j = (∫ t in 0..r ^ 2, t ^ j * Real.exp (-t)) / j.factorial := by
  let q (x : ℝ) := x ^ (2 * j) * Real.exp (-x ^ 2)
  let D := Metric.ball (0 : ℂ) r
  have hp : (∫ z in D, q ‖z‖) =
      (∫ x in Ioo (0 : ℝ) r, x * q x) * (2 * Real.pi) := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
    have hf : (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 • D.indicator (fun z : ℂ => q ‖z‖) (Complex.polarCoord.symm p)) =
        ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          (Ioo (0 : ℝ) r).indicator (fun x => x * q x) p.1 * (1 : ℝ) := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have hx : 0 < p.1 := hp.1
      have he : Complex.polarCoord.symm p ∈ D ↔ p.1 ∈ Ioo (0 : ℝ) r := by
        simp [D, Metric.mem_ball, dist_zero_right, abs_of_pos hx, hx]
      dsimp only
      by_cases h : p.1 ∈ Ioo (0 : ℝ) r
      · rw [indicator_of_mem (he.mpr h), indicator_of_mem h, smul_eq_mul, mul_one,
          Complex.norm_polarCoord_symm, abs_of_pos hx]
      · rw [indicator_of_notMem (fun h' => h (he.mp h')), indicator_of_notMem h,
          smul_zero, zero_mul]
    rw [hf, Measure.volume_eq_prod, setIntegral_prod_mul
      ((Ioo (0 : ℝ) r).indicator (fun x => x * q x)) (fun _ : ℝ => (1 : ℝ)),
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (fun _ h => h.1)]
    congr 1
    rw [integral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  have hs := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := r)
    (f := fun x : ℝ => x ^ 2) (f' := fun x : ℝ => 2 * x)
    (g := fun t : ℝ => t ^ j * Real.exp (-t))
    (fun x _ => by simpa using hasDerivAt_pow 2 x) (by fun_prop) (by fun_prop)
  have hs' : 2 * (∫ x in 0..r, x * q x) = ∫ t in 0..r ^ 2, t ^ j * Real.exp (-t) := by
    rw [← intervalIntegral.integral_const_mul]
    simp only [Function.comp_apply, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
    rw [← hs]
    congr 1
    funext x
    simp only [q, ← pow_mul]
    ring
  unfold orbitalDiskMass
  simp_rw [norm_phi_sq]
  change (∫ z in D, (Real.pi * (j.factorial : ℝ))⁻¹ * q ‖z‖) = _
  have hI : (∫ x in Ioo (0 : ℝ) r, x * q x) = ∫ x in 0..r, x * q x := by
    rw [intervalIntegral.integral_of_le hr.le]
    exact setIntegral_congr_set Ioo_ae_eq_Ioc
  rw [integral_const_mul, hp, hI, ← hs']
  field_simp [Real.pi_ne_zero]

private theorem hasDerivAt_neg_exp_neg (t : ℝ) :
    HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-t)) t := by
  convert ((hasDerivAt_neg t).exp).neg using 1
  simp

private theorem gamma_zero (m : ℝ) :
    (∫ t in 0..m, t ^ (0 : ℕ) * Real.exp (-t)) = 1 - Real.exp (-m) := by
  rw [show (fun t : ℝ => t ^ (0 : ℕ) * Real.exp (-t)) = fun t => Real.exp (-t) from by
    ext t
    simp]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_neg_exp_neg t) ((by fun_prop : Continuous
      (fun t : ℝ => Real.exp (-t))).intervalIntegrable _ _)]
  simp [sub_eq_add_neg, add_comm]

private theorem gamma_succ (m : ℝ) (j : ℕ) :
    (∫ t in 0..m, t ^ (j + 1) * Real.exp (-t)) =
      (j + 1 : ℝ) * (∫ t in 0..m, t ^ j * Real.exp (-t)) - m ^ (j + 1) * Real.exp (-m) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := m) (u := fun t : ℝ => t ^ (j + 1)) (v := fun t : ℝ => -Real.exp (-t))
    (u' := fun t => (j + 1 : ℝ) * t ^ j) (v' := fun t => Real.exp (-t))
    (by fun_prop) (by fun_prop)
    (fun t _ => by simpa [Nat.cast_add] using hasDerivAt_pow (j + 1) t)
    (fun t _ => hasDerivAt_neg_exp_neg t)
    ((by fun_prop : Continuous (fun t : ℝ => (j + 1 : ℝ) * t ^ j)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-t))).intervalIntegrable _ _)
  have hm : (∫ t in 0..m, (j + 1 : ℝ) * t ^ j * -Real.exp (-t)) =
      -((j + 1 : ℝ) * ∫ t in 0..m, t ^ j * Real.exp (-t)) := by
    simp_rw [mul_neg, mul_assoc, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  rw [hm] at h
  simp only [zero_pow (Nat.succ_ne_zero j), zero_mul, sub_zero] at h
  linarith only [h]

private theorem normalized_gamma_eq (m : ℝ≥0) (j : ℕ) :
    (∫ t in 0..(m : ℝ), t ^ j * Real.exp (-t)) / (j.factorial : ℝ) =
      1 - ∑ k ∈ Finset.range (j + 1), poissonWeight m k := by
  induction j with
  | zero => simp [poissonWeight]
  | succ j ih =>
      rw [gamma_succ, Finset.sum_range_succ, ← sub_sub, ← ih, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_succ, sub_div]
      have hj : (j + 1 : ℝ) ≠ 0 := by positivity
      simp only [poissonWeight, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp [hj]

private theorem poisson_cdf (m : ℝ≥0) (j : ℕ) :
    (poissonMeasure m).real (Iic j) = ∑ k ∈ Finset.range (j + 1), poissonWeight m k := by
  classical
  have he : Iic j = ⋃ k ∈ Finset.range (j + 1), ({k} : Set ℕ) := by
    ext k
    simp
  rw [he, measureReal_biUnion_finset]
  · exact Finset.sum_congr rfl (fun k _ => poissonMeasure_real_singleton m k)
  · intro x _ y _ hxy
    simpa using hxy
  · intro k _
    exact measurableSet_singleton _

/-- The disk mass is the strict upper Poisson tail, including its boundary convention. -/
theorem orbitalDiskMass_eq_poisson_tail {r : ℝ} (hr : 0 < r) (j : ℕ) :
    orbitalDiskMass r j = (poissonMeasure ⟨r ^ 2, sq_nonneg r⟩).real (Ioi j) := by
  let m : ℝ≥0 := ⟨r ^ 2, sq_nonneg r⟩
  rw [orbitalDiskMass_eq_gamma hr]
  change _ = (poissonMeasure m).real (Ioi j)
  rw [show r ^ 2 = (m : ℝ) from rfl, normalized_gamma_eq, ← poisson_cdf, ← compl_Iic,
    measureReal_compl (MeasurableSet.of_discrete : MeasurableSet (Iic j))]
  simp

/-- Exact mass of the lowest orbital. -/
theorem orbitalDiskMass_zero {r : ℝ} (hr : 0 < r) :
    orbitalDiskMass r 0 = 1 - Real.exp (-r ^ 2) := by
  rw [orbitalDiskMass_eq_gamma hr, gamma_zero]
  simp

private theorem poissonWeight_first (m : ℝ≥0) (k : ℕ) :
    poissonWeight m (k + 1) * (k + 1 : ℝ) = (m : ℝ) * poissonWeight m k := by
  simp only [poissonWeight, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp

private theorem poissonWeight_second (m : ℝ≥0) (k : ℕ) :
    poissonWeight m (k + 2) * ((k + 2 : ℝ) * (k + 1)) =
      (m : ℝ) ^ 2 * poissonWeight m k := by
  calc
    _ = (m : ℝ) * (poissonWeight m (k + 1) * (k + 1 : ℝ)) := by
      have h : poissonWeight m (k + 2) * (k + 2 : ℝ) =
          (m : ℝ) * poissonWeight m (k + 1) := by
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
          poissonWeight_first m (k + 1)
      rw [← mul_assoc, h, mul_assoc]
    _ = _ := by rw [poissonWeight_first]; ring

private theorem poisson_first (m : ℝ≥0) :
    Integrable (fun k : ℕ => (k : ℝ)) (poissonMeasure m) ∧
      (∫ k : ℕ, (k : ℝ) ∂poissonMeasure m) = m := by
  have hs : HasSum (fun k : ℕ => poissonWeight m k * (k : ℝ)) m := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_add,
      Nat.cast_one, poissonWeight_first, mul_one] using
      (hasSum_poissonWeight m).mul_left (m : ℝ)
  have hi : Integrable (fun k : ℕ => (k : ℝ)) (poissonMeasure m) := by
    rw [integrable_poissonMeasure_iff]
    change Summable (fun k : ℕ => poissonWeight m k * ‖(k : ℝ)‖)
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hs.summable
  exact ⟨hi, (integral_poissonMeasure' hi).trans hs.tsum_eq⟩

private theorem poisson_second (m : ℝ≥0) :
    Integrable (fun k : ℕ => (k : ℝ) ^ 2) (poissonMeasure m) ∧
      (∫ k : ℕ, (k : ℝ) ^ 2 ∂poissonMeasure m) = (m : ℝ) ^ 2 + m := by
  have hs : HasSum (fun k : ℕ => poissonWeight m k * ((k : ℝ) * ((k : ℝ) - 1))) ((m : ℝ) ^ 2) := by
    apply (hasSum_nat_add_iff' 2).mp
    have hb (k : ℕ) : ((k : ℝ) + 2) - 1 = (k : ℝ) + 1 := by ring
    simpa [Finset.sum_range_succ, Nat.cast_add, hb, poissonWeight_second] using
      (hasSum_poissonWeight m).mul_left ((m : ℝ) ^ 2)
  have hs' : HasSum (fun k : ℕ => poissonWeight m k * (k : ℝ) ^ 2) ((m : ℝ) ^ 2 + m) := by
    have h := (hasSum_integral_poissonMeasure (poisson_first m).1)
    rw [(poisson_first m).2] at h
    convert hs.add h using 1
    ext k
    change _ = poissonWeight m k * ((k : ℝ) * ((k : ℝ) - 1)) + poissonWeight m k * (k : ℝ)
    ring
  have hi : Integrable (fun k : ℕ => (k : ℝ) ^ 2) (poissonMeasure m) := by
    rw [integrable_poissonMeasure_iff]
    change Summable (fun k : ℕ => poissonWeight m k * ‖(k : ℝ) ^ 2‖)
    simpa only [Real.norm_of_nonneg (sq_nonneg (_ : ℝ))] using hs'.summable
  exact ⟨hi, (integral_poissonMeasure' hi).trans hs'.tsum_eq⟩

private def poissonProd (m : ℝ≥0) : Measure (ℕ × ℕ) :=
  (poissonMeasure m).prod (poissonMeasure m)

private instance poissonProd_isProbabilityMeasure (m : ℝ≥0) : IsProbabilityMeasure (poissonProd m) := by
  unfold poissonProd
  infer_instance

private def positiveDiff (p : ℕ × ℕ) : ℝ :=
  max ((p.1 : ℝ) - p.2) 0

private def invSucc (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

private theorem invSucc_nonneg (k : ℕ) : 0 ≤ invSucc k := by
  unfold invSucc
  positivity

private theorem positiveDiff_sq (m : ℝ≥0) :
    Integrable (fun p => positiveDiff p ^ 2) (poissonProd m) ∧
      (∫ p, positiveDiff p ^ 2 ∂poissonProd m) = m := by
  let μ := poissonMeasure m
  let a : ℕ × ℕ → ℝ := fun p => (p.1 : ℝ) ^ 2
  let c : ℕ × ℕ → ℝ := fun p => (p.2 : ℝ) ^ 2
  let d : ℕ × ℕ → ℝ := fun p => (p.1 : ℝ) * (p.2 : ℝ)
  have ha : Integrable a (poissonProd m) := (poisson_second m).1.comp_fst μ
  have hc : Integrable c (poissonProd m) := (poisson_second m).1.comp_snd μ
  have hd : Integrable d (poissonProd m) := (poisson_first m).1.mul_prod (poisson_first m).1
  have he (p : ℕ × ℕ) : ((p.1 : ℝ) - p.2) ^ 2 = a p + c p - 2 * d p := by
    dsimp [a, c, d]
    ring
  have hi : Integrable (fun p : ℕ × ℕ => ((p.1 : ℝ) - p.2) ^ 2) (poissonProd m) := by
    simp_rw [he]
    exact (ha.add hc).sub (hd.const_mul 2)
  have hs : (∫ p : ℕ × ℕ, ((p.1 : ℝ) - p.2) ^ 2 ∂poissonProd m) = 2 * (m : ℝ) := by
    simp_rw [he]
    change (∫ p, (a + c) p - 2 * d p ∂poissonProd m) = _
    rw [integral_sub (ha.add hc) (hd.const_mul 2)]
    change (∫ p, a p + c p ∂poissonProd m) - (∫ p, 2 * d p ∂poissonProd m) = _
    rw [integral_add ha hc, integral_const_mul]
    rw [show (∫ p, a p ∂poissonProd m) = (m : ℝ) ^ 2 + m from by
      unfold a poissonProd
      rw [integral_fun_fst (fun k : ℕ => (k : ℝ) ^ 2), probReal_univ, one_smul, (poisson_second m).2]]
    rw [show (∫ p, c p ∂poissonProd m) = (m : ℝ) ^ 2 + m from by
      unfold c poissonProd
      rw [integral_fun_snd (fun k : ℕ => (k : ℝ) ^ 2), probReal_univ, one_smul, (poisson_second m).2]]
    rw [show (∫ p, d p ∂poissonProd m) = (m : ℝ) * m from by
      unfold d poissonProd
      rw [integral_prod_mul (fun k : ℕ => (k : ℝ)) (fun k : ℕ => (k : ℝ)), (poisson_first m).2]]
    ring
  have hi_pos : Integrable (fun p => positiveDiff p ^ 2) (poissonProd m) := by
    refine hi.mono' (Measurable.of_discrete.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_total ((p.1 : ℝ) - p.2) 0 with h | h
    · simp [positiveDiff, max_eq_right h, sq_nonneg]
    · simp [positiveDiff, max_eq_left h]
  have hsplit (p : ℕ × ℕ) :
      ((p.1 : ℝ) - p.2) ^ 2 = positiveDiff p ^ 2 + positiveDiff p.swap ^ 2 := by
    dsimp [positiveDiff]
    rcases le_total ((p.1 : ℝ) - p.2) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
  refine ⟨hi_pos, ?_⟩
  have hswap : (∫ p, positiveDiff p.swap ^ 2 ∂poissonProd m) =
      ∫ p, positiveDiff p ^ 2 ∂poissonProd m :=
    integral_prod_swap (fun p => positiveDiff p ^ 2)
  simp_rw [hsplit] at hs
  have hi_swap : Integrable (fun p => positiveDiff p.swap ^ 2) (poissonProd m) := hi_pos.swap
  rw [integral_add hi_pos hi_swap, hswap] at hs
  linarith only [hs]

private theorem invSucc_sq (m : ℝ≥0) (hm : 0 < (m : ℝ)) :
    Integrable (fun k => invSucc k ^ 2) (poissonMeasure m) ∧
      (∫ k, invSucc k ^ 2 ∂poissonMeasure m) ≤ 2 / (m : ℝ) ^ 2 := by
  let f (k : ℕ) : ℝ := 1 / (((k : ℝ) + 1) * (k + 2))
  have hshift (k : ℕ) : poissonWeight m k * f k = poissonWeight m (k + 2) / (m : ℝ) ^ 2 := by
    have hw := poissonWeight_second m k
    dsimp [f]
    have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (k + 2 : ℝ) ≠ 0 := by positivity
    field_simp [ne_of_gt hm, h1, h2]
    linear_combination -hw
  have hsum : HasSum (fun k => poissonWeight m k * f k)
      ((1 - ∑ k ∈ Finset.range 2, poissonWeight m k) / (m : ℝ) ^ 2) := by
    simp_rw [hshift]
    exact ((hasSum_nat_add_iff' 2).mpr (hasSum_poissonWeight m)).div_const _
  have hfn (k : ℕ) : 0 ≤ f k := by dsimp [f]; positivity
  have hf : Integrable f (poissonMeasure m) := by
    rw [integrable_poissonMeasure_iff]
    change Summable (fun k => poissonWeight m k * ‖f k‖)
    simpa only [Real.norm_of_nonneg (hfn _)] using hsum.summable
  have hfval : (∫ k, f k ∂poissonMeasure m) =
      (1 - ∑ k ∈ Finset.range 2, poissonWeight m k) / (m : ℝ) ^ 2 :=
    (integral_poissonMeasure' hf).trans hsum.tsum_eq
  have hp (k : ℕ) : invSucc k ^ 2 ≤ 2 * f k := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    dsimp [invSucc, f]
    have h1 : 0 < (k + 1 : ℝ) := by positivity
    have h2 : 0 < (k + 2 : ℝ) := by positivity
    field_simp
    nlinarith
  have hi : Integrable (fun k => invSucc k ^ 2) (poissonMeasure m) :=
    (hf.const_mul 2).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun k => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hp k)
  refine ⟨hi, (integral_mono hi (hf.const_mul 2) hp).trans ?_⟩
  rw [integral_const_mul, hfval, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (by linarith [Finset.sum_nonneg (s := Finset.range 2) (fun k _ => poissonWeight_nonneg m k)])
    (sq_nonneg _)

private def crossing (j : ℕ) : Set (ℕ × ℕ) := Ioi j ×ˢ Iic j

private def crossingSum (N : ℕ) (p : ℕ × ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, (crossing j).indicator (fun _ => (j + 1 : ℝ)⁻¹) p

private theorem crossingSum_le (N : ℕ) (p : ℕ × ℕ) :
    crossingSum N p ≤ positiveDiff p * invSucc p.2 := by
  classical
  have hmem (j : ℕ) : p ∈ crossing j ↔ j ∈ Finset.Ico p.2 p.1 := by
    simp [crossing, and_comm]
  have he : crossingSum N p =
      ∑ j ∈ (Finset.range N).filter (fun j => j ∈ Finset.Ico p.2 p.1), (j + 1 : ℝ)⁻¹ := by
    simp only [crossingSum, indicator_apply, hmem, Finset.sum_filter]
  rw [he]
  calc
    _ ≤ ∑ j ∈ Finset.Ico p.2 p.1, (j + 1 : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => (Finset.mem_filter.mp hj).2)
        (fun j _ _ => by positivity)
    _ ≤ ∑ _j ∈ Finset.Ico p.2 p.1, invSucc p.2 := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : (p.2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      unfold invSucc
      exact (inv_le_inv₀ (show 0 < (j + 1 : ℝ) by positivity)
        (show 0 < (p.2 + 1 : ℝ) by positivity)).mpr (by linarith)
    _ = positiveDiff p * invSucc p.2 := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      congr 1
      unfold positiveDiff
      by_cases hp : p.2 ≤ p.1
      · rw [Nat.cast_sub hp, max_eq_left (by exact sub_nonneg.mpr (by exact_mod_cast hp))]
      · have hp' : p.1 ≤ p.2 := le_of_not_ge hp
        rw [Nat.sub_eq_zero_of_le hp', Nat.cast_zero,
          max_eq_right (sub_nonpos.mpr (by exact_mod_cast hp'))]

private theorem integral_crossingSum (m : ℝ≥0) (N : ℕ) :
    Integrable (crossingSum N) (poissonProd m) ∧
      (∫ p, crossingSum N p ∂poissonProd m) =
        ∑ j ∈ Finset.range N, (poissonMeasure m).real (Ioi j) *
          (poissonMeasure m).real (Iic j) / (j + 1 : ℝ) := by
  have hi (j : ℕ) : Integrable ((crossing j).indicator (fun _ => (j + 1 : ℝ)⁻¹))
      (poissonProd m) :=
    (integrable_const _).indicator MeasurableSet.of_discrete
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  unfold crossingSum
  rw [integral_finsetSum _ (fun j _ => hi j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul,
    poissonProd, crossing, measureReal_prod_prod, div_eq_mul_inv]

private theorem poisson_mixed_tail_bound (m : ℝ≥0) (hm : 0 < (m : ℝ)) (N : ℕ) :
    (∑ j ∈ Finset.range N, (poissonMeasure m).real (Ioi j) *
          (poissonMeasure m).real (Iic j) / (j + 1 : ℝ)) ≤ Real.sqrt (2 / (m : ℝ)) := by
  let μ := poissonProd m
  let Y (p : ℕ × ℕ) := invSucc p.2
  have hY : Integrable (fun p => Y p ^ 2) μ :=
    (invSucc_sq m hm).1.comp_snd (poissonMeasure m)
  have hA : MemLp positiveDiff 2 μ :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      (positiveDiff_sq m).1
  have hB : MemLp Y 2 μ :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr hY
  have hA0 : 0 ≤ᵐ[μ] positiveDiff := ae_of_all _ (fun p => le_max_right _ _)
  have hB0 : 0 ≤ᵐ[μ] Y := ae_of_all _ (fun p => invSucc_nonneg p.2)
  have hHolder : (∫ p, positiveDiff p * Y p ∂μ) ≤
      Real.sqrt (∫ p, positiveDiff p ^ 2 ∂μ) * Real.sqrt (∫ p, Y p ^ 2 ∂μ) := by
    have hc : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
    simpa only [ENNReal.ofReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow] using
      integral_mul_le_Lp_mul_Lq_of_nonneg hc hA0 hB0
        (by simpa using hA) (by simpa using hB)
  have hYu : (∫ p, Y p ^ 2 ∂μ) ≤ 2 / (m : ℝ) ^ 2 := by
    dsimp only [Y, μ, poissonProd]
    rw [integral_fun_snd (fun k => invSucc k ^ 2), probReal_univ, one_smul]
    exact (invSucc_sq m hm).2
  rw [← (integral_crossingSum m N).2]
  calc
    _ ≤ ∫ p, positiveDiff p * Y p ∂μ :=
      integral_mono (integral_crossingSum m N).1 (hA.integrable_mul hB) (crossingSum_le N)
    _ ≤ _ := hHolder
    _ ≤ Real.sqrt (m : ℝ) * Real.sqrt (2 / (m : ℝ) ^ 2) := by
      rw [show (∫ p, positiveDiff p ^ 2 ∂μ) = m from (positiveDiff_sq m).2]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hYu) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← Real.sqrt_mul hm.le]
      congr 1
      field_simp

/-- Uniform bound on every finite section of the disk-mass variance series. -/
theorem sum_orbitalDiskMass_le {r : ℝ} (hr : 0 < r) (N : ℕ) :
    (∑ j ∈ Finset.range N, orbitalDiskMass r j * (1 - orbitalDiskMass r j) / (j + 1 : ℝ))
      ≤ Real.sqrt 2 / r := by
  let m : ℝ≥0 := ⟨r ^ 2, sq_nonneg r⟩
  have hm : 0 < (m : ℝ) := sq_pos_of_pos hr
  have hcomp (j : ℕ) : 1 - (poissonMeasure m).real (Ioi j) = (poissonMeasure m).real (Iic j) := by
    rw [← compl_Ioi, measureReal_compl (MeasurableSet.of_discrete : MeasurableSet (Ioi j)),
      probReal_univ]
  simp_rw [orbitalDiskMass_eq_poisson_tail hr]
  change (∑ j ∈ Finset.range N, (poissonMeasure m).real (Ioi j) *
    (1 - (poissonMeasure m).real (Ioi j)) / (j + 1 : ℝ)) ≤ _
  simp_rw [hcomp]
  have hb := poisson_mixed_tail_bound m hm N
  rwa [show (m : ℝ) = r ^ 2 from rfl, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_sq hr.le] at hb

/-- The nonnegative disk-mass series is summable and has the same bound as its sections. -/
theorem tsum_orbitalDiskMass_le {r : ℝ} (hr : 0 < r) :
    Summable (fun j : ℕ =>
      orbitalDiskMass r j * (1 - orbitalDiskMass r j) / (j + 1 : ℝ)) ∧
    (∑' j : ℕ, orbitalDiskMass r j * (1 - orbitalDiskMass r j) / (j + 1 : ℝ))
      ≤ Real.sqrt 2 / r := by
  have hs := summable_of_sum_range_le (fun j => div_nonneg
    (mul_nonneg (orbitalDiskMass_nonneg r j) (sub_nonneg.mpr (orbitalDiskMass_le_one r j)))
    (by positivity : (0 : ℝ) ≤ (j : ℕ) + 1)) (sum_orbitalDiskMass_le hr)
  exact ⟨hs, hs.tsum_le_of_sum_range_le (sum_orbitalDiskMass_le hr)⟩

/-- Quantitative Cauchy estimate for the strict pole cutoffs in Palm L². -/
theorem poleCutoff_dist_sq_le {r u : ℝ} (hr : 0 < r) (hru : r ≤ u) :
    ‖poleCutoffLp u - poleCutoffLp r‖ ^ 2 ≤
      Real.exp (-r ^ 2) + Real.sqrt 2 / r + Real.sqrt 2 / u :=
  poleCutoff_dist_sq_le_of_mass_bounds (fun _ hr => orbitalDiskMass_zero hr)
    (fun _ hr => sum_orbitalDiskMass_le hr) hr hru

theorem exists_poleLimitLp : ∃! S : Lp ℂ 2 palmLaw, Tendsto poleCutoffLp atTop (𝓝 S) :=
  exists_poleLimitLp_of_rate (fun hr hru => poleCutoff_dist_sq_le hr hru)

/-- The unique \(L^2\) limit of the reciprocal pole cutoffs. -/
def S : Lp ℂ 2 palmLaw := Classical.choose exists_poleLimitLp.exists

theorem tendsto_poleCutoffLp : Tendsto poleCutoffLp atTop (𝓝 S) :=
  Classical.choose_spec exists_poleLimitLp.exists

theorem S_norm_sq : ‖S‖ ^ 2 = 1 :=
  tendsto_nhds_unique (tendsto_poleCutoffLp.norm.pow 2)
    (tendsto_poleCutoff_norm_sq_of_mass_bound (fun _ hr => sum_orbitalDiskMass_le hr))

theorem S_memLp : MemLp (fun η : Conf => S η) 2 palmLaw := Lp.memLp S

/-- The complex Palm force is minus the complex conjugate of the pole limit. -/
def b : Conf → ℂ := forceOfLp S

theorem b_memLp : MemLp b 2 palmLaw := forceOfLp_memLp S

/-- The force cutoffs converge in the same Palm \(L^2\) space. -/
theorem tendsto_forceCutoffLp :
    Tendsto (fun r => (forceOfLp_memLp (poleCutoffLp r)).toLp (forceOfLp (poleCutoffLp r)))
      atTop (𝓝 (b_memLp.toLp b)) := by
  let L := (-Complex.conjCLE.toContinuousLinearMap).compLpL 2 palmLaw
  have he (s : Lp ℂ 2 palmLaw) : L s = (forceOfLp_memLp s).toLp (forceOfLp s) := by
    apply Lp.ext
    exact (ContinuousLinearMap.coeFn_compLpL (-Complex.conjCLE.toContinuousLinearMap) s).trans
      (forceOfLp_memLp s).coeFn_toLp.symm
  simpa only [Function.comp_def, he, b] using L.continuous.continuousAt.tendsto.comp
    tendsto_poleCutoffLp

theorem b_norm_sq : ‖b_memLp.toLp b‖ ^ 2 = 1 := by
  rw [← S_norm_sq, norm_toLp_sq_eq_integral b_memLp]
  have hS := norm_toLp_sq_eq_integral (Lp.memLp S)
  rw [Lp.toLp_coeFn] at hS
  rw [hS]
  congr 1
  funext η
  simp [b, forceOfLp]

open GinibrePalmRot Ginibre.Static.DS0 in
/-- The Palm force has zero mean by quarter-turn invariance. -/
theorem b_mean : (∫ η, b η ∂palmLaw) = 0 := by
  have hrot := poleLimit_quarter_of_tendsto tendsto_poleCutoffLp
  have hm := measurePreserving_rotConf_palmLaw quarter
  have hs : (∫ η : Conf, S η ∂palmLaw) = (-Complex.I) * ∫ η : Conf, S η ∂palmLaw := by
    calc
      _ = ∫ η : Conf, S (rotConf quarter η) ∂palmLaw := (hm.integral_comp' (fun η => S η)).symm
      _ = ∫ η : Conf, (-Complex.I) * S η ∂palmLaw := integral_congr_ae hrot
      _ = _ := integral_const_mul _ _
  have he : (∫ η : Conf, S η ∂palmLaw) = 0 := by
    have hprod : (1 + Complex.I) * (∫ η : Conf, S η ∂palmLaw) = 0 := by
      linear_combination hs
    exact (mul_eq_zero.mp hprod).resolve_left (by intro h; simpa using congrArg Complex.re h)
  change (∫ η : Conf, -conj (S η) ∂palmLaw) = 0
  rw [integral_neg, integral_conj, he]
  simp

/-- Projection of the force onto a real direction e ∈ ℂ. -/
def bDir (e : ℂ) : Conf → ℝ := forceDirOfLp S e

theorem bDir_memLp (e : ℂ) : MemLp (bDir e) 2 palmLaw := forceDirOfLp_memLp S e

theorem bDir_norm_sq (e : ℂ) :
    ‖(bDir_memLp e).toLp (bDir e)‖ ^ 2 = ‖e‖ ^ 2 / 2 := by
  simpa only [bDir, S_norm_sq, mul_one] using forceDirOfLp_norm_sq_of_tendsto tendsto_poleCutoffLp e

end
end Ginibre.Dyn.Force2
