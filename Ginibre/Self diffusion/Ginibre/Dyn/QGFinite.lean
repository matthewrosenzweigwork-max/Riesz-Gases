import Ginibre.Dyn.QGStats
import Ginibre.Dyn.SectorLift
import Ginibre.Limit.RestrictedTransport

/-! The retained finite window joint and the R2 comparison. -/

namespace Ginibre.Dyn.QGFinite

open MeasureTheory Set Metric Filter
open Ginibre.ConfSpace Ginibre.Finite GinibreLimit
open scoped ENNReal

noncomputable section

def inside (R : ℝ) (m : ℕ) : Set (Fin m → ℂ) :=
  Set.univ.pi fun _ => ball 0 R

def retained (R : ℝ) (k n : ℕ) : Set (Fin n → ℂ) :=
  (Set.univ.pi fun _ => (ball 0 R)ᶜ) ∩ ofTuple ⁻¹' QGStats.good R k

def W (R : ℝ) (m : ℕ) : Measure (Fin m → ℂ) :=
  (volume.restrict (inside R m)).withDensity fun x => ENNReal.ofReal (wt x)

def LRadius (R : ℝ) : ℝ := 2 * R + R ^ 2 + (4 / 3) * R ^ 3

def delta (R : ℝ) (k : ℕ) : ℝ := (1 + (k : ℝ) * R)⁻¹

def lower (R : ℝ) (k m : ℕ) : ℝ :=
  Real.exp (-(m : ℝ) * LRadius R * k) * delta R k ^ (2 * m * k)

def upper (R : ℝ) (k m : ℕ) : ℝ :=
  Real.exp ((m : ℝ) * LRadius R * k) * (2 : ℝ) ^ (2 * m * k)

def crossProduct {n m : ℕ} (y : Fin n → ℂ) (x : Fin m → ℂ) : ℝ :=
  ∏ j, ∏ i, ‖1 - x i / y j‖ ^ 2

def exteriorWeight (m : ℕ) {n : ℕ} (y : Fin n → ℂ) : ℝ :=
  wt y * ∏ j, ‖y j‖ ^ (2 * m)

def exteriorMeasure (R : ℝ) (k m n : ℕ) : Measure (Fin n → ℂ) :=
  ((Nat.choose (m + n) m : ℝ≥0∞) / ENNReal.ofReal (Zfin (m + n))) •
    (volume.restrict (retained R k n)).withDensity
      (fun y => ENNReal.ofReal (exteriorWeight m y))

def joint (R : ℝ) (k m N : ℕ) : Measure (Conf × (Fin m → ℂ)) :=
  SectorLift.windowJoint ((gin N : Measure Conf).restrict
    (SectorLift.sectorSet (ball 0 R) m ∩ QGStats.exterior R ⁻¹' QGStats.good R k)) (ball 0 R) m

def densityJoint (R : ℝ) (k m n : ℕ) : Measure (Conf × (Fin m → ℂ)) :=
  (((exteriorMeasure R k m n).prod (W R m)).withDensity
    fun p => ENNReal.ofReal (crossProduct p.1 p.2)).map fun p => (ofTuple p.1, p.2)

/-- The precise finite density identity used by the comparison. Here `n` is `N - m`. -/
def FiniteDensityIdentity (R : ℝ) (k m n : ℕ) : Prop :=
  joint R k m (m + n) = densityJoint R k m n

theorem measurableSet_inside (R : ℝ) (m : ℕ) : MeasurableSet (inside R m) :=
  MeasurableSet.univ_pi fun _ => measurableSet_ball

theorem measurableSet_retained (R : ℝ) (k n : ℕ) : MeasurableSet (retained R k n) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_ball.compl).inter
    ((QGStats.measurableSet_good R k).preimage (measurable_ofTuple n))

private theorem density_measurable (m : ℕ) :
    Measurable (fun x : Fin m → ℂ => ENNReal.ofReal (wt x)) :=
  (continuous_wt m).measurable.ennreal_ofReal

private theorem crossProduct_measurable (n m : ℕ) :
    Measurable (fun p : (Fin n → ℂ) × (Fin m → ℂ) => ENNReal.ofReal (crossProduct p.1 p.2)) := by
  unfold crossProduct
  fun_prop

theorem W_univ_lt_top (R : ℝ) (m : ℕ) : W R m univ < ⊤ := by
  rw [W, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_wt m)
    (Eventually.of_forall wt_nonneg)]
  exact ENNReal.ofReal_lt_top

private instance W_isFinite (R : ℝ) (m : ℕ) : IsFiniteMeasure (W R m) := ⟨W_univ_lt_top R m⟩

private theorem ae_inside (R : ℝ) (m : ℕ) : ∀ᵐ x ∂W R m, x ∈ inside R m :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (measurableSet_inside R m))

private theorem ae_retained (R : ℝ) (k m n : ℕ) :
    ∀ᵐ y ∂exteriorMeasure R k m n, y ∈ retained R k n := by
  refine Measure.smul_absolutelyContinuous.ae_le ?_
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (measurableSet_retained R k n))

theorem W_univ_pos {R : ℝ} (hR : 0 < R) (m : ℕ) : 0 < W R m univ := by
  let t : ℝ := R / ((m : ℝ) + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  let x : Fin m → ℂ := fun j => ((t * (j.val : ℝ) : ℝ) : ℂ)
  have hx : x ∈ inside R m := by
    simp only [inside, mem_univ_pi, mem_ball, dist_zero_right]
    intro j
    have hj : (j.val : ℝ) < m + 1 := by exact_mod_cast (j.isLt.trans (Nat.lt_succ_self m))
    rw [show x j = ((t * (j.val : ℝ) : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    calc t * (j.val : ℝ) < t * ((m : ℝ) + 1) := mul_lt_mul_of_pos_left hj ht
      _ = R := div_mul_cancel₀ _ (by positivity)
  have hwt : 0 < wt x := by
    unfold wt vdm2
    refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun j _ => Finset.prod_pos fun l hl => ?_)
    have hne : x j - x l ≠ 0 := by
      intro h
      have hh : t * (j.val : ℝ) = t * (l.val : ℝ) :=
        Complex.ofReal_injective (sub_eq_zero.mp h)
      have hvals := (mul_left_cancel₀ ht.ne' hh)
      exact (Finset.mem_Ioi.mp hl).ne (Fin.ext (by exact_mod_cast hvals))
    exact pow_pos (norm_pos_iff.mpr hne) _
  have hopen : IsOpen (inside R m ∩ {x : Fin m → ℂ | 0 < wt x}) :=
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_ball).inter
      (isOpen_lt continuous_const (continuous_wt m))
  rw [W, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_pos_iff_support (density_measurable m), Measure.restrict_apply]
  · refine (hopen.measure_pos volume ⟨x, hx, hwt⟩).trans_le (measure_mono ?_)
    intro p hp
    exact ⟨(ENNReal.ofReal_pos.mpr hp.2).ne', hp.1⟩
  · exact (measurableSet_support (density_measurable m))

/-- R2 remainder for the logarithm of the squared modulus. -/
theorem abs_log_factor_remainder (u : ℂ) (hu : ‖u‖ ≤ 1 / 2) :
    |2 * Real.log ‖1 - u‖ + 2 * (u + u ^ 2 / 2).re| ≤ (4 / 3) * ‖u‖ ^ 3 := by
  have hu1 : ‖-u‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_sub_logTaylor_le 2 hu1
  have hT : Complex.logTaylor 3 (-u) = -u - u ^ 2 / 2 := by
    simp [Complex.logTaylor, Finset.sum_range_succ]
    ring
  rw [hT, norm_neg] at h
  have hre : Real.log ‖1 - u‖ + (u + u ^ 2 / 2).re =
      (Complex.log (1 + -u) - (-u - u ^ 2 / 2)).re := by
    rw [← Complex.log_re]
    simp only [Complex.neg_re, Complex.add_re, sub_eq_add_neg]
    ring
  have hi : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hbound : |Real.log ‖1 - u‖ + (u + u ^ 2 / 2).re| ≤ 2 * ‖u‖ ^ 3 / 3 := by
    rw [hre]
    refine (Complex.abs_re_le_norm _).trans (h.trans ?_)
    norm_num
    have := mul_le_mul_of_nonneg_left hi (pow_nonneg (norm_nonneg u) 3)
    linarith
  rw [← mul_add, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith

private def far {n : ℕ} (R : ℝ) (y : Fin n → ℂ) : Finset (Fin n) :=
  Finset.univ.filter fun j => 2 * R < ‖y j‖

private def near {n : ℕ} (R : ℝ) (y : Fin n → ℂ) : Finset (Fin n) :=
  Finset.univ.filter fun j => ¬ 2 * R < ‖y j‖

private theorem retained_bounds {R : ℝ} {k n : ℕ} {y : Fin n → ℂ}
    (hy : y ∈ retained R k n) :
    (∀ j, R + 1 / (k : ℝ) ≤ ‖y j‖) ∧ (near R y).card ≤ k ∧
    (∑ j ∈ far R y, ‖y j‖⁻¹ ^ 3) ≤ k ∧
    (∀ a : ℕ, a = 1 ∨ a = 2 → ‖∑ j ∈ far R y, (y j)⁻¹ ^ a‖ ≤ k) := by
  classical
  have hyext (j : Fin n) : R ≤ ‖y j‖ := by
    simpa [mem_ball, dist_zero_right] using (mem_univ_pi.mp hy.1 j)
  have hfin : (ofTuple y).toMeasure univ < ⊤ := by
    rw [ofTuple_toMeasure, conf_apply_eq_card y MeasurableSet.univ]
    exact ENNReal.natCast_lt_top _
  have hg : ofTuple y ∈ QGStats.good R k := hy.2
  have hH := hg.1
  rw [QGStats.H_of_finite R hfin] at hH
  have hcount : (ofTuple y).toMeasure (QGStats.nearAnnulus R) = (near R y).card := by
    rw [QGStats.nearAnnulus, ofTuple_toMeasure,
      conf_apply_eq_card y (isClosed_closedBall.measurableSet.diff measurableSet_ball)]
    congr 1
    congr 1
    ext j
    simp [near, mem_closedBall, mem_ball, dist_zero_right, hyext, not_lt]
  have htail : (∫⁻ z, QGStats.tailWeight (2 * R) z ∂(ofTuple y).toMeasure) =
      ENNReal.ofReal (∑ j ∈ far R y, ‖y j‖⁻¹ ^ 3) := by
    rw [ofTuple_toMeasure, conf, lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg
      (fun j _ => pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) 3), far, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    rw [lintegral_dirac]
    change ENNReal.ofReal ((Ioi (2 * R)).indicator (fun z : ℝ => (z ^ 3)⁻¹) ‖y j‖) = _
    by_cases hj : 2 * R < ‖y j‖
    · simp [hj, inv_pow]
    · simp [hj]
  have hpole (a : ℕ) : QGStats.poleSum (2 * R) a (ofTuple y) =
      ∑ j ∈ far R y, (y j)⁻¹ ^ a := by
    rw [QGStats.poleSum, ite_eq_left hfin, PoleTail.statistic_outerIntegrand_ofTuple,
      PoleTail.outerPole, far, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : 2 * R < ‖y j‖ <;> simp [PoleTail.outerIntegrand, hj]
  rw [hcount, htail, hpole, hpole] at hH
  refine ⟨fun j => ?_, ?_, ?_, fun a ha => ?_⟩
  · have hz := hg.2
    change (ofTuple y).toMeasure (ball 0 (R + 1 / (k : ℝ)) \ ball 0 R) = 0 at hz
    rw [ofTuple_toMeasure, conf_apply_eq_card y (measurableSet_ball.diff measurableSet_ball)] at hz
    have hz' : (Finset.univ.filter fun j => y j ∈ QGStats.thinAnnulus R k).card = 0 := by
      unfold QGStats.thinAnnulus
      exact_mod_cast hz
    by_contra! hj
    have hm : j ∈ Finset.univ.filter fun j => y j ∈ QGStats.thinAnnulus R k := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change y j ∈ ball 0 (R + 1 / (k : ℝ)) \ ball 0 R
      simpa only [Set.mem_sdiff, mem_ball, dist_zero_right, not_lt] using And.intro hj (hyext j)
    exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨j, hm⟩)) hz'
  · exact_mod_cast (show ((near R y).card : ℝ≥0∞) ≤ (k : ℝ≥0∞) by
      exact (le_add_right (le_add_right (le_add_right le_rfl))).trans hH)
  · apply (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg k)).1
    rw [ENNReal.ofReal_natCast]
    exact (le_add_right (le_add_right (le_add_left le_rfl))).trans hH
  · rcases ha with rfl | rfl
    · apply (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg k)).1
      rw [ENNReal.ofReal_natCast]
      exact (le_add_right (le_add_left le_rfl)).trans hH
    · apply (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg k)).1
      rw [ENNReal.ofReal_natCast]
      exact (le_add_left le_rfl).trans hH

private theorem scalar_far_bound {ι : Type*} (s : Finset ι) (z : ι → ℂ) {R K : ℝ}
    (hR : 0 < R) {q : ℂ} (hq : ‖q‖ ≤ R)
    (hz : ∀ j ∈ s, 2 * R < ‖z j‖)
    (h1 : ‖∑ j ∈ s, (z j)⁻¹ ^ 1‖ ≤ K) (h2 : ‖∑ j ∈ s, (z j)⁻¹ ^ 2‖ ≤ K)
    (h3 : (∑ j ∈ s, ‖z j‖⁻¹ ^ 3) ≤ K) :
    |∑ j ∈ s, 2 * Real.log ‖1 - q / z j‖| ≤ LRadius R * K := by
  let f (j : ι) : ℂ := q / z j + (q / z j) ^ 2 / 2
  let a (j : ι) : ℝ := 2 * Real.log ‖1 - q / z j‖ + 2 * (f j).re
  have ha (j : ι) (hj : j ∈ s) : |a j| ≤ ((4 / 3) * R ^ 3) * ‖z j‖⁻¹ ^ 3 := by
    have hp : 0 < ‖z j‖ := by linarith [hz j hj]
    have hu : ‖q / z j‖ ≤ 1 / 2 := by
      rw [norm_div, div_le_iff₀ hp]
      linarith [hz j hj]
    refine (abs_log_factor_remainder _ hu).trans ?_
    rw [norm_div, div_pow, div_eq_mul_inv (‖q‖ ^ 3), ← inv_pow]
    calc (4 / 3 : ℝ) * (‖q‖ ^ 3 * ‖z j‖⁻¹ ^ 3) =
        ((4 / 3) * ‖q‖ ^ 3) * ‖z j‖⁻¹ ^ 3 := by ring
      _ ≤ _ := by gcongr
  have hf : ∑ j ∈ s, f j =
      q * (∑ j ∈ s, (z j)⁻¹ ^ 1) + q ^ 2 * (∑ j ∈ s, (z j)⁻¹ ^ 2) / 2 := by
    change (∑ j ∈ s, (q / z j + (q / z j) ^ 2 / 2)) = _
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    congr 1 <;> (apply Finset.sum_congr rfl; intro j _; simp [div_eq_mul_inv, mul_pow])
  have haSum : |∑ j ∈ s, a j| ≤ ((4 / 3) * R ^ 3) * K := by
    calc |∑ j ∈ s, a j| ≤ ∑ j ∈ s, |a j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ s, ((4 / 3) * R ^ 3) * ‖z j‖⁻¹ ^ 3 := Finset.sum_le_sum ha
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr
  have hK : 0 ≤ K := (norm_nonneg _).trans h1
  have hfSum : ‖∑ j ∈ s, f j‖ ≤ R * K + R ^ 2 * K / 2 := by
    rw [hf]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_pow, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    gcongr
  have hs : (∑ j ∈ s, 2 * Real.log ‖1 - q / z j‖) =
      (∑ j ∈ s, a j) - 2 * (∑ j ∈ s, f j).re := by
    simp only [a, Finset.sum_add_distrib, ← Finset.mul_sum, Complex.re_sum]
    ring
  rw [hs]
  calc |(∑ j ∈ s, a j) - 2 * (∑ j ∈ s, f j).re| ≤
      |∑ j ∈ s, a j| + |2 * (∑ j ∈ s, f j).re| := abs_sub _ _
    _ ≤ ((4 / 3 : ℝ) * R ^ 3) * K + 2 * (R * K + R ^ 2 * K / 2) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact add_le_add haSum (mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm _).trans hfSum) (by norm_num))
    _ = _ := by unfold LRadius; ring

private theorem norm_factor_bounds {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 0 < k)
    {q z : ℂ} (hq : ‖q‖ ≤ R) (hz : R + 1 / (k : ℝ) ≤ ‖z‖) :
    delta R k ≤ ‖1 - q / z‖ ∧ ‖1 - q / z‖ ≤ 2 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd : 0 < R + 1 / (k : ℝ) := by positivity
  have hp : 0 < ‖z‖ := hd.trans_le hz
  have hqz : ‖q / z‖ ≤ R / (R + 1 / (k : ℝ)) := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_right hq hp.le).trans
      (div_le_div_of_nonneg_left hR.le hd hz)
  have he : delta R k = 1 - R / (R + 1 / (k : ℝ)) := by
    unfold delta
    have hh : 0 < 1 + (k : ℝ) * R := by positivity
    field_simp [hk'.ne', hd.ne', hh.ne']; ring
  constructor
  · rw [he]
    calc 1 - R / (R + 1 / (k : ℝ)) ≤ 1 - ‖q / z‖ := sub_le_sub_left hqz _
      _ ≤ ‖1 - q / z‖ := by simpa using (norm_sub_norm_le (1 : ℂ) (q / z))
  · have hh : R / (R + 1 / (k : ℝ)) ≤ 1 := by
      rw [div_le_one hd]
      exact le_add_of_nonneg_right (by positivity)
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hqz.trans hh])

private theorem delta_pos {R : ℝ} (hR : 0 < R) (k : ℕ) : 0 < delta R k := by
  unfold delta
  positivity

private theorem delta_le_one {R : ℝ} (hR : 0 < R) (k : ℕ) : delta R k ≤ 1 := by
  unfold delta
  rw [inv_le_one₀ (by positivity)]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hR.le)

/-- Pointwise bounds in (2), including the empty sector. -/
theorem ginibre_crossProduct_bounds {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 0 < k)
    {m n : ℕ} {y : Fin n → ℂ} {x : Fin m → ℂ} (hy : y ∈ retained R k n)
    (hx : x ∈ inside R m) :
    0 < lower R k m ∧ lower R k m ≤ crossProduct y x ∧
      crossProduct y x ≤ upper R k m := by
  classical
  obtain ⟨hgap, hn, h3, h12⟩ := retained_bounds hy
  have hx' (i : Fin m) : ‖x i‖ ≤ R := by
    have hi := mem_univ_pi.mp hx i
    exact le_of_lt (by simpa [mem_ball, dist_zero_right] using hi)
  have hb (i : Fin m) (j : Fin n) :=
    norm_factor_bounds hR hk (hx' i) (hgap j)
  have hδ := delta_pos hR k
  have hunit : ∀ i : Fin m,
      Real.exp (-LRadius R * k) * delta R k ^ (2 * k) ≤
        ∏ j, ‖1 - x i / y j‖ ^ 2 ∧
      (∏ j, ‖1 - x i / y j‖ ^ 2) ≤
        Real.exp (LRadius R * k) * (2 : ℝ) ^ (2 * k) := by
    intro i
    let d (j : Fin n) := ‖1 - x i / y j‖ ^ 2
    have hdn j : 0 ≤ d j := sq_nonneg _
    have hsplit : (∏ j, d j) = (∏ j ∈ far R y, d j) * ∏ j ∈ near R y, d j :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => 2 * R < ‖y j‖) d).symm
    have hnearlo : delta R k ^ (2 * k) ≤ ∏ j ∈ near R y, d j := by
      calc delta R k ^ (2 * k) ≤ delta R k ^ (2 * (near R y).card) :=
          pow_le_pow_of_le_one hδ.le (delta_le_one hR k) (Nat.mul_le_mul_left 2 hn)
        _ = ∏ _j ∈ near R y, delta R k ^ 2 := by rw [Finset.prod_const, pow_mul]
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
          fun j _ => pow_le_pow_left₀ hδ.le (hb i j).1 2
    have hnearhi : (∏ j ∈ near R y, d j) ≤ (2 : ℝ) ^ (2 * k) := by
      calc (∏ j ∈ near R y, d j) ≤ ∏ _j ∈ near R y, (2 : ℝ) ^ 2 :=
          Finset.prod_le_prod₀ (fun j _ => hdn j) fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hb i j).2 2
        _ = (2 : ℝ) ^ (2 * (near R y).card) := by rw [Finset.prod_const, pow_mul]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hn)
    have hfar := scalar_far_bound (far R y) y hR (hx' i)
      (fun j hj => (Finset.mem_filter.mp hj).2) (h12 1 (Or.inl rfl)) (h12 2 (Or.inr rfl)) h3
    have hlog : Real.exp (∑ j ∈ far R y, 2 * Real.log ‖1 - x i / y j‖) =
        ∏ j ∈ far R y, d j := by
      rw [Real.exp_sum]
      apply Finset.prod_congr rfl
      intro j _
      have hp : 0 < ‖1 - x i / y j‖ := hδ.trans_le (hb i j).1
      dsimp [d]
      rw [two_mul, Real.exp_add, Real.exp_log hp, pow_two]
    have hfl := Real.exp_le_exp.mpr (abs_le.mp hfar).1
    have hfu := Real.exp_le_exp.mpr (abs_le.mp hfar).2
    rw [hlog, ← neg_mul] at hfl
    rw [hlog] at hfu
    change _ ≤ (∏ j, d j) ∧ (∏ j, d j) ≤ _
    rw [hsplit]
    exact ⟨mul_le_mul hfl hnearlo (by positivity)
      (Finset.prod_nonneg fun j _ => hdn j),
      mul_le_mul hfu hnearhi (Finset.prod_nonneg fun j _ => hdn j) (by positivity)⟩
  have hc (a b : ℝ) : (Real.exp a * b ^ (2 * k)) ^ m =
      Real.exp ((m : ℝ) * a) * b ^ (2 * m * k) := by
    rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul]
    congr 1
    rw [Nat.mul_right_comm 2 k m]
  have hprod_const (b : ℝ) : (∏ _i : Fin m, b) = b ^ m := by simp
  refine ⟨mul_pos (Real.exp_pos _) (pow_pos hδ _), ?_, ?_⟩
  · unfold crossProduct lower
    rw [Finset.prod_comm, show -(m : ℝ) * LRadius R * k = (m : ℝ) * (-LRadius R * k) by ring,
      ← hc, ← hprod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => (hunit i).1)
  · unfold crossProduct upper
    rw [Finset.prod_comm, show (m : ℝ) * LRadius R * k = (m : ℝ) * (LRadius R * k) by ring,
      ← hc, ← hprod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => (hunit i).2)


def Z (R : ℝ) {m n : ℕ} (y : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (crossProduct (m := m) y x) ∂W R m

def c (R : ℝ) (k m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (lower R k m) / (ENNReal.ofReal (upper R k m) * W R m univ)

def C (R : ℝ) (k m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (upper R k m) / (ENNReal.ofReal (lower R k m) * W R m univ)

private theorem lower_pos {R : ℝ} (hR : 0 < R) (k m : ℕ) : 0 < lower R k m := by
  exact mul_pos (Real.exp_pos _) (pow_pos (delta_pos hR k) _)

private theorem upper_pos (R : ℝ) (k m : ℕ) : 0 < upper R k m := by
  unfold upper
  positivity

/-- Integral bounds and finiteness of the window partition function in (2). -/
theorem ginibre_Z_bounds {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 0 < k)
    (m : ℕ) {n : ℕ} {y : Fin n → ℂ} (hy : y ∈ retained R k n) :
    ENNReal.ofReal (lower R k m) * W R m univ ≤ Z R (m := m) y ∧
      Z R (m := m) y ≤ ENNReal.ofReal (upper R k m) * W R m univ := by
  unfold Z
  constructor
  · rw [← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_inside R m] with x hx
    exact ENNReal.ofReal_le_ofReal (ginibre_crossProduct_bounds hR hk hy hx).2.1
  · rw [← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_inside R m] with x hx
    exact ENNReal.ofReal_le_ofReal (ginibre_crossProduct_bounds hR hk hy hx).2.2

private theorem scaled_Z_bounds {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 0 < k)
    {m n : ℕ} {y : Fin n → ℂ} (hy : y ∈ retained R k n) {x : Fin m → ℂ}
    (hx : x ∈ inside R m) :
    c R k m * Z R (m := m) y ≤ ENNReal.ofReal (crossProduct y x) ∧
      ENNReal.ofReal (crossProduct y x) ≤ C R k m * Z R (m := m) y := by
  have hZ := ginibre_Z_bounds hR hk m hy
  have hD := ginibre_crossProduct_bounds hR hk hy hx
  have hW0 := (W_univ_pos hR m).ne'
  have hWfin := (W_univ_lt_top R m).ne
  have hA := (ENNReal.ofReal_pos.mpr (lower_pos hR k m)).ne'
  have hB := (ENNReal.ofReal_pos.mpr (upper_pos R k m)).ne'
  have cancel (v w : ℝ≥0∞) (hw : w ≠ 0) (hw' : w ≠ ⊤) : v / w * w = v := by
    rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hw hw', mul_one]
  constructor
  · calc
      c R k m * Z R (m := m) y ≤ c R k m * (ENNReal.ofReal (upper R k m) * W R m univ) := by
        gcongr
        exact hZ.2
      _ = ENNReal.ofReal (lower R k m) := by
        unfold c
        exact cancel _ _ (mul_ne_zero hB hW0) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWfin)
      _ ≤ _ := ENNReal.ofReal_le_ofReal hD.2.1
  · calc
      ENNReal.ofReal (crossProduct y x) ≤ ENNReal.ofReal (upper R k m) :=
        ENNReal.ofReal_le_ofReal hD.2.2
      _ = C R k m * (ENNReal.ofReal (lower R k m) * W R m univ) := by
        unfold C
        exact (cancel _ _ (mul_ne_zero hA hW0)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWfin)).symm
      _ ≤ _ := by gcongr; exact hZ.1

private theorem measurable_pair (n m : ℕ) :
    Measurable (fun p : (Fin n → ℂ) × (Fin m → ℂ) => (ofTuple p.1, p.2)) :=
  ((measurable_ofTuple n).comp measurable_fst).prodMk measurable_snd

/-- Test-function form of the explicit density appearing on the right of (1). -/
theorem lintegral_densityJoint (R : ℝ) (k m n : ℕ)
    {F : Conf × (Fin m → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂densityJoint R k m n) =
      ∫⁻ y, ∫⁻ x, ENNReal.ofReal (crossProduct y x) * F (ofTuple y, x) ∂W R m
        ∂exteriorMeasure R k m n := by
  have hm : Measurable (fun p : (Fin n → ℂ) × (Fin m → ℂ) => F (ofTuple p.1, p.2)) :=
    hF.comp (measurable_pair n m)
  unfold densityJoint
  rw [lintegral_map hF (measurable_pair n m),
    lintegral_withDensity_eq_lintegral_mul _ (crossProduct_measurable n m) hm,
    lintegral_prod _ (((crossProduct_measurable n m).mul hm).aemeasurable)]
  rfl

private theorem lintegral_prod_densityJoint_fst (R : ℝ) (k m n : ℕ)
    {F : Conf × (Fin m → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂(densityJoint R k m n).fst.prod (W R m)) =
      ∫⁻ y, Z R (m := m) y * (∫⁻ x, F (ofTuple y, x) ∂W R m)
        ∂exteriorMeasure R k m n := by
  let G (ξ : Conf) : ℝ≥0∞ := ∫⁻ x, F (ξ, x) ∂W R m
  have hG : Measurable G := hF.lintegral_prod_right'
  have hM : Measurable (fun p : Conf × (Fin m → ℂ) => G p.1) := hG.comp measurable_fst
  calc
    (∫⁻ p, F p ∂(densityJoint R k m n).fst.prod (W R m)) =
        ∫⁻ p, G p.1 ∂densityJoint R k m n := by
      rw [lintegral_prod _ hF.aemeasurable]
      exact lintegral_map hG measurable_fst
    _ = _ := by
      rw [lintegral_densityJoint R k m n hM]
      refine lintegral_congr fun y => ?_
      have hd : Measurable (fun x : Fin m → ℂ => ENNReal.ofReal (crossProduct y x)) := by
        unfold crossProduct
        fun_prop
      exact lintegral_mul_const (G (ofTuple y)) hd

private theorem density_test_comparison {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 0 < k) (m n : ℕ)
    {F : Conf × (Fin m → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    c R k m * (∫⁻ p, F p ∂(densityJoint R k m n).fst.prod (W R m)) ≤
      (∫⁻ p, F p ∂densityJoint R k m n) ∧
    (∫⁻ p, F p ∂densityJoint R k m n) ≤
      C R k m * (∫⁻ p, F p ∂(densityJoint R k m n).fst.prod (W R m)) := by
  have hZF : Measurable (fun y : Fin n → ℂ => Z R (m := m) y *
      ∫⁻ x, F (ofTuple y, x) ∂W R m) :=
    (crossProduct_measurable n m).lintegral_prod_right'.mul
      (hF.lintegral_prod_right'.comp (measurable_ofTuple n))
  rw [lintegral_prod_densityJoint_fst R k m n hF, lintegral_densityJoint R k m n hF,
    ← lintegral_const_mul _ hZF, ← lintegral_const_mul _ hZF]
  constructor
  · apply lintegral_mono_ae
    filter_upwards [ae_retained R k m n] with y hy
    have hF' : Measurable (fun x : Fin m → ℂ => F (ofTuple y, x)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    rw [← mul_assoc, ← lintegral_const_mul _ hF']
    apply lintegral_mono_ae
    filter_upwards [ae_inside R m] with x hx
    exact mul_le_mul_of_nonneg_right (scaled_Z_bounds hR hk hy hx).1 bot_le
  · apply lintegral_mono_ae
    filter_upwards [ae_retained R k m n] with y hy
    have hF' : Measurable (fun x : Fin m → ℂ => F (ofTuple y, x)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    rw [← mul_assoc, ← lintegral_const_mul _ hF']
    apply lintegral_mono_ae
    filter_upwards [ae_inside R m] with x hx
    exact mul_le_mul_of_nonneg_right (scaled_Z_bounds hR hk hy hx).2 bot_le

/-- Equation (3) follows from (1), for arbitrary measurable nonnegative tests. -/
private theorem finite_windowJoint_test_comparison_of_density {R : ℝ} (hR : 0 < R)
    {k : ℕ} (hk : 0 < k) {m n : ℕ} (hd : FiniteDensityIdentity R k m n)
    {F : Conf × (Fin m → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    c R k m * (∫⁻ p, F p ∂(joint R k m (m + n)).fst.prod (W R m)) ≤
      (∫⁻ p, F p ∂joint R k m (m + n)) ∧
    (∫⁻ p, F p ∂joint R k m (m + n)) ≤
      C R k m * (∫⁻ p, F p ∂(joint R k m (m + n)).fst.prod (W R m)) := by
  unfold FiniteDensityIdentity at hd
  rw [hd]
  exact density_test_comparison hR hk m n hF

private theorem finite_windowJoint_measure_comparison_of_density {R : ℝ} (hR : 0 < R)
    {k : ℕ} (hk : 0 < k) {m n : ℕ} (hd : FiniteDensityIdentity R k m n) :
    c R k m • (joint R k m (m + n)).fst.prod (W R m) ≤ joint R k m (m + n) ∧
      joint R k m (m + n) ≤ C R k m • (joint R k m (m + n)).fst.prod (W R m) := by
  constructor
  · refine Measure.le_iff.mpr fun S hS => ?_
    simpa only [lintegral_indicator_one hS, Measure.smul_apply, smul_eq_mul] using
      (finite_windowJoint_test_comparison_of_density hR hk hd
        (measurable_one.indicator hS)).1
  · refine Measure.le_iff.mpr fun S hS => ?_
    simpa only [lintegral_indicator_one hS, Measure.smul_apply, smul_eq_mul] using
      (finite_windowJoint_test_comparison_of_density hR hk hd
        (measurable_one.indicator hS)).2


/-! ## The finite density identity -/

private def forgetRest (m : ℕ) :
    ((Fin m → ℂ) × Conf) → ((Fin m → ℂ) × Measure ℂ) :=
  fun p => (p.1, p.2.toMeasure)

private theorem measurable_forgetRest (m : ℕ) : Measurable (forgetRest m) :=
  measurable_fst.prodMk (measurable_toMeasure.comp measurable_snd)

private theorem preimage_forgetRest {m : ℕ} {S : Set ((Fin m → ℂ) × Conf)}
    (hS : MeasurableSet S) :
    ∃ U : Set ((Fin m → ℂ) × Measure ℂ), MeasurableSet U ∧ forgetRest m ⁻¹' U = S := by
  have hle : (inferInstance : MeasurableSpace ((Fin m → ℂ) × Conf)) ≤
      MeasurableSpace.comap (forgetRest m) inferInstance := by
    change MeasurableSpace.comap Prod.fst inferInstance ⊔
      MeasurableSpace.comap Prod.snd (MeasurableSpace.comap Conf.toMeasure inferInstance) ≤ _
    refine sup_le ?_ ?_
    · have h : (Prod.fst : ((Fin m → ℂ) × Conf) → (Fin m → ℂ)) =
          Prod.fst ∘ forgetRest m := rfl
      rw [h, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono le_sup_left
    · rw [MeasurableSpace.comap_comp]
      change MeasurableSpace.comap (Prod.snd ∘ forgetRest m) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono le_sup_right
  exact hle S hS

open Ginibre.ConfSpace.Campbell in
private theorem Gamma_gin_eq_density (m n : ℕ) :
    Gamma (gin (m + n) : Measure Conf) m =
      (volume.withDensity (campbellDensity m n)).map
        (fun p : (Fin m → ℂ) × (Fin n → ℂ) => (p.1, ofTuple p.2)) := by
  have hp : Measurable (fun p : (Fin m → ℂ) × (Fin n → ℂ) => (p.1, ofTuple p.2)) :=
    measurable_fst.prodMk ((measurable_ofTuple n).comp measurable_snd)
  ext S hS
  obtain ⟨U, hU, h⟩ := preimage_forgetRest hS
  have hF : Measurable (S.indicator (1 : (Fin m → ℂ) × Conf → ℝ≥0∞)) :=
    measurable_one.indicator hS
  have happly : Gamma (gin (m + n) : Measure Conf) m S =
      ∫⁻ x, orderedSum (U.indicator 1) x ∂finLaw (m + n) := by
    rw [← lintegral_indicator_one hS, lintegral_Gamma _ m _ hF, gin_toMeasure,
      lintegral_map (measurable_occSum m hF) (measurable_ofTuple (m + n))]
    refine lintegral_congr fun x => ?_
    rw [← GinibreLimit.RTrans.occSum_ofTuple_eq]
    congr 1
    funext ι
    rw [← h]
    rfl
  have hF' : Measurable (fun p : (Fin m → ℂ) × (Fin n → ℂ) =>
      S.indicator 1 (p.1, ofTuple p.2)) := hF.comp hp
  rw [happly, campbell m n (measurable_one.indicator hU), ← lintegral_indicator_one hS,
    lintegral_map hF hp,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_campbellDensity m n) hF']
  refine lintegral_congr fun p => ?_
  rw [Pi.mul_apply, mul_comm, ← h]
  rfl

open Ginibre.ConfSpace.Campbell in
private theorem lintegral_joint (R : ℝ) (k m N : ℕ)
    {F : Conf × (Fin m → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂joint R k m N) = (m.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ p in SectorLift.windowSet (ball 0 R) m ∩ Prod.snd ⁻¹' QGStats.good R k,
        F p.swap ∂Gamma (gin N : Measure Conf) m := by
  let B : Set ℂ := ball 0 R
  let A := SectorLift.sectorSet B m ∩ QGStats.exterior R ⁻¹' QGStats.good R k
  let S := SectorLift.windowSet B m
  let G : Set ((Fin m → ℂ) × Conf) := Prod.snd ⁻¹' QGStats.good R k
  have hA : MeasurableSet A := (SectorLift.measurableSet_sectorSet measurableSet_ball m).inter
    ((QGStats.measurableSet_good R k).preimage (QGStats.measurable_exterior R))
  have hS : MeasurableSet S := SectorLift.measurableSet_windowSet measurableSet_ball m
  have hG : MeasurableSet G := (QGStats.measurableSet_good R k).preimage measurable_snd
  change (∫⁻ p, F p ∂SectorLift.windowJoint ((gin N : Measure Conf).restrict A) B m) =
    (m.factorial : ℝ≥0∞)⁻¹ * ∫⁻ p in S ∩ G, F p.swap ∂Gamma (gin N : Measure Conf) m
  have hFS : Measurable ((S ∩ G).indicator (fun p => F p.swap)) :=
    (hF.comp measurable_swap).indicator (hS.inter hG)
  rw [SectorLift.lintegral_windowJoint _ measurableSet_ball _ hF, ← lintegral_indicator hA,
    ← lintegral_indicator (hS.inter hG), lintegral_Gamma _ m _ hFS]
  congr 1
  refine lintegral_congr fun ξ => ?_
  by_cases hξ : ξ ∈ A
  · rw [indicator_of_mem hξ]
    refine tsum_congr fun ι => ?_
    by_cases hι : (tuple ξ ι, erase ξ ι) ∈ S
    · have hmem : (tuple ξ ι, erase ξ ι) ∈ S ∩ G :=
        ⟨hι, by
          change erase ξ ι ∈ QGStats.good R k
          rw [SectorLift.erase_eq_exterior_of_mem_windowSet ξ ι measurableSet_ball hι]
          exact hξ.2⟩
      rw [indicator_of_mem hι, indicator_of_mem hmem]
    · rw [indicator_of_notMem hι, indicator_of_notMem (fun hp : _ ∈ S ∩ G => hι hp.1)]
  · rw [indicator_of_notMem hξ]
    symm
    apply ENNReal.tsum_eq_zero.mpr
    intro ι
    apply indicator_of_notMem
    intro hp
    apply hξ
    refine ⟨SectorLift.toMeasure_eq_of_mem_windowSet ξ ι measurableSet_ball hp.1, ?_⟩
    change QGStats.exterior R ξ ∈ QGStats.good R k
    rw [show QGStats.exterior R ξ = erase ξ ι from
      (SectorLift.erase_eq_exterior_of_mem_windowSet ξ ι measurableSet_ball hp.1).symm]
    exact hp.2

private theorem rest_zero_iff {n : ℕ} {B : Set ℂ} (hB : MeasurableSet B) (y : Fin n → ℂ) :
    (ofTuple y).toMeasure B = 0 ↔ ∀ j, y j ∉ B := by
  classical
  rw [ofTuple_toMeasure, conf_apply_eq_card y hB, Nat.cast_eq_zero, Finset.card_eq_zero]
  simp [Finset.filter_eq_empty_iff]

private theorem preimage_cut_window (R : ℝ) (k m n : ℕ) :
    (fun p : (Fin m → ℂ) × (Fin n → ℂ) => (p.1, ofTuple p.2)) ⁻¹'
      (SectorLift.windowSet (ball 0 R) m ∩ Prod.snd ⁻¹' QGStats.good R k) =
        inside R m ×ˢ retained R k n := by
  ext p
  change ((∀ i, p.1 i ∈ ball 0 R) ∧ (ofTuple p.2).toMeasure (ball 0 R) = 0) ∧
    ofTuple p.2 ∈ QGStats.good R k ↔ _
  rw [rest_zero_iff measurableSet_ball]
  simp [inside, retained, and_assoc]

private theorem wt_append_factor {m n : ℕ} (x : Fin m → ℂ) (y : Fin n → ℂ)
    (hy : ∀ j, y j ≠ 0) :
    wt (Fin.append x y) = wt x * (exteriorWeight m y * crossProduct y x) := by
  have H (j : Fin n) (i : Fin m) :
      ‖y j - x i‖ ^ 2 = ‖y j‖ ^ 2 * ‖1 - x i / y j‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul]
    congr 2
    field_simp [hy j]
  have hc : cross x y = (∏ j, ‖y j‖ ^ (2 * m)) * crossProduct y x := by
    unfold cross crossProduct
    simp_rw [H, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul]
  rw [wt_append, hc, exteriorWeight, wt, wt]
  ring

private theorem factorial_coefficient (m n : ℕ) :
    (m.factorial : ℝ≥0∞)⁻¹ *
      (((m + n).descFactorial m : ℝ≥0∞) * ENNReal.ofReal (Zfin (m + n))⁻¹) =
    (Nat.choose (m + n) m : ℝ≥0∞) / ENNReal.ofReal (Zfin (m + n)) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast m.factorial_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul, ENNReal.ofReal_inv_of_pos (Zfin_pos _), div_eq_mul_inv]

/-- Finite window density, with an arbitrary measurable nonnegative test, in ambient coordinates. -/
theorem windowJoint_finite_density {R : ℝ} (hR : 0 < R) (k m n : ℕ) :
    FiniteDensityIdentity R k m n := by
  have hswap : Measurable (fun p : (Fin m → ℂ) × (Fin n → ℂ) => (p.1, ofTuple p.2)) :=
    measurable_fst.prodMk ((measurable_ofTuple n).comp measurable_snd)
  have hS : MeasurableSet (SectorLift.windowSet (ball (0 : ℂ) R) m ∩
      Prod.snd ⁻¹' QGStats.good R k) :=
    (SectorLift.measurableSet_windowSet measurableSet_ball m).inter
      ((QGStats.measurableSet_good R k).preimage measurable_snd)
  have hY := measurableSet_retained R k n
  have hX := measurableSet_inside R m
  unfold FiniteDensityIdentity
  ext S hS'
  rw [← lintegral_indicator_one hS', ← lintegral_indicator_one hS']
  let F := S.indicator (1 : Conf × (Fin m → ℂ) → ℝ≥0∞)
  have hF : Measurable F := measurable_one.indicator hS'
  change (∫⁻ p, F p ∂joint R k m (m+n)) = ∫⁻ p, F p ∂densityJoint R k m n
  have hFE : Measurable (fun p : (Fin m → ℂ) × Conf => F p.swap) := hF.comp measurable_swap
  have hD := measurable_campbellDensity m n
  let cut := SectorLift.windowSet (ball (0 : ℂ) R) m ∩ Prod.snd ⁻¹' QGStats.good R k
  have hF' : Measurable (fun z : (Fin m → ℂ) × (Fin n → ℂ) =>
      cut.indicator (fun p => F p.swap) (z.1, ofTuple z.2)) := (hFE.indicator hS).comp hswap
  rw [lintegral_joint R k m (m+n) hF, Gamma_gin_eq_density m n, ← lintegral_indicator hS,
    lintegral_map (hFE.indicator hS) hswap,
    lintegral_withDensity_eq_lintegral_mul _ hD hF']
  rw [lintegral_densityJoint R k m n hF]
  have hpull :
      (fun z : (Fin m → ℂ) × (Fin n → ℂ) =>
        campbellDensity m n z *
          (SectorLift.windowSet (ball (0 : ℂ) R) m ∩ Prod.snd ⁻¹' QGStats.good R k).indicator
            (fun p => F p.swap) (z.1, ofTuple z.2)) =
        (inside R m ×ˢ retained R k n).indicator
          (fun z => campbellDensity m n z * F (ofTuple z.2, z.1)) := by
    ext p
    have hp : (p.1, ofTuple p.2) ∈ cut ↔ p ∈ inside R m ×ˢ retained R k n :=
      Set.ext_iff.mp (preimage_cut_window R k m n) p
    by_cases h : p ∈ inside R m ×ˢ retained R k n
    · rw [indicator_of_mem (hp.mpr h), indicator_of_mem h]
      rfl
    · rw [indicator_of_notMem (mt hp.mp h), indicator_of_notMem h, mul_zero]
  simp only [Pi.mul_apply]
  rw [hpull, lintegral_indicator (hX.prod hY)]
  rw [show (volume : Measure ((Fin m → ℂ) × (Fin n → ℂ))) = volume.prod volume from rfl,
    ← Measure.prod_restrict, lintegral_prod_symm _ (by
      exact (hD.mul (hF.comp (((measurable_ofTuple n).comp measurable_snd).prodMk measurable_fst))).aemeasurable)]
  let f := fun y : Fin n → ℂ => ENNReal.ofReal (exteriorWeight m y)
  let g := fun z : (Fin n → ℂ) × (Fin m → ℂ) =>
    ENNReal.ofReal (crossProduct z.1 z.2) * F (ofTuple z.1, z.2)
  let b : ℝ≥0∞ := ((m + n).descFactorial m : ℝ≥0∞) * ENNReal.ofReal (Zfin (m + n))⁻¹
  have hf : Measurable f := by
    unfold f exteriorWeight
    have := continuous_wt n
    fun_prop
  have hg : Measurable g := (crossProduct_measurable n m).mul (hF.comp (measurable_pair n m))
  unfold exteriorMeasure
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ hf hg.lintegral_prod_right']
  have hinner (y : Fin n → ℂ) (hy : y ∈ retained R k n) :
      (∫⁻ x in inside R m, campbellDensity m n (x, y) * F (ofTuple y, x)) =
        b * (f y * ∫⁻ x, g (y, x) ∂W R m) := by
    have hy' (j : Fin n) : y j ≠ 0 := by
      have hmem := mem_univ_pi.mp hy.1 j
      have hle : R ≤ ‖y j‖ := by simpa [mem_ball, dist_zero_right] using hmem
      exact norm_pos_iff.mp (hR.trans_le hle)
    have hgy : Measurable (fun x : Fin m → ℂ => g (y, x)) :=
      hg.comp (measurable_const.prodMk measurable_id)
    have hwg : Measurable (fun x : Fin m → ℂ => ENNReal.ofReal (wt x) * g (y, x)) :=
      (density_measurable m).mul hgy
    rw [W, lintegral_withDensity_eq_lintegral_mul _ (density_measurable m) hgy, ← mul_assoc]
    simp only [Pi.mul_apply]
    rw [← lintegral_const_mul _ hwg]
    · refine lintegral_congr fun x => ?_
      change campbellDensity m n (x, y) * F (ofTuple y, x) =
        b * f y * (ENNReal.ofReal (wt x) * g (y, x))
      have hew : 0 ≤ exteriorWeight m y :=
        mul_nonneg (wt_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)
      rw [campbellDensity, wt_append_factor x y hy', ENNReal.ofReal_mul (wt_nonneg _),
        ENNReal.ofReal_mul hew]
      unfold b f g
      ac_rfl
  have hea : ∀ᵐ y ∂(volume : Measure (Fin n → ℂ)).restrict (retained R k n),
      (∫⁻ x in inside R m, campbellDensity m n (x, y) * F (ofTuple y, x)) =
        b * (f y * ∫⁻ x, g (y, x) ∂W R m) :=
    (ae_restrict_mem hY).mono fun y hy => hinner y hy
  have hfI : Measurable (fun y => f y * ∫⁻ x, g (y, x) ∂W R m) :=
    hf.mul hg.lintegral_prod_right'
  simp only [Pi.mul_apply]
  rw [lintegral_congr_ae hea, lintegral_const_mul _ hfI, ← mul_assoc, factorial_coefficient]

private theorem finite_windowJoint_test_comparison_add {R : ℝ} (hR : 0 < R)
    {k : ℕ} (hk : 0 < k) {m n : ℕ}
    {F : Conf × (Fin m → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    c R k m * (∫⁻ p, F p ∂(joint R k m (m + n)).fst.prod (W R m)) ≤
      (∫⁻ p, F p ∂joint R k m (m + n)) ∧
    (∫⁻ p, F p ∂joint R k m (m + n)) ≤
      C R k m * (∫⁻ p, F p ∂(joint R k m (m + n)).fst.prod (W R m)) :=
  finite_windowJoint_test_comparison_of_density hR hk (windowJoint_finite_density hR k m n) hF

private theorem finite_windowJoint_measure_comparison_add {R : ℝ} (hR : 0 < R)
    {k : ℕ} (hk : 0 < k) {m n : ℕ} :
    c R k m • (joint R k m (m + n)).fst.prod (W R m) ≤ joint R k m (m + n) ∧
      joint R k m (m + n) ≤ C R k m • (joint R k m (m + n)).fst.prod (W R m) :=
  finite_windowJoint_measure_comparison_of_density hR hk (windowJoint_finite_density hR k m n)

/-- Equation (1) for the original label total, in its iterated integral form. -/
theorem lintegral_windowJoint_finite_density {R : ℝ} (hR : 0 < R)
    (k : ℕ) {m N : ℕ} (hmN : m ≤ N)
    {F : Conf × (Fin m → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂joint R k m N) =
      ((Nat.choose N m : ℝ≥0∞) / ENNReal.ofReal (Zfin N)) *
        ∫⁻ y in retained R k (N - m), ENNReal.ofReal (exteriorWeight m y) *
          ∫⁻ x, ENNReal.ofReal (crossProduct y x) * F (ofTuple y, x) ∂W R m := by
  have hN := Nat.add_sub_of_le hmN
  have hd : FiniteDensityIdentity R k m (N - m) := windowJoint_finite_density hR k m (N - m)
  unfold FiniteDensityIdentity at hd
  rw [hN] at hd
  rw [hd, lintegral_densityJoint R k m (N - m) hF, exteriorMeasure, lintegral_smul_measure,
    smul_eq_mul, hN]
  have hY : Measurable (fun y : Fin (N - m) → ℂ => ENNReal.ofReal (exteriorWeight m y)) := by
    unfold exteriorWeight
    have := continuous_wt (N - m)
    fun_prop
  have hI : Measurable (fun y : Fin (N - m) → ℂ =>
      ∫⁻ x, ENNReal.ofReal (crossProduct y x) * F (ofTuple y, x) ∂W R m) :=
    ((crossProduct_measurable (N - m) m).mul (hF.comp (measurable_pair (N - m) m))).lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul _ hY hI]
  rfl

/-- The comparison constants are positive and finite. -/
theorem comparison_constants {R : ℝ} (hR : 0 < R) (k m : ℕ) :
    0 < c R k m ∧ c R k m < ⊤ ∧ 0 < C R k m ∧ C R k m < ⊤ := by
  have h0 := (W_univ_pos hR m).ne'
  have ht := (W_univ_lt_top R m).ne
  have ha := (ENNReal.ofReal_pos.mpr (lower_pos hR k m)).ne'
  have hb := (ENNReal.ofReal_pos.mpr (upper_pos R k m)).ne'
  unfold c C
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have pos (a b : ℝ≥0∞) (ha : a ≠ 0) (hb : b ≠ ⊤) : 0 < a * b⁻¹ :=
    bot_lt_iff_ne_bot.mpr (mul_ne_zero ha (ENNReal.inv_ne_zero.mpr hb))
  have fin (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ 0) : a * b⁻¹ < ⊤ :=
    (ENNReal.mul_ne_top ha (ENNReal.inv_ne_top.mpr hb)).lt_top
  exact ⟨pos _ _ ha (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht),
    fin _ _ ENNReal.ofReal_ne_top (mul_ne_zero hb h0),
    pos _ _ hb (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht),
    fin _ _ ENNReal.ofReal_ne_top (mul_ne_zero ha h0)⟩

/-- Measure order in (3), with the original label total `N`. -/
theorem finite_windowJoint_measure_comparison {R : ℝ} (hR : 0 < R)
    {k : ℕ} (hk : 0 < k) {m N : ℕ} (hmN : m ≤ N) :
    c R k m • (joint R k m N).fst.prod (W R m) ≤ joint R k m N ∧
      joint R k m N ≤ C R k m • (joint R k m N).fst.prod (W R m) := by
  simpa only [Nat.add_sub_of_le hmN] using
    (finite_windowJoint_measure_comparison_add hR hk (m := m) (n := N - m))


/-- Equation (3) for every Borel nonnegative test on the ambient window product. -/
theorem finite_windowJoint_test_comparison {R : ℝ} (hR : 0 < R)
    {k : ℕ} (hk : 0 < k) {m N : ℕ} (hmN : m ≤ N)
    {F : Conf × (Fin m → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    c R k m * (∫⁻ p, F p ∂(joint R k m N).fst.prod (W R m)) ≤
      (∫⁻ p, F p ∂joint R k m N) ∧
    (∫⁻ p, F p ∂joint R k m N) ≤
      C R k m * (∫⁻ p, F p ∂(joint R k m N).fst.prod (W R m)) := by
  simpa only [Nat.add_sub_of_le hmN] using
    (finite_windowJoint_test_comparison_add hR hk (n := N - m) hF)

/-- The same measure sandwich restricted to the window product. -/
theorem finite_windowJoint_restrict_comparison {R : ℝ} (hR : 0 < R)
    {k : ℕ} (hk : 0 < k) {m N : ℕ} (hmN : m ≤ N) :
    let S := (Set.univ : Set Conf) ×ˢ inside R m
    let J := joint R k m N
    let Q := J.fst.prod (W R m)
    c R k m • Q.restrict S ≤ J.restrict S ∧ J.restrict S ≤ C R k m • Q.restrict S := by
  dsimp only
  obtain ⟨hlo, hhi⟩ := finite_windowJoint_measure_comparison hR hk hmN
  exact ⟨by rw [← Measure.restrict_smul]; exact Measure.restrict_mono_measure hlo _,
    by rw [← Measure.restrict_smul]; exact Measure.restrict_mono_measure hhi _⟩

end

end Ginibre.Dyn.QGFinite
