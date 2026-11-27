import Ginibre.Fluct.PalmFactorialCore
import Ginibre.Fluct.PalmGaussianMembership
import Ginibre.Fluct.PalmCompactDensity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Weighted first-derivative estimates for the all-harmonic Palm core. -/

namespace Ginibre.Fluct.Palm

open Filter Function Set MeasureTheory Metric
open scoped ContDiff ENNReal Topology
open Ginibre.ConfSpace (Conf)
open Ginibre.ConfSpace.Campbell (Occ tuple)
open GinibrePalm (palmLaw)
open Ginibre.Dyn.RelativeForm (RelDom relativeForm)

noncomputable section

open private exists_tuple_bump spatialCut contDiff_spatialCut spatialCut_eq_one
  spatialCut_eq_zero norm_fderiv_spatialCut_le compactFactorialVector_value_ae
  compactFactorialVector_sub from Ginibre.Fluct.PalmGaussianMembership

private theorem palmMoment_le_polynomial (m : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    ∃ t : ℝ, 0 < t ∧ palmWindowMoment m t r ≤
      ((m.factorial : ℝ) * 2 ^ m * Real.exp 2) * (r ^ m) ^ 2 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let x := (r ^ 2)⁻¹
  have hx : 0 < x := by unfold x; positivity
  let t := Real.log (1 + x)
  have ht : 0 < t := Real.log_pos (by linarith)
  have htupper : t ≤ 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans
    (by have h : x ≤ 1 := (inv_le_one₀ (by positivity)).mpr (one_le_pow₀ hr); linarith)
  have htexp : Real.exp t - 1 = x := by
    change Real.exp (Real.log (1+x)) - 1 = x
    rw [Real.exp_log (by positivity)]
    ring
  have hmul : r ^ 2 * x = 1 := mul_inv_cancel₀ (pow_ne_zero _ hr0.ne')
  have hinv : t⁻¹ ≤ 2 * r ^ 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1+x by positivity)
    have he : 1 - (1+x)⁻¹ = (1+r^2)⁻¹ := by
      unfold x
      field_simp
      ring
    rw [he] at h
    exact ((inv_le_comm₀ ht (by positivity)).2 h).trans
      (by nlinarith [one_le_pow₀ hr (n := 2)])
  refine ⟨t, ht, ?_⟩
  unfold palmWindowMoment
  rw [htexp, hmul]
  calc
    _ ≤ (m.factorial : ℝ) * (2*r^2)^m * Real.exp 2 := by
      gcongr
      linarith
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm 2 m, pow_mul, mul_assoc]; ring

private theorem fderiv_mul_norm_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a f : X → ℝ} (ha : Differentiable ℝ a) (hf : Differentiable ℝ f) (x : X) :
    ‖fderiv ℝ (a * f) x‖ ≤ ‖a x‖ * ‖fderiv ℝ f x‖ + ‖f x‖ * ‖fderiv ℝ a x‖ := by
  rw [((ha x).hasFDerivAt.mul (hf x).hasFDerivAt).fderiv]
  simpa only [norm_smul] using norm_add_le (a x • fderiv ℝ f x) (f x • fderiv ℝ a x)

private theorem polynomial_cutoff_bounds {k : ℕ} {b f : (Fin k → ℂ) → ℝ}
    (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
    (hI : ∀ x, b x ∈ Icc 0 1) (h1 : ∀ x, ‖x‖ ≤ 1 → b x = 1)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hb' : ∀ x, ‖fderiv ℝ b x‖ ≤ B)
    {p : ℕ} (hf' : ∀ x, ‖f x‖ + ‖fderiv ℝ f x‖ ≤ C / (1 + ‖x‖) ^ p) :
    (∀ x, ‖(spatialCut b 0 * f) x‖ ≤ (2 + 2 * B) * C ∧
      ‖fderiv ℝ (spatialCut b 0 * f) x‖ ≤ (2 + 2 * B) * C) ∧
    ∀ (n : ℕ) x,
      let g := (spatialCut b (n+1) - spatialCut b n) * f
      let M := (2 + 2 * B) * C / ((n : ℝ) + 1) ^ p
      ‖g x‖ ≤ M ∧ ‖fderiv ℝ g x‖ ≤ M := by
  have hdiff := hf.differentiable (by simp)
  have hcutDiff (n : ℕ) := (contDiff_spatialCut hb n).differentiable (by simp)
  have hcut (n : ℕ) (x : Fin k → ℂ) : ‖spatialCut b n x‖ ≤ 1 :=
    (Real.norm_of_nonneg (hI _).1).trans_le (hI _).2
  have hprod {a : (Fin k → ℂ) → ℝ} (ha : Differentiable ℝ a)
      (x : Fin k → ℂ) (hx : ‖a x‖ ≤ 2) (hax : ‖fderiv ℝ a x‖ ≤ 2 * B)
      {V : ℝ} (hV : 0 ≤ V) (hs : ‖f x‖ + ‖fderiv ℝ f x‖ ≤ V) :
      ‖(a * f) x‖ ≤ (2 + 2 * B) * V ∧
      ‖fderiv ℝ (a * f) x‖ ≤ (2 + 2 * B) * V := by
    have hv := (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ f x))).trans hs
    have hd := (le_add_of_nonneg_left (norm_nonneg (f x))).trans hs
    refine ⟨?_, (fderiv_mul_norm_bound ha hdiff x).trans ?_⟩
    · rw [Pi.mul_apply, norm_mul]
      exact (mul_le_mul hx hv (norm_nonneg _) (by norm_num)).trans (by gcongr; linarith)
    · calc
        _ ≤ 2 * V + V * (2 * B) := add_le_add
          (mul_le_mul hx hd (norm_nonneg _) (by norm_num))
          (mul_le_mul hv hax (norm_nonneg _) hV)
        _ = _ := by ring
  constructor
  · intro x
    apply hprod (hcutDiff 0) x ((hcut 0 x).trans (by norm_num))
      ((norm_fderiv_spatialCut_le hb hB hb' 0 x).trans (by linarith)) hC
    exact (hf' x).trans (div_le_self hC (one_le_pow₀ (by linarith [norm_nonneg x])))
  intro n x
  let a := spatialCut b (n+1) - spatialCut b n
  change ‖(a * f) x‖ ≤ _ ∧ ‖fderiv ℝ (a * f) x‖ ≤ _
  by_cases hx : ‖x‖ < (n : ℝ) + 1
  · have hz : a * f =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      change ‖y‖ < (n : ℝ) + 1 at hy
      have hy' : ‖y‖ ≤ ((n+1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      simp [a, spatialCut_eq_one h1 hy.le, spatialCut_eq_one h1 hy']
    have hxd := hz.fderiv_eq (𝕜 := ℝ)
    have hxe := hz.eq_of_nhds
    have hc0 : fderiv ℝ (fun _ : Fin k → ℂ => (0 : ℝ)) x = 0 := fderiv_const_apply 0
    simp only [hxd, hc0, hxe, norm_zero]
    constructor <;> positivity
  · have ha : Differentiable ℝ a := (hcutDiff (n+1)).sub (hcutDiff n)
    have hx0 : ‖a x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hcut n x, hcut (n+1) x])
    have hax : ‖fderiv ℝ a x‖ ≤ 2*B := by
      have he : fderiv ℝ a x = fderiv ℝ (spatialCut b (n+1)) x - fderiv ℝ (spatialCut b n) x :=
        (((hcutDiff (n+1)) x).hasFDerivAt.sub ((hcutDiff n) x).hasFDerivAt).fderiv
      rw [he]
      exact (norm_sub_le _ _).trans (by
        linarith [norm_fderiv_spatialCut_le hb hB hb' n x,
          norm_fderiv_spatialCut_le hb hB hb' (n+1) x])
    have hs : ‖f x‖ + ‖fderiv ℝ f x‖ ≤ C / ((n : ℝ)+1)^p := by
      refine (hf' x).trans (div_le_div_of_nonneg_left hC (by positivity) ?_)
      exact pow_le_pow_left₀ (by positivity) (by linarith [le_of_not_gt hx]) _
    simpa only [mul_div_assoc] using hprod ha x hx0 hax (by positivity) hs

private theorem le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a^2 ≤ b^2) : a ≤ b :=
  (le_abs_self _).trans ((sq_le_sq.mp h).trans_eq (abs_of_nonneg hb))

set_option maxHeartbeats 1400000 in
/-- A single polynomially weighted seminorm of order one bounds the full
ordinary relative form norm for ordered tuple statistics. -/
theorem exists_relativeVector_le_weightedCOne (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {f : (Fin k → ℂ) → ℝ}, ContDiff ℝ ∞ f → ∀ {C : ℝ}, 0 ≤ C →
        (∀ x, ‖f x‖ + ‖fderiv ℝ f x‖ ≤ C / (1 + ‖x‖) ^ (2 * (k + 1) + 2)) →
        (∀ᵐ η ∂palmLaw, Summable (fun i : Fin k ↪ Occ η => ‖f (tuple η i)‖)) →
        ∃ u : RelDom, ‖u‖ ≤ K * C ∧
          ∀ᵐ η ∂palmLaw, relativeForm.incl u η = compactFactorialStatistic f η := by
  obtain ⟨b, hb, hI, h1, h0, B, hB, hb'⟩ := exists_tuple_bump k
  let m := 2 * (k+1)
  let A := Real.sqrt (2 * ((m.factorial : ℝ) * 2^m * Real.exp 2))
  let S (n : ℕ) : ℝ := (1 / ((n : ℝ) + 1)^2)
  let L := (2+2*B) * A
  have hL : 0 ≤ L := by unfold L; positivity
  have hS : Summable S := by
    simpa only [S, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by decide : 1 < 2))
  refine ⟨L * (3^m + 5^m * ∑' n, S n), by positivity, ?_⟩
  intro f hf C hC hf' hsum
  let H := (2+2*B)*C
  have hH : 0 ≤ H := by unfold H; positivity
  let fn (n : ℕ) := spatialCut b n * f
  have hfn (n : ℕ) : ContDiff ℝ ∞ (fn n) := (contDiff_spatialCut hb n).mul hf
  have hzero (n : ℕ) (x : Fin k → ℂ) (hx : 2*((n : ℝ)+1) ≤ ‖x‖) : fn n x = 0 := by
    simp [fn, spatialCut_eq_zero h0 hx]
  have hc (n : ℕ) : HasCompactSupport (fn n) :=
    HasCompactSupport.intro (isCompact_closedBall 0 (2*((n : ℝ)+1)))
      (fun x hx => hzero n x (le_of_not_ge (by simpa only [mem_closedBall_zero_iff] using hx)))
  let u (n : ℕ) := compactFactorialVector (hfn n) (hc n)
  have hvec {g : (Fin k → ℂ) → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
      {R U : ℝ} (hR : 0 ≤ R) (hU : 0 ≤ U)
      (hgs : ∀ x, (∃ j, x j ∉ ball 0 R) → g x = 0)
      (hgb : ∀ x, ‖g x‖ ≤ U ∧ ‖fderiv ℝ g x‖ ≤ U) :
      ‖compactFactorialVector hg hgc‖ ≤ U * A * (R+1)^m := by
    obtain ⟨t, ht, hM⟩ := palmMoment_le_polynomial m (show 1 ≤ R+1 by linarith)
    have hv := norm_compactFactorialVector_sq_le_window hg hgc hR hU ht hgs
      (fun x => (hgb x).1) (fun x => (hgb x).2)
    apply le_of_sq_le_sq_nonneg (by positivity)
    refine hv.trans ((mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 2 * U^2)).trans_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * ((m.factorial : ℝ) * 2^m * Real.exp 2))]
    ring
  obtain ⟨hinit, hshell⟩ := polynomial_cutoff_bounds hb hf hI h1 hB hC hb' hf'
  have hi : ‖u 0‖ ≤ L * 3^m * C := by
    have hb0 (x : Fin k → ℂ) (hx : ∃ j, x j ∉ ball 0 2) : fn 0 x = 0 := by
      obtain ⟨j, hj⟩ := hx
      apply hzero 0 x
      have hj' : (2 : ℝ) ≤ ‖x j‖ := le_of_not_gt fun h => hj (mem_ball_zero_iff.mpr h)
      simpa using hj'.trans (norm_le_pi_norm x j)
    have h := hvec (hfn 0) (hc 0) (by norm_num : (0 : ℝ) ≤ 2) hH hb0 hinit
    change ‖u 0‖ ≤ H * A * (2+1)^m at h
    calc
      _ ≤ _ := h
      _ = _ := by unfold H L; norm_num; ring
  have hdist (n : ℕ) : dist (u n) (u (n+1)) ≤ L * 5^m * C * S n := by
    rw [dist_comm, dist_eq_norm]
    rw [show u (n+1) - u n =
      compactFactorialVector ((hfn (n+1)).sub (hfn n)) ((hc (n+1)).sub (hc n)) from
        compactFactorialVector_sub _ _ _ _]
    let R := 2*((n : ℝ)+2)
    have hs (x : Fin k → ℂ) (hx : ∃ j, x j ∉ ball 0 R) : (fn (n+1) - fn n) x = 0 := by
      obtain ⟨j, hj⟩ := hx
      have hxR : R ≤ ‖x‖ :=
        (le_of_not_gt (fun h : ‖x j‖ < R => hj (mem_ball_zero_iff.mpr h))).trans
          (norm_le_pi_norm x j)
      have hxS : 2 * (((n + 1 : ℕ) : ℝ) + 1) ≤ ‖x‖ := by
        dsimp [R] at hxR
        push_cast
        linarith only [hxR]
      have hxN : 2*((n : ℝ)+1) ≤ ‖x‖ := by dsimp [R] at hxR; linarith
      rw [Pi.sub_apply, hzero (n+1) x hxS, hzero n x hxN, sub_zero]
    have he : fn (n+1) - fn n = (spatialCut b (n+1) - spatialCut b n) * f :=
      (sub_mul _ _ _).symm
    let r := (n : ℝ) + 1
    have hr : 0 < r := by unfold r; positivity
    have h := hvec ((hfn (n+1)).sub (hfn n)) ((hc (n+1)).sub (hc n))
      (R := R) (U := H / r^(m+2)) (by unfold R; positivity) (by positivity) hs
      (fun x => by
        change ‖(fn (n+1) - fn n) x‖ ≤ _ ∧ ‖fderiv ℝ (fn (n+1) - fn n) x‖ ≤ _
        rw [he]
        exact hshell n x)
    refine h.trans ?_
    have hr' : R+1 ≤ 5*r := by dsimp [R,r]; linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      _ ≤ H / r^(m+2) * A * (5*r)^m := by gcongr
      _ = _ := by
        unfold L H S
        rw [mul_pow, pow_add]
        change _ = _ * (1 / r^2)
        field_simp [hr.ne']
  have hsumBound := hS.mul_left (L * 5 ^ m * C)
  have hcu := cauchySeq_of_dist_le_of_summable _ hdist hsumBound
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcu
  have hclose := dist_le_tsum_of_dist_le_of_tendsto₀ _ hdist hsumBound hv
  rw [tsum_mul_left] at hclose
  refine ⟨v, ?_, ?_⟩
  · calc
      ‖v‖ ≤ ‖v - u 0‖ + ‖u 0‖ := by
        simpa only [sub_add_cancel] using norm_add_le (v - u 0) (u 0)
      _ ≤ _ := (add_le_add
        (show ‖v - u 0‖ ≤ L * 5^m * C * ∑' n, S n by rwa [dist_comm, dist_eq_norm] at hclose) hi)
        |>.trans_eq (by ring)
  · have hv' : Tendsto (fun n => relativeForm.incl (u n)) atTop (𝓝 (relativeForm.incl v)) :=
      (relativeForm.incl.continuous.tendsto v).comp hv
    obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hv').exists_seq_tendsto_ae
    have hrep : ∀ᵐ η ∂palmLaw, ∀ n, relativeForm.incl (u n) η = compactFactorialStatistic (fn n) η :=
      ae_all_iff.mpr (fun n => compactFactorialVector_value_ae (hfn n) (hc n))
    filter_upwards [hlim, hrep, hsum] with η hlim hrep hsum
    have hp : Tendsto (fun n => compactFactorialStatistic (fn n) η) atTop
        (𝓝 (compactFactorialStatistic f η)) := by
      apply tendsto_tsum_of_dominated_convergence hsum
      · intro i
        apply tendsto_const_nhds.congr'
        obtain ⟨N, hN⟩ := exists_nat_ge ‖tuple η i‖
        filter_upwards [eventually_ge_atTop N] with n hn
        have hx : ‖tuple η i‖ ≤ (n : ℝ)+1 := by
          have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        simp [fn, spatialCut_eq_one h1 hx]
      · exact Eventually.of_forall fun n i => by
          change ‖spatialCut b n (tuple η i) * f (tuple η i)‖ ≤ _
          have hcut : spatialCut b n (tuple η i) ∈ Icc (0 : ℝ) 1 := hI _
          rw [norm_mul, Real.norm_of_nonneg hcut.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hcut.2
    exact tendsto_nhds_unique hlim ((hp.comp hns.tendsto_atTop).congr
      (fun n => (hrep (ns n)).symm))

private theorem integrable_inv_tuple_weight (k : ℕ) :
    Integrable (fun x : Fin k → ℂ => 1 / (1 + ‖x‖) ^ (2 * (k+1) + 2)) volume := by
  have hd : (Module.finrank ℝ (Fin k → ℂ) : ℝ) < ((2 * (k+1) + 2 : ℕ) : ℝ) := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
    linarith
  simpa only [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖(_ : Fin k → ℂ)‖), Real.rpow_natCast,
    one_div] using (integrable_one_add_norm (μ := (volume : Measure (Fin k → ℂ))) hd)

private theorem integrable_of_tuple_bound {k : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : (Fin k → ℂ) → F} (hm : AEStronglyMeasurable f volume) {C : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ C / (1 + ‖x‖) ^ (2 * (k+1) + 2)) :
    Integrable f volume := by
  apply ((integrable_inv_tuple_weight k).const_mul C).mono' hm
  exact ae_of_all _ fun x => by simpa only [Pi.mul_apply, mul_one_div] using hf x

/-- A smooth kernel bounded by the integrable tuple weight has an absolutely
summable factorial statistic at Palm-almost every configuration. -/
theorem ae_summable_factorial_of_tuple_bound {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : Continuous f) {C : ℝ}
    (h : ∀ x, ‖f x‖ ≤ C / (1 + ‖x‖) ^ (2 * (k+1) + 2)) :
    ∀ᵐ η ∂palmLaw, Summable (fun i : Fin k ↪ Occ η => ‖f (tuple η i)‖) := by
  let g (x : Fin k → ℂ) : ℂ := f x
  have hg : Continuous g := Complex.continuous_ofReal.comp hf
  have hi := integrable_of_tuple_bound hg.aestronglyMeasurable
    (fun x => by simpa only [g, Complex.norm_real] using h x)
  filter_upwards [ae_summable_ordered hg.measurable hi] with η hη
  simpa only [g, Complex.norm_real] using summable_norm_iff.mpr hη

/-- Quantitative transfer of the weighted first-derivative approximation to
the pinned Palm graph, with absolute summability supplied by the weight. -/
theorem relativeVector_le_weightedCOne (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {f : (Fin k → ℂ) → ℝ}, ContDiff ℝ ∞ f → ∀ {C : ℝ}, 0 ≤ C →
        (∀ x, ‖f x‖ + ‖fderiv ℝ f x‖ ≤ C / (1 + ‖x‖) ^ (2*(k+1)+2)) →
        ∃ u : RelDom, ‖u‖ ≤ K * C ∧
          ∀ᵐ η ∂palmLaw, relativeForm.incl u η = compactFactorialStatistic f η := by
  obtain ⟨K, hK, h⟩ := exists_relativeVector_le_weightedCOne k
  refine ⟨K, hK, ?_⟩
  intro f hf C hC hf'
  refine h hf hC hf' ?_
  exact ae_summable_factorial_of_tuple_bound hf.continuous fun x =>
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hf' x)

open private temperate_prod pow_weighted_gaussian_bounded from Ginibre.Fluct.PalmGaussianMembership

/-- Evaluate a Gaussian monomial on the labelled tuple before summing over occurrences. -/
def harmonicLegKernel {k : ℕ} (a : Fin k → Leg) (x : Fin k → ℂ) : ℂ :=
  ∏ j, x j ^ (a j).p * (star (x j)) ^ (a j).q *
    (Real.exp (-(((a j).num : ℝ) / (a j).den) * ‖x j‖ ^ 2) : ℂ)

private def harmonicExponent {k : ℕ} (a : Fin k → Leg) (x : Fin k → ℂ) : ℝ :=
  ∑ j, ((a j).num : ℝ) / (a j).den * ‖x j‖ ^ 2

private def harmonicPolynomial {k : ℕ} (a : Fin k → Leg) (x : Fin k → ℂ) : ℂ :=
  ∏ j, x j ^ (a j).p * (star (x j)) ^ (a j).q

private theorem harmonicLegKernel_eq_smul {k : ℕ} (a : Fin k → Leg) (x : Fin k → ℂ) :
    harmonicLegKernel a x = Real.exp (-harmonicExponent a x) • harmonicPolynomial a x := by
  classical
  unfold harmonicLegKernel harmonicExponent harmonicPolynomial
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  simp only [Complex.real_smul, Complex.ofReal_prod, neg_mul]
  rw [mul_comm]
  exact Finset.prod_mul_distrib

private theorem temperate_harmonicPolynomial {k : ℕ} (a : Fin k → Leg) :
    Function.HasTemperateGrowth (harmonicPolynomial a) := by
  apply temperate_prod
  intro j _
  have hj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℂ) j).hasTemperateGrowth
  have hc : Function.HasTemperateGrowth (fun x : Fin k → ℂ => star (x j)) :=
    Complex.conjLIE.toContinuousLinearEquiv.hasTemperateGrowth.comp hj
  exact (hj.pow _).fun_mul (hc.pow _)

private theorem temperate_harmonicExponent {k : ℕ} (a : Fin k → Leg) :
    Function.HasTemperateGrowth (harmonicExponent a) := by
  apply Function.HasTemperateGrowth.sum
  intro j _
  have hj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℂ) j).hasTemperateGrowth
  have hsq : Function.HasTemperateGrowth (fun x : Fin k → ℂ => ‖x j‖ ^ 2) :=
    (hasTemperateGrowth_norm_sq ℂ).comp hj
  exact (Function.HasTemperateGrowth.const (((a j).num : ℝ) / (a j).den)).fun_mul hsq

private theorem harmonicExponent_coercive {k : ℕ} {a : Fin k → Leg}
    (ha : ∀ j, 0 < (a j).num ∧ 0 < (a j).den) :
    ∃ b : ℝ, 0 < b ∧ ∀ x, b * ‖x‖^2 ≤ harmonicExponent a x := by
  classical
  let v (j : Fin k) : ℝ := (a j).num / (a j).den
  have hp (j : Fin k) : 0 < v j := by
    rcases ha j with ⟨hn, hd⟩
    unfold v
    positivity
  have hsmall (s : Finset (Fin k)) : ∃ b : ℝ, 0 < b ∧ ∀ j ∈ s, b ≤ v j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | insert i s hi ih =>
        obtain ⟨b, hb, h⟩ := ih
        refine ⟨min b (v i), lt_min hb (hp i), ?_⟩
        intro j hji
        rcases Finset.mem_insert.mp hji with rfl | hji
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h j hji)
  obtain ⟨b, hb, he⟩ := hsmall Finset.univ
  refine ⟨b, hb, fun x => ?_⟩
  have hq : 0 ≤ harmonicExponent a x := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hp j).le (sq_nonneg _)
  have hn : ‖x‖ ≤ Real.sqrt (harmonicExponent a x / b) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro j
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
    apply (le_div_iff₀ hb).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (he j (Finset.mem_univ _)) (sq_nonneg _)).trans
      (show _ ≤ ∑ i, v i * ‖x i‖^2 from
        Finset.single_le_sum (f := fun i => v i * ‖x i‖^2)
          (fun i _ => mul_nonneg (hp i).le (sq_nonneg _)) (Finset.mem_univ j))
  have h := (le_div_iff₀ hb).mp
    ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt (div_nonneg hq hb.le)))
  simpa only [mul_comm] using h

private theorem exp_mul_temperate_weight {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A Q : X → ℝ} (hA : Function.HasTemperateGrowth A) (hQ : Function.HasTemperateGrowth Q)
    {b : ℝ} (hb : 0 < b) (hbQ : ∀ x, b * ‖x‖^2 ≤ Q x) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖(fun y => Real.exp (-Q y) * A y) x‖ + ‖fderiv ℝ (fun y => Real.exp (-Q y) * A y) x‖
        ≤ C / (1+‖x‖)^p := by
  obtain ⟨m, U, hU, hA'⟩ := hA.norm_iteratedFDeriv_le_uniform 1
  obtain ⟨n, V, hV, hQ'⟩ := hQ.norm_iteratedFDeriv_le_uniform 1
  obtain ⟨W, hW, hW'⟩ := pow_weighted_gaussian_bounded hb (m+n+p)
  refine ⟨(2*U+U*V)*W, by positivity, fun x => ?_⟩
  let z := 1 + ‖x‖
  have hz : 1 ≤ z := by dsimp [z]; linarith [norm_nonneg x]
  have ha : ‖A x‖ ≤ U*z^m := by simpa only [norm_iteratedFDeriv_zero] using hA' 0 zero_le_one x
  have ha' : ‖fderiv ℝ A x‖ ≤ U*z^m := by simpa only [norm_iteratedFDeriv_one] using hA' 1 le_rfl x
  have hq' : ‖fderiv ℝ Q x‖ ≤ V*z^n := by simpa only [norm_iteratedFDeriv_one] using hQ' 1 le_rfl x
  have hd := (((hQ.1.differentiable (by simp) x).hasFDerivAt.neg).exp).mul
    (hA.1.differentiable (by simp) x).hasFDerivAt
  have hderiv : ‖fderiv ℝ (fun y => Real.exp (-Q y) * A y) x‖ ≤ Real.exp (-Q x) *
       (‖fderiv ℝ A x‖ + ‖A x‖ * ‖fderiv ℝ Q x‖) := by
    change ‖fderiv ℝ ((fun y => Real.exp ((-Q) y)) * A) x‖ ≤ _
    rw [hd.fderiv]
    refine (norm_add_le _ _).trans_eq ?_
    simp only [Pi.neg_apply, norm_smul, norm_neg, Real.norm_of_nonneg (Real.exp_nonneg _)]
    ring
  have hExp : Real.exp (-Q x) ≤ Real.exp (-b*‖x‖^2) :=
    Real.exp_le_exp.mpr (by linarith only [hbQ x])
  calc
    _ ≤ Real.exp (-Q x) * (‖A x‖ + ‖fderiv ℝ A x‖ + ‖A x‖ * ‖fderiv ℝ Q x‖) := by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      nlinarith only [hderiv]
    _ ≤ Real.exp (-Q x) * ((2*U+U*V)*z^(m+n)) := by
      have hmn : z^m ≤ z^(m+n) := pow_le_pow_right₀ hz (by omega)
      have hprod := mul_le_mul ha hq' (norm_nonneg _) (by positivity : 0 ≤ U*z^m)
      rw [show U*z^m*(V*z^n) = U*V*z^(m+n) by rw [pow_add]; ring] at hprod
      gcongr
      nlinarith only [ha, ha', hprod, mul_le_mul_of_nonneg_left hmn hU]
    _ ≤ Real.exp (-b*‖x‖^2) * ((2*U+U*V)*z^(m+n)) :=
      mul_le_mul_of_nonneg_right hExp (by positivity)
    _ ≤ _ := by
      apply (le_div_iff₀ (by positivity : 0 < z^p)).2
      calc
        _ = (2*U+U*V) * (z^(m+n+p) * Real.exp (-b*‖x‖^2)) := by rw [pow_add z (m+n) p]; ring
        _ ≤ _ := by gcongr; exact hW' _ (norm_nonneg _)

private theorem harmonic_kernel_weight {k : ℕ} {a : Fin k → Leg}
    (ha : ∀ j, 0 < (a j).num ∧ 0 < (a j).den) (π : ℂ →L[ℝ] ℝ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖π (harmonicLegKernel a x)‖ +
      ‖fderiv ℝ (π ∘ harmonicLegKernel a) x‖ ≤ C / (1+‖x‖)^p := by
  obtain ⟨b, hb, hQ⟩ := harmonicExponent_coercive ha
  have hA := π.hasTemperateGrowth.comp (temperate_harmonicPolynomial a)
  have he : π ∘ harmonicLegKernel a = fun y => Real.exp (-harmonicExponent a y) *
      π (harmonicPolynomial a y) := by
    funext x
    change π (harmonicLegKernel a x) = _
    rw [harmonicLegKernel_eq_smul, map_smul, smul_eq_mul]
  change ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖(π ∘ harmonicLegKernel a) x‖ +
    ‖fderiv ℝ (π ∘ harmonicLegKernel a) x‖ ≤ C / (1+‖x‖)^p
  rw [he]
  exact exp_mul_temperate_weight hA (temperate_harmonicExponent a) hb hQ p

private theorem contDiff_harmonic_kernel {k : ℕ} (a : Fin k → Leg) (π : ℂ →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (π ∘ harmonicLegKernel a) := by
  have he : π ∘ harmonicLegKernel a = fun y => Real.exp (-harmonicExponent a y) *
      π (harmonicPolynomial a y) := by
    funext x
    change π (harmonicLegKernel a x) = _
    rw [harmonicLegKernel_eq_smul, map_smul, smul_eq_mul]
  rw [he]
  exact (temperate_harmonicExponent a).1.neg.exp.mul
    (π.hasTemperateGrowth.comp (temperate_harmonicPolynomial a)).1


/-- The exact set of domain generators used by the all-harmonic contract. -/
def harmonicDomainGenerators : Set RelDom :=
  {u | ∃ l : List Leg,
    (∀ i ∈ l, 0 < i.num ∧ 0 < i.den ∧ Nat.Coprime i.num i.den) ∧
    ∃ π : ℂ → ℝ, (π = Complex.re ∨ π = Complex.im) ∧
      ∀ᵐ η ∂palmLaw, Summable (trialTerm l η) ∧
        relativeForm.incl u η = π (∑' i, trialTerm l η i)}

/-- The earlier first-harmonic real trials are among the all-harmonic generators. -/
theorem gaussianFactorialVectors_subset_harmonicDomainGenerators :
    gaussianFactorialVectors ⊆ harmonicDomainGenerators := by
  rintro u ⟨l, hl, hu⟩
  exact ⟨l, hl.2.1, Complex.re, Or.inl rfl, hu⟩

/-- Every previously admitted trial has a representative in the all-harmonic class,
using the hypothesis-free membership proof for the literal first-harmonic contract. -/
theorem exists_harmonicDomainGenerator_of_validTrial (l : List Leg) (hl : validTrial l) :
    ∃ u ∈ harmonicDomainGenerators,
      ∀ᵐ η ∂palmLaw, Summable (trialTerm l η) ∧
        relativeForm.incl u η = (∑' i, trialTerm l η i).re := by
  obtain ⟨u, hu⟩ := gaussianFactorialMembership l hl
  exact ⟨u, gaussianFactorialVectors_subset_harmonicDomainGenerators ⟨l, hl, hu⟩, hu⟩

private theorem ae_summable_harmonicLegKernel {k : ℕ} {a : Fin k → Leg}
    (ha : ∀ j, 0 < (a j).num ∧ 0 < (a j).den) :
    ∀ᵐ η ∂palmLaw, Summable (fun i : Fin k ↪ Occ η => harmonicLegKernel a (tuple η i)) := by
  obtain ⟨A, hA0, hA⟩ := harmonic_kernel_weight ha Complex.reCLM (2*(k+1)+2)
  obtain ⟨B, hB0, hB⟩ := harmonic_kernel_weight ha Complex.imCLM (2*(k+1)+2)
  have hcon : Continuous (harmonicLegKernel a) := by
    simp_rw [funext (harmonicLegKernel_eq_smul a)]
    exact (temperate_harmonicExponent a).1.neg.exp.continuous.smul
      (temperate_harmonicPolynomial a).1.continuous
  apply ae_summable_ordered hcon.measurable
  apply integrable_of_tuple_bound hcon.aestronglyMeasurable (C := A+B)
  intro x
  rw [add_div]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (hA x))
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (hB x)))

private theorem harmonicLegKernel_trialTerm {k : ℕ} (a : Fin k → Leg) (η : Conf)
    (i : Fin (List.ofFn a).length ↪ Occ η) :
    trialTerm (List.ofFn a) η i =
      harmonicLegKernel a (tuple η
        ((finCongr (List.length_ofFn (f := a))).embeddingCongr (Equiv.refl (Occ η)) i)) := by
  let e := finCongr (List.length_ofFn (f := a))
  unfold trialTerm harmonicLegKernel
  refine Fintype.prod_equiv e _ _ ?_
  intro j
  simp only [List.get_ofFn, tuple]
  rfl

set_option maxHeartbeats 1200000 in
/-- Gaussian monomials at arbitrary angular degree, and either real projection,
have an absolutely summable realization in the pinned ordinary Palm domain. -/
theorem exists_harmonicDomainGenerator_of_legs {k : ℕ} (a : Fin k → Leg)
    (ha : ∀ j, 0 < (a j).num ∧ 0 < (a j).den ∧ Nat.Coprime (a j).num (a j).den)
    (π : ℂ →L[ℝ] ℝ) (hπ : π = Complex.reCLM ∨ π = Complex.imCLM) :
    ∃ u ∈ harmonicDomainGenerators, ∀ᵐ η ∂palmLaw,
      relativeForm.incl u η = compactFactorialStatistic (π ∘ harmonicLegKernel a) η := by
  have hpos (j : Fin k) : 0 < (a j).num ∧ 0 < (a j).den := ⟨(ha j).1, (ha j).2.1⟩
  obtain ⟨C, hC, h⟩ := harmonic_kernel_weight hpos π (2*(k+1)+2)
  obtain ⟨K, hK, hRel⟩ := relativeVector_le_weightedCOne k
  obtain ⟨u, hu, hrep⟩ := hRel (contDiff_harmonic_kernel a π) hC h
  refine ⟨u, ?_, hrep⟩
  let l := List.ofFn a
  let e := finCongr (List.length_ofFn (f := a))
  refine ⟨l, ?_, π, ?_, ?_⟩
  · simpa [l, List.mem_ofFn] using ha
  · rcases hπ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  filter_upwards [ae_summable_harmonicLegKernel hpos, hrep] with η hs hη
  let E := e.embeddingCongr (Equiv.refl (Occ η))
  have hterm : trialTerm l η = fun i => harmonicLegKernel a (tuple η (E i)) :=
    funext (harmonicLegKernel_trialTerm a η)
  refine ⟨hterm ▸ E.summable_iff.mpr hs, ?_⟩
  rw [hη, compactFactorialStatistic, hterm]
  rw [E.tsum_eq (fun i => harmonicLegKernel a (tuple η i)), π.map_tsum hs]
  rfl

/-- Finite real linear combinations of either component of the ordered Gaussian kernels. -/
def harmonicTupleSpan (k : ℕ) : Submodule ℝ ((Fin k → ℂ) → ℝ) :=
  Submodule.span ℝ {f | ∃ (a : Fin k → Leg),
    (∀ j, 0 < (a j).num ∧ 0 < (a j).den ∧ Nat.Coprime (a j).num (a j).den) ∧
    ∃ π : ℂ →L[ℝ] ℝ, (π = Complex.reCLM ∨ π = Complex.imCLM) ∧
      f = π ∘ harmonicLegKernel a}

private theorem measurable_harmonicSpan_lift {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : f ∈ harmonicTupleSpan k) :
    ContDiff ℝ ∞ f ∧
    ∃ u ∈ Submodule.span ℝ harmonicDomainGenerators,
      ∀ᵐ η ∂palmLaw, Summable (fun i : Fin k ↪ Occ η => ‖f (tuple η i)‖) ∧
        relativeForm.incl u η = compactFactorialStatistic f η := by
  unfold harmonicTupleSpan at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, ha, π, hπ, rfl⟩ := hf
    have hpos (j : Fin k) : 0 < (a j).num ∧ 0 < (a j).den := ⟨(ha j).1, (ha j).2.1⟩
    have hd := contDiff_harmonic_kernel a π
    obtain ⟨u, hu, hrep⟩ := exists_harmonicDomainGenerator_of_legs a ha π hπ
    obtain ⟨C, hC, h⟩ := harmonic_kernel_weight hpos π (2*(k+1)+2)
    refine ⟨hd, u, Submodule.subset_span hu, ?_⟩
    filter_upwards [ae_summable_factorial_of_tuple_bound hd.continuous (fun x =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (h x)), hrep] with η hs hη
    exact ⟨hs, hη⟩
  | zero =>
    refine ⟨contDiff_const, 0, Submodule.zero_mem _, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ (2 : ℝ≥0∞) palmLaw] with η hη
    refine ⟨by simp, ?_⟩
    simpa only [map_zero, compactFactorialStatistic, Pi.zero_apply, tsum_zero] using hη
  | add f g _ _ ihf ihg =>
    obtain ⟨hf, u, hu, hU⟩ := ihf
    obtain ⟨hg, v, hv, hV⟩ := ihg
    refine ⟨hf.add hg, u + v, Submodule.add_mem _ hu hv, ?_⟩
    filter_upwards [hU, hV, Lp.coeFn_add (relativeForm.incl u) (relativeForm.incl v)]
      with η ⟨hs, hη⟩ ⟨ht, hη'⟩ he
    refine ⟨(hs.add ht).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _), ?_⟩
    rw [map_add, he]
    change relativeForm.incl u η + relativeForm.incl v η = _
    rw [hη, hη']
    exact (hs.of_norm.tsum_add ht.of_norm).symm
  | smul r f _ ih =>
    obtain ⟨hf, u, hu, hU⟩ := ih
    refine ⟨hf.const_smul r, r • u, Submodule.smul_mem _ r hu, ?_⟩
    filter_upwards [hU, Lp.coeFn_smul r (relativeForm.incl u)] with η ⟨hs, hη⟩ he
    refine ⟨by simpa only [Pi.smul_apply, norm_smul] using hs.mul_left ‖r‖, ?_⟩
    rw [map_smul, he]
    change r * relativeForm.incl u η = _
    rw [hη]
    exact (tsum_mul_left : (∑' i : Fin k ↪ Occ η, r * f (tuple η i)) = _).symm

private theorem ae_summable_compact_harmonic_comparison {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    ∀ᵐ η ∂palmLaw, Summable (fun i : Fin k ↪ Occ η => ‖f (tuple η i)‖) := by
  let g (x : Fin k → ℂ) : ℂ := f x
  have hg : Continuous g := Complex.continuous_ofReal.comp hf
  have hgc : HasCompactSupport g := by
    apply HasCompactSupport.intro' hc.isCompact isClosed_closure
    intro x hx
    change (f x : ℂ) = 0
    rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero]
  filter_upwards [ae_summable_ordered hg.measurable (hg.integrable_of_hasCompactSupport hgc)] with η hη
  simpa only [g, Complex.norm_real] using summable_norm_iff.mpr hη

/-- A weighted first-derivative approximation by a finite Gaussian combination
gives a quantitative approximation of its compact factorial graph vector. -/
theorem compactFactorialVector_dist_le_of_weighted_approximation (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {f g : (Fin k → ℂ) → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f),
        g ∈ harmonicTupleSpan k → ∀ {C : ℝ}, 0 ≤ C →
        (∀ x, ‖(f - g) x‖ + ‖fderiv ℝ (f - g) x‖ ≤ C / (1 + ‖x‖) ^ (2*(k+1)+2)) →
        ∃ u ∈ Submodule.span ℝ harmonicDomainGenerators,
          dist (compactFactorialVector hf hc) u ≤ K * C := by
  obtain ⟨K, hK, hRel⟩ := relativeVector_le_weightedCOne k
  refine ⟨K, hK, ?_⟩
  intro f g hf hc hg C hC hab
  obtain ⟨hg, v, hv, hV⟩ := measurable_harmonicSpan_lift hg
  obtain ⟨w, hw, hW⟩ := hRel (hf.sub hg) hC hab
  let u := compactFactorialVector hf hc
  refine ⟨v, hv, ?_⟩
  have hwEq : u - v = w := by
    apply Ginibre.Dyn.RelativeForm.incl_injective
    change relativeForm.incl (u - v) = relativeForm.incl w
    rw [map_sub]
    apply Lp.ext
    filter_upwards [hV, hW, compactFactorialVector_value_ae hf hc,
      ae_summable_compact_harmonic_comparison hf.continuous hc,
      Lp.coeFn_sub (relativeForm.incl u) (relativeForm.incl v)]
      with η ⟨hg, hvη⟩ hwη huη hfη he
    rw [he]
    change relativeForm.incl u η - relativeForm.incl v η = _
    rw [huη, hvη, hwη]
    exact (hfη.of_norm.tsum_sub hg.of_norm).symm
  change dist u v ≤ K*C
  rwa [dist_eq_norm, hwEq]

/-- The order-zero kernel is a scalar multiple of the empty Gaussian product. -/
theorem mem_harmonicTupleSpan_zero_order (f : (Fin 0 → ℂ) → ℝ) :
    f ∈ harmonicTupleSpan 0 := by
  have hone : (1 : (Fin 0 → ℂ) → ℝ) ∈ harmonicTupleSpan 0 := by
    apply Submodule.subset_span
    refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, Complex.reCLM, Or.inl rfl, ?_⟩
    funext x
    simp [harmonicLegKernel]
  have he : f = f 0 • (1 : (Fin 0 → ℂ) → ℝ) := by
    funext x
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]
  rw [he]
  exact Submodule.smul_mem _ _ hone

/-- Outstanding analytic approximation on the positive-order finite tuple spaces.
Only a single weighted seminorm of order one is required. -/
def HarmonicWeightedKernelApproximation : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (f : (Fin k → ℂ) → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
    ∀ ε : ℝ, 0 < ε → ∃ g ∈ harmonicTupleSpan k,
      ∀ x, ‖(f - g) x‖ + ‖fderiv ℝ (f - g) x‖ ≤ ε / (1 + ‖x‖) ^ (2*(k+1)+2)

private theorem harmonicApprox_all_orders (h : HarmonicWeightedKernelApproximation)
    (k : ℕ) (f : (Fin k → ℂ) → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g ∈ harmonicTupleSpan k,
      ∀ x, ‖(f - g) x‖ + ‖fderiv ℝ (f - g) x‖ ≤ ε / (1 + ‖x‖) ^ (2*(k+1)+2) := by
  cases k with
  | succ k => exact h _ (Nat.succ_pos _) f hf hc ε hε
  | zero =>
    refine ⟨f, mem_harmonicTupleSpan_zero_order f, fun x => ?_⟩
    simp only [sub_self, Pi.zero_apply, fderiv_zero, norm_zero, add_zero]
    positivity

/- The remaining implication is kept private while the analytic approximation is open. -/
private theorem allHarmonicDensity_from_kernel_approx (h : HarmonicWeightedKernelApproximation) :
    AllHarmonicGaussianDensity := by
  let V := Submodule.span ℝ harmonicDomainGenerators
  change Dense (V : Set RelDom)
  have hcompact : compactFactorialVectors ⊆ closure (V : Set RelDom) := by
    rintro u ⟨k, f, hf, hc, hu⟩
    have hu' : u = compactFactorialVector hf hc := by
      apply Ginibre.Dyn.RelativeForm.incl_injective
      apply Lp.ext
      filter_upwards [hu, compactFactorialVector_value_ae hf hc] with η h₁ h₂
      exact h₁.trans h₂.symm
    rw [hu']
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨K, hK, hdist⟩ := compactFactorialVector_dist_le_of_weighted_approximation k
    have hK' : 0 < K + 1 := by positivity
    obtain ⟨g, hg, hab⟩ := harmonicApprox_all_orders h k f hf hc (ε/(K+1)) (div_pos hε hK')
    obtain ⟨v, hv, hbound⟩ := hdist hf hc hg (div_nonneg hε.le hK'.le) hab
    refine ⟨v, hv, hbound.trans_lt ?_⟩
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hK').2 (by linarith)
  have hle : Submodule.span ℝ compactFactorialVectors ≤ V.topologicalClosure :=
    Submodule.span_le.mpr hcompact
  exact dense_iff_closure_eq.mpr (by
    apply eq_univ_of_univ_subset
    rw [← compactFactorialDensity.closure_eq]
    exact closure_minimal hle V.isClosed_topologicalClosure)

end
end Ginibre.Fluct.Palm
