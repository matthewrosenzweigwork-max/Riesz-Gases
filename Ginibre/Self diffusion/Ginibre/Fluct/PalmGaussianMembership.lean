import Ginibre.Fluct.PalmFactorialCore
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Gaussian factorial trials in the graph of the ordinary relative Palm form. -/

namespace Ginibre.Fluct.Palm

open Filter Function Set MeasureTheory Metric
open scoped ContDiff ENNReal NNReal Topology
open Ginibre.ConfSpace (Conf)
open Ginibre.ConfSpace.Campbell (Occ tuple)
open GinibrePalm (palmLaw)
open Ginibre.Dyn
open RelativeForm (RelDom relativeForm commonDer occDer)
open Ginibre.Core (Csector IsLocal)
open Ginibre.Static (IsL2)

noncomputable section

open private factorial_enorm_bound from Ginibre.Fluct.PalmFactorialCore

def palmWindowMoment (m : ℕ) (t r : ℝ) : ℝ :=
  (m.factorial : ℝ) * t⁻¹ ^ m * Real.exp (t + r ^ 2 * (Real.exp t - 1))

private theorem lintegral_palm_window_moment (m : ℕ) {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) :
    (∫⁻ η : Conf, ENNReal.ofReal ((1 + (η.toMeasure (ball 0 r)).toReal) ^ m) ∂palmLaw) ≤
      ENNReal.ofReal (palmWindowMoment m t r) := by
  let B := ball (0 : ℂ) r
  let A : ℝ := (m.factorial : ℝ) * t⁻¹ ^ m * Real.exp t
  have hA : 0 ≤ A := by positivity
  have hm : Measurable (fun η : Conf => ENNReal.ofReal (Real.exp (t * (η.toMeasure B).toReal))) :=
    (Real.continuous_exp.measurable.comp ((Ginibre.ConfSpace.measurable_count measurableSet_ball).ennreal_toReal.const_mul t)).ennreal_ofReal
  have hpt (x : ℝ) (hx : 0 ≤ x) :
      (1 + x) ^ m ≤ A * Real.exp (t * x) := by
    have hd := Real.pow_div_factorial_le_exp (t * (1+x)) (by positivity) m
    have hd' := (div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).mp hd
    have h := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ t⁻¹ ^ m)
    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht.ne', one_pow, one_mul,
      mul_add, mul_one, Real.exp_add] at h
    unfold A
    nlinarith only [h]
  calc
    _ ≤ ∫⁻ η : Conf, ENNReal.ofReal A * ENNReal.ofReal (Real.exp (t * (η.toMeasure B).toReal)) ∂palmLaw := by
      apply lintegral_mono
      intro η
      change ENNReal.ofReal _ ≤ ENNReal.ofReal A * ENNReal.ofReal _
      rw [← ENNReal.ofReal_mul hA]
      exact ENNReal.ofReal_le_ofReal (hpt _ ENNReal.toReal_nonneg)
    _ ≤ ENNReal.ofReal (palmWindowMoment m t r) := by
      rw [lintegral_const_mul _ hm]
      have h := lintegral_exp_palm_count_le (B := B) measurableSet_ball isBounded_ball ht.le
      have hV : Real.pi⁻¹ * (volume B).toReal = r ^ 2 := by
        rw [show B = ball (0 : ℂ) r from rfl, Complex.volume_ball,
          ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
        change Real.pi⁻¹ * (r ^ 2 * Real.pi) = r ^ 2
        rw [mul_comm (r ^ 2), ← mul_assoc, inv_mul_cancel₀ Real.pi_pos.ne', one_mul]
      rw [hV] at h
      refine (mul_le_mul_right h (ENNReal.ofReal A)).trans_eq ?_
      rw [← ENNReal.ofReal_mul hA]
      congr 1
      unfold A palmWindowMoment
      rw [Real.exp_add, mul_assoc]

private theorem lp_sq_eq_lintegral {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {g : X → F} (hg : MemLp g 2 μ) :
    ‖hg.toLp g‖ ^ 2 = (∫⁻ x, ‖g x‖ₑ ^ (2 : ℕ) ∂μ).toReal := by
  rw [← ENNReal.toReal_ofReal (norm_nonneg (hg.toLp g)), ofReal_norm, ← ENNReal.toReal_pow,
    ← Ginibre.Static.lintegral_enorm_sq_Lp]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

private theorem lp_sq_le_of_lintegral {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {g : X → F} (hg : MemLp g 2 μ) {M : ℝ} (hM : 0 ≤ M)
    (h : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal M) : ‖hg.toLp g‖ ^ 2 ≤ M := by
  rw [lp_sq_eq_lintegral hg, ← ENNReal.toReal_ofReal hM]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private theorem norm_statistic_le {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    {R C : ℝ} (hC : 0 ≤ C) (hval : ∀ x, ‖f x‖ ≤ C)
    (hs : ∀ x, (∃ j, x j ∉ ball 0 R) → f x = 0) (η : Conf) :
    ‖compactFactorialStatistic f η‖ ≤ C * (η.toMeasure (ball 0 R)).toReal ^ k := by
  have h := factorial_enorm_bound measurableSet_ball isBounded_ball hs hval η
  have hfin : ENNReal.ofReal C * η.toMeasure (ball 0 R) ^ k < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.pow_lt_top (η.lt_top_of_bounded isBounded_ball))
  have hsum := tsum_enorm_ne_top_iff_summable_norm.mp (h.trans_lt hfin).ne
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  have he := ENNReal.toReal_mono hfin.ne h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ENNReal.toReal_pow] at he
  simp only [← ofReal_norm] at he
  rwa [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => norm_nonneg _)] at he

private theorem ae_palm_atom :
    ∀ᵐ p ∂GinInst.νs, 1 ≤ p.1.toMeasure {p.2} := by
  apply (Measure.ae_compProd_iff (measurable_swap Ginibre.ConfSpace.Campbell.measurableSet_atomSet)).2
  exact ae_of_all _ fun ξ => by
    have hs : ∀ᵐ z ∂ξ.toMeasure, 0 < ξ.toMeasure {z} :=
      ae_iff.2 (Ginibre.ConfSpace.Campbell.measure_compl_atoms ξ)
    filter_upwards [hs] with z hz
    obtain ⟨m, hm⟩ := ξ.count_nat {z} (measurableSet_singleton z) Bornology.isBounded_singleton
    change 1 ≤ ξ.toMeasure {z}
    rw [hm] at hz ⊢
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hz : 0 < m)

set_option maxHeartbeats 900000 in
/-- The two physical derivatives of a compact ordered kernel admit an
explicit form-norm bound in terms of its uniform differential bound and window. -/
theorem norm_compactFactorialVector_sq_le_window {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {R C t : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C) (ht : 0 < t)
    (hs : ∀ x, (∃ j, x j ∉ ball 0 R) → f x = 0)
    (hval : ∀ x, ‖f x‖ ≤ C) (hd : ∀ x, ‖fderiv ℝ f x‖ ≤ C) :
    ‖compactFactorialVector hf hc‖ ^ 2 ≤
      2 * C ^ 2 * palmWindowMoment (2 * (k + 1)) t (R + 1) := by
  let g := compactFactorialStatistic f
  let B := ball (0 : ℂ) (R+1)
  let N (η : Conf) := (η.toMeasure B).toReal
  let m := 2 * (k+1)
  let M := palmWindowMoment m t (R+1)
  have hM : 0 ≤ M := by unfold M palmWindowMoment; positivity
  have hm := lintegral_palm_window_moment m ht (by linarith : 0 ≤ R+1)
  have hmeas : Measurable (fun η : Conf => ENNReal.ofReal ((1 + N η) ^ m)) :=
    (((Ginibre.ConfSpace.measurable_count measurableSet_ball).ennreal_toReal.const_add 1).pow_const m).ennreal_ofReal
  let hb := compactFactorialMembership k f hf hc
  let hL2 : IsL2 palmLaw GinInst.νs (GinInst.kin.trialOf g) := ⟨hb.1.2.1, hb.2, hb.1.2.2⟩
  have hl : IsLocal R g := fun _ _ he => compactFactorial_eq_of_restrict hs he
  obtain ⟨hD, hG⟩ := sector_derivative_bounds_of_chart_bound hb.1.1 hl
    (fun _ x => norm_fderiv_compactFactorial_chart_le (hf.differentiable (by simp)) hd x)
  have hnorm_lift {p : ℕ} (hp : 2*p ≤ m) (η : Conf) {v : ℝ} (hv0 : 0 ≤ v)
      (hv : v ≤ C * N η ^ p) :
      ENNReal.ofReal (v ^ 2) ≤ ENNReal.ofReal (C ^ 2) * ENNReal.ofReal ((1 + N η) ^ m) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg C)]
    apply ENNReal.ofReal_le_ofReal
    have hN : 0 ≤ N η := ENNReal.toReal_nonneg
    calc
      v ^ 2 ≤ (C * N η ^ p) ^ 2 := pow_le_pow_left₀ hv0 hv 2
      _ = C ^ 2 * N η ^ (2*p) := by rw [mul_pow, ← pow_mul, mul_comm 2 p]
      _ ≤ C ^ 2 * (1+N η) ^ m := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
        exact (pow_le_pow_left₀ hN (by linarith : N η ≤ 1+N η) (2*p)).trans
          (pow_le_pow_right₀ (by linarith : 1 ≤ 1+N η) hp)
  have hV : ‖hL2.1.toLp g‖ ^ 2 ≤ C^2 * M := by
    apply lp_sq_le_of_lintegral _ (by positivity)
    have hpoint (η : Conf) : ‖g η‖ ≤ C * N η ^ k := by
      exact (norm_statistic_le hC hval hs η).trans (by
        gcongr
        exact ENNReal.toReal_mono (η.lt_top_of_bounded isBounded_ball).ne (measure_mono (ball_subset_ball (by linarith))))
    calc
      _ ≤ ∫⁻ η, ENNReal.ofReal (C^2) * ENNReal.ofReal ((1+N η)^m) ∂palmLaw := by
        apply lintegral_mono
        intro η
        dsimp only
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact hnorm_lift (by dsimp [m]; omega) η (norm_nonneg _) (hpoint η)
      _ ≤ _ := by
        rw [lintegral_const_mul _ hmeas, ENNReal.ofReal_mul (sq_nonneg C)]
        exact mul_le_mul_right hm _
  have hCommon : ‖hL2.2.1.toLp (GinInst.kin.D g)‖ ^ 2 ≤ C^2 * M := by
    apply lp_sq_le_of_lintegral _ (by positivity)
    calc
      _ ≤ ∫⁻ η, ENNReal.ofReal (C^2) * ENNReal.ofReal ((1+N η)^m) ∂palmLaw := by
        apply lintegral_mono
        intro η
        dsimp only
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact hnorm_lift le_rfl η (norm_nonneg _) (hD η)
      _ ≤ _ := by
        rw [lintegral_const_mul _ hmeas, ENNReal.ofReal_mul (sq_nonneg C)]
        exact mul_le_mul_right hm _
  have hOcc : ‖hL2.2.2.toLp (GinInst.kin.grad g)‖ ^ 2 ≤ C^2 * M := by
    apply lp_sq_le_of_lintegral _ (by positivity)
    let F (p : Conf × ℂ) := B.indicator (fun _ => ENNReal.ofReal ((C * N p.1 ^ k)^2)) p.2
    have hF : Measurable F := by
      have hh : F = (univ ×ˢ B).indicator
          (fun p : Conf × ℂ => ENNReal.ofReal ((C * N p.1 ^ k)^2)) := by
        funext p
        by_cases hp : p.2 ∈ B <;> simp [F, hp]
      rw [hh]
      exact ((((measurable_const.mul (by
        exact ((Ginibre.ConfSpace.measurable_count measurableSet_ball).ennreal_toReal.comp
          measurable_fst).pow_const k)).pow_const 2).ennreal_ofReal)).indicator
            (MeasurableSet.univ.prod measurableSet_ball)
    calc
      _ ≤ ∫⁻ p, F p ∂GinInst.νs := by
        apply lintegral_mono_ae
        filter_upwards [ae_palm_atom] with p hp
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        by_cases hz : p.2 ∈ B
        · rw [show F p = ENNReal.ofReal ((C * N p.1 ^ k)^2) by simp [F, hz]]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
            (by simpa [B, N, hz] using hG p.1 p.2 hp) 2)
        · have hzero : ‖GinInst.kin.grad g p‖ = 0 := le_antisymm
            (by simpa [B, hz] using hG p.1 p.2 hp) (norm_nonneg _)
          simp [hzero]
      _ ≤ ∫⁻ η, ENNReal.ofReal (C^2) * ENNReal.ofReal ((1+N η)^m) ∂palmLaw := by
        change (∫⁻ p, F p ∂UnmarkedCore.particleMeasure palmLaw) ≤ _
        rw [UnmarkedCore.particleMeasure, Measure.lintegral_compProd hF]
        apply lintegral_mono
        intro η
        change (∫⁻ z, B.indicator (fun _ => ENNReal.ofReal ((C * N η ^ k)^2)) z
          ∂Ginibre.ConfSpace.Campbell.confKernel η) ≤ _
        have hN : 0 ≤ N η := ENNReal.toReal_nonneg
        have hN' : η.toMeasure B = ENNReal.ofReal (N η) :=
          (ENNReal.ofReal_toReal (η.lt_top_of_bounded (show Bornology.IsBounded B from isBounded_ball)).ne).symm
        rw [lintegral_indicator_const (show MeasurableSet B from measurableSet_ball),
          Ginibre.ConfSpace.Campbell.confKernel_apply, hN', ← ENNReal.ofReal_mul (sq_nonneg _)]
        change _ ≤ ENNReal.ofReal (C^2) * ENNReal.ofReal ((1+N η)^m)
        rw [← ENNReal.ofReal_mul (sq_nonneg C)]
        apply ENNReal.ofReal_le_ofReal
        have he : (C * N η ^ k)^2 * N η = C^2 * N η ^ (2*k+1) := by
          rw [mul_pow, ← pow_mul, mul_comm k 2, pow_succ (N η) (2*k), mul_assoc]
        rw [he]
        exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ hN (by linarith : N η ≤ 1+N η) _).trans
            (pow_le_pow_right₀ (by linarith : 1 ≤ 1+N η) (by dsimp [m]; omega))) (sq_nonneg C)
      _ ≤ _ := by
        rw [lintegral_const_mul _ hmeas, ENNReal.ofReal_mul (sq_nonneg C)]
        exact mul_le_mul_right hm _
  let u := compactFactorialVector hf hc
  have hSlots : RelativeForm.tripleCLM u = (GinInst.kin.trialOf g).toH3 hL2 :=
    triple_sectorVector hb.1.1 hL2
  have huV : relativeForm.incl u = hL2.1.toLp g := congrArg Prod.fst hSlots
  have huD : commonDer u = hL2.2.1.toLp (GinInst.kin.D g) := congrArg (fun p => p.2.1) hSlots
  have huZ : occDer u = hL2.2.2.toLp (GinInst.kin.grad g) := congrArg (fun p => p.2.2) hSlots
  change ‖u‖ ^ 2 ≤ 2 * C ^ 2 * M
  rw [graph_norm_sq, huV, huD, huZ]
  linarith only [hV, hCommon, hOcc]

private def legRate (a : Leg) : ℝ := (a.num : ℝ) / a.den

private def tupleGaussianExponent (l : List Leg) (x : Fin l.length → ℂ) : ℝ :=
  ∑ j, legRate (l.get j) * ‖x j‖ ^ 2

private def tupleGaussianPolynomial (l : List Leg) (x : Fin l.length → ℂ) : ℝ :=
  (∏ j, x j ^ (l.get j).p * (star (x j)) ^ (l.get j).q).re

/-- The real tuple kernel of the literal ordered Gaussian trial. -/
def gaussianTupleKernel (l : List Leg) (x : Fin l.length → ℂ) : ℝ :=
  Real.exp (-tupleGaussianExponent l x) * tupleGaussianPolynomial l x

private theorem temperate_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℂ)
    (hf : ∀ i ∈ s, Function.HasTemperateGrowth (f i)) :
    Function.HasTemperateGrowth (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      exact Function.HasTemperateGrowth.const (E := E) (1 : ℂ)
  | insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact (hf i (Finset.mem_insert_self _ _)).fun_mul
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private theorem temperate_gaussian_polynomial (l : List Leg) :
    Function.HasTemperateGrowth (tupleGaussianPolynomial l) := by
  have h (j : Fin l.length) :
      Function.HasTemperateGrowth (fun x : Fin l.length → ℂ =>
        x j ^ (l.get j).p * (star (x j)) ^ (l.get j).q) := by
    have hj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l.length => ℂ) j).hasTemperateGrowth
    have hj' : Function.HasTemperateGrowth (fun x : Fin l.length → ℂ => star (x j)) :=
      Complex.conjLIE.toContinuousLinearEquiv.hasTemperateGrowth.comp hj
    exact (hj.pow _).fun_mul (hj'.pow _)
  exact Complex.reCLM.hasTemperateGrowth.comp (temperate_prod Finset.univ _ (fun j _ => h j))

private theorem temperate_gaussian_exponent (l : List Leg) :
    Function.HasTemperateGrowth (tupleGaussianExponent l) := by
  unfold tupleGaussianExponent
  apply Function.HasTemperateGrowth.sum
  intro j _
  have hj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l.length => ℂ) j).hasTemperateGrowth
  have hsq : Function.HasTemperateGrowth (fun z : ℂ => ‖z‖ ^ 2) :=
    hasTemperateGrowth_norm_sq ℂ
  have hcomp : Function.HasTemperateGrowth (fun x : Fin l.length → ℂ => ‖x j‖ ^ 2) :=
    hsq.comp hj
  exact (Function.HasTemperateGrowth.const (legRate (l.get j))).fun_mul hcomp

theorem contDiff_gaussianTupleKernel (l : List Leg) : ContDiff ℝ ∞ (gaussianTupleKernel l) :=
  (temperate_gaussian_exponent l).1.neg.exp.mul (temperate_gaussian_polynomial l).1

/-- Evaluation of the tuple kernel recovers the real part of the trial term. -/
theorem gaussianTupleKernel_tuple (l : List Leg) (η : Conf) (i : Fin l.length ↪ Occ η) :
    gaussianTupleKernel l (tuple η i) = (trialTerm l η i).re := by
  classical
  unfold gaussianTupleKernel tupleGaussianExponent tupleGaussianPolynomial trialTerm
  simp only [tuple, legRate, neg_mul]
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  let a (j : Fin l.length) := (i j).1 ^ (l.get j).p * star (i j).1 ^ (l.get j).q
  let e (j : Fin l.length) := Real.exp (-(↑(l.get j).num / ↑(l.get j).den * ‖(i j).1‖ ^ 2))
  change (∏ j, e j) * (∏ j, a j).re = (∏ j, a j * (e j : ℂ)).re
  calc
    _ = ((∏ j, a j) * (↑(∏ j, e j) : ℂ)).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    _ = _ := by
      rw [Complex.ofReal_prod]
      exact congrArg Complex.re
        (Finset.prod_mul_distrib (s := Finset.univ) (f := a) (g := fun j => (e j : ℂ))).symm

private theorem pos_common_gaussian_rate {l : List Leg} (hl : validTrial l) :
    ∃ b : ℝ, 0 < b ∧ ∀ x, b * ‖x‖^2 ≤ tupleGaussianExponent l x := by
  classical
  have hp (j : Fin l.length) : 0 < legRate (l.get j) := by
    rcases hl.2.1 _ (List.get_mem l j) with ⟨hn, hd, _⟩
    unfold legRate
    positivity
  have hsmall (s : Finset (Fin l.length)) : ∃ b : ℝ, 0 < b ∧ ∀ j ∈ s, b ≤ legRate (l.get j) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | insert i s hi ih =>
        obtain ⟨b, hb, h⟩ := ih
        refine ⟨min b (legRate (l.get i)), lt_min hb (hp i), ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h j hj)
  obtain ⟨b, hb, he⟩ := hsmall Finset.univ
  refine ⟨b, hb, fun x => ?_⟩
  have hq : 0 ≤ tupleGaussianExponent l x := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hp j).le (sq_nonneg _)
  have hn : ‖x‖ ≤ Real.sqrt (tupleGaussianExponent l x / b) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro j
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
    apply (le_div_iff₀ hb).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (he j (Finset.mem_univ _)) (sq_nonneg _)).trans
      (show _ ≤ ∑ i, legRate (l.get i) * ‖x i‖^2 from
        Finset.single_le_sum (f := fun i => legRate (l.get i) * ‖x i‖^2)
          (fun i _ => mul_nonneg (hp i).le (sq_nonneg _)) (Finset.mem_univ j))
  have h := (le_div_iff₀ hb).mp
    ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt (div_nonneg hq hb.le)))
  simpa only [mul_comm] using h

private theorem pow_weighted_gaussian_bounded {b : ℝ} (hb : 0 < b) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → (1+r)^d * Real.exp (-b*r^2) ≤ C := by
  let C : ℝ := 2^d * (1 + (d.factorial : ℝ) * b⁻¹^d)
  refine ⟨C, by positivity, fun r hr => ?_⟩
  have hpow : (1+r)^d ≤ 2^d * (1+r^(2*d)) := by
    by_cases h : r ≤ 1
    · exact (pow_le_pow_left₀ (by linarith) (by linarith : 1+r ≤ 2) d).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg hr _)))
    · have h1 : 1 ≤ r := (lt_of_not_ge h).le
      calc
        _ ≤ (2*r)^d := pow_le_pow_left₀ (by linarith) (by linarith) d
        _ ≤ _ := by
          rw [mul_pow]
          gcongr
          exact (pow_le_pow_right₀ h1 (by omega : d ≤ 2*d)).trans (le_add_of_nonneg_left zero_le_one)
  have htail : r^(2*d) * Real.exp (-b*r^2) ≤ (d.factorial : ℝ) * b⁻¹^d := by
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < d.factorial)).1
      (Real.pow_div_factorial_le_exp (b*r^2) (by positivity) d)
    have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ b⁻¹^d * Real.exp (-b*r^2))
    rw [mul_pow, ← pow_mul] at h'
    calc
      _ = (b^d * b⁻¹^d) * (r^(2*d)*Real.exp (-b*r^2)) := by
        rw [← mul_pow, mul_inv_cancel₀ hb.ne', one_pow, one_mul]
      _ = (b^d * r^(2*d)) * (b⁻¹^d * Real.exp (-b*r^2)) := by ring
      _ ≤ _ := h'
      _ = (d.factorial * b⁻¹^d) * (Real.exp (b*r^2) * Real.exp (-b*r^2)) := by ring
      _ = _ := by rw [← Real.exp_add]; simp
  calc
    _ ≤ (2^d * (1+r^(2*d))) * Real.exp (-b*r^2) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = 2^d * (Real.exp (-b*r^2) + r^(2*d) * Real.exp (-b*r^2)) := by ring
    _ ≤ C := mul_le_mul_of_nonneg_left
      (add_le_add (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hb.le (sq_nonneg r)])) htail) (by positivity)

set_option maxHeartbeats 800000 in
/-- A positive Gaussian rate controls both the tuple values and their first derivatives. -/
theorem gaussianTupleKernel_decay {l : List Leg} (hl : validTrial l) :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ x,
      ‖gaussianTupleKernel l x‖ + ‖fderiv ℝ (gaussianTupleKernel l) x‖ ≤
        C * Real.exp (-d * ‖x‖ ^ 2) := by
  let A := tupleGaussianPolynomial l
  let Q := tupleGaussianExponent l
  obtain ⟨b, hb, hQ⟩ := pos_common_gaussian_rate hl
  obtain ⟨p, U, hU, hA⟩ := (temperate_gaussian_polynomial l).norm_iteratedFDeriv_le_uniform 1
  obtain ⟨q, V, hV, hQ'⟩ := (temperate_gaussian_exponent l).norm_iteratedFDeriv_le_uniform 1
  obtain ⟨W, hW, hW'⟩ := pow_weighted_gaussian_bounded (by positivity : 0 < b/2) (p+q)
  refine ⟨b/2, (2*U+U*V)*W, by positivity, by positivity, fun x => ?_⟩
  let z := 1 + ‖x‖
  have hz : 1 ≤ z := by dsimp [z]; linarith [norm_nonneg x]
  have ha : ‖A x‖ ≤ U*z^p := by simpa only [norm_iteratedFDeriv_zero] using hA 0 zero_le_one x
  have ha' : ‖fderiv ℝ A x‖ ≤ U*z^p := by simpa only [norm_iteratedFDeriv_one] using hA 1 le_rfl x
  have hq' : ‖fderiv ℝ Q x‖ ≤ V*z^q := by simpa only [norm_iteratedFDeriv_one] using hQ' 1 le_rfl x
  have hdf := ((((temperate_gaussian_exponent l).1.differentiable (by simp) x).hasFDerivAt.neg).exp).mul
    ((temperate_gaussian_polynomial l).1.differentiable (by simp) x).hasFDerivAt
  have hd : HasFDerivAt (gaussianTupleKernel l) _ x := hdf
  have hd' : ‖fderiv ℝ (gaussianTupleKernel l) x‖ ≤ Real.exp (-Q x) *
       (‖fderiv ℝ A x‖ + ‖A x‖ * ‖fderiv ℝ Q x‖) := by
    rw [hd.fderiv]
    refine (norm_add_le _ _).trans_eq ?_
    simp only [A, Q, Pi.neg_apply, norm_smul, norm_neg, Real.norm_of_nonneg (Real.exp_nonneg _)]
    ring
  have hExp : Real.exp (-Q x) ≤ Real.exp (-(b/2)*‖x‖^2) * Real.exp (-(b/2)*‖x‖^2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hQ x])
  calc
    _ ≤ Real.exp (-Q x) * (‖A x‖ + ‖fderiv ℝ A x‖ + ‖A x‖ * ‖fderiv ℝ Q x‖) := by
      have hv : ‖gaussianTupleKernel l x‖ = Real.exp (-Q x) * ‖A x‖ := by
        rw [gaussianTupleKernel, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      rw [hv]
      nlinarith only [hd']
    _ ≤ Real.exp (-Q x) * ((2*U+U*V)*z^(p+q)) := by
      have hpq : z^p ≤ z^(p+q) := pow_le_pow_right₀ hz (by omega)
      have hprod := mul_le_mul ha hq' (norm_nonneg _) (by positivity : 0 ≤ U*z^p)
      rw [show U*z^p*(V*z^q) = U*V*z^(p+q) by rw [pow_add]; ring] at hprod
      gcongr
      nlinarith only [ha, ha', hprod, mul_le_mul_of_nonneg_left hpq hU]
    _ ≤ _ := by
      calc
        _ ≤ (Real.exp (-(b/2)*‖x‖^2) * Real.exp (-(b/2)*‖x‖^2)) *
            ((2*U+U*V)*z^(p+q)) := mul_le_mul_of_nonneg_right hExp (by positivity)
        _ = ((2*U+U*V) * (z^(p+q) * Real.exp (-(b/2)*‖x‖^2))) *
            Real.exp (-(b/2)*‖x‖^2) := by ring
        _ ≤ _ := by gcongr; exact hW' _ (norm_nonneg _)

private theorem exists_tuple_bump (k : ℕ) :
    ∃ b : (Fin k → ℂ) → ℝ, ContDiff ℝ ∞ b ∧
      (∀ x, b x ∈ Icc 0 1) ∧ (∀ x, ‖x‖ ≤ 1 → b x = 1) ∧
      (∀ x, 2 ≤ ‖x‖ → b x = 0) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖fderiv ℝ b x‖ ≤ B := by
  let X := Fin k → ℂ
  obtain ⟨b, hb, hI, hs, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (isOpen_ball (x := (0 : X)) (ε := 2)) (isClosed_closedBall (x := (0 : X)) (ε := 1))
    (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
  have h0 (x : X) (hx : 2 ≤ ‖x‖) : b x = 0 := by
    apply notMem_support.mp
    rw [hs, mem_ball_zero_iff]
    exact not_lt_of_ge hx
  have hc : HasCompactSupport b := HasCompactSupport.intro (isCompact_closedBall (0 : X) 2)
    (fun x hx => h0 x (le_of_not_ge (by simpa only [mem_closedBall_zero_iff] using hx)))
  obtain ⟨M, hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hb.continuous_fderiv (by simp))
  exact ⟨b, hb, fun x => hI (mem_range_self x), fun x hx => (h1 x).1 (mem_closedBall_zero_iff.mpr hx),
    h0, M, (norm_nonneg _).trans (hM 0), hM⟩

private def spatialCut {k : ℕ} (b : (Fin k → ℂ) → ℝ) (n : ℕ) (x : Fin k → ℂ) : ℝ :=
  b (((n : ℝ) + 1)⁻¹ • x)

private theorem contDiff_spatialCut {k : ℕ} {b : (Fin k → ℂ) → ℝ}
    (hb : ContDiff ℝ ∞ b) (n : ℕ) : ContDiff ℝ ∞ (spatialCut b n) :=
  hb.comp (contDiff_id.const_smul _)

private theorem spatialCut_eq_one {k : ℕ} {b : (Fin k → ℂ) → ℝ}
    (h : ∀ x, ‖x‖ ≤ 1 → b x = 1) {n : ℕ} {x : Fin k → ℂ}
    (hx : ‖x‖ ≤ (n : ℝ) + 1) : spatialCut b n x = 1 := by
  apply h
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul]
  exact (div_le_iff₀ (by positivity)).2 (by simpa using hx)

private theorem spatialCut_eq_zero {k : ℕ} {b : (Fin k → ℂ) → ℝ}
    (h : ∀ x, 2 ≤ ‖x‖ → b x = 0) {n : ℕ} {x : Fin k → ℂ}
    (hx : 2 * ((n : ℝ) + 1) ≤ ‖x‖) : spatialCut b n x = 0 := by
  apply h
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul]
  exact (le_div_iff₀ (by positivity)).2 hx

private theorem norm_fderiv_spatialCut_le {k : ℕ} {b : (Fin k → ℂ) → ℝ}
    (hb : ContDiff ℝ ∞ b) {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ x, ‖fderiv ℝ b x‖ ≤ B) (n : ℕ) (x : Fin k → ℂ) :
    ‖fderiv ℝ (spatialCut b n) x‖ ≤ B := by
  let L : (Fin k → ℂ) →L[ℝ] (Fin k → ℂ) := ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ _
  have h := (hb.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt
  have he : fderiv ℝ (spatialCut b n) x = (fderiv ℝ b (L x)).comp L := h.fderiv
  rw [he]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hL : ‖L‖ ≤ 1 := by
    rw [show L = ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ _ from rfl, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (by positivity)).trans
      (by rw [mul_one, inv_le_one₀ (by positivity)]; exact le_add_of_nonneg_left (Nat.cast_nonneg n))
  simpa only [mul_one] using mul_le_mul (hd (L x)) hL (norm_nonneg _) hB

private theorem compactFactorialVector_value_ae {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∀ᵐ η ∂palmLaw, relativeForm.incl (compactFactorialVector hf hc) η =
      compactFactorialStatistic f η := by
  let h := compactFactorialMembership k f hf hc
  exact value_sectorVector_ae h.1.1 ⟨h.1.2.1, h.2, h.1.2.2⟩

private theorem compactFactorialVector_sub {k : ℕ} {f g : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfC : HasCompactSupport f) (hgC : HasCompactSupport g) :
    compactFactorialVector hf hfC - compactFactorialVector hg hgC =
      compactFactorialVector (hf.sub hg) (hfC.sub hgC) := by
  apply RelativeForm.incl_injective
  change relativeForm.incl _ = relativeForm.incl _
  rw [map_sub]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (relativeForm.incl (compactFactorialVector hf hfC))
      (relativeForm.incl (compactFactorialVector hg hgC)),
    compactFactorialVector_value_ae hf hfC, compactFactorialVector_value_ae hg hgC,
    compactFactorialVector_value_ae (hf.sub hg) (hfC.sub hgC)] with η h hfη hgη hsub
  rw [h]
  change relativeForm.incl (compactFactorialVector hf hfC) η -
    relativeForm.incl (compactFactorialVector hg hgC) η = _
  rw [hfη, hgη, hsub]
  have hs {g : (Fin k → ℂ) → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
      Summable (fun i : Fin k ↪ Occ η => g (tuple η i)) := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball (0 : Fin k → ℂ)
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hg
    have hzero (x : Fin k → ℂ) (hx : ∃ j, x j ∉ ball 0 R) : g x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      obtain ⟨j, hj⟩ := hx
      exact hj (mem_ball_zero_iff.mpr
        ((norm_le_pi_norm x j).trans_lt (mem_ball_zero_iff.mp (hR hm))))
    exact ((tsum_enorm_ne_top_iff_summable_norm.mp
      ((factorial_enorm_bound measurableSet_ball isBounded_ball hzero hC η).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.pow_lt_top (η.lt_top_of_bounded isBounded_ball)))).ne)).of_norm
  exact ((hs hf.continuous hfC).tsum_sub (hs hg.continuous hgC)).symm

private theorem cutoff_shell_decay {k : ℕ} {f b : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b) (hI : ∀ x, b x ∈ Icc 0 1)
    (h1 : ∀ x, ‖x‖ ≤ 1 → b x = 1)
    {B C d : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 < d)
    (hb' : ∀ x, ‖fderiv ℝ b x‖ ≤ B)
    (hf' : ∀ x, ‖f x‖ + ‖fderiv ℝ f x‖ ≤ C * Real.exp (-d * ‖x‖ ^ 2))
    (n : ℕ) (x : Fin k → ℂ) :
    let g := (fun y => spatialCut b (n+1) y * f y) - (fun y => spatialCut b n y * f y)
    let M := (2+2*B)*C * Real.exp (-d * ((n : ℝ)+1)^2)
    ‖g x‖ ≤ M ∧ ‖fderiv ℝ g x‖ ≤ M := by
  let a := spatialCut b (n+1) - spatialCut b n
  let g := (fun y => spatialCut b (n+1) y * f y) - (fun y => spatialCut b n y * f y)
  have hg : g = fun y => a y * f y := by funext y; simp only [g, a, Pi.sub_apply]; ring
  change ‖g x‖ ≤ _ ∧ ‖fderiv ℝ g x‖ ≤ _
  by_cases hx : ‖x‖ < (n : ℝ) + 1
  · have hz : g =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      change ‖y‖ < (n : ℝ) + 1 at hy
      have hy' : ‖y‖ ≤ ((n+1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      simp [g, spatialCut_eq_one h1 hy.le, spatialCut_eq_one h1 hy']
    have hxd := hz.fderiv_eq (𝕜 := ℝ)
    have hxe := hz.eq_of_nhds
    have hc0 : fderiv ℝ (fun _ : Fin k → ℂ => (0 : ℝ)) x = 0 := fderiv_const_apply 0
    simp only [hxd, hc0, hxe, norm_zero]
    constructor <;> positivity
  · have hbabs (m : ℕ) : ‖spatialCut b m x‖ ≤ 1 :=
      Real.norm_of_nonneg (hI _).1 ▸ (hI _).2
    have habs : ‖a x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hbabs n, hbabs (n+1)])
    have hda := ((contDiff_spatialCut hb (n+1)).differentiable (by simp) x).hasFDerivAt.sub
      ((contDiff_spatialCut hb n).differentiable (by simp) x).hasFDerivAt
    have ha' : ‖fderiv ℝ a x‖ ≤ 2*B := by
      rw [hda.fderiv]
      exact (norm_sub_le _ _).trans (by
        linarith [norm_fderiv_spatialCut_le hb hB hb' n x,
          norm_fderiv_spatialCut_le hb hB hb' (n+1) x])
    have hsmall : ‖f x‖ + ‖fderiv ℝ f x‖ ≤ C * Real.exp (-d * ((n : ℝ)+1)^2) := by
      refine (hf' x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)
      exact mul_le_mul_of_nonpos_left
        (pow_le_pow_left₀ (by positivity) (le_of_not_gt hx) 2) (neg_nonpos.mpr hd.le)
    have hf0 := (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ f x))).trans hsmall
    have hf1 := (le_add_of_nonneg_left (norm_nonneg (f x))).trans hsmall
    rw [hg]
    refine ⟨?_, ?_⟩
    · rw [norm_mul]
      refine (mul_le_mul habs hf0 (norm_nonneg _) (by norm_num)).trans ?_
      nlinarith [mul_nonneg hB (show 0 ≤ C * Real.exp (-d * ((n : ℝ)+1)^2) by positivity)]
    · have haDer : HasFDerivAt a (fderiv ℝ a x) x := by
        rw [hda.fderiv]
        exact hda
      have hm := (haDer.mul (hf.differentiable (by simp) x).hasFDerivAt).fderiv
      change ‖fderiv ℝ (a * f) x‖ ≤ _
      rw [hm]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul]
      have b1 := mul_le_mul habs hf1 (norm_nonneg _) (show (0 : ℝ) ≤ 2 by norm_num)
      have b2 := mul_le_mul hf0 ha' (norm_nonneg _) (show 0 ≤ C * Real.exp (-d * ((n : ℝ)+1)^2) by positivity)
      linarith only [b1, b2]

private theorem cutoff_norm_sq_decay {d H : ℝ} (hd : 0 < d) (k : ℕ) :
    ∃ t : ℝ, 0 < t ∧ ∀ n : ℕ,
      2 * (H * Real.exp (-d * ((n : ℝ)+1)^2))^2 *
        palmWindowMoment (2*(k+1)) t (2*((n : ℝ)+2)+1) ≤
      (2*H^2 * ((2*(k+1)).factorial : ℝ) * t⁻¹ ^ (2*(k+1)) * Real.exp t) *
        Real.exp (-d * ((n : ℝ)+1)^2) := by
  let t := Real.log (1 + d/25)
  have ht : 0 < t := Real.log_pos (by linarith)
  refine ⟨t, ht, fun n => ?_⟩
  have hexp : Real.exp t - 1 = d/25 := by
    change Real.exp (Real.log (1 + d/25)) - 1 = d/25
    rw [Real.exp_log (by positivity)]
    ring
  have hr : (2*((n : ℝ)+2)+1)^2 ≤ (5*((n : ℝ)+1))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]) 2
  have hgrowth : (2*((n : ℝ)+2)+1)^2 * (Real.exp t - 1) ≤ d * ((n : ℝ)+1)^2 := by
    rw [hexp]
    nlinarith only [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ d/25)]
  let p := 2*(k+1)
  let K := 2*H^2 * (p.factorial : ℝ) * t⁻¹ ^ p * Real.exp t
  calc
    _ = K * Real.exp (-d*((n : ℝ)+1)^2 + -d*((n : ℝ)+1)^2 +
          (2*((n : ℝ)+2)+1)^2*(Real.exp t-1)) := by
      unfold palmWindowMoment K p
      simp only [Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hgrowth]))
      (by unfold K; positivity)

set_option maxHeartbeats 1200000 in
/-- A smooth tuple kernel with Gaussian decay of its value and first derivative has
an ordinary relative form-domain realization whenever its ordered sum is summable. -/
theorem exists_relativeVector_of_gaussian_decay {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C)
    (hf' : ∀ x, ‖f x‖ + ‖fderiv ℝ f x‖ ≤ C * Real.exp (-d * ‖x‖ ^ 2))
    (hsum : ∀ᵐ η ∂palmLaw, Summable (fun i : Fin k ↪ Occ η => ‖f (tuple η i)‖)) :
    ∃ u : RelDom, ∀ᵐ η ∂palmLaw,
      relativeForm.incl u η = ∑' i : Fin k ↪ Occ η, f (tuple η i) := by
  obtain ⟨b, hb, hI, h1, h0, B, hB, hb'⟩ := exists_tuple_bump k
  let fn (n : ℕ) (x : Fin k → ℂ) := spatialCut b n x * f x
  have hfn (n : ℕ) : ContDiff ℝ ∞ (fn n) := (contDiff_spatialCut hb n).mul hf
  have hzero (n : ℕ) (x : Fin k → ℂ) (hx : 2*((n : ℝ)+1) ≤ ‖x‖) : fn n x = 0 := by
    simp [fn, spatialCut_eq_zero h0 hx]
  have hc (n : ℕ) : HasCompactSupport (fn n) :=
    HasCompactSupport.intro (isCompact_closedBall 0 (2*((n : ℝ)+1)))
      (fun x hx => hzero n x (le_of_not_ge (by simpa only [mem_closedBall_zero_iff] using hx)))
  let u (n : ℕ) := compactFactorialVector (hfn n) (hc n)
  let H := (2+2*B)*C
  have hH : 0 ≤ H := by unfold H; positivity
  obtain ⟨t, ht, hm⟩ := cutoff_norm_sq_decay (H := H) hd k
  let p := 2*(k+1)
  let K := 2*H^2 * (p.factorial : ℝ) * t⁻¹ ^ p * Real.exp t
  have hK : 0 ≤ K := by unfold K; positivity
  have hnorm (n : ℕ) : ‖u (n+1) - u n‖^2 ≤ K * Real.exp (-d * ((n : ℝ)+1)^2) := by
    rw [show u (n+1) - u n =
      compactFactorialVector ((hfn (n+1)).sub (hfn n)) ((hc (n+1)).sub (hc n)) from
        compactFactorialVector_sub _ _ _ _]
    let R := 2*((n : ℝ)+2)
    have hs (x : Fin k → ℂ) (hx : ∃ j, x j ∉ ball 0 R) : fn (n+1) x - fn n x = 0 := by
      obtain ⟨j, hj⟩ := hx
      have hxR : R ≤ ‖x‖ :=
        (le_of_not_gt (fun h : ‖x j‖ < R => hj (mem_ball_zero_iff.mpr h))).trans
          (norm_le_pi_norm x j)
      have hxS : 2 * (((n + 1 : ℕ) : ℝ) + 1) ≤ ‖x‖ := by
        dsimp [R] at hxR
        push_cast
        linarith only [hxR]
      have hxN : 2*((n : ℝ)+1) ≤ ‖x‖ := by dsimp [R] at hxR; linarith
      rw [hzero (n+1) x hxS, hzero n x hxN, sub_zero]
    have hbd := norm_compactFactorialVector_sq_le_window ((hfn (n+1)).sub (hfn n))
      ((hc (n+1)).sub (hc n)) (R := R) (C := H * Real.exp (-d * ((n : ℝ)+1)^2)) (t := t)
      (by unfold R; positivity) (by positivity) ht hs
      (fun x => (cutoff_shell_decay hf hb hI h1 hB hC hd hb' hf' n x).1)
      (fun x => (cutoff_shell_decay hf hb hI h1 hB hC hd hb' hf' n x).2)
    exact hbd.trans (hm n)
  have hgeom (n : ℕ) :
      dist (u n) (u (n+1)) ≤ Real.sqrt K * (Real.exp (-(d/2)))^n := by
    rw [dist_comm, dist_eq_norm]
    have hD : Real.exp (-d*((n : ℝ)+1)^2) ≤ (Real.exp (-(d/2)))^(n*2) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [sq_nonneg (n : ℝ), mul_nonneg hd.le (sq_nonneg (n : ℝ)),
        mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) n)]
    have h := (hnorm n).trans (mul_le_mul_of_nonneg_left hD hK)
    rw [pow_mul, ← Real.sq_sqrt hK, ← mul_pow] at h
    exact (sq_le_sq.mp h).trans_eq (abs_of_nonneg (by positivity)) |>.trans_eq' (abs_of_nonneg (norm_nonneg _))
  have hcu : CauchySeq u :=
    cauchySeq_of_le_geometric _ _ (Real.exp_lt_one_iff.mpr (by linarith)) hgeom
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨v, ?_⟩
  have hv' : Tendsto (fun n => relativeForm.incl (u n)) atTop (𝓝 (relativeForm.incl v)) :=
    (relativeForm.incl.continuous.tendsto v).comp hv
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hv').exists_seq_tendsto_ae
  have hrep : ∀ᵐ η ∂palmLaw, ∀ n, relativeForm.incl (u n) η = compactFactorialStatistic (fn n) η :=
    ae_all_iff.mpr (fun n => compactFactorialVector_value_ae (hfn n) (hc n))
  filter_upwards [hlim, hrep, hsum] with η hlim hrep hsum
  have hp : Tendsto (fun n => compactFactorialStatistic (fn n) η) atTop
      (𝓝 (∑' i : Fin k ↪ Occ η, f (tuple η i))) := by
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
  apply tendsto_nhds_unique hlim
  exact (hp.comp hns.tendsto_atTop).congr (fun n => (hrep (ns n)).symm)

/-- Every literal Gaussian factorial trial (4.2) belongs to the ordinary relative
Palm form domain with its absolutely convergent ordered sum as representative. -/
theorem gaussianFactorialMembership : GaussianFactorialMembership := by
  intro l hl
  obtain ⟨d, C, hd, hC, hdec⟩ := gaussianTupleKernel_decay hl
  have hsum := ae_summable_gaussian_trial hl
  have hsum' : ∀ᵐ η ∂palmLaw, Summable (fun i : Fin l.length ↪ Occ η =>
      ‖gaussianTupleKernel l (tuple η i)‖) := by
    filter_upwards [hsum] with η hη
    exact (summable_norm_iff.mpr hη).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => by
      rw [gaussianTupleKernel_tuple]
      exact Complex.abs_re_le_norm _)
  obtain ⟨u, hu⟩ := exists_relativeVector_of_gaussian_decay
    (contDiff_gaussianTupleKernel l) hd hC hdec hsum'
  refine ⟨u, ?_⟩
  filter_upwards [hsum, hu] with η hs hu
  exact ⟨hs, hu.trans (by simp only [gaussianTupleKernel_tuple, Complex.re_tsum hs])⟩

end
end Ginibre.Fluct.Palm
