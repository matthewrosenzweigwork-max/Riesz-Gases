import Ginibre.Fluct.T2FourierRemainder
import Ginibre.Fluct.T2GaussianTails
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Fourier smoothing for the physical counted-Palm displacement. -/

noncomputable section

namespace Ginibre.Fluct.T2

open MeasureTheory ProbabilityTheory Filter Set FourierTransform
open Ginibre.Fluct.T2.Core
open scoped NNReal ENNReal Topology RealInnerProductSpace SchwartzMap

open private diffusion_pos fourierTwo_decay gaussianSchwartz angular_eq_fourier
  normalDensity normalDensity_planar normalDensity_real schwartzComplex comparator coe_comparator
  from Ginibre.Fluct.T2FourierRemainder

section Contract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasureSpace V]

def E2TransferOn (n : ℕ) (κ p : V → ℝ) (m : ℝ → Measure V) (K : ℝ) : Prop :=
  ∃ B T₀ : ℝ, 0 ≤ B ∧ 1 ≤ T₀ ∧ ∀ (T : ℝ), T₀ ≤ T →
    let f := fun x => smoothProb n κ (T^3)⁻¹ (m T) x - approx p K T x
    Integrable f ∧ (∫ x, |f x|) ≤ B / T^2

end Contract

def E2 (L : ModeData) (κ : Mollifiers) : Prop :=
  E2SubGaussian ∧ E2TransferOn 2 κ.planar pD scaledLaw L.K ∧
  ∀ e : ℂ, ‖e‖ = 1 → E2TransferOn 1 κ.real gD (scaledDirLaw e) L.K

section FourierSmoothing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private abbrev dimV := Module.finrank ℝ V

private def cycles (z x : V) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * inner ℝ z x) : ℂ) * Complex.I)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem continuous_cycles : Continuous (fun p : V × V => cycles p.1 p.2) := by
  unfold cycles
  fun_prop

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem norm_cycles (z x : V) : ‖cycles z x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem cycles_sub (z x y : V) : cycles z (x - y) = cycles z x * cycles (-z) y := by
  simp only [cycles, inner_sub_right, inner_neg_left, ← Complex.exp_add, ← add_mul,
    ← Complex.ofReal_add]
  congr 3
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem phase_at_neg (z x : V) :
    cycles (-z) x = Complex.exp ((inner ℝ (-(2*Real.pi) • z) x : ℂ) * Complex.I) := by
  unfold cycles
  rw [real_inner_smul_left, inner_neg_left]
  congr 3
  ring

private theorem fourier_as_angular (f : V → ℂ) (z : V) :
    𝓕 f z = angularTransform f (-(2*Real.pi) • z) := by
  rw [angular_eq_fourier, smul_smul, neg_mul_neg, inv_mul_cancel₀ (by positivity), one_smul]

private theorem scaled_kernel_transform (κ : V → ℝ) {ε : ℝ} (hε : 0 < ε) (z : V) :
    𝓕 (fun x => (smoothKernel (dimV (V := V)) κ ε x : ℂ)) z =
      𝓕 (fun x => (κ x : ℂ)) (ε • z) := by
  rw [fourier_as_angular, fourier_as_angular]
  let f : V → ℂ := fun x =>
    Complex.exp ((inner ℝ (-(2*Real.pi) • (ε • z)) x : ℂ) * Complex.I) * (κ x : ℂ)
  change (∫ x, Complex.exp _ * (smoothKernel _ κ ε x : ℂ)) = ∫ x, f x
  calc
    _ = ∫ x, f (ε⁻¹ • x) / ((ε ^ dimV (V := V) : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [smoothKernel, Complex.ofReal_div, f, real_inner_smul_left,
        real_inner_smul_right, ← mul_div_assoc]
      congr 4
      field_simp
    _ = _ := by
      rw [integral_div, Measure.integral_comp_inv_smul_of_nonneg volume f hε.le,
        Complex.real_smul, mul_div_cancel_left₀ _ (by exact_mod_cast pow_ne_zero _ hε.ne')]

private theorem kernel_integral (κ : V → ℝ) (hκ : Mollifier κ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, smoothKernel (dimV (V := V)) κ ε x = 1 := by
  simp only [smoothKernel, integral_div]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume κ hε.le, hκ.2.2.2.2.1,
    smul_eq_mul, mul_one, div_self (pow_ne_zero _ hε.ne')]

private theorem kernel_integrable (κ : V → ℝ) (hκ : Mollifier κ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (smoothKernel (dimV (V := V)) κ ε) :=
  (hκ.2.2.2.1.comp_smul (inv_ne_zero hε.ne')).div_const _

private theorem kernel_nonneg (κ : V → ℝ) (hκ : Mollifier κ) {ε : ℝ} (hε : 0 < ε)
    (x : V) : 0 ≤ smoothKernel (dimV (V := V)) κ ε x :=
  div_nonneg (hκ.2.1 _) (pow_nonneg hε.le _)

private theorem mollifier_fourier_integrable (κ : V → ℝ) (hκ : Mollifier κ) :
    Integrable (𝓕 (fun x => (κ x : ℂ))) := by
  simp only [funext (fourier_as_angular (fun x => (κ x : ℂ)))]
  exact hκ.2.2.2.2.2.comp_smul (neg_ne_zero.mpr (by positivity))

private theorem kernel_fourier_integrable (κ : V → ℝ) (hκ : Mollifier κ) {ε : ℝ}
    (hε : 0 < ε) : Integrable (𝓕 (fun x => (smoothKernel (dimV (V := V)) κ ε x : ℂ))) := by
  rw [funext (scaled_kernel_transform κ hε)]
  exact (mollifier_fourier_integrable κ hκ).comp_smul hε.ne'

private theorem kernel_fourier_norm_le_one (κ : V → ℝ) (hκ : Mollifier κ) {ε : ℝ}
    (hε : 0 < ε) (z : V) :
    ‖𝓕 (fun x => (smoothKernel (dimV (V := V)) κ ε x : ℂ)) z‖ ≤ 1 := by
  rw [fourier_as_angular, angularTransform]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg κ hκ hε _)] using kernel_integral κ hκ hε

private theorem kernel_inversion (κ : V → ℝ) (hκ : Mollifier κ) {ε : ℝ}
    (hε : 0 < ε) (x : V) :
    (smoothKernel (dimV (V := V)) κ ε x : ℂ) =
      ∫ z, cycles z x * 𝓕 (fun y => (smoothKernel (dimV (V := V)) κ ε y : ℂ)) z := by
  let f : V → ℂ := fun y => (smoothKernel (dimV (V := V)) κ ε y : ℂ)
  have hcont : Continuous f := Complex.continuous_ofReal.comp
    ((hκ.1.continuous.comp (continuous_const.smul continuous_id)).div_const _)
  have hinv := congrFun (hcont.fourierInv_fourier_eq (kernel_integrable κ hκ hε).ofReal
    (kernel_fourier_integrable κ hκ hε)) x
  rw [Real.fourierInv_eq'] at hinv
  simpa only [f, cycles, smul_eq_mul] using hinv.symm

set_option maxHeartbeats 2000000 in
private theorem convolution_inversion (κ : V → ℝ) (hκ : Mollifier κ) {ε : ℝ}
    (hε : 0 < ε) (m : Measure V) [SigmaFinite m] (f : V → ℂ) (hf : Integrable f m)
    (x : V) :
    (∫ y, (smoothKernel (dimV (V := V)) κ ε (x - y) : ℂ) * f y ∂m) =
    ∫ z, (cycles z x * 𝓕 (fun y => (smoothKernel (dimV (V := V)) κ ε y : ℂ)) z) *
      (∫ y, cycles (-z) y * f y ∂m) := by
  let w : V → ℂ := 𝓕 (fun y => (smoothKernel (dimV (V := V)) κ ε y : ℂ))
  have hw : Integrable w := kernel_fourier_integrable κ hκ hε
  have hcx : Continuous (cycles · x) := continuous_cycles.comp (continuous_id.prodMk (continuous_const (y := x)))
  have hcy : Continuous (fun p : V × V => cycles (-p.2) p.1) :=
    continuous_cycles.comp (continuous_snd.neg.prodMk continuous_fst)
  have hprod : Integrable (Function.uncurry
      (fun y z => (cycles z x * w z) * (cycles (-z) y * f y))) (m.prod volume) := by
    have hp : Integrable (fun q : V × V => ‖f q.1‖ * ‖w q.2‖) (m.prod volume) :=
      hf.norm.mul_prod hw.norm
    apply hp.mono
    · exact ((hcx.comp continuous_snd).aestronglyMeasurable.mul hw.aestronglyMeasurable.comp_snd).mul
        (hcy.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst)
    · exact .of_forall fun p => by
        change ‖(cycles p.2 x * w p.2) * (cycles (-p.2) p.1 * f p.1)‖ ≤
          ‖‖f p.1‖ * ‖w p.2‖‖
        rw [norm_mul, norm_mul, norm_mul, norm_cycles, norm_cycles, one_mul, one_mul,
          Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm]
  calc
    _ = ∫ y, (∫ z, (cycles z x * w z) * (cycles (-z) y * f y)) ∂m := by
      apply integral_congr_ae
      filter_upwards with y
      rw [kernel_inversion κ hκ hε, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with z
      rw [cycles_sub]
      change (cycles z x * cycles (-z) y * w z) * f y = _
      ring
    _ = _ := by
      rw [integral_integral_swap hprod]
      exact integral_congr_ae (.of_forall fun z => integral_const_mul _ _)

private theorem convolution_error_le (κ : V → ℝ) (hκ : Mollifier κ) {ε : ℝ}
    (hε : 0 < ε) (m : Measure V) [IsProbabilityMeasure m] (p : V → ℝ) (hp : Integrable p)
    (x : V) :
    |smoothProb (dimV (V := V)) κ ε m x - smoothSigned (dimV (V := V)) κ ε p x| ≤
      ∫ z, ‖𝓕 (fun y => (smoothKernel (dimV (V := V)) κ ε y : ℂ)) z‖ *
        ‖charAngular m (-(2*Real.pi) • z) -
          angularTransform (fun y => (p y : ℂ)) (-(2*Real.pi) • z)‖ := by
  let w : V → ℂ := 𝓕 (fun y => (smoothKernel (dimV (V := V)) κ ε y : ℂ))
  have hw : Integrable w := kernel_fourier_integrable κ hκ hε
  have hcx : Continuous (cycles · x) := continuous_cycles.comp (continuous_id.prodMk (continuous_const (y := x)))
  have hcy : Continuous (fun q : V × V => cycles (-q.1) q.2) :=
    continuous_cycles.comp (continuous_fst.neg.prodMk continuous_snd)
  have hb (ν : Measure V) [SigmaFinite ν] (q : V → ℂ) (hq : Integrable q ν) :
      Integrable (fun z => (cycles z x * w z) * (∫ y, cycles (-z) y * q y ∂ν)) := by
    apply (hw.norm.mul_const (∫ y, ‖q y‖ ∂ν)).mono
    · have hmeas : StronglyMeasurable (fun z => ∫ y, cycles (-z) y * hq.aestronglyMeasurable.mk q y ∂ν) :=
        (hcy.measurable.mul (hq.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
          measurable_snd)).stronglyMeasurable.integral_prod_right'
      have hmeas' : (fun z => ∫ y, cycles (-z) y * q y ∂ν) =
          fun z => ∫ y, cycles (-z) y * hq.aestronglyMeasurable.mk q y ∂ν := by
        funext z
        exact integral_congr_ae (hq.aestronglyMeasurable.ae_eq_mk.mono
          fun y hy => congrArg (cycles (-z) y * ·) hy)
      have hqmeas := hmeas'.symm ▸ hmeas
      exact (hcx.aestronglyMeasurable.mul hw.aestronglyMeasurable).mul hqmeas.aestronglyMeasurable
    · refine .of_forall fun z => ?_
      rw [norm_mul, norm_mul, norm_cycles, one_mul,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [norm_mul, norm_cycles, one_mul] using
        norm_integral_le_integral_norm (fun y => cycles (-z) y * q y) (μ := ν)
  have hone : Integrable (fun _ : V => (1 : ℂ)) m := integrable_const _
  have hprob : ((smoothProb (dimV (V := V)) κ ε m x : ℝ) : ℂ) =
      ∫ z, (cycles z x * w z) * (∫ y, cycles (-z) y * 1 ∂m) := by
    simpa only [smoothProb, ← integral_complex_ofReal, mul_one] using
      convolution_inversion κ hκ hε m (fun _ => (1 : ℂ)) hone x
  have hsigned : ((smoothSigned (dimV (V := V)) κ ε p x : ℝ) : ℂ) =
      ∫ z, (cycles z x * w z) * (∫ y, cycles (-z) y * (p y : ℂ)) := by
    simpa only [smoothSigned, ← integral_complex_ofReal, Complex.ofReal_mul] using
      convolution_inversion κ hκ hε volume (fun y => (p y : ℂ)) hp.ofReal x
  have hbound := norm_integral_le_integral_norm
    (fun z => (cycles z x * w z) * (∫ y, cycles (-z) y * 1 ∂m) -
      (cycles z x * w z) * (∫ y, cycles (-z) y * (p y : ℂ))) (μ := volume)
  have hsub :
      (∫ z, (cycles z x * w z) * (∫ y, cycles (-z) y * 1 ∂m) -
        (cycles z x * w z) * (∫ y, cycles (-z) y * (p y : ℂ))) =
      (∫ z, (cycles z x * w z) * (∫ y, cycles (-z) y * 1 ∂m)) -
        (∫ z, (cycles z x * w z) * (∫ y, cycles (-z) y * (p y : ℂ))) :=
    integral_sub (hb m _ hone) (hb volume _ hp.ofReal)
  rw [hsub, ← hprob, ← hsigned,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hbound
  convert hbound using 2
  funext z
  rw [← mul_sub, norm_mul, norm_mul, norm_cycles, one_mul]
  simp only [phase_at_neg, mul_one, charAngular, angularTransform, w]

private theorem gaussian_envelope_integrable (a : ℝ) (ha : 0 < a) :
    Integrable (fun z : V => (1 + ‖(-(2 * Real.pi) : ℝ) • z‖^24) *
      Real.exp (-a * ‖(-(2 * Real.pi) : ℝ) • z‖^2)) := by
  let f := gaussianSchwartz (V := V) a ha
  suffices hh : Integrable (fun x : V => (1 + ‖x‖^24) * Real.exp (-a * ‖x‖^2)) from
    hh.comp_smul (neg_ne_zero.mpr (by positivity) : -(2 * Real.pi) ≠ 0)
  have h₀ := f.integrable (μ := (volume : Measure V))
  have h₂₄ := f.integrable_pow_mul (volume : Measure V) 24
  convert h₀.add h₂₄ using 1
  funext x
  change _ = Real.exp (-a * ‖x‖^2) + ‖x‖^24 * ‖Real.exp (-a * ‖x‖^2)‖
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  ring

private theorem exp_time_absorbs_scaling {b T : ℝ} (hb : 0 < b) (hT : 1 ≤ T)
    (n : ℕ) (hn : n ≤ 2) :
    Real.exp (-b*T) * (T^3)^n ≤ ((9 : ℕ).factorial : ℝ) / b^9 / T^3 := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hmax : (T^3)^n * T^3 ≤ T^9 := by
    rw [← pow_succ, ← pow_mul]
    exact pow_le_pow_right₀ hT (by omega)
  have h := Real.pow_div_factorial_le_exp (b*T) (by positivity) 9
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-b*T)).le
  rw [← Real.exp_add, show b*T + -b*T = 0 by ring, Real.exp_zero, mul_pow] at h'
  apply (le_div_iff₀ (pow_pos hT0 _)).mpr
  calc
    _ ≤ T^9 * Real.exp (-b*T) := by
      rw [show Real.exp (-b*T) * (T^3)^n * T^3 = ((T^3)^n*T^3)*Real.exp (-b*T) by ring]
      gcongr
    _ ≤ _ := by
      apply (le_div_iff₀ (pow_pos hb _)).mpr
      have h'' := (div_le_iff₀ (by positivity : 0 < ((9 : ℕ).factorial : ℝ))).mp
        (by simpa only [div_mul_eq_mul_div, one_mul] using h')
      linarith only [h'', show T^9 * Real.exp (-b*T) * b^9 =
        b^9 * T^9 * Real.exp (-b*T) by ring]

private theorem one_add_pow_twelve_le {s : ℝ} (hs : 0 ≤ s) :
    (1+s)^12 ≤ 4096*(1+s^24) := by
  by_cases h : s ≤ 1
  · calc
      _ ≤ (2:ℝ)^12 := by gcongr; linarith
      _ ≤ _ := by norm_num; positivity
  · calc
      _ ≤ (2*s)^12 := by gcongr; linarith
      _ = 4096 * s^12 := by rw [mul_pow]; norm_num
      _ ≤ _ := by
        have hp := pow_le_pow_right₀ (le_of_not_ge h) (by decide : 12 ≤ 24)
        linarith

private theorem fourier_error_envelope (L : ModeData) (hL : E1Fourier L) :
    ∃ C B a b T₀ : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ 0 < a ∧ 0 < b ∧ 1 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ ξ : ℂ,
        let s := ‖ξ‖
        ‖charAngular (scaledLaw T) ξ - fourierTwo L T s‖ ≤
          C * ((1+s^24) * Real.exp (-a*s^2)) / T^3 + B * Real.exp (-b*T) := by
  obtain ⟨B, b, δ, T₀, hB, hb, hδ, hT₀, h⟩ := hL
  obtain ⟨D, hD, hdecay⟩ := fourierTwo_decay L
  let a := min b (d / 4)
  let C := 4096*B + B + D/δ^6
  have ha : 0 < a := lt_min hb (by linarith [diffusion_pos])
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, B, a, b, T₀, hC, hB, ha, hb, hT₀, fun T hT ξ => ?_⟩
  let s := ‖ξ‖
  have hs : 0 ≤ s := norm_nonneg _
  have hT1 : 1 ≤ T := hT₀.trans hT
  have hTp : 0 < T ^ 3 := pow_pos (zero_lt_one.trans_le hT1) _
  have hgauss {v : ℝ} (hv : a ≤ v) : Real.exp (-v*s^2) ≤ Real.exp (-a*s^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg s)]
  obtain ⟨hsmall, hmid, hlarge⟩ := h T hT ξ
  by_cases hsmall' : s ≤ T ^ (1/8 : ℝ)
  · refine (hsmall hsmall').trans (add_le_add_left ?_ _)
    apply (div_le_div_iff_of_pos_right hTp).mpr
    calc
      _ ≤ B * (4096*(1+s^24)) * Real.exp (-a*s^2) := by
        gcongr
        exacts [one_add_pow_twelve_le hs, min_le_left _ _]
      _ = (4096 * B) * ((1+s^24) * Real.exp (-a*s^2)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [C]
        linarith [div_nonneg hD (pow_nonneg hδ.le 6)]
  · have hsm := lt_of_not_ge hsmall'
    by_cases hmid' : s ≤ δ * Real.sqrt T
    · refine (hmid hsm hmid').trans ?_
      have hpow : T^3 ≤ s^24 := by
        have hle := pow_le_pow_left₀
          (Real.rpow_nonneg (zero_le_one.trans hT1) (1/8 : ℝ)) hsm.le 24
        rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hT1),
          show (1/8 : ℝ) * (↑(24 : ℕ) : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast] at hle
        exact hle
      have hcoef : B * T^3 ≤ C * (1+s^24) := by
        calc
          _ ≤ B * (1+s^24) := mul_le_mul_of_nonneg_left (by linarith only [hpow]) hB
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            dsimp [C]
            linarith [div_nonneg hD (pow_nonneg hδ.le 6)]
      apply le_trans _ (le_add_of_nonneg_right (by positivity : 0 ≤ B * Real.exp (-b*T)))
      apply (le_div_iff₀ hTp).mpr
      calc
        _ = (B * T^3) * Real.exp (-b*s^2) := by ring
        _ ≤ (C*(1+s^24))*Real.exp (-a*s^2) :=
          mul_le_mul hcoef (hgauss (min_le_left _ _)) (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    · have hh := lt_of_not_ge hmid'
      have hpow : δ^6*T^3 ≤ s^6 := by
        have hh' := pow_le_pow_left₀
          (mul_nonneg hδ.le (Real.sqrt_nonneg T)) hh.le 6
        rwa [mul_pow, show (Real.sqrt T)^6 = T^3 by
          rw [show (6 : ℕ) = 2*3 by decide, pow_mul, Real.sq_sqrt (zero_le_one.trans hT1)]] at hh'
      have hsmallPow : s^6 ≤ 1+s^24 := by
        by_cases hle : s ≤ 1
        · linarith [pow_le_one₀ hs hle (n := 6), pow_nonneg hs 24]
        · linarith [pow_le_pow_right₀ (le_of_not_ge hle) (by decide : 6 ≤ 24)]
      have hcoef : D * T^3 ≤ C * (1+s^24) := by
        calc
          _ ≤ (D/δ^6) * (1+s^24) := by
            calc
              _ = (D/δ^6) * (δ^6*T^3) := by field_simp
              _ ≤ _ := mul_le_mul_of_nonneg_left (hpow.trans hsmallPow) (by positivity)
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            dsimp [C]
            linarith [div_nonneg hD (pow_nonneg hδ.le 6)]
      calc
        _ ≤ B * Real.exp (-b*T) + D * Real.exp (-(d/4)*s^2) :=
          (norm_sub_le _ _).trans (add_le_add (hlarge hh) (hdecay T s hT1 hs))
        _ ≤ _ := by
          rw [add_comm]
          apply add_le_add_left
          apply (le_div_iff₀ hTp).mpr
          calc
            _ = (D * T^3) * Real.exp (-(d/4)*s^2) := by ring
            _ ≤ (C*(1+s^24))*Real.exp (-a*s^2) :=
              mul_le_mul hcoef (hgauss (min_le_right _ _)) (Real.exp_pos _).le (by positivity)
            _ = _ := by ring


private theorem e1_density_error_core (L : ModeData) (hL : E1Fourier L)
    (κ p : V → ℝ) (hκ : Mollifier κ) (m : ℝ → Measure V)
    (hm : ∀ T, IsProbabilityMeasure (m T)) (hn : dimV (V := V) ≤ 2)
    (embed : V → ℂ) (hembed : ∀ ξ, ‖embed ξ‖ = ‖ξ‖)
    (hchar : ∀ T ξ, charAngular (m T) ξ = charAngular (scaledLaw T) (embed ξ))
    (hp : ∀ T, Integrable (approxTwo p L.K L.a₄ L.l₆ T))
    (htrans : ∀ T ξ, angularTransform (fun y => (approxTwo p L.K L.a₄ L.l₆ T y : ℂ)) ξ =
      fourierTwo L T ‖ξ‖) :
    E1DensityError (dimV (V := V)) κ p m L := by
  obtain ⟨C, B, a, b, T₀, hC, hB, ha, hb, hT₀, henv⟩ := fourier_error_envelope L hL
  let G : V → ℝ := fun z => (1 + ‖(-(2 * Real.pi) : ℝ) • z‖^24) *
    Real.exp (-a * ‖(-(2 * Real.pi) : ℝ) • z‖^2)
  have hG : Integrable G := gaussian_envelope_integrable a ha
  have hG0 : ∀ z, 0 ≤ G z := fun z => by dsimp [G]; positivity
  let A := ∫ z, G z
  let W := ∫ z, ‖𝓕 (fun y => (κ y : ℂ)) z‖
  have hA : 0 ≤ A := integral_nonneg hG0
  have hW : 0 ≤ W := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨C*A + B*W*((9 : ℕ).factorial : ℝ)/b^9, T₀, by positivity, hT₀, ?_⟩
  intro T hT x
  have hT1 := hT₀.trans hT
  have hT3 : 0 < T^3 := pow_pos (zero_lt_one.trans_le hT1) _
  let ε := (T^3)⁻¹
  have hε : 0 < ε := inv_pos.mpr hT3
  let := hm T
  let w : V → ℂ := 𝓕 (fun y => (smoothKernel (dimV (V := V)) κ ε y : ℂ))
  have hw : Integrable w := kernel_fourier_integrable κ hκ hε
  have hwint : (∫ z, ‖w z‖) = (T^3)^dimV (V := V) * W := by
    simp only [w, scaled_kernel_transform κ hε]
    let f : V → ℝ := fun z => ‖𝓕 (fun y => (κ y : ℂ)) z‖
    change (∫ z, f (ε • z)) = _
    rw [Measure.integral_comp_smul_of_nonneg volume f ε (hR := hε.le)]
    simp only [ε, inv_pow, inv_inv, smul_eq_mul, W, dimV, f]
  let F : V → ℝ := fun z => ‖w z‖ *
    ‖charAngular (m T) (-(2*Real.pi) • z) -
      angularTransform (fun y => (approxTwo p L.K L.a₄ L.l₆ T y : ℂ)) (-(2*Real.pi) • z)‖
  have hpoint (z : V) : F z ≤ C * G z / T^3 + (B * Real.exp (-b*T)) * ‖w z‖ := by
    have hnorm := kernel_fourier_norm_le_one κ hκ hε z
    have hh := henv T hT (embed (-(2*Real.pi) • z))
    dsimp only [F]
    rw [hchar, htrans, ← hembed (-(2*Real.pi) • z)]
    calc
      _ ≤ ‖w z‖ * (C * G z / T^3 + B * Real.exp (-b*T)) :=
        mul_le_mul_of_nonneg_left (by simpa only [hembed, G] using hh) (norm_nonneg _)
      _ ≤ _ := by
        rw [mul_add, mul_comm (‖w z‖) (B * Real.exp (-b*T))]
        apply add_le_add_left
        exact mul_le_of_le_one_left (by positivity) hnorm
  have hbound : (∫ z, F z) ≤ ∫ z, C * G z / T^3 + (B * Real.exp (-b*T)) * ‖w z‖ := by
    apply integral_mono_of_nonneg
    · exact .of_forall fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · exact ((hG.const_mul C).div_const _).add (hw.norm.const_mul _)
    · exact .of_forall hpoint
  refine (convolution_error_le κ hκ hε (m T) _ (hp T) x).trans (hbound.trans ?_)
  rw [integral_add ((hG.const_mul C).div_const _) (hw.norm.const_mul _), integral_div,
    integral_const_mul, integral_const_mul, hwint]
  change C*A/T^3 + B*Real.exp (-b*T)*((T^3)^dimV (V := V)*W) ≤ _
  calc
    _ = C*A/T^3 + B*W*(Real.exp (-b*T)*(T^3)^dimV (V := V)) := by ring
    _ ≤ C*A/T^3 + B*W*(((9 : ℕ).factorial : ℝ)/b^9/T^3) :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (exp_time_absorbs_scaling hb hT1 _ hn) (mul_nonneg hB hW)) _
    _ = _ := by ring

private theorem integrable_approxTwo_schwartz (p : 𝓢(V, ℝ)) (L : ModeData) (T : ℝ) :
    Integrable (approxTwo p L.K L.a₄ L.l₆ T) := by
  have h := (comparator (schwartzComplex p) L.K L.a₄ L.l₆ T).integrable
    (μ := (volume : Measure V))
  rw [coe_comparator] at h
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
    Complex.reCLM.integrable_comp h

end FourierSmoothing

open private measurable_disp from Ginibre.Fluct.T2FibreLaw

private theorem scaledLaw_probability (T : ℝ) : IsProbabilityMeasure (scaledLaw T) :=
  (Measure.isProbabilityMeasure_map_iff
    ((measurable_disp T.toNNReal).const_smul (Real.sqrt T)⁻¹).aemeasurable).2 inferInstance

private theorem scaledDirLaw_probability (e : ℂ) (T : ℝ) :
    IsProbabilityMeasure (scaledDirLaw e T) := by
  let := scaledLaw_probability T
  exact (Measure.isProbabilityMeasure_map_iff
    ((continuous_const.inner continuous_id).measurable.aemeasurable)).2 inferInstance

/-- The radius-`T⁻³` mollifiers give both density estimates on any E1 Fourier mode. -/
theorem e1Smoothing_of_fourier (L : ModeData) (hL : E1Fourier L) : E1SmoothingRemaining L := by
  constructor
  · have hp (T : ℝ) : Integrable (approxTwo pD L.K L.a₄ L.l₆ T) := by
      rw [← normalDensity_planar]
      exact integrable_approxTwo_schwartz _ L T
    have hn : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
    rw [← hn]
    exact e1_density_error_core L hL unitMollifier pD mollifier_unitMollifier
      scaledLaw scaledLaw_probability (by change Module.finrank ℝ ℂ ≤ 2; rw [hn]) id (fun _ => rfl) (fun _ _ => rfl)
      hp (angular_approxTwo_planar L)
  · intro e he
    have hp (T : ℝ) : Integrable (approxTwo gD L.K L.a₄ L.l₆ T) := by
      rw [← normalDensity_real]
      exact integrable_approxTwo_schwartz _ L T
    have hn : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    rw [← hn]
    exact e1_density_error_core L hL unitMollifier gD mollifier_unitMollifier
      (scaledDirLaw e) (scaledDirLaw_probability e) (by change Module.finrank ℝ ℝ ≤ 2; rw [hn]; decide)
      (· • e) (fun ξ => by simp [he]) (fun T ξ => charAngular_scaledDirLaw e T ξ)
      hp (angular_approxTwo_real L)

/-- The integrated Ginibre mode supplies the exact E1 contract at the unit mollifiers. -/
theorem ginInf_E1 : ∃ L u, F2 L u ∧ F3Real fibreData L ∧ E1 L ⟨unitMollifier, unitMollifier⟩ := by
  obtain ⟨L, u, h₂, h₃, hF⟩ := ginInf_E1Fourier
  exact ⟨L, u, h₂, h₃, (E1_with_unitMollifiers_iff L).2 ⟨hF, e1Smoothing_of_fourier L hF⟩⟩


section SpatialSmoothing

open Laplacian
open private coe_real_laplacian from Ginibre.Fluct.T2FourierRemainder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem kernel_continuous (κ : V → ℝ) (hκ : Mollifier κ) (ε : ℝ) :
    Continuous (smoothKernel (dimV (V := V)) κ ε) :=
  (hκ.1.continuous.comp (continuous_const.smul continuous_id)).div_const _

private theorem kernel_support_bound (κ : V → ℝ) (hκ : Mollifier κ) {ε : ℝ}
    (hε : 0 < ε) {x : V} (hx : ε < ‖x‖) :
    smoothKernel (dimV (V := V)) κ ε x = 0 := by
  rw [smoothKernel, hκ.2.2.1, zero_div]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), inv_mul_eq_div]
  exact (lt_div_iff₀ hε).2 (by simpa using hx)

private theorem smoothProb_moment (κ : V → ℝ) (hκ : Mollifier κ) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (m : Measure V) [IsProbabilityMeasure m]
    (hm : Integrable (fun y : V => ‖y‖^4) m) :
    let s := smoothProb (dimV (V := V)) κ ε m
    (∀ x, 0 ≤ s x) ∧ Integrable s ∧ Integrable (fun x => ‖x‖^4 * s x) ∧
      (∫ x, ‖x‖^4 * s x) ≤ 16 * (1 + ∫ y, ‖y‖^4 ∂m) := by
  let k := smoothKernel (dimV (V := V)) κ ε
  have hk : Continuous k := kernel_continuous κ hκ ε
  have hkI : Integrable k := kernel_integrable κ hκ hε
  have hk₀ (x : V) : 0 ≤ k x := kernel_nonneg κ hκ hε x
  let f (y x : V) := k (x-y)
  let g (y x : V) := ‖x‖^4 * f y x
  have hfc : Continuous (Function.uncurry f) := hk.comp (continuous_snd.sub continuous_fst)
  have hgc : Continuous (Function.uncurry g) := (continuous_snd.norm.pow 4).mul hfc
  have hfI : ∀ y, Integrable (f y) := fun y => hkI.comp_sub_right y
  have hfInt (y : V) : (∫ x, f y x) = 1 :=
    (integral_sub_right_eq_self k y).trans (kernel_integral κ hκ hε)
  have hg₀ (y x : V) : 0 ≤ g y x := mul_nonneg (by positivity) (hk₀ _)
  have hfP : Integrable (Function.uncurry f) (m.prod volume) := by
    apply (integrable_prod_iff hfc.aestronglyMeasurable).2
    refine ⟨.of_forall hfI, ?_⟩
    have h : (fun y => ∫ x, ‖Function.uncurry f (y,x)‖) = (fun _ : V => (1 : ℝ)) := by
      funext y
      rw [← hfInt y]
      exact integral_congr_ae (.of_forall fun x => abs_of_nonneg (hk₀ (x-y)))
    change Integrable (fun y => ∫ x, ‖Function.uncurry f (y,x)‖) m
    rw [h]
    exact integrable_const _
  let M (y : V) := 16 * (1 + ‖y‖^4)
  have hM : Integrable M m := ((integrable_const (1 : ℝ)).add hm).const_mul _
  have hM₀ (y : V) : 0 ≤ M y := by dsimp [M]; positivity
  have hg_le (y x : V) : g y x ≤ M y * f y x := by
    by_cases hx : ε < ‖x-y‖
    · simp only [g, f, k, kernel_support_bound κ hκ hε hx, mul_zero, le_refl]
    · apply mul_le_mul_of_nonneg_right _ (hk₀ _)
      have hy : ‖x‖ ≤ 1 + ‖y‖ := by
        calc
          ‖x‖ = ‖x-y+y‖ := by rw [sub_add_cancel]
          _ ≤ ‖x-y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ _ := add_le_add_left ((le_of_not_gt hx).trans hε₁) _
      refine (pow_le_pow_left₀ (norm_nonneg _) hy 4).trans ?_
      dsimp [M]
      by_cases hh : ‖y‖ ≤ 1
      · have := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖y‖)
          (show 1+‖y‖ ≤ 2 by linarith) 4
        nlinarith only [this, pow_nonneg (norm_nonneg y) 4]
      · calc
          _ ≤ (2*‖y‖)^4 := by gcongr; linarith
          _ ≤ _ := by rw [mul_pow]; norm_num
  have hgI (y : V) : Integrable (g y) := by
    exact ((hfI y).const_mul (M y)).mono_nonneg
      ((continuous_id.norm.pow 4).mul (hk.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
      (.of_forall (hg₀ y)) (.of_forall (hg_le y))
  have hgInt (y : V) : (∫ x, g y x) ≤ M y := by
    calc
      _ ≤ ∫ x, M y * f y x := integral_mono (hgI y) ((hfI y).const_mul _) (hg_le y)
      _ = _ := by rw [integral_const_mul, hfInt, mul_one]
  have hgP : Integrable (Function.uncurry g) (m.prod volume) := by
    apply (integrable_prod_iff hgc.aestronglyMeasurable).2
    refine ⟨.of_forall hgI, hM.mono_nonneg hgc.norm.aestronglyMeasurable.integral_prod_right'
      (.of_forall fun y => integral_nonneg (fun _ => norm_nonneg _)) (.of_forall ?_)⟩
    intro y
    simpa only [Function.uncurry, Real.norm_eq_abs, abs_of_nonneg (hg₀ _ _)] using hgInt y
  change (∀ x, 0 ≤ ∫ y, f y x ∂m) ∧ Integrable (fun x => ∫ y, f y x ∂m) ∧
    Integrable (fun x => ‖x‖^4 * (∫ y, f y x ∂m)) ∧ _
  have he : (fun x => ‖x‖^4 * (∫ y, f y x ∂m)) = (fun x => ∫ y, g y x ∂m) := by
    funext x
    exact (integral_const_mul _ _).symm
  refine ⟨fun _ => integral_nonneg (fun _ => hk₀ _), hfP.integral_prod_right, ?_, ?_⟩
  · rw [he]
    exact hgP.integral_prod_right
  · change (∫ x, ‖x‖^4 * (∫ y, f y x ∂m)) ≤ _
    calc
      _ = ∫ x, ∫ y, g y x ∂m := congrArg (integral volume) he
      _ = ∫ y, (∫ x, g y x) ∂m := (integral_integral_swap hgP).symm
      _ ≤ _ := ?_
    calc
      _ ≤ ∫ y, M y ∂m := integral_mono hgP.integral_prod_left hM hgInt
      _ = _ := by simp [M, integral_const_mul, integral_add (integrable_const _) hm]

set_option maxHeartbeats 1200000 in
private theorem projected_fourth_moment (e : ℂ) (he : ‖e‖ = 1) {T : ℝ} (hT : 1 ≤ T) :
    Integrable (fun x : ℝ => x^4) (scaledDirLaw e T) ∧
      (∫ x : ℝ, x^4 ∂scaledDirLaw e T) ≤ 3 := by
  let g : JP → ℂ := fun w => (Real.sqrt T)⁻¹ • disp T.toNNReal w
  let h : ℂ → ℝ := inner ℝ e
  have hg : Measurable g := (measurable_disp T.toNNReal).const_smul (Real.sqrt T)⁻¹
  have hh : Measurable h := (continuous_const.inner continuous_id).measurable
  have hpow : Measurable (fun x : ℝ => x^4) := measurable_id.pow_const _
  have hmap : scaledDirLaw e T = baseLaw.map (h ∘ g) :=
    Measure.map_map hh hg
  have hroot : Ginibre.Dyn.SegmentLaw.root = baseLaw :=
    (Ginibre.Dyn.RootedEndpoints.ginInf_rootLaw.2.1 0 1 zero_lt_one).1
  obtain ⟨hi, hb⟩ := Ginibre.Dyn.T6Final.ginInf_E4Full.2.2.1 e he 0 T.toNNReal zero_le
  rw [hroot] at hi hb
  change Integrable (fun w => (dir e T.toNNReal w)^4) baseLaw at hi
  change (∫ w, (dir e T.toNNReal w)^4 ∂baseLaw) ≤
    3 * ((T.toNNReal : ℝ) - 0)^2 at hb
  simp only [sub_zero, Real.coe_toNNReal _ (zero_le_one.trans hT)] at hb
  have heval (w : JP) : ((h ∘ g) w)^4 = (Real.sqrt T)⁻¹ ^ 4 * (dir e T.toNNReal w)^4 := by
    simp only [Function.comp_apply, h, g, real_inner_smul_right, dir, mul_pow]
  rw [hmap]
  refine ⟨(integrable_map_measure hpow.aestronglyMeasurable (hh.comp hg).aemeasurable).2 ?_, ?_⟩
  · have hh' : (fun w => ((h ∘ g) w)^4) =
        (fun w => (Real.sqrt T)⁻¹ ^ 4 * (dir e T.toNNReal w)^4) := funext heval
    change Integrable (fun w => ((h ∘ g) w)^4) baseLaw
    rw [hh']
    exact hi.const_mul ((Real.sqrt T)⁻¹ ^ 4)
  · rw [integral_map (hh.comp hg).aemeasurable hpow.aestronglyMeasurable]
    simp only [heval, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
    rw [inv_pow, show (Real.sqrt T)^4 = T^2 by
      rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (zero_le_one.trans hT)]]
    field_simp [show T ≠ 0 by positivity]


private theorem planar_fourth_moment {T : ℝ} (hT : 1 ≤ T) :
    Integrable (fun z : ℂ => ‖z‖^4) (scaledLaw T) ∧
      (∫ z : ℂ, ‖z‖^4 ∂scaledLaw T) ≤ 12 := by
  have hcoord (e : ℂ) (he : ‖e‖ = 1) :
      Integrable (fun z : ℂ => (inner ℝ e z)^4) (scaledLaw T) ∧
        (∫ z : ℂ, (inner ℝ e z)^4 ∂scaledLaw T) ≤ 3 := by
    obtain ⟨hi, h⟩ := projected_fourth_moment e he hT
    have hm : Measurable (inner ℝ e) := (continuous_const.inner continuous_id).measurable
    have hp : Measurable (fun x : ℝ => x^4) := measurable_id.pow_const _
    exact ⟨(integrable_map_measure hp.aestronglyMeasurable hm.aemeasurable).1 hi,
      (integral_map hm.aemeasurable hp.aestronglyMeasurable).symm.trans_le h⟩
  obtain ⟨hr, hr'⟩ := hcoord 1 (by simp)
  obtain ⟨hi, hi'⟩ := hcoord Complex.I Complex.norm_I
  let M (z : ℂ) := 2 * ((inner ℝ (1 : ℂ) z)^4 + (inner ℝ Complex.I z)^4)
  have hM : Integrable M (scaledLaw T) := (hr.add hi).const_mul _
  have hh (z : ℂ) : ‖z‖^4 ≤ M z := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Complex.sq_norm, Complex.normSq_apply]
    dsimp [M]
    simp
    nlinarith only [sq_nonneg (z.re ^ 2 - z.im ^ 2)]
  have h : Integrable (fun z : ℂ => ‖z‖^4) (scaledLaw T) :=
    hM.mono_nonneg (continuous_norm.pow 4).aestronglyMeasurable
      (.of_forall fun z => pow_nonneg (norm_nonneg z) _) (.of_forall hh)
  refine ⟨h, (integral_mono h hM hh).trans ?_⟩
  simp only [M, integral_const_mul, integral_add hr hi]
  linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem schwartz_lipschitz_bound (f : 𝓢(V, ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |f x - f y| ≤ C * ‖x - y‖ := by
  let C := (SchwartzMap.seminorm ℝ 0 1) f
  have hC : 0 ≤ C := apply_nonneg _ _
  have h : LipschitzWith C.toNNReal (f : V → ℝ) := by
    apply lipschitzWith_of_nnnorm_fderiv_le f.differentiable
    intro x
    change ‖fderiv ℝ (f : V → ℝ) x‖ ≤ ↑C.toNNReal
    rw [Real.coe_toNNReal _ hC, ← norm_iteratedFDeriv_one]
    exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f 1 x
  exact ⟨C, hC, fun x y => by
    simpa only [dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal _ hC] using
      (lipschitzWith_iff_dist_le_mul.mp h x y)⟩

private def linearComparator (p q r : 𝓢(V, ℝ)) (T : ℝ) : 𝓢(V, ℝ) :=
  p + T⁻¹ • q + (T^2)⁻¹ • r

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem linearComparator_apply (p q r : 𝓢(V, ℝ)) (T : ℝ) (x : V) :
    linearComparator p q r T x = p x + q x / T + r x / T^2 := by
  simp only [linearComparator, add_apply, smul_apply, smul_eq_mul,
    div_eq_mul_inv, mul_comm]

private theorem linearComparator_uniform (p q r : 𝓢(V, ℝ)) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ T : ℝ, 1 ≤ T →
      (∀ x y, |linearComparator p q r T x - linearComparator p q r T y| ≤ C * ‖x-y‖) ∧
      (∫ x, ‖x‖^4 * |linearComparator p q r T x|) ≤ A := by
  obtain ⟨Cp, hCp, hp⟩ := schwartz_lipschitz_bound p
  obtain ⟨Cq, hCq, hq⟩ := schwartz_lipschitz_bound q
  obtain ⟨Cr, hCr, hr⟩ := schwartz_lipschitz_bound r
  let A (x : V) := ‖x‖^4 * |p x| + ‖x‖^4 * |q x| + ‖x‖^4 * |r x|
  have hA : Integrable A := by
    apply (((p.integrable_pow_mul volume 4).add (q.integrable_pow_mul volume 4)).add
      (r.integrable_pow_mul volume 4)).congr
    exact .of_forall fun x => by simp only [Pi.add_apply, A, Real.norm_eq_abs]
  refine ⟨Cp+Cq+Cr, ∫ x, A x, by positivity, integral_nonneg (fun x => by dsimp [A]; positivity),
    fun T hT => ?_⟩
  have hT₂ : 1 ≤ T^2 := by nlinarith
  have habs (a b c : ℝ) : |a + b/T + c/T^2| ≤ |a|+|b|+|c| := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · rw [abs_div, abs_of_nonneg (zero_le_one.trans hT)]
      exact add_le_add_right (div_le_self (abs_nonneg _) hT) _
    · rw [abs_div, abs_of_nonneg (zero_le_one.trans hT₂)]
      exact div_le_self (abs_nonneg _) hT₂
  constructor
  · intro x y
    rw [linearComparator_apply, linearComparator_apply, show
      p x + q x/T + r x/T^2 - (p y + q y/T + r y/T^2) =
      (p x-p y) + (q x-q y)/T + (r x-r y)/T^2 by ring]
    exact (habs _ _ _).trans
      ((add_le_add (add_le_add (hp x y) (hq x y)) (hr x y)).trans_eq (by ring))
  · refine integral_mono (by
      simpa only [Real.norm_eq_abs] using (linearComparator p q r T).integrable_pow_mul volume 4)
      hA (fun x => ?_)
    rw [linearComparator_apply]
    calc
      _ ≤ ‖x‖^4 * (|p x|+|q x|+|r x|) := mul_le_mul_of_nonneg_left (habs _ _ _) (by positivity)
      _ = A x := by dsimp [A]; ring

private theorem smoothSigned_lipschitz_error (κ : V → ℝ) (hκ : Mollifier κ) {ε : ℝ} (hε : 0 < ε)
    (f : 𝓢(V, ℝ)) {C : ℝ} (hC : 0 ≤ C) (hLip : ∀ x y, |f x - f y| ≤ C * ‖x-y‖)
    (x : V) :
    |smoothSigned (dimV (V := V)) κ ε f x - f x| ≤ C*ε := by
  let k := smoothKernel (dimV (V := V)) κ ε
  have hk := kernel_integrable κ hκ hε
  have hkt : Integrable (fun y => k (x-y)) := hk.comp_sub_left x
  have hkt₁ : (∫ y, k (x-y)) = 1 :=
    (integral_sub_left_eq_self k volume x).trans (kernel_integral κ hκ hε)
  have hkb (y : V) : 0 ≤ k y := kernel_nonneg κ hκ hε y
  have hf : Integrable (fun y => k (x-y) * f y) := by
    have hbound (y : V) : ‖f y‖ ≤ (SchwartzMap.seminorm ℝ 0 0) f :=
      SchwartzMap.norm_le_seminorm ℝ f y
    refine (hkt.mul_const ((SchwartzMap.seminorm ℝ 0 0) f)).mono ?_ (.of_forall fun y => ?_)
    · exact ((kernel_continuous κ hκ ε).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        f.continuous.aestronglyMeasurable
    · rw [norm_mul, show ‖k (x-y)‖ = k (x-y) from abs_of_nonneg (hkb _),
        show ‖k (x-y) * (SchwartzMap.seminorm ℝ 0 0) f‖ =
          k (x-y) * (SchwartzMap.seminorm ℝ 0 0) f from abs_of_nonneg (mul_nonneg (hkb _) (apply_nonneg _ _))]
      exact mul_le_mul_of_nonneg_left (hbound y) (hkb _)
  have hx : (∫ y, k (x-y) * f x) = f x := by rw [integral_mul_const, hkt₁, one_mul]
  change |(∫ y, k (x-y) * f y) - f x| ≤ _
  rw [← hx, ← integral_sub hf (hkt.mul_const (f x)), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hupper (y : V) : ‖k (x-y)*f y - k (x-y)*f x‖ ≤ (C*ε)*k (x-y) := by
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hkb _), Real.norm_eq_abs]
    by_cases hy : ‖x-y‖ ≤ ε
    · rw [mul_comm (C*ε)]
      apply mul_le_mul_of_nonneg_left _ (hkb _)
      exact ((abs_sub_comm (f y) (f x)).le.trans (hLip x y)).trans
        (mul_le_mul_of_nonneg_left hy hC)
    · simp [k, kernel_support_bound κ hκ hε (lt_of_not_ge hy)]
  have hi := (hf.sub (hkt.mul_const (f x))).norm
  exact (integral_mono hi (hkt.const_mul _) hupper).trans_eq (by rw [integral_const_mul, hkt₁, mul_one])


private theorem volume_closedBall_sqrt_le [Nontrivial V] (hn : dimV (V := V) ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T →
      volume.real (Metric.closedBall (0 : V) (Real.sqrt T)) ≤ C*T := by
  let A := (√Real.pi ^ dimV (V := V) /
    Real.Gamma (dimV (V := V) / 2 + 1))
  refine ⟨(ENNReal.ofReal A).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro T hT
  have hR : 1 ≤ Real.sqrt T := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hT
  have hpow : Real.sqrt T ^ dimV (V := V) ≤ T := by
    exact (pow_le_pow_right₀ hR hn).trans_eq (Real.sq_sqrt (zero_le_one.trans hT))
  rw [measureReal_def, InnerProductSpace.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_right hpow ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)

private theorem integrate_local_and_tail [Nontrivial V] {C₀ C A T : ℝ}
    (hT : 1 ≤ T) (hC₀ : 0 ≤ C₀)
    (hvol : volume.real (Metric.closedBall (0 : V) (Real.sqrt T)) ≤ C*T)
    (f : V → ℝ) (hf : Integrable f) (hw : Integrable (fun x => ‖x‖^4 * |f x|))
    (hlocal : ∀ x, |f x| ≤ C₀/T^3) (htail : (∫ x, ‖x‖^4 * |f x|) ≤ A) :
    (∫ x, |f x|) ≤ (C*C₀+A)/T^2 := by
  let S := Metric.closedBall (0 : V) (Real.sqrt T)
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hlocal' : (∫ x in S, |f x|) ≤ C*C₀/T^2 := by
    calc
      _ ≤ ∫ _ in S, C₀/T^3 := by
        exact integral_mono hf.abs.integrableOn
          (integrableOn_const (measure_closedBall_lt_top.ne)) hlocal
      _ = volume.real S * (C₀/T^3) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ (C*T) * (C₀/T^3) :=
        mul_le_mul_of_nonneg_right hvol (by positivity)
      _ = _ := by field_simp
  have htail' : (∫ x in Sᶜ, |f x|) ≤ A/T^2 := by
    have hp (x : V) (hx : x ∈ Sᶜ) : T^2 ≤ ‖x‖^4 := by
      have hx' : Real.sqrt T ≤ ‖x‖ := le_of_lt
        (lt_of_not_ge (fun h => hx (by simpa [S, Metric.mem_closedBall, dist_zero_right] using h)))
      have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx' 4
      rwa [show (Real.sqrt T)^4 = T^2 by
        rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hT0.le]] at hp
    have hbound : (∫ x in Sᶜ, |f x|) ≤ ∫ x in Sᶜ, (‖x‖^4 * |f x|)/T^2 := by
      apply setIntegral_mono_on hf.abs.integrableOn (hw.div_const _).integrableOn hS.compl
      intro x hx
      exact (le_div_iff₀ (pow_pos hT0 _)).2
        (by simpa only [mul_comm |f x|] using mul_le_mul_of_nonneg_right (hp x hx) (abs_nonneg _))
    rw [integral_div] at hbound
    refine hbound.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact (setIntegral_le_integral hw (.of_forall fun _ => by positivity)).trans htail
  rw [← integral_add_compl hS hf.abs]
  exact (add_le_add hlocal' htail').trans_eq (by ring)

private def correctionSchwartz (p : 𝓢(V, ℝ)) (K : ℝ) : 𝓢(V, ℝ) :=
  c • Δ p + K • Δ (Δ p)

private def nextCorrectionSchwartz (p : 𝓢(V, ℝ)) (K a₄ l₆ : ℝ) : 𝓢(V, ℝ) :=
  a₄ • Δ (Δ p) + (l₆+c*K) • Δ (Δ (Δ p)) +
    (K^2/2) • Δ (Δ (Δ (Δ p)))

omit [MeasurableSpace V] [BorelSpace V] in
private theorem coe_correctionSchwartz (p : 𝓢(V, ℝ)) (K : ℝ) :
    (correctionSchwartz p K : V → ℝ) = correction p K := by
  funext x
  simp only [correctionSchwartz, correction, add_apply, smul_apply,
    smul_eq_mul, coe_real_laplacian]

omit [MeasurableSpace V] [BorelSpace V] in
private theorem coe_nextCorrectionSchwartz (p : 𝓢(V, ℝ)) (K a₄ l₆ : ℝ) :
    (nextCorrectionSchwartz p K a₄ l₆ : V → ℝ) = nextCorrection p K a₄ l₆ := by
  funext x
  simp only [nextCorrectionSchwartz, nextCorrection, add_apply, smul_apply,
    smul_eq_mul, coe_real_laplacian]

private theorem e2_transfer_core [Nontrivial V] (L : ModeData) (κ : V → ℝ) (hκ : Mollifier κ)
    (p : 𝓢(V, ℝ)) (m : ℝ → Measure V) (hm : ∀ T, IsProbabilityMeasure (m T))
    (hn : dimV (V := V) ≤ 2)
    (A : ℝ) (hA : 0 ≤ A)
    (hmom : ∀ T : ℝ, 1 ≤ T → Integrable (fun x : V => ‖x‖^4) (m T) ∧
      (∫ x : V, ‖x‖^4 ∂m T) ≤ A)
    (hE1 : E1DensityError (dimV (V := V)) κ p m L) :
    E2TransferOn (dimV (V := V)) κ p m L.K := by
  let q := correctionSchwartz p L.K
  let r := nextCorrectionSchwartz p L.K L.a₄ L.l₆
  let a := linearComparator p q r
  have ha (T : ℝ) : (a T : V → ℝ) = approxTwo p L.K L.a₄ L.l₆ T := by
    funext x
    rw [show a T x = _ from linearComparator_apply p q r T x]
    simp only [q, r, coe_correctionSchwartz, coe_nextCorrectionSchwartz, approxTwo, approx]
  obtain ⟨C, D, hC, hD, hunif⟩ := linearComparator_uniform p q r
  obtain ⟨E, hE, hvol⟩ := volume_closedBall_sqrt_le hn
  obtain ⟨B, T₀, hB, hT₀, hdensity⟩ := hE1
  let R := ∫ x, |r x|
  have hR : 0 ≤ R := integral_nonneg (fun _ => abs_nonneg _)
  refine ⟨E*(B+C) + (16*(1+A)+D) + R, T₀, by positivity, hT₀, ?_⟩
  intro T hT
  have hT1 := hT₀.trans hT
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  let ε := (T^3)⁻¹
  have hε : 0 < ε := inv_pos.mpr (pow_pos hT0 _)
  have hε₁ : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hT1)
  let := hm T
  let s := smoothProb (dimV (V := V)) κ ε (m T)
  obtain ⟨hs₀, hs, hsw, hsw'⟩ := smoothProb_moment κ hκ hε hε₁ (m T) (hmom T hT1).1
  let f : V → ℝ := fun x => s x - a T x
  have hf : Integrable f := hs.sub (a T).integrable
  have hlip := (hunif T hT1).1
  have hlocal (x : V) : |f x| ≤ (B+C)/T^3 := by
    have h1 := hdensity T hT x
    rw [← ha] at h1
    have h2 := smoothSigned_lipschitz_error κ hκ hε (a T) hC hlip x
    calc
      _ ≤ |s x - smoothSigned (dimV (V := V)) κ ε (a T) x| +
          |smoothSigned (dimV (V := V)) κ ε (a T) x - a T x| := by
        exact abs_sub_le _ _ _
      _ ≤ B/T^3 + C*ε := add_le_add h1 h2
      _ = _ := by dsimp [ε]; ring
  have haw : Integrable (fun x : V => ‖x‖^4 * |a T x|) := by
    simpa only [Real.norm_eq_abs] using (a T).integrable_pow_mul volume 4
  have hwt (x : V) : ‖x‖^4*|f x| ≤ ‖x‖^4*s x + ‖x‖^4*|a T x| := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hs₀ x)])) (by positivity)
  have hw : Integrable (fun x : V => ‖x‖^4 * |f x|) :=
    (hsw.add haw).mono_nonneg ((continuous_norm.pow 4).aestronglyMeasurable.mul hf.abs.aestronglyMeasurable)
      (.of_forall fun _ => by positivity) (.of_forall hwt)
  have htail : (∫ x, ‖x‖^4 * |f x|) ≤ 16*(1+A)+D := by
    refine (integral_mono hw (hsw.add haw) hwt).trans ?_
    rw [integral_add' hsw haw]
    exact add_le_add (hsw'.trans (by linarith [(hmom T hT1).2])) (hunif T hT1).2
  have hfL1 := integrate_local_and_tail hT1 (by positivity : 0 ≤ B+C)
    (hvol T hT1) f hf hw hlocal htail
  have heq : (fun x => s x - approx p L.K T x) = fun x => f x + r x / T^2 := by
    funext x
    change s x - approx p L.K T x = (s x-a T x) + r x/T^2
    rw [congrFun (ha T)]
    simp only [r, coe_nextCorrectionSchwartz, approxTwo]
    ring
  have hr := (r.integrable (μ := (volume : Measure V))).div_const (T^2)
  change Integrable (fun x => s x - approx p L.K T x) ∧
    (∫ x, |s x - approx p L.K T x|) ≤ _
  refine ⟨heq.symm ▸ hf.add hr, ?_⟩
  have heq' : (fun x => |s x - approx p L.K T x|) = fun x => |f x + r x/T^2| :=
    funext fun x => congrArg abs (congrFun heq x)
  rw [heq']
  refine (integral_mono (hf.add hr).abs (hf.abs.add hr.abs)
    (fun x => abs_add_le _ _)).trans ?_
  rw [integral_add' hf.abs hr.abs]
  change (∫ x, |f x|) + (∫ x, |r x / T^2|) ≤ _
  simp only [abs_div, abs_of_nonneg (sq_nonneg T), integral_div]
  exact (add_le_add_left hfL1 (R/T^2)).trans_eq (by ring)

end SpatialSmoothing

/-- The one-term signed comparator has an order-`T⁻²` smoothed `L¹` error. -/
theorem e2_of_e1Smoothing (L : ModeData) (hL : E1SmoothingRemaining L) :
    E2 L ⟨unitMollifier, unitMollifier⟩ := by
  refine ⟨ginInf_E2SubGaussian, ?_, ?_⟩
  · have hn : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
    have h := hL.1
    rw [← hn, ← normalDensity_planar] at h ⊢
    exact e2_transfer_core L unitMollifier mollifier_unitMollifier normalDensity
      scaledLaw scaledLaw_probability (by change Module.finrank ℝ ℂ ≤ 2; rw [hn])
      12 (by norm_num) (fun _ => planar_fourth_moment) h
  · intro e he
    have hn : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    have h := hL.2 e he
    rw [← hn, ← normalDensity_real] at h ⊢
    refine e2_transfer_core L unitMollifier mollifier_unitMollifier normalDensity
      (scaledDirLaw e) (scaledDirLaw_probability e)
      (by change Module.finrank ℝ ℝ ≤ 2; rw [hn]; decide) 3 (by norm_num) (fun T hT => ?_) h
    have hpow (x : ℝ) : ‖x‖^4 = x^4 := by
      rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]
    simpa only [hpow] using projected_fourth_moment e he hT

/-- E1 and E2 use the very same integrated Ginibre mode and the two unit mollifiers. -/
theorem ginInf_E1_E2 :
    ∃ L u, F2 L u ∧ F3Real fibreData L ∧ E1 L ⟨unitMollifier, unitMollifier⟩ ∧
      E2 L ⟨unitMollifier, unitMollifier⟩ := by
  obtain ⟨L, u, h₂, h₃, h₁⟩ := ginInf_E1
  exact ⟨L, u, h₂, h₃, h₁, e2_of_e1Smoothing L ((E1_with_unitMollifiers_iff L).1 h₁).2⟩

end Ginibre.Fluct.T2
