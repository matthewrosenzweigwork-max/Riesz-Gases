import Ginibre.Fluct.T2Smoothing
import Ginibre.Fluct.T2Assembly
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Removal of smoothing for the one-time Ginibre weak correction. -/
noncomputable section

namespace Ginibre.Fluct.T2

open MeasureTheory ProbabilityTheory Set Filter Laplacian
open Ginibre.Fluct.T2.Core
open scoped NNReal ENNReal Topology RealInnerProductSpace SchwartzMap

open private kernel_integral kernel_integrable kernel_nonneg kernel_continuous
  kernel_support_bound schwartz_lipschitz_bound correctionSchwartz coe_correctionSchwartz
  scaledLaw_probability scaledDirLaw_probability from Ginibre.Fluct.T2Smoothing
open private diffusion_pos normalDensity normalDensity_real normalDensity_planar
  from Ginibre.Fluct.T2FourierRemainder

section SmoothedTests

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private abbrev dimSpace := Module.finrank ℝ V

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
private theorem bounded_mul_integrable {m : Measure V} {k g : V → ℝ} (hk : Integrable k m)
    (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hgb : ∀ x, |g x| ≤ B) :
    Integrable (fun x => g x * k x) m :=
  (hk.norm.const_mul B).mono (hg.aestronglyMeasurable.mul hk.aestronglyMeasurable)
    (.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs (B * ‖k x‖),
        abs_of_nonneg (mul_nonneg hB (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hgb x) (norm_nonneg _))

private theorem smooth_test_eq (κ : V → ℝ) (hκ : Mollifier κ)
    {ε : ℝ} (hε : 0 < ε) (m : Measure V) [IsProbabilityMeasure m]
    (g : V → ℝ) (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hgb : ∀ x, |g x| ≤ B) :
    (∫ x, g x * smoothProb (dimSpace (V := V)) κ ε m x) =
      (∫ y, (∫ x, g x * smoothKernel (dimSpace (V := V)) κ ε (x-y)) ∂m) ∧
      Integrable (fun y => ∫ x, g x * smoothKernel (dimSpace (V := V)) κ ε (x-y)) m := by
  let k := smoothKernel (dimSpace (V := V)) κ ε
  let H : V × V → ℝ := fun p => g p.2 * k (p.2-p.1)
  have hk := kernel_integrable κ hκ hε
  have hk₀ (x : V) : 0 ≤ k x := kernel_nonneg κ hκ hε x
  have hHI : Integrable H (m.prod volume) := by
    have hmeas : Measurable H :=
      (hg.comp measurable_snd).mul ((kernel_continuous κ hκ ε).measurable.comp
        (measurable_snd.sub measurable_fst))
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).2
    refine ⟨.of_forall fun y => bounded_mul_integrable (hk.comp_sub_right y) hg hB hgb, ?_⟩
    apply (integrable_const B : Integrable (fun _ : V => B) m).mono_nonneg
      hmeas.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      (.of_forall fun _ => integral_nonneg (fun _ => norm_nonneg _))
    refine .of_forall fun y => ?_
    have hkt := hk.comp_sub_right y
    calc
      _ ≤ ∫ x, B*k (x-y) := by
        refine integral_mono (bounded_mul_integrable hkt hg hB hgb).norm
          (hkt.const_mul _) (fun x => ?_)
        change ‖g x * k (x-y)‖ ≤ _
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hk₀ _)]
        exact mul_le_mul_of_nonneg_right (hgb x) (hk₀ _)
      _ = B := by
        rw [integral_const_mul, integral_sub_right_eq_self k y, kernel_integral κ hκ hε, mul_one]
  refine ⟨?_, hHI.integral_prod_left⟩
  calc
    _ = ∫ x, ∫ y, H (y,x) ∂m := integral_congr_ae (.of_forall fun x => (integral_const_mul _ _).symm)
    _ = _ := (integral_integral_swap hHI).symm

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
private theorem bounded_test_L1 (m : Measure V) (g f : V → ℝ) (hg : Measurable g)
    {B : ℝ} (hB : 0 ≤ B) (hgb : ∀ x, |g x| ≤ B) (hf : Integrable f m) :
    |∫ x, g x * f x ∂m| ≤ B * ∫ x, |f x| ∂m := by
  refine (norm_integral_le_integral_norm (fun x => g x * f x) (μ := m)).trans ?_
  have hi := bounded_mul_integrable hf hg hB hgb
  calc
    _ ≤ ∫ x, B * ‖f x‖ ∂m :=
      integral_mono hi.norm (hf.norm.const_mul _) (fun x => by
        rw [norm_mul, Real.norm_eq_abs (g x)]
        exact mul_le_mul_of_nonneg_right (hgb x) (norm_nonneg _))
    _ = _ := by simp only [integral_const_mul, Real.norm_eq_abs]

private theorem smooth_lipschitz_test_error (κ : V → ℝ) (hκ : Mollifier κ)
    {ε : ℝ} (hε : 0 < ε) (m : Measure V) [IsProbabilityMeasure m]
    (g : V → ℝ) (hg : Measurable g) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hgb : ∀ x, |g x| ≤ B) (hgl : ∀ x y, |g x-g y| ≤ C*‖x-y‖) :
    |(∫ y, g y ∂m) - ∫ x, g x * smoothProb (dimSpace (V := V)) κ ε m x| ≤ C*ε := by
  let k := smoothKernel (dimSpace (V := V)) κ ε
  have hk := kernel_integrable κ hκ hε
  have hk₀ (x : V) : 0 ≤ k x := kernel_nonneg κ hκ hε x
  let U (y : V) := ∫ x, g x * k (x-y)
  have hU (y : V) : |g y - U y| ≤ C*ε := by
    have hkt : Integrable (fun x => k (x-y)) := hk.comp_sub_right y
    have hi := bounded_mul_integrable hkt hg hB hgb
    have hI : (∫ x, k (x-y)) = 1 :=
      (integral_sub_right_eq_self k y).trans (kernel_integral κ hκ hε)
    have hEq : g y = ∫ x, g y * k (x-y) := by rw [integral_const_mul, hI, mul_one]
    unfold U
    rw [hEq, ← integral_sub (hkt.const_mul _) hi, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ x, (C*ε)*k (x-y) := by
        refine integral_mono ((hkt.const_mul _).sub hi).norm (hkt.const_mul _) (fun x => ?_)
        rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hk₀ _)]
        by_cases hx : ‖x-y‖ ≤ ε
        · rw [abs_sub_comm]
          exact mul_le_mul_of_nonneg_right ((hgl x y).trans (mul_le_mul_of_nonneg_left hx hC)) (hk₀ _)
        · simp [k, kernel_support_bound κ hκ hε (lt_of_not_ge hx)]
      _ = _ := by rw [integral_const_mul, hI, mul_one]
  have hgI : Integrable g m :=
    (integrable_const B).mono hg.aestronglyMeasurable
      (.of_forall fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg hB] using hgb x)
  obtain ⟨hEq, hUI⟩ := smooth_test_eq κ hκ hε m g hg hB hgb
  rw [hEq, ← integral_sub hgI hUI, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact (integral_mono (hgI.sub hUI).norm (integrable_const (C*ε)) (fun y => hU y)).trans_eq
    (by simp)

end SmoothedTests

private abbrev gaussianS : SchwartzMap ℝ ℝ := normalDensity

private def diffSchwartz (f : SchwartzMap ℝ ℝ) : SchwartzMap ℝ ℝ :=
  SchwartzMap.derivCLM ℝ ℝ f

private theorem diffSchwartz_apply (f : SchwartzMap ℝ ℝ) (x : ℝ) :
    diffSchwartz f x = deriv f x := SchwartzMap.derivCLM_apply ℝ f x

private def gaussianDeriv : ℕ → SchwartzMap ℝ ℝ
  | 0 => gaussianS
  | n+1 => diffSchwartz (gaussianDeriv n)

private theorem coe_gaussianDeriv (n : ℕ) : (gaussianDeriv n : ℝ → ℝ) = iteratedDeriv n gD := by
  induction n with
  | zero => simpa [gaussianDeriv] using normalDensity_real
  | succ n ih =>
    funext x
    rw [gaussianDeriv, diffSchwartz_apply, ih, iteratedDeriv_succ]

private theorem integral_Iic_diffSchwartz (f : SchwartzMap ℝ ℝ) (x : ℝ) :
    (∫ y in Iic x, diffSchwartz f y) = f x := by
  simpa only [sub_zero] using integral_Iic_of_hasDerivAt_of_tendsto'
    (fun y _ => (diffSchwartz_apply f y).symm ▸ f.hasDerivAt y)
    (diffSchwartz f).integrable.integrableOn
    (f.tendsto_cocompact.mono_left atBot_le_cocompact)

private theorem varianceNN_ne_zero : varianceNN ≠ 0 := by
  apply ne_of_gt
  exact Real.toNNReal_pos.mpr diffusion_pos

private theorem integral_gaussianS : (∫ x, gaussianS x) = 1 := by
  rw [normalDensity_real]
  exact integral_gaussianPDFReal_eq_one _ varianceNN_ne_zero

private theorem integral_gD_Iic (x : ℝ) : (∫ y in Iic x, gD y) = GD x := by
  rw [GD, measureReal_def, gaussianReal_apply_eq_integral _ varianceNN_ne_zero,
    ENNReal.toReal_ofReal]
  · rfl
  · exact integral_nonneg (fun y => gaussianPDFReal_nonneg 0 varianceNN y)

private theorem correction_real (K : ℝ) (x : ℝ) :
    correction gD K x = c * gaussianDeriv 2 x + K * gaussianDeriv 4 x := by
  simp only [correction, InnerProductSpace.laplacian_eq_iteratedDeriv_real, coe_gaussianDeriv]
  have h : (Δ gD : ℝ → ℝ) = iteratedDeriv 2 gD :=
    funext fun y => InnerProductSpace.laplacian_eq_iteratedDeriv_real gD
  rw [h]
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

private def corrCDFSchwartz (K : ℝ) : SchwartzMap ℝ ℝ :=
  c • gaussianDeriv 1 + K • gaussianDeriv 3

private theorem coe_corrCDFSchwartz (K : ℝ) : (corrCDFSchwartz K : ℝ → ℝ) = corrCDF K := by
  funext x
  simp only [corrCDFSchwartz, corrCDF, add_apply, smul_apply, smul_eq_mul,
    coe_gaussianDeriv, iteratedDeriv_one]

private theorem integral_approx_Iic (K T x : ℝ) :
    (∫ y in Iic x, approx gD K T y) = GD x + corrCDF K x / T := by
  have hI : Integrable (fun y => c * gaussianDeriv 2 y + K * gaussianDeriv 4 y) :=
    ((gaussianDeriv 2).integrable.const_mul c).add ((gaussianDeriv 4).integrable.const_mul K)
  have hG : Integrable gD := normalDensity_real ▸ gaussianS.integrable
  simp only [approx, correction_real]
  rw [integral_add hG.integrableOn (hI.div_const T).integrableOn, integral_gD_Iic, integral_div,
    integral_add ((gaussianDeriv 2).integrable.const_mul c).integrableOn
      ((gaussianDeriv 4).integrable.const_mul K).integrableOn, integral_const_mul, integral_const_mul]
  rw [show gaussianDeriv 2 = diffSchwartz (gaussianDeriv 1) by rfl, integral_Iic_diffSchwartz,
    show gaussianDeriv 4 = diffSchwartz (gaussianDeriv 3) by rfl, integral_Iic_diffSchwartz]
  simp only [corrCDF, coe_gaussianDeriv, iteratedDeriv_one]

private theorem c_pos_weakCorrection : 0 < c :=
  c_pos_iff_finiteInverseRateMoment.mpr ginInf_offset.1

/-- The first CDF correction has strictly positive sup norm at every real quartic coefficient. -/
theorem corrCDF_lead_pos (K : ℝ) :
    BddAbove (Set.range (fun x => |corrCDF K x|)) ∧ 0 < lead K := by
  let f := corrCDFSchwartz K
  have hB : BddAbove (Set.range (fun x => |corrCDF K x|)) :=
    ⟨(SchwartzMap.seminorm ℝ 0 0) f, by
      rintro _ ⟨x, rfl⟩
      simpa only [Real.norm_eq_abs, f, coe_corrCDFSchwartz] using
        SchwartzMap.norm_le_seminorm ℝ f x⟩
  refine ⟨hB, ?_⟩
  suffices h : ∃ x, corrCDF K x ≠ 0 by
    obtain ⟨x, hx⟩ := h
    exact (abs_pos.mpr hx).trans_le (le_csSup hB ⟨x, rfl⟩)
  by_contra! hz
  let F : SchwartzMap ℝ ℝ := c • gaussianS + K • gaussianDeriv 2
  have hD : diffSchwartz F = f := by
    change SchwartzMap.derivCLM ℝ ℝ (c • gaussianS + K • gaussianDeriv 2) = _
    rw [map_add, map_smul, map_smul]
    rfl
  have hh (x : ℝ) : F x = 0 := by
    rw [← integral_Iic_diffSchwartz, hD]
    simp only [f, coe_corrCDFSchwartz, hz, integral_zero]
  have h2 : (∫ x, gaussianDeriv 2 x) = 0 := by
    apply integral_eq_zero_of_hasDerivAt_of_integrable
      (f := (gaussianDeriv 1 : ℝ → ℝ))
    · intro x
      exact (diffSchwartz_apply (gaussianDeriv 1) x).symm ▸ (gaussianDeriv 1).hasDerivAt x
    · exact (gaussianDeriv 2).integrable
    · exact (gaussianDeriv 1).integrable
  have hzI : (∫ x, F x) = 0 := by simp only [hh, integral_zero]
  simp only [F, add_apply, smul_apply, smul_eq_mul] at hzI
  rw [integral_add (gaussianS.integrable.const_mul c) ((gaussianDeriv 2).integrable.const_mul K),
    integral_const_mul, integral_const_mul, integral_gaussianS, h2, mul_one, mul_zero, add_zero] at hzI
  exact c_pos_weakCorrection.ne' hzI


section TransferEstimates

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem integral_bounded_test_diff (s p g : V → ℝ) (hg : Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (hgb : ∀ x, |g x| ≤ C)
    (hp : Integrable p) (hd : Integrable (fun x => s x - p x)) :
    |(∫ x, g x * s x) - ∫ x, g x * p x| ≤ C * ∫ x, |s x - p x| := by
  have hs : Integrable s := (hd.add hp).congr (.of_forall fun x => sub_add_cancel _ _)
  rw [← integral_sub (bounded_mul_integrable hs hg hC hgb) (bounded_mul_integrable hp hg hC hgb)]
  simpa only [mul_sub] using bounded_test_L1 volume g (fun x => s x-p x) hg hC hgb hd

private theorem indicator_ray_abs_le (x y : ℝ) : |(Iic x).indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
  by_cases h : y ∈ Iic x <;> simp [h]

private theorem integral_Iic_diff_le (s p : ℝ → ℝ) (x : ℝ) (hp : Integrable p)
    (hd : Integrable (fun y => s y - p y)) :
    |(∫ y in Iic x, s y) - (∫ y in Iic x, p y)| ≤ ∫ y, |s y - p y| := by
  let g := (Iic x).indicator (fun _ => (1 : ℝ))
  have hEq (f : ℝ → ℝ) : (fun y => g y * f y) = (Iic x).indicator f := by
    funext y
    by_cases h : y ∈ Iic x <;> simp [g, h]
  have h := integral_bounded_test_diff s p g (measurable_const.indicator measurableSet_Iic)
    zero_le_one (indicator_ray_abs_le x) hp hd
  rwa [hEq s, hEq p, integral_indicator measurableSet_Iic, integral_indicator measurableSet_Iic,
    one_mul] at h

end TransferEstimates

private theorem smooth_ray_sandwich (κ : ℝ → ℝ) (hκ : Mollifier κ)
    {ε : ℝ} (hε : 0 < ε) (m : Measure ℝ) [IsProbabilityMeasure m] (x : ℝ) :
    let s := smoothProb 1 κ ε m
    (∫ z in Iic (x-ε), s z) ≤ m.real (Iic x) ∧
      m.real (Iic x) ≤ ∫ z in Iic (x+ε), s z := by
  let k := smoothKernel 1 κ ε
  let I (a : ℝ) := (Iic a).indicator (fun _ => (1 : ℝ))
  have hn : dimSpace (V := ℝ) = 1 := Module.finrank_self ℝ
  have hk : Integrable k := by simpa only [hn] using kernel_integrable κ hκ hε
  have hk₀ (z : ℝ) : 0 ≤ k z := by simpa only [hn] using kernel_nonneg κ hκ hε z
  have hw {z : ℝ} (hz : ε < |z|) : k z = 0 := by
    simpa only [hn] using kernel_support_bound κ hκ hε (x := z) hz
  have hI (a : ℝ) : Measurable (I a) := measurable_const.indicator measurableSet_Iic
  have hI₀ (a z : ℝ) : 0 ≤ I a z := indicator_nonneg (fun _ _ => zero_le_one) _
  have hI₁ (a z : ℝ) : I a z ≤ 1 := (le_abs_self _).trans (indicator_ray_abs_le a z)
  let J (a y : ℝ) := ∫ z, I a z * k (z-y)
  have hEq (a : ℝ) :
      (∫ z in Iic a, smoothProb 1 κ ε m z) = ∫ y, J a y ∂m := by
    obtain ⟨he, _⟩ := smooth_test_eq κ hκ hε m (I a) (hI a) zero_le_one (indicator_ray_abs_le a)
    have eq : (fun z => I a z * smoothProb 1 κ ε m z) =
        (Iic a).indicator (smoothProb 1 κ ε m) := by
      funext z
      by_cases h : z ∈ Iic a <;> simp [I, h]
    rw [hn, eq, integral_indicator measurableSet_Iic] at he
    exact he
  have hJ (a : ℝ) : Integrable (J a) m := by
    simpa only [hn] using (smooth_test_eq κ hκ hε m (I a) (hI a)
      zero_le_one (indicator_ray_abs_le a)).2
  have hy (y : ℝ) : (∫ z, k (z-y)) = 1 := by
    rw [integral_sub_right_eq_self k y]
    simpa only [hn] using kernel_integral κ hκ hε
  have hconst (y : ℝ) : I x y = ∫ z, I x y * k (z-y) := by
    rw [integral_const_mul, hy, mul_one]
  have hJb (a y : ℝ) : Integrable (fun z => I a z * k (z-y)) :=
    bounded_mul_integrable (hk.comp_sub_right _) (hI a) zero_le_one (indicator_ray_abs_le a)
  have hray : Integrable (I x) m := (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  change (∫ z in Iic (x-ε), smoothProb 1 κ ε m z) ≤ _ ∧
    _ ≤ ∫ z in Iic (x+ε), smoothProb 1 κ ε m z
  rw [hEq, hEq, ← integral_indicator_one measurableSet_Iic]
  change (∫ y, J (x-ε) y ∂m) ≤ (∫ y, I x y ∂m) ∧
    (∫ y, I x y ∂m) ≤ (∫ y, J (x+ε) y ∂m)
  constructor
  · refine integral_mono (hJ _) hray (fun y => ?_)
    rw [hconst]
    refine integral_mono (hJb _ _) ((hk.comp_sub_right y).const_mul _) (fun z => ?_)
    by_cases h : ε < |z-y|
    · simp only [hw h, mul_zero, le_refl]
    · apply mul_le_mul_of_nonneg_right _ (hk₀ _)
      by_cases hz : z ≤ x-ε
      · have hxy : y ≤ x := by linarith [(abs_le.mp (le_of_not_gt h)).1]
        simp [I, hz, hxy]
      · simpa [I, hz] using hI₀ x y
  · refine integral_mono hray (hJ _) (fun y => ?_)
    rw [hconst]
    refine integral_mono ((hk.comp_sub_right y).const_mul _) (hJb _ _) (fun z => ?_)
    by_cases h : ε < |z-y|
    · simp only [hw h, mul_zero, le_refl]
    · apply mul_le_mul_of_nonneg_right _ (hk₀ _)
      by_cases hxy : y ≤ x
      · have hz : z ≤ x+ε := by linarith [(abs_le.mp (le_of_not_gt h)).2]
        simp [I, hz, hxy]
      · simpa [I, hxy] using hI₀ (x+ε) z

private theorem signed_ray_increment (p : ℝ → ℝ) (hp : Integrable p)
    {M a b : ℝ} (hab : a ≤ b) (hb : ∀ z, |p z| ≤ M) :
    |(∫ z in Iic b, p z) - (∫ z in Iic a, p z)| ≤ M*(b-a) := by
  have hU : Iic a ∪ Ioc a b = Iic b := by
    ext z
    simp only [mem_union, mem_Iic, mem_Ioc]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact h.trans hab
      · exact h
    · intro h
      by_cases hz : z ≤ a
      · exact Or.inl hz
      · exact Or.inr ⟨lt_of_not_ge hz, h⟩
  have hdis : Disjoint (Iic a) (Ioc a b) := by
    exact Set.disjoint_left.mpr (fun _ h1 h2 => (not_lt_of_ge h1) h2.1)
  rw [← hU, setIntegral_union hdis measurableSet_Ioc hp.integrableOn hp.integrableOn,
    add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ _ in Ioc a b, M :=
      integral_mono hp.norm.integrableOn
        (integrableOn_const (measure_Ioc_lt_top.ne)) (fun z => hb z)
    _ = _ := by rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul, mul_comm]

private theorem desmooth_ray (κ : ℝ → ℝ) (hκ : Mollifier κ)
    {ε : ℝ} (hε : 0 < ε) (m : Measure ℝ) [IsProbabilityMeasure m]
    (p : ℝ → ℝ) (hp : Integrable p) {M E : ℝ}
    (hb : ∀ z, |p z| ≤ M)
    (hd : Integrable (fun z => smoothProb 1 κ ε m z - p z))
    (he : (∫ z, |smoothProb 1 κ ε m z - p z|) ≤ E) (x : ℝ) :
    |m.real (Iic x) - (∫ z in Iic x, p z)| ≤ E + M*ε := by
  have ⟨hl, hu⟩ := smooth_ray_sandwich κ hκ hε m x
  have hL := abs_le.mp ((integral_Iic_diff_le _ p (x-ε) hp hd).trans he)
  have hU := abs_le.mp ((integral_Iic_diff_le _ p (x+ε) hp hd).trans he)
  have hLa := abs_le.mp (signed_ray_increment p hp (by linarith : x-ε ≤ x) hb)
  have hUa := abs_le.mp (signed_ray_increment p hp (by linarith : x ≤ x+ε) hb)
  exact abs_le.mpr ⟨by linarith [hL.1, hLa.2], by linarith [hU.2, hUa.2]⟩


open private measurable_disp from Ginibre.Fluct.T2FibreLaw

/-- The real scaled law is the same for all unit directions, including its atoms. -/
theorem scaledDirLaw_eq_direction_one (e : ℂ) (he : ‖e‖ = 1) (T : ℝ) :
    scaledDirLaw e T = scaledDirLaw 1 T := by
  let a : Circle := ⟨star e, mem_sphere_zero_iff_norm.mpr (by simpa using he)⟩
  let r : ℂ → ℂ := fun z => (a : ℂ)*z
  let b : ℂ → ℂ := fun z => (Real.sqrt T)⁻¹ • z
  let p : ℂ → ℝ := inner ℝ (1 : ℂ)
  let q : ℂ → ℝ := inner ℝ e
  have hr : Measurable r := measurable_const.mul measurable_id
  have hb : Measurable b := (continuous_const_smul ((Real.sqrt T)⁻¹)).measurable
  have hp : Measurable p := (continuous_const.inner continuous_id).measurable
  have hq : Measurable q := (continuous_const.inner continuous_id).measurable
  have hi : p ∘ b ∘ r = q ∘ b := by
    funext z
    change inner ℝ (1 : ℂ) ((Real.sqrt T)⁻¹ • (star e*z)) =
      inner ℝ e ((Real.sqrt T)⁻¹ • z)
    rw [real_inner_smul_right, real_inner_smul_right]
    congr 1
    rw [show inner ℝ (1 : ℂ) (star e*z) = (inner ℂ (1 : ℂ) (star e*z)).re from rfl,
      show inner ℝ e z = (inner ℂ e z).re from rfl]
    simp only [RCLike.inner_apply, map_one, mul_one]
    exact congrArg Complex.re (mul_comm (star e) z)
  let m := baseLaw.map (disp T.toNNReal)
  have hs : scaledLaw T = m.map b := (Measure.map_map hb (measurable_disp _)).symm
  change (scaledLaw T).map q = (scaledLaw T).map p
  rw [hs, Measure.map_map hq hb, Measure.map_map hp hb, ← hi]
  change m.map ((p ∘ b) ∘ r) = m.map (p ∘ b)
  rw [← Measure.map_map (hp.comp hb) hr]
  rw [show m.map r = m from ginInf_f1Radial a T.toNNReal]

private def signedApproxSchwartz {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (p : SchwartzMap V ℝ) (K T : ℝ) : SchwartzMap V ℝ :=
  p + T⁻¹ • correctionSchwartz p K

private theorem coe_signedApproxSchwartz {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (p : SchwartzMap V ℝ) (K T : ℝ) :
    (signedApproxSchwartz p K T : V → ℝ) = approx p K T := by
  funext x
  simp only [signedApproxSchwartz, add_apply, smul_apply, smul_eq_mul, coe_correctionSchwartz, approx,
    div_eq_mul_inv, mul_comm]

private theorem signed_approx_uniform {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : SchwartzMap V ℝ) [FiniteDimensional ℝ V] (K : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 1 ≤ T → ∀ x, |approx p K T x| ≤ M := by
  let q := correctionSchwartz p K
  let N₀ := (SchwartzMap.seminorm ℝ 0 0) p
  let N₁ := (SchwartzMap.seminorm ℝ 0 0) q
  have h0 : 0 ≤ N₀ := apply_nonneg _ _
  have h1 : 0 ≤ N₁ := apply_nonneg _ _
  refine ⟨N₀+N₁, by positivity, fun T hT x => ?_⟩
  have hp := SchwartzMap.norm_le_seminorm ℝ p x
  have hq := SchwartzMap.norm_le_seminorm ℝ q x
  rw [Real.norm_eq_abs] at hp hq
  rw [approx, ← coe_correctionSchwartz p K]
  calc
    _ ≤ |p x| + |q x/T| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_div, abs_of_nonneg (zero_le_one.trans hT)]
      exact add_le_add hp ((div_le_self (abs_nonneg _) hT).trans hq)

private theorem uniformCDF_of_transfer (K : ℝ)
    (h : E2TransferOn 1 unitMollifier gD (scaledDirLaw 1) K) : UniformCDF K := by
  obtain ⟨B, T₀, hB, hT₀, herror⟩ := h
  obtain ⟨M, hM, hbound⟩ := signed_approx_uniform gaussianS K
  refine ⟨B+M, T₀, by positivity, zero_lt_one.trans_le hT₀, fun e he T hT x => ?_⟩
  have hT1 := hT₀.trans hT
  have hT0 := zero_lt_one.trans_le hT1
  let ε := (T^3)⁻¹
  have hε : 0 < ε := inv_pos.mpr (pow_pos hT0 _)
  let p := approx gD K T
  have hp : Integrable p := by
    change Integrable (approx gD K T)
    rw [← normalDensity_real, ← coe_signedApproxSchwartz]
    exact (signedApproxSchwartz gaussianS K T).integrable
  let := scaledDirLaw_probability 1 T
  have ⟨hi, hb⟩ := herror T hT
  have hf := desmooth_ray unitMollifier mollifier_unitMollifier hε (scaledDirLaw 1 T) p hp
    (by simpa only [normalDensity_real] using hbound T hT1) hi hb x
  rw [cdfAt, scaledDirLaw_eq_direction_one e he T]
  have hexact : (∫ z in Iic x, p z) = GD x + corrCDF K x/T := integral_approx_Iic K T x
  rw [hexact, ← sub_sub] at hf
  refine hf.trans ?_
  have hm : M*ε ≤ M/T^2 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos hT0 _) (pow_le_pow_right₀ hT1 (by decide : 2 ≤ 3))) hM
  linarith only [hm, add_div B M (T^2)]

/-- Take both suprema after choosing the uniform CDF witnesses. -/
theorem sharpKol_of_uniformCDF (K : ℝ) (hU : UniformCDF K) : SharpKol K := by
  obtain ⟨hBdd, hpos⟩ := corrCDF_lead_pos K
  obtain ⟨B, T₀, hB, hT₀, h⟩ := hU
  refine ⟨hBdd, hpos, B, T₀, hB, hT₀, fun e he T hT => ?_⟩
  have hT0 : 0 < T := hT₀.trans_le hT
  let F (x : ℝ) := |cdfAt e T x-GD x|
  let G (x : ℝ) := |corrCDF K x|
  let R := B/T^2
  have hG (x : ℝ) : G x ≤ lead K := le_csSup hBdd ⟨x, rfl⟩
  have hpt (x : ℝ) : |F x - G x/T| ≤ R := by
    dsimp only [F, G]
    rw [show |corrCDF K x| / T = |corrCDF K x/T| by rw [abs_div, abs_of_pos hT0]]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (h e he T hT x)
  have hF (x : ℝ) : F x ≤ lead K/T+R := by
    linarith [(abs_le.mp (hpt x)).2, div_le_div_of_nonneg_right (hG x) hT0.le]
  have hFbdd : BddAbove (Set.range F) := ⟨_, by rintro _ ⟨x,rfl⟩; exact hF x⟩
  change |sSup (Set.range F) - lead K/T| ≤ R
  apply abs_le.mpr
  constructor
  · have h' : lead K ≤ (sSup (Set.range F)+R)*T := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨x, rfl⟩
      apply (div_le_iff₀ hT0).mp
      have hx := le_csSup hFbdd (show F x ∈ Set.range F from ⟨x,rfl⟩)
      linarith [(abs_le.mp (hpt x)).1]
    linarith [(div_le_iff₀ hT0).2 h']
  · have h' : sSup (Set.range F) ≤ lead K/T+R :=
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨x,rfl⟩; exact hF x)
    linarith

private theorem planarSchwartz_of_transfer (K : ℝ)
    (h : E2TransferOn 2 unitMollifier pD scaledLaw K) : PlanarSchwartz K := by
  intro ψ
  obtain ⟨B, T₀, hB, hT₀, herror⟩ := h
  obtain ⟨C, hC, hlip⟩ := schwartz_lipschitz_bound ψ
  let M := (SchwartzMap.seminorm ℝ 0 0) ψ
  have hM : 0 ≤ M := apply_nonneg _ _
  have hψ (x : ℂ) : |ψ x| ≤ M := SchwartzMap.norm_le_seminorm ℝ ψ x
  refine ⟨C+M*B, T₀, by positivity, zero_lt_one.trans_le hT₀, fun T hT => ?_⟩
  have hT1 := hT₀.trans hT
  have hT0 := zero_lt_one.trans_le hT1
  let ε := (T^3)⁻¹
  have hε : 0 < ε := inv_pos.mpr (pow_pos hT0 _)
  let s := smoothProb 2 unitMollifier ε (scaledLaw T)
  let p := approx pD K T
  have hp : Integrable p := by
    change Integrable (approx pD K T)
    rw [← normalDensity_planar, ← coe_signedApproxSchwartz]
    exact (signedApproxSchwartz (normalDensity : SchwartzMap ℂ ℝ) K T).integrable
  let := scaledLaw_probability T
  have hfirst : |(∫ y, ψ y ∂scaledLaw T) - ∫ x, ψ x * s x| ≤ C*ε := by
    simpa only [dimSpace, Complex.finrank_real_complex] using
      smooth_lipschitz_test_error unitMollifier mollifier_unitMollifier hε (scaledLaw T)
        ψ ψ.continuous.measurable hM hC hψ hlip
  obtain ⟨hi, hb⟩ := herror T hT
  have hsecond := (integral_bounded_test_diff s p ψ ψ.continuous.measurable hM hψ hp hi).trans
    (mul_le_mul_of_nonneg_left hb hM)
  have hc : C*ε ≤ C/T^2 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos hT0 _) (pow_le_pow_right₀ hT1 (by decide : 2 ≤ 3))) hC
  exact (abs_sub_le _ (∫ x, ψ x*s x) _).trans
    ((add_le_add (hfirst.trans hc) hsecond).trans (le_of_eq (by ring)))

/-- All E3 conclusions hold at the mode's coefficient once the E2 transfer is proved. -/
theorem e3_of_unit_E2 (L : ModeData) (h : E2 L ⟨unitMollifier, unitMollifier⟩) : E3 L.K := by
  have hU := uniformCDF_of_transfer L.K (h.2.2 1 (by simp))
  exact ⟨hU, sharpKol_of_uniformCDF L.K hU, planarSchwartz_of_transfer L.K h.2.1⟩

/-- The closed E3 contract at the quartic coefficient of the normalized physical mode. -/
theorem ginInf_E3 : E3 (tiltedSchurK Palm.p5Targets_holds.1) := by
  obtain ⟨L, u, hF2, _, _, hE2⟩ := ginInf_E1_E2
  exact (tilted_F2_coefficient_pin Palm.p5Targets_holds.1 hF2).1 ▸ e3_of_unit_E2 L hE2

open private h6_of_h5 from Ginibre.Fluct.T2Assembly

/-- The contract audit with the quartic coefficient explicitly identified as `tiltedSchurK`. -/
theorem ginInf_pinnedAudit_of_H5 (hH5 : H5) :
    E4WitnessPin ∧
    ∃ (A : FibreData) (L : ModeData) (u u₂ h : D),
      FibrePin A ∧ F1EveryFrequency A ∧ F2 L u ∧ F3Real A L ∧
      H3Static L u u₂ h ∧ CoefficientPin L u h ∧ H6 L ∧ E3 L.K ∧
      L.K = tiltedSchurK Palm.p5Targets_holds.1 := by
  obtain ⟨L, u, hF2, hF3, _, _⟩ := ginInf_F2_F3Real
  obtain ⟨u₂, h, _, hstatic, hcoeff⟩ := ginInf_staticAudit_of_F2 Palm.p5Targets_holds.1 hF2
  have hK := (tilted_F2_coefficient_pin Palm.p5Targets_holds.1 hF2).1
  exact ⟨e4WitnessPin, fibreData, L, u, u₂, h, ginInf_fibrePin, ginInf_f1EveryFrequency,
    hF2, hF3, hstatic, hcoeff, h6_of_h5 hstatic hH5, hK.symm ▸ ginInf_E3, hK⟩

/-- The exact acceptance audit follows from the remaining H5 geometric input. -/
theorem ginInf_T2Audit_of_H5 (hH5 : H5) : T2Audit := by
  obtain ⟨hE4, A, L, u, u₂, h, hA, hF1, hF2, hF3, hs, hc, h6, he, _⟩ :=
    ginInf_pinnedAudit_of_H5 hH5
  exact ⟨hE4, A, L, u, u₂, h, hA, hF1, hF2, hF3, hs, hc, h6, he⟩

/-- The T2 endpoint uses only the remaining H5 geometric input. -/
theorem ginInf_T2_of_H5 (hH5 : H5) : T2 := by
  obtain ⟨_, _, L, _, _, _, _, _, _, _, _, _, hK, he⟩ := ginInf_T2Audit_of_H5 hH5
  exact ⟨ginInf_offset, L.K, hK, he⟩

end Ginibre.Fluct.T2
