import Ginibre.Dyn.TaggedNest
import Ginibre.Dyn.TaggedFormCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Quasi-regularity of the closed one-mark Ginibre form on the laboratory Campbell space. -/

namespace Ginibre.Dyn.TaggedQR

open Filter Function MeasureTheory Set
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core Ginibre.Static
open Ginibre.Dyn.TaggedCore Ginibre.Dyn.TaggedForm Ginibre.Dyn.ConfQRAssembly
open Ginibre.Dyn.TaggedCutoff (BoundedCore boundedCoreEmbed)
open scoped CompactlySupported ContDiff ENNReal

noncomputable section

/-- S-finiteness from the countable finite-mass tag windows. -/
instance instSFiniteGamma : SFinite Γ := TaggedFormCalculus.instSFiniteGamma

/-- The tensor core has continuous values for the laboratory product topology. -/
theorem continuous_of_mem_LabTensor {F : Lab → ℝ} (hF : F ∈ LabTensor) : Continuous F :=
  TaggedCutoff.continuous_of_mem_LabTensor hF

/-- The constant residual factor belongs to the smooth sector core. -/
theorem one_mem_Csector : (1 : Conf → ℝ) ∈ Csector :=
  ⟨measurable_const, ⟨1, fun _ _ _ => rfl⟩, fun _ => contDiff_const⟩

/-- The additive statistic of a compact smooth planar test belongs to the sector core. -/
theorem stat_mem_Csector (f : UnmarkedDense.Test) :
    (fun ζ : Conf => ζ.stat f.1) ∈ Csector := by
  obtain ⟨R, hR⟩ := f.1.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℂ)
  refine ⟨measurable_stat f.1, ⟨R, ?_⟩, ?_⟩
  · intro ζ ξ he
    have hz : ∀ z ∉ Metric.ball (0 : ℂ) R, f.1 z = 0 :=
      fun z hz => Function.notMem_support.mp fun hs => hz (hR (subset_tsupport _ hs))
    change (∫ z, f.1 z ∂ζ.toMeasure) = ∫ z, f.1 z ∂ξ.toMeasure
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz (μ := ζ.toMeasure),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hz (μ := ξ.toMeasure), he]
  · intro n
    simp_rw [stat_ofTuple]
    exact ContDiff.sum fun j _ => f.2.comp (contDiff_apply ℝ ℂ j)

/-- Finite-mass rectangles suffice for all bounded supported separator coordinates. -/
private theorem memLp_of_bounded_support {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {s : Set X} {f : X → E}
    (hs : MeasurableSet s) (hμ : μ s ≠ ⊤) (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (hzero : ∀ x ∉ s, f x = 0) : MemLp f 2 μ := by
  refine (memLp_indicator_const 2 hs C (Or.inr hμ)).of_le hf (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    exact (hC x).trans (le_abs_self C)
  · rw [hzero x hx, indicator_of_notMem hx]
    simp

private theorem tagGrad_tensor {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (g : Conf → ℝ) (q : Lab) :
    tagGrad (fun p => φ p.1 * g p.2) q = g q.2 • gradient φ q.1 := by
  have hφ' : HasFDerivAt φ (fderiv ℝ φ q.1) (q.1 + 0) := by
    simpa using (hφ.differentiable (by simp) q.1).hasFDerivAt
  have hd := hφ'.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).const_add q.1)
  have hh : gradient (fun z : ℂ => φ (q.1 + z)) 0 = gradient φ q.1 := by
    unfold gradient
    congr 1
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hd.fderiv
  unfold tagGrad
  simp only [mul_comm (φ _) (g _)]
  have hdiff : DifferentiableAt ℝ (fun z : ℂ => φ (q.1 + z)) 0 := hd.differentiableAt
  rw [gradient_smul_of_differentiableAt hdiff, hh]

private theorem otherGrad_tensor (φ : ℂ → ℝ) {g : Conf → ℝ} (hg : g ∈ Csector)
    (q : PointedLab) :
    otherGrad (fun p => φ p.1 * g p.2) q = φ q.1.1 • GinInst.kin.grad g (q.1.2, q.2) := by
  change gradient (fun h : ℂ => φ q.1.1 * g (GinInst.kin.move (q.1.2, q.2) h)) 0 =
    φ q.1.1 • gradient (fun h : ℂ => g (GinInst.kin.move (q.1.2, q.2) h)) 0
  exact gradient_smul_of_differentiableAt ((guard_kin_Csector hg).2 (q.1.2, q.2)) (φ q.1.1)

/-- A smooth tag factor times a bounded residual factor with bounded compactly supported
particle gradient belongs to the original marked core. -/
theorem tensor_mem_LabD0 {φ : ℂ → ℝ} {g : Conf → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hg : g ∈ Csector)
    {M : ℝ} (hM : ∀ ζ, ‖g ζ‖ ≤ M) {B : Set ℂ} (hB : IsCompact B)
    {C : ℝ} (hC : ∀ p, ‖GinInst.kin.grad g p‖ ≤ C)
    (hzero : ∀ p : Conf × ℂ, p.2 ∉ B → GinInst.kin.grad g p = 0) :
    (fun q : Lab => φ q.1 * g q.2) ∈ LabD0 := by
  let A := tsupport φ
  have hA : IsCompact A := hφc
  have hAm := hA.isClosed.measurableSet
  have hBm := hB.isClosed.measurableSet
  have hAΓ : Γ (A ×ˢ (univ : Set Conf)) ≠ ⊤ := by
    have h := MarkedWindowBounds.gamma_tag_window_finite hAm hA.isBounded
    simpa only [Measure.restrict_apply_univ] using h.measure_univ_lt_top.ne
  have hABΓ : Γsharp ((A ×ˢ (univ : Set Conf)) ×ˢ B) ≠ ⊤ := by
    have h := MarkedWindowBounds.gammaSharp_window_finite hAm hBm hA.isBounded hB.isBounded
    simpa only [Measure.restrict_apply_univ] using h.measure_univ_lt_top.ne
  obtain ⟨Mφ, hMφ⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  obtain ⟨Md, hMd⟩ := (hφc.fderiv ℝ).exists_bound_of_continuous hfd
  have hnormd (x : ℂ) : ‖gradient φ x‖ ≤ Md := by
    unfold gradient
    rw [LinearIsometryEquiv.norm_map]
    exact hMd x
  have hz (x : ℂ) (hx : x ∉ A) : φ x = 0 :=
    Function.notMem_support.1 (fun h => hx (subset_tsupport φ h))
  have ht := tensor_mem_LabTensor hφ hφc hg
  refine ⟨ht, ?_, ?_, ?_⟩
  · refine memLp_of_bounded_support (hAm.prod MeasurableSet.univ) hAΓ
      (measurable_of_mem_LabTensor ht).aestronglyMeasurable (C := Mφ * M) (fun p => ?_) (fun p hp => ?_)
    · exact (norm_mul _ _).le.trans
        (mul_le_mul (hMφ _) (hM _) (norm_nonneg _) ((norm_nonneg _).trans (hMφ 0)))
    · have hx : p.1 ∉ A := fun hx => hp ⟨hx, mem_univ _⟩
      simp [hz _ hx]
  · refine memLp_of_bounded_support (hAm.prod MeasurableSet.univ) hAΓ
      (measurable_tagGrad ht).aestronglyMeasurable (C := M * Md) (fun p => ?_) (fun p hp => ?_)
    · rw [tagGrad_tensor hφ, norm_smul]
      exact mul_le_mul (hM _) (hnormd _) (norm_nonneg _) ((norm_nonneg _).trans (hM p.2))
    · have hx : p.1 ∉ A := fun hx => hp ⟨hx, mem_univ _⟩
      have hd : fderiv ℝ φ p.1 = 0 :=
        Function.notMem_support.1 (fun h => hx (support_fderiv_subset ℝ h))
      simp [tagGrad_tensor hφ, gradient, hd]
  · refine memLp_of_bounded_support ((hAm.prod MeasurableSet.univ).prod hBm) hABΓ
      (measurable_otherGrad ht).aestronglyMeasurable (C := Mφ * C) (fun p => ?_) (fun p hp => ?_)
    · rw [otherGrad_tensor φ hg, norm_smul]
      exact mul_le_mul (hMφ _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hMφ 0))
    · rw [otherGrad_tensor φ hg]
      by_cases hx : p.1.1 ∈ A
      · rw [hzero _ (fun hy => hp ⟨⟨hx, mem_univ _⟩, hy⟩), smul_zero]
      · rw [hz _ hx, zero_smul]

/-- The bounded injective transform of a smooth additive statistic. -/
def residualTest (f : UnmarkedDense.Test) (ζ : Conf) : ℝ := Real.arctan (ζ.stat f.1)

theorem residualTest_mem_Csector (f : UnmarkedDense.Test) : residualTest f ∈ Csector :=
  comp_mem_Csector Real.contDiff_arctan (stat_mem_Csector f)

theorem norm_residualTest_le (f : UnmarkedDense.Test) (ζ : Conf) :
    ‖residualTest f ζ‖ ≤ Real.pi / 2 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩

private theorem stat_move_gradient (f : UnmarkedDense.Test) (p : Conf × ℂ) :
    GinInst.kin.grad (fun ζ => ζ.stat f.1) p = gradient (f.1 : ℂ → ℝ) p.2 := by
  have he : (fun a : ℂ => (GinInst.kin.move p a).stat f.1) =
      fun a => (eraseAt p.1 p.2).stat f.1 + f.1 (p.2 + a) := by
    funext a
    change (∫ z, f.1 z ∂((eraseAt p.1 p.2).toMeasure + Measure.dirac (p.2 + a))) = _
    rw [integral_add_measure (f := f.1) ((eraseAt p.1 p.2).integrable f.1)
      (integrable_dirac (by simp)), integral_dirac]
    rfl
  have hd : HasFDerivAt (f.1 : ℂ → ℝ) (fderiv ℝ (f.1 : ℂ → ℝ) p.2) (p.2 + 0) := by
    simpa using (f.2.differentiable (by simp) p.2).hasFDerivAt
  have hh := (hd.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).const_add p.2)).const_add
    ((eraseAt p.1 p.2).stat f.1)
  rw [Kinematics.grad, he]
  exact (hasGradientAt_iff_hasFDerivAt.2 (by simpa [gradient, Function.comp_def] using hh)).gradient

theorem residualTest_gradient (f : UnmarkedDense.Test) (p : Conf × ℂ) :
    GinInst.kin.grad (residualTest f) p =
      (1 / (1 + ((GinInst.kin.move p 0).stat f.1) ^ 2)) • gradient (f.1 : ℂ → ℝ) p.2 := by
  rw [← stat_move_gradient f p]
  exact gradient_comp_hasDerivAt ((guard_kin_Csector (stat_mem_Csector f)).2 p)
    (Real.hasDerivAt_arctan _)

private theorem residualTest_grad_bound (f : UnmarkedDense.Test) :
    ∃ C : ℝ, ∀ p, ‖GinInst.kin.grad (residualTest f) p‖ ≤ C := by
  have hc : HasCompactSupport (gradient (f.1 : ℂ → ℝ)) :=
    (f.1.hasCompactSupport.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ ℂ).symm)
  have hd : Continuous (gradient (f.1 : ℂ → ℝ)) :=
    (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp (f.2.continuous_fderiv (by simp))
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hd
  refine ⟨C, fun p => ?_⟩
  rw [residualTest_gradient, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).2
    (by linarith [sq_nonneg ((GinInst.kin.move p 0).stat f.1)]))).trans (hC p.2)

/-- A compactly supported smooth tag bump times the arctangent statistic is a raw trial. -/
theorem tensor_residualTest_mem_LabD0 {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (f : UnmarkedDense.Test) :
    (fun p : Lab => φ p.1 * residualTest f p.2) ∈ LabD0 := by
  obtain ⟨C, hC⟩ := residualTest_grad_bound f
  refine tensor_mem_LabD0 hφ hφc (residualTest_mem_Csector f) (norm_residualTest_le f)
    f.1.hasCompactSupport.isCompact hC (fun p hp => ?_)
  have hzero : fderiv ℝ (f.1 : ℂ → ℝ) p.2 = 0 :=
    Function.notMem_support.1 (fun h => hp (support_fderiv_subset ℝ h))
  simp [residualTest_gradient, gradient, hzero]

/-- The tag-only bump is a raw trial, with zero residual derivative. -/
theorem tensor_one_mem_LabD0 {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (fun p : Lab => φ p.1 * (1 : ℝ)) ∈ LabD0 := by
  have hgrad (p : Conf × ℂ) : GinInst.kin.grad (1 : Conf → ℝ) p = 0 := gradient_fun_const _ _
  exact tensor_mem_LabD0 (g := 1) hφ hφc one_mem_Csector (M := 1) (fun _ => by simp)
    (B := ∅) isCompact_empty (C := 0) (fun p => by simp [hgrad p]) (fun p _ => hgrad p)

/-- Rational planar centres and positive rational outer radii. -/
abbrev TagIndex := (ℚ × ℚ) × {r : ℚ // 0 < r}

/-- A point with rational real and imaginary coordinates. -/
def rationalCenter (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩

private theorem exists_rationalCenter_near (x : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ × ℚ, dist x (rationalCenter q) < ε := by
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show x.re - ε / 2 < x.re by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show x.im - ε / 2 < x.im by linarith)
  refine ⟨(a, b), ?_⟩
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [Complex.sub_re, Complex.sub_im]
  change |x.re - (a : ℝ)| + |x.im - (b : ℝ)| < ε
  rw [abs_of_pos (sub_pos.2 ha'), abs_of_pos (sub_pos.2 hb')]
  linarith

/-- The bump is one on the closed half-radius disk and vanishes outside the open outer disk. -/
def tagBump (q : TagIndex) : ContDiffBump (rationalCenter q.1) := by
  have hr : 0 < (q.2.1 : ℝ) := by exact_mod_cast q.2.2
  exact ⟨(q.2.1 : ℝ) / 2, q.2.1, by positivity, by linarith⟩

theorem exists_tagBump_one (x : ℂ) : ∃ q : TagIndex, tagBump q x = 1 := by
  obtain ⟨a, ha⟩ := exists_rationalCenter_near x (show (0 : ℝ) < 1 / 2 by norm_num)
  let q : TagIndex := (a, ⟨1, zero_lt_one⟩)
  refine ⟨q, (tagBump q).one_of_mem_closedBall ?_⟩
  change dist x (rationalCenter a) ≤ ((1 : ℚ) : ℝ) / 2
  simpa only [Rat.cast_one] using ha.le

theorem exists_tagBump_separates {x y : ℂ} (hxy : x ≠ y) :
    ∃ q : TagIndex, tagBump q x = 1 ∧ tagBump q y = 0 := by
  have hd : 0 < dist x y := dist_pos.mpr hxy
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show 0 < dist x y / 2 by positivity)
  obtain ⟨a, ha⟩ := exists_rationalCenter_near x (show 0 < (r : ℝ) / 2 by positivity)
  let q : TagIndex := (a, ⟨r, by exact_mod_cast hr⟩)
  refine ⟨q, (tagBump q).one_of_mem_closedBall ha.le, ?_⟩
  apply Function.notMem_support.mp
  rw [(tagBump q).support_eq]
  change ¬ dist y (rationalCenter a) < (r : ℝ)
  have htri := dist_triangle x (rationalCenter a) y
  rw [dist_comm (rationalCenter a) y] at htri
  linarith

/-- A tag separator with the constant residual factor. -/
def tagCore (q : TagIndex) : BoundedCore :=
  ⟨⟨fun p => tagBump q p.1 * (1 : ℝ),
      tensor_one_mem_LabD0 (tagBump q).contDiff (tagBump q).hasCompactSupport⟩,
    ⟨1, fun p => by
      change ‖tagBump q p.1 * (1 : ℝ)‖ ≤ 1
      rw [mul_one, Real.norm_of_nonneg (tagBump q).nonneg]
      exact (tagBump q).le_one⟩⟩

/-- A tag window times a bounded residual statistic. -/
def residualCore (q : TagIndex) (f : UnmarkedDense.Test) : BoundedCore :=
  ⟨⟨fun p => tagBump q p.1 * residualTest f p.2,
      tensor_residualTest_mem_LabD0 (tagBump q).contDiff (tagBump q).hasCompactSupport f⟩,
    ⟨Real.pi / 2, fun p => by
      change ‖tagBump q p.1 * residualTest f p.2‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (tagBump q).nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) (tagBump q).le_one).trans
        (norm_residualTest_le f p.2)⟩⟩

/-- The two countable families of bounded continuous raw trials separate the whole lab space. -/
theorem exists_countable_bounded_raw_separators :
    ∃ S : Set BoundedCore, S.Countable ∧ (∀ F ∈ S, Continuous F.1.1) ∧
      ∀ x y : Lab, x ≠ y → ∃ F ∈ S, F.1.1 x ≠ F.1.1 y := by
  obtain ⟨T, hT, hinj⟩ := UnmarkedDense.exists_countable_smooth_tests
  have : Countable T := hT.to_subtype
  let family : TagIndex ⊕ (TagIndex × T) → BoundedCore :=
    Sum.elim tagCore (fun p => residualCore p.1 p.2.1)
  refine ⟨range family, countable_range _, fun F _ => continuous_of_mem_LabTensor F.1.2.1, ?_⟩
  intro x y hxy
  by_cases htag : x.1 = y.1
  · have hres : x.2 ≠ y.2 := fun h => hxy (Prod.ext htag h)
    have hs : ∃ f : T, x.2.stat f.1.1 ≠ y.2.stat f.1.1 := by
      by_contra! hn
      exact hres (hinj (funext hn))
    obtain ⟨f, hf⟩ := hs
    obtain ⟨q, hq⟩ := exists_tagBump_one x.1
    have hq' : tagBump q y.1 = 1 := htag ▸ hq
    refine ⟨residualCore q f.1, ⟨Sum.inr (q, f), rfl⟩, ?_⟩
    change tagBump q x.1 * residualTest f.1 x.2 ≠ tagBump q y.1 * residualTest f.1 y.2
    rw [hq, hq', one_mul, one_mul]
    exact fun he => hf (Real.arctan_injective he)
  · obtain ⟨q, hx, hy⟩ := exists_tagBump_separates htag
    refine ⟨tagCore q, ⟨Sum.inl q, rfl⟩, ?_⟩
    change tagBump q x.1 * 1 ≠ tagBump q y.1 * 1
    simp [hx, hy]

/-- A continuous laboratory representative is quasi-continuous on the compact cutoff nest. -/
theorem formQuasiContinuous_of_continuous {f : Lab → ℝ} (hf : Continuous f) :
    FormQuasiContinuous markedForm f :=
  ⟨hf.measurable, TaggedCutoff.K, TaggedNest.markedForm_compactNest.1,
    fun _ => hf.comp continuous_subtype_val⟩

/-- Q.2 on the original marked graph norm, with raw lab functions as representatives. -/
theorem dense_continuous_versions :
    Dense {u : FormSpace | ∃ f : Lab → ℝ, (⇑(markedForm.incl u)) =ᵐ[Γ] f ∧
      FormQuasiContinuous markedForm f} := by
  apply denseRange_coreEmbed.mono
  rintro _ ⟨F, rfl⟩
  refine ⟨F.1, ?_, formQuasiContinuous_of_continuous (continuous_of_mem_LabTensor F.2.1)⟩
  rw [markedForm_incl_coreEmbed]
  exact MemLp.coeFn_toLp F.2.2.1

/-- Q.3 with the empty exceptional set and continuous raw representatives. -/
theorem countable_separation_empty :
    ∃ S : Set (FormSpace × (Lab → ℝ)), S.Countable ∧
      FormExceptional markedForm (∅ : Set Lab) ∧
      (∀ p ∈ S, (⇑(markedForm.incl p.1)) =ᵐ[Γ] p.2 ∧ FormQuasiContinuous markedForm p.2) ∧
      ∀ x y : Lab, x ≠ y → ∃ p ∈ S, p.2 x ≠ p.2 y := by
  obtain ⟨S, hS, hc, hs⟩ := exists_countable_bounded_raw_separators
  let pair (F : BoundedCore) : FormSpace × (Lab → ℝ) := (boundedCoreEmbed F, F.1.1)
  refine ⟨pair '' S, hS.image _, ⟨TaggedCutoff.K, TaggedNest.markedForm_compactNest.1, empty_subset _⟩,
    ?_, ?_⟩
  · rintro _ ⟨F, hF, rfl⟩
    refine ⟨?_, formQuasiContinuous_of_continuous (hc F hF)⟩
    change (⇑(markedForm.incl (coreEmbed F.1))) =ᵐ[Γ] F.1.1
    rw [markedForm_incl_coreEmbed]
    exact MemLp.coeFn_toLp F.1.2.2.1
  · intro x y hxy
    obtain ⟨F, hF, hne⟩ := hs x y hxy
    exact ⟨pair F, ⟨F, hF, rfl⟩, hne⟩

/-- The closure of the one-mark form is a quasi-regular Dirichlet form, as stated in
[Tagged] Lemma 2.3. The proof uses residual-Campbell cutoffs. The proof route through
[Tagged] Lemma 7.3 remains unverified and is not used here. -/
theorem ginInf_tagged_quasiRegular : markedForm.IsDirichlet ∧ QuasiRegular markedForm := by
  refine ⟨TaggedFormCalculus.markedForm_isDirichlet,
    ⟨TaggedCutoff.K, TaggedNest.markedForm_compactNest⟩, dense_continuous_versions, ?_⟩
  obtain ⟨S, hS, hN, hrep, hsep⟩ := countable_separation_empty
  exact ⟨S, ∅, hS, hN, hrep, fun x y _ _ hxy => hsep x y hxy⟩

end

end Ginibre.Dyn.TaggedQR
