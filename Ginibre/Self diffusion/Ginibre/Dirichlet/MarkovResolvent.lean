import Ginibre.Dirichlet.FormSemigroup
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Positivity and endpoint norm bounds for the operators of a closed Dirichlet form. -/

noncomputable section

namespace Ginibre.Dirichlet.ClosedForm

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

variable {V D : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]

/-- Resolvent identity in bounded-operator form. -/
theorem resolvent_equation (F : ClosedForm V D) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    F.resolvent a ha - F.resolvent b hb =
      (b - a) • (F.resolvent a ha * F.resolvent b hb) := by
  ext x
  have h := F.resolvent_shift ha hb x
  simp only [map_add, map_smul] at h
  change F.resolvent a ha x - F.resolvent b hb x =
    (b - a) • F.resolvent a ha (F.resolvent b hb x)
  rw [← neg_sub a b, neg_smul]
  linear_combination (norm := abel) h

section Order

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem posPart_eq_of_ae_nonneg {p : ℝ≥0∞} (f : Lp ℝ p μ) (hf : 0 ≤ᵐ[μ] f) :
    (Lp.posPart f) = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_posPart f, hf] with x h₁ h₂
  exact h₁.trans (max_eq_left h₂)

private theorem normalized_mem_unitBox {f : Lp ℝ 2 μ} {C : ℝ} (hC : 0 < C)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ C) : C⁻¹ • f ∈ unitBox μ := by
  filter_upwards [Lp.coeFn_smul C⁻¹ f, hf] with x he hx
  change (C⁻¹ • f) x ∈ Icc (0 : ℝ) 1
  rw [he, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  exact ⟨div_nonneg hx.1 hC.le, (div_le_one hC).2 hx.2⟩

private theorem ae_nonneg_of_bounded {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hT : MapsTo T (unitBox μ) (unitBox μ)) {f : Lp ℝ 2 μ} {C : ℝ}
    (hC : 0 < C) (hf : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ C) : 0 ≤ᵐ[μ] T f := by
  have hh := hT (normalized_mem_unitBox hC hf)
  rw [map_smul] at hh
  filter_upwards [hh, Lp.coeFn_smul C⁻¹ (T f)] with x hx he
  rw [he, Pi.smul_apply, smul_eq_mul] at hx
  exact nonneg_of_mul_nonneg_right hx.1 (inv_pos.mpr hC)

private theorem ae_nonneg_of_subMarkov {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hT : MapsTo T (unitBox μ) (unitBox μ)) {f : Lp ℝ 2 μ} (hf : 0 ≤ᵐ[μ] f) :
    0 ≤ᵐ[μ] T f := by
  have hd : Dense (Lp.simpleFunc ℝ 2 μ : Set (Lp ℝ 2 μ)) := Lp.simpleFunc.dense (by simp)
  have hclosed : IsClosed {g : Lp ℝ 2 μ | 0 ≤ T (Lp.posPart g)} := by
    change IsClosed ((fun g : Lp ℝ 2 μ => T (Lp.posPart g)) ⁻¹' Ici (0 : Lp ℝ 2 μ))
    exact isClosed_Ici.preimage (T.continuous.comp Lp.continuous_posPart)
  have hs : ∀ g ∈ (Lp.simpleFunc ℝ 2 μ : Set (Lp ℝ 2 μ)), 0 ≤ T (Lp.posPart g) := by
    intro g hg
    let v : Lp.simpleFunc ℝ 2 μ := ⟨g, hg⟩
    obtain ⟨C, hC⟩ := (Lp.simpleFunc.toSimpleFunc v).exists_forall_norm_le
    apply (Lp.coeFn_nonneg _).mp
    apply ae_nonneg_of_bounded hT (C := max 1 C) (zero_lt_one.trans_le (le_max_left _ _))
    filter_upwards [Lp.coeFn_posPart g, Lp.simpleFunc.toSimpleFunc_eq_toFun v] with x hx he
    change Lp.simpleFunc.toSimpleFunc v x = g x at he
    rw [hx, ← he]
    exact ⟨le_max_right _ _, max_le ((le_abs_self _).trans ((hC x).trans (le_max_right _ _)))
      (zero_le_one.trans (le_max_left _ _))⟩
  have h : 0 ≤ T (Lp.posPart f) := hd.induction hs hclosed f
  rw [posPart_eq_of_ae_nonneg f hf] at h
  exact (Lp.coeFn_nonneg _).mpr h

private theorem monotone_of_subMarkov {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hT : MapsTo T (unitBox μ) (unitBox μ)) : Monotone T := by
  intro f g hfg
  apply sub_nonneg.mp
  rw [← map_sub]
  exact (Lp.coeFn_nonneg _).mp
    (ae_nonneg_of_subMarkov hT ((Lp.coeFn_nonneg _).mpr (sub_nonneg.mpr hfg)))

private theorem abs_apply_le_apply_abs {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hT : MapsTo T (unitBox μ) (unitBox μ)) (f : Lp ℝ 2 μ) :
    |T f| ≤ T |f| := by
  apply abs_le'.mpr
  constructor
  · exact monotone_of_subMarkov hT (le_abs_self _)
  · rw [← map_neg]
    exact monotone_of_subMarkov hT (le_abs_self (-f) |>.trans_eq (abs_neg f))

private theorem ae_norm_apply_le_of_bounded {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hT : MapsTo T (unitBox μ) (unitBox μ)) {f : Lp ℝ 2 μ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ∀ᵐ x ∂μ, ‖T f x‖ ≤ C := by
  rcases hC.eq_or_lt with hzero | hpos
  · have hz : f = 0 := by
      apply Lp.ext
      filter_upwards [hf, Lp.coeFn_zero ℝ 2 μ] with x hx he
      rw [he, Pi.zero_apply]
      exact norm_eq_zero.mp (le_antisymm (hx.trans_eq hzero.symm) (norm_nonneg _))
    simpa only [hz, map_zero, ← hzero] using
      (Lp.coeFn_zero ℝ 2 μ).mono (fun x hx => by rw [hx, Pi.zero_apply, norm_zero])
  have hU : C⁻¹ • |f| ∈ unitBox μ := by
    apply normalized_mem_unitBox hpos
    filter_upwards [Lp.coeFn_abs f, hf] with x hx hfx
    rw [hx]
    exact ⟨abs_nonneg _, hfx⟩
  have hB := hT hU
  rw [map_smul] at hB
  filter_upwards [hB, Lp.coeFn_smul C⁻¹ (T |f|), Lp.coeFn_abs (T f),
    (Lp.coeFn_le _ _).mpr (abs_apply_le_apply_abs hT f)] with x hx hs hab hle
  rw [hs, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul] at hx
  rw [Real.norm_eq_abs, ← hab]
  exact hle.trans ((div_le_one hpos).mp hx.2)

private theorem eLpNorm_top_le_of_subMarkov {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hT : MapsTo T (unitBox μ) (unitBox μ)) (f : Lp ℝ 2 μ) :
    eLpNorm (T f) ⊤ μ ≤ eLpNorm f ⊤ μ := by
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (T f)),
    eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  by_cases hfin : eLpNormEssSup (⇑f) μ = ⊤
  · rw [hfin]; exact le_top
  let C := (eLpNormEssSup (⇑f) μ).toReal
  have hB : ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := ⇑f) (μ := μ)] with x hx
    rw [← toReal_enorm]
    exact (ENNReal.toReal_le_toReal enorm_ne_top hfin).mpr hx
  exact (eLpNormEssSup_le_of_ae_bound
    (ae_norm_apply_le_of_bounded hT ENNReal.toReal_nonneg hB)).trans_eq
      (ENNReal.ofReal_toReal hfin)

/-- The resolvent with the sub-Markov normalization (multiplication by its parameter). -/
def normalizedResolvent (F : ClosedForm (Lp ℝ 2 μ) D) (a : ℝ) (ha : 0 < a) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := a • F.resolvent a ha

theorem normalizedResolvent_mapsTo_unitBox (F : ClosedForm (Lp ℝ 2 μ) D) (hF : F.IsDirichlet)
    {a : ℝ} (ha : 0 < a) :
    MapsTo (F.normalizedResolvent a ha) (unitBox μ) (unitBox μ) :=
  fun _ hf => F.normalized_resolvent_subMarkov hF ha hf

theorem normalizedResolvent_ae_mem_Icc (F : ClosedForm (Lp ℝ 2 μ) D) (hF : F.IsDirichlet)
    {a : ℝ} (ha : 0 < a) {f : Lp ℝ 2 μ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1) :
    ∀ᵐ x ∂μ, 0 ≤ F.normalizedResolvent a ha f x ∧ F.normalizedResolvent a ha f x ≤ 1 :=
  F.normalizedResolvent_mapsTo_unitBox hF ha hf

theorem semigroup_ae_nonneg (F : ClosedForm (Lp ℝ 2 μ) D) (hF : F.IsDirichlet)
    (t : ℝ≥0) {f : Lp ℝ 2 μ} (hf : 0 ≤ᵐ[μ] f) : 0 ≤ᵐ[μ] F.semigroup t f :=
  ae_nonneg_of_subMarkov (fun _ hg => F.semigroup_subMarkov hF hg t) hf

theorem normalizedResolvent_ae_nonneg (F : ClosedForm (Lp ℝ 2 μ) D) (hF : F.IsDirichlet)
    {a : ℝ} (ha : 0 < a) {f : Lp ℝ 2 μ} (hf : 0 ≤ᵐ[μ] f) :
    0 ≤ᵐ[μ] F.normalizedResolvent a ha f :=
  ae_nonneg_of_subMarkov (F.normalizedResolvent_mapsTo_unitBox hF ha) hf

theorem resolvent_ae_nonneg (F : ClosedForm (Lp ℝ 2 μ) D) (hF : F.IsDirichlet)
    {a : ℝ} (ha : 0 < a) {f : Lp ℝ 2 μ} (hf : 0 ≤ᵐ[μ] f) : 0 ≤ᵐ[μ] F.resolvent a ha f := by
  have h := F.normalizedResolvent_ae_nonneg hF ha hf
  change 0 ≤ᵐ[μ] (a • F.resolvent a ha f : Lp ℝ 2 μ) at h
  filter_upwards [h, Lp.coeFn_smul a (F.resolvent a ha f)] with x hx he
  rw [he, Pi.smul_apply, smul_eq_mul] at hx
  exact nonneg_of_mul_nonneg_right hx ha

theorem semigroup_eLpNorm_top_le (F : ClosedForm (Lp ℝ 2 μ) D) (hF : F.IsDirichlet)
    (t : ℝ≥0) (f : Lp ℝ 2 μ) : eLpNorm (F.semigroup t f) ⊤ μ ≤ eLpNorm f ⊤ μ :=
  eLpNorm_top_le_of_subMarkov (fun _ hg => F.semigroup_subMarkov hF hg t) f

theorem normalizedResolvent_eLpNorm_top_le (F : ClosedForm (Lp ℝ 2 μ) D) (hF : F.IsDirichlet)
    {a : ℝ} (ha : 0 < a) (f : Lp ℝ 2 μ) :
    eLpNorm (F.normalizedResolvent a ha f) ⊤ μ ≤ eLpNorm f ⊤ μ :=
  eLpNorm_top_le_of_subMarkov (F.normalizedResolvent_mapsTo_unitBox hF ha) f

theorem semigroup_memLp_top (F : ClosedForm (Lp ℝ 2 μ) D) (hF : F.IsDirichlet)
    (t : ℝ≥0) {f : Lp ℝ 2 μ} (hf : MemLp f ⊤ μ) : MemLp (F.semigroup t f) ⊤ μ :=
  (F.semigroup_eLpNorm_top_le hF t f).trans_lt hf.eLpNorm_lt_top

theorem normalizedResolvent_memLp_top (F : ClosedForm (Lp ℝ 2 μ) D) (hF : F.IsDirichlet)
    {a : ℝ} (ha : 0 < a) {f : Lp ℝ 2 μ} (hf : MemLp f ⊤ μ) :
    MemLp (F.normalizedResolvent a ha f) ⊤ μ :=
  (F.normalizedResolvent_eLpNorm_top_le hF ha f).trans_lt hf.eLpNorm_lt_top

section FiniteMeasure

variable [IsFiniteMeasure μ]

/-- The natural inclusion of square-integrable classes into integrable classes. -/
def lp2ToLp1 (μ : Measure Ω) [IsFiniteMeasure μ] : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 1 μ :=
  Submodule.inclusion (show Lp.LpSubmodule ℝ ℝ 2 μ ≤ Lp.LpSubmodule ℝ ℝ 1 μ from
    Lp.antitone one_le_two)

@[simp] theorem coeFn_lp2ToLp1 (f : Lp ℝ 2 μ) : ⇑(lp2ToLp1 μ f) = ⇑f := rfl

private theorem integrable_lp2 (f : Lp ℝ 2 μ) : Integrable (⇑f) μ :=
  memLp_one_iff_integrable.1 ((Lp.memLp f).mono_exponent one_le_two)

theorem norm_lp2ToLp1 (f : Lp ℝ 2 μ) : ‖lp2ToLp1 μ f‖ = ∫ x, ‖f x‖ ∂μ := by
  rw [L1.norm_eq_integral_norm, coeFn_lp2ToLp1]

private theorem lp2ToLp1_posPart (f : Lp ℝ 2 μ) :
    lp2ToLp1 μ (Lp.posPart f) = Lp.posPart (lp2ToLp1 μ f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_posPart f, Lp.coeFn_posPart (lp2ToLp1 μ f)] with x hx hy
  change (Lp.posPart f) x = Lp.posPart (lp2ToLp1 μ f) x
  exact hx.trans hy.symm

theorem denseRange_lp2ToLp1 : DenseRange (lp2ToLp1 μ) := by
  apply (Lp.simpleFunc.dense (p := (1 : ℝ≥0∞)) (E := ℝ) (μ := μ) (by simp)).mono
  intro x hx
  let v : Lp.simpleFunc ℝ 1 μ := ⟨x, hx⟩
  let g := Lp.simpleFunc.toSimpleFunc v
  have hg : MemLp g 2 μ := (g.memLp_top μ).mono_exponent le_top
  refine ⟨hg.toLp g, Lp.ext ?_⟩
  change ⇑(hg.toLp g) =ᵐ[μ] (⇑x)
  exact hg.coeFn_toLp.trans (Lp.simpleFunc.toSimpleFunc_eq_toFun v)

/-- Symmetry puts the bound on the constant one in the other slot of the pairing. -/
private theorem l1_contract_of_subMarkov {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hT : MapsTo T (unitBox μ) (unitBox μ))
    (hSymm : ∀ f g, ⟪T f, g⟫ = ⟪f, T g⟫) (f : Lp ℝ 2 μ) :
    ‖lp2ToLp1 μ (T f)‖ ≤ ‖lp2ToLp1 μ f‖ := by
  let c := Lp.const (2 : ℝ≥0∞) μ (1 : ℝ)
  have hc : ∀ᵐ x ∂μ, c x = 1 := Lp.coeFn_const _ _ _
  have hcU : c ∈ unitBox μ := hc.mono fun _ he => by simp [he]
  have hTc := hT hcU
  rw [norm_lp2ToLp1, norm_lp2ToLp1]
  calc
    (∫ x, ‖T f x‖ ∂μ) ≤ ∫ x, T |f| x ∂μ := by
      apply integral_mono_ae (integrable_lp2 (T f)).norm (integrable_lp2 (T |f|))
      filter_upwards [Lp.coeFn_abs (T f),
        (Lp.coeFn_le _ _).mpr (abs_apply_le_apply_abs hT f)] with x he hle
      simpa only [Real.norm_eq_abs, ← he] using hle
    _ = ⟪T |f|, c⟫ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hc] with x hx
      simp [hx, RCLike.inner_apply]
    _ = ⟪|f|, T c⟫ := hSymm _ _
    _ ≤ ∫ x, ‖f x‖ ∂μ := by
      rw [L2.inner_def]
      apply integral_mono_ae (L2.integrable_inner _ _) (integrable_lp2 f).norm
      filter_upwards [hTc, Lp.coeFn_abs f] with x hx he
      simp only [RCLike.inner_apply, RCLike.conj_to_real, he, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) hx.2

theorem semigroup_l1_contract (F : ClosedForm (Lp ℝ 2 μ) D) (hF : F.IsDirichlet)
    (t : ℝ≥0) (f : Lp ℝ 2 μ) :
    ‖lp2ToLp1 μ (F.semigroup t f)‖ ≤ ‖lp2ToLp1 μ f‖ :=
  l1_contract_of_subMarkov (fun _ hg => F.semigroup_subMarkov hF hg t) (F.semigroup_symm t) f

theorem normalizedResolvent_l1_contract (F : ClosedForm (Lp ℝ 2 μ) D) (hF : F.IsDirichlet)
    {a : ℝ} (ha : 0 < a) (f : Lp ℝ 2 μ) :
    ‖lp2ToLp1 μ (F.normalizedResolvent a ha f)‖ ≤ ‖lp2ToLp1 μ f‖ := by
  apply l1_contract_of_subMarkov (F.normalizedResolvent_mapsTo_unitBox hF ha) _ f
  intro x y
  simp only [normalizedResolvent, smul_apply, real_inner_smul_left,
    real_inner_smul_right, F.resolvent_symm]

private theorem lp2ToLp1_bound (f : Lp ℝ 2 μ) :
    ‖lp2ToLp1 μ f‖ ≤ (μ univ ^ (1 / 2 : ℝ)).toReal * ‖f‖ := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞))
    one_le_two (Lp.aestronglyMeasurable f)
  have h' : eLpNorm f 1 μ ≤ eLpNorm f 2 μ * μ univ ^ (1 / 2 : ℝ) := by
    convert h using 2
    norm_num
  have hfin : (eLpNorm f 2 μ * μ univ ^ (1 / 2 : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
  have hb := (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top (lp2ToLp1 μ f)) hfin).mpr h'
  simpa only [Lp.norm_def, coeFn_lp2ToLp1, ENNReal.toReal_mul, mul_comm] using hb

private theorem continuous_lp2ToLp1 : Continuous (lp2ToLp1 μ) :=
  ((lp2ToLp1 μ).mkContinuous _ lp2ToLp1_bound).continuous

private def l1SemigroupCore (F : ClosedForm (Lp ℝ 2 μ) D) (t : ℝ≥0) :
    Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 1 μ :=
  (lp2ToLp1 μ).comp (F.semigroup t).toLinearMap

/-- The continuous extension of the semigroup to integrable classes on a finite measure space. -/
def semigroupL1 (F : ClosedForm (Lp ℝ 2 μ) D) (_hF : F.IsDirichlet) (t : ℝ≥0) :
    Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ :=
  (F.l1SemigroupCore t).extendOfNorm (lp2ToLp1 μ)

theorem semigroupL1_lp2ToLp1 (F : ClosedForm (Lp ℝ 2 μ) D) (hF : F.IsDirichlet)
    (t : ℝ≥0) (f : Lp ℝ 2 μ) :
    F.semigroupL1 hF t (lp2ToLp1 μ f) = lp2ToLp1 μ (F.semigroup t f) := by
  exact LinearMap.extendOfNorm_eq denseRange_lp2ToLp1
    ⟨1, fun x => by rw [one_mul]; exact F.semigroup_l1_contract hF t x⟩ f

theorem semigroupL1_contract (F : ClosedForm (Lp ℝ 2 μ) D) (hF : F.IsDirichlet)
    (t : ℝ≥0) (f : Lp ℝ 1 μ) : ‖F.semigroupL1 hF t f‖ ≤ ‖f‖ := by
  simpa only [semigroupL1, one_mul] using
    (LinearMap.norm_extendOfNorm_apply_le (f := F.l1SemigroupCore t) denseRange_lp2ToLp1 1
      (fun x => by rw [one_mul]; exact F.semigroup_l1_contract hF t x) f)

theorem semigroupL1_ae_nonneg (F : ClosedForm (Lp ℝ 2 μ) D) (hF : F.IsDirichlet)
    (t : ℝ≥0) {f : Lp ℝ 1 μ} (hf : 0 ≤ᵐ[μ] f) : 0 ≤ᵐ[μ] F.semigroupL1 hF t f := by
  have hclosed : IsClosed {g : Lp ℝ 1 μ | 0 ≤ F.semigroupL1 hF t (Lp.posPart g)} := by
    change IsClosed ((fun g : Lp ℝ 1 μ => F.semigroupL1 hF t (Lp.posPart g)) ⁻¹'
      Ici (0 : Lp ℝ 1 μ))
    exact isClosed_Ici.preimage ((F.semigroupL1 hF t).continuous.comp Lp.continuous_posPart)
  have h : 0 ≤ F.semigroupL1 hF t (Lp.posPart f) := by
    refine (denseRange_lp2ToLp1 (μ := μ)).induction_on
      (p := fun g => 0 ≤ F.semigroupL1 hF t (Lp.posPart g)) f hclosed ?_
    intro g
    rw [← lp2ToLp1_posPart, F.semigroupL1_lp2ToLp1 hF]
    apply (Lp.coeFn_nonneg _).mp
    rw [coeFn_lp2ToLp1]
    apply F.semigroup_ae_nonneg hF t
    filter_upwards [Lp.coeFn_posPart g] with x hx
    change 0 ≤ (Lp.posPart g) x
    rw [hx]
    exact le_max_right _ _
  rw [posPart_eq_of_ae_nonneg f hf] at h
  exact (Lp.coeFn_nonneg _).mpr h

theorem semigroupL1_unique (F : ClosedForm (Lp ℝ 2 μ) D) (hF : F.IsDirichlet)
    (t : ℝ≥0) (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ)
    (hT : ∀ f : Lp ℝ 2 μ, T (lp2ToLp1 μ f) = lp2ToLp1 μ (F.semigroup t f)) :
    F.semigroupL1 hF t = T := by
  exact LinearMap.extendOfNorm_unique denseRange_lp2ToLp1 1
    (fun x => by rw [one_mul]; exact F.semigroup_l1_contract hF t x)
    T (LinearMap.ext hT)

theorem semigroupL1_zero (F : ClosedForm (Lp ℝ 2 μ) D) (hF : F.IsDirichlet) :
    F.semigroupL1 hF 0 = 1 := by
  apply F.semigroupL1_unique hF
  intro f
  rw [F.semigroup_zero]
  rfl

theorem semigroupL1_add (F : ClosedForm (Lp ℝ 2 μ) D) (hF : F.IsDirichlet) (t s : ℝ≥0) :
    F.semigroupL1 hF (t + s) = F.semigroupL1 hF t * F.semigroupL1 hF s := by
  apply F.semigroupL1_unique hF
  intro f
  change F.semigroupL1 hF t (F.semigroupL1 hF s (lp2ToLp1 μ f)) =
    lp2ToLp1 μ (F.semigroup (t + s) f)
  rw [F.semigroupL1_lp2ToLp1 hF, F.semigroupL1_lp2ToLp1 hF, F.semigroup_add]
  rfl

theorem semigroupL1_continuous (F : ClosedForm (Lp ℝ 2 μ) D) (hF : F.IsDirichlet)
    (f : Lp ℝ 1 μ) :
    Continuous (fun t : ℝ≥0 => F.semigroupL1 hF t f) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg⟩ := denseRange_lp2ToLp1.exists_dist_lt f (ε := ε / 3) (by positivity)
  have hh : Continuous (fun t : ℝ≥0 => F.semigroupL1 hF t (lp2ToLp1 μ g)) := by
    simp_rw [F.semigroupL1_lp2ToLp1 hF]
    exact continuous_lp2ToLp1.comp (F.semigroup_continuous g)
  filter_upwards [(Metric.tendsto_nhds.mp hh.continuousAt) (ε / 3) (by positivity)]
    with t ht
  have hc (s : ℝ≥0) (u v : Lp ℝ 1 μ) :
      dist (F.semigroupL1 hF s u) (F.semigroupL1 hF s v) ≤ dist u v := by
    simpa only [dist_eq_norm, ← map_sub] using F.semigroupL1_contract hF s (u - v)
  have h₁ := hc t f (lp2ToLp1 μ g)
  have h₂ := hc t₀ (lp2ToLp1 μ g) f
  have h₃ := dist_triangle4 (F.semigroupL1 hF t f) (F.semigroupL1 hF t (lp2ToLp1 μ g))
    (F.semigroupL1 hF t₀ (lp2ToLp1 μ g)) (F.semigroupL1 hF t₀ f)
  linarith [dist_comm f (lp2ToLp1 μ g)]

end FiniteMeasure

end Order

end Ginibre.Dirichlet.ClosedForm
