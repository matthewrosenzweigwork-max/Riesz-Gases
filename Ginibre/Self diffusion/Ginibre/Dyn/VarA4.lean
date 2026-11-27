import Ginibre.Dyn.IBPCore
import Ginibre.Dyn.UnmarkedDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! The integrated laboratory log derivative, using the centered Ginibre cutoff. -/

namespace Ginibre.Dyn.VarA4

open MeasureTheory Filter Set Topology ComplexConjugate
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell GinibreLimit GinibrePalm
open Ginibre.Dyn.Force Ginibre.Dyn.IBPCore Ginibre.Core Ginibre.Static
open scoped ENNReal NNReal ContDiff

noncomputable section

/-- Read the single mark as a complex position, retaining the laboratory remainder. -/
def Γ : Measure (ℂ × Conf) :=
  (Gamma (ginInf : Measure Conf) 1).map (fun y => (y.1 0, y.2))

/-- Undo the recentering used in the Palm product formula. -/
def laboratory : (ℂ × Conf) ≃ᵐ (ℂ × Conf) where
  toFun p := (p.1, shift p.1 p.2)
  invFun := recentre
  left_inv p := by
    simp only [recentre, shift_shift, add_neg_cancel, shift_zero]
  right_inv p := by
    simp only [recentre, shift_shift_neg]
  measurable_toFun := measurable_fst.prodMk measurable_shiftPair
  measurable_invFun := measurable_recentre

private abbrev ρ : ℝ := Real.pi⁻¹

theorem Γ_eq_map :
    Γ = (((ENNReal.ofReal ρ) • (volume : Measure ℂ)).prod palmLaw).map laboratory := by
  rw [Γ, Gamma_one_eq_map, Measure.map_map (by fun_prop)
    ((measurable_pi_iff.2 fun _ => measurable_fst).prodMk measurable_shiftPair)]
  rfl

/-- Restriction in the tag coordinate of the laboratory one-Campbell measure. -/
def Γwindow (A : Set ℂ) : Measure (ℂ × Conf) := Γ.restrict (A ×ˢ univ)

private def rootedWindow (A : Set ℂ) : Measure (ℂ × Conf) :=
  ((volume : Measure ℂ).restrict A).prod palmLaw

theorem Γwindow_eq_map (A : Set ℂ) (hA : MeasurableSet A) :
    Γwindow A = ((ENNReal.ofReal ρ) • rootedWindow A).map laboratory := by
  rw [Γwindow, Γ_eq_map, Measure.restrict_map laboratory.measurable (hA.prod MeasurableSet.univ)]
  change Measure.map laboratory
    ((((ENNReal.ofReal ρ) • (volume : Measure ℂ)).prod palmLaw).restrict (A ×ˢ univ)) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_smul, Measure.prod_smul_left,
    rootedWindow]

/-- The raw centered force cutoff, before passing to an equivalence class. -/
def bCutoff (r : ℝ) (η : Conf) : ℂ := -conj (poleCutoff r η)

theorem bCutoff_memLp (r : ℝ) : MemLp (bCutoff r) 2 palmLaw := by
  apply (forceOfLp_memLp (poleCutoffLp r)).ae_eq
  exact ((pole_memLp r).coeFn_toLp).fun_comp (fun z : ℂ => -conj z)

theorem tendsto_bCutoffLp :
    Tendsto (fun r => (bCutoff_memLp r).toLp (bCutoff r))
      atTop (𝓝 (Force2.b_memLp.toLp Force2.b)) := by
  apply Force2.tendsto_forceCutoffLp.congr'
  exact Eventually.of_forall fun r => Lp.ext <|
    ((forceOfLp_memLp (poleCutoffLp r)).coeFn_toLp.trans
      (((pole_memLp r).coeFn_toLp).fun_comp (fun z : ℂ => -conj z))).trans
        (bCutoff_memLp r).coeFn_toLp.symm

/-- The log derivative obtained from the Palm force. -/
def d_b (p : ℂ × Conf) : ℂ := (2 : ℝ) • Force2.b (recentre p).2

/-- The centered laboratory cutoff, using the raw finite sum in rooted coordinates. -/
def d_r (r : ℝ) (p : ℂ × Conf) : ℂ := (2 : ℝ) • bCutoff r (recentre p).2

theorem d_r_laboratory (r : ℝ) (x : ℂ) (η : Conf) :
    d_r r (x, shift x η) = (2 : ℝ) • bCutoff r η := by
  simp [d_r, recentre, shift_shift, shift_zero]

theorem d_b_laboratory (x : ℂ) (η : Conf) :
    d_b (x, shift x η) = (2 : ℝ) • Force2.b η := by
  simp [d_b, recentre, shift_shift, shift_zero]

/-- Laboratory form of the strict centered cutoff. Here the remainder measure has
already had the tagged occurrence removed. -/
theorem d_r_eq_laboratory_integral (r : ℝ) (x : ℂ) (ζ : Conf) :
    d_r r (x, ζ) = (2 : ℝ) • (-conj (∫ z, poleIntegrand r (z - x) ∂ζ.toMeasure)) := by
  unfold d_r bCutoff poleCutoff statistic
  change (2 : ℝ) • (-conj (∫ z, poleIntegrand r z ∂(shift (-x) ζ).toMeasure)) = _
  rw [shift_toMeasure, integral_map (measurable_add_const (-x)).aemeasurable
    (measurable_poleIntegrand r).aestronglyMeasurable]
  rfl

/-- The centered cutoff is the sum of the translated reciprocal over remainder occurrences. -/
theorem d_r_eq_laboratory_sum (r : ℝ) (x : ℂ) (ζ : Conf) :
    d_r r (x, ζ) =
      (2 : ℝ) • (-conj (∑' o : Occ ζ, poleIntegrand r (o.1 - x))) := by
  have hm : Measurable (fun z : ℂ => poleIntegrand r (z - x)) :=
    (measurable_poleIntegrand r).comp (measurable_sub_const x)
  have hi : Integrable (fun z : ℂ => poleIntegrand r (z - x)) ζ.toMeasure := by
    have h := integrable_poleIntegrand r (shift (-x) ζ)
    rw [shift_toMeasure] at h
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (integrable_map_measure (measurable_poleIntegrand r).aestronglyMeasurable
        (measurable_add_const (-x)).aemeasurable).1 h
  have he : (∫ z, poleIntegrand r (z - x) ∂ζ.toMeasure) =
      ∑' o : Occ ζ, poleIntegrand r (o.1 - x) := by
    rw [toMeasure_eq_sum] at hi ⊢
    rw [integral_sum_measure hi]
    simp only [integral_dirac' _ _ hm.stronglyMeasurable]
  rw [d_r_eq_laboratory_integral, he]

private theorem measurable_b : Measurable Force2.b :=
  (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable Force2.S).measurable).neg

private theorem measurable_bCutoff (r : ℝ) : Measurable (bCutoff r) :=
  (Complex.continuous_conj.measurable.comp (measurable_poleCutoff r)).neg

theorem measurable_d_b : Measurable d_b :=
  (measurable_b.comp (measurable_snd.comp measurable_recentre)).const_smul (2 : ℝ)

theorem measurable_d_r (r : ℝ) : Measurable (d_r r) :=
  ((measurable_bCutoff r).comp (measurable_snd.comp measurable_recentre)).const_smul (2 : ℝ)

private theorem memLp_lift {f : Conf → ℂ} (hf : MemLp f 2 palmLaw)
    (A : Set ℂ) (hA : MeasurableSet A) (hfin : Bornology.IsBounded A) :
    MemLp (fun p : ℂ × Conf => (2 : ℝ) • f (recentre p).2) 2 (Γwindow A) := by
  let μ := (volume : Measure ℂ).restrict A
  let _ : IsFiniteMeasure μ := ⟨by simpa [μ] using hfin.measure_lt_top (μ := (volume : Measure ℂ))⟩
  have h := hf.comp_snd (μ := μ)
  have H : MeasurePreserving laboratory ((ENNReal.ofReal ρ) • rootedWindow A) (Γwindow A) :=
    ⟨laboratory.measurable, (Γwindow_eq_map A hA).symm⟩
  exact ((h.const_smul (2 : ℝ)).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
    (H.symm laboratory)

theorem d_b_memLp {A : Set ℂ} (hA : MeasurableSet A) (hfin : Bornology.IsBounded A) :
    MemLp d_b 2 (Γwindow A) := memLp_lift Force2.b_memLp A hA hfin

theorem d_r_memLp (r : ℝ) {A : Set ℂ} (hA : MeasurableSet A) (hfin : Bornology.IsBounded A) :
    MemLp (d_r r) 2 (Γwindow A) := memLp_lift (bCutoff_memLp r) A hA hfin

private theorem finite_Γwindow {A : Set ℂ} (hA : MeasurableSet A) (hfin : Bornology.IsBounded A) :
    IsFiniteMeasure (Γwindow A) := by
  constructor
  have hμ := hfin.measure_lt_top (μ := (volume : Measure ℂ))
  rw [Γwindow_eq_map A hA, Measure.map_apply laboratory.measurable MeasurableSet.univ,
    preimage_univ, Measure.smul_apply, rootedWindow, ← univ_prod_univ, Measure.prod_prod]
  simp only [measure_univ, mul_one, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ

theorem integrable_d_b_window {A : Set ℂ} (hA : MeasurableSet A) (hfin : Bornology.IsBounded A) :
    Integrable d_b (Γwindow A) := by
  let _ := finite_Γwindow hA hfin
  exact (d_b_memLp hA hfin).integrable (by norm_num)

private theorem norm_toLp_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℂ}
    (hg : MemLp g 2 μ) : ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℝ _ _ _ _ (hg.toLp g), L2.inner_def]
  simp only [RCLike.re_to_real, real_inner_self_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

/-- The bounded-window squared integral transfer, with both factors of two explicit. -/
theorem cutoff_integral_sq {A : Set ℂ} (hA : MeasurableSet A) (r : ℝ) :
    (∫ p, ‖d_r r p - d_b p‖ ^ 2 ∂Γwindow A) =
      4 * Real.pi⁻¹ * ((volume : Measure ℂ) A).toReal *
        ∫ η, ‖bCutoff r η - Force2.b η‖ ^ 2 ∂palmLaw := by
  have hm : Measurable (fun p => ‖d_r r p - d_b p‖ ^ 2) :=
    ((measurable_d_r r).sub measurable_d_b).norm.pow_const 2
  rw [Γwindow_eq_map A hA, integral_map laboratory.measurable.aemeasurable hm.aestronglyMeasurable]
  have h (p : ℂ × Conf) : ‖d_r r (laboratory p) - d_b (laboratory p)‖ ^ 2 =
      4 * ‖bCutoff r p.2 - Force2.b p.2‖ ^ 2 := by
    change ‖d_r r (p.1, shift p.1 p.2) - d_b (p.1, shift p.1 p.2)‖ ^ 2 = _
    rw [d_r_laboratory, d_b_laboratory, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, mul_pow]
    norm_num
  simp_rw [h]
  rw [integral_smul_measure, rootedWindow, integral_fun_snd
    (fun η => 4 * ‖bCutoff r η - Force2.b η‖ ^ 2), integral_const_mul,
    measureReal_def, Measure.restrict_apply_univ, ENNReal.toReal_ofReal (by positivity : 0 ≤ ρ)]
  simp only [smul_eq_mul]
  ring

/-- The exact norm identity on the laboratory Campbell window. -/
theorem cutoff_norm_sq {A : Set ℂ} (hA : MeasurableSet A) (hfin : Bornology.IsBounded A)
    (r : ℝ) :
    ‖(d_r_memLp r hA hfin).toLp (d_r r) - (d_b_memLp hA hfin).toLp d_b‖ ^ 2 =
      4 * Real.pi⁻¹ * ((volume : Measure ℂ) A).toReal *
        ‖(bCutoff_memLp r).toLp (bCutoff r) - Force2.b_memLp.toLp Force2.b‖ ^ 2 := by
  rw [← MemLp.toLp_sub, ← MemLp.toLp_sub, norm_toLp_sq, norm_toLp_sq]
  exact cutoff_integral_sq hA r

theorem tendsto_d_rLp {A : Set ℂ} (hA : MeasurableSet A) (hfin : Bornology.IsBounded A) :
    Tendsto (fun r => (d_r_memLp r hA hfin).toLp (d_r r)) atTop
      (𝓝 ((d_b_memLp hA hfin).toLp d_b)) := by
  have ht : Tendsto (fun _ : ℝ => Force2.b_memLp.toLp Force2.b) atTop
      (𝓝 (Force2.b_memLp.toLp Force2.b)) := tendsto_const_nhds
  have h := tendsto_bCutoffLp.sub ht
  simp only [sub_self] at h
  have h₂ := (h.norm.pow 2).const_mul (4 * Real.pi⁻¹ * ((volume : Measure ℂ) A).toReal)
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at h₂
  simp_rw [← cutoff_norm_sq hA hfin] at h₂
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, dist_eq_norm] using h₂.sqrt

/-- The same centered cutoffs converge locally in (L^1) on the laboratory measure. -/
theorem tendsto_cutoff_integral_norm {A : Set ℂ} (hA : MeasurableSet A) (hb : Bornology.IsBounded A) :
    Tendsto (fun r => ∫ p, ‖d_r r p - d_b p‖ ∂Γwindow A) atTop (𝓝 0) := by
  let μ := Γwindow A
  let _ : IsFiniteMeasure μ := finite_Γwindow hA hb
  let B := (d_b_memLp hA hb).toLp d_b
  let L (r : ℝ) := (d_r_memLp r hA hb).toLp (d_r r)
  have hL : Tendsto L atTop (𝓝 B) := tendsto_d_rLp hA hb
  have hC : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hsub := hL.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ => B) atTop (𝓝 B))
  have ht : Tendsto (fun r => ‖L r - B‖ * Real.sqrt (μ.real univ)) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using hsub.norm.mul_const (Real.sqrt (μ.real univ))
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _ ht
  intro r
  let v : ℂ × Conf → ℂ := fun p => d_r r p - d_b p
  have hv : MemLp v 2 μ := (d_r_memLp r hA hb).sub (d_b_memLp hA hb)
  have hi := integral_mul_le_Lp_mul_Lq_of_nonneg (f := fun p => ‖v p‖)
    (g := fun _ => (1 : ℝ)) hC (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ => zero_le_one)
    (by simpa using hv.norm) (memLp_const 1)
  have hv₂ : (∫ p, ‖v p‖ ^ 2 ∂μ) = ‖L r - B‖ ^ 2 := by
    have he := norm_toLp_sq (g := (d_r r - d_b)) ((d_r_memLp r hA hb).sub (d_b_memLp hA hb))
    rw [MemLp.toLp_sub] at he
    exact he.symm
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, mul_one, one_pow, integral_const, smul_eq_mul] at hi
  rw [hv₂, Real.sqrt_sq (norm_nonneg _)] at hi
  exact hi

/-! ### The reverse bridge on Laplace tests -/

open private sum_mem_Csector D_sum compactSupport_gradient continuous_gradient_of_contDiff
  from Ginibre.Static.GaussMem
open private measurable_plainDir count_memL1 from Ginibre.Dyn.IBPCore

/-- Exponential of minus the sum of the one-particle test. -/
def laplace (q : ℂ → ℝ) (ζ : Conf) : ℝ := Real.exp (-(∫ z, q z ∂ζ.toMeasure))

theorem laplace_mem_Csector {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    laplace q ∈ Csector :=
  comp_mem_Csector (contDiff_id.neg.exp) (sum_mem_Csector hq hc)

private theorem laplace_nonneg (q : ℂ → ℝ) (ζ : Conf) : 0 ≤ laplace q ζ := (Real.exp_pos _).le

theorem laplace_le_one {q : ℂ → ℝ} (hn : ∀ z, 0 ≤ q z) (ζ : Conf) : laplace q ζ ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hn))

private theorem laplace_shift (q : ℂ → ℝ) (hq : Measurable q) (x : ℂ) (η : Conf) :
    laplace q (shift x η) = laplace (fun z => q (z + x)) η := by
  unfold laplace
  rw [shift_toMeasure, integral_map (measurable_add_const x).aemeasurable hq.aestronglyMeasurable]

private theorem laplace_shift_mem {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) (x : ℂ) :
    (fun η => laplace q (shift x η)) ∈ Csector := by
  simp_rw [laplace_shift q hq.continuous.measurable]
  exact laplace_mem_Csector (hq.comp (contDiff_id.add contDiff_const))
    (hc.comp_homeomorph (IsometryEquiv.addRight x).toHomeomorph)

private theorem D_shift (F : Conf → ℝ) (x : ℂ) (η : Conf) :
    GinInst.kin.D (fun ζ => F (shift x ζ)) η = GinInst.kin.D F (shift x η) := by
  unfold Kinematics.D
  change gradient (fun a => F (shift x (shift a η))) 0 = gradient (fun a => F (shift a (shift x η))) 0
  congr 1
  funext a
  rw [shift_shift, shift_shift, add_comm]

private theorem D_laplace {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) (η : Conf) :
    GinInst.kin.D (laplace q) η = (-laplace q η) • ∫ z, gradient q z ∂η.toMeasure := by
  let Q : Conf → ℝ := fun ξ => ∫ z, q z ∂ξ.toMeasure
  let f : ℂ → ℝ := fun a => Q (shift a η)
  have H := (guard_kin_Csector (sum_mem_Csector hq hc)).1 η
  change DifferentiableAt ℝ f 0 at H
  have hderiv : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-f 0)) (f 0) := by
    have h := ((hasDerivAt_id (f 0)).neg.exp)
    change HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-f 0) * -1) (f 0) at h
    simpa only [mul_neg_one] using h
  have h := gradient_comp_hasDerivAt H hderiv
  simp only [f, Q, shift_zero] at h
  rw [← D_sum hq hc η]
  exact h

private theorem exists_grad_envelope {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    ∃ R C : ℝ, 0 ≤ C ∧ (∀ z, ‖gradient q z‖ ≤ C) ∧
      ∀ z ∉ Metric.ball (0 : ℂ) R, gradient q z = 0 := by
  have H := compactSupport_gradient hc
  obtain ⟨R, hR⟩ := H.isCompact.isBounded.subset_ball (0 : ℂ)
  obtain ⟨C, hC⟩ := H.exists_bound_of_continuous (continuous_gradient_of_contDiff hq)
  refine ⟨R, |C|, abs_nonneg _, (fun z => (hC z).trans (le_abs_self _)), fun z hz => ?_⟩
  exact Function.notMem_support.mp fun h => hz (hR (subset_tsupport _ h))

private theorem grad_shift_bound {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q)
    {R C M : ℝ} (_hC : 0 ≤ C) (hg : ∀ z, ‖gradient q z‖ ≤ C)
    (hz : ∀ z ∉ Metric.ball (0 : ℂ) R, gradient q z = 0)
    (x : ℂ) (hx : ‖x‖ ≤ M) (η : Conf) :
    ‖∫ z, gradient q z ∂(shift x η).toMeasure‖ ≤
      C * (η.toMeasure (Metric.ball 0 (R + M))).toReal := by
  let B := Metric.ball (0 : ℂ) (R + M)
  have hm : (η.toMeasure B) ≠ ⊤ := (Metric.isBounded_ball.measure_lt_top (μ := η.toMeasure)).ne
  let _ : IsFiniteMeasure (η.toMeasure.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hm⟩
  rw [shift_toMeasure, integral_map (measurable_add_const x).aemeasurable
    (continuous_gradient_of_contDiff hq).stronglyMeasurable.aestronglyMeasurable]
  have he : (∫ z, gradient q (z + x) ∂η.toMeasure) =
      ∫ z in B, gradient q (z + x) ∂η.toMeasure := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z h
    apply hz
    intro h'
    apply h
    change dist z 0 < R + M
    rw [dist_zero_right]
    have hn : ‖z‖ ≤ ‖z + x‖ + ‖x‖ := by
      simpa using norm_sub_le (z + x) x
    have hv : ‖z + x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using h'
    linarith
  rw [he]
  have h := norm_integral_le_of_norm_le_const (μ := η.toMeasure.restrict B)
    (f := fun z => gradient q (z + x)) (Eventually.of_forall fun z => hg _)
  simpa only [measureReal_def, Measure.restrict_apply_univ] using h

private theorem laplace_D_bound {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) (hn : ∀ z, 0 ≤ q z)
    {R C M : ℝ} (hC : 0 ≤ C) (hg : ∀ z, ‖gradient q z‖ ≤ C)
    (hz : ∀ z ∉ Metric.ball (0 : ℂ) R, gradient q z = 0)
    (x : ℂ) (hx : ‖x‖ ≤ M) (η : Conf) :
    ‖GinInst.kin.D (laplace q) (shift x η)‖ ≤ C * (η.toMeasure (Metric.ball 0 (R + M))).toReal := by
  rw [D_laplace hq hc, norm_smul, norm_neg, Real.norm_of_nonneg (laplace_nonneg _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (laplace_le_one hn _)).trans
    (grad_shift_bound hq hC hg hz x hx η)

private theorem laplace_section_ibp {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q)
    (hn : ∀ z, 0 ≤ q z) (e x : ℂ) :
    (∫ η, inner ℝ e (GinInst.kin.D (laplace q) (shift x η)) ∂palmLaw) =
      2 * ∫ η, inner ℝ e (Force2.b η) * laplace q (shift x η) ∂palmLaw := by
  let g : Conf → ℝ := fun η => laplace q (shift x η)
  have hcore : g ∈ Csector := laplace_shift_mem hq hc x
  obtain ⟨R, C, hC, hG, hZ⟩ := exists_grad_envelope hq hc
  have hi : Integrable (fun η => ‖GinInst.kin.D g η‖) palmLaw := by
    have hm : Measurable (fun η => GinInst.kin.D g η) := by
      have he (η : Conf) := D_laplace hq hc (shift x η)
      simp only [g, D_shift, he]
      have H := (continuous_gradient_of_contDiff hq).stronglyMeasurable.integral_kernel
        (κ := confKernel)
      have ht := measurable_shift x
      exact (((laplace_mem_Csector hq hc).1.comp ht).neg.smul (H.measurable.comp ht))
    apply ((count_memL1 (R + ‖x‖)).const_mul C).mono hm.norm.aestronglyMeasurable
    filter_upwards [] with η
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity : 0 ≤ C *
      (η.toMeasure (Metric.ball 0 (R + ‖x‖))).toReal)]
    change ‖GinInst.kin.D (fun ζ => laplace q (shift x ζ)) η‖ ≤ _
    rw [D_shift]
    exact laplace_D_bound hq hc hn hC hG hZ x le_rfl η
  have hi' : Integrable (fun η => ‖kinD.D g η‖) palmLaw :=
    hi.congr ((kin_D_ae_eq_kinD_D g).fun_comp norm)
  have he := integral_transDir_eq_force_of_bounded e hcore
    (fun η => by rw [abs_of_nonneg (laplace_nonneg _ _)]; exact laplace_le_one hn _) hi'
  have H : (∫ η, inner ℝ e (GinInst.kin.D g η) ∂palmLaw) =
      ∫ η, inner ℝ e (kinD.D g η) ∂palmLaw :=
    integral_congr_ae ((kin_D_ae_eq_kinD_D g).fun_comp (inner ℝ e))
  rw [← H] at he
  simpa only [g, D_shift] using he

/-- The tag derivative with the laboratory remainder fixed. -/
def tagDeriv (e : ℂ) (χ : ℂ → ℝ) (x : ℂ) : ℝ := fderiv ℝ χ x e

private theorem continuous_tagDeriv (e : ℂ) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    Continuous (tagDeriv e χ) := (hχ.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem compactSupport_tagDeriv (e : ℂ) {χ : ℂ → ℝ} (hc : HasCompactSupport χ) :
    HasCompactSupport (tagDeriv e χ) := (hc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L e) rfl

/-- Integration of a laboratory observable in product coordinates. -/
theorem integral_Γ {f : ℂ × Conf → ℝ} (hf : Measurable f) :
    (∫ p, f p ∂Γ) =
      Real.pi⁻¹ * ∫ p, f (laboratory p) ∂(volume : Measure ℂ).prod palmLaw := by
  rw [Γ_eq_map, integral_map laboratory.measurable.aemeasurable hf.aestronglyMeasurable,
    Measure.prod_smul_left, integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ ρ),
    smul_eq_mul]

private theorem integrable_Γ_of_pullback {f : ℂ × Conf → ℝ} (hf : Measurable f)
    (hi : Integrable (f ∘ laboratory) ((volume : Measure ℂ).prod palmLaw)) : Integrable f Γ := by
  rw [Γ_eq_map, Measure.prod_smul_left]
  exact (integrable_map_measure hf.aestronglyMeasurable laboratory.measurable.aemeasurable).2
    (hi.smul_measure ENNReal.ofReal_ne_top)

private theorem integrable_tag_mul {v : ℂ → ℝ} (hv : Integrable v)
    {H : ℂ × Conf → ℝ} (hH : Measurable H) {M : Conf → ℝ} (hM : Integrable M palmLaw)
    (hb : ∀ p : ℂ × Conf, v p.1 ≠ 0 → ‖H p‖ ≤ ‖M p.2‖) :
    Integrable (fun p => v p.1 * H p) ((volume : Measure ℂ).prod palmLaw) := by
  have hm : AEStronglyMeasurable (fun p : ℂ × Conf => v p.1) ((volume : Measure ℂ).prod palmLaw) :=
    hv.aestronglyMeasurable.comp_fst
  refine (hv.norm.mul_prod hM.norm).mono (hm.mul hH.aestronglyMeasurable) ?_
  filter_upwards [] with p
  change ‖v p.1 * H p‖ ≤ ‖‖v p.1‖ * ‖M p.2‖‖
  rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  by_cases hp : v p.1 = 0
  · simp [hp]
  exact mul_le_mul_of_nonneg_left (hb p hp) (norm_nonneg _)

private theorem lab_tensor_integrable (e : ℂ) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) {F : Conf → ℝ} (hF : Measurable F)
    (C : ℝ) (hC : ∀ ζ, ‖F ζ‖ ≤ C) :
    Integrable (fun p => χ p.1 * (F p.2 * inner ℝ e (d_b p))) Γ ∧
    Integrable (fun p => tagDeriv e χ p.1 * F p.2) Γ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (ofTuple (fun _ : Fin 0 => (0 : ℂ))))
  have hχI := hχ.continuous.integrable_of_hasCompactSupport (μ := (volume : Measure ℂ)) hc
  have hdI : Integrable (tagDeriv e χ) volume :=
    (continuous_tagDeriv e hχ).integrable_of_hasCompactSupport (compactSupport_tagDeriv e hc)
  have hmF := hF.comp (measurable_snd.comp laboratory.measurable)
  have hB : Measurable (fun p : ℂ × Conf => inner ℝ e (d_b p)) :=
    measurable_const.inner measurable_d_b
  refine ⟨integrable_Γ_of_pullback ((hχ.continuous.measurable.comp measurable_fst).mul
    ((hF.comp measurable_snd).mul hB)) ?_, integrable_Γ_of_pullback
      (((continuous_tagDeriv e hχ).measurable.comp measurable_fst).mul (hF.comp measurable_snd)) ?_⟩
  · let M : Conf → ℝ := fun η => (C * ‖e‖ * 2) * ‖Force2.b η‖
    have hM : Integrable M palmLaw := (Force2.b_memLp.integrable (by norm_num)).norm.const_mul _
    apply integrable_tag_mul hχI (hmF.mul (hB.comp laboratory.measurable)) hM
    intro p _
    change ‖F (shift p.1 p.2) * inner ℝ e (d_b (p.1, shift p.1 p.2))‖ ≤ ‖M p.2‖
    rw [d_b_laboratory, norm_mul, Real.norm_of_nonneg (show 0 ≤ M p.2 by dsimp [M]; positivity)]
    have hd : ‖inner ℝ e ((2 : ℝ) • Force2.b p.2)‖ ≤ ‖e‖ * (2 * ‖Force2.b p.2‖) := by
      simpa only [norm_smul, Real.norm_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] using
        (norm_inner_le_norm (𝕜 := ℝ) e ((2 : ℝ) • Force2.b p.2))
    calc
      _ ≤ C * (‖e‖ * (2 * ‖Force2.b p.2‖)) :=
        mul_le_mul (hC _) hd (norm_nonneg _) hC0
      _ = _ := by dsimp [M]; ring
  · exact integrable_tag_mul hdI hmF (integrable_const C) (fun p _ => (hC _).trans (le_abs_self C))

private theorem tag_derivative_shift {F : Conf → ℝ} (hF : F ∈ Csector) (x : ℂ) (η : Conf) (e : ℂ) :
    DifferentiableAt ℝ (fun a : ℂ => F (shift a η)) x ∧
    fderiv ℝ (fun a : ℂ => F (shift a η)) x e =
      inner ℝ e (GinInst.kin.D F (shift x η)) := by
  have hd := hasGradientAt_iff_hasFDerivAt.mp (Kinematics.hasGradientAt_D
    (guard_kin_Csector hF) (shift x η))
  have hd' : HasFDerivAt (fun a => F (GinInst.kin.shift a (shift x η)))
      (InnerProductSpace.toDual ℝ ℂ (GinInst.kin.D F (shift x η))) (x - x) := by rwa [sub_self]
  have ha : HasFDerivAt (fun a : ℂ => a - x) (ContinuousLinearMap.id ℝ ℂ) x :=
    (hasFDerivAt_id x).sub_const x
  have h := HasFDerivAt.comp (f := fun a : ℂ => a - x) x hd' ha
  have he : (fun a : ℂ => F (shift (a - x) (shift x η))) = fun a => F (shift a η) := by
    funext a
    rw [shift_shift, show x + (a - x) = a by abel]
  have h' : HasFDerivAt (fun a : ℂ => F (shift (a - x) (shift x η)))
      (InnerProductSpace.toDual ℝ ℂ (GinInst.kin.D F (shift x η))) x := by
    simpa [GinInst.kin, Function.comp_def] using h
  rw [he] at h'
  exact ⟨h'.differentiableAt, by rw [h'.fderiv, InnerProductSpace.toDual_apply_apply, real_inner_comm]⟩

private theorem laplace_product_ibp {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q)
    (hn : ∀ z, 0 ≤ q z) (e : ℂ) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) :
    (∫ p : ℂ × Conf, χ p.1 * (laplace q p.2 * inner ℝ e (d_b p)) ∂Γ) =
      -∫ p : ℂ × Conf, tagDeriv e χ p.1 * laplace q p.2 ∂Γ := by
  let μ := (volume : Measure ℂ).prod palmLaw
  let F := laplace q
  have hF := laplace_mem_Csector hq hc
  have hC (η : Conf) : ‖F η‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (laplace_nonneg _ _)]
    exact laplace_le_one hn _
  let G := fun p : ℂ × Conf => F (shift p.1 p.2)
  let B := fun p : ℂ × Conf => F p.2 * inner ℝ e (d_b p)
  let J := fun p : ℂ × Conf => inner ℝ e (GinInst.kin.D F (shift p.1 p.2))
  have hg : Measurable G := hF.1.comp measurable_shiftPair
  have hj : Measurable J := (measurable_plainDir hF e).comp measurable_shiftPair
  have hB : Measurable B := (hF.1.comp measurable_snd).mul (measurable_const.inner measurable_d_b)
  have hmL : Measurable fun p : ℂ × Conf => χ p.1 * B p :=
    (hχ.continuous.measurable.comp measurable_fst).mul hB
  have hmR : Measurable fun p : ℂ × Conf => tagDeriv e χ p.1 * F p.2 :=
    ((continuous_tagDeriv e hχ).measurable.comp measurable_fst).mul (hF.1.comp measurable_snd)
  have hχI := hχ.continuous.integrable_of_hasCompactSupport (μ := (volume : Measure ℂ)) hχc
  have hI : Integrable (fun p : ℂ × Conf => χ p.1 * G p) μ :=
    integrable_tag_mul hχI hg (integrable_const (1 : ℝ)) (fun p _ => by simpa using hC (shift p.1 p.2))
  have ⟨iL', iR'⟩ := lab_tensor_integrable e hχ hχc hF.1 1 hC
  let H : MeasurePreserving laboratory (((ENNReal.ofReal ρ) • (volume : Measure ℂ)).prod palmLaw) Γ :=
    ⟨laboratory.measurable, Γ_eq_map.symm⟩
  have unscale {f : ℂ × Conf → ℝ} (hi : Integrable f Γ) :
      Integrable (f ∘ laboratory) μ := by
    have ht := H.integrable_comp_of_integrable hi
    rw [Measure.prod_smul_left] at ht
    exact (integrable_smul_measure (by positivity : ENNReal.ofReal ρ ≠ 0) ENNReal.ofReal_ne_top).1 ht
  have iL : Integrable (fun p : ℂ × Conf => χ p.1 * B (laboratory p)) μ := unscale iL'
  have iR : Integrable (fun p : ℂ × Conf => tagDeriv e χ p.1 * G p) μ := unscale iR'
  obtain ⟨R, C, hC0, hC', hz⟩ := exists_grad_envelope hq hc
  obtain ⟨M, _, hM⟩ := hχc.isCompact.isBounded.exists_pos_norm_lt
  let HJ : Conf → ℝ := fun η => (‖e‖ * C) * (η.toMeasure (Metric.ball 0 (R + M))).toReal
  have iJ : Integrable (fun p : ℂ × Conf => χ p.1 * J p) μ := by
    apply integrable_tag_mul hχI hj ((count_memL1 (R+M)).const_mul (‖e‖ * C))
    intro p hp
    have hx : ‖p.1‖ ≤ M := (hM _ (subset_tsupport _ hp)).le
    change ‖inner ℝ e (GinInst.kin.D F (shift p.1 p.2))‖ ≤ ‖HJ p.2‖
    rw [Real.norm_of_nonneg (show 0 ≤ HJ p.2 by dsimp [HJ]; positivity)]
    calc
      _ ≤ ‖e‖ * ‖GinInst.kin.D F (shift p.1 p.2)‖ := norm_inner_le_norm _ _
      _ ≤ ‖e‖ * (C * (p.2.toMeasure (Metric.ball 0 (R + M))).toReal) :=
        mul_le_mul_of_nonneg_left (laplace_D_bound hq hc hn hC0 hC' hz _ hx _) (norm_nonneg _)
      _ = _ := by dsimp [HJ]; ring
  have hL : (∫ p : ℂ × Conf, χ p.1 * B (laboratory p) ∂μ) =
      ∫ p : ℂ × Conf, χ p.1 * J p ∂μ := by
    rw [integral_prod _ iL, integral_prod _ iJ]
    apply integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (∫ η, χ x * B (laboratory (x, η)) ∂palmLaw) =
      ∫ η, χ x * inner ℝ e (GinInst.kin.D (laplace q) (shift x η)) ∂palmLaw
    rw [integral_const_mul, integral_const_mul, laplace_section_ibp hq hc hn e x]
    congr 1
    have he (η : Conf) : B (laboratory (x, η)) = 2 * (inner ℝ e (Force2.b η) * F (shift x η)) := by
      change F (shift x η) * inner ℝ e (d_b (x, shift x η)) = _
      rw [d_b_laboratory, inner_smul_right]
      ring
    simp_rw [he, integral_const_mul]
    rfl
  have hR : (∫ p : ℂ × Conf, χ p.1 * J p ∂μ) =
      -∫ p : ℂ × Conf, tagDeriv e χ p.1 * G p ∂μ := by
    rw [integral_prod_symm _ iJ, integral_prod_symm _ iR, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [iJ.prod_left_ae, iR.prod_left_ae, hI.prod_left_ae] with η hJ hR hL
    have ht (x : ℂ) := tag_derivative_shift hF x η e
    have hdiff (x : ℂ) : fderiv ℝ (fun a : ℂ => F (shift a η)) x e = J (x, η) :=
      (ht x).2
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := χ) (g := fun a : ℂ => F (shift a η)) (v := e)
      (by simpa [tagDeriv, G] using hR) (by simpa only [hdiff] using hJ)
      (by simpa [G] using hL)
      (fun x _ => hχ.differentiable (by simp) x) (fun x _ => (ht x).1)
    simpa only [hdiff, tagDeriv, G] using h
  rw [show (∫ p : ℂ × Conf, χ p.1 * (laplace q p.2 * inner ℝ e (d_b p)) ∂Γ) =
    ρ * ∫ p : ℂ × Conf, χ p.1 * B (laboratory p) ∂μ from integral_Γ hmL,
    show (∫ p : ℂ × Conf, tagDeriv e χ p.1 * laplace q p.2 ∂Γ) =
    ρ * ∫ p : ℂ × Conf, tagDeriv e χ p.1 * G p ∂μ from integral_Γ hmR, hL, hR]
  ring

/-- (O4.6) for nonnegative compact smooth Laplace tests. -/
theorem integral_logDerivative_laplace {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) (hn : ∀ z, 0 ≤ q z) (e : ℂ)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    (∫ p : ℂ × Conf, χ p.1 * laplace q p.2 * inner ℝ e (d_b p) ∂Γ) =
      -∫ p : ℂ × Conf, tagDeriv e χ p.1 * laplace q p.2 ∂Γ := by
  simp only [mul_assoc]
  exact laplace_product_ibp hq hc hn e hχ hχc

/-! ### The Laplace family determines finite measures -/

open scoped CompactlySupported
open Ginibre.Dyn.UnmarkedDense (Test exists_countable_smooth_tests)

private abbrev NNTest := {q : Test // ∀ z, 0 ≤ q.1 z}

private abbrev qFun (q : NNTest) : ℂ → ℝ := q.1.1

private theorem laplace_add {q r : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (hcq : HasCompactSupport q) (hcr : HasCompactSupport r) (ζ : Conf) :
    laplace (fun z => q z + r z) ζ = laplace q ζ * laplace r ζ := by
  unfold laplace
  rw [integral_add (hq.continuous.integrable_of_hasCompactSupport hcq)
    (hr.continuous.integrable_of_hasCompactSupport hcr), neg_add, Real.exp_add]

private theorem test_decomp (t : Test) :
    ∃ p r : NNTest, ∀ z, t.1 z = qFun p z - qFun r z := by
  let f : ℂ → ℝ := t.1
  obtain ⟨R, hR⟩ := t.1.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℂ)
  obtain ⟨C, hC⟩ := t.1.hasCompactSupport.exists_bound_of_continuous t.1.continuous
  obtain ⟨ψ, hψ, hψ01, hψS, hψ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (s := Metric.ball (0 : ℂ) R) (t := tsupport f) Metric.isOpen_ball (isClosed_tsupport f) hR
  have hψc : HasCompactSupport ψ := HasCompactSupport.intro (isCompact_closedBall 0 R)
    (fun z hz => Function.notMem_support.mp (by rw [hψS]; exact fun h => hz (Metric.ball_subset_closedBall h)))
  let g : ℂ → ℝ := fun z => |C| * ψ z
  have hgd : ContDiff ℝ ∞ g := contDiff_const.mul hψ
  have hgc : HasCompactSupport g := hψc.comp_left (mul_zero _)
  have hg₀ (z : ℂ) : 0 ≤ g z := mul_nonneg (abs_nonneg _) (hψ01 (mem_range_self z)).1
  have hg (z : ℂ) : 0 ≤ f z + g z := by
    by_cases hz : z ∈ tsupport f
    · have he : ψ z = 1 := (hψ1 z).1 hz
      have h₁ : |f z| ≤ |C| := by
        rw [← Real.norm_eq_abs]
        exact (hC z).trans (le_abs_self C)
      have h := (neg_le_neg h₁).trans (neg_abs_le (f z))
      change 0 ≤ f z + |C| * ψ z
      rw [he, mul_one]
      linarith
    · have hfz : f z = 0 := Function.notMem_support.mp fun h => hz (subset_tsupport _ h)
      rw [hfz, zero_add]
      exact hg₀ z
  let p : NNTest := ⟨⟨⟨⟨f + g, t.2.continuous.add hgd.continuous⟩,
    t.1.hasCompactSupport.add hgc⟩, t.2.add hgd⟩, hg⟩
  let r : NNTest := ⟨⟨⟨⟨g, hgd.continuous⟩, hgc⟩, hgd⟩, hg₀⟩
  refine ⟨p, r, fun z => ?_⟩
  change f z = f z + g z - g z
  ring

private abbrev Cube (ι : Type*) := ι → Set.Icc (0 : ℝ) 1

private def laplaceCoord {ι : Type*} (q : ι → NNTest) (ζ : Conf) : Cube ι :=
  fun i => ⟨laplace (qFun (q i)) ζ, laplace_nonneg _ _, laplace_le_one (q i).2 _⟩

private theorem measurable_laplaceCoord {ι : Type*} [Countable ι] (q : ι → NNTest) :
    Measurable (laplaceCoord q) :=
  measurable_pi_iff.2 fun i =>
    ((laplace_mem_Csector (q i).1.2 (q i).1.1.hasCompactSupport).1).subtype_mk

private theorem exists_injective_laplaceCoord :
    ∃ (ι : Type) (_ : Countable ι) (q : ι → NNTest), Function.Injective (laplaceCoord q) := by
  classical
  obtain ⟨T, hT, hsep⟩ := exists_countable_smooth_tests
  let _ : Countable T := hT.to_subtype
  choose p r he using fun t : T => test_decomp t.1
  let q : T × Bool → NNTest := fun ⟨t, b⟩ => if b then p t else r t
  refine ⟨T × Bool, inferInstance, q, fun ξ η h => hsep (funext fun t => ?_)⟩
  have eqLap (b : Bool) : laplace (qFun (q (t, b))) ξ = laplace (qFun (q (t, b))) η :=
    congrArg Subtype.val (congrFun h (t, b))
  have hp := Real.exp_injective (eqLap true)
  have hr := Real.exp_injective (eqLap false)
  simp only [q, ite_true, Bool.false_eq_true, ite_false, neg_inj] at hp hr
  have hi (ζ : Conf) :
      ζ.stat t.1.1 = (∫ z, qFun (p t) z ∂ζ.toMeasure) - ∫ z, qFun (r t) z ∂ζ.toMeasure := by
    unfold Conf.stat
    simp_rw [he t]
    exact integral_sub (ζ.integrable (p t).1.1) (ζ.integrable (r t).1.1)
  change ξ.stat t.1.1 = η.stat t.1.1
  rw [hi, hi, hp, hr]

private def coord {ι : Type*} (i : ι) : C(Cube ι, ℝ) :=
  ⟨fun u => (u i : ℝ), continuous_subtype_val.comp (continuous_apply i)⟩

/-- Continuous functions whose pullback is a single admissible Laplace test form a monoid. -/
private def laplaceMonoid {ι : Type*} (H : Conf → Cube ι) : Submonoid C(Cube ι, ℝ) where
  carrier := {f | ∃ q : NNTest, ∀ ζ, f (H ζ) = laplace (qFun q) ζ}
  one_mem' := by
    let q : NNTest := ⟨⟨0, contDiff_const⟩, fun _ => le_rfl⟩
    exact ⟨q, fun ζ => by simp [laplace, q, qFun, ContinuousMap.one_apply]⟩
  mul_mem' := by
    rintro f g ⟨q, hq⟩ ⟨r, hr⟩
    let qr : NNTest := ⟨⟨q.1.1 + r.1.1, q.1.2.add r.1.2⟩,
      fun z => add_nonneg (q.2 z) (r.2 z)⟩
    refine ⟨qr, fun ζ => ?_⟩
    rw [ContinuousMap.mul_apply, hq, hr]
    exact (laplace_add q.1.2 r.1.2 q.1.1.hasCompactSupport r.1.1.hasCompactSupport ζ).symm

private def integralLinear {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] : C(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂μ
  map_add' f g := integral_add
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' c f := integral_smul c f

private theorem integralLinear_norm_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (f : C(X, ℝ)) :
    ‖integralLinear μ f‖ ≤ μ.real univ * ‖f‖ := by
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall f.norm_coe_le_norm)

/-- Agreement on the nonnegative compact smooth Laplace family determines a finite measure. -/
theorem measure_eq_of_laplace {μ ν : Measure Conf} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (q : ℂ → ℝ), ContDiff ℝ ∞ q → HasCompactSupport q → (∀ z, 0 ≤ q z) →
      (∫ ζ, laplace q ζ ∂μ) = ∫ ζ, laplace q ζ ∂ν) : μ = ν := by
  classical
  obtain ⟨ι, hι, q, hq⟩ := exists_injective_laplaceCoord
  let _ : Countable ι := hι
  let X := Cube ι
  let H : Conf → X := laplaceCoord q
  have hH : Measurable H := measurable_laplaceCoord q
  let μ' := μ.map H
  let ν' := ν.map H
  let _ : IsFiniteMeasure μ' := Measure.isFiniteMeasure_map μ H
  let _ : IsFiniteMeasure ν' := Measure.isFiniteMeasure_map ν H
  apply (hH.measurableEmbedding hq).map_injective
  change μ' = ν'
  let L := integralLinear μ' - integralLinear ν'
  have hL (f : C(X, ℝ)) : ‖L f‖ ≤ (μ'.real univ + ν'.real univ) * ‖f‖ := by
    exact (norm_sub_le _ _).trans (by
      rw [add_mul]
      exact add_le_add (integralLinear_norm_le μ' f) (integralLinear_norm_le ν' f))
  let Λ := L.mkContinuous _ hL
  have hclosed : IsClosed {f : C(X, ℝ) | L f = 0} := isClosed_eq Λ.continuous continuous_const
  let A : Subalgebra ℝ C(X, ℝ) := Algebra.adjoin ℝ (Set.range (coord (ι := ι)))
  have hgen : Set.range (coord (ι := ι)) ⊆ (laplaceMonoid H : Set C(X, ℝ)) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨q i, fun _ => rfl⟩
  have hvan : (A : Set C(X, ℝ)) ⊆ {f | L f = 0} := by
    change (A.toSubmodule : Set C(X, ℝ)) ⊆ (L.ker : Set C(X, ℝ))
    dsimp only [A]
    rw [Algebra.adjoin_eq_span]
    apply Submodule.span_le.2
    intro f hf
    obtain ⟨t, ht⟩ := (Submonoid.closure_le.2 hgen) hf
    change (∫ x, f x ∂μ') - (∫ x, f x ∂ν') = 0
    rw [integral_map hH.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map hH.aemeasurable f.continuous.aestronglyMeasurable]
    simp_rw [ht]
    exact sub_eq_zero.2 (h _ t.1.2 t.1.1.hasCompactSupport t.2)
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact ⟨coord i, ⟨coord i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩,
      fun he => hi (Subtype.ext he)⟩
  have he := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hAll (f : C(X, ℝ)) : L f = 0 := by
    apply closure_minimal hvan hclosed
    change f ∈ (A.topologicalClosure : Set C(X, ℝ))
    rw [he]
    trivial
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact sub_eq_zero.mp (hAll f.toContinuousMap)

/-! ### The laboratory tensor identity for bounded Borel remainder tests -/

private def weight (e : ℂ) (χ : ℂ → ℝ) (p : ℂ × Conf) : ℝ :=
  χ p.1 * inner ℝ e (d_b p) + tagDeriv e χ p.1

private theorem measurable_weight (e : ℂ) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    Measurable (weight e χ) :=
  ((hχ.continuous.measurable.comp measurable_fst).mul
    (measurable_const.inner measurable_d_b)).add
      ((continuous_tagDeriv e hχ).measurable.comp measurable_fst)

private theorem integrable_weight (e : ℂ) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) : Integrable (weight e χ) Γ := by
  obtain ⟨hL, hR⟩ := lab_tensor_integrable e hχ hχc (measurable_const (a := (1 : ℝ))) 1
    (fun _ => by simp)
  have ha := hL.add hR
  change Integrable (fun p : ℂ × Conf => χ p.1 * ((1 : ℝ) * inner ℝ e (d_b p)) +
    tagDeriv e χ p.1 * 1) Γ at ha
  change Integrable (fun p : ℂ × Conf => χ p.1 * inner ℝ e (d_b p) + tagDeriv e χ p.1) Γ
  simpa only [one_mul, mul_one] using ha

private theorem split_weight {X : Type*} [MeasurableSpace X] {m : Measure X} {w : X → ℝ}
    (hw : Measurable w) (hI : Integrable w m) {g : X → ℝ} (hg : Measurable g)
    (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    (∫ x, g x ∂m.withDensity (fun x => ENNReal.ofReal (w x))) -
      (∫ x, g x ∂m.withDensity (fun x => ENNReal.ofReal (-w x))) =
    ∫ x, w x * g x ∂m := by
  have hplus : Measurable (fun x => ENNReal.ofReal (w x)) := hw.ennreal_ofReal
  have hminus : Measurable (fun x => ENNReal.ofReal (-w x)) := hw.neg.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hplus
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hminus
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal']
  have hi (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ ‖w x‖) :
      Integrable (fun x => f x * g x) m := by
    have hfI := hI.mono hf.aestronglyMeasurable (Eventually.of_forall hb)
    simpa only [mul_comm] using hfI.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hC)
  have hP := hi (fun x => max (w x) 0) (hw.max measurable_const) (fun x => by
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _))
  have hN := hi (fun x => max (-w x) 0) (hw.neg.max measurable_const) (fun x => by
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (neg_le_abs _) (abs_nonneg _))
  rw [← integral_sub hP hN]
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  change max (w x) 0 * g x - max (-w x) 0 * g x = _
  rcases le_or_gt 0 (w x) with hp | hp
  · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)]
    ring
  · rw [max_eq_right hp.le, max_eq_left (neg_nonneg.mpr hp.le)]
    ring

private theorem finite_density_ofReal {X : Type*} [MeasurableSpace X] {m : Measure X}
    {w : X → ℝ} (hI : Integrable w m) :
    IsFiniteMeasure (m.withDensity (fun x => ENNReal.ofReal (w x))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hI.lintegral_lt_top

/-- The exact signed laboratory identity (O4.6), strengthened to bounded Borel remainder tests. -/
theorem integral_logDerivative (e : ℂ) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {F : Conf → ℝ} (hF : Measurable F)
    (C : ℝ) (hFC : ∀ ζ, ‖F ζ‖ ≤ C) :
    (∫ p : ℂ × Conf, χ p.1 * F p.2 * inner ℝ e (d_b p) ∂Γ) =
      -∫ p : ℂ × Conf, tagDeriv e χ p.1 * F p.2 ∂Γ := by
  let w := weight e χ
  let μp := Γ.withDensity (fun p => ENNReal.ofReal (w p))
  let μn := Γ.withDensity (fun p => ENNReal.ofReal (-w p))
  let μ := μp.map (Prod.snd : ℂ × Conf → Conf)
  let ν := μn.map (Prod.snd : ℂ × Conf → Conf)
  have hm : Measurable w := measurable_weight e hχ
  have hi : Integrable w Γ := integrable_weight e hχ hχc
  let _ : IsFiniteMeasure μp := finite_density_ofReal hi
  let _ : IsFiniteMeasure μn := finite_density_ofReal hi.neg
  let _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map μp Prod.snd
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μn Prod.snd
  have weighted {G : Conf → ℝ} (hG : Measurable G) (K : ℝ) (hK : ∀ ζ, ‖G ζ‖ ≤ K) :
      (∫ ζ, G ζ ∂μ) - (∫ ζ, G ζ ∂ν) =
        (∫ p, χ p.1 * G p.2 * inner ℝ e (d_b p) ∂Γ) +
          (∫ p, tagDeriv e χ p.1 * G p.2 ∂Γ) := by
    have ⟨hL, hR⟩ := lab_tensor_integrable e hχ hχc hG K hK
    change (∫ ζ, G ζ ∂μp.map Prod.snd) - (∫ ζ, G ζ ∂μn.map Prod.snd) = _
    rw [integral_map measurable_snd.aemeasurable hG.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hG.aestronglyMeasurable]
    have hs := split_weight hm hi (g := fun p => G p.2) (hG.comp measurable_snd) K (fun p => hK p.2)
    change (∫ p, G p.2 ∂μp) - (∫ p, G p.2 ∂μn) = ∫ p, w p * G p.2 ∂Γ at hs
    rw [hs]
    have he (p : ℂ × Conf) : w p * G p.2 =
        χ p.1 * (G p.2 * inner ℝ e (d_b p)) + tagDeriv e χ p.1 * G p.2 := by
      dsimp [w, weight]
      ring
    simp_rw [he, integral_add hL hR, mul_assoc]
  have he : μ = ν := by
    apply measure_eq_of_laplace
    intro q hq hqc hq0
    apply sub_eq_zero.mp
    rw [weighted (laplace_mem_Csector hq hqc).1 1
        (fun ζ => by rw [Real.norm_of_nonneg (laplace_nonneg _ _)]; exact laplace_le_one hq0 ζ),
      integral_logDerivative_laplace hq hqc hq0 e hχ hχc, neg_add_cancel]
  have hz := weighted hF C hFC
  rw [he, sub_self] at hz
  linarith


theorem VAR_A4 :
    (∀ (A : Set ℂ), MeasurableSet A → Bornology.IsBounded A → Integrable d_b (Γwindow A)) ∧
    (∀ (e : ℂ) (χ : ℂ → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∀ (F : Conf → ℝ), F ∈ Csector → (∃ C : ℝ, ∀ ζ, ‖F ζ‖ ≤ C) →
      (∫ p : ℂ × Conf, χ p.1 * F p.2 * inner ℝ e (d_b p) ∂Γ) =
        -∫ p : ℂ × Conf, tagDeriv e χ p.1 * F p.2 ∂Γ) ∧
    (∀ (A : Set ℂ) (hA : MeasurableSet A) (hfin : Bornology.IsBounded A),
      Tendsto (fun r => (d_r_memLp r hA hfin).toLp (d_r r)) atTop
        (𝓝 ((d_b_memLp hA hfin).toLp d_b))) := by
  refine ⟨fun _ => integrable_d_b_window, ?_, ?_⟩
  · intro e χ hχ hc F hF ⟨C, hC⟩
    exact integral_logDerivative e hχ hc hF.1 C hC
  · exact fun _ => tendsto_d_rLp

end
end Ginibre.Dyn.VarA4
