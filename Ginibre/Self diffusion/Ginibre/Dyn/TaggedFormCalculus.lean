import Ginibre.Dyn.TaggedCutoff
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Scalar composition and the Dirichlet property of the closed one-mark Ginibre form. -/

namespace Ginibre.Dyn.TaggedFormCalculus

open Filter Function MeasureTheory Set
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core Ginibre.Static GinibreLimit
open GinibrePalm
open Ginibre.Dyn.TaggedCore Ginibre.Dyn.TaggedForm
open Ginibre.Dyn.TaggedCutoff (BoundedCore boundedCoreEmbed denseRange_boundedCoreEmbed)
open scoped BigOperators ContDiff ENNReal NNReal Polynomial Topology

noncomputable section

/-- The reduced one-Campbell reference measure is s-finite. -/
instance instSFiniteGamma : SFinite Γ := by
  let f : ℂ × Conf → Lab := fun p => (p.1, shift p.1 p.2)
  have hf : Measurable f := measurable_fst.prodMk measurable_shiftPair
  have hr : Measurable (fun y : (Fin 1 → ℂ) × Conf => (y.1 0, y.2)) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
  have hw : Measurable (fun p : ℂ × Conf =>
      ((fun _ => p.1 : Fin 1 → ℂ), shift p.1 p.2)) :=
    (measurable_pi_iff.2 fun _ => measurable_fst).prodMk measurable_shiftPair
  change SFinite ((Gamma (ginInf : Measure Conf) 1).map (fun y => (y.1 0, y.2)))
  rw [Gamma_one_eq_map, Measure.map_map hr hw]
  change SFinite ((((ENNReal.ofReal Real.pi⁻¹) • (volume : Measure ℂ)).prod palmLaw).map f)
  infer_instance

/-- Lift any base almost-everywhere predicate to the pointed reference measure. -/
theorem ae_lift_lab_fst {P : Lab → Prop} (h : ∀ᵐ q ∂Γ, P q) :
    ∀ᵐ q ∂Γsharp, P q.1 := by
  let S := (toMeasurable Γ {q | ¬ P q})ᶜ
  have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hS' : ∀ᵐ q ∂Γ, q ∈ S := by
    rw [ae_iff]
    change Γ ((toMeasurable Γ {q | ¬ P q})ᶜ)ᶜ = 0
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.1 h
  exact (MarkedWindowBounds.ae_lift_lab hS hS').mono fun q hq =>
    not_not.mp fun hn => hq (subset_toMeasurable _ _ hn)

/-- A raw tensor sum is differentiable along both laboratory motions. -/
theorem labTensor_differentiable {F : Lab → ℝ} (hF : F ∈ LabTensor) :
    (∀ q : Lab, DifferentiableAt ℝ (fun u : ℂ => F (q.1 + u, q.2)) 0) ∧
    (∀ q : PointedLab, DifferentiableAt ℝ
      (fun u : ℂ => F (q.1.1, GinInst.kin.move (q.1.2, q.2) u)) 0) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨φ, g, hφ, _, hg, rfl⟩ := hF
    refine ⟨fun q => ?_, fun q => ?_⟩
    · have hs : DifferentiableAt ℝ (fun u : ℂ => q.1 + u) 0 :=
        (differentiableAt_const q.1).add differentiableAt_id
      exact ((hφ.differentiable (by simp)).differentiableAt.comp (0 : ℂ) hs).mul_const (g q.2)
    · exact ((Kinematics.hasGradientAt_grad (guard_kin_Csector hg)
        (q.1.2, q.2)).differentiableAt).const_mul (φ q.1.1)
  | zero => exact ⟨fun _ => differentiableAt_const _, fun _ => differentiableAt_const _⟩
  | add F G _ _ hF hG =>
    exact ⟨fun q => (hF.1 q).add (hG.1 q), fun q => (hF.2 q).add (hG.2 q)⟩
  | smul c F _ hF =>
    exact ⟨fun q => (hF.1 q).const_smul c, fun q => (hF.2 q).const_smul c⟩

private theorem mul_tensor_generators {F G : Lab → ℝ}
    (hF : ∃ (φ : ℂ → ℝ) (g : Conf → ℝ), ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      g ∈ Csector ∧ F = fun q => φ q.1 * g q.2)
    (hG : ∃ (φ : ℂ → ℝ) (g : Conf → ℝ), ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      g ∈ Csector ∧ G = fun q => φ q.1 * g q.2) :
    F * G ∈ LabTensor := by
  obtain ⟨φ, f, hφ, hcs, hf, rfl⟩ := hF
  obtain ⟨ψ, g, hψ, _, hg, rfl⟩ := hG
  have he : (fun q : Lab => φ q.1 * f q.2) * (fun q : Lab => ψ q.1 * g q.2) =
      (fun q : Lab => (φ * ψ) q.1 * (f * g) q.2) := by
    funext q
    simp only [Pi.mul_apply]
    ring
  rw [he]
  exact tensor_mem_LabTensor (hφ.mul hψ) hcs.mul_right
    (ConfQuasiRegular.mul_mem_Csector hf hg)

/-- The algebraic tensor core is closed under pointwise products. -/
theorem mul_mem_LabTensor {F G : Lab → ℝ} (hF : F ∈ LabTensor) (hG : G ∈ LabTensor) :
    F * G ∈ LabTensor := by
  change F ∈ LabTensor.comap (LinearMap.mulRight ℝ G)
  apply (Submodule.span_le.2 ?_) hF
  intro f hf
  change G ∈ LabTensor.comap (LinearMap.mulLeft ℝ f)
  apply (Submodule.span_le.2 ?_) hG
  intro g hg
  exact mul_tensor_generators hf hg

private theorem gradient_mul {f g : ℂ → ℝ} (hf : DifferentiableAt ℝ f 0)
    (hg : DifferentiableAt ℝ g 0) :
    gradient (fun u => f u * g u) 0 =
      f 0 • gradient g 0 + g 0 • gradient f 0 := by
  have hp := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change gradient (f * g) 0 = _
  unfold gradient
  rw [hp, map_add, map_smul, map_smul]

theorem tagGrad_mul {F G : Lab → ℝ} (hF : F ∈ LabTensor) (hG : G ∈ LabTensor) (q : Lab) :
    tagGrad (F * G) q = F q • tagGrad G q + G q • tagGrad F q := by
  simpa only [add_zero, Prod.eta, tagGrad, Pi.mul_apply] using
    gradient_mul ((labTensor_differentiable hF).1 q) ((labTensor_differentiable hG).1 q)

theorem ae_otherGrad_mul {F G : Lab → ℝ} (hF : F ∈ LabTensor) (hG : G ∈ LabTensor) :
    ∀ᵐ q ∂Γsharp, otherGrad (F * G) q = F q.1 • otherGrad G q + G q.1 • otherGrad F q := by
  filter_upwards [MarkedWindowBounds.ae_move_zero_lab] with q hq
  simpa only [hq, Prod.eta, otherGrad, Pi.mul_apply] using
    gradient_mul ((labTensor_differentiable hF).2 q) ((labTensor_differentiable hG).2 q)

private theorem smul_memLp {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} {a : X → ℝ} {g : X → E} (ha : Measurable a)
    (hg : MemLp g 2 μ) {C : ℝ} (hC : ∀ x, ‖a x‖ ≤ C) :
    MemLp (fun x => a x • g x) 2 μ := by
  refine hg.of_le_mul (c := C) (ha.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- The pointwise product of two bounded raw core trials has finite energy. -/
theorem mul_mem_LabD0 (F G : BoundedCore) : F.1.1 * G.1.1 ∈ LabD0 := by
  obtain ⟨M, hM⟩ := F.2
  obtain ⟨N, hN⟩ := G.2
  obtain ⟨hF, hvF, htF, hoF⟩ := F.1.2
  obtain ⟨hG, hvG, htG, hoG⟩ := G.1.2
  have hmF := measurable_of_mem_LabTensor hF
  have hmG := measurable_of_mem_LabTensor hG
  refine ⟨mul_mem_LabTensor hF hG, smul_memLp hmF hvG hM, ?_, ?_⟩
  · exact MemLp.ae_eq (ae_of_all _ fun q => (tagGrad_mul hF hG q).symm)
      ((smul_memLp hmF htG hM).add (smul_memLp hmG htF hN))
  · exact MemLp.ae_eq (Filter.EventuallyEq.symm (ae_otherGrad_mul hF hG))
      ((smul_memLp (hmF.comp measurable_fst) hoG (fun q => hM q.1)).add
        (smul_memLp (hmG.comp measurable_fst) hoF (fun q => hN q.1)))

/-- Pointwise bounded raw trials form an algebra under products and the core's linear operations. -/
def boundedCoreMul (F G : BoundedCore) : BoundedCore := by
  refine ⟨⟨F.1.1 * G.1.1, mul_mem_LabD0 F G⟩, ?_⟩
  obtain ⟨M, hM⟩ := F.2
  obtain ⟨N, hN⟩ := G.2
  refine ⟨max M 0 * max N 0, fun q => ?_⟩
  change ‖F.1.1 q * G.1.1 q‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul ((hM q).trans (le_max_left _ _)) ((hN q).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

/-- A primitive with vanishing constant coefficient, assembled monomial by monomial. -/
def zeroPrimitive (p : ℝ[X]) : ℝ[X] :=
  p.sum fun n c => Polynomial.monomial (n + 1) (c / (n + 1 : ℝ))

@[simp] theorem zeroPrimitive_eval_zero (p : ℝ[X]) : (zeroPrimitive p).eval 0 = 0 := by
  rw [zeroPrimitive, Polynomial.sum_def, Polynomial.eval_finsetSum]
  simp [Polynomial.eval_monomial]

@[simp] theorem zeroPrimitive_derivative (p : ℝ[X]) : (zeroPrimitive p).derivative = p := by
  unfold zeroPrimitive
  rw [Polynomial.sum_def, Polynomial.derivative_sum]
  calc
    _ = p.sum (fun n c => Polynomial.monomial n c) := by
      rw [Polynomial.sum_def]
      apply Finset.sum_congr rfl
      intro n _
      rw [Polynomial.derivative_monomial_succ, div_mul_cancel₀ _ (by positivity)]
    _ = p := Polynomial.sum_monomial_eq p

/-- Approximation of a smooth scalar map by zero-constant primitives on a symmetric interval. -/
theorem exists_polynomial_primitive_approx {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : φ 0 = 0) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ P : ℝ[X], P.eval 0 = 0 ∧ ∀ s ∈ Icc (-M) M,
      ‖P.eval s - φ s‖ ≤ ε * ‖s‖ ∧ ‖P.derivative.eval s - deriv φ s‖ ≤ ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M (deriv φ)
    (hφ.continuous_deriv (by simp)).continuousOn ε hε
  let P := zeroPrimitive p
  refine ⟨P, zeroPrimitive_eval_zero p, fun s hs => ⟨?_, ?_⟩⟩
  · have hdf (t : ℝ) : HasDerivAt (fun x => P.eval x - φ x)
        (P.derivative.eval t - deriv φ t) t :=
      (P.hasDerivAt t).sub ((hφ.differentiable (by simp) t).hasDerivAt)
    have hd (t : ℝ) (ht : t ∈ Icc (-M) M) :
        ‖deriv (fun x => P.eval x - φ x) t‖ ≤ ε := by
      rw [(hdf t).deriv]
      simpa only [P, zeroPrimitive_derivative, Real.norm_eq_abs] using (hp t ht).le
    have hb := (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hdf t).differentiableAt) hd ⟨neg_nonpos.2 hM, hM⟩ hs
    simpa only [zeroPrimitive_eval_zero, P, h0, sub_self, sub_zero] using hb
  · simpa only [P, zeroPrimitive_derivative, Real.norm_eq_abs] using (hp s hs).le

private theorem pow_succ_mem_LabTensor {F : Lab → ℝ} (hF : F ∈ LabTensor) (n : ℕ) :
    F ^ (n + 1) ∈ LabTensor := by
  induction n with
  | zero => simpa using hF
  | succ n ih => rw [pow_succ]; exact mul_mem_LabTensor ih hF

/-- A polynomial with zero constant term preserves the nonunital tensor core. -/
theorem polynomial_mem_LabTensor {F : Lab → ℝ} (hF : F ∈ LabTensor)
    (P : ℝ[X]) (h0 : P.eval 0 = 0) :
    (fun q => P.eval (F q)) ∈ LabTensor := by
  have he : (fun q => P.eval (F q)) =
      ∑ n ∈ P.support, P.coeff n • F ^ n := by
    funext q
    conv_lhs => rw [← Polynomial.sum_monomial_eq P]
    simp [Polynomial.sum_def, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
      Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
  rw [he]
  apply Submodule.sum_mem
  intro n hn
  have hn0 : n ≠ 0 := by
    intro hz
    subst n
    exact (Polynomial.mem_support_iff.1 hn) ((Polynomial.coeff_zero_eq_eval_zero P).trans h0)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  exact LabTensor.smul_mem _ (pow_succ_mem_LabTensor hF k)

private theorem tagGrad_comp {F : Lab → ℝ} (hF : F ∈ LabTensor) {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (q : Lab) :
    tagGrad (φ ∘ F) q = deriv φ (F q) • tagGrad F q := by
  have h := gradient_comp_hasDerivAt ((labTensor_differentiable hF).1 q)
    (hφ (F (q.1 + 0, q.2))).hasDerivAt
  simpa only [tagGrad, Function.comp_def, add_zero, Prod.eta] using h

private theorem ae_otherGrad_comp {F : Lab → ℝ} (hF : F ∈ LabTensor) {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) :
    ∀ᵐ q ∂Γsharp, otherGrad (φ ∘ F) q = deriv φ (F q.1) • otherGrad F q := by
  filter_upwards [MarkedWindowBounds.ae_move_zero_lab] with q hq
  have h := gradient_comp_hasDerivAt ((labTensor_differentiable hF).2 q)
    (hφ (F (q.1.1, GinInst.kin.move (q.1.2, q.2) 0))).hasDerivAt
  simpa only [otherGrad, Function.comp_def, hq, Prod.eta] using h

private theorem point_mem_Icc {x M : ℝ} (h : ‖x‖ ≤ M) : x ∈ Icc (-M) M :=
  abs_le.mp (by simpa only [Real.norm_eq_abs] using h)

private theorem memLp_comp_bounded (F : BoundedCore) {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hderiv : Continuous (deriv φ)) (h0 : φ 0 = 0) :
    MemLp (φ ∘ F.1.1) 2 Γ ∧
    MemLp (fun q => deriv φ (F.1.1 q) • tagGrad F.1.1 q) 2 Γ ∧
    MemLp (fun q => deriv φ (F.1.1 q.1) • otherGrad F.1.1 q) 2 Γsharp := by
  obtain ⟨M, hM⟩ := F.2
  have hM0 := (norm_nonneg _).trans (hM (0, ofTuple (fun i : Fin 0 => i.elim0)))
  have hm := measurable_of_mem_LabTensor F.1.2.1
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hderiv.continuousOn
  have hdb (q : Lab) : ‖deriv φ (F.1.1 q)‖ ≤ C := hC _ (point_mem_Icc (hM q))
  refine ⟨?_, smul_memLp (hderiv.measurable.comp hm) F.1.2.2.2.1 hdb,
    smul_memLp (hderiv.measurable.comp (hm.comp measurable_fst)) F.1.2.2.2.2
      (fun q => hdb q.1)⟩
  refine F.1.2.2.1.of_le_mul (c := C)
    (hφ.continuous.measurable.comp hm).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  have he := (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hφ x) hC ⟨neg_nonpos.2 hM0, hM0⟩ (point_mem_Icc (hM q))
  simpa only [h0, sub_zero, Function.comp_apply] using he

/-- Polynomial composition is a bounded raw trial. -/
def polynomialCore (F : BoundedCore) (P : ℝ[X]) (h0 : P.eval 0 = 0) : BoundedCore :=
  ⟨⟨fun q => P.eval (F.1.1 q), by
    have hd : Continuous (deriv (fun x => P.eval x)) := by
      rw [show deriv (fun x => P.eval x) = P.derivative.eval from funext (fun _ => P.deriv)]
      exact P.derivative.continuous
    obtain ⟨hv, ht, ho⟩ := memLp_comp_bounded F P.differentiable hd h0
    refine ⟨polynomial_mem_LabTensor F.1.2.1 P h0, hv, ?_, ?_⟩
    · exact MemLp.ae_eq (ae_of_all _ fun q => (tagGrad_comp F.1.2.1 P.differentiable q).symm) ht
    · exact MemLp.ae_eq (Filter.EventuallyEq.symm (ae_otherGrad_comp F.1.2.1 P.differentiable)) ho⟩,
   by
    obtain ⟨M, hM⟩ := F.2
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
      P.continuous.continuousOn
    exact ⟨C, fun q => hC _ (point_mem_Icc (hM q))⟩⟩

private theorem lp_dist_le {X E D : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup D] {μ : Measure X}
    {a b : Lp E 2 μ} {c d : Lp D 2 μ} {C : ℝ}
    (h : ∀ᵐ x ∂μ, ‖a x - b x‖ ≤ C * ‖c x - d x‖) :
    dist a b ≤ C * dist c d := by
  rw [dist_eq_norm_sub, dist_eq_norm_sub]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h, Lp.coeFn_sub a b, Lp.coeFn_sub c d] with x hx hab hcd
  rwa [hab, hcd]

private theorem tendsto_Lp_of_ae_error {X E D : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup D] {μ : Measure X} {u : ℕ → Lp E 2 μ}
    {v : Lp E 2 μ} {d : Lp D 2 μ} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (h : ∀ n, ∀ᵐ q ∂μ, ‖u n q - v q‖ ≤ ε n * ‖d q‖) :
    Tendsto u atTop (𝓝 v) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero (g := fun n => ε n * ‖d‖) (fun _ => norm_nonneg _) (fun n => ?_) ?_
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [h n, Lp.coeFn_sub (u n) v] with q hq he
    rw [he]
    exact hq
  · simpa only [zero_mul] using hε.mul_const ‖d‖

private theorem form_of_triple_limit {u : ℕ → FormSpace}
    {v : LabH} {t : Lp ℂ 2 Γ} {o : Lp ℂ 2 Γsharp}
    (hv : Tendsto (fun n => i (u n)) atTop (𝓝 v))
    (ht : Tendsto (fun n => tagDer (u n)) atTop (𝓝 t))
    (ho : Tendsto (fun n => otherDer (u n)) atTop (𝓝 o)) :
    ∃ w : FormSpace, i w = v ∧ tagDer w = t ∧ otherDer w = o := by
  have hm : (v, t, o) ∈ labGraph.topologicalClosure :=
    labGraph.isClosed_topologicalClosure.mem_of_tendsto
    (hv.prodMk_nhds (ht.prodMk_nhds ho))
    (Eventually.of_forall fun n => T_graph ▸ triple_mem_graph (u n))
  exact ⟨ofGraph (v, t, o) hm, i_ofGraph _ _, tagDer_ofGraph _ _, otherDer_ofGraph _ _⟩

/-- Smooth scalar composition of bounded raw trials on the closed marked graph. -/
theorem smooth_chain_rule_bounded (F : BoundedCore) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (h0 : φ 0 = 0) :
    ∃ v : FormSpace,
      (⇑(i v)) =ᵐ[Γ] (fun q => φ (F.1.1 q)) ∧
      (⇑(tagDer v)) =ᵐ[Γ] (fun q => deriv φ (F.1.1 q) • tagGrad F.1.1 q) ∧
      (⇑(otherDer v)) =ᵐ[Γsharp] (fun q => deriv φ (F.1.1 q.1) • otherGrad F.1.1 q) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨M, hM⟩ := F.2
  have hM0 := (norm_nonneg _).trans (hM (0, ofTuple (fun i : Fin 0 => i.elim0)))
  choose P hP0 hP using fun n => exists_polynomial_primitive_approx hφ h0 hM0 (hε n)
  obtain ⟨hv, ht, ho⟩ := memLp_comp_bounded F (hφ.differentiable (by simp))
    (hφ.continuous_deriv (by simp)) h0
  let f (n : ℕ) : LabD0 := (polynomialCore F (P n) (hP0 n)).1
  let w := hv.toLp (φ ∘ F.1.1)
  let t := ht.toLp (fun q => deriv φ (F.1.1 q) • tagGrad F.1.1 q)
  let o := ho.toLp (fun q => deriv φ (F.1.1 q.1) • otherGrad F.1.1 q)
  have hw : Tendsto (fun n => i (coreEmbed (f n))) atTop (𝓝 w) := by
    simp only [i_coreEmbed]
    apply tendsto_Lp_of_ae_error (d := value F.1) hεt
    intro n
    filter_upwards [MemLp.coeFn_toLp (f n).2.2.1, MemLp.coeFn_toLp hv,
      MemLp.coeFn_toLp F.1.2.2.1] with q h₁ h₂ h₃
    change value (f n) q = (P n).eval (F.1.1 q) at h₁
    change w q = φ (F.1.1 q) at h₂
    change value F.1 q = F.1.1 q at h₃
    rw [h₁, h₂, h₃]
    exact (hP n _ (point_mem_Icc (hM q))).1
  have ht' : Tendsto (fun n => tagDer (coreEmbed (f n))) atTop (𝓝 t) := by
    simp only [tagDer_coreEmbed]
    apply tendsto_Lp_of_ae_error (d := tagClass F.1) hεt
    intro n
    filter_upwards [MemLp.coeFn_toLp (f n).2.2.2.1, MemLp.coeFn_toLp ht,
      MemLp.coeFn_toLp F.1.2.2.2.1] with q h₁ h₂ h₃
    change tagClass (f n) q = tagGrad ((P n).eval ∘ F.1.1) q at h₁
    change t q = deriv φ (F.1.1 q) • tagGrad F.1.1 q at h₂
    change tagClass F.1 q = tagGrad F.1.1 q at h₃
    rw [h₁, h₂, h₃, tagGrad_comp F.1.2.1 (P n).differentiable, (P n).deriv, ← sub_smul, norm_smul]
    exact mul_le_mul_of_nonneg_right (hP n _ (point_mem_Icc (hM q))).2 (norm_nonneg _)
  have ho' : Tendsto (fun n => otherDer (coreEmbed (f n))) atTop (𝓝 o) := by
    simp only [otherDer_coreEmbed]
    apply tendsto_Lp_of_ae_error (d := otherClass F.1) hεt
    intro n
    filter_upwards [MemLp.coeFn_toLp (f n).2.2.2.2, MemLp.coeFn_toLp ho,
      MemLp.coeFn_toLp F.1.2.2.2.2, ae_otherGrad_comp F.1.2.1 (P n).differentiable]
      with q h₁ h₂ h₃ h₄
    change otherClass (f n) q = otherGrad ((P n).eval ∘ F.1.1) q at h₁
    change o q = deriv φ (F.1.1 q.1) • otherGrad F.1.1 q at h₂
    change otherClass F.1 q = otherGrad F.1.1 q at h₃
    rw [h₁, h₂, h₃, h₄, (P n).deriv, ← sub_smul, norm_smul]
    exact mul_le_mul_of_nonneg_right (hP n _ (point_mem_Icc (hM q.1))).2 (norm_nonneg _)
  obtain ⟨v, hv', ht'', ho''⟩ := form_of_triple_limit hw ht' ho'
  exact ⟨v, hv' ▸ MemLp.coeFn_toLp hv, ht'' ▸ MemLp.coeFn_toLp ht, ho'' ▸ MemLp.coeFn_toLp ho⟩

/-- Bounded coefficients converge against an L² limit after almost-everywhere extraction. -/
private theorem weighted_Lp_limit {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} {a : ℕ → X → ℝ} {b : X → ℝ}
    (ma : ∀ n, Measurable (a n)) (mb : Measurable b)
    {C : ℝ≥0} (ha : ∀ n q, ‖a n q‖ ≤ C) (hb : ∀ q, ‖b q‖ ≤ C)
    (hab : ∀ᵐ q ∂μ, Tendsto (fun n => a n q) atTop (𝓝 (b q)))
    {g z : ℕ → Lp E 2 μ} {g₀ : Lp E 2 μ}
    (hg : Tendsto g atTop (𝓝 g₀))
    (hz : ∀ n, (⇑(z n)) =ᵐ[μ] (fun q => a n q • g n q)) :
    ∃ z₀ : Lp E 2 μ, (⇑z₀) =ᵐ[μ] (fun q => b q • g₀ q) ∧ Tendsto z atTop (𝓝 z₀) := by
  let hm (n : ℕ) := smul_memLp (ma n) (Lp.memLp g₀) (ha n)
  let hm₀ := smul_memLp mb (Lp.memLp g₀) hb
  let y (n : ℕ) := (hm n).toLp (fun q => a n q • g₀ q)
  let z₀ := hm₀.toLp (fun q => b q • g₀ q)
  have hy : Tendsto y atTop (𝓝 z₀) := by
    refine tendsto_toLp_of_dominated hm hm₀ ((Lp.memLp g₀).const_smul (2 * (C : ℝ))) ?_ ?_
    · intro n
      refine ae_of_all _ fun q => ?_
      change ‖a n q • g₀ q - b q • g₀ q‖ ≤ ‖(2 * (C : ℝ)) • g₀ q‖
      rw [← sub_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (C : ℝ))]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (norm_sub_le _ _).trans (by linarith [ha n q, hb q])
    · exact hab.mono fun q hq => hq.smul_const _
  refine ⟨z₀, MemLp.coeFn_toLp hm₀, ?_⟩
  apply tendsto_iff_dist_tendsto_zero.2
  have hs : Tendsto (fun n => dist (z n) (y n)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n => (C : ℝ) * dist (g n) g₀)
      (fun _ => dist_nonneg) (fun n => ?_) ?_
    · apply lp_dist_le (c := g n) (d := g₀)
      filter_upwards [hz n, MemLp.coeFn_toLp (hm n)] with q hq hq'
      change y n q = a n q • g₀ q at hq'
      rw [hq, hq', ← smul_sub, norm_smul]
      exact mul_le_mul_of_nonneg_right (ha n q) (norm_nonneg _)
    · simpa only [mul_zero] using (tendsto_iff_dist_tendsto_zero.1 hg).const_mul (C : ℝ)
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (y n) _) ?_
  simpa only [zero_add] using hs.add (tendsto_iff_dist_tendsto_zero.1 hy)

/-- Smooth zero-preserving composition on the closed marked graph, with both chain rules. -/
theorem smooth_chain_rule (u : FormSpace) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : φ 0 = 0) {C : ℝ≥0} (hC : ∀ s, ‖deriv φ s‖ ≤ C) :
    ∃ v : FormSpace,
      (⇑(i v)) =ᵐ[Γ] (fun q => φ (i u q)) ∧
      (⇑(tagDer v)) =ᵐ[Γ] (fun q => deriv φ (i u q) • tagDer u q) ∧
      (⇑(otherDer v)) =ᵐ[Γsharp] (fun q => deriv φ (i u q.1) • otherDer u q) := by
  have hder := hφ.continuous_deriv (by simp)
  have hlip := lipschitzWith_of_nnnorm_deriv_le (C := C) (hφ.differentiable (by simp)) hC
  obtain ⟨s, hs, hst⟩ := mem_closure_iff_seq_limit.1 (denseRange_boundedCoreEmbed u)
  choose f hf using hs
  have hg : Tendsto (fun n => boundedCoreEmbed (f n)) atTop (𝓝 u) := by
    rwa [show (fun n => boundedCoreEmbed (f n)) = s from funext hf]
  have hval : Tendsto (fun n => i (boundedCoreEmbed (f n))) atTop (𝓝 (i u)) :=
    (i.continuous.tendsto u).comp hg
  obtain ⟨k, hk, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
  let F (n : ℕ) : BoundedCore := f (k n)
  let g (n : ℕ) : FormSpace := boundedCoreEmbed (F n)
  have hgt : Tendsto g atTop (𝓝 u) := hg.comp hk.tendsto_atTop
  have hraw (n : ℕ) : (⇑(i (g n))) =ᵐ[Γ] (F n).1.1 := by
    change (⇑(i (coreEmbed (F n).1))) =ᵐ[Γ] _
    rw [i_coreEmbed]
    exact MemLp.coeFn_toLp (F n).1.2.2.1
  have hae' : ∀ᵐ q ∂Γ, Tendsto (fun n => (F n).1.1 q) atTop (𝓝 (i u q)) := by
    filter_upwards [hae, ae_all_iff.2 hraw] with q hq he
    simpa only [← he, g, F] using hq
  choose v hv ht ho using fun n => smooth_chain_rule_bounded (F n) hφ h0
  let hv₀ := hlip.comp_memLp h0 (Lp.memLp (i u))
  let w := hv₀.toLp (φ ∘ ⇑(i u))
  have hw : Tendsto (fun n => i (v n)) atTop (𝓝 w) := by
    apply tendsto_iff_dist_tendsto_zero.2
    refine squeeze_zero (g := fun n => (C : ℝ) * dist (i (g n)) (i u))
      (fun _ => dist_nonneg) (fun n => ?_) ?_
    · apply lp_dist_le (c := i (g n)) (d := i u)
      filter_upwards [hv n, MemLp.coeFn_toLp hv₀, hraw n] with q hq hwq hgq
      change w q = φ (i u q) at hwq
      rw [hq, hwq, hgq]
      exact hlip.norm_sub_le _ _
    · have h : Tendsto (fun n => i (g n)) atTop (𝓝 (i u)) :=
        (i.continuous.tendsto u).comp hgt
      simpa only [mul_zero] using (tendsto_iff_dist_tendsto_zero.1 h).const_mul (C : ℝ)
  let a (n : ℕ) (q : Lab) := deriv φ ((F n).1.1 q)
  let b (q : Lab) := deriv φ (i u q)
  have ma (n : ℕ) : Measurable (a n) :=
    hder.measurable.comp (measurable_of_mem_LabTensor (F n).1.2.1)
  have mb : Measurable b := hder.measurable.comp (Lp.stronglyMeasurable (i u)).measurable
  have ha (n : ℕ) (q : Lab) : ‖a n q‖ ≤ C := hC _
  have hb (q : Lab) : ‖b q‖ ≤ C := hC _
  have hab : ∀ᵐ q ∂Γ, Tendsto (fun n => a n q) atTop (𝓝 (b q)) :=
    hae'.mono fun q hq => (hder.tendsto _).comp hq
  have ht' (n : ℕ) :
      (⇑(tagDer (v n))) =ᵐ[Γ] (fun q => a n q • tagDer (g n) q) := by
    have hr : (⇑(tagDer (g n))) =ᵐ[Γ] tagGrad (F n).1.1 := by
      change (⇑(tagDer (coreEmbed (F n).1))) =ᵐ[Γ] _
      rw [tagDer_coreEmbed]
      exact MemLp.coeFn_toLp (F n).1.2.2.2.1
    filter_upwards [ht n, hr] with q hq hq'
    rw [hq, hq']
  have ho' (n : ℕ) :
      (⇑(otherDer (v n))) =ᵐ[Γsharp] (fun q => a n q.1 • otherDer (g n) q) := by
    have hr : (⇑(otherDer (g n))) =ᵐ[Γsharp] otherGrad (F n).1.1 := by
      change (⇑(otherDer (coreEmbed (F n).1))) =ᵐ[Γsharp] _
      rw [otherDer_coreEmbed]
      exact MemLp.coeFn_toLp (F n).1.2.2.2.2
    filter_upwards [ho n, hr] with q hq hq'
    rw [hq, hq']
  obtain ⟨t, hta, htl⟩ := weighted_Lp_limit ma mb ha hb hab
    ((tagDer.continuous.tendsto u).comp hgt) ht'
  obtain ⟨o, hoa, hol⟩ := weighted_Lp_limit (fun n => (ma n).comp measurable_fst)
    (mb.comp measurable_fst) (fun n q => ha n q.1) (fun q => hb q.1)
    (ae_lift_lab_fst hab) ((otherDer.continuous.tendsto u).comp hgt) ho'
  obtain ⟨v₀, hv₁, hv₂, hv₃⟩ := form_of_triple_limit hw htl hol
  refine ⟨v₀, ?_, ?_, ?_⟩
  · rw [hv₁]
    exact MemLp.coeFn_toLp hv₀
  · rw [hv₂]
    exact hta
  · rw [hv₃]
    exact hoa

open scoped Convolution in
/-- Smooth zero-preserving normal contractions approximating a given one uniformly. -/
theorem smooth_normal_approx {c : ℝ → ℝ} (hc : LipschitzWith 1 c) (hc₀ : c 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ LipschitzWith 1 φ ∧ φ 0 = 0 ∧
      ∀ x, ‖φ x - c x‖ ≤ 2 * ε := by
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  let ρ := b.normed (volume : Measure ℝ)
  let F : ℝ → ℝ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] c
  have hρ : Continuous ρ := (b.contDiff_normed (n := 0)).continuous
  have hmass : ∫ t, ρ t = 1 := b.integral_normed
  have hpos (t : ℝ) : 0 ≤ ρ t := b.nonneg_normed t
  have hF : ContDiff ℝ ∞ F :=
    b.hasCompactSupport_normed.contDiff_convolution_left _
      b.contDiff_normed hc.continuous.locallyIntegrable
  have hInt (x : ℝ) : Integrable (fun t : ℝ => ρ t * c (x - t)) := by
    have hcont : Continuous (fun t : ℝ => ρ t * c (x - t)) :=
      hρ.mul (hc.continuous.comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport b.hasCompactSupport_normed.mul_right
  have hLip (x y : ℝ) : ‖F x - F y‖ ≤ ‖x - y‖ := by
    simp only [F, convolution_lsmul, smul_eq_mul]
    rw [← integral_sub (hInt x) (hInt y)]
    calc
      _ ≤ ∫ t, ρ t * ‖x - y‖ := by
        apply norm_integral_le_of_norm_le
          ((hρ.integrable_of_hasCompactSupport b.hasCompactSupport_normed).mul_const _)
        exact Eventually.of_forall fun t => by
          rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hpos t)]
          apply mul_le_mul_of_nonneg_left _ (hpos t)
          simpa only [NNReal.coe_one, one_mul, sub_sub_sub_cancel_right]
            using hc.norm_sub_le (x - t) (y - t)
      _ = ‖x - y‖ := by rw [integral_mul_const, hmass, one_mul]
  have hnear (x : ℝ) : ‖F x - c x‖ ≤ ε := by
    rw [← dist_eq_norm]
    apply b.dist_normed_convolution_le hc.continuous.aestronglyMeasurable
    intro y hy
    exact (by simpa using hc.dist_le_mul y x : dist (c y) (c x) ≤ dist y x).trans hy.le
  refine ⟨fun x => F x - F 0, hF.sub contDiff_const, ?_, sub_self _, fun x => ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul] using hLip x y
  · have hx := norm_sub_le (F x - c x) (F 0)
    have h0 : ‖F 0‖ ≤ ε := by simpa [hc₀] using hnear 0
    rw [show F x - F 0 - c x = (F x - c x) - F 0 by ring]
    exact hx.trans (by linarith [hnear x])

/-- A bounded sequence in the marked form space has a weak cluster point. -/
theorem bounded_weak_limit {F : ℕ → FormSpace} {M : ℝ}
    (hM : ∀ n, ‖F n‖ ≤ M) :
    ∃ (U : Ultrafilter ℕ) (v : FormSpace), (U : Filter ℕ) ≤ atTop ∧
      ∀ L : FormSpace →L[ℝ] ℝ, Tendsto (fun n => L (F n)) (U : Filter ℕ) (𝓝 (L v)) := by
  let W (n : ℕ) : WeakDual ℝ FormSpace :=
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ FormSpace (F n))
  let B : Set (WeakDual ℝ FormSpace) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 M
  have hB : IsCompact B := WeakDual.isCompact_closedBall 0 M
  obtain ⟨U, hU⟩ := Filter.exists_ultrafilter_le (atTop : Filter ℕ)
  have hWB : B ∈ U.map W := by
    change B ∈ Filter.map W (U : Filter ℕ)
    apply Filter.mem_map.2
    exact Eventually.of_forall fun n => by
      change InnerProductSpace.toDual ℝ FormSpace (F n) ∈
        Metric.closedBall (0 : StrongDual ℝ FormSpace) M
      have hmem : ‖InnerProductSpace.toDual ℝ FormSpace (F n)‖ ≤ M :=
        ((InnerProductSpace.toDual ℝ FormSpace).norm_map (F n)).trans_le (hM n)
      rw [mem_closedBall_zero_iff (E := StrongDual ℝ FormSpace)]
      exact hmem
  obtain ⟨w, _, hw⟩ := hB.ultrafilter_le_nhds' (U.map W) hWB
  have hw' : Tendsto W (U : Filter ℕ) (𝓝 w) := hw
  let v : FormSpace := (InnerProductSpace.toDual ℝ FormSpace).symm (WeakDual.toStrongDual w)
  refine ⟨U, v, hU, fun L => ?_⟩
  let s : FormSpace := (InnerProductSpace.toDual ℝ FormSpace).symm L
  have h := (tendsto_iff_forall_eval_tendsto_topDualPairing.1 hw') s
  have h₁ (n : ℕ) : topDualPairing ℝ FormSpace (W n) s = L (F n) := by
    change inner ℝ (F n) s = _
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have h₂ : topDualPairing ℝ FormSpace w s = L v := by
    change WeakDual.toStrongDual w s = _
    calc
      _ = inner ℝ v s := InnerProductSpace.toDual_symm_apply.symm
      _ = inner ℝ s v := real_inner_comm _ _
      _ = _ := InnerProductSpace.toDual_symm_apply
  simpa only [h₁, h₂] using h


private theorem norm_contraction_le {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) (h0 : φ 0 = 0)
    (s : ℝ) : ‖φ s‖ ≤ ‖s‖ := by
  simpa only [h0, sub_zero, NNReal.coe_one, one_mul] using hφ.norm_sub_le s 0

private theorem weak_projection_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℕ → FormSpace} {v : FormSpace} {U : Ultrafilter ℕ}
    (hw : ∀ L : FormSpace →L[ℝ] ℝ, Tendsto (fun n => L (f n)) (U : Filter ℕ) (𝓝 (L v)))
    (P : FormSpace →L[ℝ] H) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ n, ‖P (f n)‖ ≤ M) :
    ‖P v‖ ≤ M := by
  let L := (innerSL ℝ (P v)).comp P
  have h := le_of_tendsto (hw L) (Eventually.of_forall fun n =>
    (real_inner_le_norm (P v) (P (f n))).trans (mul_le_mul_of_nonneg_left (hf n) (norm_nonneg _)))
  change inner ℝ (P v) (P v) ≤ ‖P v‖ * M at h
  rw [real_inner_self_eq_norm_sq, pow_two] at h
  by_cases h0 : ‖P v‖ = 0
  · rwa [h0]
  · exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).1 h

/-- Every real normal contraction operates on the dC1 closed marked form. -/
theorem normalContraction_operates (u : FormSpace) {c : ℝ → ℝ}
    (hc : LipschitzWith 1 c) (hc₀ : c 0 = 0) :
    ∃ v : FormSpace, (⇑(i v)) =ᵐ[Γ] (fun q => c (i u q)) ∧ E v v ≤ E u u := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose φ hs hl hz hErr using fun n => smooth_normal_approx hc hc₀ (hε n)
  have hd (n : ℕ) (s : ℝ) : ‖deriv (φ n) s‖ ≤ (1 : ℝ≥0) :=
    norm_deriv_le_of_lipschitz (hl n)
  choose v hv ht ho using fun n => smooth_chain_rule u (hs n) (hz n) (hd n)
  have hV (n : ℕ) : ‖i (v n)‖ ≤ ‖i u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hv n] with q he
    rw [he]
    exact norm_contraction_le (hl n) (hz n) _
  have hT (n : ℕ) : ‖tagDer (v n)‖ ≤ ‖tagDer u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ht n] with q he
    rw [he, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hd n _)
  have hO (n : ℕ) : ‖otherDer (v n)‖ ≤ ‖otherDer u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ho n] with q he
    rw [he, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hd n _)
  have hE (n : ℕ) : E (v n) (v n) ≤ E u u := by
    simp only [E_apply, real_inner_self_eq_norm_sq]
    gcongr
    · exact hT n
    · exact hO n
  have hB (n : ℕ) : ‖v n‖ ≤ ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [markedForm.graph_norm_sq, markedForm.graph_norm_sq]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hV n) 2) (hE n)
  let km (n : ℕ) := (hl n).comp_memLp (hz n) (Lp.memLp (i u))
  let k₀ := hc.comp_memLp hc₀ (Lp.memLp (i u))
  let w := k₀.toLp (c ∘ ⇑(i u))
  have hw : Tendsto (fun n => i (v n)) atTop (𝓝 w) := by
    have he (n : ℕ) : i (v n) = (km n).toLp ((φ n) ∘ ⇑(i u)) :=
      Lp.ext ((hv n).trans (MemLp.coeFn_toLp (km n)).symm)
    simp only [he]
    refine tendsto_toLp_of_dominated km k₀ ((Lp.memLp (i u)).const_smul (2 : ℝ)) ?_ ?_
    · intro n
      refine ae_of_all _ fun q => ?_
      change ‖φ n (i u q) - c (i u q)‖ ≤ ‖(2 : ℝ) * i u q‖
      rw [norm_mul, show ‖(2 : ℝ)‖ = 2 by norm_num, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add
        (norm_contraction_le (hl n) (hz n) (i u q)) (norm_contraction_le hc hc₀ (i u q)))
    · exact ae_of_all _ fun q => tendsto_iff_dist_tendsto_zero.2
        (squeeze_zero (g := fun n => 2 * ε n) (fun _ => dist_nonneg)
          (fun n => by simpa only [dist_eq_norm, Function.comp_apply] using hErr n (i u q))
          (by simpa only [mul_zero] using hεt.const_mul (2 : ℝ)))
  obtain ⟨U, v₀, hU, hWeak⟩ := bounded_weak_limit hB
  have hvalue : i v₀ = w := by
    let L := (innerSL ℝ (i v₀ - w)).comp i
    have h₁ := hWeak L
    have h₂ := ((innerSL ℝ (i v₀ - w)).continuous.tendsto w).comp (hw.mono_left hU)
    have he := tendsto_nhds_unique h₁ h₂
    change inner ℝ (i v₀ - w) (i v₀) = inner ℝ (i v₀ - w) w at he
    have hzero : ‖i v₀ - w‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right, he, sub_self]
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hzero))
  have htag := weak_projection_norm_le hWeak tagDer (norm_nonneg (tagDer u)) hT
  have hother := weak_projection_norm_le hWeak otherDer (norm_nonneg (otherDer u)) hO
  refine ⟨v₀, by rw [hvalue]; exact MemLp.coeFn_toLp k₀, ?_⟩
  simp only [E_apply, real_inner_self_eq_norm_sq]
  gcongr

/-- The Markov property in the closed-form interface, for the pinned marked form. -/
theorem markedForm_isDirichlet : markedForm.IsDirichlet :=
  markedForm.isDirichlet_of_normalContractions fun u _ hc h0 => normalContraction_operates u hc h0

end

end Ginibre.Dyn.TaggedFormCalculus
