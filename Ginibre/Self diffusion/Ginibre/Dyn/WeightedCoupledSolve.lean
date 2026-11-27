import Ginibre.Dyn.WeightedCoupledGraph

/-! The weighted variational equation for the ordinary coupled solve. -/

noncomputable section

namespace Ginibre.Dyn.WeightedCoupledSolve

open Filter Function Set MeasureTheory
open CoupledCoordinates CoupledCore WeightedCoupledGraph CoupledForm
open TaggedCore (Lab PointedLab LabTensor tagGrad)
open scoped ENNReal ContDiff Topology RealInnerProductSpace

open private tagMul_mem ae_density from Ginibre.Dyn.WeightedCoupledGraph
open private tensor_properties from Ginibre.Dyn.TaggedCore
open private differentiableAt_translation from Ginibre.Dyn.CoupledCore

private theorem logField_measurable : Measurable (fun q : Lab => logGrad q.1) := by
  unfold logGrad
  fun_prop

private theorem logMul_memLp (f : Xw) : MemLp (fun q => f q • logGrad q.1) 2 Mw :=
  ((Lp.memLp f).const_smul (2 : ℝ)).of_le
    ((Lp.aestronglyMeasurable f).smul logField_measurable.aestronglyMeasurable)
    (Eventually.of_forall fun q => by
      rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (mul_le_mul_of_nonneg_left (norm_logGrad_le q.1) (norm_nonneg _)).trans_eq (mul_comm _ _))

private def logMul (f : Xw) : Gw := (logMul_memLp f).toLp _

private theorem logMul_ae (f : Xw) :
    (logMul f : Lab → ℂ) =ᵐ[Mw] fun q => f q • logGrad q.1 :=
  MemLp.coeFn_toLp (logMul_memLp f)

private theorem norm_logMul_le (f : Xw) : ‖logMul f‖ ≤ 2 * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [logMul_ae f] with q hq
  rw [hq, norm_smul, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (norm_logGrad_le q.1) (norm_nonneg _)

private def logMulL : Xw →L[ℝ] Gw :=
  LinearMap.mkContinuous
    { toFun := logMul
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [logMul_ae (f+g), logMul_ae f, logMul_ae g,
          Lp.coeFn_add f g, Lp.coeFn_add (logMul f) (logMul g)] with q h₁ h₂ h₃ h₄ h₅
        simp only [Pi.add_apply] at h₄ h₅
        rw [h₁,h₄,h₅,h₂,h₃,add_smul]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [logMul_ae (c • f), logMul_ae f, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (logMul f)] with q h₁ h₂ h₃ h₄
        simp only [Pi.smul_apply] at h₃ h₄
        rw [RingHom.id_apply,h₁,h₃,h₄,h₂,smul_assoc] }
    2 norm_logMul_le

private theorem weightedBilinear_eq (a : ℝ) (z v : Triplew) :
    weightedBilinear a z v = a * inner ℝ z.1 v.1 + (1/2 : ℝ) *
      (inner ℝ z.2.1 (v.2.1 + logMul v.1) + inner ℝ z.2.2 v.2.2) := by
  have h : inner ℝ z.2.1 (logMul v.1) =
      ∫ q : Lab, inner ℝ (z.2.1 q) (v.1 q • logGrad q.1) ∂Mw := by
    rw [L2.inner_def]
    exact integral_congr_ae ((logMul_ae v.1).mono fun q hq => congrArg (inner ℝ (z.2.1 q)) hq)
  rw [weightedBilinear, inner_add_right, h]
  ring

/-- The bound holds on the whole ambient triple space, hence on the closed weighted graph. -/
theorem weighted_coercive : CoercivityTarget := by
  intro a ha z _
  rw [weightedBilinear_eq, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hb : -(‖z.2.1‖ * (2 * ‖z.1‖)) ≤ inner ℝ z.2.1 (logMul z.1) := by
    have h := abs_real_inner_le_norm z.2.1 (logMul z.1)
    exact (neg_le_neg (mul_le_mul_of_nonneg_left (norm_logMul_le z.1) (norm_nonneg _))).trans
      ((neg_le_neg h).trans (neg_abs_le _))
  have hv : (2 : ℝ) * ‖z.1‖ ^ 2 ≤ a * ‖z.1‖ ^ 2 :=
    mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  nlinarith [sq_nonneg (‖z.2.1‖ / 2 - ‖z.1‖), sq_nonneg ‖z.1‖, sq_nonneg ‖z.2.2‖]

/-- Multiplication by the smooth weight preserves the ordinary coupled raw core. -/
def weightTest (v : xyD0) : xyD0 :=
  ⟨fun q => weight q.1 * v.val q, tagMul_mem weight_contDiff v.prop⟩

private theorem tagGrad_weightTest (v : xyD0) (q : Lab) :
    tagGrad (weightTest v).val q = weight q.1 • tagGrad v.val q + v.val q • gradient weight q.1 := by
  have h₁ : HasFDerivAt (fun s : ℂ => weight (q.1 + s)) (fderiv ℝ weight q.1) 0 := by
    have hh : HasFDerivAt weight (fderiv ℝ weight q.1) (q.1 + 0) := by
      simpa using (weight_contDiff.differentiable (by simp) q.1).hasFDerivAt
    have hc := hh.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).const_add q.1)
    rw [ContinuousLinearMap.comp_id] at hc
    exact hc
  have h₂ := ((tensor_properties v.prop.1).2.1 q).hasFDerivAt
  change (InnerProductSpace.toDual ℝ ℂ).symm
    (fderiv ℝ ((fun s : ℂ => weight (q.1+s)) * (fun s : ℂ => v.val (q.1+s,q.2))) 0) = _
  rw [(h₁.mul h₂).fderiv]
  simp only [add_zero, map_add, map_smul, tagGrad, gradient]

theorem G_weightTest (v : xyD0) (q : Lab) :
    G (weightTest v).val q = weight q.1 • (G v.val q + v.val q • logGrad q.1) := by
  have hd : D (weightTest v).val q = weight q.1 • D v.val q :=
    Ginibre.Static.gradient_smul_of_differentiableAt (differentiableAt_translation v.prop.1 q) (weight q.1)
  rw [G, tagGrad_weightTest, hd, gradient_weight, G, smul_add, smul_sub, smul_comm (v.val q)]
  abel

theorem Z_weightTest (v : xyD0) (p : PointedLab) :
    Z (weightTest v).val p = weight p.1.1 • Z v.val p :=
  Ginibre.Static.gradient_smul_of_differentiableAt ((tensor_properties v.prop.1).2.2 p) (weight p.1.1)

private theorem inner_density_eq {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure A}
    {w : A → ℝ} (hm : Measurable w) (hp : ∀ x, 0 < w x)
    (f g : Lp E 2 μ) (f' g' : Lp E 2 (μ.withDensity (fun x => ENNReal.ofReal (w x))))
    (hf : (f' : A → E) =ᵐ[μ.withDensity (fun x => ENNReal.ofReal (w x))] f)
    (hg : (g : A → E) =ᵐ[μ] fun x => w x • g' x) :
    inner ℝ f g = inner ℝ f' g' := by
  rw [L2.inner_def, L2.inner_def, integral_withDensity_eq_integral_toReal_smul
    hm.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [ae_density hm hp] at hf
  apply integral_congr_ae
  filter_upwards [hf,hg] with q hq hq'
  rw [hq,hq',real_inner_smul_right, ENNReal.toReal_ofReal (hp q).le,smul_eq_mul]

private theorem inner_weighted_value (f : XH) (v : xyD0) :
    inner ℝ f (xyGraphMap (weightTest v)).1 =
      inner ℝ (restrictValue f) (restrictTriple (xyGraphMap v)).1 := by
  have hm : Measurable (fun q : Lab => weight q.1) := weight_contDiff.continuous.measurable.comp measurable_fst
  apply inner_density_eq hm (fun q => weight_pos q.1)
  · exact Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top Mw_le f
  · have hv := (restrictTriple_xyGraphMap_representatives v).1
    change _ =ᵐ[M.withDensity (fun q => ENNReal.ofReal (weight q.1))] _ at hv
    rw [ae_density hm (fun q => weight_pos q.1)] at hv
    filter_upwards [(xyGraphMap_representatives (weightTest v)).1,hv] with q hq hq'
    exact hq.trans (congrArg (fun y : ℝ => weight q.1 * y) hq'.symm)

private theorem inner_weighted_common (f : Lp ℂ 2 M) (v : xyD0) :
    inner ℝ f (xyGraphMap (weightTest v)).2.1 =
      inner ℝ (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top Mw_le f)
        ((restrictTriple (xyGraphMap v)).2.1 + logMul (restrictTriple (xyGraphMap v)).1) := by
  have hm : Measurable (fun q : Lab => weight q.1) := weight_contDiff.continuous.measurable.comp measurable_fst
  apply inner_density_eq hm (fun q => weight_pos q.1)
  · exact Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top Mw_le f
  · let z := restrictTriple (xyGraphMap v)
    have hv : (z.1 : Lab → ℝ) =ᵐ[Mw] v.val := (restrictTriple_xyGraphMap_representatives v).1
    have hd : (z.2.1 : Lab → ℂ) =ᵐ[Mw] G v.val := (restrictTriple_xyGraphMap_representatives v).2.1
    have hlog := logMul_ae z.1
    have hadd := Lp.coeFn_add z.2.1 (logMul z.1)
    have he : ae Mw = ae M := ae_density hm (fun q => weight_pos q.1)
    rw [he] at hv hd hlog hadd
    filter_upwards [hv, hd, hlog, hadd, (xyGraphMap_representatives (weightTest v)).2.1] with q hv hd hl ha hu
    simp only [Pi.add_apply] at ha
    change (xyGraphMap (weightTest v)).2.1 q = weight q.1 • (z.2.1 + logMul z.1) q
    rw [hu, G_weightTest, ha, hl, hv, hd]

private theorem inner_weighted_other (f : Lp ℂ 2 Ms) (v : xyD0) :
    inner ℝ f (xyGraphMap (weightTest v)).2.2 =
      inner ℝ (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top Msw_le f)
        (restrictTriple (xyGraphMap v)).2.2 := by
  have hm : Measurable (fun p : PointedLab => weight p.1.1) :=
    weight_contDiff.continuous.measurable.comp (measurable_fst.comp measurable_fst)
  apply inner_density_eq hm (fun p => weight_pos p.1.1)
  · exact Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top Msw_le f
  · have hz := (restrictTriple_xyGraphMap_representatives v).2.2
    change _ =ᵐ[Ms.withDensity (fun p => ENNReal.ofReal (weight p.1.1))] _ at hz
    rw [ae_density hm (fun p => weight_pos p.1.1)] at hz
    filter_upwards [(xyGraphMap_representatives (weightTest v)).2.2, hz] with p hp hz
    rw [hp, Z_weightTest]
    exact congrArg (fun y : ℂ => weight p.1.1 • y) hz.symm

/-- Multiplying the raw test by w in the ordinary form yields the weighted bilinear form. -/
theorem weighted_raw_test (a : ℝ) (u : FormSpace) (v : xyD0) :
    weightedBilinear a (restrictTriple (coupledTriple u)) (restrictTriple (xyGraphMap v)) =
      coupledForm.energy u (coreEmbed (weightTest v)) +
        a * inner ℝ (coupledForm.incl u) (coupledForm.incl (coreEmbed (weightTest v))) := by
  have hp := coreEmbed_triple (weightTest v)
  have h₀ := congrArg Prod.fst hp
  have h₁ := congrArg (fun z : XH × XK => z.2.1) hp
  have h₂ := congrArg (fun z : XH × XK => z.2.2) hp
  change coupledForm.incl (coreEmbed (weightTest v)) = _ at h₀
  change tagDer (coreEmbed (weightTest v)) = _ at h₁
  change otherDer (coreEmbed (weightTest v)) = _ at h₂
  rw [weightedBilinear_eq, coupledForm_energy_eq, h₀,h₁,h₂,inner_weighted_value,
    inner_weighted_common,inner_weighted_other]
  change _ = _
  exact add_comm _ _

/-- The fixed-rate weighted form is jointly continuous in the weighted triple norms. -/
theorem continuous_weightedBilinear (a : ℝ) :
    Continuous (fun p : Triplew × Triplew => weightedBilinear a p.1 p.2) := by
  simp_rw [weightedBilinear_eq]
  change Continuous (fun p : Triplew × Triplew =>
    a * inner ℝ p.1.1 p.2.1 + (1/2 : ℝ) *
      (inner ℝ p.1.2.1 (p.2.2.1 + logMulL p.2.1) + inner ℝ p.1.2.2 p.2.2.2))
  fun_prop

private theorem continuous_weightedBilinear_right (a : ℝ) (z : Triplew) :
    Continuous (weightedBilinear a z) :=
  (continuous_weightedBilinear a).comp (continuous_const.prodMk continuous_id)

private theorem weightedGraph_eq_closure :
    (weightedGraph : Set Triplew) = closure weightedRawTriples := by
  let L : xyD0 →ₗ[ℝ] Triplew := restrictTriple.toLinearMap.comp xyGraphMap
  have h : weightedRawTriples = (LinearMap.range L : Set Triplew) :=
    weightedRawTriples_eq_range
  rw [weightedGraph, Submodule.topologicalClosure_coe, h, Submodule.span_eq]

/-- The actual unweighted variational solve satisfies the weighted equation on the entire
closed weighted graph. -/
theorem weighted_solve_spec (a : ℝ) (ha : 0 < a) (h : XH) {v : Triplew} (hv : v ∈ weightedGraph) :
    weightedBilinear a (restrictTriple (coupledTriple (coupledForm.solve a ha h))) v =
      inner ℝ (restrictValue h) v.1 := by
  rw [show v ∈ weightedGraph ↔ v ∈ closure weightedRawTriples from Set.ext_iff.mp weightedGraph_eq_closure v] at hv
  refine closure_minimal ?_ (isClosed_eq (continuous_weightedBilinear_right a _)
    (continuous_const.inner continuous_fst)) hv
  rw [weightedRawTriples_eq_range]
  rintro _ ⟨u,rfl⟩
  change weightedBilinear a _ _ = _
  rw [weighted_raw_test, coupledForm.solve_spec]
  have he := congrArg Prod.fst (coreEmbed_triple (weightTest u))
  change coupledForm.incl (coreEmbed (weightTest u)) = _ at he
  rw [he, inner_weighted_value]

/-- The A.4 graph-norm bound, in the three unscaled quadratic slots. -/
theorem weighted_solve_norm_le (a : ℝ) (ha : 2 ≤ a) (h : XH) :
    let z := restrictTriple (coupledTriple (coupledForm.solve a (lt_of_lt_of_le (by norm_num) ha) h))
    Real.sqrt (‖z.1‖ ^ 2 + ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2) ≤ 4 * ‖restrictValue h‖ := by
  let ha' : 0 < a := lt_of_lt_of_le (by norm_num) ha
  let z := restrictTriple (coupledTriple (coupledForm.solve a ha' h))
  let S := ‖z.1‖ ^ 2 + ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2
  have hz : z ∈ weightedGraph := restrict_closed _
  have hco := weighted_coercive a ha z hz
  have hident : weightedBilinear a z z = inner ℝ (restrictValue h) z.1 :=
    weighted_solve_spec a ha' h hz
  rw [hident] at hco
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hSn : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt hS
  have hval : ‖z.1‖ ≤ Real.sqrt S := by
    apply (Real.le_sqrt (norm_nonneg _) hS).mpr
    dsimp [S]
    nlinarith [sq_nonneg ‖z.2.1‖, sq_nonneg ‖z.2.2‖]
  have hb : (1/4 : ℝ) * S ≤ ‖restrictValue h‖ * Real.sqrt S :=
    hco.trans ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hval (norm_nonneg _)))
  change Real.sqrt S ≤ _
  by_cases hzero : Real.sqrt S = 0
  · rw [hzero]; positivity
  · have hp : 0 < Real.sqrt S := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzero)
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hb, hSn]

/-- A.4 for the actual coupled solve, with the weighted graph and estimate pinned. -/
theorem weightedSolveTarget : WeightedSolveTarget := by
  intro a ha h
  exact ⟨restrict_closed _, fun _ hv => weighted_solve_spec a _ h hv,
    weighted_solve_norm_le a ha h⟩

end Ginibre.Dyn.WeightedCoupledSolve
