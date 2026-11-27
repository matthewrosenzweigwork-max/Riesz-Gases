import Ginibre.Dyn.CoupledForm
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The weighted carrier for the coupled form. The raw triples keep the physical
derivatives of the ordinary tensor core. -/

noncomputable section
namespace Ginibre.Dyn.WeightedCoupledGraph

open Filter Set Function MeasureTheory
open Ginibre.ConfSpace
open GinibrePalm (palmLaw)
open CoupledCoordinates
open CoupledCore
open TaggedCore (Lab PointedLab LabTensor)
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology

def baseWeight (x : ℂ) : ℝ := (1 + ‖x‖ ^ 2)⁻¹ ^ (2 : ℕ)
def normalizer : ℝ := (∫ x, baseWeight x ∂tagMeasure)⁻¹
def weight (x : ℂ) : ℝ := normalizer * baseWeight x
def logGrad (x : ℂ) : ℂ := (-4 / (1 + ‖x‖ ^ 2) : ℝ) • x

private theorem baseWeight_pos (x : ℂ) : 0 < baseWeight x := by
  unfold baseWeight
  positivity

theorem baseWeight_integrable : Integrable baseWeight tagMeasure := by
  have hd : (Module.finrank ℝ ℂ : ℝ) < 4 := by norm_num [Complex.finrank_real_complex]
  have hi := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℂ)) hd
  have hBase : Integrable baseWeight (volume : Measure ℂ) := by
    apply hi.congr
    filter_upwards [] with x
    change (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ) / 2) = (1 + ‖x‖ ^ 2)⁻¹ ^ (2 : ℕ)
    rw [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_ofNat, inv_pow]
  exact hBase.smul_measure ENNReal.ofReal_ne_top

private theorem normSq_contDiff : ContDiff ℝ ∞ (fun x : ℂ => ‖x‖ ^ 2) := by
  simpa only [id_eq, real_inner_self_eq_norm_sq] using
    (contDiff_id.inner ℝ (contDiff_id : ContDiff ℝ ∞ (id : ℂ → ℂ)))

private theorem baseWeight_contDiff : ContDiff ℝ ∞ baseWeight := by
  have h : ContDiff ℝ ∞ (fun x : ℂ => 1 + ‖x‖ ^ 2) := contDiff_const.add normSq_contDiff
  exact (h.inv fun x => by positivity).pow 2

theorem normalizer_pos : 0 < normalizer := by
  have hv : 0 < ∫ x, baseWeight x ∂(volume : Measure ℂ) := by
    have hBase : Integrable baseWeight (volume : Measure ℂ) := by
      have hc : ENNReal.ofReal (1 / Real.pi) ≠ 0 := by positivity
      exact (integrable_smul_measure hc ENNReal.ofReal_ne_top).mp baseWeight_integrable
    exact integral_pos_of_integrable_nonneg_nonzero baseWeight_contDiff.continuous hBase
      (fun x => (baseWeight_pos x).le) (baseWeight_pos 0).ne'
  unfold normalizer tagMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  exact inv_pos.mpr (mul_pos (by positivity) hv)

theorem weight_pos (x : ℂ) : 0 < weight x := mul_pos normalizer_pos (baseWeight_pos x)

theorem weight_le (x : ℂ) : weight x ≤ normalizer := by
  have hi : (1 + ‖x‖ ^ 2 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖])
  exact mul_le_of_le_one_right normalizer_pos.le
    (by unfold baseWeight; exact pow_le_one₀ (by positivity) hi)

theorem weight_contDiff : ContDiff ℝ ∞ weight :=
  contDiff_const.mul baseWeight_contDiff

theorem weight_integrable : Integrable weight tagMeasure := baseWeight_integrable.const_mul _

theorem integral_weight : ∫ x, weight x ∂tagMeasure = 1 := by
  change (∫ x, normalizer * baseWeight x ∂tagMeasure) = 1
  rw [integral_const_mul, normalizer, inv_mul_cancel₀]
  intro h
  have hp := normalizer_pos
  simp [normalizer, h] at hp

private theorem hasGradientAt_normSq (x : ℂ) :
    HasGradientAt (fun z : ℂ => ‖z‖ ^ 2) ((2 : ℝ) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  convert h using 1
  · ext z
    exact (real_inner_self_eq_norm_sq z).symm
  · ext z
    simp [InnerProductSpace.toDual_apply_apply, real_inner_comm x z, two_mul]

private theorem hasGradientAt_invNormSq (x : ℂ) :
    HasGradientAt (fun z : ℂ => (1 + ‖z‖ ^ 2)⁻¹)
      ((-(1 + ‖x‖ ^ 2)⁻¹ ^ 2 * 2 : ℝ) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  have h := (hasDerivAt_inv (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)).comp_hasFDerivAt x
    (((hasGradientAt_iff_hasFDerivAt).mp (hasGradientAt_normSq x)).const_add 1)
  rw [map_smul, smul_smul] at h
  convert h using 1 <;> simp [inv_pow, neg_mul, Function.comp_def]

theorem gradient_weight (x : ℂ) : gradient weight x = weight x • logGrad x := by
  have h := (((hasGradientAt_iff_hasFDerivAt).mp (hasGradientAt_invNormSq x)).pow 2).const_mul normalizer
  change (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ weight x) = _
  rw [show fderiv ℝ weight x = _ from h.fderiv]
  simp only [map_smul, LinearIsometryEquiv.symm_apply_apply, logGrad, weight, baseWeight, smul_smul]
  congr 1
  set b : ℝ := 1 + ‖x‖ ^ 2
  have hb : b ≠ 0 := by positivity
  rw [div_eq_mul_inv]
  ring

theorem gradient_log_weight (x : ℂ) : gradient (Real.log ∘ weight) x = logGrad x := by
  have hw := weight_contDiff.differentiable (by simp) x
  have h := (Real.hasDerivAt_log (weight_pos x).ne').comp_hasFDerivAt x hw.hasFDerivAt
  change (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (Real.log ∘ weight) x) = _
  rw [h.fderiv, map_smul]
  change (weight x)⁻¹ • gradient weight x = _
  rw [gradient_weight, smul_smul, inv_mul_cancel₀ (weight_pos x).ne', one_smul]

theorem norm_logGrad_le (x : ℂ) : ‖logGrad x‖ ≤ 2 := by
  rw [logGrad, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + ‖x‖ ^ 2)]
  norm_num
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + ‖x‖ ^ 2)]
  nlinarith [sq_nonneg (‖x‖ - 1)]

theorem integrable_gradient_weight : Integrable (gradient weight) tagMeasure := by
  refine (weight_integrable.const_mul 2).mono' ?_ ?_
  · exact ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
      (weight_contDiff.continuous_fderiv (by simp))).aestronglyMeasurable
  · filter_upwards [] with x
    rw [gradient_weight, norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos x), mul_comm 2]
    exact mul_le_mul_of_nonneg_left (norm_logGrad_le x) (weight_pos x).le

theorem integral_gradient_weight : ∫ x, gradient weight x ∂tagMeasure = 0 := by
  let f := gradient weight
  have hf : Continuous f := (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
    (weight_contDiff.continuous_fderiv (by simp))
  have hneg : ∀ x, f (-x) = -f x := by
    intro x
    simp only [f, gradient_weight, weight, baseWeight, logGrad, norm_neg, smul_neg]
  have hmp : MeasurePreserving (fun x : ℂ => -x) tagMeasure tagMeasure :=
    (Measure.measurePreserving_neg volume).smul_measure _
  have h : (∫ x, f (-x) ∂tagMeasure) = ∫ x, f x ∂tagMeasure := by
    rw [← integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable, hmp.map_eq]
  simp_rw [hneg, integral_neg] at h
  change ∫ x, f x ∂tagMeasure = 0
  exact neg_eq_self.mp h

def tagMeasureW : Measure ℂ := tagMeasure.withDensity (fun x => ENNReal.ofReal (weight x))
def Mw : Measure Lab := M.withDensity (fun q => ENNReal.ofReal (weight q.1))
def Msw : Measure PointedLab := Ms.withDensity (fun p => ENNReal.ofReal (weight p.1.1))

instance tagMeasureW_probability : IsProbabilityMeasure tagMeasureW where
  measure_univ := by
    rw [tagMeasureW, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal weight_integrable (Eventually.of_forall fun x => (weight_pos x).le),
      integral_weight, ENNReal.ofReal_one]

theorem Mw_eq_prod : Mw = tagMeasureW.prod palmLaw :=
  (prod_withDensity_left (ν := palmLaw) weight_contDiff.continuous.measurable.ennreal_ofReal).symm

theorem measurePreserving_weighted_pointed_assoc :
    MeasurePreserving (MeasurableEquiv.prodAssoc : PointedLab ≃ᵐ ℂ × (Conf × ℂ))
      Msw (tagMeasureW.prod GinInst.νs) := by
  let e : PointedLab ≃ᵐ ℂ × (Conf × ℂ) := MeasurableEquiv.prodAssoc
  let : SFinite GinInst.νs := sFinite_palm_pointed
  refine ⟨e.measurable, ?_⟩
  rw [tagMeasureW, prod_withDensity_left weight_contDiff.continuous.measurable.ennreal_ofReal,
    ← map_pointed_assoc]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hw : Measurable (fun q : ℂ × (Conf × ℂ) => ENNReal.ofReal (weight q.1)) :=
    weight_contDiff.continuous.measurable.ennreal_ofReal.comp measurable_fst
  have he : (MeasurableEquiv.prodAssoc : PointedLab ≃ᵐ ℂ × (Conf × ℂ)) = e := rfl
  rw [he, lintegral_map hf e.measurable, Msw]
  change (∫⁻ a, (f ∘ e) a ∂Ms.withDensity ((fun q : ℂ × (Conf × ℂ) =>
    ENNReal.ofReal (weight q.1)) ∘ e)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (hw.comp e.measurable) (hf.comp e.measurable),
    lintegral_withDensity_eq_lintegral_mul _ hw hf, lintegral_map (hw.mul hf) e.measurable]
  rfl

theorem Mw_le : Mw ≤ ENNReal.ofReal normalizer • M := by
  rw [← withDensity_const]
  exact withDensity_mono (Eventually.of_forall fun q => ENNReal.ofReal_le_ofReal (weight_le q.1))

theorem Msw_le : Msw ≤ ENNReal.ofReal normalizer • Ms := by
  rw [← withDensity_const]
  exact withDensity_mono (Eventually.of_forall fun q => ENNReal.ofReal_le_ofReal (weight_le q.1.1))

abbrev Xw := Lp ℝ 2 Mw
abbrev Gw := Lp ℂ 2 Mw
abbrev Zw := Lp ℂ 2 Msw
abbrev Triplew := Xw × (Gw × Zw)

def restrictValue : XH →L[ℝ] Xw := Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top Mw_le

def restrictTriple : (XH × XK) →L[ℝ] Triplew :=
  (restrictValue.comp (ContinuousLinearMap.fst ℝ XH XK)).prod
    (((Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top Mw_le).prodMap
      (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top Msw_le)).comp
      (ContinuousLinearMap.snd ℝ XH XK))

def weightedRawTriples : Set Triplew := {z | ∃ F : CoupledCore.xyD0,
  ∃ (hv : MemLp F.val 2 Mw) (hg : MemLp (CoupledCore.G F.val) 2 Mw)
    (hz : MemLp (CoupledCore.Z F.val) 2 Msw),
      z = (hv.toLp F.val, hg.toLp (CoupledCore.G F.val), hz.toLp (CoupledCore.Z F.val))}

def weightedGraph : Submodule ℝ Triplew :=
  (Submodule.span ℝ weightedRawTriples).topologicalClosure

theorem restrictTriple_xyGraphMap_representatives (F : xyD0) :
    ((restrictTriple (xyGraphMap F)).1 : Lab → ℝ) =ᵐ[Mw] F.val ∧
    ((restrictTriple (xyGraphMap F)).2.1 : Lab → ℂ) =ᵐ[Mw] G F.val ∧
    ((restrictTriple (xyGraphMap F)).2.2 : PointedLab → ℂ) =ᵐ[Msw] Z F.val := by
  obtain ⟨hv,hg,hz⟩ := xyGraphMap_representatives F
  have hm := Measure.absolutelyContinuous_of_le_smul Mw_le
  have hms := Measure.absolutelyContinuous_of_le_smul Msw_le
  exact ⟨(Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top Mw_le (xyGraphMap F).1).trans
    (hm.ae_eq hv),
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top Mw_le (xyGraphMap F).2.1).trans
      (hm.ae_eq hg),
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top Msw_le (xyGraphMap F).2.2).trans
      (hms.ae_eq hz)⟩

private theorem restrictTriple_xyGraphMap_eq (F : xyD0)
    (hv : MemLp F.val 2 Mw) (hg : MemLp (G F.val) 2 Mw) (hz : MemLp (Z F.val) 2 Msw) :
    restrictTriple (xyGraphMap F) = (hv.toLp _, hg.toLp _, hz.toLp _) := by
  obtain ⟨h₀,h₁,h₂⟩ := restrictTriple_xyGraphMap_representatives F
  exact Prod.ext (Lp.ext (h₀.trans (MemLp.coeFn_toLp hv).symm))
    (Prod.ext (Lp.ext (h₁.trans (MemLp.coeFn_toLp hg).symm))
      (Lp.ext (h₂.trans (MemLp.coeFn_toLp hz).symm)))

theorem restrictTriple_xyGraphMap (F : xyD0) :
    restrictTriple (xyGraphMap F) ∈ weightedRawTriples :=
  ⟨F, _, _, _, restrictTriple_xyGraphMap_eq F
    (F.2.2.1.of_measure_le_smul ENNReal.ofReal_ne_top Mw_le)
    (F.2.2.2.1.of_measure_le_smul ENNReal.ofReal_ne_top Mw_le)
    (F.2.2.2.2.of_measure_le_smul ENNReal.ofReal_ne_top Msw_le)⟩

theorem weightedRawTriples_eq_range :
    weightedRawTriples = Set.range (fun F : xyD0 => restrictTriple (xyGraphMap F)) := by
  ext z
  constructor
  · rintro ⟨F, hv, hg, hz, rfl⟩
    exact ⟨F,restrictTriple_xyGraphMap_eq F hv hg hz⟩
  · rintro ⟨F,rfl⟩
    exact restrictTriple_xyGraphMap F

theorem restrict_closed (u : CoupledForm.FormSpace) :
    restrictTriple (CoupledForm.coupledTriple u) ∈ weightedGraph := by
  have hu : CoupledForm.coupledTriple u ∈ xyGraph.topologicalClosure := by
    change CoupledForm.coupledTriple u ∈ (xyGraph.topologicalClosure : Set (XH × XK))
    rw [← CoupledForm.coupledForm_graph]
    exact mem_range_self u
  have hsub : (xyGraph : Set (XH × XK)) ⊆ restrictTriple ⁻¹' (weightedGraph : Set Triplew) := by
    rintro _ ⟨F,rfl⟩
    exact (Submodule.le_topologicalClosure _) (Submodule.subset_span (restrictTriple_xyGraphMap F))
  exact closure_minimal hsub ((Submodule.isClosed_topologicalClosure _).preimage
    restrictTriple.continuous) hu

section Density

variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure A} {v : A → ℝ}

/-- Strictly positive densities preserve null sets in both directions. -/
private theorem ae_density (hv : Measurable v) (hp : ∀ x, 0 < v x) :
    ae (μ.withDensity (fun x => ENNReal.ofReal (v x))) = ae μ := by
  ext S
  change (∀ᵐ x ∂μ.withDensity (fun x => ENNReal.ofReal (v x)), x ∈ S) ↔
    (∀ᵐ x ∂μ, x ∈ S)
  rw [ae_withDensity_iff hv.ennreal_ofReal]
  exact ⟨fun h => h.mono fun x hx => hx (by simpa using hp x), fun h => h.mono fun _ hx _ => hx⟩

private theorem integrable_sq_density_iff (hv : Measurable v) (hp : ∀ x, 0 < v x)
    (g : A → E) :
    Integrable (fun x => ‖g x‖ ^ 2) (μ.withDensity (fun x => ENNReal.ofReal (v x))) ↔
      Integrable (fun x => ‖Real.sqrt (v x) • g x‖ ^ 2) μ := by
  rw [integrable_withDensity_iff_integrable_smul' hv.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [] with x
  simp [norm_smul, mul_pow, ENNReal.toReal_ofReal (hp x).le, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp x).le]

private theorem memLp_density_iff (hv : Measurable v) (hp : ∀ x, 0 < v x)
    {g : A → E} (hg : AEStronglyMeasurable g μ) :
    MemLp g 2 (μ.withDensity (fun x => ENNReal.ofReal (v x))) ↔
      MemLp (fun x => Real.sqrt (v x) • g x) 2 μ := by
  have hm : AEStronglyMeasurable g (μ.withDensity (fun x => ENNReal.ofReal (v x))) :=
    hg.mono_ac (withDensity_absolutelyContinuous _ _)
  have hs : AEStronglyMeasurable (fun x => Real.sqrt (v x) • g x) μ :=
    (Real.continuous_sqrt.measurable.comp hv).aestronglyMeasurable.smul hg
  rw [memLp_two_iff_integrable_sq_norm hm, memLp_two_iff_integrable_sq_norm hs]
  exact integrable_sq_density_iff hv hp g

private theorem sqrtMul_memLp (hv : Measurable v) (hp : ∀ x, 0 < v x)
    (f : Lp E 2 (μ.withDensity (fun x => ENNReal.ofReal (v x)))) :
    MemLp (fun x => Real.sqrt (v x) • f x) 2 μ := by
  refine (memLp_density_iff hv hp ((Lp.aestronglyMeasurable f).mono_ac ?_)).mp (Lp.memLp f)
  intro s hs
  have ha := (ae_iff (p := fun x => x ∉ s)).mpr (by simpa using hs)
  rw [ae_density hv hp] at ha
  simpa using (ae_iff (p := fun x => x ∉ s)).mp ha

private theorem norm_toLp_sq_density {m : Measure A} {g : A → E} (hg : MemLp g 2 m) :
    ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂m := by
  rw [@norm_sq_eq_re_inner ℝ _ _ _ _ (hg.toLp g), L2.inner_def]
  simp only [RCLike.re_to_real, real_inner_self_eq_norm_sq]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

/-- Change of measure in a quadratic norm, implemented by multiplication by the square root. -/
def sqrtDensityIsometry (hv : Measurable v) (hp : ∀ x, 0 < v x) :
    Lp E 2 (μ.withDensity (fun x => ENNReal.ofReal (v x))) →ₗᵢ[ℝ] Lp E 2 μ where
  toFun f := (sqrtMul_memLp hv hp f).toLp _
  map_add' f g := by
    apply Lp.ext
    have h := Lp.coeFn_add f g
    rw [ae_density hv hp] at h
    filter_upwards [MemLp.coeFn_toLp (sqrtMul_memLp hv hp (f+g)),
      MemLp.coeFn_toLp (sqrtMul_memLp hv hp f), MemLp.coeFn_toLp (sqrtMul_memLp hv hp g),
      Lp.coeFn_add ((sqrtMul_memLp hv hp f).toLp _) ((sqrtMul_memLp hv hp g).toLp _),
      h] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄]
    simp only [Pi.add_apply] at h₅ ⊢
    rw [h₂, h₃, h₅, smul_add]
  map_smul' c f := by
    apply Lp.ext
    have h := Lp.coeFn_smul c f
    rw [ae_density hv hp] at h
    filter_upwards [MemLp.coeFn_toLp (sqrtMul_memLp hv hp (c • f)),
      MemLp.coeFn_toLp (sqrtMul_memLp hv hp f),
      Lp.coeFn_smul c ((sqrtMul_memLp hv hp f).toLp _), h] with x h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₁, h₃]
    simp only [Pi.smul_apply] at h₄ ⊢
    rw [h₂, h₄, smul_comm]
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hf : (Lp.memLp f).toLp (f : A → E) = f := Lp.toLp_coeFn f _
    conv_rhs => rw [← hf]
    change ‖(sqrtMul_memLp hv hp f).toLp (fun x => Real.sqrt (v x) • f x)‖ ^ 2 = _
    rw [norm_toLp_sq_density, norm_toLp_sq_density]
    let d (x : A) : ℝ≥0 := Real.toNNReal (v x)
    have hd : Measurable d := hv.real_toNNReal
    change _ = ∫ x, ‖f x‖ ^ 2 ∂μ.withDensity (fun x => (d x : ℝ≥0∞))
    rw [integral_withDensity_eq_integral_smul hd]
    apply integral_congr_ae
    filter_upwards [] with x
    simp [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hp x).le, d, NNReal.smul_def, Real.coe_toNNReal _ (hp x).le]

theorem sqrtDensityIsometry_ae (hv : Measurable v) (hp : ∀ x, 0 < v x)
    (f : Lp E 2 (μ.withDensity (fun x => ENNReal.ofReal (v x)))) :
    (sqrtDensityIsometry hv hp f : A → E) =ᵐ[μ] fun x => Real.sqrt (v x) • f x :=
  MemLp.coeFn_toLp (sqrtMul_memLp hv hp f)

theorem sqrtDensityIsometry_surjective (hv : Measurable v) (hp : ∀ x, 0 < v x) :
    Function.Surjective (sqrtDensityIsometry (μ := μ) (E := E) hv hp) := by
  intro g
  let f (x : A) := (Real.sqrt (v x))⁻¹ • g x
  have hf : AEStronglyMeasurable f μ :=
    (Real.continuous_sqrt.measurable.comp hv).inv.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g)
  have hcancel (x : A) : Real.sqrt (v x) • f x = g x := by
    change Real.sqrt (v x) • ((Real.sqrt (v x))⁻¹ • g x) = g x
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (hp x)).ne', one_smul]
  have hm : MemLp f 2 (μ.withDensity (fun x => ENNReal.ofReal (v x))) :=
    (memLp_density_iff hv hp hf).mpr (MemLp.ae_eq (Eventually.of_forall fun x => (hcancel x).symm) (Lp.memLp g))
  refine ⟨hm.toLp f, Lp.ext ?_⟩
  have h := hm.coeFn_toLp
  rw [ae_density hv hp] at h
  filter_upwards [sqrtDensityIsometry_ae hv hp (hm.toLp f), h] with x hx hy
  rw [hx, hy, hcancel]

end Density

private def densityEquiv {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure A) {v : A → ℝ} (hv : Measurable v) (hp : ∀ x, 0 < v x) :
    Lp E 2 (μ.withDensity fun x => ENNReal.ofReal (v x)) ≃L[ℝ] Lp E 2 μ :=
  (LinearIsometryEquiv.ofSurjective (sqrtDensityIsometry hv hp)
    (sqrtDensityIsometry_surjective hv hp)).toContinuousLinearEquiv

private def valueEquiv : Xw ≃L[ℝ] XH :=
  densityEquiv M (weight_contDiff.continuous.measurable.comp measurable_fst) (fun q => weight_pos q.1)

private def commonEquiv : Gw ≃L[ℝ] Lp ℂ 2 M :=
  densityEquiv M (weight_contDiff.continuous.measurable.comp measurable_fst) (fun q => weight_pos q.1)

private def pointedEquiv : Zw ≃L[ℝ] Lp ℂ 2 Ms :=
  densityEquiv Ms (weight_contDiff.continuous.measurable.comp (measurable_fst.comp measurable_fst))
    (fun p => weight_pos p.1.1)

def logHalf (q : Lab) : ℂ := (1 / 2 : ℝ) • logGrad q.1

private theorem logHalf_measurable : Measurable logHalf := by
  unfold logHalf logGrad
  fun_prop

private theorem logHalf_norm_le (q : Lab) : ‖logHalf q‖ ≤ 1 := by
  rw [logHalf, norm_smul, Real.norm_eq_abs]
  norm_num
  linarith [norm_logGrad_le q.1]

private theorem logHalf_mul_memLp (f : XH) :
    MemLp (fun q => f q • logHalf q) 2 M := by
  refine (Lp.memLp f).of_le ((Lp.aestronglyMeasurable f).smul
    logHalf_measurable.aestronglyMeasurable) ?_
  filter_upwards [] with q
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (logHalf_norm_le q)

private def shearTerm : XH →L[ℝ] Lp ℂ 2 M :=
  LinearMap.mkContinuous
    { toFun := fun f => (logHalf_mul_memLp f).toLp _
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [Lp.coeFn_add f g, MemLp.coeFn_toLp (logHalf_mul_memLp (f+g)),
          MemLp.coeFn_toLp (logHalf_mul_memLp f), MemLp.coeFn_toLp (logHalf_mul_memLp g),
          Lp.coeFn_add ((logHalf_mul_memLp f).toLp _) ((logHalf_mul_memLp g).toLp _)] with q h₁ h₂ h₃ h₄ h₅
        rw [h₂, h₅]
        simp only [Pi.add_apply] at h₁ ⊢
        rw [h₃, h₄, h₁, add_smul]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [Lp.coeFn_smul c f, MemLp.coeFn_toLp (logHalf_mul_memLp (c • f)),
          MemLp.coeFn_toLp (logHalf_mul_memLp f),
          Lp.coeFn_smul c ((logHalf_mul_memLp f).toLp _)] with q h₁ h₂ h₃ h₄
        rw [RingHom.id_apply, h₂, h₄]
        simp only [Pi.smul_apply] at h₁ ⊢
        rw [h₃, h₁, smul_assoc] }
    1 (by
      intro f
      change ‖(logHalf_mul_memLp f).toLp (fun q => f q • logHalf q)‖ ≤ 1 * ‖f‖
      rw [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [MemLp.coeFn_toLp (logHalf_mul_memLp f)] with q hq
      rw [hq, norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (logHalf_norm_le q))

private theorem shearTerm_ae (f : XH) :
    (shearTerm f : Lab → ℂ) =ᵐ[M] fun q => f q • logHalf q :=
  MemLp.coeFn_toLp (logHalf_mul_memLp f)

private def shear : (XH × XK) ≃L[ℝ] (XH × XK) where
  toFun z := (z.1, z.2.1 + shearTerm z.1, z.2.2)
  invFun z := (z.1, z.2.1 - shearTerm z.1, z.2.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' z y := by simp [add_assoc, add_left_comm]
  map_smul' c z := by simp [smul_add]
  continuous_toFun := continuous_fst.prodMk
    (((continuous_fst.comp continuous_snd).add (shearTerm.continuous.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    (((continuous_fst.comp continuous_snd).sub (shearTerm.continuous.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_snd))

/-- Square-root density on each slot, with the tag product-rule correction in the common slot. -/
def triangle : Triplew ≃L[ℝ] (XH × XK) :=
  (valueEquiv.prodCongr (commonEquiv.prodCongr pointedEquiv)).trans shear

theorem triangle_representatives (z : Triplew) :
    ((triangle z).1 : Lab → ℝ) =ᵐ[M] (fun q => Real.sqrt (weight q.1) • z.1 q) ∧
    ((triangle z).2.1 : Lab → ℂ) =ᵐ[M]
      (fun q => Real.sqrt (weight q.1) • z.2.1 q +
        (Real.sqrt (weight q.1) * z.1 q) • logHalf q) ∧
    ((triangle z).2.2 : PointedLab → ℂ) =ᵐ[Ms] (fun p => Real.sqrt (weight p.1.1) • z.2.2 p) := by
  have hv : (valueEquiv z.1 : Lab → ℝ) =ᵐ[M] fun q => Real.sqrt (weight q.1) • z.1 q :=
    sqrtDensityIsometry_ae (weight_contDiff.continuous.measurable.comp measurable_fst) (fun q => weight_pos q.1) _
  have hg : (commonEquiv z.2.1 : Lab → ℂ) =ᵐ[M] fun q => Real.sqrt (weight q.1) • z.2.1 q :=
    sqrtDensityIsometry_ae (weight_contDiff.continuous.measurable.comp measurable_fst) (fun q => weight_pos q.1) _
  have hp : (pointedEquiv z.2.2 : PointedLab → ℂ) =ᵐ[Ms]
      fun p => Real.sqrt (weight p.1.1) • z.2.2 p :=
    sqrtDensityIsometry_ae (weight_contDiff.continuous.measurable.comp
      (measurable_fst.comp measurable_fst)) (fun q => weight_pos q.1.1) _
  refine ⟨hv, ?_, hp⟩
  change (↑↑(commonEquiv z.2.1 + shearTerm (valueEquiv z.1)) : Lab → ℂ) =ᵐ[M] _
  filter_upwards [hv, hg, shearTerm_ae (valueEquiv z.1),
    Lp.coeFn_add (commonEquiv z.2.1) (shearTerm (valueEquiv z.1))] with q h₁ h₂ h₃ h₄
  simp only [Pi.add_apply] at h₄
  rw [h₄, h₂, h₃, h₁, smul_eq_mul]

private def sqrtWeight (x : ℂ) : ℝ := Real.sqrt normalizer * (1 + ‖x‖ ^ 2)⁻¹

private theorem sqrtWeight_eq (x : ℂ) : sqrtWeight x = Real.sqrt (weight x) := by
  rw [weight, Real.sqrt_mul normalizer_pos.le, baseWeight, Real.sqrt_sq (by positivity)]
  rfl

private theorem sqrtWeight_pos (x : ℂ) : 0 < sqrtWeight x := by
  rw [sqrtWeight_eq]
  exact Real.sqrt_pos.2 (weight_pos x)

private theorem sqrtWeight_smooth : ContDiff ℝ ∞ sqrtWeight :=
  contDiff_const.mul ((contDiff_const.add normSq_contDiff).inv fun _ => by positivity)

private theorem gradient_sqrtWeight (x : ℂ) : gradient sqrtWeight x = sqrtWeight x • ((1 / 2 : ℝ) • logGrad x) := by
  have h := ((hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_invNormSq x)).const_mul (Real.sqrt normalizer))
  change (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ sqrtWeight x) = _
  rw [show fderiv ℝ sqrtWeight x = _ from h.fderiv]
  simp only [map_smul, LinearIsometryEquiv.symm_apply_apply, logGrad, sqrtWeight, smul_smul]
  congr 1
  ring

open private tensorSpan tagGrad_tensor D_tensor Z_tensor from Ginibre.Dyn.CoupledCore

set_option maxHeartbeats 1000000 in
private theorem tagMul_mem {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b)
    {F : Lab → ℝ} (hF : F ∈ xyD0) : (fun q : Lab => b q.1 * F q) ∈ xyD0 := by
  rw [← perFactorD0_eq_xyD0] at hF
  unfold perFactorD0 tensorSpan at hF
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨φ,g,hφ,hc,hg,rfl⟩ := h
    simpa only [mul_assoc] using tensor_mem_xyD0 (hb.mul hφ) (show HasCompactSupport (b * φ) from hc.mul_left) hg
  | zero =>
    convert xyD0.zero_mem using 1
    funext q
    exact mul_zero _
  | add F H _ _ hF hH =>
    convert xyD0.add_mem hF hH using 1
    funext q
    exact mul_add _ _ _
  | smul c F _ hF =>
    convert xyD0.smul_mem c hF using 1
    funext q
    exact mul_left_comm (b q.1) c (F q)

set_option maxHeartbeats 2000000 in
private theorem raw_triangle_formula_aux {F : Lab → ℝ} (hmem : F ∈ perFactorD0) :
    ∀ (hF : F ∈ xyD0),
      triangle (restrictTriple (xyGraphMap ⟨F,hF⟩)) =
        xyGraphMap ⟨fun q => sqrtWeight q.1 * F q, tagMul_mem sqrtWeight_smooth hF⟩ := by
    unfold perFactorD0 tensorSpan at hmem
    induction hmem using Submodule.span_induction with
    | mem F ht =>
      obtain ⟨φ,g,hφ,hφc,hg,rfl⟩ := ht
      intro hF
      let U : xyD0 := ⟨fun q => φ q.1 * g q.2,hF⟩
      let V : xyD0 := ⟨fun q => (sqrtWeight * φ) q.1 * g q.2,
        tensor_mem_xyD0 (sqrtWeight_smooth.mul hφ) hφc.mul_left hg⟩
      have he : (⟨fun q => sqrtWeight q.1 * U.val q, tagMul_mem sqrtWeight_smooth U.prop⟩ : xyD0) = V :=
        Subtype.ext (funext (fun _ => (mul_assoc _ _ _).symm))
      change triangle (restrictTriple (xyGraphMap U)) = xyGraphMap
        ⟨fun q => sqrtWeight q.1 * U.val q, tagMul_mem sqrtWeight_smooth U.prop⟩
      rw [he]
      obtain ⟨hu,hgu,hzu⟩ := restrictTriple_xyGraphMap_representatives U
      obtain ⟨hv,hgv,hzv⟩ := xyGraphMap_representatives V
      obtain ⟨h₁,h₂,h₃⟩ := triangle_representatives (restrictTriple (xyGraphMap U))
      rw [show ae Mw = ae M from ae_density
        (weight_contDiff.continuous.measurable.comp measurable_fst) (fun q => weight_pos q.1)] at hu hgu
      rw [show ae Msw = ae Ms from ae_density
        (weight_contDiff.continuous.measurable.comp (measurable_fst.comp measurable_fst))
        (fun p => weight_pos p.1.1)] at hzu
      refine Prod.ext (Lp.ext ?_) (Prod.ext (Lp.ext ?_) (Lp.ext ?_))
      · filter_upwards [h₁,hu,hv] with q h1 h2 h3
        rw [h1,h2,h3,← sqrtWeight_eq,smul_eq_mul]
        exact (mul_assoc _ _ _).symm
      · filter_upwards [h₂,hu,hgu,hgv] with q h1 h2 h3 h4
        rw [h1,h2,h3,h4,← sqrtWeight_eq]
        change sqrtWeight q.1 • G (fun p : Lab => φ p.1 * g p.2) q +
          (sqrtWeight q.1 * (φ q.1 * g q.2)) • logHalf q =
            G (fun p : Lab => (sqrtWeight * φ) p.1 * g p.2) q
        have hs : gradient (sqrtWeight * φ) q.1 =
            sqrtWeight q.1 • gradient φ q.1 + φ q.1 • gradient sqrtWeight q.1 := by
          change (InnerProductSpace.toDual ℝ ℂ).symm
            (fderiv ℝ (sqrtWeight * φ) q.1) = _
          rw [((sqrtWeight_smooth.differentiable (by simp) q.1).hasFDerivAt.mul
            (hφ.differentiable (by simp) q.1).hasFDerivAt).fderiv]
          simp only [map_add, map_smul, gradient]
        have htgt : TaggedCore.tagGrad (fun p : Lab => (sqrtWeight * φ) p.1 * g p.2) q =
            g q.2 • gradient (sqrtWeight * φ) q.1 :=
          tagGrad_tensor (sqrtWeight_smooth.mul hφ) g q
        rw [G, G, tagGrad_tensor hφ, htgt, D_tensor φ hg.1, D_tensor (sqrtWeight * φ) hg.1,
          hs, gradient_sqrtWeight]
        simp only [logHalf, Pi.mul_apply, smul_sub, smul_add, smul_smul]
        module
      · filter_upwards [h₃,hzu,hzv] with p h1 h2 h3
        rw [h1,h2,h3,← sqrtWeight_eq]
        change sqrtWeight p.1.1 • Z (fun q : Lab => φ q.1 * g q.2) p =
          Z (fun q : Lab => (sqrtWeight * φ) q.1 * g q.2) p
        rw [Z_tensor φ hg.1, Z_tensor (sqrtWeight * φ) hg.1, smul_smul, Pi.mul_apply]
    | zero =>
      intro h
      change triangle (restrictTriple (xyGraphMap 0)) = xyGraphMap _
      rw [show (⟨fun q : Lab => sqrtWeight q.1 * (0 : Lab → ℝ) q, _⟩ : xyD0) = 0 by
        apply Subtype.ext; funext q; simp]
      simp
    | add F H hF hH ihF ihH =>
      intro h
      have hf : F ∈ xyD0 := perFactorD0_eq_xyD0 ▸ hF
      have hh : H ∈ xyD0 := perFactorD0_eq_xyD0 ▸ hH
      change triangle (restrictTriple (xyGraphMap ((⟨F,hf⟩ : xyD0) + ⟨H,hh⟩))) = _
      rw [map_add, map_add, map_add, ihF hf, ihH hh, ← map_add]
      congr 1
      apply Subtype.ext
      funext q
      simp [mul_add]
    | smul c F hF ih =>
      intro h
      have hf : F ∈ xyD0 := perFactorD0_eq_xyD0 ▸ hF
      change triangle (restrictTriple (xyGraphMap (c • (⟨F,hf⟩ : xyD0)))) = _
      rw [map_smul, map_smul, map_smul, ih hf, ← map_smul]
      congr 1
      apply Subtype.ext
      funext q
      change c * (sqrtWeight q.1 * F q) = sqrtWeight q.1 * (c * F q)
      ring
private theorem raw_triangle_formula {F : Lab → ℝ} (hF : F ∈ xyD0) :
    let bF : xyD0 := ⟨fun q => sqrtWeight q.1 * F q, tagMul_mem sqrtWeight_smooth hF⟩
    triangle (restrictTriple (xyGraphMap ⟨F,hF⟩)) = xyGraphMap bF :=
  raw_triangle_formula_aux (perFactorD0_eq_xyD0 ▸ hF) hF

/-- The continuous triangle identifies the weighted and ordinary graph closures. -/
theorem triangle_image_graph :
    triangle '' (weightedGraph : Set Triplew) =
      (xyGraph.topologicalClosure : Set (XH × XK)) := by
  have hr : triangle '' weightedRawTriples = (xyGraph : Set (XH × XK)) := by
    rw [weightedRawTriples_eq_range]
    apply Subset.antisymm
    · rintro _ ⟨_,⟨F,rfl⟩,rfl⟩
      exact ⟨_, (raw_triangle_formula F.prop).symm⟩
    · rintro _ ⟨F,rfl⟩
      let U : xyD0 := ⟨fun q => (sqrtWeight q.1)⁻¹ * F.val q,
        tagMul_mem (sqrtWeight_smooth.inv fun x => (sqrtWeight_pos x).ne') F.prop⟩
      refine ⟨_, ⟨U,rfl⟩, ?_⟩
      rw [raw_triangle_formula U.prop]
      congr 1
      apply Subtype.ext
      funext q
      change sqrtWeight q.1 * ((sqrtWeight q.1)⁻¹ * F.val q) = F.val q
      rw [← mul_assoc, mul_inv_cancel₀ (sqrtWeight_pos q.1).ne', one_mul]
  change triangle.toHomeomorph '' closure (Submodule.span ℝ weightedRawTriples : Set Triplew) = _
  rw [triangle.toHomeomorph.image_closure]
  change closure (triangle.toLinearMap '' (Submodule.span ℝ weightedRawTriples : Set Triplew)) = _
  rw [← Submodule.map_coe, Submodule.map_span]
  change closure (Submodule.span ℝ (triangle '' weightedRawTriples) : Set (XH × XK)) = _
  rw [hr, Submodule.span_eq]
  rfl

/-- A weighted graph value determines both weighted derivatives. -/
theorem weightedGraph_value_injective {z v : Triplew}
    (hz : z ∈ weightedGraph) (hv : v ∈ weightedGraph) (h : z.1 = v.1) : z = v := by
  apply triangle.injective
  apply CoupledForm.closedGraph_value_injective
  · change _ ∈ (xyGraph.topologicalClosure : Set (XH × XK))
    rw [← triangle_image_graph]
    exact mem_image_of_mem _ hz
  · change _ ∈ (xyGraph.topologicalClosure : Set (XH × XK))
    rw [← triangle_image_graph]
    exact mem_image_of_mem _ hv
  · change valueEquiv z.1 = valueEquiv v.1
    rw [h]

def weightedBilinear (a : ℝ) (z y : Triplew) : ℝ :=
  a * inner ℝ z.1 y.1 + (1/2 : ℝ) * (inner ℝ z.2.1 y.2.1 + inner ℝ z.2.2 y.2.2 +
    ∫ q : Lab, inner ℝ (z.2.1 q) (y.1 q • logGrad q.1) ∂Mw)

def CoercivityTarget : Prop :=
  ∀ (a : ℝ), 2 ≤ a → ∀ z ∈ weightedGraph,
    (1/4 : ℝ) * (‖z.1‖ ^ 2 + ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2) ≤ weightedBilinear a z z

/-- A.4, for the actual unweighted solve, restricted to the weighted graph. -/
def WeightedSolveTarget : Prop :=
  ∀ (a : ℝ) (ha : 2 ≤ a) (h : XH),
    let z := restrictTriple (CoupledForm.coupledTriple (CoupledForm.coupledForm.solve a
      (lt_of_lt_of_le (by norm_num) ha) h))
    z ∈ weightedGraph ∧
      (∀ v ∈ weightedGraph, weightedBilinear a z v = inner ℝ (restrictValue h) v.1) ∧
      Real.sqrt (‖z.1‖ ^ 2 + ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2) ≤ 4 * ‖restrictValue h‖

end Ginibre.Dyn.WeightedCoupledGraph
