import Ginibre.Fluct.T2CorePins
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! Partial Fourier transformation in the absolute tag coordinate. -/

noncomputable section

namespace Ginibre.Fluct.T2

open MeasureTheory FourierTransform
open scoped ContDiff ENNReal FourierTransform LineDeriv RealInnerProductSpace
open Ginibre.ConfSpace (Conf)
open Ginibre.Dyn
open Ginibre.Fluct.T2.Core

def negFourier (a : SchwartzMap ℂ ℂ) (ξ : ℂ) : ℂ :=
  ∫ x, Complex.exp (-(2 * Real.pi * inner ℝ ξ x : ℝ) * Complex.I) * a x

theorem negFourier_eq_fourier (a : SchwartzMap ℂ ℂ) (ξ : ℂ) :
    negFourier a ξ = (𝓕 a) ξ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', negFourier]
  simp only [smul_eq_mul, Complex.ofReal_neg, neg_mul]
  simp_rw [real_inner_comm ξ]

private theorem tensor_tagGrad (a : SchwartzMap ℂ ℝ) (g : Conf → ℝ) (x : ℂ) (η : Conf) :
    TaggedCore.tagGrad (fun q => a q.1 * g q.2) (x, η) =
      g η • gradient (𝕜 := ℝ) a x := by
  have h : HasFDerivAt a (fderiv ℝ a x) (x + 0) := by
    simpa using (a.differentiable x).hasFDerivAt
  have hc := (h.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).const_add x)).mul_const (g η)
  have hv : HasFDerivAt (fun p : ℂ => a (x + p) * g η) (g η • fderiv ℝ a x) 0 := by
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_id] using hc
  change (InnerProductSpace.toDual ℝ ℂ).symm
    (fderiv ℝ (fun p : ℂ => a (x + p) * g η) 0) = _
  rw [hv.fderiv, map_smul]
  rfl

private theorem lineDeriv_complex_of_real (a : SchwartzMap ℂ ℝ) (v x : ℂ) :
    ∂_{v} (a.postcompCLM Complex.ofRealCLM) x =
      (fderiv ℝ a x v : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x (a.differentiable x).hasFDerivAt
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hd.fderiv

/-- Compute the Fourier symbol of the laboratory tag derivative on a single
compact smooth coupled core tensor. The directional multiplier is positive
imaginary for the negative Fourier phase. -/
theorem coupledTensor_fourier_tag (a : SchwartzMap ℂ ℝ) (ha : HasCompactSupport (⇑a))
    (g : Conf → ℝ) (hg : g ∈ CoupledCore.residualD0) (η : Conf) (ξ v : ℂ) :
    (fun q : TaggedCore.Lab => a q.1 * g q.2) ∈ CoupledCore.xyD0 ∧
    (∫ x, Complex.exp (-(2 * Real.pi * inner ℝ ξ x : ℝ) * Complex.I) *
      (inner ℝ (CoupledCore.G (fun q => a q.1 * g q.2) (x, η)) v : ℂ)) =
      negFourier (a.postcompCLM Complex.ofRealCLM) ξ *
        (Complex.I * (inner ℝ (angular ξ) v : ℂ) * (g η : ℂ) -
          (inner ℝ (GinInst.kin.D g η) v : ℂ)) := by
  refine ⟨CoupledCore.tensor_mem_xyD0 (a.smooth (⊤ : ℕ∞)) ha hg, ?_⟩
  let aC := a.postcompCLM Complex.ofRealCLM
  let F : SchwartzMap ℂ ℂ :=
    (g η : ℂ) • ∂_{v} aC - (inner ℝ (GinInst.kin.D g η) v : ℂ) • aC
  have hG (x : ℂ) :
      (inner ℝ (CoupledCore.G (fun q => a q.1 * g q.2) (x, η)) v : ℂ) = F x := by
    have hD : CoupledCore.D (fun q => a q.1 * g q.2) (x, η) =
        a x • GinInst.kin.D g η :=
      Ginibre.Static.gradient_smul_of_differentiableAt ((Ginibre.Core.guard_kin_Csector hg.1).1 η) (a x)
    rw [CoupledCore.G, tensor_tagGrad, hD, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, inner_gradient_left]
    change ((g η * fderiv ℝ a x v - a x * inner ℝ (GinInst.kin.D g η) v : ℝ) : ℂ) =
      (g η : ℂ) * ∂_{v} aC x - (inner ℝ (GinInst.kin.D g η) v : ℂ) * aC x
    rw [lineDeriv_complex_of_real]
    push_cast
    change _ = (g η : ℂ) * _ - _ * (a x : ℂ)
    ring
  simp_rw [hG]
  change negFourier F ξ = _
  rw [negFourier_eq_fourier, show a.postcompCLM Complex.ofRealCLM = aC by rfl,
    negFourier_eq_fourier]
  change (fourierₗ ℂ (SchwartzMap ℂ ℂ) F) ξ = _
  simp only [F, map_sub, map_smul, fourierₗ_apply, SchwartzMap.fourier_lineDerivOp_eq]
  have hv : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  have hAng : inner ℝ (angular ξ) v = (2 * Real.pi) * inner ℝ ξ v := by
    unfold angular
    exact real_inner_smul_left _ _ _
  simp only [sub_apply, smul_apply, SchwartzMap.smulLeftCLM_apply_apply hv,
    hAng, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

/-- The residual occurrence derivative on the same core tensor is transformed
only in the tag coordinate. -/
theorem coupledTensor_fourier_occ (a : SchwartzMap ℂ ℝ)
    (g : Conf → ℝ) (hg : g ∈ CoupledCore.residualD0) (p : Conf × ℂ) (ξ : ℂ) :
    (∫ x, Complex.exp (-(2 * Real.pi * inner ℝ ξ x : ℝ) * Complex.I) •
      packGrad (CoupledCore.Z (fun q => a q.1 * g q.2) (pointAssoc (x, p))) 0) =
      negFourier (a.postcompCLM Complex.ofRealCLM) ξ • packGrad (GinInst.kin.grad g p) 0 := by
  have hZ (x : ℂ) :
      CoupledCore.Z (fun q => a q.1 * g q.2) (pointAssoc (x, p)) =
        a x • GinInst.kin.grad g p :=
    Ginibre.Static.gradient_smul_of_differentiableAt ((Ginibre.Core.guard_kin_Csector hg.1).2 p)
      (a x)
  have hpack (x : ℂ) :
      packGrad (a x • GinInst.kin.grad g p) 0 =
        (a x : ℂ) • packGrad (GinInst.kin.grad g p) 0 := by
    ext j
    fin_cases j <;> simp [packGrad]
  simp_rw [hZ, hpack, smul_smul]
  rw [negFourier, integral_smul_const]
  rfl

abbrev FourierIso (A E : Type*) [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (μA : Measure A) :=
  Lp E 2 (tag.prod μA) ≃ₗᵢ[ℂ] Lp (Lp E 2 μA) 2 tag

def PinnedFourier {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (μA : Measure A) (U : FourierIso A E μA) : Prop :=
  ∀ (a : SchwartzMap ℂ ℂ) (b : Lp E 2 μA)
    (hab : MemLp (fun p : ℂ × A => a p.1 • b p.2) 2 (tag.prod μA)),
    ∀ᵐ ξ ∂tag, U (hab.toLp _) ξ = negFourier a ξ • b

structure FourierData where
  value : FourierIso Conf ℂ ν
  mark : FourierIso Conf Grad ν
  rest : FourierIso (Conf × ℂ) Grad νs

def FourierRange (f : Lp CV 2 tag) (b : Lp (Lp Grad 2 ν) 2 tag)
    (z : Lp (Lp Grad 2 νs) 2 tag) : Prop :=
  ∃ u : ℂ → CD, AEStronglyMeasurable u tag ∧
    ∀ᵐ ξ ∂tag,
      f ξ = inclC (u ξ) ∧ (∀ᵐ η ∂ν, b ξ η = tagC (angular ξ) (u ξ) η) ∧
      (∀ᵐ p ∂νs, z ξ p = occC (u ξ) p)

def F1PartialFourierClosure (U : FourierData) : Prop :=
  MeasurePreserving pointAssoc (tag.prod νs) Ms ∧
  PinnedFourier ν U.value ∧ PinnedFourier ν U.mark ∧ PinnedFourier νs U.rest ∧
  ∀ (f : Lp ℂ 2 M) (b : Lp Grad 2 M) (z : Lp Grad 2 (tag.prod νs)),
    RawJointTriple f b z ↔ FourierRange (U.value f) (U.mark b) (U.rest z)

private theorem tagWeight_ne_zero : ENNReal.ofReal (1 / Real.pi) ≠ 0 :=
  ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))

local instance : tag.IsAddHaarMeasure :=
  Measure.IsAddHaarMeasure.smul volume tagWeight_ne_zero ENNReal.ofReal_ne_top

section TagPlancherel

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem schwartz_norm_tag (f : SchwartzMap ℂ H) :
    ‖f.toLp 2 tag‖ =
      ((ENNReal.ofReal (1 / Real.pi)) ^ ((2 : ℝ≥0∞).toReal⁻¹)).toReal *
        ‖f.toLp 2 volume‖ := by
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp]
  change (eLpNorm f 2 (ENNReal.ofReal (1 / Real.pi) • volume)).toReal = _
  rw [eLpNorm_smul_measure_of_ne_zero tagWeight_ne_zero, smul_eq_mul, ENNReal.toReal_mul]
  simp only [one_div, ENNReal.toReal_inv]

private theorem schwartz_fourier_norm_tag (f : SchwartzMap ℂ H) :
    ‖(𝓕 f).toLp 2 tag‖ = ‖f.toLp 2 tag‖ := by
  rw [schwartz_norm_tag, schwartz_norm_tag, SchwartzMap.norm_fourier_toL2_eq]

/-- Hilbert-valued Plancherel on the tag coordinate with the same Haar
normalization in the source and target. -/
def tagPlancherel : Lp H 2 tag ≃ₗᵢ[ℂ] Lp H 2 tag :=
  (fourierEquiv ℂ (SchwartzMap ℂ H)).extendOfIsometry
    (SchwartzMap.toLpCLM ℂ H 2 tag) (SchwartzMap.toLpCLM ℂ H 2 tag)
    (SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top)
    (SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top)
    (schwartz_fourier_norm_tag H)

theorem tagPlancherel_toLp (f : SchwartzMap ℂ H) :
    tagPlancherel H (f.toLp 2 tag) = (SchwartzMap.fourierTransformCLM ℂ f).toLp 2 tag := by
  unfold tagPlancherel
  exact LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

end TagPlancherel

namespace PartialFourierL2

open Filter Set
open scoped Topology

variable {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]

private abbrev Joint (μ : Measure A) (ν : Measure B) := Lp E 2 (μ.prod ν)
private abbrev Iterated (μ : Measure A) (ν : Measure B) := Lp (Lp E 2 ν) 2 μ

variable (μ : Measure A) (ν : Measure B) [SFinite ν]

/-- A product-space value and a Bochner value agree on almost every section. -/
private def sectionGraph : Submodule ℂ (Joint (E := E) μ ν × Iterated (E := E) μ ν) where
  carrier := {p | ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, p.1 (x, y) = p.2 x y}
  zero_mem' := by
    change ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, (0 : Joint μ ν) (x,y) = (0 : Iterated μ ν) x y
    filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_zero (μ := μ.prod ν) (E := E) (p := 2)),
      Lp.coeFn_zero (μ := μ) (E := Lp E 2 ν) (p := 2)] with x hxy hx
    filter_upwards [hxy, Lp.coeFn_zero (μ := ν) (E := E) (p := 2)] with y hy hz
    exact hy.trans (by rw [hx]; exact hz.symm)
  add_mem' := by
    intro a b ha hb
    change ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, (a.1 + b.1) (x,y) = (a.2 + b.2) x y
    change (∀ᵐ x ∂μ, ∀ᵐ y ∂ν, a.1 (x,y) = a.2 x y) at ha
    change (∀ᵐ x ∂μ, ∀ᵐ y ∂ν, b.1 (x,y) = b.2 x y) at hb
    filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_add a.1 b.1),
      Lp.coeFn_add a.2 b.2, ha, hb] with x hp hi hax hbx
    filter_upwards [hp, hax, hbx, Lp.coeFn_add (a.2 x) (b.2 x)] with y hy hay hby hinner
    rw [hy, hi]
    exact (congrArg₂ (· + ·) hay hby).trans hinner.symm
  smul_mem' := by
    intro c a ha
    change ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, (c • a.1) (x,y) = (c • a.2) x y
    change (∀ᵐ x ∂μ, ∀ᵐ y ∂ν, a.1 (x,y) = a.2 x y) at ha
    filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c a.1),
      Lp.coeFn_smul c a.2, ha] with x hp hi hax
    filter_upwards [hp, hax, Lp.coeFn_smul c (a.2 x)] with y hy hay hinner
    rw [hy, hi]
    exact (congrArg (c • ·) hay).trans hinner.symm

private theorem lp_enorm_sq {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    {m : Measure X} (f : Lp H 2 m) : ‖f‖ₑ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂m := by
  rw [Lp.enorm_def,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f), eLpNorm',
    ← ENNReal.rpow_mul]
  norm_num

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem sectionGraph_norm (p : sectionGraph (E := E) μ ν) :
    ‖p.1.2‖ = ‖p.1.1‖ := by
  have h : (∀ᵐ x ∂μ, ∀ᵐ y ∂ν, p.1.1 (x,y) = p.1.2 x y) := p.2
  have hsq : ‖p.1.2‖ₑ ^ (2 : ℝ) = ‖p.1.1‖ₑ ^ (2 : ℝ) := by
    rw [lp_enorm_sq, lp_enorm_sq, lintegral_prod _]
    · apply lintegral_congr_ae
      filter_upwards [h] with x hx
      rw [lp_enorm_sq]
      exact lintegral_congr_ae (hx.mono fun y hy => congrArg (fun z : E => ‖z‖ₑ ^ (2 : ℝ)) hy.symm)
    · exact (Lp.aestronglyMeasurable p.1.1).enorm.pow_const _
  have he : (‖p.1.2‖ₑ ^ (2 : ℝ)).toReal = (‖p.1.1‖ₑ ^ (2 : ℝ)).toReal :=
    congrArg ENNReal.toReal hsq
  simp only [← ENNReal.toReal_rpow, toReal_enorm, Real.rpow_two] at he
  nlinarith [norm_nonneg p.1.2, norm_nonneg p.1.1]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem sectionGraph_closed :
    IsClosed (SetLike.coe (sectionGraph (E := E) μ ν) : Set (Joint (E := E) μ ν × Iterated (E := E) μ ν)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro p x hp hx
  have hF : Tendsto (fun n => (p n).1) atTop (𝓝 x.1) :=
    continuous_fst.continuousAt.tendsto.comp hx
  have hG : Tendsto (fun n => (p n).2) atTop (𝓝 x.2) :=
    continuous_snd.continuousAt.tendsto.comp hx
  obtain ⟨j, hj, hjae⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  obtain ⟨k, hk, hkae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hG.comp hj.tendsto_atTop)).exists_seq_tendsto_ae
  have hp' : ∀ n : ℕ, ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, (p n).1 (a,b) = (p n).2 a b := hp
  change ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, x.1 (a,b) = x.2 a b
  filter_upwards [Measure.ae_ae_of_ae_prod hjae, hkae, ae_all_iff.mpr hp'] with a ha hb he
  obtain ⟨l, hl, hlae⟩ := (tendstoInMeasure_of_tendsto_Lp hb).exists_seq_tendsto_ae
  filter_upwards [ha, hlae, ae_all_iff.mpr he] with b hab hba habn
  have hx₁ := (hab.comp hk.tendsto_atTop).comp hl.tendsto_atTop
  have hx₂ : Tendsto (fun n : ℕ => (p (j (k (l n)))).1 (a,b)) atTop (𝓝 (x.2 a b)) := by
    convert hba using 1
    ext n
    exact habn _
  exact tendsto_nhds_unique hx₁ hx₂

private def firstSection : sectionGraph (E := E) μ ν →ₗᵢ[ℂ] Joint (E := E) μ ν where
  toLinearMap := (LinearMap.fst ℂ _ _).comp (sectionGraph μ ν).subtype
  norm_map' z := by
    change ‖z.1.1‖ = max ‖z.1.1‖ ‖z.1.2‖
    rw [sectionGraph_norm μ ν z, max_self]

private def secondSection : sectionGraph (E := E) μ ν →ₗᵢ[ℂ] Iterated (E := E) μ ν where
  toLinearMap := (LinearMap.snd ℂ _ _).comp (sectionGraph μ ν).subtype
  norm_map' z := by
    change ‖z.1.2‖ = max ‖z.1.1‖ ‖z.1.2‖
    rw [sectionGraph_norm μ ν z, max_self]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem jointTensor_memLp [SFinite μ] (a : Lp ℂ 2 μ) (b : Lp E 2 ν) :
    MemLp (fun p : A × B => a p.1 • b p.2) 2 (μ.prod ν) := by
  have ha := Lp.memLp a
  have hb := Lp.memLp b
  refine (memLp_two_iff_integrable_sq_norm
    ((ha.aestronglyMeasurable.comp_fst (ν := ν)).smul
      (hb.aestronglyMeasurable.comp_snd (μ := μ)))).mpr ?_
  change Integrable (fun p : A × B => ‖a p.1 • b p.2‖ ^ 2) (μ.prod ν)
  simp only [norm_smul, mul_pow]
  exact ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha).mul_prod
    ((memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb)

omit [NormedSpace ℝ E] [CompleteSpace E] [SFinite ν] in
private theorem iteratedTensor_memLp (a : Lp ℂ 2 μ) (b : Lp E 2 ν) :
    MemLp (fun x => a x • b) 2 μ :=
  (ContinuousLinearMap.toSpanSingleton ℂ b).comp_memLp a

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem tensor_mem_sectionGraph [SFinite μ] (a : Lp ℂ 2 μ) (b : Lp E 2 ν) :
    ((jointTensor_memLp μ ν a b).toLp _, (iteratedTensor_memLp μ ν a b).toLp _) ∈
      sectionGraph μ ν := by
  change ∀ᵐ x ∂μ, ∀ᵐ y ∂ν,
    ((jointTensor_memLp μ ν a b).toLp _) (x,y) =
      ((iteratedTensor_memLp μ ν a b).toLp _) x y
  filter_upwards [Measure.ae_ae_of_ae_prod (jointTensor_memLp μ ν a b).coeFn_toLp,
    (iteratedTensor_memLp μ ν a b).coeFn_toLp] with x hx hb
  filter_upwards [hx, Lp.coeFn_smul (a x) b] with y hxy hy
  rw [hxy, hb]
  exact hy.symm

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem sectionGraph_indicator_right (b : Lp E 2 ν) {s : Set A}
    (hs : MeasurableSet s) (hfin : μ s ≠ ⊤) [SFinite μ] :
    indicatorConstLp 2 hs hfin b ∈ Set.range (secondSection μ ν) := by
  let a : Lp ℂ 2 μ := indicatorConstLp 2 hs hfin 1
  refine ⟨⟨_, tensor_mem_sectionGraph μ ν a b⟩, Lp.ext ?_⟩
  change ⇑((iteratedTensor_memLp μ ν a b).toLp _) =ᵐ[μ] ⇑(indicatorConstLp 2 hs hfin b)
  filter_upwards [(iteratedTensor_memLp μ ν a b).coeFn_toLp,
    indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hs) (hμs := hfin) (c := b),
    indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hs) (hμs := hfin) (c := (1 : ℂ))]
    with x h₁ h₂ h₃
  rw [h₁, h₂]
  change (a x) • b = _
  change a x = s.indicator (fun _ => (1 : ℂ)) x at h₃
  by_cases hx : x ∈ s <;> simp [h₃, hx]

omit [NormedSpace ℝ E] in
private theorem sectionGraph_surj_right [SFinite μ] :
    Function.Surjective (secondSection (E := E) μ ν) := by
  have : IsClosed (SetLike.coe (sectionGraph (E := E) μ ν) : Set (Joint (E := E) μ ν × Iterated (E := E) μ ν)) :=
    sectionGraph_closed μ ν
  intro f
  refine Lp.induction ENNReal.ofNat_ne_top (fun u => u ∈ Set.range (secondSection μ ν))
    ?_ ?_ (secondSection (E := E) μ ν).isometry.isClosedEmbedding.isClosed_range f
  · intro b s hs hfin
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact sectionGraph_indicator_right μ ν b hs hfin.ne
  · rintro f g _ _ _ ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x+y, by rw [map_add, hx, hy]⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem sectionGraph_rectangle_left [SFinite μ] (c : E) {s : Set A} {t : Set B}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hsf : μ s ≠ ⊤) (htf : ν t ≠ ⊤) :
    indicatorConstLp 2 (hs.prod ht)
      (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hsf htf) c ∈
        Set.range (firstSection μ ν) := by
  let a : Lp ℂ 2 μ := indicatorConstLp 2 hs hsf 1
  let b : Lp E 2 ν := indicatorConstLp 2 ht htf c
  have hfa : ⇑a =ᵐ[μ] s.indicator (fun _ => 1) := indicatorConstLp_coeFn
  have hfb : ⇑b =ᵐ[ν] t.indicator (fun _ => c) := indicatorConstLp_coeFn
  let f := (jointTensor_memLp μ ν a b).toLp _
  have hst : (μ.prod ν) (s ×ˢ t) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hsf htf
  refine ⟨⟨(f, _), tensor_mem_sectionGraph μ ν a b⟩, Lp.ext ?_⟩
  change ⇑f =ᵐ[μ.prod ν] ⇑(indicatorConstLp 2 (hs.prod ht) hst c)
  filter_upwards [(jointTensor_memLp μ ν a b).coeFn_toLp,
    indicatorConstLp_coeFn (p := 2) (hs := hs.prod ht) (hμs := hst) (c := c),
    (Measure.quasiMeasurePreserving_fst (ν := ν)).ae hfa,
    (Measure.quasiMeasurePreserving_snd (μ := μ)).ae hfb] with p hp hq h₁ h₂
  change a p.1 = _ at h₁
  change b p.2 = _ at h₂
  rw [hp, hq]
  rw [h₁, h₂]
  by_cases h₁ : p.1 ∈ s <;> by_cases h₂ : p.2 ∈ t <;> simp [h₁, h₂]

omit [InnerProductSpace ℂ E] in
/-- Testing a square-integrable function on finite rectangles determines it.
On each finite spanning rectangle this is uniqueness of a vector measure. -/
private theorem lp_eq_zero_of_setIntegral_rect [SigmaFinite μ] [SigmaFinite ν]
    (f : Joint (E := E) μ ν)
    (hRect : ∀ (s : Set A) (t : Set B), MeasurableSet s → MeasurableSet t →
      μ s ≠ ⊤ → ν t ≠ ⊤ → (∫ p in s ×ˢ t, f p ∂(μ.prod ν)) = 0) :
    f = 0 := by
  let R (n : ℕ) := spanningSets μ n ×ˢ spanningSets ν n
  have hR (n : ℕ) : MeasurableSet (R n) :=
    (measurableSet_spanningSets μ n).prod (measurableSet_spanningSets ν n)
  have hRfin (n : ℕ) : (μ.prod ν) (R n) ≠ ⊤ := by
    change (μ.prod ν) (spanningSets μ n ×ˢ spanningSets ν n) ≠ ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_spanningSets_lt_top μ n).ne
      (measure_spanningSets_lt_top ν n).ne
  have hZero (n : ℕ) : ∀ᵐ x ∂μ.prod ν, x ∈ R n → f x = 0 := by
    let m := (μ.prod ν).restrict (R n)
    have hi : Integrable (⇑f) m := integrableOn_Lp_of_measure_ne_top f one_le_two (hRfin n)
    have hTest (s : Set A) (t : Set B) (hs : MeasurableSet s) (ht : MeasurableSet t) :
        (∫ p in s ×ˢ t, f p ∂m) = 0 := by
      change (∫ p, f p ∂(((μ.prod ν).restrict (spanningSets μ n ×ˢ spanningSets ν n)).restrict
        (s ×ˢ t))) = 0
      rw [Measure.restrict_restrict (hs.prod ht), Set.prod_inter_prod]
      exact hRect _ _ (hs.inter (measurableSet_spanningSets μ n))
        (ht.inter (measurableSet_spanningSets ν n))
        ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne
        ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n)).ne
    have hv : m.withDensityᵥ (⇑f) = 0 := by
      apply VectorMeasure.ext_of_generateFrom _ _ generateFrom_prod.symm isPiSystem_prod
      · rw [withDensityᵥ_apply hi MeasurableSet.univ, zero_apply, ← Set.univ_prod_univ]
        exact hTest univ univ MeasurableSet.univ MeasurableSet.univ
      · rintro _ ⟨s, hs, t, ht, rfl⟩
        rw [withDensityᵥ_apply hi (hs.prod ht), zero_apply]
        exact hTest s t hs ht
    apply (ae_restrict_iff' (hR n)).mp
    exact hi.ae_eq_zero_of_forall_setIntegral_eq_zero fun U hU _ => by
      rw [← withDensityᵥ_apply hi hU, hv, zero_apply]
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hZero, Lp.coeFn_zero (E := E) (μ := μ.prod ν) (p := 2)] with x hx hz
  obtain ⟨n, hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, R n from by
    have hu := iUnion_eq_univ_iff.mp (iUnion_spanningSets μ) x.1
    have hv := iUnion_eq_univ_iff.mp (iUnion_spanningSets ν) x.2
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    exact mem_iUnion.mpr ⟨max a b, monotone_spanningSets μ (le_max_left ..) ha,
      monotone_spanningSets ν (le_max_right ..) hb⟩)
  exact (hx n hn).trans hz.symm

private theorem sectionGraph_surj_left [SigmaFinite μ] [SigmaFinite ν] :
    Function.Surjective (firstSection (E := E) μ ν) := by
  have : IsClosed (SetLike.coe (sectionGraph (E := E) μ ν) : Set (Joint (E := E) μ ν × Iterated (E := E) μ ν)) :=
    sectionGraph_closed μ ν
  let S := LinearMap.range (firstSection (E := E) μ ν).toLinearMap
  have hS : IsClosed (SetLike.coe S : Set (Joint (E := E) μ ν)) :=
    (firstSection (E := E) μ ν).isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace S := hS.completeSpace_coe
  have hbot : Sᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro f hf
    apply lp_eq_zero_of_setIntegral_rect μ ν f
    intro s t hs ht hsf htf
    have hst : (μ.prod ν) (s ×ˢ t) ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top hsf htf
    let v : E := ∫ p in s ×ˢ t, f p ∂(μ.prod ν)
    have hv := (Submodule.mem_orthogonal S f).mp hf
      (indicatorConstLp 2 (hs.prod ht) hst v)
      (sectionGraph_rectangle_left μ ν v hs ht hsf htf)
    rw [L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ] at hv
    exact inner_self_eq_zero.mp (show inner ℂ v v = 0 from hv)
  have htop : S = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hbot
  intro f
  show f ∈ S
  rw [htop]
  trivial

variable [SigmaFinite μ] [SigmaFinite ν]

/-- Fubini on Hilbert-valued L², retaining the actual almost-everywhere sections. -/
def productL2Curry : Lp E 2 (μ.prod ν) ≃ₗᵢ[ℂ] Lp (Lp E 2 ν) 2 μ :=
  (LinearIsometryEquiv.ofSurjective (firstSection μ ν) (sectionGraph_surj_left μ ν)).symm.trans
    (LinearIsometryEquiv.ofSurjective (secondSection μ ν) (sectionGraph_surj_right μ ν))

theorem productL2Curry_ae (f : Lp E 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f (x,y) = productL2Curry μ ν f x y := by
  obtain ⟨p, hp⟩ := sectionGraph_surj_left μ ν f
  subst f
  have h : productL2Curry μ ν (firstSection μ ν p) = secondSection μ ν p := by
    let e := LinearIsometryEquiv.ofSurjective (firstSection (E := E) μ ν)
      (sectionGraph_surj_left μ ν)
    change secondSection μ ν (e.symm (e p)) = secondSection μ ν p
    rw [e.symm_apply_apply]
  rw [h]
  exact p.2

end PartialFourierL2

open scoped Topology

private theorem sigmaFinite_occurrence : SigmaFinite νs := by
  refine ⟨⟨{
    set := fun n => Set.univ ×ˢ Metric.ball (0 : ℂ) (n : ℝ)
    set_mem := fun _ => trivial
    finite := fun n => ?_
    spanning := ?_ }⟩⟩
  · change GinInst.νs (Set.univ ×ˢ Metric.ball (0 : ℂ) (n : ℝ)) < ⊤
    rw [GinInst.νs, Measure.compProd_apply_prod MeasurableSet.univ Metric.isOpen_ball.measurableSet,
      MeasureTheory.setLIntegral_univ]
    exact (RelDense.palm_count_first_le Metric.isOpen_ball.measurableSet Metric.isBounded_ball).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top Metric.isBounded_ball.measure_lt_top)
  · apply Set.eq_univ_of_forall
    intro p
    obtain ⟨n, hn⟩ := exists_nat_gt ‖p.2‖
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_univ _, by simpa [Metric.mem_ball, dist_zero_right]⟩

section Concrete

variable {A E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
  (μA : Measure A) [SigmaFinite μA]

-- Use the real structure from the complex scalar action, as in Schwartz Fourier theory.
local instance (priority := 1100) : NormedSpace ℝ (Lp E 2 μA) :=
  NormedSpace.complexToReal

/-- Curry the product measure, then Fourier-transform the Hilbert-valued tag coordinate. -/
def partialFourier : FourierIso A E μA :=
  (PartialFourierL2.productL2Curry tag μA).trans (tagPlancherel (Lp E 2 μA))

omit [NormedSpace ℝ E] [SigmaFinite μA] in
private theorem schwartz_fourier_tensor (a : SchwartzMap ℂ ℂ) (b : Lp E 2 μA) (ξ : ℂ) :
    SchwartzMap.fourierTransformCLM ℂ
        (a.postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ b)) ξ =
      negFourier a ξ • b := by
  change 𝓕 (⇑(a.postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ b))) ξ = _
  rw [Real.fourier_eq', negFourier, ← integral_smul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [SchwartzMap.postcompCLM_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_smul,
    real_inner_comm x ξ]
  simp only [Complex.ofReal_neg, neg_mul]

theorem partialFourier_pinned : PinnedFourier μA (partialFourier (E := E) μA) := by
  intro a b hab
  let l : FourierIso A E μA := PartialFourierL2.productL2Curry tag μA
  let s := a.postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ b)
  have h : l (hab.toLp _) = s.toLp 2 tag := by
    apply Lp.ext
    filter_upwards [PartialFourierL2.productL2Curry_ae tag μA (hab.toLp _),
      Measure.ae_ae_of_ae_prod hab.coeFn_toLp, s.coeFn_toLp 2 tag] with ξ hx hy hz
    rw [hz]
    apply Lp.ext
    filter_upwards [hx, hy, Lp.coeFn_smul (a ξ) b] with η h₁ h₂ h₃
    change l (hab.toLp _) ξ η = (a ξ • b) η
    exact h₁.symm.trans (h₂.trans h₃.symm)
  change ∀ᵐ ξ ∂tag, tagPlancherel (Lp E 2 μA) (l (hab.toLp _)) ξ = _
  rw [h, tagPlancherel_toLp (Lp E 2 μA) s]
  exact ((SchwartzMap.fourierTransformCLM ℂ s).coeFn_toLp 2 tag).mono fun ξ hξ =>
    hξ.trans (schwartz_fourier_tensor μA a b ξ)

end Concrete

/-- The three concrete Plancherel equivalences from the accepted contract. -/
def fourierData : FourierData := by
  letI : SigmaFinite νs := sigmaFinite_occurrence
  exact ⟨partialFourier ν, partialFourier ν, partialFourier νs⟩

theorem fourierData_pinned :
    MeasurePreserving pointAssoc (tag.prod νs) Ms ∧
    PinnedFourier ν fourierData.value ∧ PinnedFourier ν fourierData.mark ∧
    PinnedFourier νs fourierData.rest := by
  have : SigmaFinite νs := sigmaFinite_occurrence
  exact ⟨measurePreserving_pointAssoc, partialFourier_pinned ν, partialFourier_pinned ν,
    partialFourier_pinned νs⟩

/-- The graph equivalence still to be proved for the concrete Plancherel maps. -/
def F1PartialFourierGraphOpen : Prop :=
  ∀ (f : Lp ℂ 2 M) (b : Lp Grad 2 M) (z : Lp Grad 2 (tag.prod νs)),
    RawJointTriple f b z ↔ FourierRange (fourierData.value f) (fourierData.mark b)
      (fourierData.rest z)

/-- The tag multiplier has the exact Euclidean operator norm at each value. -/
theorem norm_freqShift (k f : ℂ) : ‖freqShift k f‖ = ‖k‖ * ‖f‖ := by
  have h₀ : ‖freqShift k f 0‖ = |k.re| * ‖f‖ := by
    simp [freqShift]
  have h₁ : ‖freqShift k f 1‖ = |k.im| * ‖f‖ := by
    simp [freqShift]
  have hk : ‖k‖ ^ 2 = k.re ^ 2 + k.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsq : ‖freqShift k f‖ ^ 2 = (‖k‖ * ‖f‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h₀, h₁,
      mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, ← add_mul, hk]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- Bounds in both directions for the common-translation slot. On a bounded
frequency set the scalar coefficient is uniformly bounded. -/
theorem shiftedTag_norm_bounds (ξ : ℂ) (u : CD) (η : Conf) :
    let a := packGrad (common u.ofLp.1 η) (common u.ofLp.2 η)
    let b := tagC (angular ξ) u η
    let r := (2 * Real.pi * ‖ξ‖) * ‖valueC u η‖
    ‖a‖ ≤ r + ‖b‖ ∧ ‖b‖ ≤ r + ‖a‖ := by
  dsimp only
  have h : ‖freqShift (angular ξ) (valueC u η)‖ =
      (2 * Real.pi * ‖ξ‖) * ‖valueC u η‖ := by
    rw [norm_freqShift, angular, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  constructor
  · have hsub : freqShift (angular ξ) (valueC u η) - tagC (angular ξ) u η =
          packGrad (common u.ofLp.1 η) (common u.ofLp.2 η) := by
      simp [tagC]
    rw [← hsub, ← h]
    exact norm_sub_le _ _
  · rw [← h]
    exact norm_sub_le _ _

end Ginibre.Fluct.T2
