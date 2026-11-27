import Ginibre.Dyn.WeightedCoupledGraph
import Ginibre.Dyn.RelativeForm
import Ginibre.Dyn.JointCovariance
import Ginibre.Dyn.CoupledCoreDensity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Weighted-domain contracts on the pinned relative form and rooted rows. -/

noncomputable section
namespace Ginibre.Dyn.RelativeDomainProjection

open Filter Set MeasureTheory ProbabilityTheory
open Ginibre.ConfSpace
open Ginibre.Core Ginibre.Static
open CoupledCore
open TaggedCore (Lab PointedLab)
open GinibrePalm (palmLaw)
open CoupledCoordinates RelativeForm WeightedCoupledGraph
open Ginibre.Dirichlet
open scoped ENNReal NNReal Topology RealInnerProductSpace ContDiff

/-- The value component agrees with the indicated tag-independent representative. -/
def hasIndependentValue (f : V) (z : Triplew) : Prop :=
  (fun q => z.1 q) =ᵐ[Mw] fun q => f q.2

/-- The weighted derivative slots of a tag-independent pullback. -/
def hasIndependentTriple (u : RelDom) (z : Triplew) : Prop :=
  hasIndependentValue (relativeForm.incl u) z ∧
  (fun q => z.2.1 q) =ᵐ[Mw] (fun q => -(commonDer u q.2)) ∧
  (fun p => z.2.2 p) =ᵐ[Msw] (fun p => occDer u (p.1.2, p.2))

/-- A.2–A.3 on the pinned dD2a domain. -/
def WeightedDomainTarget : Prop :=
  (∀ u : RelDom, ∃ z ∈ weightedGraph, hasIndependentTriple u z) ∧
  (∀ f : V, (∃ z ∈ weightedGraph, hasIndependentValue f z) ↔
    ∃ u : RelDom, relativeForm.incl u = f)

/-- The relative derivative slots are determined by the value on the pinned graph. -/
theorem relDom_eq_of_incl_eq {u v : RelDom} (h : relativeForm.incl u = relativeForm.incl v) :
    u = v :=
  relativeForm.injective h

abbrev EnvPath := C(ℝ≥0, Conf)

/-- The physical environment projection from a coupled path. -/
def envPath (v : JointCovariance.JointPath) : EnvPath :=
  ⟨fun t => (v t).2, continuous_snd.comp v.continuous⟩

theorem measurable_envPath : Measurable envPath :=
  (ContinuousMap.continuous_postcomp (⟨Prod.snd, continuous_snd⟩ :
    C(TaggedCore.Lab, Conf))).measurable

@[simp] theorem envPath_rootPath (v : JointCovariance.JointPath) :
    envPath (JointCovariance.rootPath v) = envPath v :=
  ContinuousMap.ext fun _ => rfl

def envKernel : Kernel Conf EnvPath := JointCovariance.rootKernel.map envPath

def K (r : ℝ≥0) : Kernel Conf Conf := DiffusionUniqueness.pt envKernel r

/-- A.5, at the actual projected rooted rows and the pinned dD2a resolvent. -/
def ProjectedResolventTarget : Prop :=
  ∀ (f : BoundedContinuousFunction Conf ℝ) (a : ℝ) (ha : 2 ≤ a),
    (fun η => ∫ t in Ioi (0 : ℝ),
      Real.exp (-a * t) * ClosedForm.act (K t.toNNReal) f η) =ᵐ[palmLaw]
    (fun η => relativeForm.resolvent a (lt_of_lt_of_le (by norm_num) ha)
      (BoundedContinuousFunction.toLp 2 palmLaw ℝ f) η)

section Product

variable {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]

omit [CompleteSpace E] in
private theorem norm_toLp_sq {C : Type*} [MeasurableSpace C] {m : Measure C}
    {g : C → E} (hg : MemLp g 2 m) : ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂m := by
  rw [@norm_sq_eq_re_inner ℝ _ _ _ _ (hg.toLp g), L2.inner_def]
  simp only [RCLike.re_to_real, real_inner_self_eq_norm_sq]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

omit [CompleteSpace E] [SFinite μ] in
private theorem tensor_memLp {φ : A → ℝ} {g : B → E}
    (hφ : MemLp φ 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : A × B => φ p.1 • g p.2) 2 (μ.prod ν) := by
  have ha := (memLp_two_iff_integrable_sq_norm hφ.aestronglyMeasurable).mp hφ
  have hb := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hm := (hφ.aestronglyMeasurable.comp_fst (ν := ν)).smul
    (hg.aestronglyMeasurable.comp_snd (μ := μ))
  exact (memLp_two_iff_integrable_sq_norm hm).mpr (by
    change Integrable (fun p : A × B => ‖φ p.1 • g p.2‖ ^ 2) (μ.prod ν)
    simpa only [norm_smul, mul_pow] using ha.mul_prod hb)

omit [CompleteSpace E] in
private theorem norm_tensor_toLp {φ : A → ℝ} (hφ : MemLp φ 2 μ) (g : Lp E 2 ν) :
    ‖(tensor_memLp hφ (Lp.memLp g)).toLp (fun p : A × B => φ p.1 • g p.2)‖ =
      ‖hφ.toLp φ‖ * ‖g‖ := by
  have hs : ‖(tensor_memLp hφ (Lp.memLp g)).toLp (fun p : A × B => φ p.1 • g p.2)‖ ^ 2 =
      (‖hφ.toLp φ‖ * ‖g‖) ^ 2 := by
    rw [norm_toLp_sq, mul_pow, norm_toLp_sq]
    nth_rewrite 2 [← Lp.toLp_coeFn g (Lp.memLp g)]
    rw [norm_toLp_sq]
    simp_rw [norm_smul, mul_pow]
    exact integral_prod_mul (fun x => ‖φ x‖ ^ 2) (fun y => ‖g y‖ ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hs

omit [CompleteSpace E] in
/-- Tensor by a scalar tag function, using the product measure on the target. -/
private def tensor {φ : A → ℝ} (hφ : MemLp φ 2 μ) :
    Lp E 2 ν →L[ℝ] Lp E 2 (μ.prod ν) :=
  LinearMap.mkContinuous
    { toFun := fun g => (tensor_memLp hφ (Lp.memLp g)).toLp (fun p => φ p.1 • g p.2)
      map_add' := by
        intro g h
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (tensor_memLp hφ (Lp.memLp (g+h))),
          Lp.coeFn_add ((tensor_memLp hφ (Lp.memLp g)).toLp _)
            ((tensor_memLp hφ (Lp.memLp h)).toLp _),
          MemLp.coeFn_toLp (tensor_memLp hφ (Lp.memLp g)),
          MemLp.coeFn_toLp (tensor_memLp hφ (Lp.memLp h)),
          ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae_eq_comp (Lp.coeFn_add g h))] with p ha hb hc hd he
        rw [ha, hb]
        simp only [Pi.add_apply, Function.comp_apply] at he ⊢
        rw [hc, hd, he, smul_add]
      map_smul' := by
        intro c g
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (tensor_memLp hφ (Lp.memLp (c • g))),
          Lp.coeFn_smul c ((tensor_memLp hφ (Lp.memLp g)).toLp _),
          MemLp.coeFn_toLp (tensor_memLp hφ (Lp.memLp g)),
          ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae_eq_comp (Lp.coeFn_smul c g))] with p ha hb hc hd
        rw [RingHom.id_apply, ha, hb]
        simp only [Pi.smul_apply, Function.comp_apply] at hd ⊢
        rw [hc, hd, smul_comm] }
    ‖hφ.toLp φ‖ (fun g => (norm_tensor_toLp hφ g).le)

omit [CompleteSpace E] in
private theorem tensor_opNorm_le {φ : A → ℝ} (hφ : MemLp φ 2 μ) :
    ‖(tensor hφ : Lp E 2 ν →L[ℝ] Lp E 2 (μ.prod ν))‖ ≤ ‖hφ.toLp φ‖ :=
  ContinuousLinearMap.opNorm_le_bound (tensor (ν := ν) (E := E) hφ)
    (norm_nonneg _) fun g => (norm_tensor_toLp hφ g).le

omit [CompleteSpace E] in
private theorem tensor_ae {φ : A → ℝ} (hφ : MemLp φ 2 μ) (g : Lp E 2 ν) :
    (tensor hφ g : A × B → E) =ᵐ[μ.prod ν] fun p => φ p.1 • g p.2 :=
  MemLp.coeFn_toLp (tensor_memLp hφ (Lp.memLp g))

omit [CompleteSpace E] in
private theorem inner_tensor_tensor {φ ψ : A → ℝ} (hφ : MemLp φ 2 μ) (hψ : MemLp ψ 2 μ)
    (f g : Lp E 2 ν) :
    inner ℝ (tensor hφ f) (tensor hψ g) =
      (∫ x, φ x * ψ x ∂μ) * inner ℝ f g := by
  rw [L2.inner_def, L2.inner_def, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [tensor_ae hφ f, tensor_ae hψ g] with p hp hq
  rw [hp, hq, real_inner_smul_left, real_inner_smul_right, mul_assoc]

/-- Tag averaging as the Hilbert adjoint of tensor multiplication. -/
private def average {φ : A → ℝ} (hφ : MemLp φ 2 μ) :
    Lp E 2 (μ.prod ν) →L[ℝ] Lp E 2 ν :=
  (tensor hφ).adjoint

private theorem average_tensor {φ ψ : A → ℝ} (hφ : MemLp φ 2 μ) (hψ : MemLp ψ 2 μ)
    (g : Lp E 2 ν) :
    average hφ (tensor hψ g) = (∫ x, φ x * ψ x ∂μ) • g := by
  apply ext_inner_right ℝ
  intro f
  rw [average, ContinuousLinearMap.adjoint_inner_left, inner_tensor_tensor,
    real_inner_smul_left]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

end Product

/-- A physical raw tensor factor gives a triple in the raw graph underlying dD2a. -/
theorem physical_raw_mem {g : Conf → ℝ} (hg : g ∈ residualD0) :
    (hg.2.1.toLp g, hg.2.2.1.toLp (GinInst.kin.D g),
        hg.2.2.2.toLp (GinInst.kin.grad g)) ∈ RelClosable.rawRelativeSectorGraph := by
  obtain ⟨hv, hd, hz⟩ := Core.kinD_trial_ae_eq g
  change _ ∈ trialGraph palmLaw GinInst.νs (kinD.trials Csector)
  refine ⟨kinD.trialOf g, ⟨g, hg.1, rfl⟩, ?_, ?_, ?_⟩
  · exact (MemLp.coeFn_toLp hg.2.1).trans hv.symm
  · exact (MemLp.coeFn_toLp hg.2.2.1).trans hd.symm
  · exact (MemLp.coeFn_toLp hg.2.2.2).trans hz.symm

/-- A compact smooth tag test divided by the positive weight is square integrable. -/
theorem div_weight_memLp {a : ℂ → ℝ} (h : Continuous a) (hc : HasCompactSupport a) :
    MemLp (fun x => a x / weight x) 2 tagMeasureW :=
  (h.div weight_contDiff.continuous fun x => (weight_pos x).ne').memLp_of_hasCompactSupport
    (hc.mono' fun x hx => by
      change a x / weight x ≠ 0 at hx
      apply subset_closure
      change a x ≠ 0
      intro h0
      exact hx (by rw [h0, zero_div]))

private theorem div_weight_norm_sq {a : ℂ → ℝ}
    (h : MemLp (fun x => a x / weight x) 2 tagMeasureW) :
    ‖h.toLp (fun x => a x / weight x)‖ ^ 2 =
      ∫ x, ‖a x / Real.sqrt (weight x)‖ ^ 2 ∂tagMeasure := by
  rw [norm_toLp_sq, tagMeasureW]
  let d (x : ℂ) : ℝ≥0 := Real.toNNReal (weight x)
  have hd : Measurable d := weight_contDiff.continuous.measurable.real_toNNReal
  change (∫ x, _ ∂tagMeasure.withDensity (fun x => (d x : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul hd]
  apply integral_congr_ae
  filter_upwards [] with x
  change (d x : ℝ) * ‖a x / weight x‖ ^ 2 = ‖a x / Real.sqrt (weight x)‖ ^ 2
  rw [show (d x : ℝ) = weight x from Real.coe_toNNReal _ (weight_pos x).le,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, div_pow, div_pow,
    Real.sq_sqrt (weight_pos x).le]
  field_simp [(weight_pos x).ne']

private theorem tag_inner_cancel {a φ : ℂ → ℝ} :
    (∫ x, a x / weight x * φ x ∂tagMeasureW) = ∫ x, a x * φ x ∂tagMeasure := by
  rw [tagMeasureW]
  let d (x : ℂ) : ℝ≥0 := Real.toNNReal (weight x)
  change (∫ x, _ ∂tagMeasure.withDensity (fun x => (d x : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul weight_contDiff.continuous.measurable.real_toNNReal]
  apply integral_congr_ae
  filter_upwards [] with x
  change (d x : ℝ) * (a x / weight x * φ x) = a x * φ x
  rw [show (d x : ℝ) = weight x from Real.coe_toNNReal _ (weight_pos x).le]
  field_simp [(weight_pos x).ne']

private theorem measurePreserving_base :
    MeasurePreserving (id : Lab → Lab) (tagMeasureW.prod palmLaw) Mw :=
  ⟨measurable_id, by simpa only [Measure.map_id] using Mw_eq_prod.symm⟩

/-- Average the base slots with respect to the compact tag test times tag measure. -/
def averageBase {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {a : ℂ → ℝ} (h : Continuous a) (hc : HasCompactSupport a) :
    Lp E 2 Mw →L[ℝ] Lp E 2 palmLaw :=
  (average (div_weight_memLp h hc)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ id measurePreserving_base).toContinuousLinearMap

/-- Average the pointed slot with the same tag test after product reassociation. -/
def averagePointed {a : ℂ → ℝ} (h : Continuous a) (hc : HasCompactSupport a) :
    Zw →L[ℝ] ZSlot := by
  let : SFinite GinInst.νs := sFinite_palm_pointed
  let e : PointedLab ≃ᵐ ℂ × (Conf × ℂ) := MeasurableEquiv.prodAssoc
  let hp := measurePreserving_weighted_pointed_assoc
  exact (average (div_weight_memLp h hc)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ e.symm (MeasurePreserving.symm e hp)).toContinuousLinearMap


/-- The Cauchy–Schwarz bound for the compact tag average on a base slot. -/
theorem norm_averageBase_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {a : ℂ → ℝ} (h : Continuous a) (hc : HasCompactSupport a) :
    ‖(averageBase h hc : Lp E 2 Mw →L[ℝ] Lp E 2 palmLaw)‖ ≤
      Real.sqrt (∫ x, ‖a x / Real.sqrt (weight x)‖ ^ 2 ∂tagMeasure) := by
  rw [← div_weight_norm_sq (div_weight_memLp h hc), Real.sqrt_sq (norm_nonneg _)]
  unfold averageBase average
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (LinearIsometry.norm_toContinuousLinearMap_le _)).trans ?_
  exact tensor_opNorm_le (div_weight_memLp h hc)

/-- The same Cauchy–Schwarz bound on the pointed slot. -/
theorem norm_averagePointed_le {a : ℂ → ℝ} (h : Continuous a) (hc : HasCompactSupport a) :
    ‖averagePointed h hc‖ ≤
      Real.sqrt (∫ x, ‖a x / Real.sqrt (weight x)‖ ^ 2 ∂tagMeasure) := by
  let : SFinite GinInst.νs := sFinite_palm_pointed
  rw [← div_weight_norm_sq (div_weight_memLp h hc), Real.sqrt_sq (norm_nonneg _)]
  unfold averagePointed average
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (LinearIsometry.norm_toContinuousLinearMap_le _)).trans ?_
  exact tensor_opNorm_le (div_weight_memLp h hc)

private theorem tensor_eq_of_ae {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {φ : A → ℝ} (hφ : MemLp φ 2 μ) (g : Lp E 2 ν)
    {z : Lp E 2 (μ.prod ν)}
    (hz : (z : A × B → E) =ᵐ[μ.prod ν] fun p => φ p.1 • g p.2) :
    z = tensor hφ g :=
  Lp.ext (hz.trans (tensor_ae hφ g).symm)

private theorem memLp_tag {φ : ℂ → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    MemLp φ 2 tagMeasureW :=
  hφ.memLp_of_hasCompactSupport hc

/-- The base average on a separated tensor with an arbitrary square-integrable tag factor. -/
theorem averageBase_tensor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {a φ : ℂ → ℝ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hφ : MemLp φ 2 tagMeasureW) (g : Lp E 2 palmLaw) (z : Lp E 2 Mw)
    (hz : (z : Lab → E) =ᵐ[Mw] fun q => φ q.1 • g q.2) :
    averageBase ha hac z = (∫ x, a x * φ x ∂tagMeasure) • g := by
  have he := (Lp.coeFn_compMeasurePreserving z measurePreserving_base).trans
    (measurePreserving_base.quasiMeasurePreserving.ae_eq_comp hz)
  change average (div_weight_memLp ha hac) (Lp.compMeasurePreserving id measurePreserving_base z) = _
  rw [tensor_eq_of_ae hφ g he, average_tensor, tag_inner_cancel]

/-- The pointed counterpart of base-slot averaging for a separated tensor. -/
theorem averagePointed_tensor {a φ : ℂ → ℝ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hφ : MemLp φ 2 tagMeasureW) (g : ZSlot) (z : Zw)
    (hz : (z : PointedLab → ℂ) =ᵐ[Msw] fun p => φ p.1.1 • g (p.1.2, p.2)) :
    averagePointed ha hac z = (∫ x, a x * φ x ∂tagMeasure) • g := by
  let : SFinite GinInst.νs := sFinite_palm_pointed
  let e : PointedLab ≃ᵐ ℂ × (Conf × ℂ) := MeasurableEquiv.prodAssoc
  have hp : MeasurePreserving e.symm _ _ :=
    MeasurePreserving.symm e measurePreserving_weighted_pointed_assoc
  have he := (Lp.coeFn_compMeasurePreserving z hp).trans (hp.quasiMeasurePreserving.ae_eq_comp hz)
  change average (div_weight_memLp ha hac) (Lp.compMeasurePreserving e.symm hp z) = _
  rw [tensor_eq_of_ae hφ g he, average_tensor, tag_inner_cancel]

/-- A normalized tag test leaves an independent base value unchanged. -/
theorem averageBase_independent {a : ℂ → ℝ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hn : ∫ x, a x ∂tagMeasure = 1) {f : V} {z : Triplew} (hz : hasIndependentValue f z) :
    averageBase ha hac z.1 = f := by
  have he : (z.1 : Lab → ℝ) =ᵐ[Mw] fun q => (1 : ℝ) • f q.2 := by simpa [hasIndependentValue] using hz
  rw [averageBase_tensor ha hac (memLp_const (1 : ℝ)) f z.1 he]
  simp [hn]

private theorem taggedCompactFinite : IsFiniteMeasureOnCompacts tagMeasure :=
  IsFiniteMeasureOnCompacts.smul volume ENNReal.ofReal_ne_top

private theorem continuous_gradient {a : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) :
    Continuous (gradient a) :=
  (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp (ha.continuous_fderiv (by simp))

private theorem compact_gradient {a : ℂ → ℝ} (ha : HasCompactSupport a) :
    HasCompactSupport (gradient a) := by
  apply ha.mono'
  intro x hx
  apply support_fderiv_subset ℝ
  change fderiv ℝ a x ≠ 0
  intro h
  exact hx (by simp [gradient, h])

/-- Tag-variable integration by parts, in real gradient coordinates on the complex plane. -/
theorem integral_smul_gradient_tag {a φ : ℂ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ x, a x • gradient φ x ∂tagMeasure) = -(∫ x, φ x • gradient a x ∂tagMeasure) := by
  let : IsFiniteMeasureOnCompacts tagMeasure := taggedCompactFinite
  let : tagMeasure.IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul volume (by positivity : ENNReal.ofReal (1 / Real.pi) ≠ 0)
      ENNReal.ofReal_ne_top
  have h₁ : Integrable (fun x => a x • gradient φ x) tagMeasure :=
    (ha.continuous.smul (continuous_gradient hφ)).integrable_of_hasCompactSupport
      (hac.smul_right)
  have h₂ : Integrable (fun x => φ x • gradient a x) tagMeasure :=
    (hφ.continuous.smul (continuous_gradient ha)).integrable_of_hasCompactSupport
      (hφc.smul_right)
  apply (InnerProductSpace.toDual ℝ ℂ).injective
  ext v
  let L : ℂ →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap.flip v
  have hL (g : ℂ → ℝ) (x : ℂ) : L (gradient g x) = fderiv ℝ g x v := by
    change ((InnerProductSpace.toDual ℝ ℂ) (gradient g x)) v = _
    simp [gradient]
  change L (∫ x, a x • gradient φ x ∂tagMeasure) = L (-(∫ x, φ x • gradient a x ∂tagMeasure))
  rw [map_neg, ← L.integral_comp_comm h₁, ← L.integral_comp_comm h₂]
  simp only [map_smul, smul_eq_mul, hL]
  simp_rw [mul_comm (φ _) (fderiv ℝ a _ v)]
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · simpa only [Function.comp_apply, map_smul, smul_eq_mul, hL, mul_comm] using L.integrable_comp h₂
  · simpa only [Function.comp_apply, map_smul, smul_eq_mul, hL] using L.integrable_comp h₁
  · exact (ha.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hac.mul_right
  · exact fun x _ => ha.differentiable (by simp) x
  · exact fun x _ => hφ.differentiable (by simp) x

private def insertVector (v : ℂ) : V →L[ℝ] DSlot :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight v).compLpL 2 palmLaw

private theorem insertVector_ae (v : ℂ) (f : V) :
    (insertVector v f : Conf → ℂ) =ᵐ[palmLaw] fun η => f η • v :=
  ContinuousLinearMap.coeFn_compLpL _ _

private def averageGradient {a : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) :
    Xw →L[ℝ] DSlot :=
  (insertVector 1).comp
    (averageBase (Complex.continuous_re.comp (continuous_gradient ha)) ((compact_gradient hac).comp_left Complex.zero_re)) +
  (insertVector Complex.I).comp
    (averageBase (Complex.continuous_im.comp (continuous_gradient ha)) ((compact_gradient hac).comp_left Complex.zero_im))

private theorem measurePreserving_base_toProd :
    MeasurePreserving (id : Lab → Lab) Mw (tagMeasureW.prod palmLaw) :=
  ⟨measurable_id, by simpa only [Measure.map_id] using Mw_eq_prod⟩

private def baseTensor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {φ : ℂ → ℝ} (hφ : MemLp φ 2 tagMeasureW) : Lp E 2 palmLaw →L[ℝ] Lp E 2 Mw :=
  (Lp.compMeasurePreservingₗᵢ ℝ id measurePreserving_base_toProd).toContinuousLinearMap.comp (tensor hφ)

set_option maxHeartbeats 1200000 in
private theorem baseTensor_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : ℂ → ℝ} (hφ : MemLp φ 2 tagMeasureW) (g : Lp E 2 palmLaw) :
    (baseTensor hφ g : Lab → E) =ᵐ[Mw] fun q => φ q.1 • g q.2 := by
  let f : Lp E 2 (tagMeasureW.prod palmLaw) := tensor hφ g
  change (Lp.compMeasurePreserving id measurePreserving_base_toProd f : Lab → E) =ᵐ[Mw] _
  refine (Lp.coeFn_compMeasurePreserving f measurePreserving_base_toProd).trans ?_
  exact measurePreserving_base_toProd.quasiMeasurePreserving.ae_eq_comp (tensor_ae hφ g)

set_option maxHeartbeats 1000000 in
private def pointedTensor {φ : ℂ → ℝ} (hφ : MemLp φ 2 tagMeasureW) : ZSlot →L[ℝ] Zw :=
  letI : SFinite GinInst.νs := sFinite_palm_pointed
  (Lp.compMeasurePreservingₗᵢ ℝ _ measurePreserving_weighted_pointed_assoc).toContinuousLinearMap.comp
    (tensor hφ)

set_option maxHeartbeats 1000000 in
private theorem pointedTensor_ae {φ : ℂ → ℝ} (hφ : MemLp φ 2 tagMeasureW) (g : ZSlot) :
    (pointedTensor hφ g : PointedLab → ℂ) =ᵐ[Msw] fun p => φ p.1.1 • g (p.1.2,p.2) := by
  let : SFinite GinInst.νs := sFinite_palm_pointed
  let f : Lp ℂ 2 (tagMeasureW.prod GinInst.νs) := tensor hφ g
  change (Lp.compMeasurePreserving _ measurePreserving_weighted_pointed_assoc f :
    PointedLab → ℂ) =ᵐ[Msw] _
  refine (Lp.coeFn_compMeasurePreserving f measurePreserving_weighted_pointed_assoc).trans ?_
  exact measurePreserving_weighted_pointed_assoc.quasiMeasurePreserving.ae_eq_comp (tensor_ae hφ g)

private def vectorTensor {v : ℂ → ℂ} (hr : MemLp (fun x => (v x).re) 2 tagMeasureW)
    (hi : MemLp (fun x => (v x).im) 2 tagMeasureW) : V →L[ℝ] Gw :=
  (baseTensor hr).comp (insertVector 1) + (baseTensor hi).comp (insertVector Complex.I)

private theorem vectorTensor_ae {v : ℂ → ℂ} (hr : MemLp (fun x => (v x).re) 2 tagMeasureW)
    (hi : MemLp (fun x => (v x).im) 2 tagMeasureW) (g : V) :
    (vectorTensor hr hi g : Lab → ℂ) =ᵐ[Mw] fun q => g q.2 • v q.1 := by
  have hr' := (Measure.quasiMeasurePreserving_snd (μ := tagMeasureW) (ν := palmLaw)).ae_eq_comp
    (insertVector_ae 1 g)
  have hi' := (Measure.quasiMeasurePreserving_snd (μ := tagMeasureW) (ν := palmLaw)).ae_eq_comp
    (insertVector_ae Complex.I g)
  rw [← Mw_eq_prod] at hr' hi'
  change (↑↑(baseTensor hr (insertVector 1 g) + baseTensor hi (insertVector Complex.I g)) : Lab → ℂ) =ᵐ[Mw] _
  filter_upwards [baseTensor_ae hr (insertVector 1 g), baseTensor_ae hi (insertVector Complex.I g),
    hr', hi', Lp.coeFn_add (baseTensor hr (insertVector 1 g)) (baseTensor hi (insertVector Complex.I g))]
    with q h₁ h₂ h₃ h₄ h₅
  simp only [Pi.add_apply, Function.comp_apply] at h₃ h₄ h₅
  rw [h₅, h₁, h₂, h₃, h₄]
  conv_rhs => rw [show v q.1 = ((v q.1).re : ℝ) • (1 : ℂ) + (v q.1).im • Complex.I by
    apply Complex.ext <;> simp]
  rw [smul_add, smul_comm (v q.1).re, smul_comm (v q.1).im]

/-- A.3 on all three weighted slots. The common slot subtracts the derivative
of the tag test because the coupled common derivative is the tag derivative minus D. -/
def tagAverage {a : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) :
    Triplew →L[ℝ] (V × Der) :=
  ((averageBase ha.continuous hac).comp (ContinuousLinearMap.fst ℝ Xw (Gw × Zw))).prod
    ((((- (averageBase ha.continuous hac)).comp
        ((ContinuousLinearMap.fst ℝ Gw Zw).comp (ContinuousLinearMap.snd ℝ Xw (Gw × Zw)))) -
      ((averageGradient ha hac).comp (ContinuousLinearMap.fst ℝ Xw (Gw × Zw)))).prod
        ((averagePointed ha.continuous hac).comp
          ((ContinuousLinearMap.snd ℝ Gw Zw).comp (ContinuousLinearMap.snd ℝ Xw (Gw × Zw)))))

theorem tagAverage_value {a : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (hn : ∫ x, a x ∂tagMeasure = 1) {f : V} {z : Triplew}
    (hz : hasIndependentValue f z) : (tagAverage ha hac z).1 = f :=
  averageBase_independent ha.continuous hac hn hz

open private tensorSpan tagGrad_tensor D_tensor Z_tensor from Ginibre.Dyn.CoupledCore

private theorem averageBase_baseTensor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {a φ : ℂ → ℝ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hφ : MemLp φ 2 tagMeasureW) (g : Lp E 2 palmLaw) :
    averageBase ha hac (baseTensor hφ g) = (∫ x, a x * φ x ∂tagMeasure) • g :=
  averageBase_tensor ha hac hφ g _ (baseTensor_ae hφ g)

private theorem averageGradient_tensor {a φ : ℂ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) (hφ : MemLp φ 2 tagMeasureW) (g : V) :
    averageGradient ha hac (baseTensor hφ g) =
      (∫ x, (gradient a x).re * φ x ∂tagMeasure) • insertVector 1 g +
      (∫ x, (gradient a x).im * φ x ∂tagMeasure) • insertVector Complex.I g := by
  simp only [averageGradient, _root_.add_apply, ContinuousLinearMap.comp_apply,
    averageBase_baseTensor, map_smul, Function.comp_apply]

private theorem averageBase_vectorTensor {a : ℂ → ℝ} {v : ℂ → ℂ}
    (ha : Continuous a) (hac : HasCompactSupport a)
    (hr : MemLp (fun x => (v x).re) 2 tagMeasureW)
    (hi : MemLp (fun x => (v x).im) 2 tagMeasureW) (g : V) :
    averageBase ha hac (vectorTensor hr hi g) =
      (∫ x, a x * (v x).re ∂tagMeasure) • insertVector 1 g +
      (∫ x, a x * (v x).im ∂tagMeasure) • insertVector Complex.I g := by
  simp only [vectorTensor, _root_.add_apply, ContinuousLinearMap.comp_apply,
    map_add, averageBase_baseTensor]

private theorem tag_gradient_cancel {a φ : ℂ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ x, a x * (gradient φ x).re ∂tagMeasure) =
      -(∫ x, (gradient a x).re * φ x ∂tagMeasure) ∧
    (∫ x, a x * (gradient φ x).im ∂tagMeasure) =
      -(∫ x, (gradient a x).im * φ x ∂tagMeasure) := by
  let : IsFiniteMeasureOnCompacts tagMeasure := taggedCompactFinite
  have h₁ : Integrable (fun x => a x • gradient φ x) tagMeasure :=
    (ha.continuous.smul (continuous_gradient hφ)).integrable_of_hasCompactSupport hac.smul_right
  have h₂ : Integrable (fun x => φ x • gradient a x) tagMeasure :=
    (hφ.continuous.smul (continuous_gradient ha)).integrable_of_hasCompactSupport hφc.smul_right
  have hL (L : ℂ →L[ℝ] ℝ) :
      (∫ x, a x * L (gradient φ x) ∂tagMeasure) =
        -(∫ x, L (gradient a x) * φ x ∂tagMeasure) := by
    have hh := congrArg L (integral_smul_gradient_tag ha hac hφ hφc)
    rw [map_neg, ← L.integral_comp_comm h₁, ← L.integral_comp_comm h₂] at hh
    simpa only [map_smul, smul_eq_mul, mul_comm (φ _)] using hh
  exact ⟨hL Complex.reCLM,hL Complex.imCLM⟩

private theorem weighted_tensor_slots {φ : ℂ → ℝ} {g : Conf → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hg : g ∈ residualD0) :
    let F : xyD0 := ⟨fun q => φ q.1 * g q.2, tensor_mem_xyD0 hφ hφc hg⟩
    let hφw := memLp_tag hφ.continuous hφc
    let hr := memLp_tag (Complex.continuous_re.comp (continuous_gradient hφ))
      ((compact_gradient hφc).comp_left Complex.zero_re)
    let hi := memLp_tag (Complex.continuous_im.comp (continuous_gradient hφ))
      ((compact_gradient hφc).comp_left Complex.zero_im)
    restrictTriple (xyGraphMap F) =
      (baseTensor hφw (hg.2.1.toLp g),
        vectorTensor hr hi (hg.2.1.toLp g) - baseTensor hφw (hg.2.2.1.toLp (GinInst.kin.D g)),
        pointedTensor hφw (hg.2.2.2.toLp (GinInst.kin.grad g))) := by
  dsimp only
  let F : xyD0 := ⟨fun q => φ q.1 * g q.2, tensor_mem_xyD0 hφ hφc hg⟩
  obtain ⟨hv,hG,hZ⟩ := restrictTriple_xyGraphMap_representatives F
  have hval := (Measure.quasiMeasurePreserving_snd (μ := tagMeasureW) (ν := palmLaw)).ae_eq_comp
    (MemLp.coeFn_toLp hg.2.1)
  have hd := (Measure.quasiMeasurePreserving_snd (μ := tagMeasureW) (ν := palmLaw)).ae_eq_comp
    (MemLp.coeFn_toLp hg.2.2.1)
  rw [← Mw_eq_prod] at hval hd
  let : SFinite GinInst.νs := sFinite_palm_pointed
  have hmark := ((Measure.quasiMeasurePreserving_snd (μ := tagMeasureW)
    (ν := GinInst.νs)).comp measurePreserving_weighted_pointed_assoc.quasiMeasurePreserving).ae_eq_comp
      (MemLp.coeFn_toLp hg.2.2.2)
  let hφw := memLp_tag hφ.continuous hφc
  let hr := memLp_tag (Complex.continuous_re.comp (continuous_gradient hφ))
    ((compact_gradient hφc).comp_left Complex.zero_re)
  let hi := memLp_tag (Complex.continuous_im.comp (continuous_gradient hφ))
    ((compact_gradient hφc).comp_left Complex.zero_im)
  change restrictTriple (xyGraphMap F) =
    (baseTensor hφw (hg.2.1.toLp g),
      vectorTensor hr hi (hg.2.1.toLp g) - baseTensor hφw (hg.2.2.1.toLp (GinInst.kin.D g)),
      pointedTensor hφw (hg.2.2.2.toLp (GinInst.kin.grad g)))
  refine Prod.ext (Lp.ext ?_) (Prod.ext (Lp.ext ?_) (Lp.ext ?_))
  · filter_upwards [hv, hval, baseTensor_ae hφw (hg.2.1.toLp g)] with q h₁ h₂ h₃
    exact h₁.trans (h₃.trans (congrArg (fun y : ℝ => φ q.1 * y) h₂)).symm
  · filter_upwards [hG, hval, hd, vectorTensor_ae hr hi (hg.2.1.toLp g),
      baseTensor_ae hφw (hg.2.2.1.toLp (GinInst.kin.D g)),
      Lp.coeFn_sub (vectorTensor hr hi (hg.2.1.toLp g))
        (baseTensor hφw (hg.2.2.1.toLp (GinInst.kin.D g)))] with q h₁ h₂ h₃ h₄ h₅ h₆
    simp only [Pi.sub_apply, Function.comp_apply] at h₂ h₃ h₆
    rw [h₁, h₆, h₄, h₅, h₂, h₃]
    exact congrArg₂ Sub.sub (tagGrad_tensor hφ g q) (D_tensor φ hg.1 q)
  · filter_upwards [hZ, hmark, pointedTensor_ae hφw (hg.2.2.2.toLp (GinInst.kin.grad g))]
      with p h₁ h₂ h₃
    change (hg.2.2.2.toLp (GinInst.kin.grad g)) (p.1.2,p.2) =
      GinInst.kin.grad g (p.1.2,p.2) at h₂
    rw [h₁, h₃, h₂]
    exact Z_tensor φ hg.1 p

private theorem tagAverage_tensor_mem_raw {a φ : ℂ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    {g : Conf → ℝ} (hg : g ∈ residualD0) :
    tagAverage ha hac (restrictTriple
      (xyGraphMap ⟨fun q => φ q.1 * g q.2, tensor_mem_xyD0 hφ hφc hg⟩)) ∈
      RelClosable.rawRelativeSectorGraph := by
  rw [weighted_tensor_slots hφ hφc hg]
  let c := ∫ x, a x * φ x ∂tagMeasure
  let hφw := memLp_tag hφ.continuous hφc
  let v := hg.2.1.toLp g
  let d := hg.2.2.1.toLp (GinInst.kin.D g)
  let z := hg.2.2.2.toLp (GinInst.kin.grad g)
  let r := memLp_tag (Complex.continuous_re.comp (continuous_gradient hφ))
    ((compact_gradient hφc).comp_left Complex.zero_re)
  let i := memLp_tag (Complex.continuous_im.comp (continuous_gradient hφ))
    ((compact_gradient hφc).comp_left Complex.zero_im)
  have he : tagAverage ha hac
      (baseTensor hφw v, vectorTensor r i v - baseTensor hφw d, pointedTensor hφw z) =
        c • (v,d,z) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact averageBase_baseTensor ha.continuous hac hφw v
    · change -(averageBase ha.continuous hac (vectorTensor r i v - baseTensor hφw d)) -
        averageGradient ha hac (baseTensor hφw v) = c • d
      rw [map_sub, averageBase_baseTensor, averageBase_vectorTensor, averageGradient_tensor]
      obtain ⟨hre,him⟩ := tag_gradient_cancel ha hac hφ hφc
      rw [hre,him, neg_smul, neg_smul]
      abel
    · exact averagePointed_tensor ha.continuous hac hφw z _ (pointedTensor_ae hφw z)
  rw [show _ = c • (v,d,z) from he]
  exact Submodule.smul_mem _ c (physical_raw_mem hg)

theorem tagAverage_raw {a : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (F : xyD0) :
    tagAverage ha hac (restrictTriple (xyGraphMap F)) ∈ RelClosable.rawRelativeSectorGraph := by
  let L : xyD0 →ₗ[ℝ] (V × Der) :=
    (tagAverage ha hac).toLinearMap.comp (restrictTriple.toLinearMap.comp xyGraphMap)
  change L F ∈ _
  let S : Submodule ℝ (Lab → ℝ) :=
    Submodule.map xyD0.subtype (RelClosable.rawRelativeSectorGraph.comap L)
  have h : perFactorD0 ≤ S := by
    unfold perFactorD0 tensorSpan
    apply Submodule.span_le.mpr
    rintro f ⟨φ,g,hφ,hc,hg,rfl⟩
    exact ⟨⟨_,tensor_mem_xyD0 hφ hc hg⟩,tagAverage_tensor_mem_raw ha hac hφ hc hg,rfl⟩
  have hF : F.val ∈ perFactorD0 := by rw [perFactorD0_eq_xyD0]; exact F.prop
  obtain ⟨u,hu,he⟩ := h hF
  have he' : u = F := Subtype.ext he
  exact he' ▸ hu

/-- Extend the raw tag-averaging inclusion by continuity into the pinned
closed graph, retaining all three components. -/
theorem tagAverage_mem_closed {a : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    {z : Triplew} (hz : z ∈ weightedGraph) :
    tagAverage ha hac z ∈ IBPCore.relativeSectorGraph := by
  have hclosed : IsClosed (IBPCore.relativeSectorGraph : Set (V × Der)) :=
    Submodule.isClosed_topologicalClosure _
  have hle : RelClosable.rawRelativeSectorGraph ≤ IBPCore.relativeSectorGraph := by
    intro x hx
    have hp := RelClosable.ginInf_relative_closable_pinned.raw_closure_pinned
    rw [← hp.2.2, ← hp.2.1.graph_closure_eq_closure_graph, hp.1]
    exact subset_closure hx
  refine closure_minimal ?_ (hclosed.preimage (tagAverage ha hac).continuous) hz
  change (Submodule.span ℝ weightedRawTriples : Set Triplew) ⊆
    (IBPCore.relativeSectorGraph.comap (tagAverage ha hac).toLinearMap : Set Triplew)
  change Submodule.span ℝ weightedRawTriples ≤ _
  apply Submodule.span_le.mpr
  rw [weightedRawTriples_eq_range]
  rintro _ ⟨F,rfl⟩
  exact hle (tagAverage_raw ha hac F)

/-- The compact tag average as a continuous map between the two closed graphs. -/
def tagAverageClosed {a : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) :
    weightedGraph →L[ℝ] IBPCore.relativeSectorGraph :=
  ((tagAverage ha hac).comp weightedGraph.subtypeL).codRestrict _ fun z =>
    tagAverage_mem_closed ha hac z.prop

@[simp] theorem tagAverageClosed_coe {a : ℂ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) (z : weightedGraph) :
    (tagAverageClosed ha hac z).val = tagAverage ha hac z.val :=
  rfl

/-- A weighted graph triple with independent value projects into the ordinary dD2a domain. -/
theorem ordinaryLift_of_tagAverage {a : ℂ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) (hn : ∫ x, a x ∂tagMeasure = 1)
    (f : V) {z : Triplew}
    (hz : z ∈ weightedGraph) (hf : hasIndependentValue f z) :
    ∃ u : RelDom, relativeForm.incl u = f ∧
      (relativeForm.incl u, commonDer u, occDer u) = tagAverage ha hac z := by
  have h := tagAverage_mem_closed ha hac hz
  change _ ∈ (IBPCore.relativeSectorGraph : Set (V × Der)) at h
  rw [← relativePin.1] at h
  obtain ⟨u,hu⟩ := h
  exact ⟨u, (congrArg Prod.fst hu).trans (tagAverage_value ha hac hn hf), hu⟩

private def tagBump : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, by norm_num⟩

private theorem tagBump_integral_pos : 0 < ∫ x, tagBump x ∂tagMeasure := by
  let : IsFiniteMeasureOnCompacts tagMeasure := taggedCompactFinite
  have h0 : tagBump 0 = 1 := tagBump.one_of_mem_closedBall (by simp [tagBump])
  have hv : 0 < ∫ x, tagBump x ∂(volume : Measure ℂ) :=
    integral_pos_of_integrable_nonneg_nonzero tagBump.continuous
      (tagBump.continuous.integrable_of_hasCompactSupport tagBump.hasCompactSupport)
      (fun _ => tagBump.nonneg) (h0 ▸ one_ne_zero)
  rw [tagMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  positivity

/-- A normalized compact tag test exists for the actual tag Haar measure. -/
theorem exists_normalized_tag_test :
    ∃ a : ℂ → ℝ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ ∫ x, a x ∂tagMeasure = 1 := by
  let c := (∫ x, tagBump x ∂tagMeasure)⁻¹
  refine ⟨fun x => c * tagBump x, contDiff_const.mul tagBump.contDiff,
    tagBump.hasCompactSupport.mul_left, ?_⟩
  rw [integral_const_mul]
  exact inv_mul_cancel₀ tagBump_integral_pos.ne'

private def tagRadiusInv (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private def tagCut (n : ℕ) (x : ℂ) : ℝ := tagBump (tagRadiusInv n • x)

private theorem invRadius_pos (n : ℕ) : 0 < tagRadiusInv n := by unfold tagRadiusInv; positivity

private theorem tagCut_smooth (n : ℕ) : ContDiff ℝ ∞ (tagCut n) :=
  tagBump.contDiff.comp (contDiff_id.const_smul (tagRadiusInv n))

private theorem tagCut_compact (n : ℕ) : HasCompactSupport (tagCut n) := by
  apply (isCompact_closedBall (0 : ℂ) (2 / tagRadiusInv n)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  change tagBump (tagRadiusInv n • x) ≠ 0 at hx
  have hlt : tagRadiusInv n • x ∈ Metric.ball (0 : ℂ) 2 := by
    rw [← show tagBump.rOut = 2 by rfl, ← tagBump.support_eq]
    exact hx
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (invRadius_pos n)] at hlt
  rw [le_div_iff₀ (invRadius_pos n), mul_comm]
  exact hlt.le

private theorem tagCut_tendsto (x : ℂ) : Tendsto (fun n => tagCut n x) atTop (𝓝 1) := by
  have ht : Tendsto tagRadiusInv atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hz : Tendsto (fun n => tagRadiusInv n • x) atTop (𝓝 (0 : ℂ)) := by
    simpa only [zero_smul] using ht.smul_const x
  have h0 : tagBump (0 : ℂ) = 1 := tagBump.one_of_mem_closedBall (by simp [tagBump])
  have hc := (tagBump.continuous.continuousAt (x := (0 : ℂ))).tendsto.comp hz
  rw [h0] at hc
  exact hc

private theorem gradient_tagCut (n : ℕ) (x : ℂ) :
    gradient (tagCut n) x = tagRadiusInv n • gradient tagBump (tagRadiusInv n • x) := by
  let r := tagRadiusInv n
  have hb : ContDiff ℝ ∞ (tagBump : ℂ → ℝ) := tagBump.contDiff
  have h := ((hb.differentiable (by simp) (r • x)).hasFDerivAt).comp x
    ((hasFDerivAt_id x).const_smul r)
  apply (InnerProductSpace.toDual ℝ ℂ).injective
  ext v
  have he : fderiv ℝ (tagCut n) x = _ := h.fderiv
  rw [show (InnerProductSpace.toDual ℝ ℂ) (gradient (tagCut n) x) = fderiv ℝ (tagCut n) x by
      simp [gradient], he, map_smul]
  simp [gradient, r]

private theorem gradient_tagCut_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, ‖gradient (tagCut n) x‖ ≤ C * tagRadiusInv n := by
  obtain ⟨C,hC⟩ := (compact_gradient tagBump.hasCompactSupport).exists_bound_of_continuous
    (continuous_gradient tagBump.contDiff)
  refine ⟨C,(norm_nonneg _).trans (hC 0),fun n x => ?_⟩
  rw [gradient_tagCut, norm_smul, Real.norm_eq_abs, abs_of_pos (invRadius_pos n), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC _) (invRadius_pos n).le

private theorem gradient_tagCut_tendsto (x : ℂ) :
    Tendsto (fun n => gradient (tagCut n) x) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := gradient_tagCut_bound
  apply squeeze_zero_norm' (Eventually.of_forall fun n => h n x)
  simpa [tagRadiusInv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C

open private tendsto_toLp_of_real_dominated from Ginibre.Dyn.CoupledCoreDensity

private theorem tensor_tendsto_tag {B E : Type*} [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {ν : Measure B} [SFinite ν]
    {φ : ℕ → ℂ → ℝ} {ψ : ℂ → ℝ} (hφ : ∀ n, MemLp (φ n) 2 tagMeasureW)
    (hψ : MemLp ψ 2 tagMeasureW) (g : Lp E 2 ν) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ n x, |φ n x - ψ x| ≤ C)
    (ht : ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 (ψ x))) :
    Tendsto (fun n => tensor (hφ n) g) atTop (𝓝 (tensor hψ g)) := by
  apply tendsto_toLp_of_real_dominated (fun n => tensor_memLp (hφ n) (Lp.memLp g))
    (tensor_memLp hψ (Lp.memLp g))
    (tensor_memLp (memLp_const C) (Lp.memLp g).norm)
  · intro n
    filter_upwards [] with x
    change ‖φ n x.1 • g x.2 - ψ x.1 • g x.2‖ ≤ ‖C • ‖g x.2‖‖
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hbd n x.1) (norm_nonneg _)
  · exact Eventually.of_forall fun x => (ht x.1).smul_const (g x.2)

private theorem tensor_zero_tag {B E : Type*} [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {ν : Measure B} [SFinite ν]
    (g : Lp E 2 ν) : tensor (memLp_const (0 : ℝ) (μ := tagMeasureW)) g = 0 := by
  apply Lp.ext
  filter_upwards [tensor_ae (memLp_const (0 : ℝ) (μ := tagMeasureW)) g,
    Lp.coeFn_zero E 2 (tagMeasureW.prod ν)] with x hx hy
  rw [hx,hy,zero_smul]
  rfl

private def independentTriple : (V × Der) →L[ℝ] Triplew :=
  ((baseTensor (memLp_const (1 : ℝ))).comp (ContinuousLinearMap.fst ℝ V Der)).prod
    (((-(baseTensor (memLp_const (1 : ℝ)))).prodMap (pointedTensor (memLp_const (1 : ℝ)))).comp
      (ContinuousLinearMap.snd ℝ V Der))

/-- The constant-in-tag extension of a relative-domain vector to the weighted spaces. -/
def independentLift : RelDom →L[ℝ] Triplew :=
  independentTriple.comp tripleCLM

theorem independentLift_representatives (u : RelDom) :
    hasIndependentTriple u (independentLift u) := by
  change ((baseTensor (memLp_const (1 : ℝ)) (incl u) : Lab → ℝ) =ᵐ[Mw] fun q => incl u q.2) ∧
    ((↑↑(-(baseTensor (memLp_const (1 : ℝ)) (commonDer u))) : Lab → ℂ) =ᵐ[Mw]
      fun q => -commonDer u q.2) ∧
    ((pointedTensor (memLp_const (1 : ℝ)) (occDer u) : PointedLab → ℂ) =ᵐ[Msw]
      fun p => occDer u (p.1.2,p.2))
  refine ⟨by simpa using baseTensor_ae (memLp_const (1 : ℝ)) (incl u), ?_,
    by simpa using pointedTensor_ae (memLp_const (1 : ℝ)) (occDer u)⟩
  filter_upwards [Lp.coeFn_neg (baseTensor (memLp_const (1 : ℝ)) (commonDer u)),
    baseTensor_ae (memLp_const (1 : ℝ)) (commonDer u)] with q h1 h2
  rw [h1]
  simp only [Pi.neg_apply, h2, one_smul]

set_option maxHeartbeats 1600000 in
private theorem cutoff_tensor_limit {g : Conf → ℝ} (hg : g ∈ residualD0) :
    Tendsto (fun n => restrictTriple (xyGraphMap
      ⟨fun q => tagCut n q.1 * g q.2, tensor_mem_xyD0 (tagCut_smooth n) (tagCut_compact n) hg⟩))
      atTop (𝓝 (independentTriple (hg.2.1.toLp g, hg.2.2.1.toLp (GinInst.kin.D g),
        hg.2.2.2.toLp (GinInst.kin.grad g)))) := by
  let hv := hg.2.1.toLp g
  let hd := hg.2.2.1.toLp (GinInst.kin.D g)
  let hz := hg.2.2.2.toLp (GinInst.kin.grad g)
  let hφ (n : ℕ) := memLp_tag (tagCut_smooth n).continuous (tagCut_compact n)
  let hr (n : ℕ) := memLp_tag (Complex.continuous_re.comp (continuous_gradient (tagCut_smooth n)))
    ((compact_gradient (tagCut_compact n)).comp_left Complex.zero_re)
  let hi (n : ℕ) := memLp_tag (Complex.continuous_im.comp (continuous_gradient (tagCut_smooth n)))
    ((compact_gradient (tagCut_compact n)).comp_left Complex.zero_im)
  have hcut {B E : Type} [MeasurableSpace B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E] {ν : Measure B} [SFinite ν] (v : Lp E 2 ν) :
      Tendsto (fun n => tensor (hφ n) v) atTop (𝓝 (tensor (memLp_const (1 : ℝ)) v)) := by
    apply tensor_tendsto_tag hφ (memLp_const (1 : ℝ)) v zero_le_one _ tagCut_tendsto
    intro n x
    have h0 : 0 ≤ tagCut n x := tagBump.nonneg
    have h1 : tagCut n x ≤ 1 := tagBump.le_one
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨C,hC,hbd⟩ := gradient_tagCut_bound
  have hR (n : ℕ) : tagRadiusInv n ≤ 1 := by
    rw [tagRadiusInv, div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hG (n : ℕ) (x : ℂ) : ‖gradient (tagCut n) x‖ ≤ C :=
    (hbd n x).trans (mul_le_of_le_one_right hC (hR n))
  have hRe : Tendsto (fun n => tensor (hr n) (insertVector 1 hv)) atTop (𝓝 0) := by
    rw [← tensor_zero_tag (insertVector 1 hv)]
    exact tensor_tendsto_tag hr (memLp_const 0) _ hC
      (fun n x => by simpa only [sub_zero, Function.comp_apply] using (Complex.abs_re_le_norm _).trans (hG n x))
      (fun x => (Complex.continuous_re.tendsto 0).comp (gradient_tagCut_tendsto x))
  have hIm : Tendsto (fun n => tensor (hi n) (insertVector Complex.I hv)) atTop (𝓝 0) := by
    rw [← tensor_zero_tag (insertVector Complex.I hv)]
    exact tensor_tendsto_tag hi (memLp_const 0) _ hC
      (fun n x => by simpa only [sub_zero, Function.comp_apply] using (Complex.abs_im_le_norm _).trans (hG n x))
      (fun x => (Complex.continuous_im.tendsto 0).comp (gradient_tagCut_tendsto x))
  let lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :=
    (Lp.compMeasurePreservingₗᵢ ℝ (E := E) (p := 2) id measurePreserving_base_toProd)
  have hV : Tendsto (fun n => baseTensor (hφ n) hv) atTop
      (𝓝 (baseTensor (memLp_const (1 : ℝ)) hv)) :=
    (lift.continuous.tendsto _).comp (hcut hv)
  have hD : Tendsto (fun n => baseTensor (hφ n) hd) atTop
      (𝓝 (baseTensor (memLp_const (1 : ℝ)) hd)) :=
    (lift.continuous.tendsto _).comp (hcut hd)
  have hG' : Tendsto (fun n => vectorTensor (hr n) (hi n) hv) atTop (𝓝 0) := by
    simpa [vectorTensor, baseTensor, lift] using
      (((lift (E := ℂ)).continuous.tendsto 0).comp hRe).add
        (((lift (E := ℂ)).continuous.tendsto 0).comp hIm)
  let : SFinite GinInst.νs := sFinite_palm_pointed
  have hZ : Tendsto (fun n => pointedTensor (hφ n) hz) atTop
      (𝓝 (pointedTensor (memLp_const (1 : ℝ)) hz)) :=
    ((Lp.compMeasurePreservingₗᵢ ℝ (p := 2) (E := ℂ) _
      measurePreserving_weighted_pointed_assoc).continuous.tendsto _).comp
      (hcut hz)
  have he : ∀ n, restrictTriple (xyGraphMap
      ⟨fun q => tagCut n q.1 * g q.2, tensor_mem_xyD0 (tagCut_smooth n) (tagCut_compact n) hg⟩) =
        (baseTensor (hφ n) hv, vectorTensor (hr n) (hi n) hv - baseTensor (hφ n) hd,
          pointedTensor (hφ n) hz) :=
    fun n => weighted_tensor_slots (tagCut_smooth n) (tagCut_compact n) hg
  rw [funext he]
  change Tendsto _ atTop (𝓝 (baseTensor (memLp_const (1 : ℝ)) hv,
    -baseTensor (memLp_const (1 : ℝ)) hd, pointedTensor (memLp_const (1 : ℝ)) hz))
  simpa only [zero_sub] using hV.prodMk_nhds ((hG'.sub hD).prodMk_nhds hZ)

private theorem independentTriple_raw {v : V × Der} (hv : v ∈ RelClosable.rawRelativeSectorGraph) :
    independentTriple v ∈ weightedGraph := by
  change v ∈ trialGraph palmLaw GinInst.νs (kinD.trials Csector) at hv
  obtain ⟨_,⟨g,hg,rfl⟩,hv,hd,hz⟩ := hv
  obtain ⟨h₁,h₂,h₃⟩ := Core.kinD_trial_ae_eq g
  have hvg : (v.1 : Conf → ℝ) =ᵐ[palmLaw] g := hv.trans h₁
  have hdg : (v.2.1 : Conf → ℂ) =ᵐ[palmLaw] GinInst.kin.D g := hd.trans h₂
  have hzg : (v.2.2 : Conf × ℂ → ℂ) =ᵐ[GinInst.νs] GinInst.kin.grad g := hz.trans h₃
  let h : g ∈ residualD0 :=
    ⟨hg,MemLp.ae_eq hvg (Lp.memLp v.1),MemLp.ae_eq hdg (Lp.memLp v.2.1),
      MemLp.ae_eq hzg (Lp.memLp v.2.2)⟩
  have he : v = (h.2.1.toLp g,h.2.2.1.toLp (GinInst.kin.D g),h.2.2.2.toLp (GinInst.kin.grad g)) :=
    Prod.ext (Lp.ext (hvg.trans (MemLp.coeFn_toLp h.2.1).symm))
      (Prod.ext (Lp.ext (hdg.trans (MemLp.coeFn_toLp h.2.2.1).symm))
        (Lp.ext (hzg.trans (MemLp.coeFn_toLp h.2.2.2).symm)))
  rw [he]
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (cutoff_tensor_limit h)
    (Eventually.of_forall fun n => (Submodule.le_topologicalClosure _)
      (Submodule.subset_span (restrictTriple_xyGraphMap
        ⟨_,tensor_mem_xyD0 (tagCut_smooth n) (tagCut_compact n) h⟩)))

/-- A.2: compact tag cutoffs approximate the independent lift in all three slots. -/
theorem independentLift_mem_weighted (u : RelDom) : independentLift u ∈ weightedGraph := by
  have hp := RelClosable.ginInf_relative_closable_pinned.raw_closure_pinned
  have hu := triple_mem_graph u
  rw [← hp.2.2, ← hp.2.1.graph_closure_eq_closure_graph, hp.1] at hu
  exact closure_minimal (fun _ hv => independentTriple_raw hv)
    ((Submodule.isClosed_topologicalClosure _).preimage independentTriple.continuous) hu

theorem weightedDomainTarget : WeightedDomainTarget := by
  refine ⟨fun u => ⟨independentLift u, independentLift_mem_weighted u,
    independentLift_representatives u⟩,fun f => ⟨?_,?_⟩⟩
  · rintro ⟨z,hz,hf⟩
    obtain ⟨a,ha,hac,hn⟩ := exists_normalized_tag_test
    obtain ⟨u,hu,_⟩ := ordinaryLift_of_tagAverage ha hac hn f hz hf
    exact ⟨u,hu⟩
  · rintro ⟨u,rfl⟩
    exact ⟨independentLift u, independentLift_mem_weighted u,
      (independentLift_representatives u).1⟩

/-- Any weighted graph with independent value has the same two derivative slots as the lift. -/
theorem independentTriple_unique {u : RelDom} {z : Triplew}
    (hz : z ∈ weightedGraph) (hv : hasIndependentValue (relativeForm.incl u) z) :
    z = independentLift u :=
  weightedGraph_value_injective hz (independentLift_mem_weighted u)
    (Lp.ext (hv.trans (independentLift_representatives u).1.symm))

private theorem norm_one_tensor {B E : Type*} [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ν : Measure B} [SFinite ν] (g : Lp E 2 ν) :
    ‖tensor (memLp_const (1 : ℝ) (μ := tagMeasureW)) g‖ = ‖g‖ := by
  change ‖(tensor_memLp (memLp_const (1 : ℝ)) (Lp.memLp g)).toLp
      (fun p : ℂ × B => (1 : ℝ) • g p.2)‖ = _
  rw [show ‖(tensor_memLp (memLp_const (1 : ℝ) (μ := tagMeasureW)) (Lp.memLp g)).toLp
      (fun p : ℂ × B => (1 : ℝ) • g p.2)‖ = _ from
        norm_tensor_toLp (memLp_const (1 : ℝ) (μ := tagMeasureW)) g]
  rw [MemLp.toLp_const]
  have hnorm := Lp.norm_const' (μ := tagMeasureW) (p := 2) (c := (1 : ℝ))
    (by norm_num) ENNReal.ofNat_ne_top
  rw [hnorm]
  simp [measureReal_def]

/-- A.2 preserves the individual norms, hence also the unscaled product norm. -/
theorem independentLift_norms (u : RelDom) :
    ‖(independentLift u).1‖ = ‖relativeForm.incl u‖ ∧
    ‖(independentLift u).2.1‖ = ‖commonDer u‖ ∧
    ‖(independentLift u).2.2‖ = ‖occDer u‖ := by
  let : SFinite GinInst.νs := sFinite_palm_pointed
  refine ⟨?_,?_,?_⟩
  · change ‖(Lp.compMeasurePreservingₗᵢ ℝ id measurePreserving_base_toProd)
      (tensor (memLp_const (1 : ℝ)) (incl u))‖ = _
    rw [LinearIsometry.norm_map, norm_one_tensor]
    rfl
  · change ‖-(Lp.compMeasurePreservingₗᵢ ℝ id measurePreserving_base_toProd)
      (tensor (memLp_const (1 : ℝ)) (commonDer u))‖ = _
    rw [norm_neg, LinearIsometry.norm_map, norm_one_tensor]
  · change ‖(Lp.compMeasurePreservingₗᵢ ℝ _ measurePreserving_weighted_pointed_assoc)
      (tensor (memLp_const (1 : ℝ)) (occDer u))‖ = _
    rw [LinearIsometry.norm_map, norm_one_tensor]

/-- The weighted quadratic derivative energy of the independent lift is the pinned
relative energy, with the same factor one half. -/
theorem independentLift_energy (u : RelDom) :
    (1/2 : ℝ) * (‖(independentLift u).2.1‖ ^ 2 + ‖(independentLift u).2.2‖ ^ 2) =
      relativeForm.energy u u := by
  obtain ⟨_,hd,hz⟩ := independentLift_norms u
  rw [hd,hz]
  have h := relativePin.2 u u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  linarith

/-- A physical weighted graph with independent value has the ordinary relative
domain vector and the same derivative energy. -/
theorem weightedIndependent_eq_pinned_energy (f : V) {z : Triplew}
    (hz : z ∈ weightedGraph) (hv : hasIndependentValue f z) :
    ∃ u : RelDom, relativeForm.incl u = f ∧ hasIndependentTriple u z ∧
      (1/2 : ℝ) * (‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2) = relativeForm.energy u u := by
  obtain ⟨u,hu⟩ := (weightedDomainTarget.2 f).mp ⟨z,hz,hv⟩
  have he := independentTriple_unique (u := u) hz (hu ▸ hv)
  rw [he]
  exact ⟨u,hu,independentLift_representatives u,independentLift_energy u⟩

end Ginibre.Dyn.RelativeDomainProjection
