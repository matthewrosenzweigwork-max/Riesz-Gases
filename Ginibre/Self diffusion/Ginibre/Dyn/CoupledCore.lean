import Ginibre.Dyn.CoupledCoordinates
import Ginibre.Dyn.RelDense

/-! The raw ordinary coupled core and its coordinate derivatives. -/

noncomputable section

namespace Ginibre.Dyn.CoupledCore

open MeasureTheory ProbabilityTheory Set Filter Function
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core Ginibre.Static GinibrePalm
open Ginibre.Dyn.TaggedCore Ginibre.Dyn.CoupledCoordinates
open scoped ENNReal ContDiff Topology

open private measurable_gradient_family from Ginibre.Dyn.UnmarkedCore

/-- The derivative for common positive translation of the residual at fixed tag. -/
def D (F : Lab → ℝ) (q : Lab) : ℂ :=
  gradient (fun a : ℂ => F (q.1, shift a q.2)) 0

/-- The laboratory tag derivative expressed in coupled coordinates. -/
def G (F : Lab → ℝ) (q : Lab) : ℂ := tagGrad F q - D F q

abbrev Z := otherGrad

private theorem shift_germ_tuple {g : Conf → ℝ} {R : ℝ} (hl : IsLocal R g) (η : Conf)
    {n : ℕ} {w : Fin n → ℂ}
    (hw : η.toMeasure.restrict (Metric.ball 0 (R + 1)) = Ginibre.Finite.conf w) :
    (fun a : ℂ => g (shift a η)) =ᶠ[𝓝 0] (fun a => g (ofTuple (fun j => w j + a))) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with a ha
  rw [← shift_ofTuple]
  apply hl
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, shift_toMeasure, shift_toMeasure,
    Measure.map_apply (measurable_add_const a) (hs.inter Metric.isOpen_ball.measurableSet),
    Measure.map_apply (measurable_add_const a) (hs.inter Metric.isOpen_ball.measurableSet),
    ofTuple_toMeasure, ← hw, Measure.restrict_apply
      ((measurable_add_const a) (hs.inter Metric.isOpen_ball.measurableSet))]
  congr 1
  symm
  apply inter_eq_left.mpr
  intro z hz
  have hz' : z + a ∈ Metric.ball (0 : ℂ) R := hz.2
  rw [Metric.mem_ball, dist_zero_right] at ha hz' ⊢
  calc ‖z‖ = ‖(z + a) - a‖ := by rw [add_sub_cancel_right]
       _ ≤ ‖z + a‖ + ‖a‖ := norm_sub_le _ _
       _ < R + 1 := add_lt_add hz' ha

/-- At each configuration a single buffered tuple handles both independent
displacements. Multiplicities are kept in the tuple. -/
theorem contDiffAt_joint_germ {F : Lab → ℝ} (hF : F ∈ LabTensor) (q : Lab) :
    ContDiffAt ℝ ∞ (fun v : ℂ × ℂ => F (q.1 + v.1, shift v.2 q.2)) 0 := by
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨φ, g, hφ, _, hg, rfl⟩ := h
    obtain ⟨R,hl⟩ := hg.2.1
    obtain ⟨n,w,hw⟩ := exists_tuple_restrict q.2 0 (R + 1)
    have hc : ContDiff ℝ ∞ (fun v : ℂ × ℂ => φ (q.1 + v.1) *
        g (ofTuple (fun j : Fin n => w j + v.2))) :=
      (hφ.comp (contDiff_const.add contDiff_fst)).mul
        ((hg.2.2 n).comp (contDiff_pi.mpr fun _ => contDiff_const.add contDiff_snd))
    apply hc.contDiffAt.congr_of_eventuallyEq
    have hs : Tendsto (Prod.snd : ℂ × ℂ → ℂ) (𝓝 0) (𝓝 0) :=
      continuous_snd.continuousAt
    filter_upwards [hs.eventually (shift_germ_tuple hl q.2 hw)] with v hv
    exact congrArg (fun r : ℝ => φ (q.1 + v.1) * r) hv
  | zero => exact contDiffAt_const
  | add F H _ _ hf hh => exact hf.add hh
  | smul c F _ hf => exact hf.const_smul c

private theorem differentiableAt_translation {F : Lab → ℝ} (hF : F ∈ LabTensor) (q : Lab) :
    DifferentiableAt ℝ (fun a : ℂ => F (q.1, shift a q.2)) 0 := by
  have hgerm := (contDiffAt_joint_germ hF q).differentiableAt (by simp)
  let L : ℂ →L[ℝ] (ℂ × ℂ) := ContinuousLinearMap.inr ℝ ℂ ℂ
  have hd : DifferentiableAt ℝ (fun v : ℂ × ℂ => F (q.1 + v.1, shift v.2 q.2)) (L 0) := by
    simpa only [map_zero] using hgerm
  simpa [L,Function.comp_def] using hd.comp 0 L.differentiableAt

theorem measurable_D {F : Lab → ℝ} (hF : F ∈ LabTensor) : Measurable (D F) := by
  apply measurable_gradient_family
  · intro a
    exact (measurable_of_mem_LabTensor hF).comp
      (measurable_fst.prodMk ((measurable_shift a).comp measurable_snd))
  · intro q
    exact (differentiableAt_translation hF q).hasFDerivAt.hasGradientAt

theorem measurable_G {F : Lab → ℝ} (hF : F ∈ LabTensor) : Measurable (G F) :=
  (measurable_tagGrad hF).sub (measurable_D hF)

theorem measurable_Z {F : Lab → ℝ} (hF : F ∈ LabTensor) : Measurable (Z F) :=
  measurable_otherGrad hF

@[simp] theorem D_zero : D 0 = 0 := by funext q; simp [D]
@[simp] theorem G_zero : G 0 = 0 := by funext q; simp [G]

theorem D_add {F H : Lab → ℝ} (hF : F ∈ LabTensor) (hH : H ∈ LabTensor) :
    D (F + H) = D F + D H := by
  funext q
  exact gradient_add_of_differentiableAt
    (differentiableAt_translation hF q) (differentiableAt_translation hH q)

theorem D_smul (c : ℝ) {F : Lab → ℝ} (hF : F ∈ LabTensor) :
    D (c • F) = c • D F := by
  funext q
  exact gradient_smul_of_differentiableAt (differentiableAt_translation hF q) c

theorem G_add {F H : Lab → ℝ} (hF : F ∈ LabTensor) (hH : H ∈ LabTensor) :
    G (F + H) = G F + G H := by
  funext q
  simp only [G, tagGrad_add hF hH, D_add hF hH, Pi.add_apply]
  abel

theorem G_smul (c : ℝ) {F : Lab → ℝ} (hF : F ∈ LabTensor) :
    G (c • F) = c • G F := by
  funext q
  simp only [G,tagGrad_smul c hF,D_smul c hF,Pi.smul_apply,smul_sub]

private theorem gradient_of_linear_germ (H : ℂ × ℂ → ℝ) (hH : DifferentiableAt ℝ H 0)
    (L : ℂ →L[ℝ] ℂ × ℂ) :
    gradient (fun a => H (L a)) 0 =
      (InnerProductSpace.toDual ℝ ℂ).symm ((fderiv ℝ H 0).comp L) := by
  have h : HasFDerivAt H (fderiv ℝ H 0) (L 0) := by
    simpa only [map_zero] using hH.hasFDerivAt
  exact congrArg (InnerProductSpace.toDual ℝ ℂ).symm
    (h.comp (0 : ℂ) L.hasFDerivAt).fderiv

private theorem joint_gradient_sub (H : ℂ × ℂ → ℝ) (hH : DifferentiableAt ℝ H 0) :
    gradient (fun a : ℂ => H (a,-a)) 0 =
      gradient (fun a : ℂ => H (a,0)) 0 - gradient (fun a : ℂ => H (0,a)) 0 := by
  let L := ContinuousLinearMap.inl ℝ ℂ ℂ
  let R := ContinuousLinearMap.inr ℝ ℂ ℂ
  have h := gradient_of_linear_germ H hH (L - R)
  rw [ContinuousLinearMap.comp_sub, map_sub, ← gradient_of_linear_germ H hH L,
    ← gradient_of_linear_germ H hH R] at h
  simpa [L,R,sub_apply] using h

private theorem joint_gradient_add (H : ℂ × ℂ → ℝ) (hH : DifferentiableAt ℝ H 0) :
    gradient (fun a : ℂ => H (a,a)) 0 =
      gradient (fun a : ℂ => H (a,0)) 0 + gradient (fun a : ℂ => H (0,a)) 0 := by
  let L := ContinuousLinearMap.inl ℝ ℂ ℂ
  let R := ContinuousLinearMap.inr ℝ ℂ ℂ
  have h := gradient_of_linear_germ H hH (L + R)
  rw [ContinuousLinearMap.comp_add, map_add, ← gradient_of_linear_germ H hH L,
    ← gradient_of_linear_germ H hH R] at h
  simpa [L,R,add_apply] using h

/-- Pullback to the laboratory gives the difference of the tag partial and
the positive common-translation derivative. -/
theorem tagGrad_pull_recentre {F : Lab → ℝ} (hF : F ∈ LabTensor) (q : Lab) :
    tagGrad (F ∘ I) q = G F (I q) := by
  let H (v : ℂ × ℂ) := F ((I q).1 + v.1, shift v.2 (I q).2)
  have hd : DifferentiableAt ℝ H 0 := (contDiffAt_joint_germ hF (I q)).differentiableAt (by simp)
  have h := joint_gradient_sub H hd
  have he (a : ℂ) : I (q.1 + a,q.2) = ((I q).1 + a,shift (-a) (I q).2) := by
    simp [recentre,shift_shift,add_comm]
  simpa only [tagGrad,G,D,Function.comp_apply,he,H,shift_zero,add_zero] using h

theorem tagGrad_push_unrecentre {F : Lab → ℝ} (hF : F ∈ LabTensor) (q : Lab) :
    tagGrad (F ∘ J) q = tagGrad F (J q) + D F (J q) := by
  let H (v : ℂ × ℂ) := F ((J q).1 + v.1, shift v.2 (J q).2)
  have hd : DifferentiableAt ℝ H 0 := (contDiffAt_joint_germ hF (J q)).differentiableAt (by simp)
  have h := joint_gradient_add H hd
  have he (a : ℂ) : J (q.1 + a,q.2) = ((J q).1 + a,shift a (J q).2) := by
    simp [J,shift_shift]
  simpa only [tagGrad,D,Function.comp_apply,he,H,shift_zero,add_zero] using h

theorem D_push_unrecentre (F : Lab → ℝ) (q : Lab) : D (F ∘ J) q = D F (J q) := by
  unfold D
  congr 1
  funext a
  simp [J,shift_shift,add_comm]

theorem G_push_unrecentre {F : Lab → ℝ} (hF : F ∈ LabTensor) (q : Lab) :
    G (F ∘ J) q = tagGrad F (J q) := by
  rw [G,tagGrad_push_unrecentre hF,D_push_unrecentre,add_sub_cancel_right]

private theorem move_shift (a : ℂ) (p : Conf × ℂ) (h : ℂ) :
    shift a (GinInst.kin.move p h) = GinInst.kin.move (shift a p.1,p.2+a) h :=
  GinInst.ginLabHyp.move_equiv a p h

theorem otherGrad_pull_recentre (F : Lab → ℝ) (p : PointedLab) :
    otherGrad (F ∘ I) p = Z F (Is p) := by
  unfold otherGrad
  congr 1
  funext h
  change F (p.1.1, shift (-p.1.1) (GinInst.kin.move (p.1.2,p.2) h)) =
    F (p.1.1, GinInst.kin.move (shift (-p.1.1) p.1.2,p.2 - p.1.1) h)
  rw [move_shift]
  rfl

theorem otherGrad_push_unrecentre (F : Lab → ℝ) (p : PointedLab) :
    Z (F ∘ J) p = otherGrad F (Js p) := by
  change otherGrad (F ∘ J) p = otherGrad F (Js p)
  unfold otherGrad
  congr 1
  funext h
  exact congrArg (fun ξ => F (p.1.1,ξ)) (move_shift p.1.1 (p.1.2,p.2) h)

theorem pull_recentre_gradients {F : Lab → ℝ} (hF : F ∈ LabTensor) :
    tagGrad (F ∘ I) = G F ∘ I ∧ otherGrad (F ∘ I) = Z F ∘ Is :=
  ⟨funext (tagGrad_pull_recentre hF),funext (otherGrad_pull_recentre F)⟩

theorem push_unrecentre_gradients {F : Lab → ℝ} (hF : F ∈ LabTensor) :
    G (F ∘ J) = tagGrad F ∘ J ∧ Z (F ∘ J) = otherGrad F ∘ Js :=
  ⟨funext (G_push_unrecentre hF),funext (otherGrad_push_unrecentre F)⟩

/-- The finite-energy filter is applied to the entire algebraic sum. -/
def xyD0 : Submodule ℝ (Lab → ℝ) where
  carrier := {F | F ∈ LabTensor ∧ MemLp F 2 M ∧ MemLp (G F) 2 M ∧ MemLp (Z F) 2 Ms}
  zero_mem' := ⟨LabTensor.zero_mem,MemLp.zero,by simp [MemLp.zero],by simp [MemLp.zero]⟩
  add_mem' := by
    rintro F H ⟨hF,hv,ht,hz⟩ ⟨hH,hv',ht',hz'⟩
    refine ⟨LabTensor.add_mem hF hH,hv.add hv',G_add hF hH ▸ ht.add ht',?_⟩
    change MemLp (otherGrad (F + H)) 2 Ms
    rw [otherGrad_add hF hH]
    exact hz.add hz'
  smul_mem' := by
    rintro c F ⟨hF,hv,ht,hz⟩
    refine ⟨LabTensor.smul_mem c hF,hv.const_smul c,G_smul c hF ▸ ht.const_smul c,?_⟩
    change MemLp (otherGrad (c • F)) 2 Ms
    rw [otherGrad_smul c hF]
    exact hz.const_smul c

def xyValue (F : xyD0) : XH := F.2.2.1.toLp F.1
def xyTag (F : xyD0) : Lp ℂ 2 M := F.2.2.2.1.toLp (G F.1)
def xyOther (F : xyD0) : Lp ℂ 2 Ms := F.2.2.2.2.toLp (Z F.1)

def xyGraphMap : xyD0 →ₗ[ℝ] XH × XK where
  toFun F := (xyValue F,xyTag F,xyOther F)
  map_add' F H := by
    refine Prod.ext (MemLp.toLp_add F.2.2.1 H.2.2.1) (Prod.ext ?_ ?_)
    · change xyTag (F + H) = xyTag F + xyTag H
      unfold xyTag
      rw [← MemLp.toLp_add F.2.2.2.1 H.2.2.2.1]
      exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq (G_add F.2.1 H.2.1))
    · change xyOther (F + H) = xyOther F + xyOther H
      unfold xyOther
      rw [← MemLp.toLp_add F.2.2.2.2 H.2.2.2.2]
      exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq (otherGrad_add F.2.1 H.2.1))
  map_smul' c F := by
    refine Prod.ext (MemLp.toLp_const_smul c F.2.2.1) (Prod.ext ?_ ?_)
    · change xyTag (c • F) = c • xyTag F
      unfold xyTag
      rw [← MemLp.toLp_const_smul c F.2.2.2.1]
      exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq (G_smul c F.2.1))
    · change xyOther (c • F) = c • xyOther F
      unfold xyOther
      rw [← MemLp.toLp_const_smul c F.2.2.2.2]
      exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq (otherGrad_smul c F.2.1))

def triples : Set (XH × XK) := {v | ∃ (f : Lab → ℝ), f ∈ LabTensor ∧
  ∃ (hv : MemLp f 2 M) (hg : MemLp (G f) 2 M) (hz : MemLp (Z f) 2 Ms),
    v = (hv.toLp f, hg.toLp (G f), hz.toLp (Z f))}

def xyGraph : Submodule ℝ (XH × XK) := LinearMap.range xyGraphMap

theorem coe_xyGraph_eq_triples : (xyGraph : Set (XH × XK)) = triples := by
  ext v; constructor
  · rintro ⟨F,rfl⟩
    exact ⟨F.1,F.2.1,F.2.2.1,F.2.2.2.1,F.2.2.2.2,rfl⟩
  · rintro ⟨F,hF,hv,hg,hz,rfl⟩
    exact ⟨⟨F,hF,hv,hg,hz⟩,rfl⟩

theorem xyGraph_eq_span : xyGraph = Submodule.span ℝ triples := by
  rw [← coe_xyGraph_eq_triples, Submodule.span_eq]

theorem xyGraphMap_representatives (F : xyD0) :
    ((xyGraphMap F).1 : Lab → ℝ) =ᵐ[M] F.1 ∧
    ((xyGraphMap F).2.1 : Lab → ℂ) =ᵐ[M] G F.1 ∧
    ((xyGraphMap F).2.2 : PointedLab → ℂ) =ᵐ[Ms] Z F.1 :=
  ⟨MemLp.coeFn_toLp F.2.2.1,MemLp.coeFn_toLp F.2.2.2.1,MemLp.coeFn_toLp F.2.2.2.2⟩

theorem pull_recentre_memLp (F : xyD0) :
    MemLp (F.1 ∘ I) 2 Γ ∧ MemLp (tagGrad (F.1 ∘ I)) 2 Γ ∧
      MemLp (otherGrad (F.1 ∘ I)) 2 Γsharp := by
  rw [(pull_recentre_gradients F.2.1).1,(pull_recentre_gradients F.2.1).2]
  exact ⟨F.2.2.1.comp_measurePreserving measurePreserving_I,
    F.2.2.2.1.comp_measurePreserving measurePreserving_I,
    F.2.2.2.2.comp_measurePreserving measurePreserving_Is⟩

theorem push_unrecentre_memLp (F : LabD0) :
    MemLp (F.1 ∘ J) 2 M ∧ MemLp (G (F.1 ∘ J)) 2 M ∧ MemLp (Z (F.1 ∘ J)) 2 Ms := by
  rw [(push_unrecentre_gradients F.2.1).1,(push_unrecentre_gradients F.2.1).2]
  exact ⟨F.2.2.1.comp_measurePreserving measurePreserving_J,
    F.2.2.2.1.comp_measurePreserving measurePreserving_J,
    F.2.2.2.2.comp_measurePreserving measurePreserving_Js⟩

section FactorCores

/-- Each residual factor has finite value, translation and occurrence norms. -/
def residualD0 : Submodule ℝ (Conf → ℝ) where
  carrier := {g | g ∈ Csector ∧ MemLp g 2 palmLaw ∧
    MemLp (GinInst.kin.D g) 2 palmLaw ∧ MemLp (GinInst.kin.grad g) 2 GinInst.νs}
  zero_mem' := ⟨zero_mem_Csector,MemLp.zero,by simp [MemLp.zero],by simp [MemLp.zero]⟩
  add_mem' := by
    rintro g h ⟨hg,hvg,hdg,hzg⟩ ⟨hh,hvh,hdh,hzh⟩
    have hD : GinInst.kin.D (g+h) = GinInst.kin.D g + GinInst.kin.D h := by
      funext η
      exact gradient_add_of_differentiableAt ((guard_kin_Csector hg).1 η) ((guard_kin_Csector hh).1 η)
    have hZ : GinInst.kin.grad (g+h) = GinInst.kin.grad g + GinInst.kin.grad h := by
      funext p
      exact gradient_add_of_differentiableAt ((guard_kin_Csector hg).2 p) ((guard_kin_Csector hh).2 p)
    exact ⟨add_mem_Csector hg hh,hvg.add hvh,hD ▸ hdg.add hdh,hZ ▸ hzg.add hzh⟩
  smul_mem' := by
    rintro c g ⟨hg,hvg,hdg,hzg⟩
    have hD : GinInst.kin.D (c • g) = c • GinInst.kin.D g := by
      funext η
      exact gradient_smul_of_differentiableAt ((guard_kin_Csector hg).1 η) c
    have hZ : GinInst.kin.grad (c • g) = c • GinInst.kin.grad g := by
      funext p
      exact gradient_smul_of_differentiableAt ((guard_kin_Csector hg).2 p) c
    exact ⟨smul_mem_Csector c hg,hvg.const_smul c,hD ▸ hdg.const_smul c,hZ ▸ hzg.const_smul c⟩

/-- The factor filter is the existing raw relative-core filter. -/
theorem mem_residualD0_iff (g : Conf → ℝ) :
    g ∈ residualD0 ↔ Ginibre.Dyn.RelDense.RelativeD0 g := by
  constructor
  · rintro ⟨hg,hv,hd,hz⟩
    exact ⟨⟨hg,hv,hz⟩,hd⟩
  · rintro ⟨⟨hg,hv,hz⟩,hd⟩
    exact ⟨hg,hv,hd,hz⟩

private def residualValueCore : Submodule ℝ (Conf → ℝ) where
  carrier := {g | g ∈ Csector ∧ MemLp g 2 palmLaw}
  zero_mem' := ⟨zero_mem_Csector,MemLp.zero⟩
  add_mem' := fun ⟨hg,hm⟩ ⟨hg',hm'⟩ => ⟨add_mem_Csector hg hg',hm.add hm'⟩
  smul_mem' := fun c _ ⟨hg,hm⟩ => ⟨smul_mem_Csector c hg,hm.const_smul c⟩

private def tensorSpan (Q : Submodule ℝ (Conf → ℝ)) : Submodule ℝ (Lab → ℝ) :=
  Submodule.span ℝ {F | ∃ (φ : ℂ → ℝ) (g : Conf → ℝ),
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ g ∈ Q ∧ F = fun q => φ q.1 * g q.2}

def perFactorD0 : Submodule ℝ (Lab → ℝ) := tensorSpan residualD0

private theorem tensorSpan_le_LabTensor {Q : Submodule ℝ (Conf → ℝ)}
    (hQ : Q ≤ CsectorSubmodule) : tensorSpan Q ≤ LabTensor := by
  refine Submodule.span_le.mpr ?_
  rintro F ⟨φ,g,hφ,hc,hg,rfl⟩
  exact tensor_mem_LabTensor hφ hc (hQ hg)

private def residualCombination {ι : Type*} [Fintype ι] (g : ι → Conf → ℝ) :
    (ι → ℝ) →ₗ[ℝ] (Conf → ℝ) where
  toFun c := ∑ i, c i • g i
  map_add' c d := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c d := by simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

/-- If almost every tag section belongs to a linear class, a finite tensor
sum admits factors in that class. The finite-dimensional coefficient
subspace is closed, even when the class of residual functions is not. -/
private theorem tensorSpan_of_ae_sections {Q : Submodule ℝ (Conf → ℝ)}
    {F : Lab → ℝ} (hF : F ∈ LabTensor)
    (hsec : ∀ᵐ x ∂tagMeasure, (fun η => F (x,η)) ∈ Q) :
    F ∈ tensorSpan Q := by
  classical
  obtain ⟨c,T,hT,_,hFsum⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hF
  choose φ g hφ hφc _hg hrepr using fun i : ↥T => hT i.property
  let a (i : ↥T) (x : ℂ) : ℝ := c i.val * φ i x
  let v (x : ℂ) (i : ↥T) : ℝ := a i x
  let L := residualCombination g
  have hFsum' : (∑ i : ↥T, c i.val • i.val) = F :=
    (Finset.sum_coe_sort T (fun f => c f • f)).trans hFsum
  have hcoef (x : ℂ) : L (v x) = fun η => F (x,η) := by
    funext η
    change (∑ i : ↥T, v x i • g i) η = F (x,η)
    rw [← hFsum']
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,a]
    apply Finset.sum_congr rfl
    intro i _
    rw [show i.val (x,η) = φ i x * g i η from congrFun (hrepr i) (x,η)]
    ring
  let B : Submodule ℝ (↥T → ℝ) := Q.comap L
  have hc : Continuous v := continuous_pi fun i => (hφ i).continuous.const_mul _
  have hAE : ∀ᵐ x ∂(volume : Measure ℂ), v x ∈ B := by
    have htag : ∀ᵐ x ∂tagMeasure, v x ∈ B := hsec.mono fun x hx => by
      change L (v x) ∈ Q
      rwa [hcoef x]
    exact (Measure.ae_ennreal_smul_measure_iff
      (show ENNReal.ofReal (1 / Real.pi) ≠ 0 by positivity)).mp htag
  have hclosed : IsClosed (v ⁻¹' (B : Set (↥T → ℝ))) :=
    B.closed_of_finiteDimensional.preimage hc
  have hdense : Dense (v ⁻¹' (B : Set (↥T → ℝ))) := Measure.dense_of_ae hAE
  have hB (x : ℂ) : v x ∈ B :=
    (hclosed.closure_eq ▸ hdense x : x ∈ v ⁻¹' (B : Set (↥T → ℝ)))
  obtain ⟨W,hW⟩ := B.exists_isCompl
  let pr := B.projection W hW
  let u (i : ↥T) : ↥T → ℝ := Pi.single (M := fun _ => ℝ) i 1
  let g' (i : ↥T) := L (pr (u i))
  have hg' (i : ↥T) : g' i ∈ Q := B.projection_apply_mem hW (u i)
  have hdecomp (x : ℂ) : (∑ i, a i x • u i) = v x := by
    ext j
    simp [u,Pi.single_apply,v,mul_ite]
  have hdecomp' (x : ℂ) : (∑ i, a i x • g' i) = fun η => F (x,η) := by
    have h := congrArg (fun z => L (pr z)) (hdecomp x)
    simpa only [map_sum,map_smul,g',pr,B.projection_apply_of_mem_left hW (hB x),hcoef x] using h
  have he : F = ∑ i : ↥T, fun q : Lab => a i q.1 * g' i q.2 := by
    funext q
    have h := congrFun (hdecomp' q.1) q.2
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h.symm
  rw [he]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.subset_span ⟨a i,g' i,contDiff_const.mul (hφ i),
    (hφc i).mul_left,hg' i,rfl⟩

private theorem section_mem_Csector {F : Lab → ℝ} (hF : F ∈ LabTensor) (x : ℂ) :
    (fun η => F (x,η)) ∈ Csector := by
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨φ,g,_,_,hg,rfl⟩ := h
    exact smul_mem_Csector (φ x) hg
  | zero => exact zero_mem_Csector
  | add F H _ _ hF hH => exact add_mem_Csector hF hH
  | smul c F _ hF => exact smul_mem_Csector c hF

private theorem tagGrad_tensor {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (g : Conf → ℝ) (q : Lab) :
    tagGrad (fun p => φ p.1 * g p.2) q = g q.2 • gradient φ q.1 := by
  have h : HasFDerivAt φ (fderiv ℝ φ q.1) (q.1 + 0) := by
    simpa using (hφ.differentiable (by simp) q.1).hasFDerivAt
  have hc := (h.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).const_add q.1)).mul_const (g q.2)
  have hv : HasFDerivAt (fun a : ℂ => φ (q.1 + a) * g q.2)
      (g q.2 • fderiv ℝ φ q.1) 0 := by
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_id] using hc
  change (InnerProductSpace.toDual ℝ ℂ).symm
      (fderiv ℝ (fun a : ℂ => φ (q.1 + a) * g q.2) 0) = _
  rw [hv.fderiv, map_smul]
  rfl

private theorem D_tensor (φ : ℂ → ℝ) {g : Conf → ℝ} (hg : g ∈ Csector) (q : Lab) :
    D (fun p => φ p.1 * g p.2) q = φ q.1 • GinInst.kin.D g q.2 :=
  gradient_smul_of_differentiableAt ((guard_kin_Csector hg).1 q.2) (φ q.1)

private theorem Z_tensor (φ : ℂ → ℝ) {g : Conf → ℝ} (hg : g ∈ Csector) (q : PointedLab) :
    Z (fun p => φ p.1 * g p.2) q = φ q.1.1 • GinInst.kin.grad g (q.1.2,q.2) :=
  gradient_smul_of_differentiableAt ((guard_kin_Csector hg).2 (q.1.2,q.2)) (φ q.1.1)

private theorem memLp_section_prod {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {f : A × B → E} (hf : Measurable f) (h : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => f (x,y)) 2 ν := by
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  apply hi.prod_right_ae.mono
  intro x hx
  exact (memLp_two_iff_integrable_sq_norm
    (hf.comp (measurable_prodMk_left (x := x))).aestronglyMeasurable).mpr hx

private theorem tagGrad_sections_memLp {F : Lab → ℝ} (hF : F ∈ tensorSpan residualValueCore)
    (x : ℂ) : MemLp (fun η => tagGrad F (x,η)) 2 palmLaw := by
  have hle : tensorSpan residualValueCore ≤ LabTensor :=
    tensorSpan_le_LabTensor fun _ h => h.1
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨φ,g,hφ,_,hg,rfl⟩ := h
    simp_rw [tagGrad_tensor hφ g]
    exact (((ContinuousLinearMap.id ℝ ℝ).smulRight (gradient φ x)).comp_memLp' hg.2)
  | zero =>
    simp_rw [tagGrad_zero]
    exact (MemLp.zero : MemLp (0 : Conf → ℂ) 2 palmLaw)
  | add F H hF hH hf hh =>
    rw [tagGrad_add (hle hF) (hle hH)]
    exact hf.add hh
  | smul c F hF hf =>
    rw [tagGrad_smul c (hle hF)]
    exact hf.const_smul c

private theorem xyD0_le_perFactorD0 : xyD0 ≤ perFactorD0 := by
  rintro F ⟨hF,hv,hg,hz⟩
  let : SFinite GinInst.νs := sFinite_palm_pointed
  have hvSec := memLp_section_prod (measurable_of_mem_LabTensor hF) hv
  have hVal : F ∈ tensorSpan residualValueCore :=
    tensorSpan_of_ae_sections hF (hvSec.mono fun x hx => ⟨section_mem_Csector hF x,hx⟩)
  have hgSec := memLp_section_prod (measurable_G hF) hg
  let e : PointedLab ≃ᵐ ℂ × (Conf × ℂ) := MeasurableEquiv.prodAssoc
  have hzSec := memLp_section_prod ((measurable_Z hF).comp e.symm.measurable)
    (hz.comp_measurePreserving measurePreserving_pointed_unassoc)
  apply tensorSpan_of_ae_sections hF
  filter_upwards [hvSec,hgSec,hzSec] with x hx hgx hzx
  have htag := tagGrad_sections_memLp hVal x
  have hdiff : MemLp (fun η => tagGrad F (x,η) - G F (x,η)) 2 palmLaw := htag.sub hgx
  have hident : (fun η => tagGrad F (x,η) - G F (x,η)) = fun η => D F (x,η) := by
    funext η
    simp [G]
  rw [hident] at hdiff
  exact ⟨section_mem_Csector hF x,hx,hdiff,hzx⟩

private theorem memLp_scaled_product {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {φ : A → ℝ} {g : B → E} (hφ : MemLp φ 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : A × B => φ p.1 • g p.2) 2 (μ.prod ν) := by
  have ha := (memLp_two_iff_integrable_sq_norm hφ.aestronglyMeasurable).mp hφ
  have hb := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hm := (hφ.aestronglyMeasurable.comp_fst (ν := ν)).smul
    (hg.aestronglyMeasurable.comp_snd (μ := μ))
  exact (memLp_two_iff_integrable_sq_norm hm).mpr (by
    change Integrable (fun p : A × B => ‖φ p.1 • g p.2‖ ^ 2) (μ.prod ν)
    simpa only [norm_smul,mul_pow] using ha.mul_prod hb)

/-- Compact smooth tag factors and square-integrable residual derivative
factors produce an admissible raw coupled tensor. -/
theorem tensor_mem_xyD0 {φ : ℂ → ℝ} {g : Conf → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hg : g ∈ residualD0) :
    (fun q : Lab => φ q.1 * g q.2) ∈ xyD0 := by
  obtain ⟨hg,hv,hD,hZ⟩ := hg
  let : IsFiniteMeasureOnCompacts tagMeasure :=
    IsFiniteMeasureOnCompacts.smul volume ENNReal.ofReal_ne_top
  let : SFinite GinInst.νs := sFinite_palm_pointed
  have hφLp : MemLp φ 2 tagMeasure := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hgc : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
      (hφ.continuous_fderiv (by simp))
  have hgs : HasCompactSupport (gradient φ) := by
    apply hφc.mono'
    intro x hx
    apply support_fderiv_subset ℝ
    change fderiv ℝ φ x ≠ 0
    intro h
    exact hx (by simp [gradient,h])
  have htagLp : MemLp (gradient φ) 2 tagMeasure := hgc.memLp_of_hasCompactSupport hgs
  have hvLab : MemLp (fun q : Lab => φ q.1 * g q.2) 2 M :=
    memLp_scaled_product hφLp hv
  have hDLab : MemLp (fun q : Lab => φ q.1 • GinInst.kin.D g q.2) 2 M :=
    memLp_scaled_product hφLp hD
  have htagLab : MemLp (fun q : Lab => g q.2 • gradient φ q.1) 2 M :=
    (memLp_scaled_product hv htagLp).comp_measurePreserving Measure.measurePreserving_swap
  have hZLab : MemLp (fun q : PointedLab => φ q.1.1 • GinInst.kin.grad g (q.1.2,q.2)) 2 Ms :=
    (memLp_scaled_product hφLp hZ).comp_measurePreserving measurePreserving_pointed_assoc
  refine ⟨tensor_mem_LabTensor hφ hφc hg,hvLab,?_,?_⟩
  · change MemLp (fun q : Lab => tagGrad (fun p => φ p.1 * g p.2) q -
      D (fun p => φ p.1 * g p.2) q) 2 M
    simp_rw [tagGrad_tensor hφ g,D_tensor φ hg]
    exact htagLab.sub hDLab
  · change MemLp (fun q : PointedLab => Z (fun p => φ p.1 * g p.2) q) 2 Ms
    simp_rw [Z_tensor φ hg]
    exact hZLab

theorem perFactorD0_eq_xyD0 : perFactorD0 = xyD0 := by
  apply le_antisymm _ xyD0_le_perFactorD0
  apply Submodule.span_le.mpr
  rintro F ⟨φ,g,hφ,hφc,hg,rfl⟩
  exact tensor_mem_xyD0 hφ hφc hg

def perFactorGraph : Submodule ℝ (XH × XK) :=
  Submodule.map xyGraphMap (Submodule.comap xyD0.subtype perFactorD0)

theorem perFactorGraph_eq_xyGraph : perFactorGraph = xyGraph := by
  rw [perFactorGraph,perFactorD0_eq_xyD0]
  rw [show Submodule.comap xyD0.subtype xyD0 = ⊤ from by ext x; simp]
  exact LinearMap.range_eq_map _ |>.symm

theorem perFactorGraph_closure_eq :
    perFactorGraph.topologicalClosure = xyGraph.topologicalClosure :=
  congrArg Submodule.topologicalClosure perFactorGraph_eq_xyGraph

end FactorCores

end Ginibre.Dyn.CoupledCore
