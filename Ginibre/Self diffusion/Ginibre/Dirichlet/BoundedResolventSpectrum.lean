import Ginibre.Dirichlet.FormSemigroup
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Algebra.Module.LinearPMap

/-! # The bounded resolvent of a closed form

Real functions of the resolvent are constructed on the complex \(L^2\) space
and restricted to the real subspace. The square-root graph uses only bounded
functions of the resolvent.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology InnerProductSpace ComplexConjugate CompactlySupported ENNReal

namespace Ginibre.Dirichlet.BoundedResolventSpectrum

section RealForm

variable {V D : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]

/-- The variational solve at one is the adjoint for the form norm. -/
theorem solve_one_eq_adjoint (F : ClosedForm V D) :
    F.solve 1 zero_lt_one = F.incl.adjoint := by
  ext1 x
  symm
  apply F.solve_unique zero_lt_one
  intro v
  rw [one_mul, add_comm, ← F.graph_inner, ContinuousLinearMap.adjoint_inner_left]

theorem resolvent_one_eq_incl_adjoint (F : ClosedForm V D) :
    F.resolvent 1 zero_lt_one = F.incl.comp F.incl.adjoint := by
  rw [ClosedForm.resolvent, solve_one_eq_adjoint]

/-- The domain, energy, positivity and adjoint graph criterion for the form square root. -/
def HalfGraph (F : ClosedForm V D) (K : V →ₗ.[ℝ] V) : Prop :=
  (∃ hK : ∀ u : D, F.incl u ∈ K.domain,
    (K.domain : Set V) = Set.range F.incl ∧
    ∀ u v : D, F.energy u v = inner ℝ (K ⟨F.incl u, hK u⟩) (K ⟨F.incl v, hK v⟩)) ∧
  (∀ u : K.domain, 0 ≤ inner ℝ (u : V) (K u)) ∧
  ∀ f g : V, (∀ u : K.domain, inner ℝ f (K u) = inner ℝ g (u : V)) ↔
    ∃ u : K.domain, (u : V) = f ∧ K u = g

end RealForm

section Complexification

variable {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)

abbrev VR := Lp ℝ 2 m
abbrev VC := Lp ℂ 2 m

def embed : VR m →L[ℝ] VC m := Complex.ofRealCLM.compLpL 2 m
private def rePart : VC m →L[ℝ] VR m := Complex.reCLM.compLpL 2 m
private def imPart : VC m →L[ℝ] VR m := Complex.imCLM.compLpL 2 m

private theorem rePart_embed (f : VR m) : rePart m (embed m f) = f := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL (p := 2) (μ := m) (embed m f),
    Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := m) f] with x hx hy
  change rePart m (embed m f) x = _ at hx
  change embed m f x = _ at hy
  simp [hx, hy]

private theorem imPart_embed (f : VR m) : imPart m (embed m f) = 0 := by
  apply Lp.ext
  filter_upwards [Complex.imCLM.coeFn_compLpL (p := 2) (μ := m) (embed m f),
    Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := m) f, Lp.coeFn_zero ℝ 2 m] with x hx hy hz
  change imPart m (embed m f) x = _ at hx
  change embed m f x = _ at hy
  rw [hx, hy, hz]
  rfl

private theorem rePart_smul (c : ℂ) (z : VC m) :
    rePart m (c • z) = c.re • rePart m z - c.im • imPart m z := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL (p := 2) (μ := m) (c • z), Lp.coeFn_smul c z,
    Complex.reCLM.coeFn_compLpL (p := 2) (μ := m) z, Complex.imCLM.coeFn_compLpL (p := 2) (μ := m) z,
    Lp.coeFn_sub (c.re • rePart m z) (c.im • imPart m z),
    Lp.coeFn_smul c.re (rePart m z), Lp.coeFn_smul c.im (imPart m z)] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  change rePart m (c • z) x = _ at h₁
  change rePart m z x = _ at h₃
  change imPart m z x = _ at h₄
  rw [h₁, h₂, h₅]
  change Complex.reCLM (c * z x) = _ - _
  rw [h₆, h₇]
  simp only [Pi.smul_apply]
  rw [h₃, h₄]
  simp [Complex.mul_re, smul_eq_mul]

private theorem imPart_smul (c : ℂ) (z : VC m) :
    imPart m (c • z) = c.im • rePart m z + c.re • imPart m z := by
  apply Lp.ext
  filter_upwards [Complex.imCLM.coeFn_compLpL (p := 2) (μ := m) (c • z), Lp.coeFn_smul c z,
    Complex.reCLM.coeFn_compLpL (p := 2) (μ := m) z, Complex.imCLM.coeFn_compLpL (p := 2) (μ := m) z,
    Lp.coeFn_add (c.im • rePart m z) (c.re • imPart m z),
    Lp.coeFn_smul c.im (rePart m z), Lp.coeFn_smul c.re (imPart m z)] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  change imPart m (c • z) x = _ at h₁
  change rePart m z x = _ at h₃
  change imPart m z x = _ at h₄
  rw [h₁, h₂, h₅]
  change Complex.imCLM (c * z x) = _ + _
  rw [h₆, h₇]
  simp only [Pi.smul_apply]
  rw [h₃, h₄]
  simp [Complex.mul_im, smul_eq_mul, add_comm]

private theorem embed_parts (z : VC m) :
    embed m (rePart m z) + Complex.I • embed m (imPart m z) = z := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (embed m (rePart m z)) (Complex.I • embed m (imPart m z)),
    Lp.coeFn_smul Complex.I (embed m (imPart m z)), Complex.reCLM.coeFn_compLpL (p := 2) (μ := m) z,
    Complex.imCLM.coeFn_compLpL (p := 2) (μ := m) z, Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := m) (rePart m z),
    Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := m) (imPart m z)] with x h₁ h₂ h₃ h₄ h₅ h₆
  change rePart m z x = _ at h₃
  change imPart m z x = _ at h₄
  change embed m (rePart m z) x = _ at h₅
  change embed m (imPart m z) x = _ at h₆
  rw [h₁]
  change embed m (rePart m z) x + _ = z x
  rw [h₂, h₅]
  simp only [Pi.smul_apply]
  rw [h₆, h₃, h₄]
  apply Complex.ext <;> simp [smul_eq_mul, Complex.mul_re, Complex.mul_im]

private theorem embed_inner (x y : VR m) :
    inner ℂ (embed m x) (embed m y) = (inner ℝ x y : ℂ) := by
  rw [L2.inner_def, L2.inner_def]
  change _ = Complex.ofRealCLM (∫ a, inner ℝ (x a) (y a) ∂m)
  rw [← Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner x y)]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := m) x,
    Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := m) y] with a hx hy
  change embed m x a = _ at hx
  change embed m y a = _ at hy
  rw [hx, hy]
  simp [RCLike.inner_apply, Complex.ofReal_mul]

private def complexifyReal (T : VR m →L[ℝ] VR m) : VC m →L[ℝ] VC m :=
  (embed m).comp (T.comp (rePart m)) + (Complex.I • ((embed m).comp (T.comp (imPart m))))

private theorem complexifyReal_apply (T : VR m →L[ℝ] VR m) (z : VC m) :
    complexifyReal m T z =
      embed m (T (rePart m z)) + Complex.I • embed m (T (imPart m z)) := rfl

/-- Extend a real \(L^2\) operator by applying it to both components. -/
def complexify (T : VR m →L[ℝ] VR m) : VC m →L[ℂ] VC m where
  toFun := complexifyReal m T
  map_add' := map_add _
  map_smul' c z := by
    simp only [RingHom.id_apply, complexifyReal_apply, rePart_smul, imPart_smul, map_add,
      map_sub, map_smul, smul_add]
    let x := embed m (T (rePart m z))
    let y := embed m (T (imPart m z))
    change (c.re : ℂ) • x - (c.im : ℂ) • y +
      (Complex.I • (c.im : ℂ) • x + Complex.I • (c.re : ℂ) • y) =
      c • x + c • Complex.I • y
    have hx : (c.re : ℂ) + Complex.I * (c.im : ℂ) = c := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    have hy : -(c.im : ℂ) + Complex.I * (c.re : ℂ) = c * Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    simp only [smul_smul, sub_eq_add_neg, ← neg_smul]
    calc
      _ = ((c.re : ℂ) • x + (Complex.I * (c.im : ℂ)) • x) +
        ((-(c.im : ℂ)) • y + (Complex.I * (c.re : ℂ)) • y) := by abel
      _ = _ := by rw [← add_smul, ← add_smul, hx, hy]
  cont := (complexifyReal m T).continuous

@[simp] theorem complexify_embed (T : VR m →L[ℝ] VR m) (x : VR m) :
    complexify m T (embed m x) = embed m (T x) := by
  change complexifyReal m T (embed m x) = _
  simp [complexifyReal_apply, rePart_embed, imPart_embed]

private theorem inner_parts (z w : VC m) :
    inner ℂ z w =
      (inner ℝ (rePart m z) (rePart m w) + inner ℝ (imPart m z) (imPart m w) : ℝ) +
        Complex.I * (inner ℝ (rePart m z) (imPart m w) -
          inner ℝ (imPart m z) (rePart m w) : ℝ) := by
  conv_lhs =>
    rw [← embed_parts m z, ← embed_parts m w]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, embed_inner,
    Complex.conj_I, Complex.ofReal_add, Complex.ofReal_sub]
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

private theorem parts_complexify (T : VR m →L[ℝ] VR m) (z : VC m) :
    rePart m (complexify m T z) = T (rePart m z) ∧
      imPart m (complexify m T z) = T (imPart m z) := by
  change rePart m (complexifyReal m T z) = _ ∧ imPart m (complexifyReal m T z) = _
  simp [complexifyReal_apply, rePart_smul, imPart_smul, rePart_embed, imPart_embed]

theorem complexify_isPositive (T : VR m →L[ℝ] VR m) (hT : T.IsPositive) :
    (complexify m T).IsPositive := by
  constructor
  · intro z w
    change inner ℂ (complexify m T z) w = inner ℂ z (complexify m T w)
    rw [inner_parts, inner_parts, (parts_complexify m T z).1, (parts_complexify m T z).2,
      (parts_complexify m T w).1, (parts_complexify m T w).2]
    simp only [hT.inner_left_eq_inner_right]
  · intro z
    change 0 ≤ (inner ℂ (complexify m T z) z).re
    rw [inner_parts, (parts_complexify m T z).1, (parts_complexify m T z).2]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact add_nonneg (hT.inner_nonneg_left _) (hT.inner_nonneg_left _)

theorem norm_complexify_le (T : VR m →L[ℝ] VR m) (hT : ‖T‖ ≤ 1) :
    ‖complexify m T‖ ≤ 1 := by
  apply (complexify m T).opNorm_le_bound zero_le_one
  intro z
  have hn (v : VC m) : ‖v‖ ^ 2 = ‖rePart m v‖ ^ 2 + ‖imPart m v‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_parts]
    change (↑(_ + _ : ℝ) + Complex.I * ↑(_ - _ : ℝ) : ℂ).re = _
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, real_inner_self_eq_norm_sq]
  have ha (x : VR m) : ‖T x‖ ≤ ‖x‖ := by
    simpa using (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg x))
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hn, hn z,
    (parts_complexify m T z).1, (parts_complexify m T z).2]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (ha _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (ha _) 2)

end Complexification

section Calculus

variable {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)

abbrev UnitInterval := Set.Icc (0 : ℝ) 1

local instance : ContinuousFunctionalCalculus ℝ (VC m →L[ℂ] VC m) IsSelfAdjoint :=
  by exact IsSelfAdjoint.instContinuousFunctionalCalculus (A := VC m →L[ℂ] VC m)

theorem complexSpectrum_subset (T : VR m →L[ℝ] VR m) (hT : T.IsPositive)
    (hn : ‖T‖ ≤ 1) : spectrum ℝ (complexify m T) ⊆ Icc 0 1 := by
  have hp := complexify_isPositive m T hT
  have hu := norm_complexify_le m T hn
  have hone : complexify m T ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr hp)).mp hu
  rw [← map_one (algebraMap ℝ (VC m →L[ℂ] VC m))] at hone
  exact fun x hx => ⟨SpectrumRestricts.nnreal_iff.mp hp.spectrumRestricts x hx,
    (le_algebraMap_iff_spectrum_le hp.isSelfAdjoint).mp hone x hx⟩

/-- Continuous real functions on the unit interval evaluated on the complexified operator. -/
def complexCfc (T : VR m →L[ℝ] VR m) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) :
    C(UnitInterval, ℝ) →⋆ₐ[ℝ] (VC m →L[ℂ] VC m) :=
  cfcHomSuperset (complexify_isPositive m T hT).isSelfAdjoint
    (complexSpectrum_subset m T hT hn)

private theorem continuous_complexCfc (T : VR m →L[ℝ] VR m) (hT : T.IsPositive)
    (hn : ‖T‖ ≤ 1) : Continuous (complexCfc m T hT hn) :=
  cfcHomSuperset_continuous (complexify_isPositive m T hT).isSelfAdjoint
    (complexSpectrum_subset m T hT hn)

variable (T : VR m →L[ℝ] VR m) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)

private theorem complexCfc_real (f : C(UnitInterval, ℝ)) (u : VR m) :
    imPart m (complexCfc m T hT hn f (embed m u)) = 0 := by
  induction f using ContinuousMap.induction_on_of_compact generalizing u with
  | const c =>
    have h : ContinuousMap.const UnitInterval c = algebraMap ℝ C(UnitInterval, ℝ) c := rfl
    rw [h, AlgHomClass.commutes]
    simp [Algebra.algebraMap_eq_smul_one, imPart_embed]
  | id =>
    rw [complexCfc, cfcHomSuperset_id, complexify_embed, imPart_embed]
  | star_id =>
    have h : star (ContinuousMap.restrict UnitInterval (ContinuousMap.id ℝ)) =
        ContinuousMap.restrict UnitInterval (ContinuousMap.id ℝ) := by ext x; rfl
    rw [h, complexCfc, cfcHomSuperset_id, complexify_embed, imPart_embed]
  | add f g hf hg => simp [hf, hg]
  | mul f g hf hg =>
    rw [map_mul, mul_apply_eq_comp]
    have h := embed_parts m (complexCfc m T hT hn g (embed m u))
    rw [hg, map_zero, smul_zero, add_zero] at h
    rw [← h]
    exact hf _
  | frequently f hf =>
    exact (isClosed_singleton : IsClosed ({0} : Set (VR m))).mem_of_frequently_of_tendsto
      (hf.mono fun g hg => hg u)
      (((imPart m).continuous.comp ((continuous_complexCfc m T hT hn).clm_apply (continuous_const (y := embed m u)))).tendsto f)

/-- The restriction of the continuous calculus to real \(L^2\). -/
def realCfc (f : C(UnitInterval, ℝ)) : VR m →L[ℝ] VR m :=
  (rePart m).comp ((complexCfc m T hT hn f).restrictScalars ℝ |>.comp (embed m))

theorem embed_realCfc (f : C(UnitInterval, ℝ)) (u : VR m) :
    embed m (realCfc m T hT hn f u) = complexCfc m T hT hn f (embed m u) := by
  simpa [realCfc, complexCfc_real m T hT hn f u] using
    embed_parts m (complexCfc m T hT hn f (embed m u))

theorem realCfc_symm (f : C(UnitInterval, ℝ)) :
    (realCfc m T hT hn f).IsSymmetric := by
  intro x y
  change inner ℝ (realCfc m T hT hn f x) y = inner ℝ x (realCfc m T hT hn f y)
  apply Complex.ofReal_injective
  simp only [← embed_inner, embed_realCfc]
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  change star (complexCfc m T hT hn f) = complexCfc m T hT hn f
  rw [← map_star]
  congr 1

theorem realCfc_one : realCfc m T hT hn 1 = 1 := by
  ext1 x
  simp [realCfc, rePart_embed]

theorem realCfc_X :
    realCfc m T hT hn (ContinuousMap.restrict UnitInterval (ContinuousMap.id ℝ)) = T := by
  ext1 x
  change rePart m (complexCfc m T hT hn _ (embed m x)) = _
  rw [complexCfc, cfcHomSuperset_id, complexify_embed, rePart_embed]

theorem realCfc_add (f g : C(UnitInterval, ℝ)) :
    realCfc m T hT hn (f + g) = realCfc m T hT hn f + realCfc m T hT hn g := by
  ext1 x
  simp [realCfc]

theorem realCfc_sub (f g : C(UnitInterval, ℝ)) :
    realCfc m T hT hn (f - g) = realCfc m T hT hn f - realCfc m T hT hn g := by
  ext1 x
  simp [realCfc]

theorem realCfc_mul (f g : C(UnitInterval, ℝ)) :
    realCfc m T hT hn (f * g) = realCfc m T hT hn f * realCfc m T hT hn g := by
  ext1 x
  apply (Function.LeftInverse.injective (rePart_embed m))
  simp only [embed_realCfc, map_mul, mul_apply_eq_comp]

theorem realCfc_smul (c : ℝ) (f : C(UnitInterval, ℝ)) :
    realCfc m T hT hn (c • f) = c • realCfc m T hT hn f := by
  ext1 x
  change rePart m (complexCfc m T hT hn (c • f) (embed m x)) =
    c • rePart m (complexCfc m T hT hn f (embed m x))
  rw [Algebra.smul_def c f, map_mul, AlgHomClass.commutes,
    ← Algebra.smul_def, smul_apply, map_smul]

theorem realCfc_nonneg (f : C(UnitInterval, ℝ)) (hf : ∀ r, 0 ≤ f r) (x : VR m) :
    0 ≤ inner ℝ x (realCfc m T hT hn f x) := by
  let g : C(UnitInterval, ℝ) := ⟨fun r => Real.sqrt (f r), Real.continuous_sqrt.comp f.continuous⟩
  have hfg : g * g = f := by
    ext r
    exact Real.mul_self_sqrt (hf r)
  rw [← hfg, realCfc_mul, mul_apply_eq_comp]
  exact (realCfc_symm m T hT hn g x (realCfc m T hT hn g x)) ▸ real_inner_self_nonneg

end Calculus

section FormRoots

variable {Ω D : Type*} [MeasurableSpace Ω] {m : Measure Ω}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  (F : ClosedForm (VR m) D)

def resolventOne : VR m →L[ℝ] VR m := F.resolvent 1 zero_lt_one

theorem resolventOne_positive : (resolventOne F).IsPositive := by
  rw [resolventOne, resolvent_one_eq_incl_adjoint]
  exact ContinuousLinearMap.isPositive_self_comp_adjoint F.incl

theorem norm_resolventOne_le : ‖resolventOne F‖ ≤ 1 :=
  (resolventOne F).opNorm_le_bound zero_le_one fun x => by
    simpa [resolventOne] using F.resolvent_bound 1 zero_lt_one x

/-- Continuous functions of the time-one resolvent of the given form. -/
abbrev formCfc (f : C(UnitInterval, ℝ)) : VR m →L[ℝ] VR m :=
  realCfc m (resolventOne F) (resolventOne_positive F) (norm_resolventOne_le F) f

def coord : C(UnitInterval, ℝ) := ContinuousMap.restrict UnitInterval (ContinuousMap.id ℝ)
private def sqrtCoord : C(UnitInterval, ℝ) :=
  ⟨fun r => Real.sqrt (r : ℝ), Real.continuous_sqrt.comp continuous_subtype_val⟩
private def sqrtComplement : C(UnitInterval, ℝ) :=
  ⟨fun r => Real.sqrt (1 - (r : ℝ)), Real.continuous_sqrt.comp
    (continuous_const.sub continuous_subtype_val)⟩


theorem formCfc_one : formCfc F 1 = 1 := realCfc_one m _ _ _
theorem formCfc_coord : formCfc F coord = resolventOne F := realCfc_X m _ _ _
theorem formCfc_add (f g : C(UnitInterval, ℝ)) :
    formCfc F (f + g) = formCfc F f + formCfc F g := realCfc_add m _ _ _ f g
theorem formCfc_sub (f g : C(UnitInterval, ℝ)) :
    formCfc F (f - g) = formCfc F f - formCfc F g := realCfc_sub m _ _ _ f g
theorem formCfc_mul (f g : C(UnitInterval, ℝ)) :
    formCfc F (f * g) = formCfc F f * formCfc F g := realCfc_mul m _ _ _ f g
theorem formCfc_smul (c : ℝ) (f : C(UnitInterval, ℝ)) :
    formCfc F (c • f) = c • formCfc F f := realCfc_smul m _ _ _ c f

def root : VR m →L[ℝ] VR m := formCfc F sqrtCoord

def complementRoot : VR m →L[ℝ] VR m := formCfc F sqrtComplement

private theorem root_symm (x y : VR m) : inner ℝ (root F x) y = inner ℝ x (root F y) :=
  realCfc_symm m _ _ _ sqrtCoord x y
private theorem complement_symm (x y : VR m) :
    inner ℝ (complementRoot F x) y = inner ℝ x (complementRoot F y) :=
  realCfc_symm m _ _ _ sqrtComplement x y

theorem root_sq : root F * root F = resolventOne F := by
  rw [root, ← formCfc_mul]
  have h : sqrtCoord * sqrtCoord = coord := by
    ext r
    exact Real.mul_self_sqrt r.2.1
  rw [h]
  exact formCfc_coord F

theorem complementRoot_sq : complementRoot F * complementRoot F = 1 - resolventOne F := by
  rw [complementRoot, ← formCfc_mul]
  have h : sqrtComplement * sqrtComplement = 1 - coord := by
    ext r
    exact Real.mul_self_sqrt (sub_nonneg.mpr r.2.2)
  rw [h, formCfc_sub, formCfc_one, formCfc_coord]

theorem root_commute : Commute (root F) (complementRoot F) := by
  change root F * complementRoot F = complementRoot F * root F
  rw [root, complementRoot, ← formCfc_mul, ← formCfc_mul, mul_comm]

private theorem root_mul_nonneg (x : VR m) :
    0 ≤ inner ℝ x (root F (complementRoot F x)) := by
  change 0 ≤ inner ℝ x ((root F * complementRoot F) x)
  rw [root, complementRoot, ← formCfc_mul]
  apply realCfc_nonneg
  exact fun r => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem adjoint_dense : DenseRange F.incl.adjoint := by
  have hi : F.incl.ker = ⊥ := LinearMap.ker_eq_bot.mpr F.injective
  have h := F.incl.adjoint.orthogonal_range
  rw [ContinuousLinearMap.adjoint_adjoint, hi] at h
  have ht := congrArg (fun S : Submodule ℝ D => Sᗮ) h
  rw [Submodule.orthogonal_orthogonal_eq_closure, Submodule.bot_orthogonal_eq_top] at ht
  rw [DenseRange, dense_iff_closure_eq]
  exact congrArg SetLike.coe ht

private theorem root_dense : DenseRange (root F) := by
  apply (F.resolvent_denseRange zero_lt_one).mono
  rintro _ ⟨x, rfl⟩
  refine ⟨root F x, ?_⟩
  change (root F * root F) x = resolventOne F x
  rw [root_sq]

private theorem norm_root (x : VR m) : ‖root F x‖ = ‖F.incl.adjoint x‖ := by
  have h : ‖root F x‖ ^ 2 = ‖F.incl.adjoint x‖ ^ 2 := calc
    _ = inner ℝ (root F x) (root F x) := (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ x (root F (root F x)) := root_symm F _ _
    _ = inner ℝ x (resolventOne F x) := by
      change inner ℝ x ((root F * root F) x) = _
      rw [root_sq]
    _ = _ := by
      rw [resolventOne, resolvent_one_eq_incl_adjoint]
      change inner ℝ x (F.incl (F.incl.adjoint x)) = _
      rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (root F x), norm_nonneg (F.incl.adjoint x)]

/-- Isometric transfer of the form domain to the value space. -/
def transfer : D →ₗᵢ[ℝ] VR m :=
  (root F).toLinearMap.extendOfIsometry (e := F.incl.adjoint.toLinearMap)
    (adjoint_dense F) (norm_root F)

theorem transfer_adjoint (x : VR m) : transfer F (F.incl.adjoint x) = root F x :=
  LinearMap.extendOfIsometry_eq _ (adjoint_dense F) (norm_root F) x

theorem transfer_surjective : Function.Surjective (transfer F) := by
  have hd : DenseRange (transfer F) := (root_dense F).mono (by
    rintro _ ⟨x, rfl⟩
    exact ⟨F.incl.adjoint x, transfer_adjoint F x⟩)
  have hc := (transfer F).isometry.isClosedEmbedding.isClosed_range
  rw [← Set.range_eq_univ, ← hc.closure_eq]
  exact hd.closure_range

theorem incl_eq_root_transfer (u : D) : F.incl u = root F (transfer F u) := by
  refine (adjoint_dense F).induction_on u
    (isClosed_eq F.incl.continuous ((root F).continuous.comp (transfer F).continuous)) ?_
  intro x
  rw [transfer_adjoint]
  change (F.incl.comp F.incl.adjoint) x = (root F * root F) x
  rw [root_sq, resolventOne, resolvent_one_eq_incl_adjoint]

private theorem roots_partition (x : VR m) :
    root F (root F x) + complementRoot F (complementRoot F x) = x := by
  change ((root F * root F) + (complementRoot F * complementRoot F)) x = x
  rw [root_sq, complementRoot_sq, add_comm (resolventOne F), sub_add_cancel]
  rfl

private theorem root_injective : Function.Injective (root F) := by
  intro x y h
  apply F.resolvent_injective zero_lt_one
  change resolventOne F x = resolventOne F y
  rw [← root_sq]
  exact congrArg (root F) h

private def inclEquiv : D ≃ₗ[ℝ] F.domain :=
  LinearEquiv.ofInjective F.incl.toLinearMap F.injective

/-- The nonnegative square-root operator with the exact closed-form domain. -/
def halfOperator : VR m →ₗ.[ℝ] VR m where
  domain := F.domain
  toFun := (complementRoot F).toLinearMap.comp
    ((transfer F).toLinearMap.comp (inclEquiv F).symm.toLinearMap)

theorem halfOperator_apply (u : D) :
    halfOperator F (inclEquiv F u) = complementRoot F (transfer F u) := by
  change complementRoot F (transfer F ((inclEquiv F).symm (inclEquiv F u))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem mem_halfOperator_graph_iff (x y : VR m) :
    (x,y) ∈ (halfOperator F).graph ↔ complementRoot F x = root F y := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨z, rfl, rfl⟩
    obtain ⟨u,rfl⟩ := (inclEquiv F).surjective z
    change complementRoot F (F.incl u) = root F (halfOperator F (inclEquiv F u))
    rw [halfOperator_apply, incl_eq_root_transfer F u]
    exact DFunLike.congr_fun (root_commute F).eq.symm _
  · intro h
    obtain ⟨u, hu⟩ := transfer_surjective F (root F x + complementRoot F y)
    refine ⟨inclEquiv F u, ?_, ?_⟩
    · change F.incl u = x
      rw [incl_eq_root_transfer, hu, map_add,
        show root F (complementRoot F y) = complementRoot F (root F y) from
          DFunLike.congr_fun (root_commute F).eq y, ← h, roots_partition]
    · rw [halfOperator_apply, hu, map_add,
        show complementRoot F (root F x) = root F (complementRoot F x) from
          DFunLike.congr_fun (root_commute F).eq.symm x, h, roots_partition]

theorem halfOperator_closed : (halfOperator F).IsClosed := by
  change IsClosed ((halfOperator F).graph : Set (VR m × VR m))
  have h : ((halfOperator F).graph : Set (VR m × VR m)) =
      {p | complementRoot F p.1 = root F p.2} := by
    ext p
    exact mem_halfOperator_graph_iff F p.1 p.2
  rw [h]
  exact isClosed_eq ((complementRoot F).continuous.comp continuous_fst)
    ((root F).continuous.comp continuous_snd)

theorem halfGraph : HalfGraph F (halfOperator F) := by
  refine ⟨⟨fun u => (inclEquiv F u).2, rfl, ?_⟩, ?_, ?_⟩
  · intro u v
    change F.energy u v =
      inner ℝ (halfOperator F (inclEquiv F u)) (halfOperator F (inclEquiv F v))
    rw [halfOperator_apply, halfOperator_apply, complement_symm]
    change F.energy u v =
      inner ℝ (transfer F u) ((complementRoot F * complementRoot F) (transfer F v))
    rw [complementRoot_sq, sub_apply, one_apply_eq_self,
      inner_sub_right, (transfer F).inner_map_map, ← root_sq]
    change _ = _ - inner ℝ (transfer F u) (root F (root F (transfer F v)))
    rw [← root_symm, ← incl_eq_root_transfer, ← incl_eq_root_transfer, F.graph_inner]
    ring
  · intro z
    obtain ⟨u,rfl⟩ := (inclEquiv F).surjective z
    change 0 ≤ inner ℝ (F.incl u) (halfOperator F (inclEquiv F u))
    rw [halfOperator_apply, incl_eq_root_transfer, root_symm]
    exact root_mul_nonneg F _
  · intro f g
    rw [← (LinearPMap.mem_graph_iff (f := halfOperator F) (x := (f,g))),
      mem_halfOperator_graph_iff]
    have hp (u : D) :
        inner ℝ f (halfOperator F (inclEquiv F u)) =
          inner ℝ g ((inclEquiv F u : F.domain) : VR m) ↔
        inner ℝ (complementRoot F f) (transfer F u) =
          inner ℝ (root F g) (transfer F u) := by
      change _ = inner ℝ g (F.incl u) ↔ _
      rw [halfOperator_apply, incl_eq_root_transfer, complement_symm, root_symm]
    constructor
    · intro hf
      apply ext_inner_right ℝ
      intro x
      obtain ⟨u, rfl⟩ := transfer_surjective F x
      exact (hp u).mp (hf (inclEquiv F u))
    · intro hf u
      obtain ⟨v, rfl⟩ := (inclEquiv F).surjective u
      exact (hp v).mpr (by rw [hf])

end FormRoots

section ScalarMeasure

variable {Ω D : Type*} [MeasurableSpace Ω] {m : Measure Ω}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  (F : ClosedForm (VR m) D)

private def vectorFunctional (x : VR m) : (UnitInterval →C_c ℝ) →ₚ[ℝ] ℝ where
  toFun f := inner ℝ x (formCfc F f.toContinuousMap x)
  map_add' f g := by
    change inner ℝ x (formCfc F (f.toContinuousMap + g.toContinuousMap) x) = _
    rw [formCfc_add, add_apply, inner_add_right]
  map_smul' c f := by
    change inner ℝ x (formCfc F (c • f.toContinuousMap) x) = _
    rw [formCfc_smul, smul_apply, real_inner_smul_right]
    rfl
  monotone' f g h := by
    change inner ℝ x (formCfc F f.toContinuousMap x) ≤
      inner ℝ x (formCfc F g.toContinuousMap x)
    rw [← sub_nonneg, ← inner_sub_right, ← sub_apply, ← formCfc_sub]
    apply realCfc_nonneg
    exact fun r => sub_nonneg.mpr (h r)

/-- Compact scalar spectral measure of a vector, with spectral coordinate in \([0,1]\). -/
def scalarMeasure (x : VR m) : Measure UnitInterval := RealRMK.rieszMeasure (vectorFunctional F x)

instance scalarMeasure_finite (x : VR m) : IsFiniteMeasure (scalarMeasure F x) := by
  unfold scalarMeasure
  infer_instance

theorem integral_scalarMeasure (x : VR m) (f : C(UnitInterval, ℝ)) :
    ∫ r, f r ∂scalarMeasure F x = inner ℝ x (formCfc F f x) := by
  let g : UnitInterval →C_c ℝ := ⟨f, HasCompactSupport.of_compactSpace f⟩
  exact RealRMK.integral_rieszMeasure (vectorFunctional F x) g

theorem scalarMeasure_mass (x : VR m) :
    scalarMeasure F x Set.univ = ENNReal.ofReal (‖x‖ ^ 2) := by
  have h := integral_scalarMeasure F x (1 : C(UnitInterval, ℝ))
  rw [formCfc_one, one_apply_eq_self, real_inner_self_eq_norm_sq] at h
  change (∫ _ : UnitInterval, (1 : ℝ) ∂scalarMeasure F x) = _ at h
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at h
  rw [← h, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem formCfc_symm_apply (f : C(UnitInterval, ℝ)) (x y : VR m) :
    inner ℝ (formCfc F f x) y = inner ℝ x (formCfc F f y) :=
  realCfc_symm m _ _ _ f x y

theorem norm_sq_formCfc (x : VR m) (f : C(UnitInterval, ℝ)) :
    ‖formCfc F f x‖ ^ 2 = ∫ r, (f r)^2 ∂scalarMeasure F x := by
  rw [← real_inner_self_eq_norm_sq, formCfc_symm_apply]
  have h := integral_scalarMeasure F x (f * f)
  rw [formCfc_mul, mul_apply_eq_comp] at h
  simpa only [pow_two, ContinuousMap.mul_apply] using h.symm

theorem norm_formCfc_le (x : VR m) (f : C(UnitInterval, ℝ)) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ r, ‖f r‖ ≤ c) : ‖formCfc F f x‖ ≤ c * ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)), norm_sq_formCfc]
  calc
    _ ≤ ∫ r : UnitInterval, c ^ 2 ∂scalarMeasure F x := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall fun r => sq_nonneg (f r)
      · exact integrable_const _
      · exact Eventually.of_forall fun r => by
          simpa [Real.norm_eq_abs] using (sq_le_sq₀ (norm_nonneg _) hc).mpr (hf r)
    _ = _ := by
      rw [integral_const, smul_eq_mul, measureReal_def, scalarMeasure_mass, ENNReal.toReal_ofReal
        (sq_nonneg _)]
      ring

private theorem tendsto_formCfc_zero (x : VR m) (fs : ℕ → C(UnitInterval, ℝ))
    (B : ℝ) (hB : ∀ n r, |fs n r| ≤ B)
    (h : ∀ᵐ r ∂scalarMeasure F x, Tendsto (fun n => fs n r) atTop (𝓝 0)) :
    Tendsto (fun n => formCfc F (fs n) x) atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨0, by simp⟩)
  have hi := tendsto_integral_of_dominated_convergence (μ := scalarMeasure F x)
    (F := fun n r => fs n r ^ 2) (f := fun _ => 0) (fun _ => B^2)
    (fun n => ((fs n).continuous.pow 2).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (fs n r)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB n r) 2)
    (h.mono fun r hr => by simpa using hr.pow 2)
  simp only [integral_zero, ← norm_sq_formCfc] at hi
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hi

private theorem tendsto_formCfc_of_ae (x : VR m) (fs : ℕ → C(UnitInterval, ℝ))
    (f : C(UnitInterval, ℝ)) (B : ℝ) (hB : ∀ n r, |fs n r - f r| ≤ B)
    (h : ∀ᵐ r ∂scalarMeasure F x, Tendsto (fun n => fs n r) atTop (𝓝 (f r))) :
    Tendsto (fun n => formCfc F (fs n) x) atTop (𝓝 (formCfc F f x)) := by
  have hh := tendsto_formCfc_zero F x (fun n => fs n - f) B hB
    (h.mono fun r hr => by simpa using hr.sub (tendsto_const_nhds (x := f r)))
  simp only [formCfc_sub, sub_apply] at hh
  simpa using hh.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => formCfc F f x) atTop _)

private theorem tendsto_cfc_peak_range (p : C(UnitInterval, ℝ))
    (hp : ∀ r, 0 ≤ p r ∧ p r ≤ 1)
    (x : VR m) (hx : x ∈ closure (Set.range (formCfc F (1-p)))) :
    Tendsto (fun n : ℕ => formCfc F (p^n) x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨y,rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hx (ε/2) (by positivity)
  have hlim := tendsto_formCfc_zero F y (fun n => p^n * (1-p)) 1
    (fun n r => by
      change |p r ^ n * (1 - p r)| ≤ 1
      have hq := hp r
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg hq.1 _) (sub_nonneg.mpr hq.2))]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hq.1 hq.2) (sub_nonneg.mpr hq.2)).trans
        (by simpa using sub_le_self (1 : ℝ) hq.1))
    (Eventually.of_forall fun r => by
      change Tendsto (fun n : ℕ => p r ^ n * (1-p r)) atTop (𝓝 0)
      by_cases hr : p r = 1
      · simp [hr]
      · simpa using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (hp r).1 (lt_of_le_of_ne (hp r).2 hr)).mul_const
            (1-p r))
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hlim (ε/2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hc := norm_formCfc_le F (x - formCfc F (1-p) y) (p^n) zero_le_one (fun r => by
    change |p r ^ n| ≤ 1
    rw [abs_of_nonneg (pow_nonneg (hp r).1 _)]
    exact pow_le_one₀ (hp r).1 (hp r).2)
  have hb := hN n hn
  rw [dist_zero_right, formCfc_mul, mul_apply_eq_comp] at hb
  rw [dist_eq_norm] at hy
  rw [dist_zero_right]
  calc
    _ ≤ ‖formCfc F (p^n) (x-formCfc F (1-p) y)‖ +
        ‖formCfc F (p^n) (formCfc F (1-p) y)‖ := by
      simpa only [← map_add, sub_add_cancel] using
        norm_add_le (formCfc F (p^n) (x-formCfc F (1-p) y))
          (formCfc F (p^n) (formCfc F (1-p) y))
    _ < ε := by rw [one_mul] at hc; linarith

private theorem scalarMeasure_peak_null (p : C(UnitInterval, ℝ))
    (hp : ∀ r, 0 ≤ p r ∧ p r ≤ 1)
    (x : VR m) (hx : x ∈ closure (Set.range (formCfc F (1-p)))) :
    scalarMeasure F x {r | p r = 1} = 0 := by
  let A := {r | p r = 1}
  have hA : MeasurableSet A := (isClosed_eq p.continuous continuous_const).measurableSet
  have hlim := tendsto_integral_of_dominated_convergence (μ := scalarMeasure F x)
    (F := fun n r => p r ^ n) (f := A.indicator fun _ => (1 : ℝ)) (fun _ => 1)
    (fun n => (p.continuous.pow n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hp r).1 _)]
      exact pow_le_one₀ (hp r).1 (hp r).2)
    (Eventually.of_forall fun r => by
      by_cases hr : p r = 1
      · simp [A, hr]
      · simpa [A, hr] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (hp r).1 (lt_of_le_of_ne (hp r).2 hr))
  have hv := (continuous_const.inner continuous_id (𝕜 := ℝ) (f := fun _ : VR m => x)).tendsto 0
  have hv' : Tendsto (fun n : ℕ => inner ℝ x (formCfc F (p^n) x)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hv.comp (tendsto_cfc_peak_range F p hp x hx)
  have hi : (fun n : ℕ => ∫ r, p r ^ n ∂scalarMeasure F x) =
      fun n => inner ℝ x (formCfc F (p^n) x) := by
    ext n
    exact integral_scalarMeasure F x (p^n)
  rw [hi, integral_indicator_const 1 hA, smul_eq_mul, mul_one] at hlim
  have hz := tendsto_nhds_unique hlim hv'
  exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)

theorem scalarMeasure_zero (x : VR m) :
    scalarMeasure F x {r | (r : ℝ) = 0} = 0 := by
  have h := scalarMeasure_peak_null F (1-coord) (fun r => by
    change 0 ≤ 1 - (r : ℝ) ∧ 1 - (r : ℝ) ≤ 1
    constructor <;> linarith [r.2.1,r.2.2]) x (by
    have hh : formCfc F (1-(1-coord)) = resolventOne F := by
      rw [sub_sub_cancel]
      exact formCfc_coord F
    rw [hh]
    exact F.resolvent_denseRange zero_lt_one x)
  convert h using 2
  ext r
  change (r : ℝ) = 0 ↔ 1 - (r : ℝ) = 1
  constructor <;> intro hr <;> linarith

theorem scalarMeasure_one (x : VR m)
    (hx : ∀ v, (1 - resolventOne F) v = 0 → inner ℝ x v = 0) :
    scalarMeasure F x {r | (r : ℝ) = 1} = 0 := by
  apply scalarMeasure_peak_null F coord (fun r => r.2) x
  rw [formCfc_sub, formCfc_one, formCfc_coord]
  let T : VR m →L[ℝ] VR m := 1 - resolventOne F
  have ht : T.toLinearMap.IsSymmetric := by
    intro a b
    change inner ℝ (a - resolventOne F a) b = inner ℝ a (b - resolventOne F b)
    rw [inner_sub_left, inner_sub_right, resolventOne, F.resolvent_symm 1 zero_lt_one]
  change x ∈ (T.range.topologicalClosure : Set (VR m))
  rw [← Submodule.orthogonal_orthogonal_eq_closure, ht.orthogonal_range]
  exact (Submodule.mem_orthogonal' _ _).mpr fun v hv => hx v hv

end ScalarMeasure

section Semigroup

variable {Ω D : Type*} [MeasurableSpace Ω] {m : Measure Ω}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  (F : ClosedForm (VR m) D)

private def formCfcAlg : C(UnitInterval, ℝ) →ₐ[ℝ] (VR m →L[ℝ] VR m) where
  toFun := formCfc F
  map_one' := formCfc_one F
  map_mul' := formCfc_mul F
  map_zero' := by
    change realCfc m _ _ _ 0 = _
    ext1 x
    simp [realCfc]
  map_add' := formCfc_add F
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact (formCfc_smul F c 1).trans (congrArg (c • ·) (formCfc_one F))

private theorem continuous_formCfcAlg : Continuous (formCfcAlg F) := by
  let L := (formCfcAlg F).toLinearMap
  suffices h : ∀ f, ‖L f‖ ≤ 1 * ‖f‖ from (L.mkContinuous 1 h).continuous
  intro f
  simp only [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact norm_formCfc_le F x f (norm_nonneg f) (ContinuousMap.norm_coe_le_norm f)

private theorem denom_pos {a : ℝ} (ha : 0 < a) (r : UnitInterval) :
    0 < 1 + (a - 1) * (r : ℝ) := by
  rcases eq_or_lt_of_le r.2.1 with hr | hr
  · simp [← hr]
  · nlinarith [r.2.2, mul_pos ha hr]

def resolventFunction (a : ℝ) (ha : 0 < a) : C(UnitInterval, ℝ) :=
  ⟨fun r => (r : ℝ) / (1 + (a - 1) * (r : ℝ)),
    continuous_subtype_val.div
      (continuous_const.add (continuous_const.mul continuous_subtype_val))
      (fun r => (denom_pos ha r).ne')⟩

theorem resolvent_eq_cfc (a : ℝ) (ha : 0 < a) :
    F.resolvent a ha = formCfc F (resolventFunction a ha) := by
  let d : C(UnitInterval, ℝ) := 1 + (a-1) • coord
  let g : C(UnitInterval, ℝ) := ⟨fun r => (d r)⁻¹,
    d.continuous.inv₀ (fun r => (denom_pos ha r).ne')⟩
  have hd : d * g = 1 := by
    ext r
    change d r * (d r)⁻¹ = 1
    exact mul_inv_cancel₀ (denom_pos ha r).ne'
  have hcg : coord * g = resolventFunction a ha := by
    ext r
    rfl
  have hd' : formCfc F d = 1 + (a-1) • resolventOne F := by
    change formCfcAlg F d = _
    rw [show d = 1 + (a-1) • coord from rfl, map_add, map_one, map_smul,
      show formCfcAlg F coord = resolventOne F from formCfc_coord F]
  have hh (x : VR m) : F.resolvent a ha (formCfc F d x) = resolventOne F x := by
    rw [hd', add_apply, one_apply_eq_self, smul_apply]
    exact F.resolvent_shift ha zero_lt_one x
  ext1 x
  have hg := hh (formCfc F g x)
  change F.resolvent a ha ((formCfc F d * formCfc F g) x) =
    (resolventOne F * formCfc F g) x at hg
  rw [← formCfc_coord F] at hg
  rw [← formCfc_mul, ← formCfc_mul, hd, formCfc_one, one_apply_eq_self, hcg] at hg
  exact hg

/-- Spectral coordinate of the nonnegative generator. Its value at zero is
immaterial for the scalar measures of vectors. -/
def decay (r : UnitInterval) : ℝ := (1 - (r : ℝ)) / (r : ℝ)

theorem decay_nonneg (r : UnitInterval) : 0 ≤ decay r :=
  div_nonneg (sub_nonneg.mpr r.2.2) r.2.1

theorem measurable_decay : Measurable decay := by
  unfold decay
  fun_prop

/-- The continuous function for the positive-time heat operator, extended at zero. -/
def heatFunction (t : ℝ≥0) : C(UnitInterval, ℝ) :=
  if t = 0 then 1 else
    ⟨fun r => Real.exp t * expNegInvGlue ((r : ℝ) / t),
      continuous_const.mul ((expNegInvGlue.contDiff (n := ⊤)).continuous.comp
        (continuous_subtype_val.div_const (t : ℝ)))⟩

theorem heatFunction_posCoord (t : ℝ≥0) (r : UnitInterval) (hr : 0 < (r : ℝ)) :
    heatFunction t r = Real.exp (-(t : ℝ) * decay r) := by
  by_cases ht : t = 0
  · simp [heatFunction, ht]
  · have htp : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    simp only [heatFunction, ht, ite_false]
    change Real.exp t * expNegInvGlue ((r : ℝ)/t) = _
    have hg : expNegInvGlue ((r : ℝ) / t) = Real.exp (-(1 / ((r : ℝ) / t))) := by
      simp [expNegInvGlue, (div_pos hr htp).not_ge]
    rw [hg, ← Real.exp_add]
    congr 1
    unfold decay
    field_simp
    ring

theorem heatFunction_bounds (t : ℝ≥0) (r : UnitInterval) :
    0 ≤ heatFunction t r ∧ heatFunction t r ≤ 1 := by
  rcases eq_or_lt_of_le r.2.1 with hr | hr
  · by_cases ht : t = 0 <;> simp [heatFunction, ht, ← hr, expNegInvGlue.zero]
  · rw [heatFunction_posCoord t r hr]
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.2) (decay_nonneg r)

private def generatorFunction (a : ℝ) (ha : 0 < a) : C(UnitInterval, ℝ) :=
  a • (a • resolventFunction a ha - 1)

private theorem generatorFunction_eval {a : ℝ} (ha : 0 < a) (r : UnitInterval) :
    generatorFunction a ha r = -(1 - (r : ℝ)) / ((r : ℝ) + (1-(r : ℝ))/a) := by
  have hd := denom_pos ha r
  have he : (r : ℝ) + (1-(r : ℝ))/a = (1 + (a-1)*(r : ℝ))/a := by
    field_simp
    ring
  change a * (a * ((r : ℝ) / (1 + (a-1)*(r : ℝ))) - 1) = _
  rw [he, div_div_eq_mul_div]
  let d := 1 + (a-1)*(r : ℝ)
  change a * (a * ((r : ℝ) / d) - 1) = -(1 - (r : ℝ)) * a / d
  apply (eq_div_iff hd.ne').mpr
  have hmul : a * ((r : ℝ) / d) * d = a * (r : ℝ) := by
    rw [mul_assoc, div_mul_cancel₀ _ hd.ne']
  rw [mul_assoc, sub_mul, one_mul, hmul]
  change a * (a * (r : ℝ) - (1 + (a-1)*(r : ℝ))) = _
  ring

private abbrev rate (n : ℕ) : ℝ := (n : ℝ) + 1
private theorem rate_pos (n : ℕ) : 0 < rate n := by positivity

private def heatApprox (t : ℝ≥0) (n : ℕ) : C(UnitInterval, ℝ) :=
  NormedSpace.exp ((t : ℝ) • generatorFunction (rate n) (rate_pos n))

private theorem heatApprox_eval (t : ℝ≥0) (n : ℕ) (r : UnitInterval) :
    heatApprox t n r = Real.exp ((t : ℝ) * generatorFunction (rate n) (rate_pos n) r) := by
  let ev := ContinuousMap.evalAlgHom ℝ ℝ r
  change ev (NormedSpace.exp _) = _
  rw [NormedSpace.map_exp ev (continuous_eval_const r), Real.exp_eq_exp_ℝ]
  rfl

private theorem heatApprox_bounds (t : ℝ≥0) (n : ℕ) (r : UnitInterval) :
    0 ≤ heatApprox t n r ∧ heatApprox t n r ≤ 1 := by
  rw [heatApprox_eval, generatorFunction_eval]
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
  have h : 0 ≤ (r : ℝ) + (1-(r : ℝ))/rate n :=
    add_nonneg r.2.1 (div_nonneg (sub_nonneg.mpr r.2.2) (rate_pos n).le)
  exact mul_nonpos_of_nonneg_of_nonpos t.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr r.2.2)) h)

private theorem tendsto_heatApprox (t : ℝ≥0) (r : UnitInterval) (hr : 0 < (r : ℝ)) :
    Tendsto (fun n => heatApprox t n r) atTop (𝓝 (heatFunction t r)) := by
  have hrate : Tendsto rate atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n => (r : ℝ) + (1-(r : ℝ))/rate n) atTop (𝓝 (r : ℝ)) := by
    simpa using (tendsto_const_nhds.div_atTop hrate (a := 1-(r : ℝ))).const_add (r : ℝ)
  have hh := (tendsto_const_nhds (x := -(1-(r : ℝ)))).div hp hr.ne'
  have hh' := Real.continuous_exp.continuousAt.tendsto.comp (hh.const_mul (t : ℝ))
  rw [heatFunction_posCoord t r hr]
  convert hh' using 1
  · ext n
    rw [heatApprox_eval, generatorFunction_eval]
    rfl
  · rw [decay, neg_div, neg_mul, mul_neg]

private theorem formCfc_heatApprox (t : ℝ≥0) (n : ℕ) :
    formCfc F (heatApprox t n) = F.approx n t := by
  change formCfcAlg F (NormedSpace.exp ((t : ℝ) • generatorFunction (rate n) (rate_pos n))) = _
  rw [NormedSpace.map_exp (formCfcAlg F) (continuous_formCfcAlg F), map_smul]
  change NormedSpace.exp ((t : ℝ) • formCfc F (generatorFunction (rate n) (rate_pos n))) =
    NormedSpace.exp ((t : ℝ) • (rate n • (rate n • F.resolvent (rate n) (rate_pos n) - 1)))
  rw [generatorFunction, formCfc_smul, formCfc_sub, formCfc_one, formCfc_smul,
    ← resolvent_eq_cfc]

theorem semigroup_eq_cfc (t : ℝ≥0) : F.semigroup t = formCfc F (heatFunction t) := by
  ext1 x
  apply tendsto_nhds_unique (F.tendsto_approx t x)
  simp_rw [← formCfc_heatApprox]
  apply tendsto_formCfc_of_ae F x (heatApprox t) (heatFunction t) 1
  · intro n r
    have ha := heatApprox_bounds t n r
    have hb := heatFunction_bounds t r
    rw [abs_le]
    exact ⟨by linarith [ha.1,hb.2], by linarith [ha.2,hb.1]⟩
  · have hz := scalarMeasure_zero F x
    have hne : ∀ᵐ (r : UnitInterval) ∂scalarMeasure F x, (r : ℝ) ≠ 0 := (ae_iff (p := fun r : UnitInterval => (r : ℝ) ≠ 0)).mpr (by simpa only [not_not] using hz)
    filter_upwards [hne] with r hr
    exact tendsto_heatApprox t r (lt_of_le_of_ne r.2.1 (Ne.symm hr))

theorem heat_isAssociated : F.IsAssociated (fun t => formCfc F (heatFunction t)) := by
  rw [show (fun t => formCfc F (heatFunction t)) = F.semigroup from
    funext fun t => (semigroup_eq_cfc F t).symm]
  exact F.isAssociated

/-- Push the compact scalar measure into the generator's nonnegative coordinate. -/
def spectralMeasure (x : VR m) : Measure ℝ := (scalarMeasure F x).map decay

instance spectralMeasure_finite (x : VR m) : IsFiniteMeasure (spectralMeasure F x) := by
  unfold spectralMeasure
  infer_instance

/-- Spectral mass is preserved by the change to the generator coordinate. -/
theorem spectralMeasure_mass (x : VR m) :
    spectralMeasure F x Set.univ = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [spectralMeasure, Measure.map_apply measurable_decay MeasurableSet.univ,
    preimage_univ, scalarMeasure_mass]

theorem inner_semigroup_eq_integral (x : VR m) (t : ℝ≥0) :
    inner ℝ x (F.semigroup t x) =
      ∫ s, Real.exp (-(t : ℝ) * s) ∂spectralMeasure F x := by
  have hmeas : Continuous (fun s : ℝ => Real.exp (-(t : ℝ) * s)) := by fun_prop
  rw [semigroup_eq_cfc, ← integral_scalarMeasure, spectralMeasure,
    integral_map measurable_decay.aemeasurable hmeas.aestronglyMeasurable]
  apply integral_congr_ae
  have hne : ∀ᵐ (r : UnitInterval) ∂scalarMeasure F x, (r : ℝ) ≠ 0 :=
    (ae_iff (p := fun r : UnitInterval => (r : ℝ) ≠ 0)).mpr
      (by simpa only [not_not] using scalarMeasure_zero F x)
  filter_upwards [hne] with r hr
  exact heatFunction_posCoord t r (lt_of_le_of_ne r.2.1 (Ne.symm hr))

end Semigroup

section EnergyMeasure

variable {Ω D : Type*} [MeasurableSpace Ω] {m : Measure Ω}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  (F : ClosedForm (VR m) D)

private theorem scalarMeasure_weight_square (x : VR m) (g : C(UnitInterval, ℝ)) :
    scalarMeasure F (formCfc F g x) =
      (scalarMeasure F x).withDensity (fun r => ENNReal.ofReal ((g r)^2)) := by
  let d : UnitInterval → ℝ≥0 := fun r => ⟨(g r)^2, sq_nonneg _⟩
  have hd : Continuous d := (g.continuous.pow 2).subtype_mk _
  have hd_eq : (fun r => ENNReal.ofReal ((g r)^2)) = fun r => (d r : ℝ≥0∞) := by
    ext r
    exact ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)
  let : IsLocallyFiniteMeasure ((scalarMeasure F x).withDensity
      (fun r => ENNReal.ofReal ((g r)^2))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (g.continuous.pow 2)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [show (fun r => f r) = ⇑f.toContinuousMap from rfl, integral_scalarMeasure, hd_eq,
    integral_withDensity_eq_integral_smul hd.measurable]
  change inner ℝ (formCfc F g x) (formCfc F f.toContinuousMap (formCfc F g x)) =
    ∫ r, (g r)^2 * f.toContinuousMap r ∂scalarMeasure F x
  rw [formCfc_symm_apply]
  have h := integral_scalarMeasure F x (g * (f.toContinuousMap * g))
  rw [formCfc_mul, formCfc_mul, mul_apply_eq_comp, mul_apply_eq_comp] at h
  rw [← h]
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by
    simp only [ContinuousMap.mul_apply]
    ring

theorem scalarMeasure_root (x : VR m) :
    scalarMeasure F (root F x) =
      (scalarMeasure F x).withDensity (fun r => ENNReal.ofReal (r : ℝ)) := by
  rw [root, scalarMeasure_weight_square]
  congr 1
  ext r
  change ENNReal.ofReal (Real.sqrt (r : ℝ)^2) = _
  rw [Real.sq_sqrt r.2.1]

theorem scalarMeasure_complementRoot (x : VR m) :
    scalarMeasure F (complementRoot F x) =
      (scalarMeasure F x).withDensity (fun r => ENNReal.ofReal (1 - (r : ℝ))) := by
  rw [complementRoot, scalarMeasure_weight_square]
  congr 1
  ext r
  change ENNReal.ofReal (Real.sqrt (1 - (r : ℝ))^2) = _
  rw [Real.sq_sqrt (sub_nonneg.mpr r.2.2)]

theorem scalarMeasure_halfGraph_weights {z b : VR m} (hz : (z,b) ∈ (halfOperator F).graph) :
    (scalarMeasure F b).withDensity (fun r => ENNReal.ofReal (r : ℝ)) =
      (scalarMeasure F z).withDensity (fun r => ENNReal.ofReal (1 - (r : ℝ))) := by
  rw [← scalarMeasure_root, ← scalarMeasure_complementRoot]
  rw [(mem_halfOperator_graph_iff F z b).mp hz]

theorem spectralMeasure_nonpositive_null (x : VR m)
    (hx : ∀ v, (1 - resolventOne F) v = 0 → inner ℝ x v = 0) :
    spectralMeasure F x (Iic 0) = 0 := by
  rw [spectralMeasure, Measure.map_apply measurable_decay measurableSet_Iic]
  have hsub : decay ⁻¹' Iic 0 ⊆ {r | (r : ℝ) = 0} ∪ {r | (r : ℝ) = 1} := by
    intro r hr
    rcases eq_or_lt_of_le r.2.1 with hz | hp
    · exact Or.inl hz.symm
    · right
      have hle : decay r ≤ 0 := hr
      exact le_antisymm r.2.2 (by
        by_contra! h
        exact (not_lt_of_ge hle) (div_pos (sub_pos.mpr h) hp))
  exact le_antisymm ((measure_mono hsub).trans (measure_union_null
    (scalarMeasure_zero F x) (scalarMeasure_one F x hx)).le) bot_le

theorem energy_eq_spectral_integral (u : D) :
    Integrable id (spectralMeasure F (F.incl u)) ∧
      F.energy u u = ∫ s, s ∂spectralMeasure F (F.incl u) := by
  let h := transfer F u
  let d : UnitInterval → ℝ≥0 := fun r => ⟨r, r.2.1⟩
  have hc : Continuous d := continuous_subtype_val.subtype_mk _
  have hd : Measurable d := hc.measurable
  have hm : scalarMeasure F (F.incl u) =
      (scalarMeasure F h).withDensity (fun r => (d r : ℝ≥0∞)) := by
    rw [incl_eq_root_transfer F u, scalarMeasure_root]
    congr 1
    ext r
    exact ENNReal.ofReal_eq_coe_nnreal r.2.1
  have hprod : ∀ᵐ r ∂scalarMeasure F h, d r • decay r = 1 - (r : ℝ) := by
    have hne : ∀ᵐ (r : UnitInterval) ∂scalarMeasure F h, (r : ℝ) ≠ 0 :=
      (ae_iff (p := fun r : UnitInterval => (r : ℝ) ≠ 0)).mpr
        (by simpa only [not_not] using scalarMeasure_zero F h)
    filter_upwards [hne] with r hr
    change (r : ℝ) * ((1 - (r : ℝ)) / (r : ℝ)) = 1 - (r : ℝ)
    field_simp
  have hc' : Continuous (fun r : UnitInterval => 1 - (r : ℝ)) :=
    continuous_const.sub continuous_subtype_val
  have hmain : Integrable (fun r => d r • decay r) (scalarMeasure F h) :=
    (hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
      (Filter.EventuallyEq.symm hprod)
  constructor
  · rw [spectralMeasure, integrable_map_measure continuous_id.aestronglyMeasurable
      measurable_decay.aemeasurable, hm]
    exact (integrable_withDensity_iff_integrable_smul hd).mpr hmain
  · rw [spectralMeasure, integral_map measurable_decay.aemeasurable
      (show Continuous (fun s : ℝ => s) from continuous_id).aestronglyMeasurable,
      hm, integral_withDensity_eq_integral_smul hd,
      integral_congr_ae hprod]
    have hip := integral_scalarMeasure F h (1-coord)
    change (∫ r : UnitInterval, 1 - (r : ℝ) ∂scalarMeasure F h) = _ at hip
    rw [hip, formCfc_sub, formCfc_one, formCfc_coord,
      sub_apply, one_apply_eq_self, inner_sub_right, (transfer F).inner_map_map, ← root_sq]
    change _ = _ - inner ℝ (transfer F u) (root F (root F (transfer F u)))
    rw [← root_symm, ← incl_eq_root_transfer, F.graph_inner]
    ring

theorem halfOperator_kernel_iff (v : VR m) :
    (v, 0) ∈ (halfOperator F).graph ↔ (1 - resolventOne F) v = 0 := by
  rw [mem_halfOperator_graph_iff, map_zero, ← complementRoot_sq, mul_apply_eq_comp]
  constructor
  · intro hv
    rw [hv, map_zero]
  · intro hv
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change inner ℝ (complementRoot F v) (complementRoot F v) = 0
    rw [complement_symm, hv, inner_zero_right]

theorem spectralMeasure_nonpositive_null_of_orthogonal (x : VR m)
    (hx : ∀ u : (halfOperator F).domain, halfOperator F u = 0 →
      inner ℝ x (u : VR m) = 0) :
    spectralMeasure F x (Iic 0) = 0 := by
  apply spectralMeasure_nonpositive_null F x
  intro v hv
  obtain ⟨u, hu, hu'⟩ := (LinearPMap.mem_graph_iff (halfOperator F)).mp
    ((halfOperator_kernel_iff F v).mpr hv)
  change (u : VR m) = v at hu
  rw [← hu]
  exact hx u hu'

/-- On the graph of the square root, the image vector's measure is weighted
by one power of the generator's spectral coordinate. -/
theorem spectralMeasure_halfGraph_weights {z b : VR m} (hz : (z,b) ∈ (halfOperator F).graph) :
    spectralMeasure F b = (spectralMeasure F z).withDensity ENNReal.ofReal := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_withDensity_eq_lintegral_mul _ ENNReal.measurable_ofReal hf,
    spectralMeasure, spectralMeasure,
    lintegral_map hf measurable_decay, lintegral_map (ENNReal.measurable_ofReal.mul hf) measurable_decay]
  let g : UnitInterval → ℝ≥0∞ := fun r => (ENNReal.ofReal (r : ℝ))⁻¹ * f (decay r)
  have hm : Measurable g := by
    apply Measurable.mul
    · exact (ENNReal.measurable_ofReal.comp continuous_subtype_val.measurable).inv
    · exact hf.comp measurable_decay
  have hr : Measurable (fun r : UnitInterval => ENNReal.ofReal (r : ℝ)) :=
    ENNReal.measurable_ofReal.comp continuous_subtype_val.measurable
  have hq : Measurable (fun r : UnitInterval => ENNReal.ofReal (1 - (r : ℝ))) :=
    ENNReal.measurable_ofReal.comp (continuous_const.sub continuous_subtype_val).measurable
  have hpos (x : VR m) : ∀ᵐ (r : UnitInterval) ∂scalarMeasure F x, 0 < (r : ℝ) := by
    have hne : ∀ᵐ (r : UnitInterval) ∂scalarMeasure F x, (r : ℝ) ≠ 0 :=
      (ae_iff (p := fun r : UnitInterval => (r : ℝ) ≠ 0)).mpr
        (by simpa only [not_not] using scalarMeasure_zero F x)
    exact hne.mono fun r hr => lt_of_le_of_ne r.2.1 hr.symm
  calc
    _ = ∫⁻ r, g r ∂(scalarMeasure F b).withDensity (fun r => ENNReal.ofReal (r : ℝ)) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hr hm]
      apply lintegral_congr_ae
      filter_upwards [hpos b] with r h0
      change f (decay r) = ENNReal.ofReal (r : ℝ) * ((ENNReal.ofReal (r : ℝ))⁻¹ * f (decay r))
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]
    _ = ∫⁻ r, g r ∂(scalarMeasure F z).withDensity
        (fun r => ENNReal.ofReal (1 - (r : ℝ))) := by rw [scalarMeasure_halfGraph_weights F hz]
    _ = _ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hq hm]
      apply lintegral_congr_ae
      filter_upwards [hpos z] with r h0
      change ENNReal.ofReal (1-(r : ℝ)) * ((ENNReal.ofReal (r : ℝ))⁻¹ * f (decay r)) =
        ENNReal.ofReal (decay r) * f (decay r)
      rw [← mul_assoc, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos h0]
      rfl

/-- Bounded scalar approximations to one on positive rates recover the norm
of a vector orthogonal to the zero graph of the square root. -/
theorem integral_spectral_tendsto_mass (x : VR m)
    (hx : ∀ u : (halfOperator F).domain, halfOperator F u = 0 →
      inner ℝ x (u : VR m) = 0)
    (f : ℝ → ℝ → ℝ) (C : ℝ) (hMeas : ∀ t, Measurable (f t))
    (hBound : ∀ t s, 0 < s → ‖f t s‖ ≤ C)
    (hLim : ∀ s, 0 < s → Tendsto (fun t => f t s) atTop (𝓝 1)) :
    Tendsto (fun t => ∫ s, f t s ∂spectralMeasure F x) atTop (𝓝 (‖x‖ ^ 2)) := by
  have hp : ∀ᵐ s ∂spectralMeasure F x, 0 < s := by
    apply (ae_iff (p := fun s : ℝ => 0 < s)).mpr
    simp only [not_lt]
    exact spectralMeasure_nonpositive_null_of_orthogonal F x hx
  have h := tendsto_integral_filter_of_dominated_convergence (μ := spectralMeasure F x)
    (l := atTop) (f := fun _ => (1 : ℝ)) (fun _ => C)
    (Eventually.of_forall fun t => (hMeas t).aestronglyMeasurable)
    (Eventually.of_forall fun t => hp.mono (hBound t))
    (integrable_const _)
    (hp.mono hLim)
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def, spectralMeasure_mass,
    ENNReal.toReal_ofReal (sq_nonneg _)] at h
  exact h

/-- The diagonal semigroup pairing decays for vectors orthogonal to the zero modes. -/
theorem inner_semigroup_tendsto_zero (x : VR m)
    (hx : ∀ u : (halfOperator F).domain, halfOperator F u = 0 →
      inner ℝ x (u : VR m) = 0) :
    Tendsto (fun t : ℝ => inner ℝ x (F.semigroup t.toNNReal x)) atTop (𝓝 0) := by
  simp_rw [inner_semigroup_eq_integral]
  have hp : ∀ᵐ s ∂spectralMeasure F x, 0 < s := by
    apply (ae_iff (p := fun s : ℝ => 0 < s)).mpr
    simp only [not_lt]
    exact spectralMeasure_nonpositive_null_of_orthogonal F x hx
  have hh := tendsto_integral_filter_of_dominated_convergence (μ := spectralMeasure F x)
    (l := atTop) (F := fun (t : ℝ) s => Real.exp (-t * s)) (f := fun _ => (0 : ℝ))
    (fun _ => 1)
    (Eventually.of_forall fun t => (show Continuous (fun s : ℝ => Real.exp (-t * s)) by
      fun_prop).aestronglyMeasurable)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hp.mono fun s hs => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hs.le))
    (integrable_const _)
    (hp.mono fun s hs => by
      simpa only [Function.comp_def, id_eq, neg_mul, mul_neg] using Real.tendsto_exp_atBot.comp
        ((tendsto_mul_const_atBot_of_neg (neg_lt_zero.mpr hs)).mpr tendsto_id))
  simp only [integral_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.coe_toNNReal _ ht]

end EnergyMeasure

end Ginibre.Dirichlet.BoundedResolventSpectrum
