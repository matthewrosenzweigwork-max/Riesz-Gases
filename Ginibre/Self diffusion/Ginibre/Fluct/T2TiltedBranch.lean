import Ginibre.Fluct.T2CorePins
import Ginibre.Fluct.T2TiltedMode
import Ginibre.Fluct.T2FibreLaw
import Mathlib.Analysis.Calculus.Taylor

/-! A normalized local branch of the actual relative fibre operators. -/

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

namespace Ginibre.Fluct.T2

open Ginibre.Fluct.T2.Core
open Ginibre.Dirichlet
open MeasureTheory Filter Set Function InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace ComplexInnerProductSpace ENNReal NNReal

private local instance : NormedAddCommGroup CD := WithLp.instProdNormedAddCommGroup 2 D D
private local instance : NormedSpace ℝ CD := WithLp.instProdNormedSpace 2 ℝ D D

private local instance : InnerProductSpace ℝ CD := WithLp.instProdInnerProductSpace

open private packVal from Ginibre.Fluct.T2PartialFourierGraph
open private inclFieldCLM occFieldCLM shiftedFieldCLM commonFieldCLM from Ginibre.Fluct.T2PartialFourierRange
open private fibreTag fibreEnergy_slots shiftedField_coords fixedForm fixedForm_apply
  realCV_inner realSlot_inner complex_inner_self_re inclAdjoint fibreScale incl_scale
  energy_scale_left from Ginibre.Fluct.T2FibreOperator
open private fibreEnergy_zero fibreIncl_inner from Ginibre.Fluct.T2FibreLaw
open private modeOne_value modeOne_energy_left mode_pack_const from Ginibre.Fluct.T2TiltedMode

private def branchLift : ℂ →L[ℝ] CD :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ D D).symm.toContinuousLinearMap.comp
    ((Complex.reCLM.smulRight modeOne).prod (Complex.imCLM.smulRight modeOne))

private theorem branchLift_incl (z : ℂ) : inclC (branchLift z) = z • oneC := by
  change inclC (WithLp.toLp 2 (z.re • modeOne, z.im • modeOne)) = _
  change packVal ν (RF.incl (z.re • modeOne), RF.incl (z.im • modeOne)) = _
  rw [map_smul, map_smul, modeOne_value]
  have hc (a : ℝ) : a • Lp.const 2 ν (1 : ℝ) = Lp.const 2 ν a := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul a (Lp.const 2 ν (1 : ℝ)),
      Lp.coeFn_const 2 ν (1 : ℝ), Lp.coeFn_const 2 ν a] with η h h₁ h₂
    rw [h, h₂]
    change a * Lp.const 2 ν (1 : ℝ) η = _
    rw [h₁]
    simp
  rw [hc, hc, mode_pack_const]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private def branchMean : CD →L[ℝ] ℂ :=
  ((innerSL ℂ oneC).restrictScalars ℝ).comp inclFieldCLM

private theorem branchMean_apply (u : CD) : branchMean u = inner ℂ oneC (inclC u) := rfl

private theorem branchMean_lift (z : ℂ) : branchMean (branchLift z) = z := by
  rw [branchMean_apply, branchLift_incl, inner_smul_right,
    inner_self_eq_norm_sq_to_K, mode_oneC_norm]
  simp

private abbrev branchOne : CD := branchLift 1

private theorem branchOne_incl : inclC branchOne = oneC := by
  rw [branchLift_incl, one_smul]

private theorem branchLift_zero_energy (z : ℂ) (j : CD) : fixedForm 0 0 (branchLift z) j = 0 := by
  rw [fixedForm_apply, zero_mul, zero_add, fibreEnergy_zero]
  change (((RF.energy j.ofLp.1 (z.re • modeOne) + RF.energy j.ofLp.2 (z.im • modeOne) : ℝ) : ℂ) +
    Complex.I * (RF.energy j.ofLp.1 (z.im • modeOne) - RF.energy j.ofLp.2 (z.re • modeOne) : ℝ)).re = _
  simp only [map_smul, RF.energy_symm _ modeOne, modeOne_energy_left, smul_zero]
  norm_num

private def branchBilin : CD →L[ℝ] CD →L[ℝ] ℝ :=
  fixedForm 0 0 + ((innerSL ℝ).bilinearComp branchMean branchMean : CD →L[ℝ] CD →L[ℝ] ℝ)

private theorem branchBilin_apply (u v : CD) :
    branchBilin u v = fixedForm 0 0 u v + inner ℝ (branchMean u) (branchMean v) := rfl

private theorem branch_graph_norm (u : CD) :
    ‖u‖ ^ 2 = ‖inclC u‖ ^ 2 + (fibreEnergy 0 u u).re := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖u.ofLp.1‖^2 + ‖u.ofLp.2‖^2 = _
  rw [RF.graph_norm_sq u.ofLp.1, RF.graph_norm_sq u.ofLp.2,
    ← real_inner_self_eq_norm_sq (inclC u), realCV_inner, fibreIncl_inner, fibreEnergy_zero]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, real_inner_self_eq_norm_sq]
  ring

set_option maxHeartbeats 650000 in
private theorem branchBilin_coercive (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) :
    IsCoercive branchBilin := by
  refine ⟨1 / 2, by norm_num, fun u => ?_⟩
  have h := mode_centered_fibre_bound hP5 0 u
  have hn := branch_graph_norm u
  rw [branchBilin_apply, fixedForm_apply, zero_mul, zero_add, real_inner_self_eq_norm_sq, branchMean_apply]
  nlinarith [sq_nonneg ‖inner ℂ oneC (inclC u)‖]

private def branchEnergyOp (k : ℂ) : CD →L[ℝ] CD :=
  (1 / 2 : ℝ) • (((fibreTag k).adjoint.comp (fibreTag k)) +
    occFieldCLM.adjoint.comp occFieldCLM)

private theorem branchEnergyOp_pair (k : ℂ) (u v : CD) :
    inner ℝ (branchEnergyOp k u) v = fixedForm 0 k u v := by
  change inner ℝ ((1 / 2 : ℝ) •
    ((fibreTag k).adjoint (fibreTag k u) + occFieldCLM.adjoint (occFieldCLM u))) v = _
  let X := (fibreTag k).adjoint (fibreTag k u)
  let Y := occFieldCLM.adjoint (occFieldCLM u)
  have hX := (fibreTag k).adjoint_inner_left v (fibreTag k u)
  have hY := occFieldCLM.adjoint_inner_left v (occFieldCLM u)
  change inner ℝ ((1 / 2 : ℝ) • (X + Y)) v = _
  calc
    _ = (1/2 : ℝ) * inner ℝ (X+Y) v := real_inner_smul_left _ _ _
    _ = (1/2 : ℝ) * (inner ℝ X v + inner ℝ Y v) := congrArg _ (inner_add_left X Y v)
    _ = _ := by
      rw [show inner ℝ X v = _ from hX, show inner ℝ Y v = _ from hY]
      simp [fixedForm]
      ring

private theorem branchBilin_lift (z : ℂ) (v : CD) :
    branchBilin (branchLift z) v = inner ℝ (inclAdjoint (z • oneC)) v := by
  rw [branchBilin_apply, branchLift_zero_energy, zero_add, branchMean_lift, branchMean_apply]
  change inner ℝ z (inner ℂ oneC (inclC v)) =
    inner ℝ (inclFieldCLM.adjoint (z • oneC)) v
  rw [ContinuousLinearMap.adjoint_inner_left, realCV_inner, inner_smul_left]
  change inner ℝ z (inner ℂ oneC (inclC v)) =
    ((starRingEnd ℂ z) * inner ℂ oneC (inclC v)).re
  simp [mul_comm]

private theorem branchGram_smooth {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A B C : E →L[ℝ] H) :
    ContDiff ℝ ∞ (fun k : ℂ =>
      (k.re • A + k.im • B - C).adjoint.comp (k.re • A + k.im • B - C)) := by
  let F := fun k : ℂ => k.re • A + k.im • B - C
  have hf : ContDiff ℝ ∞ F :=
    ((Complex.reCLM.contDiff.smul contDiff_const).add
      (Complex.imCLM.contDiff.smul contDiff_const)).sub contDiff_const
  have hadj : (fun k : ℂ => (F k).adjoint) =
      fun k : ℂ => k.re • A.adjoint + k.im • B.adjoint - C.adjoint := by
    funext k
    simp only [F, map_sub, map_add, map_smulₛₗ, starRingEnd_apply, star_trivial]
  have ht : ContDiff ℝ ∞ (fun k => (F k).adjoint) := by
    rw [hadj]
    exact ((Complex.reCLM.contDiff.smul contDiff_const).add
      (Complex.imCLM.contDiff.smul contDiff_const)).sub contDiff_const
  exact ht.clm_comp hf

private theorem branchEnergyOp_smooth : ContDiff ℝ ∞ branchEnergyOp := by
  have h : fibreTag = fun k : ℂ =>
      k.re • shiftedFieldCLM 1 + k.im • shiftedFieldCLM Complex.I - commonFieldCLM := by
    funext k
    rw [fibreTag, shiftedField_coords]
  unfold branchEnergyOp
  rw [h]
  exact ((branchGram_smooth (shiftedFieldCLM 1) (shiftedFieldCLM Complex.I)
    commonFieldCLM).add contDiff_const).const_smul (1 / 2 : ℝ)
private def branchProblem (T : CD ≃L[ℝ] CD) (x : ℂ × (CD × ℂ)) : CD × ℂ :=
  (x.2.1 + T.symm ((branchEnergyOp x.1 - branchEnergyOp 0) (branchOne + x.2.1) -
    inclAdjoint (x.2.2 • inclFieldCLM (branchOne + x.2.1))), branchMean x.2.1)

private theorem branchProblem_smooth (T : CD ≃L[ℝ] CD) : ContDiff ℝ ∞ (branchProblem T) := by
  have hk : ContDiff ℝ ∞ (fun x : ℂ × (CD × ℂ) =>
      branchEnergyOp x.1 - branchEnergyOp 0) :=
    (branchEnergyOp_smooth.comp contDiff_fst).sub contDiff_const
  have hv : ContDiff ℝ ∞ (fun x : ℂ × (CD × ℂ) => branchOne + x.2.1) := by fun_prop
  have hs : ContDiff ℝ ∞ (fun x : ℂ × (CD × ℂ) =>
      x.2.2 • inclFieldCLM (branchOne + x.2.1)) :=
    (contDiff_snd.comp contDiff_snd).smul (inclFieldCLM.contDiff.comp hv)
  exact (contDiff_fst.comp contDiff_snd |>.add
    (T.symm.contDiff.comp ((hk.clm_apply hv).sub (inclAdjoint.contDiff.comp hs)))).prodMk
      (branchMean.contDiff.comp (contDiff_fst.comp contDiff_snd))

private def branchUnknown : (CD × ℂ) →L[ℝ] (CD × ℂ) :=
  ((ContinuousLinearMap.fst ℝ CD ℂ) - branchLift.comp (ContinuousLinearMap.snd ℝ CD ℂ)).prod
    (branchMean.comp (ContinuousLinearMap.fst ℝ CD ℂ))

private theorem branchUnknown_invertible : branchUnknown.IsInvertible := by
  have hi : Injective branchUnknown := by
    intro x y h
    change (x.1 - branchLift x.2, branchMean x.1) =
      (y.1 - branchLift y.2, branchMean y.1) at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    simp only at hx hy
    have hz := congrArg branchMean hx
    rw [map_sub, map_sub, branchMean_lift, branchMean_lift, hy] at hz
    have h₂ : x.2 = y.2 := sub_right_inj.mp hz
    exact Prod.ext (sub_left_inj.mp (by rwa [h₂] at hx)) h₂
  have hs : Surjective branchUnknown := by
    rintro ⟨q,z⟩
    let w := z - branchMean q
    refine ⟨(q + branchLift w, w), ?_⟩
    change (q + branchLift w - branchLift w, branchMean (q + branchLift w)) = (q,z)
    rw [add_sub_cancel_right, map_add, branchMean_lift]
    simp [w]
  exact ⟨ContinuousLinearEquiv.ofBijective branchUnknown (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), rfl⟩

private theorem branchT_lift {h : IsCoercive branchBilin} (z : ℂ) :
    h.continuousLinearEquivOfBilin (branchLift z) = inclAdjoint (z • oneC) := by
  apply ext_inner_right ℝ
  intro v
  exact (h.continuousLinearEquivOfBilin_apply _ _).trans (branchBilin_lift _ _)

set_option maxHeartbeats 600000 in
private theorem branch_partial_deriv (h : IsCoercive branchBilin) :
    (fderiv ℝ (branchProblem h.continuousLinearEquivOfBilin) 0).comp
      (ContinuousLinearMap.inr ℝ ℂ (CD × ℂ)) = branchUnknown := by
  let T := h.continuousLinearEquivOfBilin
  let L := ContinuousLinearMap.inr ℝ ℂ (CD × ℂ)
  let P := ContinuousLinearMap.fst ℝ CD ℂ
  let Q := ContinuousLinearMap.snd ℝ CD ℂ
  have hD := ((branchProblem_smooth T).differentiable (by simp) 0).hasFDerivAt.comp 0
    L.hasFDerivAt
  have hv : HasFDerivAt (fun x : CD × ℂ => inclFieldCLM (branchOne + x.1))
      (inclFieldCLM.comp P) 0 := by
    have hh := ((inclFieldCLM.comp P).hasFDerivAt (x := (0 : CD × ℂ))).const_add
      (inclFieldCLM branchOne)
    apply hh.congr_of_eventuallyEq
    exact Eventually.of_forall fun x => inclFieldCLM.map_add branchOne x.1
  have hm : HasFDerivAt (fun x : CD × ℂ => x.2 • inclFieldCLM (branchOne + x.1))
      (Q.smulRight oneC) 0 := by
    have hh := (Q.hasFDerivAt (x := (0 : CD × ℂ))).smul hv
    apply (hh : HasFDerivAt _ _ (0 : CD × ℂ)).congr_fderiv
    change (0 : ℂ) • (inclFieldCLM.comp P) + Q.smulRight (inclC (branchOne + 0))
      = Q.smulRight oneC
    rw [add_zero, branchOne_incl]
    apply ContinuousLinearMap.ext
    intro x
    simp
  have hh := T.symm.hasFDerivAt.comp 0 ((inclAdjoint.hasFDerivAt.comp 0 hm).neg)
  have hb := (P.hasFDerivAt.add hh).prodMk (branchMean.comp P).hasFDerivAt
  have hf : (branchProblem T ∘ Prod.mk 0) =
      fun x : CD × ℂ => (x.1 + T.symm (-inclAdjoint (x.2 • inclFieldCLM (branchOne + x.1))),
        branchMean x.1) := by
    funext x
    change (x.1 + T.symm ((branchEnergyOp 0 - branchEnergyOp 0)
      (branchOne + x.1) - _), _) = _
    simp
  rw [hf] at hD
  have he := hD.unique hb
  change (fderiv ℝ (branchProblem T) 0).comp L = branchUnknown
  rw [he]
  apply ContinuousLinearMap.ext
  intro x
  have hx : T.symm (inclAdjoint (x.2 • oneC)) = branchLift x.2 :=
    (T.symm_apply_eq).mpr (branchT_lift x.2).symm
  change (x.1 + T.symm (-inclAdjoint (x.2 • oneC)), branchMean x.1) = _
  rw [map_neg, hx, ← sub_eq_add_neg]
  rfl

private theorem branchProblem_zero (T : CD ≃L[ℝ] CD) : branchProblem T 0 = 0 := by
  change (0 + T.symm ((branchEnergyOp 0 - branchEnergyOp 0) (branchOne + 0) -
    inclAdjoint ((0 : ℂ) • inclFieldCLM (branchOne + 0))), branchMean 0) = 0
  simp

private theorem branchProblem_pair {h : IsCoercive branchBilin} (k : ℂ) (q : CD) (z : ℂ) :
    branchProblem h.continuousLinearEquivOfBilin (k,(q,z)) = 0 ↔
    branchMean q = 0 ∧ ∀ j : CD, (fibreEnergy k j (branchOne + q)).re =
      (z * inner ℂ (inclC j) (inclC (branchOne + q))).re := by
  let T := h.continuousLinearEquivOfBilin
  let v := branchOne + q
  let g := (branchEnergyOp k - branchEnergyOp 0) v - inclAdjoint (z • inclC v)
  change (q + T.symm g, branchMean q) = 0 ↔ _
  rw [Prod.mk_eq_zero, and_comm]
  refine and_congr_right fun hm => ?_
  have hz : ∀ j : CD,
      inner ℝ (T q + g) j = (fibreEnergy k j v).re -
        (z * inner ℂ (inclC j) (inclC v)).re := by
    intro j
    rw [inner_add_left, show inner ℝ (T q) j = branchBilin q j from
      h.continuousLinearEquivOfBilin_apply _ _, branchBilin_apply, hm, inner_zero_left, add_zero]
    dsimp only [g]
    rw [sub_apply, inner_sub_left, inner_sub_left, branchEnergyOp_pair, branchEnergyOp_pair]
    have he : fixedForm 0 0 v j = fixedForm 0 0 q j := by
      change (fixedForm 0 0 (branchOne + q)) j = _
      rw [map_add, add_apply, branchLift_zero_energy, zero_add]
    rw [he, fixedForm_apply 0 k, fixedForm_apply 0 0, zero_mul, zero_add, zero_mul, zero_add]
    change _ + ((_ - _) - inner ℝ (inclFieldCLM.adjoint (z • inclC v)) j) = _
    rw [ContinuousLinearMap.adjoint_inner_left]
    change _ + ((_ - _) - inner ℝ (z • inclC v) (inclC j)) = _
    have hm' : inner ℝ (z • inclC v) (inclC j) =
        (z * inner ℂ (inclC j) (inclC v)).re := by
      calc
        _ = inner ℝ (inclC j) (z • inclC v) := real_inner_comm _ _
        _ = _ := by rw [realCV_inner, inner_smul_right]
    rw [hm']
    ring
  have hT : q + T.symm g = 0 ↔ T q + g = 0 := by
    rw [← T.map_eq_zero_iff, map_add, T.apply_symm_apply]
  rw [hT]
  constructor
  · intro hz' j
    exact sub_eq_zero.mp (by rw [← hz j, hz', inner_zero_left])
  · intro htest
    apply ext_inner_right ℝ
    intro j
    rw [hz, htest, sub_self, inner_zero_left]

private theorem branchProblem_iff {h : IsCoercive branchBilin} (k : ℂ) (q : CD) (z : ℂ) :
    branchProblem h.continuousLinearEquivOfBilin (k,(q,z)) = 0 ↔
    (∫ η, valueC (branchOne + q) η ∂ν) = 1 ∧ ∀ j : CD,
      fibreEnergy k j (branchOne + q) = z * inner ℂ (inclC j) (inclC (branchOne + q)) := by
  rw [branchProblem_pair]
  have hm : (∫ η, valueC (branchOne + q) η ∂ν) = 1 ↔ branchMean q = 0 := by
    rw [← mode_mean_pairing, ← branchMean_apply, map_add, branchMean_lift, add_eq_left]
  rw [hm]
  refine and_congr_right fun _ => ⟨?_, fun ht j => congrArg Complex.re (ht j)⟩
  intro ht j
  have hi := ht (fibreScale Complex.I j)
  rw [energy_scale_left, incl_scale, inner_smul_left] at hi
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have hI' : (starRingEnd ℂ) Complex.I = -Complex.I := Complex.conj_I
  simp only [hI, hI'] at hi
  rw [mul_left_comm z] at hi
  exact Complex.ext (ht j) (by simpa [Complex.mul_re] using hi)

private theorem branch_eigenvalue_im_zero (k : ℂ) (v : CD) (z : ℂ)
    (hm : (∫ η, valueC v η ∂ν) = 1)
    (he : ∀ j : CD, fibreEnergy k j v = z * inner ℂ (inclC j) (inclC v)) :
    z.im = 0 := by
  have hne : inclC v ≠ 0 := by
    intro h
    have hh := (mode_mean_pairing v).trans hm
    simp [h] at hh
  have hp : 0 < ‖inclC v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have h := congrArg Complex.im (he v)
  rw [fibreEnergy_slots, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_add,
    hhalf, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_mul, add_zero, zero_add] at h
  exact (mul_eq_zero.mp h.symm).resolve_right hp.ne'

/-- Mean-one eigenbranch on the real frequency plane, with local uniqueness
in the fixed graph-norm carrier and smoothness at the origin. -/
structure TiltedLocalBranch where
  vec : ℂ → CD
  rate : ℂ → ℝ
  vec_zero : vec 0 = WithLp.toLp 2 (modeOne, 0)
  rate_zero : rate 0 = 0
  smooth_vec : ContDiffAt ℝ ∞ vec 0
  smooth_rate : ContDiffAt ℝ ∞ rate 0
  eigen : ∀ᶠ k in 𝓝 (0 : ℂ),
    (∫ η, valueC (vec k) η ∂ν) = 1 ∧
    ∀ j : CD, fibreEnergy k j (vec k) = (rate k : ℂ) * inner ℂ (inclC j) (inclC (vec k))
  local_unique : ∀ᶠ x in 𝓝 ((0 : ℂ), (WithLp.toLp 2 (modeOne, (0 : D)), (0 : ℝ))),
    ((∫ η, valueC x.2.1 η ∂ν) = 1 ∧
      ∀ j : CD, fibreEnergy x.1 j x.2.1 =
        (x.2.2 : ℂ) * inner ℂ (inclC j) (inclC x.2.1)) →
    vec x.1 = x.2.1 ∧ rate x.1 = x.2.2

private theorem branchOne_eq : branchOne = WithLp.toLp 2 (modeOne, 0) := by
  change WithLp.toLp 2 ((1 : ℂ).re • modeOne, (1 : ℂ).im • modeOne) = _
  simp

/-- Construct the local normalized branch from exactly the intrinsic Palm
inequality. The implicit equation uses the literal fibre energy. -/
theorem tilted_local_branch (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) : Nonempty TiltedLocalBranch := by
  let h := branchBilin_coercive hP5
  let T := h.continuousLinearEquivOfBilin
  let f := branchProblem T
  let hf : ContDiffAt ℝ ∞ f ((0 : ℂ),(0 : CD × ℂ)) :=
    (branchProblem_smooth T).contDiffAt
  have hd : ((fderiv ℝ f (0 : ℂ × (CD × ℂ))).comp
      (ContinuousLinearMap.inr ℝ ℂ (CD × ℂ))).IsInvertible := by
    rw [branch_partial_deriv h]
    exact branchUnknown_invertible
  let g := hf.implicitFunction (by simp) hd
  have hg₀ : g 0 = 0 := hf.implicitFunction_apply_self (by simp) hd
  have hgs : ContDiffAt ℝ ∞ g 0 := hf.contDiffAt_implicitFunction (by simp) hd
  have he : ∀ᶠ k in 𝓝 (0 : ℂ),
      (∫ η, valueC (branchOne + (g k).1) η ∂ν) = 1 ∧
        ∀ j : CD, fibreEnergy k j (branchOne + (g k).1) =
          (g k).2 * inner ℂ (inclC j) (inclC (branchOne + (g k).1)) := by
    filter_upwards [hf.eventually_apply_implicitFunction (by simp) hd] with k hk
    exact (branchProblem_iff (h := h) k (g k).1 (g k).2).mp
      (hk.trans (branchProblem_zero T))
  refine ⟨{
    vec := fun k => branchOne + (g k).1
    rate := fun k => (g k).2.re
    vec_zero := by simp [hg₀, branchOne_eq]
    rate_zero := by simp [hg₀]
    smooth_vec := contDiffAt_const.add hgs.fst
    smooth_rate := Complex.reCLM.contDiff.contDiffAt.comp 0 hgs.snd
    eigen := ?_
    local_unique := ?_ }⟩
  · filter_upwards [he] with k hk
    have hi := branch_eigenvalue_im_zero k _ _ hk.1 hk.2
    have hc : ((g k).2.re : ℂ) = (g k).2 := Complex.ext (by simp) (by simpa using hi.symm)
    exact ⟨hk.1, fun j => hc.symm ▸ hk.2 j⟩
  · let p₀ : ℂ × (CD × ℝ) := (0,(WithLp.toLp 2 (modeOne, 0),0))
    let F := fun x : ℂ × (CD × ℝ) => (x.1,(x.2.1 - branchOne, (x.2.2 : ℂ)))
    have hc : Continuous F := by dsimp only [F]; fun_prop
    have hc₀ : F p₀ = 0 := by simp [F,p₀, ← branchOne_eq]
    have ht : Tendsto F (𝓝 p₀) (𝓝 (0 : ℂ × (CD × ℂ))) := hc₀ ▸ hc.tendsto p₀
    have hu := ht.eventually (hf.eventually_apply_eq_iff_implicitFunction (by simp) hd)
    filter_upwards [hu] with x hx he'
    have hf' : f (F x) = f 0 := by
      change f (x.1,(x.2.1 - branchOne,(x.2.2 : ℂ))) = f 0
      refine ((branchProblem_iff (h := h) _ _ _).mpr ?_).trans (branchProblem_zero T).symm
      rwa [add_sub_cancel]
    have hy : g x.1 = (x.2.1 - branchOne,(x.2.2 : ℂ)) := hx.mp hf'
    rw [hy]
    simp [add_sub_cancel]

section Radial

open Ginibre.Fluct.Palm (orthogonalPullback orthogonalPullback_value)
open GinibreLimit.Invariance (mapConf)

private theorem branchOrthogonal_sub (L : ℂ ≃ₗᵢ[ℝ] ℂ) (u v : CD) :
    modeOrthogonal L (u-v) = modeOrthogonal L u - modeOrthogonal L v := by
  apply WithLp.ofLp_injective
  change (orthogonalPullback L (u.ofLp.1 - v.ofLp.1),
    orthogonalPullback L (u.ofLp.2 - v.ofLp.2)) = _
  simp only [map_sub]
  rfl

private theorem branchOrthogonal_norm (L : ℂ ≃ₗᵢ[ℝ] ℂ) (u : CD) :
    ‖modeOrthogonal L u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖orthogonalPullback L u.ofLp.1‖ ^ 2 + ‖orthogonalPullback L u.ofLp.2‖ ^ 2 = _
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
  rfl

private theorem branchOrthogonal_one (L : ℂ ≃ₗᵢ[ℝ] ℂ) :
    modeOrthogonal L branchOne = branchOne := by
  rw [branchOne_eq]
  have hfix : orthogonalPullback L modeOne = modeOne := by
    apply RF.injective
    apply Lp.ext
    have hm := GinibrePalmRot.measurePreserving_mapConf_palmLaw L.toIsometryEquiv L.map_zero
    have hf : ⇑(RF.incl modeOne) =ᵐ[ν] 1 := by
      rw [modeOne_value]
      exact Lp.coeFn_const 2 ν 1
    exact (orthogonalPullback_value L modeOne).trans
      ((hm.quasiMeasurePreserving.ae_eq_comp hf).trans hf.symm)
  change WithLp.toLp 2 (orthogonalPullback L modeOne, orthogonalPullback L (0 : D)) = _
  rw [map_zero, hfix]

private theorem branch_rotation_exists (k l : ℂ) (h : ‖k‖ = ‖l‖) :
    ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, L.symm k = l := by
  by_cases hk : k = 0
  · have hl : l = 0 := norm_eq_zero.mp (by simpa [hk] using h.symm)
    exact ⟨LinearIsometryEquiv.refl ℝ ℂ, by simp [hk,hl]⟩
  let a : Circle := ⟨l/k, by
    change dist (l/k) 0 = 1

    have hn : ‖l‖ ≠ 0 := h ▸ norm_ne_zero_iff.mpr hk
    rw [dist_zero_right, norm_div, h, div_self hn]⟩
  refine ⟨(rotation a).symm, ?_⟩
  change rotation a k = l
  rw [rotation_apply]
  exact div_mul_cancel₀ _ hk

private theorem branchOrthogonal_eigen (L : ℂ ≃ₗᵢ[ℝ] ℂ) (k : ℂ) (v : CD) (r : ℝ)
    (h : ∀ j : CD, fibreEnergy k j v = (r : ℂ) * inner ℂ (inclC j) (inclC v)) (j : CD) :
    fibreEnergy (L.symm k) j (modeOrthogonal L v) =
      (r : ℂ) * inner ℂ (inclC j) (inclC (modeOrthogonal L v)) := by
  obtain ⟨j,rfl⟩ := modeOrthogonal_surjective L j
  rw [mode_fibre_orthogonal, mode_value_orthogonal, h]

/-- The normalized branch on a sufficiently small disk has radial eigenvalue
and radial projection weight. The radius also works for the complement bound. -/
theorem tilted_branch_disk (B : TiltedLocalBranch) :
    ∃ R : ℝ, 0 < R ∧
      (∀ k : ℂ, ‖k‖ < R →
        (∫ η, valueC (B.vec k) η ∂ν) = 1 ∧
        (∀ j : CD, fibreEnergy k j (B.vec k) =
          (B.rate k : ℂ) * inner ℂ (inclC j) (inclC (B.vec k))) ∧
        ‖inclC (B.vec k) - oneC‖ ≤ 1/2) ∧
      ∀ k l : ℂ, ‖k‖ < R → ‖k‖ = ‖l‖ →
        B.rate k = B.rate l ∧ ‖inclC (B.vec k)‖ = ‖inclC (B.vec l)‖ := by
  obtain ⟨ε,hε,huni⟩ := Metric.mem_nhds_iff.mp B.local_unique
  have hv : Tendsto B.vec (𝓝 (0 : ℂ)) (𝓝 branchOne) := by
    rw [branchOne_eq, ← B.vec_zero]
    exact B.smooth_vec.continuousAt
  have hr : Tendsto B.rate (𝓝 (0 : ℂ)) (𝓝 (0 : ℝ)) := by
    rw [← B.rate_zero]
    exact B.smooth_rate.continuousAt
  have hval : Tendsto (fun k => inclC (B.vec k)) (𝓝 (0 : ℂ)) (𝓝 oneC) := by
    have ht := (inclFieldCLM.continuous.tendsto branchOne).comp hv
    change Tendsto (fun k => inclC (B.vec k)) _ (𝓝 (inclC branchOne)) at ht
    rwa [branchOne_incl] at ht
  have hnear := hval.eventually (Metric.ball_mem_nhds oneC (by norm_num : (0:ℝ) < 1/2))
  have hv' := hv.eventually (Metric.ball_mem_nhds branchOne hε)
  have hr' := hr.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (B.eigen.and (hnear.and (hv'.and hr')))
  let R := min ε δ
  have hk' (k : ℂ) (hk : ‖k‖ < R) := hball (show k ∈ Metric.ball 0 δ from by
    rw [Metric.mem_ball, dist_zero_right]
    exact hk.trans_le (min_le_right _ _))
  refine ⟨R, lt_min hε hδ, ?_, ?_⟩
  · intro k hk
    obtain ⟨⟨hm,he⟩,hn,_,_⟩ := hk' k hk
    refine ⟨hm,he,?_⟩
    simpa only [dist_eq_norm] using (show dist (inclC (B.vec k)) oneC < 1/2 from hn).le
  · intro k l hk heq
    obtain ⟨L,hL⟩ := branch_rotation_exists k l heq
    let v := modeOrthogonal L (B.vec k)
    obtain ⟨⟨hm,he⟩,_,hv₀,hr₀⟩ := hk' k hk
    have hvL : dist v branchOne < ε := by
      rw [dist_eq_norm]
      change ‖modeOrthogonal L (B.vec k) - branchOne‖ < ε
      rw [← branchOrthogonal_one L, ← branchOrthogonal_sub, branchOrthogonal_norm]
      simpa only [Metric.mem_ball, dist_eq_norm] using hv₀
    have hx : (l,(v,B.rate k)) ∈ Metric.ball
        ((0 : ℂ),(WithLp.toLp 2 (modeOne,(0 : D)),(0 : ℝ))) ε := by
      rw [Metric.mem_ball, ← branchOne_eq, Prod.dist_eq, Prod.dist_eq, max_lt_iff,
        max_lt_iff, dist_zero_right]
      exact ⟨heq ▸ hk.trans_le (min_le_left _ _), hvL, hr₀⟩
    obtain ⟨hxv,hxr⟩ := huni hx
      ⟨(mode_mean_orthogonal L _).trans hm, hL ▸ branchOrthogonal_eigen L k _ _ he⟩
    refine ⟨hxr.symm, ?_⟩
    rw [hxv]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    convert congrArg Complex.re (mode_value_orthogonal L (B.vec k) (B.vec k)).symm using 1 <;>
      rw [complex_inner_self_re]

end Radial

/-- Use the same normalized branch with any values of the four Taylor fields.
The exact F3Real contract depends only on the local mode and its radius. -/
theorem tilted_branch_f3 (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) :
    ∃ (B : TiltedLocalBranch) (R : ℝ), 0 < R ∧
      ∀ (K a₄ l₆ : ℝ) (q : D),
        F3Real fibreData ⟨B.vec, B.rate, R, K, a₄, l₆, q⟩ := by
  obtain ⟨B⟩ := tilted_local_branch hP5
  obtain ⟨R,hR,he,_⟩ := tilted_branch_disk B
  refine ⟨B,R,hR,fun K a₄ l₆ q => ⟨?_, 3/4, 1, by norm_num, zero_le_one, ?_⟩⟩
  · intro k t hk
    exact fibre_semigroup_mode_of_energy k _ _ (he k hk).2.1 t
  · intro k t hk
    have ht := he k hk
    simpa only [amp, one_mul] using
      mode_matrix_remainder hP5 k (B.vec k) (B.rate k) ht.1 ht.2.1 ht.2.2 t

section Taylor

private def branchTaylorCoefficient (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ((n.factorial : ℝ)⁻¹) * iteratedDeriv n f 0

private def branchTaylorPolynomial (f : ℝ → ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), branchTaylorCoefficient f j * r^j

private theorem branchTaylorPolynomial_bound {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (n : ℕ) : ∀ᶠ r in 𝓝 (0 : ℝ),
      |f r - branchTaylorPolynomial f n r| ≤ |r|^n := by
  obtain ⟨s,hs,hcont⟩ := hf.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hs
  have hball := Metric.ball_mem_nhds (0 : ℝ) hδ
  have h0 : (0 : ℝ) ∈ Metric.ball 0 δ := Metric.mem_ball_self hδ
  have hT := taylor_isLittleO (convex_ball (0 : ℝ) δ) h0 (hcont.mono hsub)
  rw [nhdsWithin_eq_nhds.2 hball] at hT
  have hB := hT.def (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hB] with r h
  rw [taylor_within_apply] at h
  simp only [iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0, sub_zero,
    Real.norm_eq_abs, abs_pow, one_mul, smul_eq_mul] at h
  convert h using 3
  apply Finset.sum_congr rfl
  intro j hj
  unfold branchTaylorCoefficient
  ring

private theorem branch_even_taylor_average {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (he : ∀ᶠ r in 𝓝 (0 : ℝ), f (-r) = f r) (n : ℕ) :
    ∀ᶠ r in 𝓝 (0 : ℝ),
      |f r - (branchTaylorPolynomial f n r + branchTaylorPolynomial f n (-r))/2| ≤ |r|^n := by
  have hbound := branchTaylorPolynomial_bound hf n
  have hneg : Tendsto (fun r : ℝ => -r) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0 : ℝ)
  filter_upwards [hbound, hneg.eventually hbound, he] with r hp hn hr
  change |f (-r) - branchTaylorPolynomial f n (-r)| ≤ |-r|^n at hn
  rw [hr, abs_neg] at hn
  rw [show f r - (branchTaylorPolynomial f n r + branchTaylorPolynomial f n (-r))/2 =
      ((f r - branchTaylorPolynomial f n r) + (f r - branchTaylorPolynomial f n (-r)))/2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (abs_add_le _ _).trans (by linarith)

private theorem branchTaylor_average_eight (f : ℝ → ℝ) (r : ℝ) :
    (branchTaylorPolynomial f 8 r + branchTaylorPolynomial f 8 (-r))/2 =
      f 0 + branchTaylorCoefficient f 2 * r^2 + branchTaylorCoefficient f 4 * r^4 +
        branchTaylorCoefficient f 6 * r^6 + branchTaylorCoefficient f 8 * r^8 := by
  simp only [branchTaylorPolynomial, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, mul_one, show branchTaylorCoefficient f 0 = f 0 by
      simp [branchTaylorCoefficient]]
  ring

private theorem branchTaylor_average_six (f : ℝ → ℝ) (r : ℝ) :
    (branchTaylorPolynomial f 6 r + branchTaylorPolynomial f 6 (-r))/2 =
      f 0 + branchTaylorCoefficient f 2 * r^2 + branchTaylorCoefficient f 4 * r^4 +
        branchTaylorCoefficient f 6 * r^6 := by
  simp only [branchTaylorPolynomial, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, mul_one, show branchTaylorCoefficient f 0 = f 0 by
      simp [branchTaylorCoefficient]]
  ring

/-- Exact horizontal Taylor coefficients of the actual mode eigenvalue. -/
def tiltedRateCoefficient (B : TiltedLocalBranch) (n : ℕ) : ℝ :=
  branchTaylorCoefficient (fun r : ℝ => B.rate (r : ℂ)) n

/-- Exact horizontal Taylor coefficients of the reciprocal squared value norm. -/
def tiltedAmplitudeCoefficient (B : TiltedLocalBranch) (n : ℕ) : ℝ :=
  branchTaylorCoefficient (fun r : ℝ => (‖inclC (B.vec (r : ℂ))‖^2)⁻¹) n

private theorem tilted_branch_amplitude_smooth (B : TiltedLocalBranch) :
    ContDiffAt ℝ ∞ (fun k => (‖inclC (B.vec k)‖^2)⁻¹) 0 := by
  have hv : ContDiffAt ℝ ∞ (fun k => inclC (B.vec k)) 0 :=
    inclFieldCLM.contDiff.contDiffAt.comp 0 B.smooth_vec
  have h₀ : inclC (B.vec 0) = oneC := by rw [B.vec_zero, ← branchOne_eq, branchOne_incl]
  have hn : ContDiffAt ℝ ∞ (fun k => ‖inclC (B.vec k)‖^2) 0 := by
    simpa only [real_inner_self_eq_norm_sq] using hv.inner ℝ hv
  exact hn.inv (by simp [h₀, mode_oneC_norm])

/-- Uniform eighth- and sixth-order errors for the literal branch, at its
horizontal Taylor coefficients. Radiality transfers the same bounds to the plane. -/
theorem tilted_branch_taylor (B : TiltedLocalBranch) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ k : ℂ, ‖k‖ < R →
      |B.rate k - (tiltedRateCoefficient B 2 * ‖k‖^2 +
        tiltedRateCoefficient B 4 * ‖k‖^4 + tiltedRateCoefficient B 6 * ‖k‖^6)| ≤ C * ‖k‖^8 ∧
      |(‖inclC (B.vec k)‖^2)⁻¹ - (1 + tiltedAmplitudeCoefficient B 2 * ‖k‖^2 +
        tiltedAmplitudeCoefficient B 4 * ‖k‖^4)| ≤ C * ‖k‖^6 := by
  obtain ⟨R,hR,_,hRAD⟩ := tilted_branch_disk B
  let f := fun r : ℝ => B.rate (r : ℂ)
  let a := fun r : ℝ => (‖inclC (B.vec (r : ℂ))‖^2)⁻¹
  have hc (r : ℝ) : ‖(r : ℂ)‖ = |r| := by simp
  have hr (r : ℝ) (hr : r ∈ Metric.ball 0 R) : f (-r) = f r ∧ a (-r) = a r := by
    have hs := hRAD ((-r : ℝ) : ℂ) (r : ℂ) (by rw [hc, abs_neg]; simpa [Real.dist_eq] using hr)
      (by rw [hc, hc, abs_neg])
    exact ⟨hs.1, by dsimp [a]; rw [hs.2]⟩
  have hv : ∀ᶠ r in 𝓝 (0 : ℝ), f (-r) = f r ∧ a (-r) = a r :=
    Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) hR) hr
  have hC : ContDiffAt ℝ ∞ (fun r : ℝ => (r : ℂ)) 0 := Complex.ofRealCLM.contDiff.contDiffAt
  have hf : ContDiffAt ℝ ∞ f 0 :=
    ContDiffAt.comp (x := (0 : ℝ)) (g := B.rate) (f := fun r : ℝ => (r : ℂ))
      (by simpa using B.smooth_rate) hC
  have ha : ContDiffAt ℝ ∞ a 0 :=
    ContDiffAt.comp (x := (0 : ℝ)) (g := fun k => (‖inclC (B.vec k)‖^2)⁻¹)
      (f := fun r : ℝ => (r : ℂ)) (by simpa using tilted_branch_amplitude_smooth B) hC
  have h₈ := branch_even_taylor_average hf (hv.mono fun _ h => h.1) 8
  have h₆ := branch_even_taylor_average ha (hv.mono fun _ h => h.2) 6
  have hf₀ : f 0 = 0 := by simpa [f] using B.rate_zero
  have ha₀ : a 0 = 1 := by
    simp only [a, Complex.ofReal_zero, B.vec_zero, ← branchOne_eq, branchOne_incl,
      mode_oneC_norm, one_pow, inv_one]
  obtain ⟨S,hS,hsub⟩ := Metric.mem_nhds_iff.mp (h₈.and h₆)
  let C := 1 + |branchTaylorCoefficient f 8| + |branchTaylorCoefficient a 6|
  refine ⟨min R S, C, lt_min hR hS, by dsimp [C]; positivity, ?_⟩
  intro k hk
  let r : ℝ := ‖k‖
  have hn : ‖(r : ℂ)‖ = ‖k‖ := by rw [hc, abs_of_nonneg (norm_nonneg _)]
  have hEq := hRAD k (r : ℂ) (hk.trans_le (min_le_left _ _)) hn.symm
  have hmem : r ∈ Metric.ball 0 S := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg k)]
    exact hk.trans_le (min_le_right _ _)
  obtain ⟨h1,h2⟩ := hsub hmem
  rw [branchTaylor_average_eight, hf₀, zero_add, abs_of_nonneg (norm_nonneg k)] at h1
  rw [branchTaylor_average_six, ha₀, abs_of_nonneg (norm_nonneg k)] at h2
  have h1' := (abs_add_le (f r - (branchTaylorCoefficient f 2 * r^2 +
    branchTaylorCoefficient f 4 * r^4 + branchTaylorCoefficient f 6 * r^6 +
    branchTaylorCoefficient f 8 * r^8)) (branchTaylorCoefficient f 8 * r^8)).trans
      (add_le_add h1 le_rfl)
  have h2' := (abs_add_le (a r - (1 + branchTaylorCoefficient a 2 * r^2 +
    branchTaylorCoefficient a 4 * r^4 + branchTaylorCoefficient a 6 * r^6))
    (branchTaylorCoefficient a 6 * r^6)).trans (add_le_add h2 le_rfl)
  rw [abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg k) _)] at h1' h2'
  rw [hEq.1, hEq.2]
  change |f r - _| ≤ _ ∧ |a r - _| ≤ _
  constructor
  · convert h1'.trans (show r^8 + |branchTaylorCoefficient f 8| * r^8 ≤ C * r^8 from by
      dsimp [C]; nlinarith [mul_nonneg (abs_nonneg (branchTaylorCoefficient a 6)) (pow_nonneg (norm_nonneg k) 8)]) using 1
    congr 1
    unfold tiltedRateCoefficient
    ring
  · convert h2'.trans (show r^6 + |branchTaylorCoefficient a 6| * r^6 ≤ C * r^6 from by
      dsimp [C]; nlinarith [mul_nonneg (abs_nonneg (branchTaylorCoefficient f 8)) (pow_nonneg (norm_nonneg k) 6)]) using 1
    congr 1
    unfold tiltedAmplitudeCoefficient
    ring

end Taylor

section Jet

variable {E : Type*} {Fj : Type*} {Gj : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Fj] [NormedSpace ℝ Fj] [NormedAddCommGroup Gj] [NormedSpace ℝ Gj]

/-- Second-order jet at the origin with a little-o remainder. -/
private def BranchJet (f : ℝ → E) (a b c : E) : Prop :=
  (fun r : ℝ => f r - (a + r • b + r ^ 2 • c)) =o[𝓝 0] (fun r : ℝ => r ^ 2)

private theorem branchJet_congr {f g : ℝ → E} {a b c : E} (h : f =ᶠ[𝓝 0] g)
    (hf : BranchJet f a b c) : BranchJet g a b c := by
  unfold BranchJet at *
  refine hf.congr' ?_ EventuallyEq.rfl
  filter_upwards [h] with r hr
  rw [hr]

private theorem branchJet_clm (L : E →L[ℝ] Fj) {f : ℝ → E} {a b c : E}
    (hf : BranchJet f a b c) : BranchJet (fun r => L (f r)) (L a) (L b) (L c) := by
  unfold BranchJet at *
  refine ((L.isBigO_comp _ (𝓝 (0 : ℝ))).trans_isLittleO hf).congr'
    (Eventually.of_forall fun r => ?_) EventuallyEq.rfl
  simp only [map_sub, map_add, map_smul]

private theorem branchJet_add {f g : ℝ → E} {a b c a' b' c' : E}
    (hf : BranchJet f a b c) (hg : BranchJet g a' b' c') :
    BranchJet (fun r => f r + g r) (a + a') (b + b') (c + c') := by
  unfold BranchJet at *
  refine (hf.add hg).congr' (Eventually.of_forall fun r => ?_) EventuallyEq.rfl
  simp only [smul_add]
  abel

private theorem branchJet_sub {f g : ℝ → E} {a b c a' b' c' : E}
    (hf : BranchJet f a b c) (hg : BranchJet g a' b' c') :
    BranchJet (fun r => f r - g r) (a - a') (b - b') (c - c') := by
  unfold BranchJet at *
  refine (hf.sub hg).congr' (Eventually.of_forall fun r => ?_) EventuallyEq.rfl
  simp only [smul_sub]
  abel

private theorem branchJet_const (a : E) : BranchJet (fun _ => a) a 0 0 := by
  unfold BranchJet
  simp

private theorem branchJet_id : BranchJet (fun r : ℝ => r) 0 1 0 := by
  unfold BranchJet
  simp

private theorem branchJet_sq : BranchJet (fun r : ℝ => r ^ 2) 0 0 1 := by
  unfold BranchJet
  simp

private theorem branchJet_poly (a b c : E) :
    BranchJet (fun r : ℝ => a + r • b + r ^ 2 • c) a b c := by
  unfold BranchJet
  simp

private theorem branch_bilin_small (Bm : E →L[ℝ] Fj →L[ℝ] Gj) {p : ℝ → E} {q : ℝ → Fj}
    (hp : p =O[𝓝 0] (fun _ => (1 : ℝ))) (hq : q =o[𝓝 0] (fun r : ℝ => r ^ 2)) :
    (fun r => Bm (p r) (q r)) =o[𝓝 0] (fun r : ℝ => r ^ 2) := by
  have h1 := (Bm.isBoundedBilinearMap).isBigO_comp (g := p) (h := q) (l := 𝓝 (0 : ℝ))
  have h2 : (fun r => ‖p r‖ * ‖q r‖) =o[𝓝 0] (fun r : ℝ => (1 : ℝ) * r ^ 2) :=
    hp.norm_left.mul_isLittleO hq.norm_left
  simpa using h1.trans_isLittleO h2

private theorem branchJet_bounded {f : ℝ → E} {a b c : E} (hf : BranchJet f a b c) :
    f =O[𝓝 0] (fun _ => (1 : ℝ)) := by
  have hP : Continuous (fun r : ℝ => a + r • b + r ^ 2 • c) := by fun_prop
  have hs : Tendsto (fun r : ℝ => r ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  have he : (fun r => f r - (a + r • b + r ^ 2 • c)) =O[𝓝 0] (fun _ => (1 : ℝ)) :=
    hf.isBigO.trans (hs.isBigO_one (F := ℝ))
  have hp : (fun r : ℝ => a + r • b + r ^ 2 • c) =O[𝓝 0] (fun _ => (1 : ℝ)) :=
    (hP.tendsto 0).isBigO_one (F := ℝ)
  simpa using he.add hp

private theorem branchJet_bilin (Bm : E →L[ℝ] Fj →L[ℝ] Gj) {f : ℝ → E} {g : ℝ → Fj}
    {a b c : E} {a' b' c' : Fj} (hf : BranchJet f a b c) (hg : BranchJet g a' b' c') :
    BranchJet (fun r => Bm (f r) (g r)) (Bm a a') (Bm a b' + Bm b a')
      (Bm a c' + Bm b b' + Bm c a') := by
  let P := fun r : ℝ => a + r • b + r ^ 2 • c
  let Q := fun r : ℝ => a' + r • b' + r ^ 2 • c'
  let e := fun r => f r - P r
  let e' := fun r => g r - Q r
  have hP : P =O[𝓝 0] (fun _ => (1 : ℝ)) :=
    ((show Continuous P by fun_prop).tendsto 0).isBigO_one (F := ℝ)
  have hQ : Q =O[𝓝 0] (fun _ => (1 : ℝ)) :=
    ((show Continuous Q by fun_prop).tendsto 0).isBigO_one (F := ℝ)
  have he : e =o[𝓝 0] (fun r : ℝ => r ^ 2) := hf
  have he' : e' =o[𝓝 0] (fun r : ℝ => r ^ 2) := hg
  have heO : e =O[𝓝 0] (fun _ => (1 : ℝ)) := by
    have hs : Tendsto (fun r : ℝ => r ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow 2).tendsto (0 : ℝ)
    exact he.isBigO.trans (hs.isBigO_one (F := ℝ))
  have h3 : (fun r : ℝ => r ^ 3 • (Bm b c' + Bm c b') + r ^ 4 • Bm c c') =o[𝓝 0]
      (fun r : ℝ => r ^ 2) := by
    have h₃ : (fun r : ℝ => r ^ 3) =o[𝓝 0] (fun r : ℝ => r ^ 2) :=
      Asymptotics.isLittleO_pow_pow (by norm_num)
    have h₄ : (fun r : ℝ => r ^ 4) =o[𝓝 0] (fun r : ℝ => r ^ 2) :=
      Asymptotics.isLittleO_pow_pow (by norm_num)
    have k₃ : (fun r : ℝ => r ^ 3 • (Bm b c' + Bm c b')) =O[𝓝 0] (fun r : ℝ => r ^ 3) :=
      Asymptotics.IsBigO.of_bound ‖Bm b c' + Bm c b'‖
        (Eventually.of_forall fun r => by rw [norm_smul, mul_comm])
    have k₄ : (fun r : ℝ => r ^ 4 • Bm c c') =O[𝓝 0] (fun r : ℝ => r ^ 4) :=
      Asymptotics.IsBigO.of_bound ‖Bm c c'‖
        (Eventually.of_forall fun r => by rw [norm_smul, mul_comm])
    exact (k₃.trans_isLittleO h₃).add (k₄.trans_isLittleO h₄)
  have hsum := ((h3.add (branch_bilin_small Bm hP he')).add
    (branch_bilin_small Bm.flip hQ he)).add (branch_bilin_small Bm heO he')
  unfold BranchJet
  refine hsum.congr' (Eventually.of_forall fun r => ?_) EventuallyEq.rfl
  have hf' : f r = P r + e r := by simp [e]
  have hg' : g r = Q r + e' r := by simp [e']
  simp only [ContinuousLinearMap.flip_apply]
  rw [hf', hg']
  simp only [P, Q, map_add, map_smul, add_apply,
    smul_apply, smul_add, smul_smul]
  module

private theorem branch_cancel {g : ℝ → E} {k : ℝ → ℝ}
    (h : (fun r => r • g r) =o[𝓝[≠] 0] (fun r => r * k r)) : g =o[𝓝[≠] 0] k := by
  rw [Asymptotics.isLittleO_iff] at h ⊢
  intro ε hε
  filter_upwards [h hε, self_mem_nhdsWithin] with r hr hne
  have hr0 : r ≠ 0 := hne
  rw [norm_smul, norm_mul, mul_left_comm] at hr
  exact le_of_mul_le_mul_left hr (norm_pos_iff.mpr hr0)

private theorem branchJet_zero {a b c : E}
    (h : (fun r : ℝ => a + r • b + r ^ 2 • c) =o[𝓝 0] (fun r : ℝ => r ^ 2)) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hs : Tendsto (fun r : ℝ => r ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  have ha : a = 0 := by
    have h1 := h.trans_tendsto hs
    have h2 := (show Continuous (fun r : ℝ => a + r • b + r ^ 2 • c) by fun_prop).tendsto 0
    simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h2
    exact tendsto_nhds_unique h2 h1
  subst ha
  have h' : (fun r : ℝ => r • (b + r • c)) =o[𝓝[≠] 0] (fun r : ℝ => r * r) := by
    refine (h.mono nhdsWithin_le_nhds).congr' (Eventually.of_forall fun r => ?_)
      (Eventually.of_forall fun r => ?_)
    · simp only [zero_add, smul_add, smul_smul, pow_two]
    · simp only [pow_two]
  have hb := branch_cancel (g := fun r => b + r • c) (k := fun r => r) h'
  have hid : Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0))
  have hbt := hb.trans_tendsto hid
  have hbt' : Tendsto (fun r : ℝ => b + r • c) (𝓝[≠] 0) (𝓝 b) := by
    have := (show Continuous (fun r : ℝ => b + r • c) by fun_prop).tendsto 0
    simp only [zero_smul, add_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hb0 : b = 0 := tendsto_nhds_unique hbt' hbt
  subst hb0
  have h'' : (fun r : ℝ => r • c) =o[𝓝[≠] 0] (fun r : ℝ => r * 1) :=
    hb.congr' (Eventually.of_forall fun r => by simp) (Eventually.of_forall fun r => by simp)
  have hc := branch_cancel (g := fun _ => c) (k := fun _ => 1) h''
  have hct : Tendsto (fun _ : ℝ => c) (𝓝[≠] 0) (𝓝 0) := (Asymptotics.isLittleO_one_iff ℝ).mp hc
  exact ⟨rfl, rfl, tendsto_nhds_unique tendsto_const_nhds hct⟩

private theorem branchJet_unique {f : ℝ → E} {a b c a' b' c' : E}
    (hf : BranchJet f a b c) (hf' : BranchJet f a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h := hf'.sub hf
  have h0 := branchJet_zero (a := a - a') (b := b - b') (c := c - c')
    (h.congr' (Eventually.of_forall fun r => by simp only [smul_sub]; abel)
      EventuallyEq.rfl)
  exact ⟨sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2.1, sub_eq_zero.mp h0.2.2⟩

private theorem branchJet_of_contDiffAt [CompleteSpace E] {f : ℝ → E}
    (hf : ContDiffAt ℝ ∞ f 0) :
    BranchJet f (f 0) (deriv f 0) ((1 / 2 : ℝ) • iteratedDeriv 2 f 0) := by
  obtain ⟨s,hs,hcont⟩ := hf.contDiffOn (m := ((2 : ℕ) : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hs
  have hball := Metric.ball_mem_nhds (0 : ℝ) hδ
  have h0 : (0 : ℝ) ∈ Metric.ball 0 δ := Metric.mem_ball_self hδ
  have hT := taylor_isLittleO (convex_ball (0 : ℝ) δ) h0 (hcont.mono hsub)
  rw [nhdsWithin_eq_nhds.2 hball] at hT
  unfold BranchJet
  refine hT.congr' (Eventually.of_forall fun r => ?_) (Eventually.of_forall fun r => by simp)
  dsimp only
  rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0, sub_zero, iteratedDeriv_zero,
    iteratedDeriv_one, Nat.factorial, Nat.cast_one, pow_zero, pow_one, inv_one, one_mul,
    one_smul, smul_smul]
  congr 1
  norm_num
  rw [mul_comm]

/-- Inverse of a jet starting at one. -/
private theorem branchJet_inv {n : ℝ → ℝ} {c : ℝ} (hn : BranchJet n 1 0 c) :
    BranchJet (fun r => (n r)⁻¹) 1 0 (-c) := by
  have hs : Tendsto (fun r : ℝ => r ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  have hm := branchJet_bilin (ContinuousLinearMap.mul ℝ ℝ) hn (branchJet_poly (1 : ℝ) 0 (-c))
  unfold BranchJet at hm
  have hm' : (fun r => n r * (1 - c * r ^ 2) - 1) =o[𝓝 0] (fun r : ℝ => r ^ 2) :=
    hm.congr' (Eventually.of_forall fun r => by
      simp only [ContinuousLinearMap.mul_apply', smul_eq_mul]; ring) EventuallyEq.rfl
  have hn1 : Tendsto n (𝓝 0) (𝓝 1) := by
    have h1 := (show BranchJet n 1 0 c from hn).trans_tendsto hs
    have h2 := (show Continuous (fun r : ℝ => (1 : ℝ) + r • (0 : ℝ) + r ^ 2 • c) by
      fun_prop).tendsto 0
    simpa using h1.add h2
  have hinv : Tendsto (fun r => (n r)⁻¹) (𝓝 0) (𝓝 1) := by
    simpa using hn1.inv₀ one_ne_zero
  have hne : ∀ᶠ r in 𝓝 (0 : ℝ), n r ≠ 0 := hn1.eventually (eventually_ne_nhds one_ne_zero)
  have hp := ((hinv.isBigO_one (F := ℝ)).mul_isLittleO hm').neg_left
  unfold BranchJet
  refine hp.congr' ?_ (Eventually.of_forall fun r => by simp)
  filter_upwards [hne] with r hr
  field_simp
  ring

end Jet

section Identification

open private modeOne_common mode_mean_parts from Ginibre.Fluct.T2TiltedMode
open private shiftCLM shiftCLM_apply inclC_ae packLp packLp_ae from Ginibre.Fluct.T2PartialFourierGraph
open private realGrad_inner complex_inner_re_comm from Ginibre.Fluct.T2FibreOperator

private theorem branchJet_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a b c a' b' c' : E} (hfg : f = g) (ha : a = a') (hb : b = b')
    (hc : c = c') (h : BranchJet f a b c) : BranchJet g a' b' c' := by
  subst hfg ha hb hc
  exact h

/-- Real part of the horizontal linear coefficient, as a functional of the
second slot. -/
private def branchH (j : CD) : CD →L[ℝ] ℝ :=
  (fixedForm 0 1).flip j - (fixedForm 0 0).flip j -
    (1 / 2 : ℝ) • ((innerSL ℝ (inclC j)).comp inclFieldCLM)

private theorem branchH_apply (j v : CD) : branchH j v = (modeHorizontalLinear j v).re := by
  have h1 : fixedForm 0 1 v j = (fibreEnergy 1 j v).re := by rw [fixedForm_apply]; simp
  have h0 : fixedForm 0 0 v j = (fibreEnergy 0 j v).re := by rw [fixedForm_apply]; simp
  have hi : inner ℝ (inclC j) (inclC v) = (inner ℂ (inclC j) (inclC v)).re := realCV_inner _ _
  have hh := mode_horizontal_energy 1 j v
  rw [Complex.ofReal_one] at hh
  change fixedForm 0 1 v j - fixedForm 0 0 v j - (1 / 2 : ℝ) * inner ℝ (inclC j) (inclC v) = _
  rw [h1, h0, hi, hh]
  simp only [Complex.add_re, Complex.re_ofReal_mul, one_mul]
  ring

private def branchS (x y : CD) : ℝ :=
  ∫ η, (RF.incl x.ofLp.1 η * (common y.ofLp.2 η).re -
    RF.incl x.ofLp.2 η * (common y.ofLp.1 η).re) ∂ν

private theorem branch_shift_common (x y : CD) :
    inner ℝ (shiftedFieldCLM 1 x) (commonFieldCLM y) = branchS x y := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(shiftCLM 1).coeFn_compLpL (p := 2) (μ := ν) (inclC x), inclC_ae x,
    packLp_ae ν (common x.ofLp.1) (common x.ofLp.2),
    packLp_ae ν (common y.ofLp.1) (common y.ofLp.2)] with η h1 h2 _ h3
  change inner ℝ ((shiftCLM 1).compLpL 2 ν (inclC x) η)
    (packLp ν (common y.ofLp.1, common y.ofLp.2) η) = _
  rw [h1, h3, h2, shiftCLM_apply, realGrad_inner]
  simp [freqShift, packGrad, valueC, PiLp.inner_apply, Fin.sum_univ_two, Complex.mul_re,
    Complex.mul_im]
  ring

private theorem branchH_S (j v : CD) :
    branchH j v = -(1 / 2) * (branchS j v + branchS v j) := by
  have a : (inner ℂ (shiftedFieldCLM 1 j) (commonFieldCLM v)).re = branchS j v := by
    rw [← realSlot_inner]; exact branch_shift_common j v
  have b : (inner ℂ (commonFieldCLM j) (shiftedFieldCLM 1 v)).re = branchS v j := by
    rw [complex_inner_re_comm, ← realSlot_inner]; exact branch_shift_common v j
  rw [branchH_apply, modeHorizontalLinear, Complex.mul_re, Complex.add_re, Complex.add_im, a, b]
  norm_num

private theorem branch_incl_zero_ae : ⇑(RF.incl (0 : D)) =ᵐ[ν] 0 := by
  rw [map_zero]; exact Lp.coeFn_zero _ _ _

private theorem branch_common_one_ae : ⇑(common modeOne) =ᵐ[ν] 0 := by
  rw [modeOne_common]; exact Lp.coeFn_zero _ _ _

private theorem branch_incl_one_ae : ⇑(RF.incl modeOne) =ᵐ[ν] fun _ => (1 : ℝ) := by
  rw [modeOne_value]; exact Lp.coeFn_const 2 ν (1 : ℝ)

private def commonMean (x : D) : ℝ := ∫ η, (common x η).re ∂ν

private theorem branchS_A (x : D) : branchS (WithLp.toLp 2 (x, 0)) branchOne = 0 := by
  rw [branchOne_eq, branchS]
  apply integral_eq_zero_of_ae
  filter_upwards with η
  simp

private theorem branchS_B (x : D) : branchS branchOne (WithLp.toLp 2 (x, 0)) = 0 := by
  rw [branchOne_eq, branchS]
  apply integral_eq_zero_of_ae
  filter_upwards with η
  simp

private theorem branchS_C (x : D) : branchS (WithLp.toLp 2 (0, x)) branchOne = 0 := by
  rw [branchOne_eq, branchS]
  apply integral_eq_zero_of_ae
  filter_upwards [branch_common_one_ae] with η h3
  simp [h3]

private theorem branchS_D (x : D) : branchS branchOne (WithLp.toLp 2 (0, x)) = commonMean x := by
  rw [branchOne_eq, branchS, commonMean]
  apply integral_congr_ae
  filter_upwards [branch_incl_one_ae] with η h1
  simp [h1]

private theorem branchS_E (x y : D) :
    branchS (WithLp.toLp 2 (0, x)) (WithLp.toLp 2 (0, y)) = 0 := by
  rw [branchS]
  apply integral_eq_zero_of_ae
  filter_upwards with η
  simp

private theorem branchH_one_one : branchH branchOne branchOne = 0 := by
  have h := branchS_A modeOne
  rw [← branchOne_eq] at h
  rw [branchH_S, h]
  ring

private theorem branchH_real_one (x : D) : branchH (WithLp.toLp 2 (x, 0)) branchOne = 0 := by
  rw [branchH_S, branchS_A, branchS_B]; ring

private theorem branchH_imag_one (x : D) :
    branchH (WithLp.toLp 2 (0, x)) branchOne = -(1 / 2) * commonMean x := by
  rw [branchH_S, branchS_C, branchS_D]; ring

private theorem branchH_one_imag (x : D) :
    branchH branchOne (WithLp.toLp 2 (0, x)) = -(1 / 2) * commonMean x := by
  rw [branchH_S, branchS_C, branchS_D]; ring

private theorem branchH_imag_imag (x y : D) :
    branchH (WithLp.toLp 2 (0, x)) (WithLp.toLp 2 (0, y)) = 0 := by
  rw [branchH_S, branchS_E, branchS_E]; ring

private theorem branch_force_one (x : D) :
    inner ℝ (force 1) (RF.incl x) = (1 / 2) * commonMean x := by
  rw [Ginibre.Dyn.RelativeForm.force_pairing, commonMean, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 ν (1 : ℂ)] with η h
  rw [h]
  simp [Complex.inner]

private theorem branch_force_zero (x : D) : inner ℝ (force 0) (RF.incl x) = 0 := by
  rw [Ginibre.Dyn.RelativeForm.force_pairing, map_zero, inner_zero_left, mul_zero]

private theorem branch_meanValue_zero : meanValue (0 : D) = 0 :=
  integral_eq_zero_of_ae branch_incl_zero_ae

private theorem branch_poisson_zero (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) (a : D)
    (hm : meanValue a = 0) (he : ∀ x : D, RF.energy x a = 0) : a = 0 := by
  obtain ⟨z, _, huniq⟩ := mode_poisson_of_intrinsic hP5 0
  have h1 : Poisson 0 a := ⟨hm, fun j => by rw [RF.energy_symm, he, branch_force_zero]⟩
  have h0 : Poisson 0 0 := ⟨branch_meanValue_zero, fun j => by
    rw [branch_force_zero, map_zero, LinearMap.zero_apply]⟩
  exact (huniq a h1).trans (huniq 0 h0).symm

private theorem branch_mean_zero {v : CD} (h : branchMean v = 0) :
    meanValue v.ofLp.1 = 0 ∧ meanValue v.ofLp.2 = 0 := by
  rw [branchMean_apply, mode_mean_parts] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  exact ⟨h1, h2⟩

private theorem branch_fixed_one (v : CD) : fixedForm 0 0 v branchOne = 0 := by
  rw [fixedForm_apply, fibreEnergy_zero, branchOne_eq]
  simp [modeOne_energy_left]

private theorem branch_fixed_real (v : CD) (x : D) :
    fixedForm 0 0 v (WithLp.toLp 2 (x, 0)) = RF.energy x v.ofLp.1 := by
  rw [fixedForm_apply, fibreEnergy_zero]
  simp

private theorem branch_fixed_imag (v : CD) (x : D) :
    fixedForm 0 0 v (WithLp.toLp 2 (0, x)) = RF.energy x v.ofLp.2 := by
  rw [fixedForm_apply, fibreEnergy_zero]
  simp

private theorem branch_incl_one_inner (v : CD) :
    inner ℝ (inclC branchOne) (inclC v) = (branchMean v).re := by
  rw [branchOne_incl, realCV_inner, branchMean_apply]

private theorem branch_imag_one_inner (x : D) :
    inner ℝ (inclC (WithLp.toLp 2 (0, x))) (inclC branchOne) = 0 := by
  rw [realCV_inner, fibreIncl_inner, branchOne_eq]
  simp

private theorem branch_imag_norm (x : D) :
    inner ℝ (inclC (WithLp.toLp 2 (0, x))) (inclC (WithLp.toLp 2 (0, x))) = ‖RF.incl x‖ ^ 2 := by
  rw [realCV_inner, fibreIncl_inner]
  simp
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem branch_real_eigen (r : ℝ) (v : CD) (l : ℝ)
    (h : ∀ j : CD, fibreEnergy (r : ℂ) j v = (l : ℂ) * inner ℂ (inclC j) (inclC v)) (j : CD) :
    fixedForm 0 0 v j + r * branchH j v + r ^ 2 / 2 * inner ℝ (inclC j) (inclC v) -
      l * inner ℝ (inclC j) (inclC v) = 0 := by
  have hh := congrArg Complex.re (h j)
  rw [mode_horizontal_energy] at hh
  rw [fixedForm_apply, branchH_apply, realCV_inner]
  simp only [Complex.add_re, Complex.re_ofReal_mul, zero_mul, zero_add] at hh ⊢
  linarith

private theorem branch_d {u : D} (hu : Poisson 1 u) : d = 1 - 2 * RF.energy u u := by
  show Ginibre.Static.DS0.dCoef = _
  rw [← Ginibre.Dyn.PalmVarianceCoefficient.dDir_eq_dCoef 1 (by simp),
    Ginibre.Dyn.PalmVarianceCoefficient.dDir_unit 1 (by simp),
    ← squareRootValue_eq_zeta_of_poisson hu,
    Ginibre.Dyn.PalmVarianceCoefficient.squareRootValue_norm_sq]

end Identification

section Expansion

/-- The second-order jet of the actual branch on the horizontal line, with the
pinned Poisson corrector, and the quadratic Taylor coefficients of the
eigenvalue and of the reciprocal squared value norm. -/
private theorem branch_jet_data (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) (B : TiltedLocalBranch)
    {u : D} (hu : Poisson 1 u) :
    ∃ q : D, BranchJet (fun r : ℝ => B.vec (r : ℂ)) (WithLp.toLp 2 (modeOne, 0))
        (WithLp.toLp 2 (0, u)) (WithLp.toLp 2 (q, 0)) ∧
      tiltedRateCoefficient B 2 = d / 2 ∧ tiltedAmplitudeCoefficient B 2 = -c := by
  let φ := fun r : ℝ => B.vec (r : ℂ)
  let lam := fun r : ℝ => B.rate (r : ℂ)
  have hC : ContDiffAt ℝ ∞ (fun r : ℝ => (r : ℂ)) 0 := Complex.ofRealCLM.contDiff.contDiffAt
  have hφs : ContDiffAt ℝ ∞ φ 0 :=
    ContDiffAt.comp (x := (0 : ℝ)) (g := B.vec) (f := fun r : ℝ => (r : ℂ))
      (by simpa using B.smooth_vec) hC
  have hφ0 : φ 0 = branchOne := by simp [φ, B.vec_zero, branchOne_eq]
  have hφ : BranchJet φ branchOne (deriv φ 0) ((1 / 2 : ℝ) • iteratedDeriv 2 φ 0) := by
    have h := branchJet_of_contDiffAt hφs
    rwa [hφ0] at h
  set v1 := deriv φ 0 with hv1def
  set w := (1 / 2 : ℝ) • iteratedDeriv 2 φ 0 with hwdef
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  have hev := ht.eventually B.eigen
  -- the mean constraint
  have hmean : (fun _ : ℝ => (1 : ℂ)) =ᶠ[𝓝 0] fun r => branchMean (φ r) :=
    hev.mono fun r h => by
      change (1 : ℂ) = branchMean (B.vec (r : ℂ))
      rw [branchMean_apply, mode_mean_pairing]
      exact h.1.symm
  obtain ⟨-, hm1, hm2⟩ := branchJet_unique (branchJet_clm branchMean hφ)
    (branchJet_congr hmean (branchJet_const (1 : ℂ)))
  -- the real eigen-equations
  have hG (j : CD) : ∀ᶠ r in 𝓝 (0 : ℝ), fixedForm 0 0 (φ r) j + r * branchH j (φ r) +
      r ^ 2 / 2 * inner ℝ (inclC j) (inclC (φ r)) -
        lam r * inner ℝ (inclC j) (inclC (φ r)) = 0 :=
    hev.mono fun r h => branch_real_eigen r (φ r) (lam r) h.2 j
  have hlamEq : (fun r : ℝ => r * branchH branchOne (φ r) + r ^ 2 / 2) =ᶠ[𝓝 0] lam := by
    filter_upwards [hG branchOne, hev] with r h h'
    rw [branch_fixed_one, branch_incl_one_inner] at h
    have hm : branchMean (φ r) = 1 := by
      change branchMean (B.vec (r : ℂ)) = 1
      rw [branchMean_apply, mode_mean_pairing]
      exact h'.1
    rw [hm, Complex.one_re] at h
    linarith
  have hlamJ : BranchJet lam 0 0 (branchH branchOne v1 + 1 / 2) := by
    have h1 := branchJet_bilin (ContinuousLinearMap.mul ℝ ℝ) branchJet_id
      (branchJet_clm (branchH branchOne) hφ)
    have h2 := branchJet_add h1 (branchJet_poly (0 : ℝ) 0 (1 / 2))
    have hfe : (fun r => (ContinuousLinearMap.mul ℝ ℝ) r (branchH branchOne (φ r)) +
        ((0 : ℝ) + r • (0 : ℝ) + r ^ 2 • (1 / 2 : ℝ))) =ᶠ[𝓝 0]
        (fun r : ℝ => r * branchH branchOne (φ r) + r ^ 2 / 2) :=
      Eventually.of_forall fun r => by
        simp only [ContinuousLinearMap.mul_apply', smul_eq_mul]; ring
    have h3 := branchJet_congr (g := lam) (hfe.trans hlamEq) h2
    refine branchJet_eq rfl ?_ ?_ ?_ h3 <;> simp [branchH_one_one]
  -- coefficient identities for every test vector
  have hcoef (j : CD) :
      fixedForm 0 0 v1 j + branchH j branchOne = 0 ∧
      fixedForm 0 0 w j + branchH j v1 -
        branchH branchOne v1 * inner ℝ (inclC j) (inclC branchOne) = 0 := by
    let Ij : CD →L[ℝ] ℝ := (innerSL ℝ (inclC j)).comp inclFieldCLM
    have JF := branchJet_clm ((fixedForm 0 0).flip j) hφ
    have JH := branchJet_bilin (ContinuousLinearMap.mul ℝ ℝ) branchJet_id
      (branchJet_clm (branchH j) hφ)
    have JI := branchJet_clm Ij hφ
    have JQ := branchJet_bilin (ContinuousLinearMap.mul ℝ ℝ) (branchJet_poly (0 : ℝ) 0 (1 / 2)) JI
    have JL := branchJet_bilin (ContinuousLinearMap.mul ℝ ℝ) hlamJ JI
    have J := branchJet_sub (branchJet_add (branchJet_add JF JH) JQ) JL
    have hz : (fun r => (fixedForm 0 0).flip j (φ r) +
        (ContinuousLinearMap.mul ℝ ℝ) r (branchH j (φ r)) +
        (ContinuousLinearMap.mul ℝ ℝ) ((0 : ℝ) + r • (0 : ℝ) + r ^ 2 • (1 / 2 : ℝ)) (Ij (φ r)) -
        (ContinuousLinearMap.mul ℝ ℝ) (lam r) (Ij (φ r))) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [hG j] with r h
      simp only [ContinuousLinearMap.mul_apply', smul_eq_mul, ContinuousLinearMap.flip_apply,
        Ij, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      have hI : inner ℝ (inclC j) (inclFieldCLM (φ r)) = inner ℝ (inclC j) (inclC (φ r)) := rfl
      rw [hI]
      linear_combination h
    obtain ⟨-, h1, h2⟩ := branchJet_unique (branchJet_congr hz J) (branchJet_const (0 : ℝ))
    simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply,
      Ij, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h1 h2
    have hI : inner ℝ (inclC j) (inclFieldCLM branchOne) =
        inner ℝ (inclC j) (inclC branchOne) := rfl
    constructor
    · linarith
    · rw [hI] at h2
      linarith
  -- the first-order term is the imaginary Poisson corrector
  have hv1 : v1 = WithLp.toLp 2 (0, u) := by
    obtain ⟨ma, mb⟩ := branch_mean_zero hm1
    have ha : v1.ofLp.1 = 0 := by
      apply branch_poisson_zero hP5 _ ma
      intro x
      have h := (hcoef (WithLp.toLp 2 (x, 0))).1
      rwa [branch_fixed_real, branchH_real_one, add_zero] at h
    have hb : v1.ofLp.2 = u := by
      obtain ⟨z, _, huniq⟩ := mode_poisson_of_intrinsic hP5 1
      have hP : Poisson 1 v1.ofLp.2 := by
        refine ⟨mb, fun x => ?_⟩
        have h := (hcoef (WithLp.toLp 2 (0, x))).1
        rw [branch_fixed_imag, branchH_imag_one] at h
        rw [RF.energy_symm, branch_force_one]
        linarith
      exact (huniq _ hP).trans (huniq _ hu).symm
    apply WithLp.ofLp_injective
    exact Prod.ext ha hb
  -- the quadratic term is real
  have hw2 : w.ofLp.2 = 0 := by
    obtain ⟨_, mb⟩ := branch_mean_zero hm2
    apply branch_poisson_zero hP5 _ mb
    intro x
    have h := (hcoef (WithLp.toLp 2 (0, x))).2
    rwa [branch_fixed_imag, hv1, branchH_imag_imag, branch_imag_one_inner, mul_zero,
      add_zero, sub_zero] at h
  have hw : w = WithLp.toLp 2 (w.ofLp.1, 0) := by
    apply WithLp.ofLp_injective
    exact Prod.ext rfl hw2
  refine ⟨w.ofLp.1, ?_, ?_, ?_⟩
  · exact branchJet_eq rfl branchOne_eq hv1 hw hφ
  · -- the quadratic eigenvalue coefficient
    have hls : ContDiffAt ℝ ∞ lam 0 :=
      ContDiffAt.comp (x := (0 : ℝ)) (g := B.rate) (f := fun r : ℝ => (r : ℂ))
        (by simpa using B.smooth_rate) hC
    obtain ⟨-, -, h2⟩ := branchJet_unique hlamJ (branchJet_of_contDiffAt hls)
    have hH : branchH branchOne v1 = -RF.energy u u := by
      rw [hv1, branchH_one_imag, hu.2 u, branch_force_one]
      ring
    rw [hH, smul_eq_mul] at h2
    rw [tiltedRateCoefficient, branchTaylorCoefficient, branch_d hu]
    change (Nat.factorial 2 : ℝ)⁻¹ * iteratedDeriv 2 lam 0 = _
    norm_num [Nat.factorial] at h2 ⊢
    linarith
  · -- the quadratic coefficient of the reciprocal squared norm
    let n := fun r : ℝ => inner ℝ (inclC (φ r)) (inclC (φ r))
    have Jψ := branchJet_clm inclFieldCLM hφ
    have Jn := branchJet_bilin (innerSL ℝ) Jψ Jψ
    have hmean0 (x : CD) (hx : branchMean x = 0) :
        inner ℝ oneC (inclFieldCLM x) = 0 := by
      change inner ℝ oneC (inclC x) = 0
      rw [realCV_inner, ← branchMean_apply, hx, Complex.zero_re]
    have hn : BranchJet n 1 0 c := by
      refine branchJet_eq rfl ?_ ?_ ?_ Jn
      · change inner ℝ (inclC branchOne) (inclC branchOne) = 1
        rw [branchOne_incl, real_inner_self_eq_norm_sq, mode_oneC_norm, one_pow]
      · change inner ℝ (inclC branchOne) (inclFieldCLM v1) +
          inner ℝ (inclFieldCLM v1) (inclC branchOne) = 0
        rw [branchOne_incl, real_inner_comm oneC (inclFieldCLM v1), hmean0 v1 hm1, add_zero]
      · change inner ℝ (inclC branchOne) (inclFieldCLM w) +
          inner ℝ (inclC v1) (inclC v1) + inner ℝ (inclFieldCLM w) (inclC branchOne) = c
        rw [branchOne_incl, real_inner_comm oneC (inclFieldCLM w), hmean0 w hm2, hv1,
          branch_imag_norm, mode_c_eq_norm_sq_of_intrinsic hP5 hu]
        ring
    have hinv := branchJet_inv hn
    let a := fun r : ℝ => (‖inclC (B.vec (r : ℂ))‖ ^ 2)⁻¹
    have has : ContDiffAt ℝ ∞ a 0 :=
      ContDiffAt.comp (x := (0 : ℝ)) (g := fun k => (‖inclC (B.vec k)‖ ^ 2)⁻¹)
        (f := fun r : ℝ => (r : ℂ)) (by simpa using tilted_branch_amplitude_smooth B) hC
    have hna : (fun r => (n r)⁻¹) = a := by
      funext r
      simp only [n, a, φ, real_inner_self_eq_norm_sq]
    rw [hna] at hinv
    obtain ⟨-, -, h2⟩ := branchJet_unique hinv (branchJet_of_contDiffAt has)
    rw [tiltedAmplitudeCoefficient, branchTaylorCoefficient]
    change (Nat.factorial 2 : ℝ)⁻¹ * iteratedDeriv 2 a 0 = _
    rw [smul_eq_mul] at h2
    norm_num [Nat.factorial] at h2 ⊢
    linarith

/-- The full F2 expansion of the actual normalized branch: the quadratic
coefficients `d/2` and `-c`, the computed quartic and sextic coefficients,
and the graph-norm jet with the pinned Poisson corrector. -/
theorem tilted_mode_construction : TiltedModeConstruction := by
  intro hP5 u hu
  obtain ⟨B⟩ := tilted_local_branch hP5
  obtain ⟨q, hjet, hrate, hamp⟩ := branch_jet_data hP5 B hu
  obtain ⟨R₁, hR₁, he, hrad⟩ := tilted_branch_disk B
  obtain ⟨R₂, C, hR₂, hC, hT⟩ := tilted_branch_taylor B
  refine ⟨⟨B.vec, B.rate, min R₁ R₂, -tiltedRateCoefficient B 4,
    tiltedAmplitudeCoefficient B 4, tiltedRateCoefficient B 6, q⟩,
    lt_min hR₁ hR₂, ?_, ?_, ?_, ⟨C, hC, ?_⟩, ?_⟩
  · change inclC (B.vec 0) = oneC
    rw [B.vec_zero, ← branchOne_eq, branchOne_incl]
  · intro k hk
    have h := he k (hk.trans_le (min_le_left _ _))
    exact ⟨h.1, h.2.1⟩
  · intro k l hk hkl
    obtain ⟨h1, h2⟩ := hrad k l (hk.trans_le (min_le_left _ _)) hkl
    refine ⟨h1, ?_⟩
    change (‖inclC (B.vec k)‖ ^ 2)⁻¹ = (‖inclC (B.vec l)‖ ^ 2)⁻¹
    rw [h2]
  · intro k hk
    obtain ⟨h1, h2⟩ := hT k (hk.trans_le (min_le_right _ _))
    rw [hrate] at h1
    rw [hamp] at h2
    change |B.rate k - (d * ‖k‖ ^ 2 / 2 - -tiltedRateCoefficient B 4 * ‖k‖ ^ 4 +
        tiltedRateCoefficient B 6 * ‖k‖ ^ 6)| ≤ C * ‖k‖ ^ 8 ∧
      |(‖inclC (B.vec k)‖ ^ 2)⁻¹ - (1 - c * ‖k‖ ^ 2 +
        tiltedAmplitudeCoefficient B 4 * ‖k‖ ^ 4)| ≤ C * ‖k‖ ^ 6
    constructor
    · convert h1 using 3
      ring
    · convert h2 using 3
      ring
  · have h := (show BranchJet _ _ _ _ from hjet).norm_left.tendsto_div_nhds_zero
    refine (h.mono_left nhdsWithin_le_nhds).congr (fun r => ?_)
    have hp : (WithLp.toLp 2 (modeOne, (0 : D)) + r • WithLp.toLp 2 ((0 : D), u) +
        r ^ 2 • WithLp.toLp 2 (q, (0 : D)) : CD) =
        WithLp.toLp 2 (modeOne + (r ^ 2 : ℝ) • q, r • u) := by
      apply WithLp.ofLp_injective
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul]
      ext <;> simp [add_comm]
    change ‖B.vec (r : ℂ) - _‖ / r ^ 2 = _
    rw [hp]

/-- Exact joint F2/F3Real existence with only the permitted intrinsic Palm
inequality. -/
theorem tilted_F2_F3Real (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) :
    ∃ (L : ModeData) (u : D), F2 L u ∧ F3Real fibreData L :=
  (mode_joint_target_iff_expansion hP5).mpr (tilted_mode_construction hP5)

end Expansion

end Ginibre.Fluct.T2
