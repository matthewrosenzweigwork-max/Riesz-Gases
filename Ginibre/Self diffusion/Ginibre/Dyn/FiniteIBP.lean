import Ginibre.Dyn.FiniteOrbit
import Ginibre.Dyn.Force

/-! # Finite Palm integration by parts (O4.4, finite `N` part)

Under the shifted orbital law `shiftedFiniteLaw 1 N` (the finite Ginibre Palm law of
`Dyn/FiniteOrbit`), the positive common translation derivative `D` of a bounded `Csector`
test with polynomially counted derivative integrates as

`E_N[⟨e, D g⟩] = 2 E_N[⟨e, b^N⟩ g] + 2 E_N[⟨e, M_N⟩ g]`,

with `b^N = -conj (∑ 1/x_i)` and `M_N = ∑ x_i`. The Gaussian (centre of mass) term vanishes
against bounded local tests as `N → ∞`.
-/

namespace Ginibre.Dyn.FiniteIBP

open MeasureTheory Filter Set Function Matrix Finset ComplexConjugate
open Ginibre.ConfSpace Ginibre.Finite Ginibre.Finite.Gaudin Ginibre.Dyn.FiniteOrbit
open Ginibre.Core
open scoped ENNReal NNReal Topology

noncomputable section

/-! ## Finite statistics -/

/-- The finite pole sum `S^N = ∑ 1/x_i` (Lean's `0⁻¹ = 0`). -/
def finPole {N : ℕ} (x : Fin N → ℂ) : ℂ := ∑ i, (x i)⁻¹

/-- The finite force `b^N = -conj S^N`. -/
def finForce {N : ℕ} (x : Fin N → ℂ) : ℂ := -conj (finPole x)

/-- The centre of mass sum `M_N = ∑ x_i`. -/
def finMass {N : ℕ} (x : Fin N → ℂ) : ℂ := ∑ i, x i

/-! ## The density -/

/-- The real density of `shiftedFiniteLaw s N`. -/
def dens (s N : ℕ) (x : Fin N → ℂ) : ℝ :=
  (N.factorial : ℝ)⁻¹ * ‖(orbitalMatrix s N x).det‖ ^ 2

theorem dens_nonneg (s N : ℕ) (x : Fin N → ℂ) : 0 ≤ dens s N x := by
  unfold dens; positivity

theorem continuous_det_orbital (s N : ℕ) :
    Continuous fun x : Fin N → ℂ => (orbitalMatrix s N x).det := by
  apply Continuous.matrix_det
  refine continuous_matrix fun i j => ?_
  simp only [orbitalMatrix, Matrix.of_apply]
  have : Continuous (phi (s + j.val)) := by
    unfold phi
    fun_prop
  exact this.comp (continuous_apply i)

theorem measurable_dens (s N : ℕ) : Measurable (dens s N) := by
  unfold dens
  exact (measurable_const.mul ((continuous_det_orbital s N).norm.pow 2).measurable)

theorem shiftedFiniteLaw_eq_withDensity (s N : ℕ) :
    shiftedFiniteLaw s N = volume.withDensity (fun x => ENNReal.ofReal (dens s N x)) := by
  ext A hA
  rw [shiftedFiniteLaw_apply s N hA, withDensity_apply _ hA]
  have hf : (0 : ℝ) ≤ (N.factorial : ℝ)⁻¹ := by positivity
  simp_rw [dens, ENNReal.ofReal_mul hf]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_inv_of_pos
    (by exact_mod_cast Nat.factorial_pos N), ENNReal.ofReal_natCast]

theorem integral_shiftedFiniteLaw (s N : ℕ) (h : (Fin N → ℂ) → ℝ) :
    ∫ x, h x ∂shiftedFiniteLaw s N = ∫ x, dens s N x * h x := by
  rw [shiftedFiniteLaw_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (measurable_dens s N).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (dens_nonneg s N _)]

theorem integrable_shiftedFiniteLaw_iff (s N : ℕ) (h : (Fin N → ℂ) → ℝ) :
    Integrable h (shiftedFiniteLaw s N) ↔ Integrable (fun x => dens s N x * h x) := by
  rw [shiftedFiniteLaw_eq_withDensity, integrable_withDensity_iff_integrable_smul'
    (measurable_dens s N).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (dens_nonneg s N _)]

/-! ## The common-translation derivative of the density -/

theorem inner_conj_inv_mul_normSq (e z : ℂ) :
    inner ℝ e (conj z⁻¹) * ‖z‖ ^ 2 = inner ℝ e z := by
  by_cases hz : z = 0
  · simp [hz]
  have hn : (‖z‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have h : conj z⁻¹ = ((‖z‖ ^ 2)⁻¹ : ℝ) • z := by
    rw [Complex.inv_def, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.real_smul,
      Complex.normSq_eq_norm_sq, mul_comm]
  rw [h, real_inner_smul_right]
  field_simp

/-- One particle factor of the density along a common translation. -/
private def factor (x e : ℂ) (t : ℝ) : ℝ := Real.exp (-‖x + t • e‖ ^ 2) * ‖x + t • e‖ ^ 2

private theorem hasDerivAt_factor (x e : ℂ) :
    HasDerivAt (factor x e) (2 * factor x e 0 * (inner ℝ e (conj x⁻¹) - inner ℝ e x)) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hn := hl.norm_sq
  have h : HasDerivAt (factor x e) (Real.exp (-‖x‖ ^ 2) * -(2 * inner ℝ x e) * ‖x‖ ^ 2 +
      Real.exp (-‖x‖ ^ 2) * (2 * inner ℝ x e)) 0 := by
    have h0 := (hn.neg.exp).mul hn
    simp only [zero_smul, add_zero, Pi.neg_apply] at h0
    exact h0
  refine h.congr_deriv ?_
  simp only [factor, zero_smul, add_zero]
  have k := inner_conj_inv_mul_normSq e x
  rw [real_inner_comm e x]
  linear_combination (-2 * Real.exp (-‖x‖ ^ 2)) * k

private theorem dens_line (N : ℕ) (x : Fin N → ℂ) (e : ℂ) (t : ℝ) :
    dens 1 N (x + t • fun _ => e) =
      ((N.factorial : ℝ)⁻¹ * (∏ j : Fin N, cphi (1 + j.val)) ^ 2 * vdm2 x) *
        ∏ i, factor (x i) e t := by
  have hv : vdm2 (x + t • fun _ => e) = vdm2 x := by
    unfold vdm2
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k _ => ?_
    simp
  rw [dens, norm_det_orbital_sq_eq, wt, hv]
  simp only [factor, Finset.prod_mul_distrib, Pi.add_apply, Pi.smul_apply, Nat.mul_one]
  rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
  ring

theorem dens_eq_line (N : ℕ) (x : Fin N → ℂ) (e : ℂ) :
    dens 1 N x = ((N.factorial : ℝ)⁻¹ * (∏ j : Fin N, cphi (1 + j.val)) ^ 2 * vdm2 x) *
        ∏ i, factor (x i) e 0 := by
  rw [← dens_line]; simp

/-- The density derivative along the common translation by `e`. -/
theorem hasLineDerivAt_dens (N : ℕ) (e : ℂ) (x : Fin N → ℂ) :
    HasLineDerivAt ℝ (dens 1 N)
      (2 * dens 1 N x * (inner ℝ e (conj (finPole x)) - inner ℝ e (finMass x))) x
      (fun _ => e) := by
  classical
  unfold HasLineDerivAt
  simp_rw [dens_line N x e]
  have hp := HasDerivAt.finsetProd (u := Finset.univ) (x := (0 : ℝ))
    (f := fun i t => factor (x i) e t) (fun i _ => hasDerivAt_factor (x i) e)
  have h := hp.const_mul ((N.factorial : ℝ)⁻¹ * (∏ j : Fin N, cphi (1 + j.val)) ^ 2 * vdm2 x)
  convert h using 1
  · funext t; simp [Finset.prod_apply]
  · rw [dens_eq_line N x e]
    simp only [smul_eq_mul, finPole, finMass, map_sum, inner_sum]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun j => factor (x j) e 0) (Finset.mem_univ i)]
    ring

/-! ## Moments of the finite Palm law -/

theorem norm_phi_succ_sq (m : ℕ) (z : ℂ) :
    ((m : ℝ) + 1) * ‖phi (m + 1) z‖ ^ 2 = ‖z‖ ^ 2 * ‖phi m z‖ ^ 2 := by
  rw [phi_eq, phi_eq]
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (cphi_pos _)]
  have h1 := cphi_sq (m + 1)
  have h2 := cphi_sq m
  have hf : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have key : ((m : ℝ) + 1) * cphi (m + 1) ^ 2 = cphi m ^ 2 := by
    rw [h1, h2, hf]; field_simp
  calc ((m : ℝ) + 1) * (cphi (m + 1) * Real.exp (-‖z‖ ^ 2 / 2) * ‖z‖ ^ (m + 1)) ^ 2
      = (((m : ℝ) + 1) * cphi (m + 1) ^ 2) * (Real.exp (-‖z‖ ^ 2 / 2)) ^ 2 *
          ‖z‖ ^ (2 * m + 2) := by ring
    _ = ‖z‖ ^ 2 * (cphi m * Real.exp (-‖z‖ ^ 2 / 2) * ‖z‖ ^ m) ^ 2 := by rw [key]; ring

theorem norm_mul_phi_sq_le (m : ℕ) (z : ℂ) :
    ‖z‖ * ‖phi m z‖ ^ 2 ≤ ‖phi m z‖ ^ 2 + ((m : ℝ) + 1) * ‖phi (m + 1) z‖ ^ 2 := by
  rw [norm_phi_succ_sq]
  have h : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]
  nlinarith [sq_nonneg ‖phi m z‖]

theorem norm_inv_mul_phi_succ_sq_le (m : ℕ) (z : ℂ) :
    ‖z⁻¹‖ * ‖phi (m + 1) z‖ ^ 2 ≤ ‖phi m z‖ ^ 2 + ((m : ℝ) + 1) * ‖phi (m + 1) z‖ ^ 2 := by
  refine le_trans ?_ (norm_mul_phi_sq_le m z)
  by_cases hz : z = 0
  · simp [hz]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h := norm_phi_succ_sq m z
  rw [norm_inv]
  have hp : ‖phi (m + 1) z‖ ^ 2 = ‖z‖ ^ 2 * ‖phi m z‖ ^ 2 / ((m : ℝ) + 1) := by
    field_simp; linarith
  rw [hp]
  have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h2 : 0 ≤ ‖z‖ * ‖phi m z‖ ^ 2 := by positivity
  calc ‖z‖⁻¹ * (‖z‖ ^ 2 * ‖phi m z‖ ^ 2 / ((m : ℝ) + 1))
      = (‖z‖ * ‖phi m z‖ ^ 2) / ((m : ℝ) + 1) := by field_simp
    _ ≤ ‖z‖ * ‖phi m z‖ ^ 2 := div_le_self h2 h1

/-- The one-point density of the shifted law at shift one. -/
theorem orbitDensity_one_one (N : ℕ) (p : Fin 1 → ℂ) :
    orbitDensity 1 N 1 p = ENNReal.ofReal (∑ j : Fin N, ‖phi (1 + j.val) (p 0)‖ ^ 2) := by
  rw [orbitDensity, Matrix.det_unique]
  congr 1
  simp only [Matrix.of_apply, Korbit, Complex.re_sum, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rfl

theorem lintegral_coord_le (N : ℕ) (i : Fin N) {h : ℂ → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ x, h (x i) ∂shiftedFiniteLaw 1 N ≤
      ∫⁻ z, h z * ENNReal.ofReal (∑ j : Fin N, ‖phi (1 + j.val) z‖ ^ 2) := by
  classical
  let F : (Fin 1 → ℂ) → ℝ≥0∞ := fun p => h (p 0)
  have hF : Measurable F := hm.comp (measurable_pi_apply 0)
  let ι : Fin 1 ↪ Fin N := ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩
  have hle : ∀ x : Fin N → ℂ, h (x i) ≤ Ginibre.Finite.orderedSum (fun q => F q.1) x := by
    intro x
    unfold Ginibre.Finite.orderedSum
    exact Finset.single_le_sum (f := fun ι : Fin 1 ↪ Fin N => F (x ∘ ι))
      (fun _ _ => bot_le) (Finset.mem_univ ι)
  refine (lintegral_mono hle).trans (le_of_eq ?_)
  rw [lintegral_orderedSum_orbit 1 N 1 hF]
  simp_rw [orbitDensity_one_one]
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℂ
  have := hmp.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding
    (fun z => h z * ENNReal.ofReal (∑ j : Fin N, ‖phi (1 + j.val) z‖ ^ 2))
  rw [← this]; rfl

theorem integrable_coord (N : ℕ) (i : Fin N) {h : ℂ → ℝ} (hm : Measurable h)
    (hn : ∀ z, 0 ≤ h z)
    (hi : Integrable fun z => h z * ∑ j : Fin N, ‖phi (1 + j.val) z‖ ^ 2) :
    Integrable (fun x : Fin N → ℂ => h (x i)) (shiftedFiniteLaw 1 N) := by
  refine ⟨(hm.comp (measurable_pi_apply i)).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  simp_rw [Real.enorm_eq_ofReal (hn _)]
  refine (lintegral_coord_le N i hm.ennreal_ofReal).trans_lt ?_
  have h2 := hi.lintegral_lt_top
  refine lt_of_le_of_lt (le_of_eq ?_) h2
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul (hn z)]

theorem integrable_norm_coord (N : ℕ) (i : Fin N) :
    Integrable (fun x : Fin N → ℂ => ‖x i‖) (shiftedFiniteLaw 1 N) := by
  refine integrable_coord N i continuous_norm.measurable (fun _ => norm_nonneg _) ?_
  refine Integrable.mono' (g := fun z => ∑ j : Fin N, (‖phi (1 + j.val) z‖ ^ 2 +
      ((1 + j.val : ℕ) + 1 : ℝ) * ‖phi (1 + j.val + 1) z‖ ^ 2)) ?_ ?_ ?_
  · exact integrable_finsetSum _ fun j _ =>
      (Void.integrable_normsq_phi _).add ((Void.integrable_normsq_phi _).const_mul _)
  · have : Continuous fun z : ℂ => ‖z‖ * ∑ j : Fin N, ‖phi (1 + j.val) z‖ ^ 2 := by
      unfold phi; fun_prop
    exact this.aestronglyMeasurable
  · refine Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (by positivity), Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => norm_mul_phi_sq_le (1 + j.val) z

theorem integrable_norm_inv_coord (N : ℕ) (i : Fin N) :
    Integrable (fun x : Fin N → ℂ => ‖(x i)⁻¹‖) (shiftedFiniteLaw 1 N) := by
  have hmi : Measurable fun z : ℂ => ‖z⁻¹‖ := continuous_norm.measurable.comp measurable_inv
  refine integrable_coord N i (h := fun z : ℂ => ‖z⁻¹‖) hmi (fun _ => norm_nonneg _) ?_
  refine Integrable.mono' (g := fun z => ∑ j : Fin N, (‖phi j.val z‖ ^ 2 +
      ((j.val : ℕ) + 1 : ℝ) * ‖phi (j.val + 1) z‖ ^ 2)) ?_ ?_ ?_
  · exact integrable_finsetSum _ fun j _ =>
      (Void.integrable_normsq_phi _).add ((Void.integrable_normsq_phi _).const_mul _)
  · refine (Measurable.mul hmi ?_).aestronglyMeasurable
    have : Continuous fun z : ℂ => ∑ j : Fin N, ‖phi (1 + j.val) z‖ ^ 2 := by
      unfold phi; fun_prop
    exact this.measurable
  · refine Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (by positivity), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := norm_inv_mul_phi_succ_sq_le j.val z
    rw [Nat.add_comm 1 j.val]
    exact_mod_cast this

/-! ## The translation derivative on tuples -/

/-- On a labelled tuple, `⟨e, D g⟩` is the common directional derivative of the sector chart. -/
theorem inner_D_ofTuple {g : Conf → ℝ} (hg : FullSmooth g) {N : ℕ} (e : ℂ) (x : Fin N → ℂ) :
    inner ℝ e (GinInst.kin.D g (ofTuple x)) =
      fderiv ℝ (fun y : Fin N → ℂ => g (ofTuple y)) x (fun _ => e) := by
  let G := fun y : Fin N → ℂ => g (ofTuple y)
  let L : ℂ →L[ℝ] (Fin N → ℂ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℂ
  have hG : DifferentiableAt ℝ G x := ((hg N).differentiable (by simp)).differentiableAt
  have hfun : (fun a => g (GinInst.kin.shift a (ofTuple x))) = fun a => G (x + L a) := by
    funext a
    change g (GinibrePalm.shift a (ofTuple x)) = g (ofTuple (x + L a))
    rw [shift_ofTuple]
    congr 2
  have hd : HasFDerivAt (fun a => G (x + L a)) ((fderiv ℝ G x).comp L) 0 := by
    have h1 : HasFDerivAt (fun a : ℂ => x + L a) L 0 := L.hasFDerivAt.const_add x
    have h2 : HasFDerivAt G (fderiv ℝ G x) (x + L 0) := by simpa using hG.hasFDerivAt
    exact h2.comp (0 : ℂ) h1
  rw [Ginibre.Static.Kinematics.D, hfun, gradient, hd.fderiv, real_inner_comm,
    InnerProductSpace.toDual_symm_apply]
  rfl

theorem toReal_ofTuple_le {N : ℕ} (x : Fin N → ℂ) (B : Set ℂ) :
    ((ofTuple x).toMeasure B).toReal ≤ N := by
  have hu : (ofTuple x).toMeasure univ = N := by
    rw [ofTuple_toMeasure, conf_apply_eq_card x MeasurableSet.univ]
    simp
  have h := measure_mono (μ := (ofTuple x).toMeasure) (subset_univ B)
  rw [hu] at h
  simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top N) h

theorem measurable_finPole (N : ℕ) : Measurable (finPole (N := N)) := by
  unfold finPole
  exact Finset.measurable_sum _ fun i _ => measurable_inv.comp (measurable_pi_apply i)

theorem measurable_finMass (N : ℕ) : Measurable (finMass (N := N)) := by
  unfold finMass
  exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i

/-- The pole pairing is integrable under the finite Palm law. -/
theorem integrable_inner_conj_finPole (N : ℕ) (e : ℂ) :
    Integrable (fun x : Fin N → ℂ => inner ℝ e (conj (finPole x))) (shiftedFiniteLaw 1 N) := by
  refine Integrable.mono' (g := fun x => ‖e‖ * ∑ i, ‖(x i)⁻¹‖)
    ((integrable_finsetSum _ fun i _ => integrable_norm_inv_coord N i).const_mul _) ?_ ?_
  · exact (measurable_const.inner
      (Complex.continuous_conj.measurable.comp (measurable_finPole N))).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg e)

theorem integrable_inner_finForce (N : ℕ) (e : ℂ) :
    Integrable (fun x : Fin N → ℂ => inner ℝ e (finForce x)) (shiftedFiniteLaw 1 N) := by
  simp only [finForce, inner_neg_right]
  exact (integrable_inner_conj_finPole N e).neg

/-- The centre of mass pairing is integrable under the finite Palm law. -/
theorem integrable_inner_finMass (N : ℕ) (e : ℂ) :
    Integrable (fun x : Fin N → ℂ => inner ℝ e (finMass x)) (shiftedFiniteLaw 1 N) := by
  refine Integrable.mono' (g := fun x => ‖e‖ * ∑ i, ‖x i‖)
    ((integrable_finsetSum _ fun i _ => integrable_norm_coord N i).const_mul _) ?_ ?_
  · exact (measurable_const.inner (measurable_finMass N)).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg e)

/-! ## Finite integration by parts -/

/-- **(O4.4), finite `N`.** Integration by parts under the finite Palm law `shiftedFiniteLaw 1 N`
for a bounded `Csector` test whose translation derivative grows at most polynomially in one
window count. `D` is the positive common translation, `b^N = -conj S^N`, `M_N = ∑ x_i`. -/
theorem finiteIBP (N : ℕ) (e : ℂ) {g : Conf → ℝ} (hg : g ∈ Csector) {L : ℝ}
    (hL : ∀ η, |g η| ≤ L) {B : Set ℂ} {C : ℝ} {d : ℕ}
    (hD : ∀ η, ‖GinInst.kin.D g η‖ ≤ C * (1 + (η.toMeasure B).toReal) ^ d) :
    ∫ x, inner ℝ e (GinInst.kin.D g (ofTuple x)) ∂shiftedFiniteLaw 1 N =
      2 * ∫ x, inner ℝ e (finForce x) * g (ofTuple x) ∂shiftedFiniteLaw 1 N +
        2 * ∫ x, inner ℝ e (finMass x) * g (ofTuple x) ∂shiftedFiniteLaw 1 N := by
  set μ := shiftedFiniteLaw 1 N
  let G := fun y : Fin N → ℂ => g (ofTuple y)
  let v : Fin N → ℂ := fun _ => e
  let G' := fun x : Fin N → ℂ => fderiv ℝ G x v
  let a := fun x : Fin N → ℂ => inner ℝ e (conj (finPole x))
  let m := fun x : Fin N → ℂ => inner ℝ e (finMass x)
  have hs := hg.2.2 N
  have hGc : Continuous G := hs.continuous
  have hG'c : Continuous G' := (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hGb : ∀ x, ‖G x‖ ≤ L := fun x => by rw [Real.norm_eq_abs]; exact hL _
  have hG'b : ∀ x, ‖G' x‖ ≤ ‖e‖ * (|C| * (1 + (N : ℝ)) ^ d) := by
    intro x
    have h1 : G' x = inner ℝ e (GinInst.kin.D g (ofTuple x)) := (inner_D_ofTuple hg.2.2 e x).symm
    rw [h1, Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg e))
    refine (hD _).trans ?_
    · have hc : (1 + ((ofTuple x).toMeasure B).toReal) ^ d ≤ (1 + (N : ℝ)) ^ d :=
        pow_le_pow_left₀ (by positivity) (by linarith [toReal_ofTuple_le x B]) d
      calc C * (1 + ((ofTuple x).toMeasure B).toReal) ^ d
          ≤ |C| * (1 + ((ofTuple x).toMeasure B).toReal) ^ d :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| * (1 + (N : ℝ)) ^ d := mul_le_mul_of_nonneg_left hc (abs_nonneg C)
  -- integrability under the finite law
  have hGμ : Integrable G μ :=
    Integrable.of_bound hGc.aestronglyMeasurable L (Eventually.of_forall hGb)
  have hG'μ : Integrable G' μ :=
    Integrable.of_bound hG'c.aestronglyMeasurable _ (Eventually.of_forall hG'b)
  have haμ : Integrable a μ := integrable_inner_conj_finPole N e
  have hmμ : Integrable m μ := integrable_inner_finMass N e
  have haG : Integrable (fun x => a x * G x) μ := by
    simpa [mul_comm] using haμ.bdd_mul hGc.aestronglyMeasurable (Eventually.of_forall hGb)
  have hmG : Integrable (fun x => m x * G x) μ := by
    simpa [mul_comm] using hmμ.bdd_mul hGc.aestronglyMeasurable (Eventually.of_forall hGb)
  -- integration by parts against the Lebesgue density
  have h1 : Integrable (fun x => G' x * dens 1 N x) := by
    have := (integrable_shiftedFiniteLaw_iff 1 N G').1 hG'μ
    simpa [mul_comm] using this
  have h3 : Integrable (fun x => G x * dens 1 N x) := by
    have := (integrable_shiftedFiniteLaw_iff 1 N G).1 hGμ
    simpa [mul_comm] using this
  have h2 : Integrable (fun x => G x * (2 * dens 1 N x * (a x - m x))) := by
    have ha := (integrable_shiftedFiniteLaw_iff 1 N _).1 haG
    have hm := (integrable_shiftedFiniteLaw_iff 1 N _).1 hmG
    refine ((ha.sub hm).const_mul 2).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (Fin N → ℂ))) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := G) (f' := G') (g := dens 1 N) (g' := fun x => 2 * dens 1 N x * (a x - m x)) (v := v)
    (by simpa using h1) (by simpa using h2) (by simpa using h3)
    (fun x _ => ((hs.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt v)
    (fun x _ => hasLineDerivAt_dens N e x)
  simp only [ContinuousLinearMap.mul_apply'] at hibp
  -- assemble
  have hL1 : ∫ x, inner ℝ e (GinInst.kin.D g (ofTuple x)) ∂μ = ∫ x, G' x * dens 1 N x := by
    rw [integral_shiftedFiniteLaw]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [G', G, v]
    rw [inner_D_ofTuple hg.2.2 e x, mul_comm]
  have hR1 : ∫ x, inner ℝ e (finForce x) * g (ofTuple x) ∂μ = -∫ x, a x * G x ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [a, G, finForce, inner_neg_right, neg_mul]
  have hR2 : ∫ x, inner ℝ e (finMass x) * g (ofTuple x) ∂μ = ∫ x, m x * G x ∂μ := rfl
  have hdiff : ∫ x, G x * (2 * dens 1 N x * (a x - m x)) =
      2 * (∫ x, a x * G x ∂μ - ∫ x, m x * G x ∂μ) := by
    rw [← integral_sub haG hmG, integral_shiftedFiniteLaw, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; ring
  rw [hL1, hR1, hR2]
  linarith


/-! ## Configuration-space form with the simple-guarded kinematics (repair R5) -/

theorem ae_injective_shiftedFiniteLaw (s N : ℕ) :
    ∀ᵐ x ∂shiftedFiniteLaw s N, Function.Injective x := by
  have hA : MeasurableSet {x : Fin N → ℂ | ¬ Function.Injective x} :=
    (isOpen_injective N).measurableSet.compl
  rw [ae_iff, shiftedFiniteLaw_apply s N hA]
  have h0 : ∫⁻ x in {x : Fin N → ℂ | ¬ Function.Injective x},
      ENNReal.ofReal (‖(orbitalMatrix s N x).det‖ ^ 2) = 0 := by
    refine (setLIntegral_congr_fun hA (fun x hx => ?_)).trans (lintegral_zero)
    simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hx
    obtain ⟨i, j, hij, hne⟩ := hx
    rw [Matrix.det_zero_of_row_eq hne (funext fun c => by simp [orbitalMatrix, hij])]
    simp
  rw [h0, mul_zero]

theorem kinD_D_ofTuple (g : Conf → ℝ) {N : ℕ} {x : Fin N → ℂ} (hx : Function.Injective x) :
    kinD.D g (ofTuple x) = GinInst.kin.D g (ofTuple x) := by
  have hs : GinibreLimit.Simple.simple (ofTuple x) := (simple_ofTuple_iff x).2 hx
  simp [Ginibre.Static.Kinematics.D, GinInst.kin, kinD, shiftD, hs]

theorem statistic_ofTuple (f : ℂ → ℂ) {N : ℕ} (x : Fin N → ℂ) :
    Force.statistic f (ofTuple x) = ∑ i, f (x i) := by
  unfold Force.statistic
  rw [ofTuple_toMeasure, Ginibre.Finite.conf,
    integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp [integral_dirac]

theorem measurable_statistic {f : ℂ → ℂ} (hf : Measurable f) : Measurable (Force.statistic f) :=
  (hf.stronglyMeasurable.integral_kernel (κ := Ginibre.ConfSpace.Campbell.confKernel)).measurable

/-- **(O4.4), finite `N`, on configurations.** The same identity under the unlabelled law
`shiftedProcess 1 N`, for the simple-guarded derivative `kinD.D`, with the pole sum and the
centre of mass written as additive statistics. -/
theorem finiteIBP_conf (N : ℕ) (e : ℂ) {g : Conf → ℝ} (hg : g ∈ Csector) {L : ℝ}
    (hL : ∀ η, |g η| ≤ L) {B : Set ℂ} {C : ℝ} {d : ℕ}
    (hD : ∀ η, ‖GinInst.kin.D g η‖ ≤ C * (1 + (η.toMeasure B).toReal) ^ d) :
    ∫ η, inner ℝ e (kinD.D g η) ∂(shiftedProcess 1 N : Measure Conf) =
      2 * ∫ η, inner ℝ e (-conj (Force.statistic (fun z => z⁻¹) η)) * g η
          ∂(shiftedProcess 1 N : Measure Conf) +
        2 * ∫ η, inner ℝ e (Force.statistic id η) * g η ∂(shiftedProcess 1 N : Measure Conf) := by
  have hmap : (shiftedProcess 1 N : Measure Conf) = (shiftedFiniteLaw 1 N).map ofTuple := rfl
  have hT : AEMeasurable (ofTuple (N := N)) (shiftedFiniteLaw 1 N) :=
    (measurable_ofTuple N).aemeasurable
  have hgm : Measurable g := hg.1
  have hDm : Measurable (kinD.D g) := measurable_D_kinD (Csector_subset_Cdist hg)
  have hP : Measurable (Force.statistic fun z : ℂ => z⁻¹) := measurable_statistic measurable_inv
  have hM : Measurable (Force.statistic id) := measurable_statistic measurable_id
  have h1m : AEStronglyMeasurable (fun η : Conf => inner ℝ e (kinD.D g η))
      ((shiftedFiniteLaw 1 N).map ofTuple) :=
    (measurable_const.inner hDm).aestronglyMeasurable
  have h2m : AEStronglyMeasurable
      (fun η : Conf => inner ℝ e (-conj (Force.statistic (fun z => z⁻¹) η)) * g η)
      ((shiftedFiniteLaw 1 N).map ofTuple) :=
    ((measurable_const.inner (Complex.continuous_conj.measurable.comp hP).neg).mul
      hgm).aestronglyMeasurable
  have h3m : AEStronglyMeasurable (fun η : Conf => inner ℝ e (Force.statistic id η) * g η)
      ((shiftedFiniteLaw 1 N).map ofTuple) :=
    ((measurable_const.inner hM).mul hgm).aestronglyMeasurable
  rw [hmap, integral_map hT h1m, integral_map hT h2m, integral_map hT h3m]
  have hL1 : ∫ x, inner ℝ e (kinD.D g (ofTuple x)) ∂shiftedFiniteLaw 1 N =
      ∫ x, inner ℝ e (GinInst.kin.D g (ofTuple x)) ∂shiftedFiniteLaw 1 N := by
    refine integral_congr_ae ?_
    filter_upwards [ae_injective_shiftedFiniteLaw 1 N] with x hx
    rw [kinD_D_ofTuple g hx]
  rw [hL1, finiteIBP N e hg hL hD]
  simp only [statistic_ofTuple, id, finForce, finPole, finMass]

/-! ## The Gaussian term: raising identity -/

theorem mul_phi (m : ℕ) (z : ℂ) :
    z * phi m z = (Real.sqrt ((m : ℝ) + 1) : ℂ) * phi (m + 1) z := by
  have key : Real.sqrt ((m : ℝ) + 1) * cphi (m + 1) = cphi m := by
    unfold cphi
    have hf : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * m.factorial := by
      push_cast [Nat.factorial_succ]; ring
    rw [hf, Real.sqrt_mul (by positivity)]
    have h1 : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h2 : 0 < Real.sqrt (m.factorial : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos m)
    field_simp
  rw [phi_eq, phi_eq, ← key]
  push_cast
  ring

/-- Trace identity: multiplying the determinant by `∑ dᵢ` is the sum of the column updates. -/
theorem sum_mul_det {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (d : Fin m → ℂ) :
    (∑ i, d i) * M.det = ∑ k, (M.updateCol k (fun i => d i * M i k)).det := by
  simp only [Matrix.det_apply, Matrix.updateCol_apply]
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hk : ∀ k, (∏ i, (if i = k then d (σ i) * M (σ i) k else M (σ i) i)) =
      d (σ k) * ∏ i, M (σ i) i := by
    intro k
    rw [Fintype.prod_eq_mul_prod_compl k, Fintype.prod_eq_mul_prod_compl k (fun i => M (σ i) i)]
    simp only [↓reduceIte, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun i hi => ?_
    have hik : i ≠ k := by simpa using hi
    simp [hik]
  simp_rw [hk]
  rw [← Equiv.sum_comp σ d]
  simp only [Units.smul_def, zsmul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The orbital matrix with its last orbital raised by one. -/
def raisedMatrix (n : ℕ) (x : Fin (n + 1) → ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (orbitalMatrix 1 (n + 1) x).updateCol (Fin.last n) (fun i => phi (n + 2) (x i))

/-- Raising identity: `M_N Ψ_N = √(N+1) Ψ'` where `Ψ'` replaces the top orbital `φ_N` by
`φ_{N+1}` (here `N = n + 1`). -/
theorem finMass_mul_det (n : ℕ) (x : Fin (n + 1) → ℂ) :
    finMass x * (orbitalMatrix 1 (n + 1) x).det =
      (Real.sqrt ((n : ℝ) + 2) : ℂ) * (raisedMatrix n x).det := by
  rw [finMass, sum_mul_det, Fin.sum_univ_castSucc]
  have hzero : ∀ k : Fin n, ((orbitalMatrix 1 (n + 1) x).updateCol k.castSucc
      (fun i => x i * orbitalMatrix 1 (n + 1) x i k.castSucc)).det = 0 := by
    intro k
    have hcol : (fun i => x i * orbitalMatrix 1 (n + 1) x i k.castSucc) =
        (Real.sqrt (((1 + k.val : ℕ) : ℝ) + 1) : ℂ) • fun i =>
          orbitalMatrix 1 (n + 1) x i k.succ := by
      funext i
      simp only [orbitalMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_succ, Pi.smul_apply,
        smul_eq_mul]
      rw [mul_phi]
      congr 2
    rw [hcol, Matrix.det_updateCol_smul]
    have hne : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
    rw [Matrix.det_zero_of_column_eq hne, mul_zero]
    intro i
    simp [hne.symm]
  simp only [hzero, Finset.sum_const_zero, zero_add]
  have hcol : (fun i => x i * orbitalMatrix 1 (n + 1) x i (Fin.last n)) =
      (Real.sqrt ((n : ℝ) + 2) : ℂ) • fun i => phi (n + 2) (x i) := by
    funext i
    simp only [orbitalMatrix, Matrix.of_apply, Fin.val_last, Pi.smul_apply, smul_eq_mul]
    rw [mul_phi, Nat.add_comm 1 n]
    push_cast
    ring_nf
  rw [hcol, Matrix.det_updateCol_smul, raisedMatrix]

/-- Laplace expansion of the raised determinant along its last column. -/
theorem det_raised_expand (n : ℕ) (x : Fin (n + 1) → ℂ) :
    (raisedMatrix n x).det = ∑ i : Fin (n + 1), (-1) ^ (i.val + n) * phi (n + 2) (x i) *
      (orbitalMatrix 1 n (x ∘ i.succAbove)).det := by
  rw [Matrix.det_succ_column _ (Fin.last n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  · simp [raisedMatrix]
  · ext r c
    simp [raisedMatrix, orbitalMatrix, Fin.succAbove_last,
      (Fin.castSucc_lt_last c).ne]

/-! ## The Gaussian term: one-slot Fubini and orthogonality -/

theorem measurePreserving_insertNth (n : ℕ) (i : Fin (n + 1)) :
    MeasurePreserving (fun p : ℂ × (Fin n → ℂ) => (Fin.insertNth i p.1 p.2 : Fin (n + 1) → ℂ))
      ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))) volume := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℂ)) i).symm
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) i)
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply] at h
  exact h

theorem measurableEmbedding_insertNth (n : ℕ) (i : Fin (n + 1)) :
    MeasurableEmbedding (fun p : ℂ × (Fin n → ℂ) => (Fin.insertNth i p.1 p.2 : Fin (n + 1) → ℂ)) := by
  have h := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) i).symm.measurableEmbedding
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply] at h
  exact h

theorem lintegral_split (n : ℕ) (i : Fin (n + 1)) (H : (Fin (n + 1) → ℂ) → ℝ≥0∞) :
    ∫⁻ x, H x = ∫⁻ p : ℂ × (Fin n → ℂ), H (Fin.insertNth i p.1 p.2) ∂(volume.prod volume) :=
  ((measurePreserving_insertNth n i).lintegral_comp_emb (measurableEmbedding_insertNth n i) H).symm

theorem integral_split (n : ℕ) (i : Fin (n + 1)) (H : (Fin (n + 1) → ℂ) → ℂ) :
    ∫ x, H x = ∫ p : ℂ × (Fin n → ℂ), H (Fin.insertNth i p.1 p.2) ∂(volume.prod volume) :=
  ((measurePreserving_insertNth n i).integral_comp (measurableEmbedding_insertNth n i) H).symm

theorem integrable_split (n : ℕ) (i : Fin (n + 1)) {H : (Fin (n + 1) → ℂ) → ℂ}
    (hH : Integrable H) :
    Integrable (fun p : ℂ × (Fin n → ℂ) => H (Fin.insertNth i p.1 p.2)) (volume.prod volume) :=
  ((measurePreserving_insertNth n i).integrable_comp_emb (measurableEmbedding_insertNth n i)).2 hH

/-- The minor after deleting slot `i`. -/
def minorDet (n : ℕ) (i : Fin (n + 1)) (x : Fin (n + 1) → ℂ) : ℂ :=
  (orbitalMatrix 1 n (x ∘ i.succAbove)).det

theorem minorDet_insertNth (n : ℕ) (i : Fin (n + 1)) (z : ℂ) (y : Fin n → ℂ) :
    minorDet n i (Fin.insertNth i z y) = (orbitalMatrix 1 n y).det := by
  unfold minorDet
  congr 2
  funext j
  simp [Fin.insertNth_apply_succAbove]

theorem continuous_phi' (j : ℕ) : Continuous (phi j) := by
  unfold phi; fun_prop

theorem continuous_minorDet (n : ℕ) (i : Fin (n + 1)) : Continuous (minorDet n i) := by
  unfold minorDet
  exact (continuous_det_orbital 1 n).comp (continuous_pi fun j => continuous_apply _)

/-- The squared mass of one slot times the squared minor factorizes. -/
theorem lintegral_slot_minor (n : ℕ) (i : Fin (n + 1)) {u : ℂ → ℂ} (hu : Measurable u) :
    ∫⁻ x, ENNReal.ofReal (‖u (x i)‖ ^ 2 * ‖minorDet n i x‖ ^ 2) =
      (∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2)) * n.factorial := by
  rw [lintegral_split n i]
  simp only [Fin.insertNth_apply_same, minorDet_insertNth]
  simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_prod_mul (f := fun z => ENNReal.ofReal (‖u z‖ ^ 2))
    (g := fun y : Fin n → ℂ => ENNReal.ofReal (‖(orbitalMatrix 1 n y).det‖ ^ 2))
    ((hu.norm.pow_const 2).ennreal_ofReal.aemeasurable)
    (((continuous_det_orbital 1 n).norm.pow 2).measurable.ennreal_ofReal.aemeasurable),
    lintegral_det_orbital]

theorem integrable_slot_minor (n : ℕ) (i : Fin (n + 1)) {u : ℂ → ℂ} (hu : Measurable u)
    (hu2 : Integrable fun z => ‖u z‖ ^ 2) :
    Integrable fun x : Fin (n + 1) → ℂ => ‖u (x i)‖ ^ 2 * ‖minorDet n i x‖ ^ 2 := by
  refine ⟨(((hu.comp (measurable_pi_apply i)).norm.pow_const 2).mul
    ((continuous_minorDet n i).norm.pow 2).measurable).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_congr fun x => Real.enorm_eq_ofReal (by positivity), lintegral_slot_minor n i hu]
  exact ENNReal.mul_lt_top hu2.lintegral_lt_top (ENNReal.natCast_lt_top _)

theorem integral_slot_minor (n : ℕ) (i : Fin (n + 1)) {u : ℂ → ℂ} (hu : Measurable u)
    (hu2 : Integrable fun z => ‖u z‖ ^ 2) :
    ∫ x : Fin (n + 1) → ℂ, ‖u (x i)‖ ^ 2 * ‖minorDet n i x‖ ^ 2 =
      (∫ z, ‖u z‖ ^ 2) * n.factorial := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => by positivity)
    (integrable_slot_minor n i hu hu2).aestronglyMeasurable, lintegral_slot_minor n i hu,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => by positivity)
    hu2.aestronglyMeasurable, ENNReal.toReal_mul]
  simp

theorem integrable_det_sq (N : ℕ) :
    Integrable fun x : Fin N → ℂ => ‖(orbitalMatrix 1 N x).det‖ ^ 2 := by
  refine ⟨((continuous_det_orbital 1 N).norm.pow 2).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_congr fun x => Real.enorm_eq_ofReal (by positivity), lintegral_det_orbital]
  exact ENNReal.natCast_lt_top _

theorem integral_det_sq (N : ℕ) :
    ∫ x : Fin N → ℂ, ‖(orbitalMatrix 1 N x).det‖ ^ 2 = N.factorial := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => by positivity)
    (integrable_det_sq N).aestronglyMeasurable, lintegral_det_orbital]
  simp

/-- A product of two square-integrable factors is integrable. -/
theorem integrable_of_le_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    {u w : α → ℝ} (hf : AEStronglyMeasurable f μ) (hu : Integrable (fun x => u x ^ 2) μ)
    (hw : Integrable (fun x => w x ^ 2) μ) {K : ℝ} (hb : ∀ x, ‖f x‖ ≤ K * (|u x| * |w x|)) :
    Integrable f μ := by
  refine Integrable.mono' (g := fun x => |K| * (u x ^ 2 + w x ^ 2)) ((hu.add hw).const_mul _) hf
    (Eventually.of_forall fun x => ?_)
  refine (hb x).trans ?_
  have h1 : |u x| * |w x| ≤ u x ^ 2 + w x ^ 2 := by
    nlinarith [sq_abs (u x), sq_abs (w x), sq_nonneg (|u x| - |w x|), abs_nonneg (u x),
      abs_nonneg (w x)]
  calc K * (|u x| * |w x|) ≤ |K| * (|u x| * |w x|) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ ≤ |K| * (u x ^ 2 + w x ^ 2) := mul_le_mul_of_nonneg_left h1 (abs_nonneg K)

/-- Weighted AM-GM bound for an integral of a product of square-integrable factors. -/
theorem norm_integral_le_of_le_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    {u w : α → ℝ} (hu : Integrable (fun x => u x ^ 2) μ)
    (hw : Integrable (fun x => w x ^ 2) μ) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x, ‖f x‖ ≤ K * (|u x| * |w x|)) {t : ℝ} (ht : 0 < t) :
    ‖∫ x, f x ∂μ‖ ≤ K * (t * ∫ x, u x ^ 2 ∂μ + t⁻¹ * ∫ x, w x ^ 2 ∂μ) / 2 := by
  refine (norm_integral_le_integral_norm f).trans ?_
  have hg : Integrable (fun x => K * (t * u x ^ 2 + t⁻¹ * w x ^ 2) / 2) μ :=
    (((hu.const_mul t).add (hw.const_mul t⁻¹)).const_mul K).div_const 2
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hg
    (Eventually.of_forall fun x => ?_)).trans (le_of_eq ?_)
  · refine (hb x).trans ?_
    have h2 : 2 * (|u x| * |w x|) ≤ t * u x ^ 2 + t⁻¹ * w x ^ 2 := by
      have h3 : 0 ≤ (t * |u x| - |w x|) ^ 2 := sq_nonneg _
      have h4 : t * (t * u x ^ 2 + t⁻¹ * w x ^ 2) - t * (2 * (|u x| * |w x|)) =
          (t * |u x| - |w x|) ^ 2 := by
        field_simp
        rw [← sq_abs (u x), ← sq_abs (w x)]
        ring
      nlinarith
    nlinarith
  · rw [integral_div, integral_const_mul, integral_add (hu.const_mul t) (hw.const_mul t⁻¹),
      integral_const_mul, integral_const_mul]

/-- The raised orbital is orthogonal to the Slater determinant in any single slot. -/
theorem integral_phi_conj_det_insertNth (n : ℕ) (i : Fin (n + 1)) (y : Fin n → ℂ) :
    ∫ z, phi (n + 2) z * conj (orbitalMatrix 1 (n + 1) (Fin.insertNth i z y)).det = 0 := by
  have hexp : ∀ z, phi (n + 2) z * conj (orbitalMatrix 1 (n + 1) (Fin.insertNth i z y)).det =
      ∑ k : Fin (n + 1), conj ((-1) ^ (i.val + k.val) *
        ((orbitalMatrix 1 (n + 1) (Fin.insertNth i z y)).submatrix i.succAbove k.succAbove).det) *
        (phi (n + 2) z * conj (phi (1 + k.val) z)) := by
    intro z
    rw [Matrix.det_succ_row _ i, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [orbitalMatrix, Matrix.of_apply, Fin.insertNth_apply_same, map_mul]
    ring
  have hsub : ∀ k : Fin (n + 1), ∀ z,
      (orbitalMatrix 1 (n + 1) (Fin.insertNth i z y)).submatrix i.succAbove k.succAbove =
        (orbitalMatrix 1 (n + 1) (Fin.insertNth i 0 y)).submatrix i.succAbove k.succAbove := by
    intro k z
    ext r c
    simp [orbitalMatrix, Fin.insertNth_apply_succAbove]
  simp_rw [hexp, hsub]
  rw [integral_finsetSum _ fun k _ => (integrable_phi_mul_conj _ _).const_mul _]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hne : n + 2 ≠ 1 + k.val := by omega
  rw [integral_const_mul, phi_orthonormal]
  simp [hne]

/-! ## The Gaussian term: one slot -/

/-- The squared mass of the orbital `φ_m` inside the window `B(0,R)`. -/
def winMass (R : ℝ) (m : ℕ) : ℝ := ∫ z, ‖(Metric.ball (0 : ℂ) R).indicator (phi m) z‖ ^ 2

theorem insertNth_comp_succAbove {n : ℕ} (i : Fin (n + 1)) (z : ℂ) (y : Fin n → ℂ) :
    (Fin.insertNth i z y : Fin (n + 1) → ℂ) ∘ i.succAbove = y :=
  funext fun j => by simp

/-- Deleting a point outside the window does not change the window restriction. -/
theorem ofTuple_restrict_delete {n : ℕ} (x : Fin (n + 1) → ℂ) (i : Fin (n + 1)) {B : Set ℂ}
    (hB : MeasurableSet B) (hx : x i ∉ B) :
    (ofTuple x).toMeasure.restrict B = (ofTuple (x ∘ i.succAbove)).toMeasure.restrict B := by
  simp only [ofTuple_toMeasure, Ginibre.Finite.conf]
  rw [Fin.sum_univ_succAbove _ i, Measure.restrict_add]
  have h0 : (Measure.dirac (x i)).restrict B = 0 := by
    rw [Measure.restrict_eq_zero, Measure.dirac_apply' _ hB]
    simp [hx]
  rw [h0, zero_add]
  rfl

theorem measurable_comp_succAbove {n : ℕ} (i : Fin (n + 1)) :
    Measurable fun x : Fin (n + 1) → ℂ => x ∘ i.succAbove :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

/-- The slot pairing behind the Gaussian term, bounded by the window mass of the raised
orbital (weighted AM-GM with weight `t`). -/
theorem slot_estimate (n : ℕ) (i : Fin (n + 1)) {F : Conf → ℝ} (hF : Measurable F) {R : ℝ}
    (hloc : IsLocal R F) {L : ℝ} (hL : ∀ η, |F η| ≤ L) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : Fin (n + 1) → ℂ => (F (ofTuple x) : ℂ) *
        (phi (n + 2) (x i) * minorDet n i x) * conj (orbitalMatrix 1 (n + 1) x).det) ∧
      ‖∫ x : Fin (n + 1) → ℂ, (F (ofTuple x) : ℂ) *
        (phi (n + 2) (x i) * minorDet n i x) * conj (orbitalMatrix 1 (n + 1) x).det‖ ≤
      L * (t * (winMass R (n + 2) * n.factorial) +
        t⁻¹ * (n + 1).factorial) := by
  set B := Metric.ball (0 : ℂ) R
  set φ := phi (n + 2)
  set u : ℂ → ℂ := B.indicator φ
  let D := fun x : Fin (n + 1) → ℂ => (orbitalMatrix 1 (n + 1) x).det
  let m := minorDet n i
  let F1 := fun x : Fin (n + 1) → ℂ => (F (ofTuple x) : ℂ)
  let F2 := fun x : Fin (n + 1) → ℂ => (F (ofTuple (x ∘ i.succAbove)) : ℂ)
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL (ofTuple (fun _ : Fin 0 => (0 : ℂ))))
  have hB : MeasurableSet B := measurableSet_ball
  have hφc : Continuous φ := continuous_phi' _
  have hum : Measurable u := hφc.measurable.indicator hB
  have hu2 : Integrable fun z => ‖u z‖ ^ 2 := by
    refine (Void.integrable_normsq_phi (n + 2)).mono' ((hum.norm.pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hz : z ∈ B
    · simp [u, hz, φ]
    · simp [u, hz]
  have hF1m : Measurable F1 :=
    Complex.continuous_ofReal.measurable.comp (hF.comp (measurable_ofTuple _))
  have hF2m : Measurable F2 := Complex.continuous_ofReal.measurable.comp
    (hF.comp ((measurable_ofTuple _).comp (measurable_comp_succAbove i)))
  have hDc : Continuous D := continuous_det_orbital 1 (n + 1)
  have hmc : Continuous m := continuous_minorDet n i
  have hconjD : Measurable fun x => conj (D x) :=
    (Complex.continuous_conj.comp hDc).measurable
  have hD2 : Integrable fun x => ‖D x‖ ^ 2 := integrable_det_sq (n + 1)
  have hφ2 : Integrable fun x : Fin (n + 1) → ℂ => (‖φ (x i)‖ * ‖m x‖) ^ 2 := by
    simpa [mul_pow] using integrable_slot_minor n i hφc.measurable (Void.integrable_normsq_phi _)
  have hu2' : Integrable fun x : Fin (n + 1) → ℂ => (‖u (x i)‖ * ‖m x‖) ^ 2 := by
    simpa [mul_pow] using integrable_slot_minor n i hum hu2
  have hD2' : Integrable fun x => ‖D x‖ ^ 2 := hD2
  -- the two pieces
  let T1 := fun x => F2 x * (φ (x i) * m x) * conj (D x)
  let T2 := fun x => (F1 x - F2 x) * (u (x i) * m x) * conj (D x)
  have hsplit : ∀ x, F1 x * (φ (x i) * m x) * conj (D x) = T1 x + T2 x := by
    intro x
    by_cases hx : x i ∈ B
    · simp only [T1, T2, u, Set.indicator_of_mem hx]
      ring
    · have hloc' : F1 x = F2 x := by
        simp only [F1, F2]
        congr 1
        exact hloc _ _ (ofTuple_restrict_delete x i hB hx)
      simp only [T1, T2, u, Set.indicator_of_notMem hx, hloc']
      ring
  have hT1 : Integrable T1 := by
    refine integrable_of_le_mul (K := L) (u := fun x => ‖φ (x i)‖ * ‖m x‖)
      (w := fun x => ‖D x‖) ?_ hφ2 hD2 fun x => ?_
    · exact ((hF2m.mul ((hφc.measurable.comp (measurable_pi_apply i)).mul hmc.measurable)).mul
        hconjD).aestronglyMeasurable
    · simp only [T1, F2, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
        abs_mul, abs_norm]
      have := hL (ofTuple (x ∘ i.succAbove))
      have h0 : 0 ≤ ‖φ (x i)‖ * ‖m x‖ * ‖D x‖ := by positivity
      nlinarith
  have hT2 : Integrable T2 := by
    refine integrable_of_le_mul (K := 2 * L) (u := fun x => ‖u (x i)‖ * ‖m x‖)
      (w := fun x => ‖D x‖) ?_ hu2' hD2 fun x => ?_
    · exact (((hF1m.sub hF2m).mul ((hum.comp (measurable_pi_apply i)).mul hmc.measurable)).mul
        hconjD).aestronglyMeasurable
    · simp only [T2, norm_mul, Complex.norm_conj, abs_mul, abs_norm]
      have h1 : ‖F1 x - F2 x‖ ≤ 2 * L := by
        refine (norm_sub_le _ _).trans ?_
        simp only [F1, F2, Complex.norm_real, Real.norm_eq_abs]
        linarith [hL (ofTuple x), hL (ofTuple (x ∘ i.succAbove))]
      have h0 : 0 ≤ ‖u (x i)‖ * ‖m x‖ * ‖D x‖ := by positivity
      calc ‖F1 x - F2 x‖ * (‖u (x i)‖ * ‖m x‖) * ‖D x‖
          = ‖F1 x - F2 x‖ * (‖u (x i)‖ * ‖m x‖ * ‖D x‖) := by ring
        _ ≤ 2 * L * (‖u (x i)‖ * ‖m x‖ * ‖D x‖) := mul_le_mul_of_nonneg_right h1 h0
  have hzero : ∫ x, T1 x = 0 := by
    rw [integral_split n i, integral_prod_symm _ (integrable_split n i hT1)]
    refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero _ ℂ)
    simp only [T1, F2, m, D, φ, Fin.insertNth_apply_same, minorDet_insertNth,
      insertNth_comp_succAbove]
    have h := integral_phi_conj_det_insertNth n i y
    have hc : ∀ z : ℂ, (F (ofTuple y) : ℂ) * (phi (n + 2) z * (orbitalMatrix 1 n y).det) *
        conj (orbitalMatrix 1 (n + 1) (Fin.insertNth i z y)).det =
        ((F (ofTuple y) : ℂ) * (orbitalMatrix 1 n y).det) *
          (phi (n + 2) z * conj (orbitalMatrix 1 (n + 1) (Fin.insertNth i z y)).det) :=
      fun z => by ring
    simp_rw [hc]
    rw [integral_const_mul, h, mul_zero]
  have hint : Integrable fun x => F1 x * (φ (x i) * m x) * conj (D x) :=
    (hT1.add hT2).congr (Eventually.of_forall fun x => (hsplit x).symm)
  refine ⟨hint, ?_⟩
  have heq : ∫ x, F1 x * (φ (x i) * m x) * conj (D x) = ∫ x, T2 x := by
    rw [integral_congr_ae (Eventually.of_forall hsplit), integral_add hT1 hT2, hzero, zero_add]
  change ‖∫ x, F1 x * (φ (x i) * m x) * conj (D x)‖ ≤ _
  rw [heq]
  have hb := norm_integral_le_of_le_mul (μ := volume) (f := T2) (u := fun x => ‖u (x i)‖ * ‖m x‖)
    (w := fun x => ‖D x‖) hu2' hD2 (by linarith : 0 ≤ 2 * L) (fun x => ?_) ht
  · have e1 : ∫ x, (‖u (x i)‖ * ‖m x‖) ^ 2 = (∫ z, ‖u z‖ ^ 2) * n.factorial := by
      simp_rw [mul_pow]
      exact integral_slot_minor n i hum hu2
    have e2 : ∫ x, ‖D x‖ ^ 2 = (n + 1).factorial := integral_det_sq (n + 1)
    rw [e1, e2] at hb
    refine hb.trans (le_of_eq ?_)
    have hw : (∫ z, ‖u z‖ ^ 2) = winMass R (n + 2) := rfl
    rw [hw]
    ring
  · simp only [T2, norm_mul, Complex.norm_conj, abs_mul, abs_norm]
    have h1 : ‖F1 x - F2 x‖ ≤ 2 * L := by
      refine (norm_sub_le _ _).trans ?_
      simp only [F1, F2, Complex.norm_real, Real.norm_eq_abs]
      linarith [hL (ofTuple x), hL (ofTuple (x ∘ i.succAbove))]
    have h0 : 0 ≤ ‖u (x i)‖ * ‖m x‖ * ‖D x‖ := by positivity
    calc ‖F1 x - F2 x‖ * (‖u (x i)‖ * ‖m x‖) * ‖D x‖
        = ‖F1 x - F2 x‖ * (‖u (x i)‖ * ‖m x‖ * ‖D x‖) := by ring
      _ ≤ 2 * L * (‖u (x i)‖ * ‖m x‖ * ‖D x‖) := mul_le_mul_of_nonneg_right h1 h0

/-! ## The Gaussian term: assembly and decay -/

theorem integral_shiftedFiniteLaw_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s N : ℕ) (h : (Fin N → ℂ) → E) :
    ∫ x, h x ∂shiftedFiniteLaw s N = ∫ x, dens s N x • h x := by
  rw [shiftedFiniteLaw_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (measurable_dens s N).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (dens_nonneg s N _)]

/-- **(O4.5), quantitative form.** For a bounded local test `F` (locality radius `R`, bound `L`)
and any weight `t > 0`, with `N = n + 1` and `a = ∫_{B(0,R)} |φ_{N+1}|²`,
`|E_N[F M_N]| ≤ √(N+1) L (t a + t⁻¹ N)`. Optimizing `t` gives `2 L √(N(N+1) a)`. -/
theorem gaussTerm_bound (n : ℕ) {F : Conf → ℝ} (hF : Measurable F) {R : ℝ} (hloc : IsLocal R F)
    {L : ℝ} (hL : ∀ η, |F η| ≤ L) {t : ℝ} (ht : 0 < t) :
    ‖∫ x, (F (ofTuple x) : ℂ) * finMass x ∂shiftedFiniteLaw 1 (n + 1)‖ ≤
      Real.sqrt ((n : ℝ) + 2) * L *
        (t * winMass R (n + 2) + t⁻¹ * (n + 1)) := by
  let T := fun (i : Fin (n + 1)) (x : Fin (n + 1) → ℂ) => (F (ofTuple x) : ℂ) *
    (phi (n + 2) (x i) * minorDet n i x) * conj (orbitalMatrix 1 (n + 1) x).det
  let c : ℂ := ((n + 1).factorial : ℂ)⁻¹ * (Real.sqrt ((n : ℝ) + 2) : ℂ)
  have hpt : ∀ x : Fin (n + 1) → ℂ, dens 1 (n + 1) x • ((F (ofTuple x) : ℂ) * finMass x) =
      c * ∑ i : Fin (n + 1), (-1) ^ (i.val + n) * T i x := by
    intro x
    have hD : ((‖(orbitalMatrix 1 (n + 1) x).det‖ ^ 2 : ℝ) : ℂ) =
        (orbitalMatrix 1 (n + 1) x).det * conj (orbitalMatrix 1 (n + 1) x).det := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hM := finMass_mul_det n x
    rw [det_raised_expand, Finset.mul_sum] at hM
    simp only [T, c, minorDet, dens, Complex.real_smul, Complex.ofReal_mul, hD,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [show ((n + 1).factorial : ℂ)⁻¹ * ((orbitalMatrix 1 (n + 1) x).det *
          conj (orbitalMatrix 1 (n + 1) x).det) * ((F (ofTuple x) : ℂ) * finMass x) =
        ((n + 1).factorial : ℂ)⁻¹ * (F (ofTuple x) : ℂ) *
          conj (orbitalMatrix 1 (n + 1) x).det *
          (finMass x * (orbitalMatrix 1 (n + 1) x).det) by ring, hM, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hTi : ∀ i, Integrable (T i) := fun i => (slot_estimate n i hF hloc hL ht).1
  have hTb : ∀ i, ‖∫ x, T i x‖ ≤
      L * (t * (winMass R (n + 2) * n.factorial) + t⁻¹ * (n + 1).factorial) :=
    fun i => (slot_estimate n i hF hloc hL ht).2
  rw [integral_shiftedFiniteLaw_smul, integral_congr_ae (Eventually.of_forall hpt),
    integral_const_mul, integral_finsetSum _ fun i _ => (hTi i).const_mul _]
  simp_rw [integral_const_mul]
  have hc : ‖c‖ = ((n + 1).factorial : ℝ)⁻¹ * Real.sqrt ((n : ℝ) + 2) := by
    simp only [c, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [norm_mul, hc]
  have hsum : ‖∑ i : Fin (n + 1), (-1 : ℂ) ^ (i.val + n) * ∫ x, T i x‖ ≤
      (n + 1) * (L * (t * (winMass R (n + 2) * n.factorial) + t⁻¹ * (n + 1).factorial)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin (n + 1), ‖(-1 : ℂ) ^ (i.val + n) * ∫ x, T i x‖
        ≤ ∑ _i : Fin (n + 1), L * (t * (winMass R (n + 2) * n.factorial) + t⁻¹ * (n + 1).factorial) :=
          Finset.sum_le_sum fun i _ => by
            rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact hTb i
      _ = _ := by simp
  have hf : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * n.factorial := by
    push_cast [Nat.factorial_succ]; ring
  have hnf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  calc ((n + 1).factorial : ℝ)⁻¹ * Real.sqrt ((n : ℝ) + 2) *
        ‖∑ i : Fin (n + 1), (-1 : ℂ) ^ (i.val + n) * ∫ x, T i x‖
      ≤ ((n + 1).factorial : ℝ)⁻¹ * Real.sqrt ((n : ℝ) + 2) *
        ((n + 1) * (L * (t * (winMass R (n + 2) * n.factorial) + t⁻¹ * (n + 1).factorial))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = Real.sqrt ((n : ℝ) + 2) * L * (t * winMass R (n + 2) + t⁻¹ * (n + 1)) := by
        rw [hf]; field_simp

theorem factorial_mul_norm_phi_sq (m : ℕ) (z : ℂ) :
    (m.factorial : ℝ) * ‖phi m z‖ ^ 2 = (‖z‖ ^ 2) ^ m * ‖phi 0 z‖ ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := norm_phi_succ_sq m z
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast
    calc ((m : ℝ) + 1) * m.factorial * ‖phi (m + 1) z‖ ^ 2
        = m.factorial * (((m : ℝ) + 1) * ‖phi (m + 1) z‖ ^ 2) := by ring
      _ = _ := by rw [h]; linear_combination ‖z‖ ^ 2 * ih

theorem integral_norm_phi_zero_sq : ∫ z, ‖phi 0 z‖ ^ 2 = 1 := by
  have h := phi_orthonormal 0 0
  simp_rw [Void.phi_mul_conj_self] at h
  rw [integral_complex_ofReal] at h
  simpa using h

/-- Superexponential smallness of the window mass of a high orbital. -/
theorem winMass_le (R : ℝ) (m : ℕ) : winMass R m ≤ (R ^ 2) ^ m / m.factorial := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hi : Integrable fun z => (R ^ 2) ^ m / m.factorial * ‖phi 0 z‖ ^ 2 :=
    (Void.integrable_normsq_phi 0).const_mul _
  have hle : winMass R m ≤ ∫ z, (R ^ 2) ^ m / m.factorial * ‖phi 0 z‖ ^ 2 := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity) hi
      (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Metric.ball (0 : ℂ) R
    · simp only [Set.indicator_of_mem hz]
      have hzR : ‖z‖ < R := by simpa using hz
      have h2 : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzR.le 2
      have h3 : (‖z‖ ^ 2) ^ m ≤ (R ^ 2) ^ m := pow_le_pow_left₀ (by positivity) h2 m
      have h4 := factorial_mul_norm_phi_sq m z
      rw [div_mul_eq_mul_div, le_div_iff₀ hf, mul_comm, h4]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    · have h0 : (0 : ℝ) ≤ (R ^ 2) ^ m / m.factorial * ‖phi 0 z‖ ^ 2 := by positivity
      simpa [Set.indicator_of_notMem hz] using h0
  rw [integral_const_mul, integral_norm_phi_zero_sq, mul_one] at hle
  exact hle

theorem integrable_finMass (N : ℕ) :
    Integrable (finMass (N := N)) (shiftedFiniteLaw 1 N) := by
  refine Integrable.mono' (g := fun x => ∑ i, ‖x i‖)
    (integrable_finsetSum _ fun i _ => integrable_norm_coord N i)
    (measurable_finMass N).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  exact norm_sum_le _ _

private theorem key_ineq_A (n : ℕ) {c K : ℝ} (hc : 0 ≤ c) (hK : 0 < K) :
    ((n : ℝ) + 2) * ((n.factorial : ℝ) / K ^ n) * (c ^ (n + 2) / (n + 2).factorial) ≤
      c ^ 2 * (c / K) ^ n := by
  have hf : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * n.factorial := by
    push_cast [Nat.factorial_succ]; ring
  have hnf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hKn : 0 < K ^ n := pow_pos hK n
  rw [hf, div_pow, pow_add]
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hpos : 0 ≤ c ^ n * c ^ 2 / K ^ n := by positivity
  calc ((n : ℝ) + 2) * ((n.factorial : ℝ) / K ^ n) *
        (c ^ n * c ^ 2 / (((n : ℝ) + 2) * ((n : ℝ) + 1) * n.factorial))
      = (c ^ n * c ^ 2 / K ^ n) / ((n : ℝ) + 1) := by
        field_simp
    _ ≤ c ^ n * c ^ 2 / K ^ n := div_le_self hpos h1
    _ = c ^ 2 * (c ^ n / K ^ n) := by ring

private theorem key_ineq_B (n : ℕ) {K : ℝ} (hK : 0 < K) :
    ((n : ℝ) + 2) * ((n.factorial : ℝ) / K ^ n)⁻¹ * ((n : ℝ) + 1) ≤
      4 * ((4 * K) ^ n / n.factorial) := by
  have hnf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h2 : ((n : ℝ) + 2) ≤ 2 ^ (n + 1) := by
    have := Nat.lt_two_pow_self (n := n + 1)
    have h' : n + 2 ≤ 2 ^ (n + 1) := by omega
    exact_mod_cast h'
  have h3 : ((n : ℝ) + 2) * ((n : ℝ) + 1) ≤ 4 * 4 ^ n := by
    have : ((n : ℝ) + 2) * ((n : ℝ) + 1) ≤ (2 ^ (n + 1)) * (2 ^ (n + 1)) := by
      apply mul_le_mul h2 (by linarith) (by positivity) (by positivity)
    calc _ ≤ (2 ^ (n + 1) : ℝ) * 2 ^ (n + 1) := this
      _ = 4 * 4 ^ n := by rw [← mul_pow, pow_succ]; ring
  rw [inv_div, mul_pow]
  calc ((n : ℝ) + 2) * (K ^ n / n.factorial) * ((n : ℝ) + 1)
      = (((n : ℝ) + 2) * ((n : ℝ) + 1)) * K ^ n / n.factorial := by ring
    _ ≤ (4 * 4 ^ n) * K ^ n / n.factorial := by
        gcongr
    _ = 4 * (4 ^ n * K ^ n / n.factorial) := by ring

/-- **(O4.5).** The Gaussian (centre of mass) term vanishes against every bounded local
measurable test as `N → ∞`. -/
theorem gaussTerm_tendsto (e : ℂ) {F : Conf → ℝ} (hF : Measurable F) {R : ℝ}
    (hloc : IsLocal R F) {L : ℝ} (hL : ∀ η, |F η| ≤ L) :
    Tendsto (fun N => ∫ x, inner ℝ e (finMass x) * F (ofTuple x) ∂shiftedFiniteLaw 1 N)
      atTop (𝓝 0) := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL (ofTuple (fun _ : Fin 0 => (0 : ℂ))))
  set c : ℝ := R ^ 2
  set K : ℝ := c + 1
  have hc : 0 ≤ c := sq_nonneg R
  have hK : 0 < K := by positivity
  let β : ℕ → ℝ := fun n => ‖e‖ * (L * (c ^ 2 * (c / K) ^ n + 4 * ((4 * K) ^ n / n.factorial)))
  -- the complex pairing
  have hre : ∀ N, ∫ x, inner ℝ e (finMass x) * F (ofTuple x) ∂shiftedFiniteLaw 1 N =
      ((∫ x, (F (ofTuple x) : ℂ) * finMass x ∂shiftedFiniteLaw 1 N) * conj e).re := by
    intro N
    have hFm : Measurable fun x : Fin N → ℂ => (F (ofTuple x) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp (hF.comp (measurable_ofTuple N))
    have hint : Integrable (fun x : Fin N → ℂ => (F (ofTuple x) : ℂ) * finMass x)
        (shiftedFiniteLaw 1 N) :=
      (integrable_finMass N).bdd_mul hFm.aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hL _)
    rw [← integral_mul_const, ← Complex.reCLM_apply, ← (Complex.reCLM).integral_comp_comm
      (hint.mul_const _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.reCLM_apply, Complex.inner]
    rw [mul_assoc, Complex.re_ofReal_mul, mul_comm]
  have hb : ∀ n : ℕ, ‖∫ x, inner ℝ e (finMass x) * F (ofTuple x) ∂shiftedFiniteLaw 1 (n + 1)‖ ≤
      β n := by
    intro n
    rw [hre, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg e)
    have ht : 0 < (n.factorial : ℝ) / K ^ n := by
      have : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      positivity
    refine (gaussTerm_bound n hF hloc hL ht).trans ?_
    have hs : Real.sqrt ((n : ℝ) + 2) ≤ (n : ℝ) + 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
    have hw := winMass_le R (n + 2)
    have hw0 : 0 ≤ winMass R (n + 2) :=
      integral_nonneg fun _ => by positivity
    have hA := key_ineq_A n hc hK
    have hB := key_ineq_B n hK
    have hinner : 0 ≤ (n.factorial : ℝ) / K ^ n * winMass R (n + 2) +
        ((n.factorial : ℝ) / K ^ n)⁻¹ * ((n : ℝ) + 1) := by positivity
    calc Real.sqrt ((n : ℝ) + 2) * L * ((n.factorial : ℝ) / K ^ n * winMass R (n + 2) +
          ((n.factorial : ℝ) / K ^ n)⁻¹ * ((n : ℝ) + 1))
        ≤ ((n : ℝ) + 2) * L * ((n.factorial : ℝ) / K ^ n * winMass R (n + 2) +
          ((n.factorial : ℝ) / K ^ n)⁻¹ * ((n : ℝ) + 1)) := by
          gcongr
      _ ≤ ((n : ℝ) + 2) * L * ((n.factorial : ℝ) / K ^ n * ((R ^ 2) ^ (n + 2) /
            (n + 2).factorial) + ((n.factorial : ℝ) / K ^ n)⁻¹ * ((n : ℝ) + 1)) := by
          gcongr
      _ = L * (((n : ℝ) + 2) * ((n.factorial : ℝ) / K ^ n) * (c ^ (n + 2) /
            (n + 2).factorial) + ((n : ℝ) + 2) * ((n.factorial : ℝ) / K ^ n)⁻¹ *
            ((n : ℝ) + 1)) := by
          simp only [c]; ring
      _ ≤ L * (c ^ 2 * (c / K) ^ n + 4 * ((4 * K) ^ n / n.factorial)) := by
          gcongr
  have hβ : Tendsto β atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (c / K) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one hK).2 (by simp only [K]; linarith))
    have h2 := FloorSemiring.tendsto_pow_div_factorial_atTop (4 * K)
    have := ((h1.const_mul (c ^ 2)).add (h2.const_mul 4)).const_mul L |>.const_mul ‖e‖
    simpa [β] using this
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  exact squeeze_zero_norm hb hβ

end

end Ginibre.Dyn.FiniteIBP
