import Ginibre.Fluct.T2CorePins
import Ginibre.Fluct.T2TiltedMode
import Ginibre.Fluct.T2FibreLaw

/-! Global decay of the pinned variational fibres from the intrinsic Palm inequality. -/

noncomputable section

namespace Ginibre.Fluct.T2

open Ginibre.Fluct.T2.Core
open Ginibre.Fluct.Palm (P5Intrinsic)
open Ginibre.ConfSpace
open MeasureTheory Set
open scoped ENNReal NNReal ComplexInnerProductSpace RealInnerProductSpace

def F4 (A : FibreData) : Prop :=
  (∀ (k : ℂ) (u : CD),
    ‖k‖^2 / (4 + ‖k‖^2) * ‖inclC u‖^2 ≤ (fibreEnergy k u u).re) ∧
  ∀ (k : ℂ) (t : ℝ≥0) (f : CV),
    ‖A.semigroup k t f‖ ≤ Real.exp (-(t : ℝ) * ‖k‖^2 / (4 + ‖k‖^2)) * ‖f‖

open private modePack_inner mode_pack_const mode_pack_norm mode_mean_parts
  mode_centered_norm_sq modeOne_value modeOne_common from Ginibre.Fluct.T2TiltedMode
open private tagLp shiftCLM shiftCLM_apply commonLp packLp packLp_ae packVal
  from Ginibre.Fluct.T2PartialFourierGraph
open private fibreTag tag_eq fibreEnergy_self packLp_inner_re realSlot_inner
  tiltedClosedForm graphRep_surjective tilted_energy
  from Ginibre.Fluct.T2FibreOperator
open private occFieldCLM from Ginibre.Fluct.T2PartialFourierRange
open private embed_inner from Ginibre.Dirichlet.BoundedResolventSpectrum

private def decayDirection (e : ℂ) : Lp Grad 2 ν :=
  Lp.const 2 ν (packGrad e 0)

private theorem norm_decayDirection (e : ℂ) : ‖decayDirection e‖ = ‖e‖ := by
  have hn := Lp.norm_const' (μ := ν) (p := 2) (c := packGrad e 0) (by norm_num) (by norm_num)
  change ‖Lp.const 2 ν (packGrad e 0)‖ = _
  rw [hn]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖packGrad e 0‖ ^ 2 = (inner ℂ (packGrad e 0) (packGrad e 0)).re := by
      rw [inner_self_eq_norm_sq_to_K]
      change _ = ((‖packGrad e 0‖ : ℂ)^2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    _ = ‖e‖ ^ 2 := by
      rw [modePack_inner]
      simp
      rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem decay_direction_freqShift (e k z : ℂ) :
    inner ℂ (packGrad e 0) (freqShift k z) =
      Complex.I * (inner ℝ e k : ℂ) * z := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  apply Complex.ext <;>
    simp [packGrad, freqShift, Complex.inner, RCLike.inner_apply,
      Complex.mul_re, Complex.mul_im] <;> ring

private theorem decay_shift_mean (e k : ℂ) (u : CD) :
    inner ℂ (decayDirection e) ((shiftCLM k).compLpL 2 ν (inclC u)) =
      Complex.I * (inner ℝ e k : ℂ) * inner ℂ oneC (inclC u) := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 ν (packGrad e 0), Lp.coeFn_const 2 ν (1 : ℂ),
    (shiftCLM k).coeFn_compLpL (inclC u)] with η hd h₁ hs
  change decayDirection e η = packGrad e 0 at hd
  change oneC η = 1 at h₁
  rw [hd, h₁, hs, shiftCLM_apply, decay_direction_freqShift]
  simp

private theorem decay_common_mean (e : ℂ) (u : CD) :
    inner ℂ (decayDirection e) (commonLp u) = 2 * inner ℂ (embed ν (force e)) (inclC u) := by
  let a := common u.ofLp.1
  let b := common u.ofLp.2
  let p : Lp ℂ 2 ν := Lp.const 2 ν e
  let pa (η : Conf) := inner ℝ (p η) (a η)
  let pb (η : Conf) := inner ℝ (p η) (b η)
  have ha : Integrable pa ν := L2.integrable_inner p a
  have hb : Integrable pb ν := L2.integrable_inner p b
  have he : inner ℂ (decayDirection e) (commonLp u) =
      (inner ℝ p a : ℂ) + Complex.I * (inner ℝ p b : ℂ) := by
    change inner ℂ (decayDirection e) (packLp ν (a,b)) = _
    simp only [L2.inner_def]
    change _ = Complex.ofReal (∫ η, pa η ∂ν) + Complex.I * Complex.ofReal (∫ η, pb η ∂ν)
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
      ← integral_add ha.ofReal (hb.ofReal.const_mul _)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 ν (packGrad e 0), Lp.coeFn_const 2 ν e,
      packLp_ae ν a b] with η hd hp hab
    change decayDirection e η = packGrad e 0 at hd
    change p η = e at hp
    rw [hd, hab, modePack_inner]
    simp [pa, pb, hp]
  have h₁ := Ginibre.Dyn.RelativeForm.force_pairing e u.ofLp.1
  have h₂ := Ginibre.Dyn.RelativeForm.force_pairing e u.ofLp.2
  change inner ℝ (force e) (RF.incl u.ofLp.1) = (1 / 2 : ℝ) * inner ℝ p a at h₁
  change inner ℝ (force e) (RF.incl u.ofLp.2) = (1 / 2 : ℝ) * inner ℝ p b at h₂
  rw [he, inclC, inner_add_right, inner_smul_right, embed_inner, embed_inner, h₁, h₂]
  push_cast
  ring

private theorem decay_force_orthogonal (e : ℂ) : inner ℂ (embed ν (force e)) oneC = 0 := by
  have h₁ : embed ν (Lp.const 2 ν (1 : ℝ)) = oneC := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (Lp.const 2 ν (1 : ℝ)),
      Lp.coeFn_const 2 ν (1 : ℝ), Lp.coeFn_const 2 ν (1 : ℂ)] with η hx hy hz
    change embed ν (Lp.const 2 ν (1 : ℝ)) η = Complex.ofRealCLM _ at hx
    change oneC η = 1 at hz
    rw [hx, hy, hz]
    rfl
  have h := Ginibre.Dyn.RelativeForm.force_pairing e modeOne
  rw [modeOne_value, modeOne_common, inner_zero_right, mul_zero] at h
  rw [← h₁, embed_inner]
  change (inner ℝ (force e) (Lp.const 2 ν (1 : ℝ)) : ℂ) = 0
  rw [h, Complex.ofReal_zero]

private theorem decay_force_norm_sq (e : ℂ) :
    ‖embed ν (force e)‖ ^ 2 = ‖e‖ ^ 2 / 2 := by
  have h' := Ginibre.Dyn.Force2.bDir_norm_sq e
  change ‖force e‖ ^ 2 = _ at h'
  calc
    ‖embed ν (force e)‖ ^ 2 = (inner ℂ (embed ν (force e)) (embed ν (force e))).re := by
      rw [inner_self_eq_norm_sq_to_K]
      change _ = ((‖embed ν (force e)‖ : ℂ)^2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    _ = ‖e‖ ^ 2 / 2 := by
      rw [embed_inner, Complex.ofReal_re, real_inner_self_eq_norm_sq, h']

private theorem decay_centered_occ (hP5 : P5Intrinsic) (u : CD) :
    ‖inclC u - inner ℂ oneC (inclC u) • oneC‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖occFieldCLM u‖ ^ 2 := by
  let a := u.ofLp.1
  let b := u.ofLp.2
  have ha := hP5 a
  have hb := hP5 b
  change ‖RF.incl a - Lp.const 2 ν (meanValue a)‖ ^ 2 ≤ _ at ha
  change ‖RF.incl b - Lp.const 2 ν (meanValue b)‖ ^ 2 ≤ _ at hb
  have hp : inclC u - inner ℂ oneC (inclC u) • oneC =
      packVal ν (RF.incl a - Lp.const 2 ν (meanValue a),
        RF.incl b - Lp.const 2 ν (meanValue b)) := by
    rw [mode_mean_parts, ← mode_pack_const]
    change packVal ν (RF.incl a, RF.incl b) - _ = _
    rw [← map_sub]
    rfl
  have ho : ‖occFieldCLM u‖ ^ 2 = ‖occ a‖ ^ 2 + ‖occ b‖ ^ 2 := by
    have hh := packLp_inner_re νs (occ a) (occ b) (occ a) (occ b)
    rwa [← realSlot_inner, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
  rw [hp, mode_pack_norm, ho]
  linarith

private theorem decay_mean_bound (k : ℂ) (u : CD) :
    ‖k‖ * ‖inner ℂ oneC (inclC u)‖ ≤
      ‖fibreTag k u‖ + Real.sqrt 2 * ‖inclC u - inner ℂ oneC (inclC u) • oneC‖ := by
  by_cases hk : k = 0
  · rw [hk, norm_zero, zero_mul]
    positivity
  let e := ‖k‖⁻¹ • k
  have hk0 : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have he : ‖e‖ = 1 := by
    rw [show e = ‖k‖⁻¹ • k from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hk0]
  have hek : inner ℝ e k = ‖k‖ := by
    rw [show e = ‖k‖⁻¹ • k from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq,
      pow_two, ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]
  let m := inner ℂ oneC (inclC u)
  let z := inclC u - m • oneC
  have hforce : inner ℂ (embed ν (force e)) z = inner ℂ (embed ν (force e)) (inclC u) := by
    rw [show z = inclC u - m • oneC from rfl, inner_sub_right, inner_smul_right,
      decay_force_orthogonal, mul_zero, sub_zero]
  have hp : inner ℂ (decayDirection e) (fibreTag k u) + 2 * inner ℂ (embed ν (force e)) z =
      Complex.I * (‖k‖ : ℂ) * m := by
    rw [tag_eq, tagLp, inner_sub_right, decay_shift_mean, decay_common_mean, hek, hforce]
    ring
  have hnorm : 2 * ‖embed ν (force e)‖ = Real.sqrt 2 := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, decay_force_norm_sq, he, Real.sq_sqrt (by norm_num)]
    norm_num
  change ‖k‖ * ‖m‖ ≤ ‖fibreTag k u‖ + Real.sqrt 2 * ‖z‖
  calc
    _ = ‖Complex.I * (‖k‖ : ℂ) * m‖ := by
      simp
    _ ≤ ‖inner ℂ (decayDirection e) (fibreTag k u)‖ + 2 * ‖inner ℂ (embed ν (force e)) z‖ := by
      rw [← hp]
      simpa [norm_mul] using norm_add_le (inner ℂ (decayDirection e) (fibreTag k u))
        (2 * inner ℂ (embed ν (force e)) z)
    _ ≤ _ := by
      have hx := norm_inner_le_norm (𝕜 := ℂ) (decayDirection e) (fibreTag k u)
      rw [norm_decayDirection, he, one_mul] at hx
      have hy := mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) (embed ν (force e)) z)
        (by norm_num : 0 ≤ (2 : ℝ))
      rw [← mul_assoc, hnorm] at hy
      exact add_le_add hx hy

/-- The frozen F4 rate from the single intrinsic occurrence-gradient inequality. -/
theorem ginInf_f4_energy_of_intrinsic (hP5 : P5Intrinsic) (k : ℂ) (u : CD) :
    ‖k‖^2 / (4 + ‖k‖^2) * ‖inclC u‖^2 ≤ (fibreEnergy k u u).re := by
  let r := ‖k‖
  let x := ‖fibreTag k u‖
  let y := ‖inclC u - inner ℂ oneC (inclC u) • oneC‖
  let m := ‖inner ℂ oneC (inclC u)‖
  let E := (fibreEnergy k u u).re
  have hy : y ^ 2 ≤ (1 / 2 : ℝ) * ‖occFieldCLM u‖ ^ 2 := decay_centered_occ hP5 u
  have hE : E = (x ^ 2 + ‖occFieldCLM u‖ ^ 2) / 2 := by
    change (fibreEnergy k u u).re = (‖fibreTag k u‖ ^ 2 + ‖occFieldCLM u‖ ^ 2) / 2
    rw [fibreEnergy_self]
    ring
  have hsum : x ^ 2 / 2 + y ^ 2 ≤ E := by linarith
  have hyE : y ^ 2 ≤ E := by linarith [sq_nonneg x]
  have hm : r * m ≤ x + Real.sqrt 2 * y := decay_mean_bound k u
  have hmSq : (r * m) ^ 2 ≤ (x + Real.sqrt 2 * y) ^ 2 :=
    (sq_le_sq₀ (by dsimp [r,m]; positivity) (by dsimp [x,y]; positivity)).mpr hm
  have hcs : (x + Real.sqrt 2 * y) ^ 2 ≤ 4 * (x ^ 2 / 2 + y ^ 2) := by
    have h₂ : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [sq_nonneg (x - Real.sqrt 2 * y), congrArg (fun a : ℝ => a * y^2) h₂]
  have htotal : ‖inclC u‖ ^ 2 = y ^ 2 + m ^ 2 := by
    dsimp only [y,m]
    rw [mode_centered_norm_sq]
    ring
  have hfirst : r ^ 2 * m ^ 2 ≤ 4 * E := by
    rw [← mul_pow]
    exact hmSq.trans (hcs.trans (mul_le_mul_of_nonneg_left hsum (by norm_num)))
  have hsecond := mul_le_mul_of_nonneg_left hyE (sq_nonneg r)
  have hbound : r ^ 2 * ‖inclC u‖ ^ 2 ≤ (4 + r ^ 2) * E := by
    rw [htotal]
    nlinarith only [hfirst, hsecond]
  change r ^ 2 / (4 + r ^ 2) * ‖inclC u‖ ^ 2 ≤ E
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity : 0 < 4 + r ^ 2)).mpr (by simpa only [mul_comm E] using hbound)

theorem ginInf_f4_of_intrinsic (hP5 : P5Intrinsic) : F4 fibreData := by
  refine ⟨ginInf_f4_energy_of_intrinsic hP5, ?_⟩
  intro k t f
  let F := tiltedClosedForm k
  have hgap (v : _) :
      (‖k‖ ^ 2 / (4 + ‖k‖ ^ 2)) * ‖F.incl v‖ ^ 2 ≤ F.energy v v := by
    obtain ⟨u,rfl⟩ := graphRep_surjective k v
    change _ * ‖inclC u‖ ^ 2 ≤ _
    rw [tilted_energy]
    exact ginInf_f4_energy_of_intrinsic hP5 k u
  have h := mode_complement_decay F (fun i : Empty => i.elim)
    (l := 0) (fun i => i.elim) (fun v _ => hgap v) (x := f) (fun i => i.elim) t
  change ‖fibreData.semigroup k t f‖ ≤ _ at h
  simpa only [← mul_div_assoc] using h

open private measurable_disp continuous_phase_right from Ginibre.Fluct.T2FibreLaw

def charAngular {V : Type*} [MeasurableSpace V] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (m : Measure V) (ξ : V) : ℂ :=
  ∫ x, Complex.exp ((inner ℝ ξ x : ℂ) * Complex.I) ∂m

private theorem decay_pathPairing_one (k : ℂ) (t : ℝ≥0) :
    (∫ w, phase k (disp t w) ∂baseLaw) =
      inner ℂ oneC (fibreData.semigroup k t oneC) := by
  let h : MemLp (fun _ : Conf => (1 : ℂ)) 2 ν := memLp_const _
  have he : h.toLp _ = oneC := Lp.ext
    (h.coeFn_toLp.trans (Lp.coeFn_const 2 ν (1 : ℂ)).symm)
  have hp := ginInf_f1EveryFrequency.2.2 k t _ _ h h measurable_const measurable_const
    ⟨1, by simp⟩
  rw [he] at hp
  simpa only [star_one, one_mul, mul_one] using hp

private theorem decay_pathFourier (hP5 : P5Intrinsic) (k : ℂ) (t : ℝ≥0) :
    ‖∫ w, phase k (disp t w) ∂baseLaw‖ ≤
      Real.exp (-(t : ℝ) * ‖k‖^2 / (4 + ‖k‖^2)) := by
  have h := (ginInf_f4_of_intrinsic hP5).2 k t oneC
  rw [mode_oneC_norm, mul_one] at h
  rw [decay_pathPairing_one]
  calc
    _ ≤ ‖oneC‖ * ‖fibreData.semigroup k t oneC‖ := norm_inner_le_norm _ _
    _ ≤ _ := by simpa only [mode_oneC_norm, one_mul] using h

private theorem charAngular_scaledLaw_eq (T : ℝ) (ξ : ℂ) :
    charAngular (scaledLaw T) ξ =
      ∫ w, phase ((Real.sqrt T)⁻¹ • ξ) (disp T.toNNReal w) ∂baseLaw := by
  let c := (Real.sqrt T)⁻¹
  have hm : Measurable (fun w : JP => c • disp T.toNNReal w) :=
    (measurable_disp _).const_smul c
  change (∫ z, phase ξ z ∂baseLaw.map (fun w : JP => c • disp T.toNNReal w)) = _
  rw [integral_map hm.aemeasurable (continuous_phase_right ξ).aestronglyMeasurable]
  apply integral_congr_ae
  exact .of_forall fun w => by
    change phase ξ (c • disp T.toNNReal w) = phase (c • ξ) (disp T.toNNReal w)
    rw [phase, phase, real_inner_smul_right, real_inner_smul_left]

/-- The exact planar bound on the characteristic function at diffusive scale. -/
theorem ginInf_scaled_charAngular_decay_of_intrinsic (hP5 : P5Intrinsic)
    (T : ℝ) (hT : 0 < T) (ξ : ℂ) :
    ‖charAngular (scaledLaw T) ξ‖ ≤ Real.exp (-‖ξ‖^2 / (4 + ‖ξ‖^2 / T)) := by
  rw [charAngular_scaledLaw_eq]
  have h := decay_pathFourier hP5 ((Real.sqrt T)⁻¹ • ξ) T.toNNReal
  have hs : ‖(Real.sqrt T)⁻¹ • ξ‖ ^ 2 = ‖ξ‖ ^ 2 / T := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      Real.sq_sqrt hT.le, div_eq_mul_inv, mul_comm]
  rw [Real.coe_toNNReal _ hT.le, hs] at h
  rwa [show -T * (‖ξ‖ ^ 2 / T) = -‖ξ‖ ^ 2 by field_simp] at h

/-- The high-frequency clause of E1Fourier with prefactor one, in every direction. -/
theorem ginInf_scaled_charAngular_outer_of_intrinsic (hP5 : P5Intrinsic)
    (δ : ℝ) (hδ : 0 < δ) (T : ℝ) (hT : 0 < T) (ξ : ℂ)
    (hξ : δ * Real.sqrt T ≤ ‖ξ‖) :
    ‖charAngular (scaledLaw T) ξ‖ ≤ Real.exp (-(δ^2 / (4 + δ^2)) * T) := by
  have hs : δ^2 ≤ ‖ξ‖^2 / T := by
    apply (le_div_iff₀ hT).mpr
    have hsq := (sq_le_sq₀ (mul_nonneg hδ.le (Real.sqrt_nonneg _)) (norm_nonneg _)).mpr hξ
    rwa [mul_pow, Real.sq_sqrt hT.le] at hsq
  have hmono : δ^2 / (4 + δ^2) ≤ (‖ξ‖^2 / T) / (4 + ‖ξ‖^2 / T) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [show 4 * δ^2 ≤ 4 * (‖ξ‖^2 / T) by linarith only [hs]]
  refine (ginInf_scaled_charAngular_decay_of_intrinsic hP5 T hT ξ).trans (Real.exp_le_exp.mpr ?_)
  calc
    -‖ξ‖^2 / (4 + ‖ξ‖^2 / T) =
        -((‖ξ‖^2 / T) / (4 + ‖ξ‖^2 / T)) * T := by ring_nf; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (neg_le_neg hmono) hT.le

end Ginibre.Fluct.T2
