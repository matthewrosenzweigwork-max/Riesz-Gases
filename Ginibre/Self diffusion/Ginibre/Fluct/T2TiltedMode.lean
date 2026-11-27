import Ginibre.Fluct.T2CorePins
import Ginibre.Fluct.T2FibreOperator
import Ginibre.Fluct.T2PalmPins
import Ginibre.Fluct.PalmGap
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! Real-frequency mode identities and estimates for the pinned variational fibres. -/

noncomputable section

namespace Ginibre.Fluct.T2

open Ginibre.Fluct.T2.Core
open Ginibre.Dirichlet
open Ginibre.ConfSpace
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology ComplexInnerProductSpace RealInnerProductSpace ContDiff

structure ModeData where
  vec : ℂ → CD
  eigenvalue : ℂ → ℝ
  frequencyRadius : ℝ
  K : ℝ
  a₄ : ℝ
  l₆ : ℝ
  quadratic : D

def amp (L : ModeData) (k : ℂ) : ℝ := (‖inclC (L.vec k)‖ ^ 2)⁻¹

def F2 (L : ModeData) (u : D) : Prop :=
  Poisson 1 u ∧ 0 < L.frequencyRadius ∧ inclC (L.vec 0) = oneC ∧
  (∀ k : ℂ, ‖k‖ < L.frequencyRadius →
    (∫ η, valueC (L.vec k) η ∂ν) = 1 ∧
    ∀ j : CD, fibreEnergy k j (L.vec k) =
      (L.eigenvalue k : ℂ) * inner ℂ (inclC j) (inclC (L.vec k))) ∧
  (∀ k l : ℂ, ‖k‖ < L.frequencyRadius → ‖k‖ = ‖l‖ →
    L.eigenvalue k = L.eigenvalue l ∧ amp L k = amp L l) ∧
  (∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℂ, ‖k‖ < L.frequencyRadius →
    |L.eigenvalue k - (d * ‖k‖^2/2 - L.K * ‖k‖^4 + L.l₆ * ‖k‖^6)| ≤ B * ‖k‖^8 ∧
    |amp L k - (1 - c * ‖k‖^2 + L.a₄ * ‖k‖^4)| ≤ B * ‖k‖^6) ∧
  ∃ one : D, RF.incl one = Lp.const 2 ν (1 : ℝ) ∧
    Tendsto (fun r : ℝ => ‖L.vec (r : ℂ) -
      WithLp.toLp 2 (one + (r^2 : ℝ) • L.quadratic, r • u)‖ / r^2) (𝓝[≠] 0) (𝓝 0)

def F3Real (A : FibreData) (L : ModeData) : Prop :=
  (∀ (k : ℂ) (t : ℝ≥0), ‖k‖ < L.frequencyRadius →
    A.semigroup k t (inclC (L.vec k)) =
      (Real.exp (-(t : ℝ) * L.eigenvalue k) : ℂ) • inclC (L.vec k)) ∧
  ∃ b B : ℝ, 0 < b ∧ 0 ≤ B ∧ ∀ (k : ℂ) (t : ℝ≥0), ‖k‖ < L.frequencyRadius →
    ‖inner ℂ oneC (A.semigroup k t oneC) -
      ((amp L k * Real.exp (-(t : ℝ) * L.eigenvalue k) : ℝ) : ℂ)‖ ≤
        B * Real.exp (-b * (t : ℝ))

section Semigroup

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (F : ClosedForm V E)

open private deriv_one comm_one from Ginibre.Dirichlet.FormSemigroup

private theorem mode_resolvent {u : E} {l : ℝ}
    (he : ∀ v, F.energy u v = l * inner ℝ (F.incl u) (F.incl v))
    (a : ℝ) (ha : 0 < a) :
    F.resolvent a ha ((a + l) • F.incl u) = F.incl u := by
  apply congrArg F.incl
  symm
  apply F.solve_unique ha
  intro v
  rw [he, real_inner_smul_left, add_mul, add_comm]

/-- A variational eigenvector of a closed form is an eigenvector of its semigroup. -/
theorem mode_semigroup_of_energy {u : E} {l : ℝ}
    (he : ∀ v, F.energy u v = l * inner ℝ (F.incl u) (F.incl v)) (t : ℝ≥0) :
    F.semigroup t (F.incl u) = Real.exp (-(t : ℝ) * l) • F.incl u := by
  let x := (1 + l) • F.incl u
  have hx : F.resolvent 1 zero_lt_one x = F.incl u := mode_resolvent F he 1 zero_lt_one
  let f := fun s : ℝ => Real.exp (s * l) • F.semigroup s.toNNReal (F.incl u)
  have hc : Continuous f :=
    ((continuous_id.mul continuous_const).rexp).smul
      ((F.semigroup_continuous _).comp continuous_real_toNNReal)
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt f 0 s := by
    have hh := deriv_one F.isAssociated hs x
    rw [hx, show F.incl u - x = (-l) • F.incl u by dsimp [x]; module, map_smul] at hh
    refine ((((hasDerivAt_id s).mul_const l).exp.smul hh) : HasDerivAt f _ s).congr_deriv ?_
    simp only [id_eq, one_mul]
    module
  have hconst : f (t : ℝ) = f 0 := by
    rcases eq_or_lt_of_le t.2 with hz | ht
    · exact congrArg f hz.symm
    · apply ext_inner_right ℝ
      intro y
      let g := fun s : ℝ => inner ℝ (f s) y
      have hg (s : ℝ) (hs : 0 < s) : HasDerivAt g 0 s := by
        simpa [g] using (hd s hs).inner ℝ (hasDerivAt_const s y)
      obtain ⟨s, hs, hh⟩ := exists_deriv_eq_slope g ht
        (hc.inner continuous_const).continuousOn
        (fun s hs => (hg s hs.1).differentiableAt.differentiableWithinAt)
      rw [(hg s hs.1).deriv, sub_zero, eq_comm, div_eq_zero_iff] at hh
      exact sub_eq_zero.mp (hh.resolve_right ht.ne')
  simp only [f, Real.toNNReal_coe] at hconst
  simp only [zero_mul, Real.exp_zero, Real.toNNReal_zero, F.semigroup_zero,
    one_apply_eq_self, one_smul] at hconst
  have hh := congrArg (fun z : V => Real.exp (-(t : ℝ) * l) • z) hconst
  rw [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul] at hh
  simpa only [neg_mul] using hh

/-- An energy bound on the orthogonal complement of a variational eigenvector
gives the same exponential bound for the associated semigroup on that complement. -/
theorem mode_complement_decay {ι : Type*} (u : ι → E) {l b : ℝ}
    (he : ∀ i v, F.energy (u i) v = l * inner ℝ (F.incl (u i)) (F.incl v))
    (hgap : ∀ v, (∀ i, inner ℝ (F.incl (u i)) (F.incl v) = 0) →
      b * ‖F.incl v‖ ^ 2 ≤ F.energy v v)
    {x : V} (hx : ∀ i, inner ℝ (F.incl (u i)) x = 0) (t : ℝ≥0) :
    ‖F.semigroup t x‖ ≤ Real.exp (-(t : ℝ) * b) * ‖x‖ := by
  let U := fun i => F.incl (u i)
  let R := F.resolvent 1 zero_lt_one
  have hR (i : ι) (a : ℝ) (ha : 0 < a) (y : V) (hy : inner ℝ (U i) y = 0) :
      inner ℝ (U i) (F.resolvent a ha y) = 0 := by
    by_cases hU : U i = 0
    · simp [hU]
    have hnorm : 0 < ‖U i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hU)
    have hl : 0 ≤ l := by
      have h := F.nonneg (u i)
      rw [he i, real_inner_self_eq_norm_sq] at h
      exact nonneg_of_mul_nonneg_left h hnorm
    have hh := mode_resolvent F (he i) a ha
    rw [map_smul] at hh
    change (a + l) • F.resolvent a ha (U i) = U i at hh
    have hp : 0 < a + l := add_pos_of_pos_of_nonneg ha hl
    have hi := congrArg (fun q : V => inner ℝ q y) hh
    simp only [real_inner_smul_left, hy] at hi
    rw [← F.resolvent_symm a ha] 
    exact (mul_eq_zero.mp hi).resolve_left hp.ne'
  have hS (i : ι) (s : ℝ≥0) (z : V) (hz : inner ℝ (U i) z = 0) :
      inner ℝ (U i) (F.semigroup s z) = 0 := by
    rw [← F.semigroup_symm, show F.semigroup s (U i) = Real.exp (-(s : ℝ) * l) • U i from
      mode_semigroup_of_energy F (he i) s, real_inner_smul_left, hz, mul_zero]
  have onRange (y : V) (hy : ∀ i, inner ℝ (U i) y = 0) :
      ‖F.semigroup t (R y)‖ ≤ Real.exp (-(t : ℝ) * b) * ‖R y‖ := by
    let q := fun s : ℝ => F.semigroup s.toNNReal (R y)
    let g := fun s : ℝ => Real.exp (2 * s * b) * ‖q s‖ ^ 2
    have hc : Continuous g :=
      (((continuous_const.mul continuous_id).mul continuous_const).rexp).mul
        (((F.semigroup_continuous _).comp continuous_real_toNNReal).norm.pow 2)
    have hq (s : ℝ) (hs : 0 < s) : HasDerivAt q (q s - F.semigroup s.toNNReal y) s := by
      simpa only [q, R, map_sub] using deriv_one F.isAssociated hs y
    have hg (s : ℝ) (hs : 0 < s) :
        HasDerivAt g (Real.exp (2 * s * b) *
          (2 * b * ‖q s‖ ^ 2 + 2 * inner ℝ (q s) (q s - F.semigroup s.toNNReal y))) s := by
      have h := ((((hasDerivAt_id s).const_mul 2).mul_const b).exp).mul (hq s hs).norm_sq
      refine (h : HasDerivAt g _ s).congr_deriv ?_
      simp only [id_eq]
      ring
    have hanti : AntitoneOn g (Ici (0 : ℝ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc.continuousOn
      · rw [interior_Ici]
        exact fun s hs => (hg s hs).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        rw [(hg s hs).deriv]
        let v := F.solve 1 zero_lt_one (F.semigroup s.toNNReal y)
        have hv : F.incl v = q s := (comm_one F.isAssociated y s.toNNReal).symm
        have he' := F.solve_spec 1 zero_lt_one (F.semigroup s.toNNReal y) v
        rw [← hv, inner_sub_right, real_inner_self_eq_norm_sq,
          real_inner_comm (F.semigroup s.toNNReal y) (F.incl v)]
        have hb := hgap v (fun i => hv ▸ hS i s.toNNReal (R y) (hR i 1 zero_lt_one y (hy i)))
        rw [real_inner_self_eq_norm_sq] at he'
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hh : g (t : ℝ) ≤ g 0 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr t.2) t.2
    simp only [g, q] at hh
    simp only [mul_zero, zero_mul, Real.exp_zero, Real.toNNReal_zero,
      F.semigroup_zero, one_apply_eq_self, one_mul] at hh
    have hsquare : (Real.exp ((t : ℝ) * b) * ‖F.semigroup t (R y)‖)^2 ≤ ‖R y‖^2 := by
      rw [mul_pow, sq, ← Real.exp_add]
      have heq : (t : ℝ) * b + (t : ℝ) * b = 2 * (t : ℝ) * b := by ring
      rw [heq]
      rw [show (t : ℝ).toNNReal = t from NNReal.eq (Real.coe_toNNReal _ t.2)] at hh
      exact hh
    have hnorm := (sq_le_sq₀ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (norm_nonneg _)).mp hsquare
    have hm := mul_le_mul_of_nonneg_left hnorm (Real.exp_pos (-(t : ℝ) * b)).le
    rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul] at hm
    simpa only [neg_mul] using hm
  apply le_of_tendsto_of_tendsto' ((F.semigroup t).continuous.tendsto x |>.comp
    (F.tendsto_J x) |>.norm)
    ((continuous_const.mul continuous_norm).tendsto x |>.comp (F.tendsto_J x))
  intro n
  let a : ℝ := (n : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  let y := a • (x + (1-a) • F.resolvent a ha x)
  have hval : R y = F.J n x := by
    change F.resolvent 1 zero_lt_one
      (a • (x + (1-a) • F.resolvent a ha x)) = a • F.resolvent a ha x
    rw [map_smul, F.resolvent_shift zero_lt_one ha]
  have hy : ∀ i, inner ℝ (U i) y = 0 := by
    intro i
    dsimp only [y]
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right,
      hx i, hR i a ha x (hx i), mul_zero, zero_add, mul_zero]
  change ‖F.semigroup t (F.J n x)‖ ≤ _
  convert onRange y hy using 1 <;> simp only [Function.comp_apply, Pi.mul_apply, hval]

end Semigroup

open private realCV_inner graphRep graphRep_surjective graphValue_coord tiltedClosedForm
  tilted_energy from Ginibre.Fluct.T2FibreOperator

private theorem tilted_mode_eq (k : ℂ) (u : CD) (l : ℝ)
    (hu : ∀ j : CD, fibreEnergy k j u = (l : ℂ) * inner ℂ (inclC j) (inclC u))
    (v : _) : (tiltedClosedForm k).energy (graphRep k u) v =
      l * inner ℝ ((tiltedClosedForm k).incl (graphRep k u)) ((tiltedClosedForm k).incl v) := by
  obtain ⟨j,rfl⟩ := graphRep_surjective k v
  change _ = l * inner ℝ (inclC u) (inclC j)
  rw [tilted_energy, hu, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, ← realCV_inner, real_inner_comm]

/-- The exact variational eigen-equation implies the first clause of F3Real at
each frequency for the existing fibre, including time zero. -/
theorem fibre_semigroup_mode_of_energy (k : ℂ) (u : CD) (l : ℝ)
    (hu : ∀ j : CD, fibreEnergy k j u = (l : ℂ) * inner ℂ (inclC j) (inclC u))
    (t : ℝ≥0) :
    fibreData.semigroup k t (inclC u) = (Real.exp (-(t : ℝ) * l) : ℂ) • inclC u :=
  mode_semigroup_of_energy _ (tilted_mode_eq k u l hu) t

section CenteredPalm

open private realMean realMean_apply from Ginibre.Fluct.PalmGap

private theorem mode_one_triple_mem :
    (Lp.const 2 ν (1 : ℝ), 0, 0) ∈ Ginibre.Dyn.RelClosable.rawRelativeSectorGraph := by
  let κ := Ginibre.Core.kinD
  have hD : κ.D (1 : Conf → ℝ) = 0 := by
    funext η
    exact gradient_const (𝕜 := ℝ) (0 : ℂ) (1 : ℝ)
  have hZ : κ.grad (1 : Conf → ℝ) = 0 := by
    funext p
    exact gradient_const (𝕜 := ℝ) (0 : ℂ) (1 : ℝ)
  refine ⟨κ.trialOf 1, ⟨1, Ginibre.Dyn.TaggedForm.one_mem_Csector, rfl⟩,
    Lp.coeFn_const 2 ν 1, ?_, ?_⟩
  · change ⇑(0 : Ginibre.Dyn.RelativeForm.DSlot) =ᵐ[ν] κ.D 1
    rw [hD]
    exact Lp.coeFn_zero ℂ 2 ν
  · change ⇑(0 : Ginibre.Dyn.RelativeForm.ZSlot) =ᵐ[νs] κ.grad 1
    rw [hZ]
    exact Lp.coeFn_zero ℂ 2 νs

/-- Constant one, embedded through its actual finite-energy core triple. -/
def modeOne : D := Ginibre.Dyn.RelativeForm.coreEmbed
  ⟨(Lp.const 2 ν (1 : ℝ), 0, 0), mode_one_triple_mem⟩

theorem modeOne_triple :
    (RF.incl modeOne, common modeOne, occ modeOne) = (Lp.const 2 ν (1 : ℝ), 0, 0) := by
  change Ginibre.Dyn.RelativeForm.tripleCLM modeOne = _
  exact Ginibre.Dyn.RelativeForm.triple_coreEmbed
    ⟨(Lp.const 2 ν (1 : ℝ), 0, 0), mode_one_triple_mem⟩

private theorem modeOne_value : RF.incl modeOne = Lp.const 2 ν (1 : ℝ) :=
  congrArg Prod.fst modeOne_triple

private theorem modeOne_common : common modeOne = 0 :=
  congrArg (fun p : Ginibre.Dyn.RelativeForm.V × Ginibre.Dyn.RelativeForm.Der => p.2.1)
    modeOne_triple

private theorem modeOne_occ : occ modeOne = 0 :=
  congrArg (fun p : Ginibre.Dyn.RelativeForm.V × Ginibre.Dyn.RelativeForm.Der => p.2.2)
    modeOne_triple

private theorem modeOne_energy_left (v : D) : RF.energy modeOne v = 0 := by
  change (1 / 2 : ℝ) * (inner ℝ (common modeOne) (common v)
    + inner ℝ (occ modeOne) (occ v)) = 0
  rw [modeOne_common, modeOne_occ]
  simp

private theorem mean_modeOne : meanValue modeOne = 1 := by
  change (∫ η, RF.incl modeOne η ∂ν) = _
  rw [modeOne_value,
    integral_congr_ae (Lp.coeFn_const 2 ν (1 : ℝ))]
  simp

private def domainMean : D →L[ℝ] ℝ := realMean.comp RF.incl

private theorem domainMean_apply (u : D) : domainMean u = meanValue u :=
  realMean_apply (RF.incl u)

private def modeShiftedEnergy : D →L[ℝ] D →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((innerSL ℝ).bilinearComp common common +
    (innerSL ℝ).bilinearComp occ occ) +
    (innerSL ℝ).bilinearComp domainMean domainMean

private theorem modeShiftedEnergy_apply (u v : D) :
    modeShiftedEnergy u v = RF.energy u v + domainMean u * domainMean v := by
  change RF.energy u v + inner ℝ (domainMean u) (domainMean v) = _
  simp [RCLike.inner_apply, mul_comm]

set_option maxHeartbeats 1200000 in
/-- The intrinsic P5 target gives the unique centered weak Poisson solve. The
rank-one mean term makes the variational equation coercive on the full domain. -/
theorem mode_poisson_of_intrinsic (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) (e : ℂ) :
    ∃! u : D, Poisson e u := by
  have hco : IsCoercive modeShiftedEnergy := by
    refine ⟨(1 / 3 : ℝ), by norm_num, fun u => ?_⟩
    have hi := hP5 u
    change ‖RF.incl u - Lp.const 2 ν (meanValue u)‖ ^ 2 ≤ _ at hi
    let f := RF.incl u
    let m := meanValue u
    let g := Lp.const 2 ν m
    have hg : ‖g‖ = ‖m‖ := by
      change ‖Lp.const 2 ν m‖ = _
      simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one] using
        (Lp.norm_const' (μ := ν) (p := 2) (c := m) (by norm_num) (by norm_num))
    have ht : ‖f‖ ≤ ‖f - g‖ + ‖g‖ := by simpa using norm_add_le (f-g) g
    have ht₂ := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ht
    have ht₃ : ‖f‖^2 ≤ 2 * (‖f - g‖^2 + m^2) := by
      rw [hg, Real.norm_eq_abs] at ht₂
      nlinarith [sq_nonneg (‖f - g‖ - |m|), sq_abs m]
    have h := RF.graph_norm_sq u
    have hE : RF.energy u u = (1/2 : ℝ) * (‖common u‖ ^ 2 + ‖occ u‖ ^ 2) := by
      change (1/2 : ℝ) * (inner ℝ (common u) (common u) + inner ℝ (occ u) (occ u)) = _
      simp only [real_inner_self_eq_norm_sq]
    change ‖f-g‖^2 ≤ (1/2 : ℝ) * ‖occ u‖^2 at hi
    change ‖u‖^2 = ‖f‖^2 + RF.energy u u at h
    rw [modeShiftedEnergy_apply, domainMean_apply]
    change (1/3 : ℝ) * ‖u‖ * ‖u‖ ≤ RF.energy u u + m * m
    nlinarith [sq_nonneg ‖common u‖, sq_nonneg m]
  let y := RF.incl.adjoint (force e)
  let u := hco.continuousLinearEquivOfBilin.symm y
  have hcalc (v j : D) :
      inner ℝ (hco.continuousLinearEquivOfBilin v) j = modeShiftedEnergy v j :=
    hco.continuousLinearEquivOfBilin_apply v j
  have hu (j : D) : modeShiftedEnergy u j = inner ℝ (force e) (RF.incl j) := by
    calc
      _ = inner ℝ (hco.continuousLinearEquivOfBilin u) j := (hcalc u j).symm
      _ = inner ℝ y j := by rw [show hco.continuousLinearEquivOfBilin u = y from
        hco.continuousLinearEquivOfBilin.apply_symm_apply y]
      _ = _ := RF.incl.adjoint_inner_left _ _
  have hz : inner ℝ (force e) (RF.incl modeOne) = 0 := by
    rw [Ginibre.Dyn.RelativeForm.force_pairing, modeOne_common, inner_zero_right, mul_zero]
  have hm : meanValue u = 0 := by
    have hv := hu modeOne
    simpa only [modeShiftedEnergy_apply, RF.energy_symm u modeOne, modeOne_energy_left,
      domainMean_apply, mean_modeOne, mul_one, zero_add, hz] using hv
  refine ⟨u, ⟨hm, fun j => ?_⟩, ?_⟩
  · simpa only [modeShiftedEnergy_apply, domainMean_apply, hm, zero_mul, add_zero] using hu j
  · intro v hv
    apply hco.continuousLinearEquivOfBilin.injective
    apply ext_inner_right ℝ
    intro j
    rw [hcalc v j, hcalc u j, hu j, modeShiftedEnergy_apply, domainMean_apply, hv.1, zero_mul, add_zero]
    exact hv.2 j

/-- The intrinsic P5 bound eliminates a zero-rate component of the centered
Poisson solution and pins the amplitude coefficient to its squared value norm. -/
theorem mode_c_eq_norm_sq_of_intrinsic (hP5 : Ginibre.Fluct.Palm.P5Intrinsic)
    {u : D} (hu : Poisson 1 u) : c = ‖RF.incl u‖ ^ 2 := by
  let K := Ginibre.Dyn.PalmVarianceCoefficient.K
  apply c_eq_norm_sq_of_poisson_orthogonal hu
  intro w hw
  have hG := Ginibre.Dyn.PalmVarianceCoefficient.halfGraph_relativeForm
  obtain ⟨v,hv⟩ : (w : Ginibre.Dyn.RelativeForm.V) ∈ range RF.incl :=
    hG.1.choose_spec.1 ▸ w.property
  have hz : Ginibre.Dyn.PalmVarianceCoefficient.squareRootValue v = 0 := by
    rw [← hw]
    exact (K.mem_graph_snd_inj (K.mem_graph w)
      (Ginibre.Dyn.PalmVarianceCoefficient.squareRootValue_mem_graph v) hv.symm).symm
  have he := (Ginibre.Dyn.PalmVarianceCoefficient.squareRootValue_norm_sq v).symm
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at he
  have hocc : ‖occ v‖ ^ 2 = 0 := by
    change (1/2 : ℝ) * (inner ℝ (common v) (common v) + inner ℝ (occ v) (occ v)) = 0 at he
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
    nlinarith [sq_nonneg ‖common v‖, sq_nonneg ‖occ v‖]
  have hi := hP5 v
  change ‖RF.incl v - Lp.const 2 ν (meanValue v)‖ ^ 2 ≤ (1/2 : ℝ) * ‖occ v‖ ^ 2 at hi
  have hconst : RF.incl v = Lp.const 2 ν (meanValue v) := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [hocc, mul_zero] at hi
    nlinarith [norm_nonneg (RF.incl v - Lp.const 2 ν (meanValue v))]
  rw [← hv, hconst]
  have hLp : Lp.const 2 ν (meanValue v) = meanValue v • Lp.const 2 ν (1 : ℝ) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_const 2 ν (meanValue v), Lp.coeFn_const 2 ν (1 : ℝ),
      Lp.coeFn_smul (meanValue v) (Lp.const 2 ν (1 : ℝ))] with η h₁ h₂ h₃
    rw [h₁, h₃, Pi.smul_apply, h₂]
    simp
  have hmean : inner ℝ (RF.incl u) (Lp.const 2 ν (1 : ℝ)) = 0 :=
    (real_inner_comm _ _).trans ((domainMean_apply u).trans hu.1)
  rw [hLp, real_inner_smul_right, hmean, mul_zero]

end CenteredPalm

section Projection

open private packVal packVal_ae inclC_ae packLp from Ginibre.Fluct.T2PartialFourierGraph
open private occFieldCLM from Ginibre.Fluct.T2PartialFourierRange
open private packVal_inner_re packLp_inner_re fibreEnergy_slots fibreTag realSlot_inner
  from Ginibre.Fluct.T2FibreOperator

theorem mode_oneC_norm : ‖oneC‖ = 1 := by
  exact (Ginibre.Dyn.RelativeForm.norm_direction_const 1).trans norm_one

theorem mode_mean_pairing (u : CD) :
    inner ℂ oneC (inclC u) = ∫ η, valueC u η ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 ν (1 : ℂ), inclC_ae u] with η h₁ hu
  change oneC η = 1 at h₁
  rw [h₁, hu]
  simp [RCLike.inner_apply]

private theorem mode_pack_const (a b : ℝ) :
    packVal ν (Lp.const 2 ν a, Lp.const 2 ν b) =
      ((a : ℂ) + Complex.I * b) • oneC := by
  apply Lp.ext
  filter_upwards [packVal_ae ν (Lp.const 2 ν a) (Lp.const 2 ν b),
    Lp.coeFn_const 2 ν a, Lp.coeFn_const 2 ν b,
    Lp.coeFn_smul ((a : ℂ) + Complex.I * b) oneC, Lp.coeFn_const 2 ν (1 : ℂ)]
    with η hh ha hb hs ho
  change oneC η = 1 at ho
  rw [hh, ha, hb, hs, Pi.smul_apply, smul_eq_mul, ho, mul_one]
  rfl

private theorem mode_pack_norm (a b : Ginibre.Dyn.RelativeForm.V) :
    ‖packVal ν (a,b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simpa only [← realCV_inner, real_inner_self_eq_norm_sq] using packVal_inner_re ν a b a b

private theorem mode_mean_parts (v : CD) :
    inner ℂ oneC (inclC v) = (meanValue v.ofLp.1 : ℂ) + Complex.I * meanValue v.ofLp.2 := by
  let a := RF.incl v.ofLp.1
  let b := RF.incl v.ofLp.2
  have ha : Integrable a ν := (Lp.memLp a).integrable (by norm_num)
  have hb : Integrable b ν := (Lp.memLp b).integrable (by norm_num)
  have hae := packVal_ae ν a b
  have hh : Integrable (fun η => (a η : ℂ) + Complex.I * (b η : ℂ)) ν :=
    (ha.ofReal.add (hb.ofReal.const_mul _))
  rw [mode_mean_pairing]
  change (∫ η, (a η : ℂ) + Complex.I * (b η : ℂ) ∂ν) = _
  rw [integral_add ha.ofReal (hb.ofReal.const_mul _), integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal]
  rfl

private theorem mode_centered_norm_sq (v : CD) :
    ‖inclC v - inner ℂ oneC (inclC v) • oneC‖ ^ 2 =
      ‖inclC v‖ ^ 2 - ‖inner ℂ oneC (inclC v)‖ ^ 2 := by
  let a := inner ℂ oneC (inclC v)
  have hs : inner ℂ (inclC v) oneC = star a := (inner_conj_symm (inclC v) oneC).symm
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, hs, norm_smul, mode_oneC_norm, mul_one]
  change ‖inclC v‖ ^ 2 - 2 * (a * star a).re + ‖a‖ ^ 2 = _
  have hh : a * star a = (‖a‖ : ℂ)^2 := RCLike.mul_conj a
  rw [hh, ← Complex.ofReal_pow, Complex.ofReal_re]
  dsimp only [a]
  ring

/-- The intrinsic occurrence-gradient inequality at the ordinary form
controls the centered value at every tilted frequency. -/
theorem mode_centered_fibre_bound (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) (k : ℂ) (v : CD) :
    ‖inclC v‖ ^ 2 - ‖inner ℂ oneC (inclC v)‖ ^ 2 ≤ (fibreEnergy k v v).re := by
  let a := v.ofLp.1
  let b := v.ofLp.2
  have ha := hP5 a
  have hb := hP5 b
  change ‖RF.incl a - Lp.const 2 ν (meanValue a)‖ ^ 2 ≤ _ at ha
  change ‖RF.incl b - Lp.const 2 ν (meanValue b)‖ ^ 2 ≤ _ at hb
  have hp : inclC v - inner ℂ oneC (inclC v) • oneC =
      packVal ν (RF.incl a - Lp.const 2 ν (meanValue a),
        RF.incl b - Lp.const 2 ν (meanValue b)) := by
    rw [mode_mean_parts, ← mode_pack_const]
    change packVal ν (RF.incl a, RF.incl b) - _ = _
    rw [← map_sub]
    rfl
  have ho : ‖occFieldCLM v‖ ^ 2 = ‖occ a‖ ^ 2 + ‖occ b‖ ^ 2 := by
    have hh := packLp_inner_re νs (occ a) (occ b) (occ a) (occ b)
    rwa [← realSlot_inner, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
  rw [← mode_centered_norm_sq, hp, mode_pack_norm, fibreEnergy_slots,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul, Complex.add_re, ← realSlot_inner, ← realSlot_inner,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ho]
  linarith [sq_nonneg ‖fibreTag k v‖]

open private fibreScale incl_scale energy_scale_right from Ginibre.Fluct.T2FibreOperator

/-- A normalized variational mode within one half of the constant in L² has an
exponentially decaying complementary scalar matrix element. -/
theorem mode_matrix_remainder (hP5 : Ginibre.Fluct.Palm.P5Intrinsic)
    (k : ℂ) (u : CD) (l : ℝ) (hm : (∫ η, valueC u η ∂ν) = 1)
    (he : ∀ j : CD, fibreEnergy k j u = (l : ℂ) * inner ℂ (inclC j) (inclC u))
    (hnear : ‖inclC u - oneC‖ ≤ 1 / 2) (t : ℝ≥0) :
    ‖inner ℂ oneC (fibreData.semigroup k t oneC) -
      (((‖inclC u‖ ^ 2)⁻¹ * Real.exp (-(t : ℝ) * l) : ℝ) : ℂ)‖ ≤
      Real.exp (-(3 / 4 : ℝ) * (t : ℝ)) := by
  let e := inclC u
  let A := fibreData.semigroup k t
  let coeff : ℝ := (‖e‖ ^ 2)⁻¹
  let r := oneC - (coeff : ℂ) • e
  have hm₁ : inner ℂ oneC e = 1 := (mode_mean_pairing u).trans hm
  have hm₂ : inner ℂ e oneC = 1 := by rw [← inner_conj_symm, hm₁, map_one]
  have he0 : e ≠ 0 := by intro h; simp [h] at hm₁
  have hn : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr he0)
  have hr : inner ℂ e r = 0 := by
    rw [show r = oneC - (coeff : ℂ) • e from rfl, inner_sub_right, inner_smul_right,
      hm₂, inner_self_eq_norm_sq_to_K]
    apply sub_eq_zero.mpr
    rw [← RCLike.ofReal_pow]
    change (1 : ℂ) = (coeff : ℂ) * ((‖e‖ ^ 2 : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, show coeff = (‖e‖ ^ 2)⁻¹ from rfl,
      inv_mul_cancel₀ hn, Complex.ofReal_one]
  have hnro : ‖r‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    have hr' : inner ℝ ((coeff : ℂ) • e) r = 0 := by
      rw [realCV_inner, inner_smul_left, hr, mul_zero, Complex.zero_re]
    have hh := norm_add_sq_real ((coeff : ℂ) • e) r
    rw [hr', mul_zero, add_zero, show (coeff : ℂ) • e + r = oneC by dsimp [r]; abel,
      mode_oneC_norm] at hh
    linarith [sq_nonneg ‖(coeff : ℂ) • e‖]

  let uI := fibreScale Complex.I u
  have huI : inclC uI = Complex.I • e := incl_scale Complex.I u
  have heI (j : CD) : fibreEnergy k j uI = (l : ℂ) * inner ℂ (inclC j) (inclC uI) := by
    rw [energy_scale_right, he, huI, inner_smul_right]
    ring
  let w := fun i : Bool => if i then graphRep k uI else graphRep k u
  have hE (i : Bool) (j : _) : (tiltedClosedForm k).energy (w i) j =
      l * inner ℝ ((tiltedClosedForm k).incl (w i)) ((tiltedClosedForm k).incl j) := by
    cases i
    · exact tilted_mode_eq k u l he j
    · exact tilted_mode_eq k uI l heI j
  have hi (v : CV) : inner ℝ (Complex.I • e) v = (inner ℂ e v).im := by
    rw [realCV_inner, inner_smul_left]
    change ((star Complex.I) * inner ℂ e v).re = _
    simp [Complex.mul_re]
  have hgap (j : _) (ho : ∀ i, inner ℝ ((tiltedClosedForm k).incl (w i))
      ((tiltedClosedForm k).incl j) = 0) :
      (3 / 4 : ℝ) * ‖(tiltedClosedForm k).incl j‖ ^ 2 ≤ (tiltedClosedForm k).energy j j := by
    obtain ⟨j,rfl⟩ := graphRep_surjective k j
    change (3 / 4 : ℝ) * ‖inclC j‖ ^ 2 ≤ _
    have hRe := ho false
    have hIm := ho true
    change inner ℝ e (inclC j) = 0 at hRe
    change inner ℝ (inclC uI) (inclC j) = 0 at hIm
    rw [realCV_inner] at hRe
    rw [huI, hi] at hIm
    have hc : inner ℂ e (inclC j) = 0 := Complex.ext hRe hIm
    have hsmall : ‖inner ℂ oneC (inclC j)‖ ≤ (1 / 2 : ℝ) * ‖inclC j‖ := by
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (oneC - e) (inclC j)
      rw [inner_sub_left, hc, sub_zero, norm_sub_rev] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hnear (norm_nonneg _))
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity : (0:ℝ) ≤ (1/2) * ‖inclC j‖)).mpr hsmall
    rw [mul_pow] at hsq
    rw [tilted_energy]
    linarith [mode_centered_fibre_bound hP5 k j]
  have horth (i : Bool) : inner ℝ ((tiltedClosedForm k).incl (w i)) r = 0 := by
    cases i
    · change inner ℝ e r = 0
      rw [realCV_inner, hr, Complex.zero_re]
    · change inner ℝ (inclC uI) r = 0
      rw [huI, hi, hr, Complex.zero_im]
  have hdec : ‖A r‖ ≤ Real.exp (-(t : ℝ) * (3 / 4)) * ‖r‖ :=
    mode_complement_decay (tiltedClosedForm k) w hE hgap horth t
  have hA : A oneC = ((coeff * Real.exp (-(t : ℝ) * l) : ℝ) : ℂ) • e + A r := by
    conv_lhs =>
      rw [← show (coeff : ℂ) • e + r = oneC by dsimp [r]; abel]
    rw [map_add, map_smul, show A e = _ from fibre_semigroup_mode_of_energy k u l he t,
      smul_smul, Complex.ofReal_mul]
  rw [hA, inner_add_right, inner_smul_right, hm₁, mul_one, add_sub_cancel_left]
  calc
    ‖inner ℂ oneC (A r)‖ ≤ ‖oneC‖ * ‖A r‖ := norm_inner_le_norm _ _
    _ ≤ Real.exp (-(3 / 4 : ℝ) * (t : ℝ)) := by
      rw [mode_oneC_norm, one_mul, mul_comm (-(3 / 4 : ℝ)), mul_neg, ← neg_mul]
      exact hdec.trans (mul_le_of_le_one_right (Real.exp_pos _).le hnro)

end Projection

section OrthogonalCovariance

open Ginibre.Fluct.Palm (orthogonalPullback orthogonalPullback_value
  orthogonalPullback_commonDer orthogonalPullback_occDer)
open GinibreLimit.Invariance (mapConf)
open private markedPreserving orthogonalPullback_inverse from Ginibre.Fluct.PalmReflectionDensity
open private inclC_ae from Ginibre.Fluct.T2PartialFourierGraph

/-- Pull back both real components by the existing orthogonal action on the Palm graph. -/
def modeOrthogonal (L : ℂ ≃ₗᵢ[ℝ] ℂ) (u : CD) : CD :=
  WithLp.toLp 2 (orthogonalPullback L u.ofLp.1, orthogonalPullback L u.ofLp.2)

theorem modeOrthogonal_surjective (L : ℂ ≃ₗᵢ[ℝ] ℂ) : Surjective (modeOrthogonal L) := by
  intro u
  refine ⟨modeOrthogonal L.symm u, ?_⟩
  change WithLp.toLp 2
    (orthogonalPullback L (orthogonalPullback L.symm u.ofLp.1),
      orthogonalPullback L (orthogonalPullback L.symm u.ofLp.2)) = _
  rw [orthogonalPullback_inverse, orthogonalPullback_inverse, WithLp.toLp_ofLp]

private theorem modeOrthogonal_value_ae (L : ℂ ≃ₗᵢ[ℝ] ℂ) (u : CD) :
    valueC (modeOrthogonal L u) =ᵐ[ν] fun η =>
      valueC u (mapConf L.toIsometryEquiv η) := by
  filter_upwards [orthogonalPullback_value L u.ofLp.1,
    orthogonalPullback_value L u.ofLp.2] with η ha hb
  change RF.incl (orthogonalPullback L u.ofLp.1) η = _ at ha
  change RF.incl (orthogonalPullback L u.ofLp.2) η = _ at hb
  simp only [modeOrthogonal, valueC, WithLp.ofLp_toLp, ha, hb]

private theorem modePack_inner (a b x y : ℂ) :
    inner ℂ (packGrad a b) (packGrad x y) =
      ((inner ℝ a x + inner ℝ b y : ℝ) : ℂ) +
        Complex.I * (inner ℝ a y - inner ℝ b x : ℝ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  apply Complex.ext <;>
    simp [packGrad, Complex.inner, Complex.mul_re, Complex.mul_im, RCLike.inner_apply] <;> ring

private theorem modePack_orthogonal (L : ℂ ≃ₗᵢ[ℝ] ℂ) (a b x y : ℂ) :
    inner ℂ (packGrad (L a) (L b)) (packGrad (L x) (L y)) =
      inner ℂ (packGrad a b) (packGrad x y) := by
  rw [modePack_inner, modePack_inner]
  simp only [L.inner_map_map]

private theorem modeTag_pack (k : ℂ) (u : CD) (η : Conf) :
    tagC k u η =
      packGrad (-(valueC u η).im • k - common u.ofLp.1 η)
        ((valueC u η).re • k - common u.ofLp.2 η) := by
  ext i : 1
  fin_cases i <;> apply Complex.ext <;>
    simp [freqShift, tagC, packGrad, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.real_smul] <;> ring

/-- Covariance of the actual fibre quadratic form, with the inverse action
on angular frequency. -/
theorem mode_fibre_orthogonal (L : ℂ ≃ₗᵢ[ℝ] ℂ) (k : ℂ) (u v : CD) :
    fibreEnergy (L.symm k) (modeOrthogonal L u) (modeOrthogonal L v) = fibreEnergy k u v := by
  unfold fibreEnergy
  congr 1
  congr 1
  · have hm := GinibrePalmRot.measurePreserving_mapConf_palmLaw L.toIsometryEquiv L.map_zero
    rw [← hm.integral_comp' (f := GinibrePalmRot.confIsoEquiv L.toIsometryEquiv) (fun η => inner ℂ (tagC k u η) (tagC k v η))]
    apply integral_congr_ae
    filter_upwards [modeOrthogonal_value_ae L u, modeOrthogonal_value_ae L v,
      orthogonalPullback_commonDer L u.ofLp.1, orthogonalPullback_commonDer L u.ofLp.2,
      orthogonalPullback_commonDer L v.ofLp.1, orthogonalPullback_commonDer L v.ofLp.2]
      with η hu hv ha hb hx hy
    simp only [modeTag_pack]
    rw [hu, hv]
    simp only [modeOrthogonal, WithLp.ofLp_toLp]
    change common (orthogonalPullback L u.ofLp.1) η = _ at ha
    change common (orthogonalPullback L u.ofLp.2) η = _ at hb
    change common (orthogonalPullback L v.ofLp.1) η = _ at hx
    change common (orthogonalPullback L v.ofLp.2) η = _ at hy
    rw [ha, hb, hx, hy]
    simp only [← map_smul, ← map_sub]
    exact modePack_orthogonal L.symm _ _ _ _
  · rw [← (markedPreserving L).integral_comp' (f := GinibrePalmRot.markedIsoEquiv L.toIsometryEquiv) (fun p => inner ℂ (occC u p) (occC v p))]
    apply integral_congr_ae
    filter_upwards [orthogonalPullback_occDer L u.ofLp.1, orthogonalPullback_occDer L u.ofLp.2,
      orthogonalPullback_occDer L v.ofLp.1, orthogonalPullback_occDer L v.ofLp.2]
      with p ha hb hx hy
    change occ (orthogonalPullback L u.ofLp.1) p = _ at ha
    change occ (orthogonalPullback L u.ofLp.2) p = _ at hb
    change occ (orthogonalPullback L v.ofLp.1) p = _ at hx
    change occ (orthogonalPullback L v.ofLp.2) p = _ at hy
    simp only [occC, modeOrthogonal, WithLp.ofLp_toLp, ha, hb, hx, hy]
    exact modePack_orthogonal L.symm _ _ _ _

theorem mode_value_orthogonal (L : ℂ ≃ₗᵢ[ℝ] ℂ) (u v : CD) :
    inner ℂ (inclC (modeOrthogonal L u)) (inclC (modeOrthogonal L v)) =
      inner ℂ (inclC u) (inclC v) := by
  rw [L2.inner_def, L2.inner_def]
  have hm := GinibrePalmRot.measurePreserving_mapConf_palmLaw L.toIsometryEquiv L.map_zero
  rw [← hm.integral_comp' (f := GinibrePalmRot.confIsoEquiv L.toIsometryEquiv) (fun η => inner ℂ (inclC u η) (inclC v η))]
  apply integral_congr_ae
  filter_upwards [inclC_ae (modeOrthogonal L u), inclC_ae (modeOrthogonal L v),
    modeOrthogonal_value_ae L u, modeOrthogonal_value_ae L v,
    hm.quasiMeasurePreserving.ae_eq_comp (inclC_ae u),
    hm.quasiMeasurePreserving.ae_eq_comp (inclC_ae v)] with η hu hv hau hav hbu hbv
  simp only [Function.comp_apply] at hbu hbv
  rw [hu, hv, hau, hav]
  simp only [GinibrePalmRot.confIsoEquiv_apply, hbu, hbv]

theorem mode_mean_orthogonal (L : ℂ ≃ₗᵢ[ℝ] ℂ) (u : CD) :
    (∫ η, valueC (modeOrthogonal L u) η ∂ν) = ∫ η, valueC u η ∂ν := by
  have hm := GinibrePalmRot.measurePreserving_mapConf_palmLaw L.toIsometryEquiv L.map_zero
  exact (integral_congr_ae (modeOrthogonal_value_ae L u)).trans (hm.integral_comp' (f := GinibrePalmRot.confIsoEquiv L.toIsometryEquiv) _)

end OrthogonalCovariance

section HorizontalForm

open private shiftedFieldCLM commonFieldCLM from Ginibre.Fluct.T2PartialFourierRange
open private shiftCLM shiftCLM_apply from Ginibre.Fluct.T2PartialFourierGraph
open private fibreEnergy_slots fibreTag shiftedField_coords from Ginibre.Fluct.T2FibreOperator

private theorem mode_freqShift_one_inner (z w : ℂ) :
    inner ℂ (freqShift 1 z) (freqShift 1 w) = inner ℂ z w := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  apply Complex.ext <;>
    simp [freqShift, RCLike.inner_apply, Complex.mul_re, Complex.mul_im]

private theorem mode_shiftField_one_inner (u v : CD) :
    inner ℂ (shiftedFieldCLM 1 u) (shiftedFieldCLM 1 v) = inner ℂ (inclC u) (inclC v) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(shiftCLM 1).coeFn_compLpL (inclC u),
    (shiftCLM 1).coeFn_compLpL (inclC v)] with η hu hv
  change shiftedFieldCLM 1 u η = _ at hu
  change shiftedFieldCLM 1 v η = _ at hv
  rw [hu, hv, shiftCLM_apply, shiftCLM_apply]
  exact mode_freqShift_one_inner _ _

/-- The linear coefficient of the horizontal fibre form, at angular frequency. -/
def modeHorizontalLinear (u v : CD) : ℂ :=
  -(1 / 2 : ℂ) * (inner ℂ (shiftedFieldCLM 1 u) (commonFieldCLM v) +
    inner ℂ (commonFieldCLM u) (shiftedFieldCLM 1 v))

/-- On the horizontal line the exact pinned sesquilinear form is quadratic in
the real angular frequency. Its quadratic coefficient is half the value inner product. -/
theorem mode_horizontal_energy (r : ℝ) (u v : CD) :
    fibreEnergy (r : ℂ) u v = fibreEnergy 0 u v + (r : ℂ) * modeHorizontalLinear u v +
      ((r^2 / 2 : ℝ) : ℂ) * inner ℂ (inclC u) (inclC v) := by
  have ht : fibreTag (r : ℂ) = r • shiftedFieldCLM 1 - commonFieldCLM := by
    rw [fibreTag, shiftedField_coords]
    apply ContinuousLinearMap.ext
    intro x
    simp
  have h0 : fibreTag 0 = -commonFieldCLM := by
    rw [fibreTag, shiftedField_coords]
    apply ContinuousLinearMap.ext
    intro x
    simp
  rw [fibreEnergy_slots, fibreEnergy_slots 0, ht, h0]
  simp only [sub_apply, smul_apply,
    neg_apply, inner_sub_left, inner_sub_right, inner_neg_left,
    inner_neg_right, neg_neg, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
    inner_smul_right, RCLike.ofReal_eq_complex_ofReal,
    mode_shiftField_one_inner, modeHorizontalLinear]
  have hstar : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp only [hstar]
  push_cast
  ring

end HorizontalForm

section Schur

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def modeSchurEquation (J G : H →L[ℝ] H) (w : H)
    (x : ℝ × (H × ℝ)) : H × ℝ :=
  (x.2.1 + x.1 • (J x.2.1 + w) - x.2.2 • G x.2.1,
    x.2.2 - x.1 * inner ℝ w x.2.1)

private def modeSchurDerivative (w : H) : ℝ × (H × ℝ) →L[ℝ] H × ℝ :=
  ContinuousLinearMap.snd ℝ ℝ (H × ℝ) +
    (ContinuousLinearMap.fst ℝ ℝ (H × ℝ)).smulRight (w, 0)

private theorem modeSchur_hasFDerivAt (J G : H →L[ℝ] H) (w : H) :
    HasFDerivAt (modeSchurEquation J G w) (modeSchurDerivative w) 0 := by
  let P : ℝ × (H × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (H × ℝ)
  let Q : ℝ × (H × ℝ) →L[ℝ] (H × ℝ) := ContinuousLinearMap.snd ℝ ℝ (H × ℝ)
  let Y : ℝ × (H × ℝ) →L[ℝ] H := (ContinuousLinearMap.fst ℝ H ℝ).comp Q
  let S : ℝ × (H × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ H ℝ).comp Q
  let M : H →L[ℝ] ℝ := innerSL ℝ w
  have hJ := P.hasFDerivAt (x := (0 : ℝ × (H × ℝ))) |>.smul
    ((J.comp Y).hasFDerivAt.add_const w)
  have hG := S.hasFDerivAt (x := (0 : ℝ × (H × ℝ))) |>.smul (G.comp Y).hasFDerivAt
  have hM := P.hasFDerivAt (x := (0 : ℝ × (H × ℝ))) |>.mul (M.comp Y).hasFDerivAt
  refine ((Y.hasFDerivAt.add hJ).sub hG |>.prodMk (S.hasFDerivAt.sub hM)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro z
  simp [P, Q, Y, S, M, modeSchurDerivative, Prod.ext_iff]

/-- The horizontal Schur equations have a smooth local solution, unique among
solutions near the origin. The bounded blocks can be arbitrary here. -/
theorem mode_schur_local_smooth [CompleteSpace H] (J G : H →L[ℝ] H) (w : H) :
    ∃ (z : ℝ → H × ℝ), z 0 = 0 ∧ ContDiffAt ℝ ∞ z 0 ∧
      (∀ᶠ r in 𝓝 (0 : ℝ),
        (z r).1 + r • (J (z r).1 + w) - (z r).2 • G (z r).1 = 0 ∧
          (z r).2 = r * inner ℝ w (z r).1) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ × (H × ℝ)),
        (x.2.1 + x.1 • (J x.2.1 + w) - x.2.2 • G x.2.1 = 0 ∧
          x.2.2 = x.1 * inner ℝ w x.2.1) ↔ z x.1 = x.2) := by
  let f := modeSchurEquation J G w
  have hf : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (modeSchurEquation J G w)
    change ContDiff ℝ ∞ (fun x : ℝ × (H × ℝ) =>
      (x.2.1 + x.1 • (J x.2.1 + w) - x.2.2 • G x.2.1,
        x.2.2 - x.1 * innerSL ℝ w x.2.1))
    fun_prop
  have h0 : f 0 = 0 := by simp [f, modeSchurEquation]
  have hi : (fderiv ℝ f (0 : ℝ × (H × ℝ)) ∘L
      ContinuousLinearMap.inr ℝ ℝ (H × ℝ)).IsInvertible := by
    rw [(modeSchur_hasFDerivAt J G w).fderiv]
    have he : modeSchurDerivative w ∘L ContinuousLinearMap.inr ℝ ℝ (H × ℝ) =
        ContinuousLinearMap.id ℝ (H × ℝ) := by
      apply ContinuousLinearMap.ext
      intro z
      simp [modeSchurDerivative]
    rw [he]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ (H × ℝ))
  let z := hf.contDiffAt.implicitFunction (by simp) hi
  refine ⟨z, hf.contDiffAt.implicitFunction_apply_self (by simp) hi,
    hf.contDiffAt.contDiffAt_implicitFunction (by simp) hi, ?_, ?_⟩
  · filter_upwards [hf.contDiffAt.eventually_apply_implicitFunction (by simp) hi] with r h
    have hh : f (r, z r) = 0 := h.trans h0
    exact ⟨congrArg Prod.fst hh, sub_eq_zero.mp (congrArg Prod.snd hh)⟩
  · filter_upwards [hf.contDiffAt.eventually_apply_eq_iff_implicitFunction (by simp) hi] with x h
    rw [← h, h0]
    simp only [f, modeSchurEquation, Prod.mk_eq_zero, sub_eq_zero]

/-- The even Schur coefficient recursion through degree six, in the real
inner product of the complexified centered space. The fourth coefficient of
the reciprocal norm is computed at the same coefficients of the mode. -/
theorem mode_schur_even_coefficients (J G : H →L[ℝ] H) (w : H) :
    let a := inner ℝ w w
    let c₀ := inner ℝ w (G w)
    let y₁ := -w
    let y₂ := J w
    let y₃ := -J (J w) + a • G w
    let K := inner ℝ w (J (J w)) - a * c₀
    let y₄ := J (J (J w)) - a • (J (G w) + G (J w))
    let y₅ := -(J (J (J (J w)))) +
      a • (J (J (G w)) + J (G (J w)) + G (J (J w))) -
      a^2 • G (G w) + K • G w
    let l₆ := inner ℝ w y₅
    let a₄ := c₀^2 - (inner ℝ y₂ (G y₂) + 2 * inner ℝ y₁ (G y₃))
    y₁ + w = 0 ∧ y₂ + J y₁ = 0 ∧ y₃ + J y₂ + a • G y₁ = 0 ∧
    y₄ + J y₃ + a • G y₂ = 0 ∧ y₅ + J y₄ + a • G y₃ + K • G y₁ = 0 ∧
    inner ℝ w y₁ = -a ∧ inner ℝ w y₃ = -K ∧
    l₆ = -inner ℝ w (J (J (J (J w)))) +
      a * inner ℝ w (J (J (G w)) + J (G (J w)) + G (J (J w))) -
      a^2 * inner ℝ w (G (G w)) + K * c₀ ∧
    a₄ = c₀^2 - (inner ℝ (J w) (G (J w)) +
      2 * inner ℝ w (G (J (J w)) - a • G (G w))) := by
  dsimp only
  refine ⟨neg_add_cancel _, ?_, ?_, ?_, ?_, inner_neg_right _ _, ?_, ?_, ?_⟩
  · rw [map_neg, add_neg_cancel]
  · simp only [map_neg]
    module
  · simp only [map_add, map_neg, map_smul]
    module
  · simp only [map_add, map_sub, map_neg, map_smul]
    module
  · simp only [inner_add_right, inner_neg_right, real_inner_smul_right]
    ring
  · simp only [inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right]
  · simp only [map_add, map_neg, map_smul, inner_neg_left,
      inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right]
    ring

end Schur

/-- At fixed intrinsic P5, joint F2 and F3Real existence reduces to F2 alone.
Shrinking the radius preserves the coefficients, graph-norm expansion and mode. -/
theorem mode_F2_F3Real_iff (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) :
    (∃ (L : ModeData) (u : D), F2 L u ∧ F3Real fibreData L) ↔
      (∃ (L : ModeData) (u : D), F2 L u) := by
  refine ⟨fun ⟨L,u,h,_⟩ => ⟨L,u,h⟩, ?_⟩
  rintro ⟨L,u,hu,hR,hzero,he,hrad,⟨B,hB,hpow⟩,q,hq,hder⟩
  let lower := fun k : ℂ => 1 - c * ‖k‖^2 + L.a₄ * ‖k‖^4 - B * ‖k‖^6
  have hcont : Continuous lower := by unfold lower; fun_prop
  have hlow₀ : (4/5 : ℝ) < lower 0 := by norm_num [lower]
  obtain ⟨ε,hε,hlow⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hcont).mem_nhds hlow₀)
  let A : ModeData := { L with frequencyRadius := min ε L.frequencyRadius }
  have hA (k : ℂ) (hk : ‖k‖ < A.frequencyRadius) : ‖k‖ < L.frequencyRadius :=
    hk.trans_le (min_le_right _ _)
  have hnear (k : ℂ) (hk : ‖k‖ < A.frequencyRadius) : ‖inclC (L.vec k) - oneC‖ ≤ 1/2 := by
    have hk₁ := hA k hk
    have hlo := hlow (show k ∈ Metric.ball 0 ε from by
      rw [Metric.mem_ball, dist_zero_right]
      exact hk.trans_le (min_le_left _ _))
    have hₐ := (abs_le.mp (hpow k hk₁).2).1
    have hpos : (4/5 : ℝ) < (‖inclC (L.vec k)‖ ^ 2)⁻¹ := by
      change (4/5 : ℝ) < lower k at hlo
      change -(B * ‖k‖^6) ≤ (‖inclC (L.vec k)‖ ^ 2)⁻¹ -
        (1 - c * ‖k‖^2 + L.a₄ * ‖k‖^4) at hₐ
      dsimp [lower] at hlo
      linarith
    have hm : inner ℂ oneC (inclC (L.vec k)) = 1 :=
      (mode_mean_pairing _).trans (he k hk₁).1
    have hnorm : 0 < ‖inclC (L.vec k)‖ ^ 2 :=
      inv_pos.mp (lt_trans (by norm_num) hpos)
    have hh := (lt_div_iff₀ hnorm).mp (by rwa [one_div] : (4/5 : ℝ) < _ / _)
    have hsq : ‖inclC (L.vec k) - oneC‖ ^ 2 = ‖inclC (L.vec k)‖ ^ 2 - 1 := by
      have hmc : inner ℂ (inclC (L.vec k)) oneC = 1 := by
        rw [← inner_conj_symm, hm, map_one]
      rw [norm_sub_sq (𝕜 := ℂ), hmc, mode_oneC_norm]
      norm_num
      ring
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/2)).mp
    rw [hsq]
    linarith
  refine ⟨A,u,⟨hu, lt_min hε hR, hzero, fun k hk => he k (hA k hk),
    fun k l hk hkl => hrad k l (hA k hk) hkl,
    ⟨B,hB,fun k hk => hpow k (hA k hk)⟩, q,hq,hder⟩, ?_⟩
  refine ⟨fun k t hk => fibre_semigroup_mode_of_energy k (L.vec k) (L.eigenvalue k)
    (he k (hA k hk)).2 t, 3/4, 1, by norm_num, zero_le_one, ?_⟩
  intro k t hk
  simpa only [A, amp, one_mul] using mode_matrix_remainder hP5 k (L.vec k) (L.eigenvalue k)
    (he k (hA k hk)).1 (he k (hA k hk)).2 (hnear k hk) t

/-- The remaining analytic branch construction with the constant vector and
the weak Poisson solution already pinned. The required remainder orders and
the graph-norm jet are the ones in F2. -/
def TiltedModeExpansion (u : D) : Prop :=
  ∃ L : ModeData, 0 < L.frequencyRadius ∧ inclC (L.vec 0) = oneC ∧
    (∀ k : ℂ, ‖k‖ < L.frequencyRadius →
      (∫ η, valueC (L.vec k) η ∂ν) = 1 ∧
      ∀ j : CD, fibreEnergy k j (L.vec k) =
        (L.eigenvalue k : ℂ) * inner ℂ (inclC j) (inclC (L.vec k))) ∧
    (∀ k l : ℂ, ‖k‖ < L.frequencyRadius → ‖k‖ = ‖l‖ →
      L.eigenvalue k = L.eigenvalue l ∧ amp L k = amp L l) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℂ, ‖k‖ < L.frequencyRadius →
      |L.eigenvalue k - (d * ‖k‖^2/2 - L.K * ‖k‖^4 + L.l₆ * ‖k‖^6)| ≤ B * ‖k‖^8 ∧
      |amp L k - (1 - c * ‖k‖^2 + L.a₄ * ‖k‖^4)| ≤ B * ‖k‖^6) ∧
    Tendsto (fun r : ℝ => ‖L.vec (r : ℂ) -
      WithLp.toLp 2 (modeOne + (r^2 : ℝ) • L.quadratic, r • u)‖ / r^2) (𝓝[≠] 0) (𝓝 0)

/-- Exact open target for the outstanding F2 branch and Taylor estimates. -/
def TiltedModeConstruction : Prop :=
  Ginibre.Fluct.Palm.P5Intrinsic → ∀ u : D, Poisson 1 u → TiltedModeExpansion u

/-- Reduction of the joint target at the permitted gap hypothesis to the
remaining branch expansion, on the unique centered Poisson solution. -/
theorem mode_joint_target_iff_expansion (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) :
    (∃ (L : ModeData) (u : D), F2 L u ∧ F3Real fibreData L) ↔
      (∀ u : D, Poisson 1 u → TiltedModeExpansion u) := by
  rw [mode_F2_F3Real_iff hP5]
  obtain ⟨u₀, hu₀, hunique⟩ := mode_poisson_of_intrinsic hP5 1
  constructor
  · rintro ⟨L,u,hu,hR,h0,he,hrad,hT,w,hw,hjet⟩ v hv
    have h : w = modeOne := RF.injective (hw.trans modeOne_value.symm)
    have heq : u = v := (hunique _ hu).trans (hunique _ hv).symm
    subst w
    subst v
    exact ⟨L,hR,h0,he,hrad,hT,hjet⟩
  · intro h
    obtain ⟨L,hR,h0,he,hrad,hT,hjet⟩ := h u₀ hu₀
    exact ⟨L,u₀,hu₀,hR,h0,he,hrad,hT,modeOne,modeOne_value,hjet⟩

end Ginibre.Fluct.T2
