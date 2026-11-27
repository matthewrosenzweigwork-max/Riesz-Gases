import Ginibre.Fluct.PalmGapResidual
import Ginibre.Fluct.PalmP2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Gaussian polynomial ladder and finite orbital estimates for the Palm form. -/

namespace Ginibre.Fluct.Palm

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ComplexConjugate

noncomputable section

/-- Finite coefficients of the monomials `z^p * conj(z)^q`. -/
abbrev PalmGaussianPolynomial := (ℕ × ℕ) →₀ ℂ

private abbrev mono (p q : ℕ) : PalmGaussianPolynomial := Finsupp.single (p, q) 1

/-- The lowering operator on Gaussian polynomials. -/
def palmPolynomialLower : PalmGaussianPolynomial →ₗ[ℂ] PalmGaussianPolynomial :=
  Finsupp.linearCombination ℂ fun a => (a.2 : ℂ) • mono a.1 (a.2 - 1)

/-- The creation operator on Gaussian polynomials. -/
def palmPolynomialCreate : PalmGaussianPolynomial →ₗ[ℂ] PalmGaussianPolynomial :=
  Finsupp.linearCombination ℂ fun a => mono a.1 (a.2 + 1) - (a.1 : ℂ) • mono (a.1 - 1) a.2

private theorem lower_mono (p q : ℕ) :
    palmPolynomialLower (mono p q) = (q : ℂ) • mono p (q - 1) := by
  simp [palmPolynomialLower, Finsupp.linearCombination_single]

private theorem create_mono (p q : ℕ) :
    palmPolynomialCreate (mono p q) = mono p (q + 1) - (p : ℂ) • mono (p - 1) q := by
  simp [palmPolynomialCreate, Finsupp.linearCombination_single]

private theorem single_smul_mono (a : ℕ × ℕ) (c : ℂ) :
    Finsupp.single a c = c • mono a.1 a.2 := by
  simp [Finsupp.smul_single]

/-- The Gaussian lowering and creation operators have commutator one. -/
theorem palmPolynomial_commutator (u : PalmGaussianPolynomial) :
    palmPolynomialLower (palmPolynomialCreate u) =
      palmPolynomialCreate (palmPolynomialLower u) + u := by
  suffices h : ∀ p q, palmPolynomialLower (palmPolynomialCreate (mono p q)) =
      palmPolynomialCreate (palmPolynomialLower (mono p q)) + mono p q by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | single a c =>
      rw [single_smul_mono, map_smul, map_smul, map_smul, map_smul, h, smul_add]
  intro p q
  cases q with
  | zero => simp only [create_mono, lower_mono, map_sub, map_smul, Nat.cast_zero,
      zero_smul, map_zero, zero_add, smul_zero, sub_zero, Nat.cast_one,
      Nat.reduceSub, one_smul]
  | succ k =>
    simp only [create_mono, lower_mono, map_sub, map_smul,
      Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, smul_sub, smul_smul]
    rw [add_smul, one_smul, mul_comm (p : ℂ)]
    abel

/-- The unnormalized Gaussian polynomial obtained by `q` creation steps. -/
def palmGaussianLadder (p : ℕ) : ℕ → PalmGaussianPolynomial
  | 0 => mono p 0
  | q + 1 => palmPolynomialCreate (palmGaussianLadder p q)

@[simp]
theorem palmPolynomialLower_ladder_zero (p : ℕ) :
    palmPolynomialLower (palmGaussianLadder p 0) = 0 := by
  simp [palmGaussianLadder, lower_mono]

/-- Exact lowering coefficient for the unnormalized Gaussian ladder. -/
theorem palmPolynomialLower_ladder_succ (p q : ℕ) :
    palmPolynomialLower (palmGaussianLadder p (q + 1)) =
      ((q + 1 : ℕ) : ℂ) • palmGaussianLadder p q := by
  induction q with
  | zero =>
    change palmPolynomialLower (palmPolynomialCreate (palmGaussianLadder p 0)) = _
    simp [palmPolynomial_commutator]
  | succ q ih =>
    change palmPolynomialLower (palmPolynomialCreate (palmGaussianLadder p (q + 1))) = _
    rw [palmPolynomial_commutator, ih, map_smul]
    change ((q + 1 : ℕ) : ℂ) • palmGaussianLadder p (q + 1) + palmGaussianLadder p (q + 1) = _
    have hcast : (((q + 1 + 1 : ℕ) : ℂ)) = ((q + 1 : ℕ) : ℂ) + 1 := Nat.cast_succ _
    rw [hcast, add_smul, one_smul]


/-- The unnormalized one-variable Gaussian reference, with the area convention
of `palmGaussianReference`. -/
def palmGaussianArea : Measure ℂ :=
  volume.withDensity fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2))

private theorem measurable_gaussianWeight :
    Measurable (fun z : ℂ => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2))) := by fun_prop

private abbrev monoFun (p q : ℕ) (z : ℂ) : ℂ := z ^ p * conj z ^ q

private theorem mono_memLp (p q : ℕ) : MemLp (monoFun p q) 2 palmGaussianArea := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  unfold palmGaussianArea
  rw [integrable_withDensity_iff_integrable_smul' measurable_gaussianWeight (by simp)]
  refine (Ginibre.Finite.Gaudin.integrable_Fm (p + q) (p + q)).norm.congr ?_
  filter_upwards [] with z
  simp only [Ginibre.Finite.Gaudin.Fm, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ENNReal.toReal_ofReal (Real.exp_pos _).le,
    smul_eq_mul]
  simp only [pow_add]
  ring

/-- Polynomial realization in the one-variable Gaussian (L^2) space. -/
def palmPolynomialLp : PalmGaussianPolynomial →ₗ[ℂ] Lp ℂ 2 palmGaussianArea :=
  Finsupp.linearCombination ℂ fun a => (mono_memLp a.1 a.2).toLp (monoFun a.1 a.2)

private theorem lp_mono (p q : ℕ) :
    palmPolynomialLp (mono p q) = (mono_memLp p q).toLp (monoFun p q) := by
  simp [palmPolynomialLp, Finsupp.linearCombination_single]

/-- The Gaussian pairing of unnormalized monomials in the actual (L^2) space. -/
theorem palmPolynomialLp_mono_inner (p q r s : ℕ) :
    inner ℂ (palmPolynomialLp (Finsupp.single (r, s) 1))
      (palmPolynomialLp (Finsupp.single (p, q) 1)) =
      ∫ z : ℂ, Ginibre.Finite.Gaudin.Fm (p + s) (q + r) z := by
  change inner ℂ (palmPolynomialLp (mono r s)) (palmPolynomialLp (mono p q)) = _
  rw [lp_mono, lp_mono, L2.inner_def]
  calc
    _ = ∫ z : ℂ, inner ℂ (monoFun r s z) (monoFun p q z) ∂palmGaussianArea := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (mono_memLp r s), MemLp.coeFn_toLp (mono_memLp p q)]
        with z hr hp
      rw [hr, hp]
    _ = _ := by
      unfold palmGaussianArea
      rw [integral_withDensity_eq_integral_toReal_smul measurable_gaussianWeight (by simp)]
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [RCLike.inner_apply, monoFun, map_mul, map_pow, Complex.conj_conj,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, Ginibre.Finite.Gaudin.Fm,
        pow_add]
      ring

/-- Lowering in the second argument is adjoint to creation in the first. -/
theorem palmPolynomialLp_adjoint (x y : PalmGaussianPolynomial) :
    inner ℂ (palmPolynomialLp y) (palmPolynomialLp (palmPolynomialLower x)) =
      inner ℂ (palmPolynomialLp (palmPolynomialCreate y)) (palmPolynomialLp x) := by
  suffices h : ∀ p q r s, inner ℂ (palmPolynomialLp (mono r s))
      (palmPolynomialLp (palmPolynomialLower (mono p q))) =
      inner ℂ (palmPolynomialLp (palmPolynomialCreate (mono r s))) (palmPolynomialLp (mono p q)) by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb, inner_add_right]
    | single a c =>
      rw [single_smul_mono, map_smul, map_smul, map_smul, inner_smul_right, inner_smul_right]
      congr 1
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp [ha, hb, inner_add_left]
      | single b d =>
        rw [single_smul_mono, map_smul, map_smul, map_smul, inner_smul_left, inner_smul_left, h]
  intro p q r s
  rw [lower_mono, create_mono, map_smul, map_sub, map_smul, inner_smul_right,
    inner_sub_left, inner_smul_left]
  simp only [palmPolynomialLp_mono_inner, map_natCast, Nat.add_succ]
  simpa only [Nat.add_succ, add_assoc, add_comm r q] using palmGaussian_monomial_adjoint_moment p q r s


private theorem palmPolynomialLp_adjoint_right (x y : PalmGaussianPolynomial) :
    inner ℂ (palmPolynomialLp y) (palmPolynomialLp (palmPolynomialCreate x)) =
      inner ℂ (palmPolynomialLp (palmPolynomialLower y)) (palmPolynomialLp x) := by
  have h := congrArg (starRingEnd ℂ) (palmPolynomialLp_adjoint y x)
  simp only [inner_conj_symm] at h
  exact h.symm

/-- Exact orthogonality and squared norms of the Gaussian creation ladder. -/
theorem palmGaussianLadder_inner (p q r s : ℕ) :
    inner ℂ (palmPolynomialLp (palmGaussianLadder r s)) (palmPolynomialLp (palmGaussianLadder p q)) =
      if p = r ∧ q = s then ((Real.pi * p.factorial * q.factorial : ℝ) : ℂ) else 0 := by
  induction q generalizing s with
  | zero =>
    cases s with
    | zero =>
      simp only [palmGaussianLadder, palmPolynomialLp_mono_inner, Nat.add_zero, Nat.zero_add,
        Ginibre.Finite.Gaudin.integral_Fm, and_true, Nat.factorial_zero, Nat.cast_one, mul_one]
    | succ s =>
      change inner ℂ (palmPolynomialLp (palmPolynomialCreate (palmGaussianLadder r s)))
        (palmPolynomialLp (palmGaussianLadder p 0)) = _
      rw [← palmPolynomialLp_adjoint]
      simp
  | succ q ih =>
    cases s with
    | zero =>
      change inner ℂ (palmPolynomialLp (palmGaussianLadder r 0))
        (palmPolynomialLp (palmPolynomialCreate (palmGaussianLadder p q))) = _
      rw [palmPolynomialLp_adjoint_right]
      simp
    | succ s =>
      change inner ℂ (palmPolynomialLp (palmPolynomialCreate (palmGaussianLadder r s)))
        (palmPolynomialLp (palmGaussianLadder p (q + 1))) = _
      rw [← palmPolynomialLp_adjoint, palmPolynomialLower_ladder_succ, map_smul,
        inner_smul_right, ih]
      simp only [Nat.succ.injEq]
      split <;> simp [Nat.factorial_succ, mul_comm, mul_assoc]


/-- The creation ladder spans exactly the finite monomial coefficient space. -/
theorem palmGaussianLadder_span :
    Submodule.span ℂ (Set.range fun a : ℕ × ℕ => palmGaussianLadder a.1 a.2) = ⊤ := by
  let S : Submodule ℂ PalmGaussianPolynomial :=
    Submodule.span ℂ (Set.range fun a : ℕ × ℕ => palmGaussianLadder a.1 a.2)
  have hgen (p q : ℕ) : palmGaussianLadder p q ∈ S := Submodule.subset_span ⟨(p, q), rfl⟩
  have hcreate : S ≤ S.comap palmPolynomialCreate := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨p, q⟩, rfl⟩
    exact hgen p (q + 1)
  have hm (p q : ℕ) : mono p q ∈ S := by
    induction q generalizing p with
    | zero => exact hgen p 0
    | succ q ih =>
      have hC := hcreate (ih p)
      change palmPolynomialCreate (mono p q) ∈ S at hC
      rw [create_mono] at hC
      simpa only [sub_add_cancel] using S.add_mem hC (S.smul_mem (p : ℂ) (ih (p - 1)))
  apply top_unique
  suffices ∀ f : PalmGaussianPolynomial, f ∈ S from fun f _ => this f
  intro f
  induction f using Finsupp.induction_linear with
  | zero => exact S.zero_mem
  | add x y hx hy => exact S.add_mem hx hy
  | single a c => rw [single_smul_mono]; exact S.smul_mem c (hm a.1 a.2)

/-- The normalized creation ladder in one-variable Gaussian (L^2). -/
def palmGaussianOrthonormalVector (a : ℕ × ℕ) : Lp ℂ 2 palmGaussianArea :=
  (((Real.sqrt (Real.pi * a.1.factorial * a.2.factorial))⁻¹ : ℝ) : ℂ) •
    palmPolynomialLp (palmGaussianLadder a.1 a.2)

private theorem ladder_mass_pos (a : ℕ × ℕ) :
    0 < Real.pi * (a.1.factorial : ℝ) * (a.2.factorial : ℝ) :=
  mul_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- The normalized (z,ar z) creation ladder is orthonormal. -/
theorem palmGaussianOrthonormal_orthonormal :
    Orthonormal ℂ palmGaussianOrthonormalVector := by
  rw [orthonormal_iff_ite]
  intro a b
  simp only [palmGaussianOrthonormalVector, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, palmGaussianLadder_inner]
  by_cases hab : a = b
  · subst b
    simp only [true_and, ↓reduceIte]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_eq_one]
    have hpos := Real.sqrt_pos.2 (ladder_mass_pos a)
    field_simp [hpos.ne']
    nlinarith [Real.sq_sqrt (ladder_mass_pos a).le]
  · have hba : ¬ (b.1 = a.1 ∧ b.2 = a.2) := fun h => hab (Prod.ext h.1 h.2).symm
    simp [hab, hba]

/-! ## Realization and projection in Gaussian `L²` -/

private theorem palmParseval_sq {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) (x : E) : (∑' i, ‖inner ℂ (b i) x‖ ^ 2) = ‖x‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by simp) (b.repr x)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply, b.repr.norm_map] using h.symm

/-- Parseval and a sum of Bessel bounds give the projection estimate with constant
one once the differentiated coefficient identities are available. Each nonzero
coefficient of the remainder is assigned to one derivative and a distinct basis
index in that derivative. -/
theorem palmNorm_sq_le_sum_of_shifted_coefficients {E ι κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype κ]
    (b : HilbertBasis ι ℂ E) (u : E) (D : κ → E) (s : Set ι)
    (pick : ι → κ) (drop : ι → ι)
    (hz : ∀ i ∉ s, inner ℂ (b i) u = 0)
    (hinj : ∀ j : κ, Set.InjOn drop {i ∈ s | pick i = j})
    (hcompare : ∀ i ∈ s, ‖inner ℂ (b i) u‖ ^ 2 ≤ ‖inner ℂ (b (drop i)) (D (pick i))‖ ^ 2) :
    ‖u‖ ^ 2 ≤ ∑ j, ‖D j‖ ^ 2 := by
  classical
  rw [← palmParseval_sq b u]
  refine Real.tsum_le_of_sum_le (fun i => sq_nonneg _) fun F => ?_
  have htrim : (∑ i ∈ F, ‖inner ℂ (b i) u‖ ^ 2) =
      ∑ i ∈ F.filter (· ∈ s), ‖inner ℂ (b i) u‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s <;> simp [hi, hz]
  rw [htrim, ← Finset.sum_fiberwise_of_maps_to (g := pick) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_le_sum
  intro j _
  let T := (F.filter (· ∈ s)).filter (fun i => pick i = j)
  change (∑ i ∈ T, ‖inner ℂ (b i) u‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ i ∈ T, ‖inner ℂ (b (drop i)) (D j)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h := Finset.mem_filter.mp hi
      rw [← h.2]
      exact hcompare i (Finset.mem_filter.mp h.1).2
    _ = ∑ i ∈ T.image drop, ‖inner ℂ (b i) (D j)‖ ^ 2 := by
      rw [Finset.sum_image]
      intro a ha b hb he
      refine hinj j ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2,
        (Finset.mem_filter.mp ha).2⟩
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2,
          (Finset.mem_filter.mp hb).2⟩ he
    _ ≤ _ := b.orthonormal.sum_inner_products_le (D j)

private def gaussianWeightC (z : ℂ) : ℂ := (Real.exp (-‖z‖ ^ 2) : ℂ)

private theorem contDiff_gaussianWeightC : ContDiff ℝ 1 gaussianWeightC := by
  exact Complex.ofRealCLM.contDiff.comp (((contDiff_id : ContDiff ℝ 1 (id : ℂ → ℂ)).norm_sq ℝ).neg.exp)

open private palmDbar_mul from Ginibre.Fluct.PalmGapResidual

private theorem palmDbar_gaussianWeight (z : ℂ) :
    palmDbar gaussianWeightC z = -z * gaussianWeightC z := by
  have hsq : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have he := (Real.hasDerivAt_exp (-‖z‖ ^ 2)).comp_hasFDerivAt z hsq.neg
  have hd := (Complex.ofRealCLM.hasFDerivAt.comp z he).fderiv
  change fderiv ℝ gaussianWeightC z = _ at hd
  unfold palmDbar
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    neg_apply, smul_eq_mul, Complex.ofRealCLM_apply,
    Complex.ofReal_mul, Complex.ofReal_neg, innerSL_apply_apply]
  have h1 : inner ℝ z (1 : ℂ) = z.re := by
    rw [real_inner_comm]
    simp [Complex.inner]
  have hI : inner ℝ z Complex.I = z.im := by
    rw [real_inner_comm]
    simp [Complex.inner, Complex.mul_re]
  rw [h1, hI]
  have hz : gaussianWeightC z = ↑(Real.exp (-‖z‖ ^ 2)) := rfl
  rw [hz]
  conv_rhs => arg 1; arg 1; rw [← Complex.re_add_im z]
  simp only [two_smul, Complex.ofReal_add]
  ring

/-- Compactly supported Gaussian integration by parts for `palmDbar`.
For a test in the second factor of the complex inner product, conjugate that
test to obtain the Gaussian creation operator in the adjoint. -/
theorem palmDbar_gaussian_ibp_compact {f g : ℂ → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hfK : HasCompactSupport f) :
    (∫ z, palmDbar f z * g z ∂palmGaussianArea) =
      ∫ z, f z * (z * g z - palmDbar g z) ∂palmGaussianArea := by
  let G : ℂ → ℂ := fun z => g z * gaussianWeightC z
  have hG : ContDiff ℝ 1 G := hg.mul contDiff_gaussianWeightC
  have hcont {U : ℂ → ℂ} (hU : ContDiff ℝ 1 U) (v : ℂ) :
      Continuous (fun z => fderiv ℝ U z v) :=
    (hU.continuous_fderiv_apply one_ne_zero).comp
      (continuous_id.prodMk (continuous_const (y := v)))
  have hfD (v : ℂ) : Integrable (fun z => fderiv ℝ f z v * G z) :=
    ((hcont hf v).mul hG.continuous).integrable_of_hasCompactSupport (hfK.fderiv_apply ℝ v).mul_right
  have hDG (v : ℂ) : Integrable (fun z => f z * fderiv ℝ G z v) :=
    (hf.continuous.mul (hcont hG v)).integrable_of_hasCompactSupport hfK.mul_right
  have hI : Integrable (fun z => f z * G z) :=
    (hf.continuous.mul hG.continuous).integrable_of_hasCompactSupport hfK.mul_right
  have hdir (v : ℂ) : (∫ z, fderiv ℝ f z v * G z) = - ∫ z, f z * fderiv ℝ G z v := by
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hfD v) (hDG v) hI
      (fun z _ => hf.differentiable_one z) (fun z _ => hG.differentiable_one z), neg_neg]
  have hl (z : ℂ) : palmDbar f z * G z =
      (1/2 : ℂ) * (fderiv ℝ f z 1 * G z) +
        (Complex.I / 2) * (fderiv ℝ f z Complex.I * G z) := by
    unfold palmDbar
    ring
  have hr (z : ℂ) : f z * palmDbar G z =
      (1/2 : ℂ) * (f z * fderiv ℝ G z 1) +
        (Complex.I / 2) * (f z * fderiv ℝ G z Complex.I) := by
    unfold palmDbar
    ring
  have hparts : (∫ z, palmDbar f z * G z) = - ∫ z, f z * palmDbar G z := by
    simp_rw [hl, hr]
    rw [integral_add ((hfD 1).const_mul _) ((hfD Complex.I).const_mul _),
      integral_add ((hDG 1).const_mul _) ((hDG Complex.I).const_mul _)]
    simp only [integral_const_mul, hdir]
    ring
  have hprod (z : ℂ) : palmDbar G z = (palmDbar g z - z * g z) * gaussianWeightC z := by
    show palmDbar (fun z => g z * gaussianWeightC z) z = _
    rw [palmDbar_mul (hg.differentiable_one z)
      (contDiff_gaussianWeightC.differentiable_one z), palmDbar_gaussianWeight]
    ring
  unfold palmGaussianArea
  rw [integral_withDensity_eq_integral_toReal_smul measurable_gaussianWeight (by simp),
    integral_withDensity_eq_integral_toReal_smul measurable_gaussianWeight (by simp)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]
  calc
    _ = ∫ z, palmDbar f z * G z := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by unfold G gaussianWeightC; ring
    _ = - ∫ z, f z * palmDbar G z := hparts
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        dsimp only
        rw [hprod]
        unfold gaussianWeightC
        ring

/-- Evaluation of a polynomial written in the two exponents. -/
def palmPolynomialEval : PalmGaussianPolynomial →ₗ[ℂ] (ℂ → ℂ) :=
  Finsupp.linearCombination ℂ fun a => monoFun a.1 a.2

private theorem eval_mono (p q : ℕ) : palmPolynomialEval (mono p q) = monoFun p q := by
  simp [palmPolynomialEval, Finsupp.linearCombination_single]

theorem palmPolynomialEval_contDiff (x : PalmGaussianPolynomial) :
    ContDiff ℝ 1 (palmPolynomialEval x) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact contDiff_const
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | single a c =>
    rw [single_smul_mono, map_smul, eval_mono]
    have h : ContDiff ℝ 1 (monoFun a.1 a.2) :=
      (contDiff_id.pow _).mul (Complex.conjCLE.contDiff.pow _)
    exact h.const_smul c

theorem palmPolynomialLp_ae_eval (x : PalmGaussianPolynomial) :
    (palmPolynomialLp x : ℂ → ℂ) =ᵐ[palmGaussianArea] palmPolynomialEval x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]; exact Lp.coeFn_zero ℂ 2 palmGaussianArea
  | add a b ha hb =>
    rw [map_add, map_add]
    exact (Lp.coeFn_add _ _).trans (ha.add hb)
  | single a c =>
    rw [single_smul_mono, map_smul, map_smul, lp_mono, eval_mono]
    exact (Lp.coeFn_smul _ _).trans ((MemLp.coeFn_toLp (mono_memLp a.1 a.2)).const_smul _)

private theorem palmDbar_conj_pow (q : ℕ) (z : ℂ) :
    palmDbar (fun w : ℂ => conj w ^ q) z = (q : ℂ) * conj z ^ (q - 1) := by
  have hconj : HasFDerivAt (conj : ℂ → ℂ) Complex.conjCLE.toContinuousLinearMap z :=
    Complex.conjCLE.hasFDerivAt
  have hd := (hconj.pow q).fderiv
  unfold palmDbar
  rw [hd]
  have h1 : Complex.conjCLE.toContinuousLinearMap 1 = 1 := by
    change conj (1 : ℂ) = 1
    simp
  have hI : Complex.conjCLE.toContinuousLinearMap Complex.I = -Complex.I :=
    Complex.conj_I
  simp only [smul_apply, h1, hI, smul_eq_mul]
  linear_combination -((q : ℂ) * conj z ^ (q - 1)) / 2 * Complex.I_mul_I

private theorem palmDbar_eval_mono (p q : ℕ) (z : ℂ) :
    palmDbar (monoFun p q) z = (q : ℂ) * monoFun p (q - 1) z := by
  have hp : DifferentiableAt ℂ (fun w : ℂ => w ^ p) z := differentiableAt_id.pow p
  have hq : DifferentiableAt ℝ (fun w : ℂ => conj w ^ q) z :=
    Complex.conjCLE.differentiableAt.pow q
  rw [show monoFun p q = (fun w : ℂ => (w ^ p) * (conj w ^ q)) from rfl,
    palmDbar_mul (hp.restrictScalars ℝ) hq, palmDbar_eq_zero_of_holomorphic hp,
    palmDbar_conj_pow]
  simp only [zero_mul, zero_add, monoFun]
  ring

private theorem palmDbar_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    palmDbar (f + g) z = palmDbar f z + palmDbar g z := by
  have hd := (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  change fderiv ℝ (f + g) z = _ at hd
  simp only [palmDbar, hd, add_apply]
  ring

private theorem palmDbar_smul {f : ℂ → ℂ} {z : ℂ}
    (c : ℂ) (hf : DifferentiableAt ℝ f z) :
    palmDbar (c • f) z = c * palmDbar f z := by
  change palmDbar (fun w => c * f w) z = _
  rw [palmDbar_mul (differentiableAt_const c) hf, palmDbar_eq_zero_of_holomorphic (differentiableAt_const c),
    zero_mul, zero_add]

/-- The algebraic lowering operator evaluates to the actual Wirtinger derivative. -/
theorem palmDbar_eval_polynomial (x : PalmGaussianPolynomial) (z : ℂ) :
    palmDbar (palmPolynomialEval x) z = palmPolynomialEval (palmPolynomialLower x) z := by
  induction x using Finsupp.induction_linear with
  | zero => simp [palmDbar]
  | add a b ha hb =>
    simp only [map_add, Pi.add_apply]
    rw [palmDbar_add ((palmPolynomialEval_contDiff a).differentiable_one z)
      ((palmPolynomialEval_contDiff b).differentiable_one z), ha, hb]
  | single a c =>
    rw [single_smul_mono, map_smul, map_smul, map_smul,
      palmDbar_smul c ((palmPolynomialEval_contDiff _).differentiable_one z),
      lower_mono, map_smul, eval_mono, eval_mono, palmDbar_eval_mono]
    rfl


/-- The holomorphic polynomial sector of the one-variable Gaussian space. -/
def palmHolomorphicPolynomialSpace : Submodule ℂ (Lp ℂ 2 palmGaussianArea) :=
  (Submodule.span ℂ (Set.range fun p => palmGaussianOrthonormalVector (p, 0))).topologicalClosure

instance palmHolomorphicPolynomialSpace_complete : CompleteSpace palmHolomorphicPolynomialSpace :=
  (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe

private def palmPolynomialSpace : Submodule ℂ (Lp ℂ 2 palmGaussianArea) :=
  (Submodule.span ℂ (Set.range palmGaussianOrthonormalVector)).topologicalClosure

private theorem palmHolomorphicPolynomialSpace_le :
    palmHolomorphicPolynomialSpace ≤ palmPolynomialSpace :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (by
    rintro _ ⟨p, rfl⟩
    exact ⟨(p, 0), rfl⟩))

private theorem palmPolynomialLp_mem_space (x : PalmGaussianPolynomial) :
    palmPolynomialLp x ∈ palmPolynomialSpace := by
  have hr : LinearMap.range (Finsupp.linearCombination ℂ
      (fun a : ℕ × ℕ => palmGaussianLadder a.1 a.2)) = ⊤ :=
    (Finsupp.range_linearCombination ..).trans palmGaussianLadder_span
  obtain ⟨c, hc⟩ := LinearMap.range_eq_top.mp hr x
  rw [← hc, Finsupp.linearCombination_apply, map_finsuppSum]
  apply Submodule.finsuppSum_mem
  intro a _
  rw [map_smul]
  apply Submodule.smul_mem
  have hm : palmGaussianOrthonormalVector a ∈ palmPolynomialSpace :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self a))
  let t := Real.sqrt (Real.pi * a.1.factorial * a.2.factorial)
  have ht : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ladder_mass_pos a)).ne'
  have he : (t : ℂ) • palmGaussianOrthonormalVector a =
      palmPolynomialLp (palmGaussianLadder a.1 a.2) := by
    unfold palmGaussianOrthonormalVector
    rw [smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ ht, one_smul]
  rw [← he]
  exact Submodule.smul_mem _ _ hm

private theorem palmPolynomial_create_normalized (p q : ℕ) :
    palmPolynomialLp (palmPolynomialCreate
      (((Real.sqrt (Real.pi * p.factorial * q.factorial))⁻¹ : ℝ) • palmGaussianLadder p q)) =
      (Real.sqrt (q + 1 : ℝ) : ℂ) • palmGaussianOrthonormalVector (p, q + 1) := by
  rw [← Complex.coe_smul, map_smul, map_smul]
  change (((Real.sqrt (Real.pi * p.factorial * q.factorial))⁻¹ : ℝ) : ℂ) •
      palmPolynomialLp (palmGaussianLadder p (q + 1)) = _
  unfold palmGaussianOrthonormalVector
  rw [smul_smul]
  congr 1
  rw [← Complex.ofReal_mul, Complex.ofReal_inj]
  have hprod : Real.pi * (p.factorial : ℝ) * ((q + 1).factorial : ℝ) =
      (q + 1 : ℝ) * (Real.pi * p.factorial * q.factorial) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [hprod, Real.sqrt_mul (by positivity : 0 ≤ (q + 1 : ℝ))]
  have hq : (Real.sqrt (q + 1 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

private theorem palmLower_coefficient (x : PalmGaussianPolynomial) (p q : ℕ) :
    inner ℂ (palmGaussianOrthonormalVector (p, q)) (palmPolynomialLp (palmPolynomialLower x)) =
      (Real.sqrt (q + 1 : ℝ) : ℂ) *
        inner ℂ (palmGaussianOrthonormalVector (p, q + 1)) (palmPolynomialLp x) := by
  let a : PalmGaussianPolynomial :=
    ((Real.sqrt (Real.pi * p.factorial * q.factorial))⁻¹ : ℝ) • palmGaussianLadder p q
  have h : palmPolynomialLp a = palmGaussianOrthonormalVector (p, q) := by
    unfold a palmGaussianOrthonormalVector
    rw [← Complex.coe_smul, map_smul]
  rw [← h, palmPolynomialLp_adjoint, palmPolynomial_create_normalized, inner_smul_left,
    Complex.conj_ofReal]

private theorem palmGaussianOrthonormal_high_orthogonal (i : ℕ × ℕ) (hi : i.2 ≠ 0) :
    palmGaussianOrthonormalVector i ∈ palmHolomorphicPolynomialSpaceᗮ := by
  rw [palmHolomorphicPolynomialSpace, Submodule.orthogonal_closure,
    Submodule.mem_orthogonal']
  intro w hw
  refine Submodule.span_induction ?_ (by simp) (fun a b ha hb e f => ?_)
    (fun c a ha e => ?_) hw
  · rintro _ ⟨p, rfl⟩
    rw [orthonormal_iff_ite.mp palmGaussianOrthonormal_orthonormal, ite_eq_right]
    intro he
    exact hi (congrArg Prod.snd he)
  · simp [inner_add_right, e, f]
  · simp [inner_smul_right, e]

/-- The constant-one Gaussian projection estimate on every evaluated
one-variable polynomial, with projection onto the holomorphic polynomial closure. -/
theorem palmGaussianPolynomial_projection_bound (x : PalmGaussianPolynomial) :
    ‖palmPolynomialLp x - palmHolomorphicPolynomialSpace.starProjection (palmPolynomialLp x)‖ ^ 2 ≤
      ‖palmPolynomialLp (palmPolynomialLower x)‖ ^ 2 := by
  let W := palmPolynomialSpace
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe
  let v : ℕ × ℕ → W := fun a => ⟨palmGaussianOrthonormalVector a,
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self a))⟩
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp palmGaussianOrthonormal_orthonormal
  have htotal : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    intro u _
    have he : Topology.IsEmbedding ((↑) : W → Lp ℂ 2 palmGaussianArea) :=
      Topology.IsEmbedding.subtypeVal
    have hr : Set.range palmGaussianOrthonormalVector = Subtype.val '' Set.range v := by
      ext z
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨v a, ⟨a, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, rfl⟩
    -- Pull density of the generators back along the embedding.
    change u ∈ closure (Submodule.span ℂ (Set.range v) : Set W)
    rw [he.closure_eq_preimage_closure_image]
    change (u : Lp ℂ 2 palmGaussianArea) ∈ closure
      (W.subtype '' (Submodule.span ℂ (Set.range v) : Set W))
    rw [← Submodule.map_coe, Submodule.map_span]
    change (u : Lp ℂ 2 palmGaussianArea) ∈ closure
      (Submodule.span ℂ (Subtype.val '' Set.range v) : Set (Lp ℂ 2 palmGaussianArea))
    rw [← hr]
    exact u.property
  let b : HilbertBasis (ℕ × ℕ) ℂ W := HilbertBasis.mk hv htotal
  have hb : ⇑b = v := HilbertBasis.coe_mk hv htotal
  let X := palmPolynomialLp x
  let P := palmHolomorphicPolynomialSpace.starProjection X
  let U : W := ⟨X - P, Submodule.sub_mem _ (palmPolynomialLp_mem_space x)
    (palmHolomorphicPolynomialSpace_le (Submodule.starProjection_apply_mem _ _))⟩
  let D : Unit → W := fun _ => ⟨palmPolynomialLp (palmPolynomialLower x), palmPolynomialLp_mem_space _⟩
  change ‖U‖ ^ 2 ≤ ‖D ()‖ ^ 2
  have h := palmNorm_sq_le_sum_of_shifted_coefficients b U D
    {i | i.2 ≠ 0} (fun _ => ()) (fun i => (i.1, i.2 - 1)) ?_ ?_ ?_
  · simpa using h
  · intro i hi
    rw [hb]
    change inner ℂ (palmGaussianOrthonormalVector i) (X - P) = 0
    have hzero : i.2 = 0 := not_not.mp hi
    obtain ⟨p, q⟩ := i
    change q = 0 at hzero
    subst q
    have hm : palmGaussianOrthonormalVector (p, 0) ∈ palmHolomorphicPolynomialSpace :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self p))
    rw [← inner_conj_symm, Submodule.starProjection_inner_eq_zero _ _ hm, map_zero]
  · rintro _ ⟨p,q⟩ hq ⟨r,s⟩ hs he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    have hq0 : q ≠ 0 := hq.1
    have hs0 : s ≠ 0 := hs.1
    exact Prod.ext h1 (by dsimp at h2; omega)
  · rintro ⟨p,q⟩ hq
    rw [hb]
    change q ≠ 0 at hq
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
    change ‖inner ℂ (palmGaussianOrthonormalVector (p, q + 1)) (X - P)‖ ^ 2 ≤
      ‖inner ℂ (palmGaussianOrthonormalVector (p, q + 1 - 1))
        (palmPolynomialLp (palmPolynomialLower x))‖ ^ 2
    have hzero : inner ℂ (palmGaussianOrthonormalVector (p, q + 1)) P = 0 :=
      (Submodule.mem_orthogonal' _ _).mp (palmGaussianOrthonormal_high_orthogonal (p, q + 1)
        (by simp)) _ (Submodule.starProjection_apply_mem _ _)
    rw [inner_sub_right, hzero, sub_zero, Nat.add_sub_cancel, palmLower_coefficient, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) q])

/-! ## Contractions of finite orbital expansions -/

/-- A single orbital coefficient on a support window, in area normalization. -/
theorem palmWindowCoefficient_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ z, f z * conj (g z) ∂μ‖ ^ 2 ≤
      (∫ z, ‖g z‖ ^ 2 ∂μ) * (∫ z, ‖f z‖ ^ 2 ∂μ) := by
  have hp : (2 : ℝ).HolderConjugate 2 := by
    exact Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hm := integral_mul_norm_le_Lp_mul_Lq hp
    (by simpa using hf) (by simpa using hg)
  have hh : ‖∫ z, f z * conj (g z) ∂μ‖ ≤
      Real.sqrt (∫ z, ‖f z‖ ^ 2 ∂μ) * Real.sqrt (∫ z, ‖g z‖ ^ 2 ∂μ) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_mul, Complex.norm_conj]
    simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using hm
  calc
    _ ≤ (Real.sqrt (∫ z, ‖f z‖ ^ 2 ∂μ) * Real.sqrt (∫ z, ‖g z‖ ^ 2 ∂μ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hh 2
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), mul_comm]

open Ginibre.Finite (phi)
open Ginibre.Finite.Gaudin (integrable_phi_mul_conj phi_orthonormal)
open Ginibre.Dyn.FiniteOrbit (orbitalMatrix)

private theorem memLp_phi (j : ℕ) : MemLp (phi j) 2 (volume : Measure ℂ) := by
  have hp : Continuous (phi j) := by unfold phi; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable]
  simpa only [norm_mul, Complex.norm_conj, pow_two] using (integrable_phi_mul_conj j j).norm

/-- The trace factor in (4.8) bounds every finite sum of local high-orbital
coefficients. The result uses the area orbitals and the exact factor one. -/
theorem palmWindowHighCoefficients_sq_le (N : ℕ) {B : Set ℂ} (hb : Bornology.IsBounded B)
    {f : ℂ → ℂ} (hf : MemLp f 2 (volume.restrict B)) (s : Finset ℕ) :
    (∑ a ∈ s, ‖∫ z in B, f z * conj (phi (N + 1 + a) z)‖ ^ 2) ≤
      palmOrbitalTailMass B N * ∫ z in B, ‖f z‖ ^ 2 := by
  calc
    _ ≤ ∑ a ∈ s, (∫ z in B, ‖phi (N + 1 + a) z‖ ^ 2) * ∫ z in B, ‖f z‖ ^ 2 := by
      exact Finset.sum_le_sum fun a _ =>
        palmWindowCoefficient_sq_le hf ((memLp_phi _).mono_measure Measure.restrict_le_self)
    _ ≤ _ := by
      rw [← Finset.sum_mul, palmOrbitalTailMass_eq_tsum B hb N]
      gcongr
      apply Summable.sum_le_tsum
      · exact fun _ _ => integral_nonneg fun _ => sq_nonneg _

      · apply summable_of_sum_range_le (c := (volume.real B) * Real.pi⁻¹)
        · exact fun _ => integral_nonneg fun _ => sq_nonneg _
        · intro n
          rw [← integral_finsetSum]
          · have hdiag : ∀ z : ℂ, (∑ a ∈ Finset.range n, ‖phi (N + 1 + a) z‖ ^ 2) ≤ Real.pi⁻¹ := by
              intro z
              have he := Ginibre.Dyn.FiniteOrbit.Korbit_diag_le (N + 1) n z
              unfold Ginibre.Dyn.FiniteOrbit.Korbit at he
              simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj,
                Complex.ofReal_re, Complex.normSq_eq_norm_sq] at he
              rw [← Fin.sum_univ_eq_sum_range (fun a => ‖phi (N + 1 + a) z‖ ^ 2)]
              exact he
            simpa only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] using
              (integral_mono_of_nonneg (ae_of_all _ fun z => Finset.sum_nonneg fun a _ =>
                sq_nonneg ‖phi (N + 1 + a) z‖)
                (integrableOn_const hb.measure_lt_top.ne) (ae_of_all _ hdiag))
          · intro a _
            exact ((memLp_phi _).mono_measure Measure.restrict_le_self).norm.integrable_sq


/-- Slater matrix with prescribed orbitals in the given order. -/
def palmSlaterMatrix {n : ℕ} (k : Fin n → ℕ) (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => phi (k j) (x i)

/-- Contracting a Slater determinant against one area orbital selects exactly
the corresponding cofactors. No assumption about the orbital list is needed. -/
theorem palmOrbitalContract_cofactor {n : ℕ} (k : Fin (n + 1) → ℕ) (a : ℕ)
    (y : Fin n → ℂ) :
    (∫ z : ℂ, (palmSlaterMatrix k (Fin.cons z y)).det * conj (phi a z)) =
      ∑ j : Fin (n + 1), if k j = a then
        (-1 : ℂ) ^ j.val *
          (palmSlaterMatrix (k ∘ j.succAbove) y).det else 0 := by
  classical
  let c : Fin (n + 1) → ℂ := fun j => (-1 : ℂ) ^ j.val *
    (palmSlaterMatrix (k ∘ j.succAbove) y).det
  have hterm (z : ℂ) :
      (palmSlaterMatrix k (Fin.cons z y)).det * conj (phi a z) =
        ∑ j : Fin (n + 1), c j * (phi (k j) z * conj (phi a z)) := by
    rw [Matrix.det_succ_row_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hminor :
        (palmSlaterMatrix k (Fin.cons z y)).submatrix Fin.succ j.succAbove =
          (palmSlaterMatrix (k ∘ j.succAbove) y) := by
      ext i l
      simp [palmSlaterMatrix, Matrix.submatrix_apply]
    rw [hminor]
    simp only [palmSlaterMatrix, Matrix.of_apply, Fin.cons_zero, c]
    ring
  simp_rw [hterm]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, phi_orthonormal]
    by_cases h : k j = a <;> simp [h, c]
  · intro j _
    exact (integrable_phi_mul_conj (k j) a).const_mul _

/-- In particular the contraction of the finite shifted Palm ground vanishes
at every unoccupied orbital beyond `n+1`. -/
theorem palmGroundContract_high_eq_zero {n a : ℕ} (ha : n + 1 < a) (y : Fin n → ℂ) :
    (∫ z : ℂ, (orbitalMatrix 1 (n + 1) (Fin.cons z y)).det * conj (phi a z)) = 0 := by
  change (∫ z : ℂ, (palmSlaterMatrix (fun j => 1 + j.val) (Fin.cons z y)).det *
    conj (phi a z)) = 0
  rw [palmOrbitalContract_cofactor]
  apply Finset.sum_eq_zero
  intro j _
  have hj := j.isLt
  rw [ite_eq_right (by omega)]

/-- Normalized finite Palm wavefunction in the area representation. -/
def palmGroundArea (N : ℕ) (x : Fin N → ℂ) : ℂ :=
  (orbitalMatrix 1 N x).det / (Real.sqrt (N.factorial : ℝ) : ℂ)

private theorem palmGroundArea_contract_high {n a : ℕ} (ha : n + 1 < a) (y : Fin n → ℂ) :
    (∫ z : ℂ, palmGroundArea (n + 1) (Fin.cons z y) * conj (phi a z)) = 0 := by
  simp only [palmGroundArea, div_eq_mul_inv]
  have he (z : ℂ) :
      (orbitalMatrix 1 (n + 1) (Fin.cons z y)).det * (↑(Real.sqrt ((n + 1).factorial : ℝ)))⁻¹ *
          conj (phi a z) =
        (↑(Real.sqrt ((n + 1).factorial : ℝ)) : ℂ)⁻¹ *
          ((orbitalMatrix 1 (n + 1) (Fin.cons z y)).det * conj (phi a z)) := by ring
  simp_rw [he]
  rw [integral_const_mul, palmGroundContract_high_eq_zero ha, mul_zero]

/-- The pointwise conditional contraction bound after subtracting the
deletion value. Multiply by the particle count when integrating over the
remaining coordinates to use the normalized annihilation operator. -/
theorem palmGroundContract_high_sq_le {n : ℕ} {B : Set ℂ} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) (y : Fin n → ℂ) (f : ℂ → ℂ) (c : ℂ)
    (hlocal : ∀ z ∉ B, f z = c)
    (hf : MemLp (fun z => (f z - c) * palmGroundArea (n + 1) (Fin.cons z y))
      2 (volume : Measure ℂ))
    (hc : MemLp (fun z => c * palmGroundArea (n + 1) (Fin.cons z y)) 2 (volume : Measure ℂ))
    (s : Finset ℕ) :
    (∑ a ∈ s, ‖∫ z : ℂ, (f z * palmGroundArea (n + 1) (Fin.cons z y)) *
      conj (phi (n + 1 + 1 + a) z)‖ ^ 2) ≤
    palmOrbitalTailMass B (n + 1) *
      (∫ z in B, ‖(f z - c) * palmGroundArea (n + 1) (Fin.cons z y)‖ ^ 2) := by
  have he (a : ℕ) :
      (∫ z : ℂ, (f z * palmGroundArea (n + 1) (Fin.cons z y)) * conj (phi (n + 1 + 1 + a) z)) =
      ∫ z in B, ((f z - c) * palmGroundArea (n + 1) (Fin.cons z y)) *
        conj (phi (n + 1 + 1 + a) z) := by
    let k := n + 1 + 1 + a
    let g : ℂ → ℂ := fun z => palmGroundArea (n + 1) (Fin.cons z y)
    let b : ℂ → ℂ := fun z => conj (phi k z)
    have hϕ : Continuous (phi k) := by unfold phi; fun_prop
    have hL : MemLp b 2 (volume : Measure ℂ) := (memLp_phi k).congr_norm
      hϕ.star.aestronglyMeasurable (ae_of_all _ fun z => (Complex.norm_conj (phi k z)).symm)
    change (∫ z : ℂ, (f z * g z) * b z) = ∫ z in B, ((f z - c) * g z) * b z
    have hadd (z : ℂ) :
        (f z * g z) * b z = ((f z - c) * g z) * b z + (c * g z) * b z := by ring
    simp_rw [hadd]
    have hfI : Integrable (fun z => ((f z - c) * g z) * b z) := hf.integrable_mul hL
    have hcI : Integrable (fun z => (c * g z) * b z) := hc.integrable_mul hL
    rw [integral_add hfI hcI]
    have hcancel : (∫ z, (c * g z) * b z) = 0 := by
      simp_rw [mul_assoc]
      rw [integral_const_mul, palmGroundArea_contract_high (show n + 1 < k by dsimp [k]; omega), mul_zero]
    rw [hcancel, add_zero, ← integral_indicator hB]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      by_cases hz : z ∈ B
      · simp [hz]
      · simp [hz, hlocal z hz]
  simp_rw [he]
  exact palmWindowHighCoefficients_sq_le (n + 1) hb (hf.mono_measure Measure.restrict_le_self) s


open Ginibre.Finite.Gaudin (sign_sq)


private def slaterTerm {n : ℕ} (k l : Fin n → ℕ) (σ τ : Equiv.Perm (Fin n))
    (x : Fin n → ℂ) : ℂ :=
  ∏ i : Fin n, phi (k (σ i)) (x i) * conj (phi (l (τ i)) (x i))

private def slaterSign {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℂ :=
  (↑(Equiv.Perm.sign σ) : ℂ) * (↑(Equiv.Perm.sign τ) : ℂ)

private theorem slaterTerm_integrable {n : ℕ} (k l : Fin n → ℕ) (σ τ : Equiv.Perm (Fin n)) :
    Integrable (slaterTerm k l σ τ) :=
  Integrable.fintype_prod (f := fun i z => phi (k (σ i)) z * conj (phi (l (τ i)) z))
    (fun i => integrable_phi_mul_conj (k (σ i)) (l (τ i)))

private theorem integral_slaterTerm {n : ℕ} (k l : Fin n → ℕ) (σ τ : Equiv.Perm (Fin n)) :
    (∫ x : Fin n → ℂ, slaterTerm k l σ τ x) = if k ∘ σ = l ∘ τ then 1 else 0 := by
  classical
  change (∫ x : Fin n → ℂ, ∏ i : Fin n, phi (k (σ i)) (x i) * conj (phi (l (τ i)) (x i))) = _
  rw [integral_fintype_prod_volume_eq_prod (fun i (z : ℂ) => phi (k (σ i)) z * conj (phi (l (τ i)) z))]
  simp_rw [phi_orthonormal]
  by_cases h : k ∘ σ = l ∘ τ
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun i _ => ite_eq_left ?_
    exact congrFun h i
  · rw [ite_eq_right h]
    have hsome : ∃ i : Fin n, k (σ i) ≠ l (τ i) := by
      by_contra! he
      exact h (funext he)
    obtain ⟨i, hi⟩ := hsome
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem slaterExpansion {n : ℕ} (k : Fin n → ℕ) (x : Fin n → ℂ) :
    (palmSlaterMatrix k x).det = ∑ σ : Equiv.Perm (Fin n), (↑(Equiv.Perm.sign σ) : ℂ) *
      ∏ i : Fin n, phi (k (σ i)) (x i) := by
  unfold palmSlaterMatrix
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]

private theorem slaterPairExpansion {n : ℕ} (k l : Fin n → ℕ) (x : Fin n → ℂ) :
    (palmSlaterMatrix k x).det * conj ((palmSlaterMatrix l x).det) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), slaterSign σ τ * slaterTerm k l σ τ x := by
  rw [slaterExpansion, slaterExpansion, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  unfold slaterTerm slaterSign
  rw [map_mul, map_prod, Finset.prod_mul_distrib]
  have hτ : conj (↑(Equiv.Perm.sign τ) : ℂ) = (↑(Equiv.Perm.sign τ) : ℂ) := by simp
  rw [hτ]
  ring

/-- Products of two Slater waves are integrable, even without orthogonality. -/
theorem integrable_palmSlaterMatrix_pair {n : ℕ} (k l : Fin n → ℕ) :
    Integrable (fun x : Fin n → ℂ => (palmSlaterMatrix k x).det * conj ((palmSlaterMatrix l x).det)) := by
  simp_rw [slaterPairExpansion]
  exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ =>
    (slaterTerm_integrable k l σ τ).const_mul _

private theorem integral_palmSlaterMatrix_pair {n : ℕ} (k l : Fin n → ℕ) :
    (∫ x : Fin n → ℂ, (palmSlaterMatrix k x).det * conj ((palmSlaterMatrix l x).det)) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        slaterSign σ τ * (if k ∘ σ = l ∘ τ then 1 else 0) := by
  classical
  simp_rw [slaterPairExpansion]
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ fun τ _ =>
    (slaterTerm_integrable k l σ τ).const_mul _)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ (fun τ _ => (slaterTerm_integrable k l σ τ).const_mul _)]
  simp_rw [integral_const_mul, integral_slaterTerm]

/-- Slater waves on different occupied sets are orthogonal in area. -/
theorem integral_palmSlaterMatrix_pair_eq_zero {n : ℕ} (k l : Fin n → ℕ)
    (hne : Set.range k ≠ Set.range l) :
    (∫ x : Fin n → ℂ, (palmSlaterMatrix k x).det * conj ((palmSlaterMatrix l x).det)) = 0 := by
  classical
  rw [integral_palmSlaterMatrix_pair]
  have he (σ τ : Equiv.Perm (Fin n)) : k ∘ σ ≠ l ∘ τ := by
    intro h
    apply hne
    have hσ : Set.range (k ∘ σ) = Set.range k := (Equiv.surjective σ).range_comp _
    have hτ : Set.range (l ∘ τ) = Set.range l := (Equiv.surjective τ).range_comp _
    rw [← hσ, ← hτ, h]
  simp [he]

/-- A Slater determinant made of distinct area orbitals has square mass `n!`
before division by the square-root factorial. -/
theorem palmSlaterMatrix_square_mass {n : ℕ} (k : Fin n → ℕ) (hk : Function.Injective k) :
    (∫ x : Fin n → ℂ, ‖(palmSlaterMatrix k x).det‖ ^ 2) = n.factorial := by
  classical
  have hcomplex : (∫ x : Fin n → ℂ, (palmSlaterMatrix k x).det * conj ((palmSlaterMatrix k x).det)) =
      (n.factorial : ℂ) := by
    rw [integral_palmSlaterMatrix_pair]
    have he (σ τ : Equiv.Perm (Fin n)) : k ∘ σ = k ∘ τ ↔ σ = τ :=
      ⟨fun h => Equiv.ext fun i => hk (congrFun h i), fun h => by rw [h]⟩
    simp_rw [he]
    simp [slaterSign, sign_sq, Fintype.card_perm]
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hcomplex
  rw [integral_complex_ofReal] at hcomplex
  exact_mod_cast hcomplex

/-- The normalized first-coordinate contraction of an area Slater determinant.
The prefactor is the quotient of `√(n+1)` by the wave's factorial normalization. -/
def palmSlaterAnnihilate {n : ℕ} (k : Fin (n + 1) → ℕ) (a : ℕ) (y : Fin n → ℂ) : ℂ :=
  ((Real.sqrt (n + 1 : ℝ) / Real.sqrt ((n + 1).factorial : ℝ) : ℝ) : ℂ) *
    (∫ z : ℂ, (palmSlaterMatrix k (Fin.cons z y)).det * conj (phi a z))


private theorem palmSlaterAnnihilate_eq_cofactor {n : ℕ} (k : Fin (n + 1) → ℕ)
    (hk : Function.Injective k) (j : Fin (n + 1)) (y : Fin n → ℂ) :
    palmSlaterAnnihilate k (k j) y =
      ((Real.sqrt (n + 1 : ℝ) / Real.sqrt ((n + 1).factorial : ℝ) : ℝ) : ℂ) *
        ((-1 : ℂ) ^ j.val * (palmSlaterMatrix (k ∘ j.succAbove) y).det) := by
  classical
  unfold palmSlaterAnnihilate
  rw [palmOrbitalContract_cofactor, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [ite_eq_left rfl]
  · intro i _ hi
    rw [ite_eq_right (fun h => hi (hk h))]

private theorem palmSlaterAnnihilate_eq_zero {n : ℕ} (k : Fin (n + 1) → ℕ)
    {a : ℕ} (ha : a ∉ Set.range k) (y : Fin n → ℂ) :
    palmSlaterAnnihilate k a y = 0 := by
  classical
  unfold palmSlaterAnnihilate
  rw [palmOrbitalContract_cofactor]
  have hsum : (∑ j : Fin (n + 1), if k j = a then
      (-1 : ℂ) ^ j.val * (palmSlaterMatrix (k ∘ j.succAbove) y).det else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => ite_eq_right (fun h => ha ⟨j, h⟩)
  rw [hsum, mul_zero]

/-- For a single normalized orbital determinant the squared mass of the
annihilated wave is exactly the occupation number, zero or one. -/
theorem palmSlaterAnnihilate_square_mass {n : ℕ} (k : Fin (n + 1) → ℕ)
    (hk : Function.Injective k) (a : ℕ) :
    (∫ y : Fin n → ℂ, ‖palmSlaterAnnihilate k a y‖ ^ 2) = if a ∈ Set.range k then 1 else 0 := by
  classical
  by_cases ha : a ∈ Set.range k
  · obtain ⟨j, hj⟩ := ha
    have hnorm (y : Fin n → ℂ) :
        ‖palmSlaterAnnihilate k a y‖ ^ 2 =
          (Real.sqrt (n + 1 : ℝ) / Real.sqrt ((n + 1).factorial : ℝ)) ^ 2 *
            ‖(palmSlaterMatrix (k ∘ j.succAbove) y).det‖ ^ 2 := by
      rw [← hj, palmSlaterAnnihilate_eq_cofactor k hk j]
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    simp_rw [hnorm]
    rw [integral_const_mul, palmSlaterMatrix_square_mass _ (hk.comp Fin.succAbove_right_injective)]
    rw [ite_eq_left ⟨j, hj⟩, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hn : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    field_simp
  · simp [palmSlaterAnnihilate_eq_zero k ha, ha]


private theorem range_deleteOrbital {n : ℕ} (k : Fin (n + 1) → ℕ)
    (hk : Function.Injective k) (j : Fin (n + 1)) :
    Set.range (k ∘ j.succAbove) = Set.range k \ {k j} := by
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨j.succAbove i, rfl⟩, fun h => Fin.succAbove_ne j i
      (hk (Set.mem_singleton_iff.mp h))⟩
  · rintro ⟨⟨i, rfl⟩, hi⟩
    have hij : j ≠ i := by
      intro h
      subst i
      exact hi (Set.mem_singleton _)
    obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hij.symm
    exact ⟨m, congrArg k hm⟩

/-- Contractions by the same orbital of two waves with different occupied
sets are orthogonal. If both waves occupy that orbital, their reduced
occupied sets are still different. -/
theorem integral_palmSlaterAnnihilate_pair_eq_zero {n : ℕ} (k l : Fin (n + 1) → ℕ)
    (hk : Function.Injective k) (hl : Function.Injective l) (hne : Set.range k ≠ Set.range l) (a : ℕ) :
    (∫ y : Fin n → ℂ, palmSlaterAnnihilate k a y * conj (palmSlaterAnnihilate l a y)) = 0 := by
  by_cases ha : a ∈ Set.range k
  · by_cases hb : a ∈ Set.range l
    · obtain ⟨i, hi⟩ := ha
      obtain ⟨j, hj⟩ := hb
      have hki (y : Fin n → ℂ) := palmSlaterAnnihilate_eq_cofactor k hk i y
      have hlj (y : Fin n → ℂ) := palmSlaterAnnihilate_eq_cofactor l hl j y
      rw [hi] at hki
      rw [hj] at hlj
      simp_rw [hki, hlj]
      let c : ℂ := ((Real.sqrt (n + 1 : ℝ) / Real.sqrt ((n + 1).factorial : ℝ) : ℝ) : ℂ)
      have hexp (y : Fin n → ℂ) :
          c * ((-1 : ℂ) ^ i.val * (palmSlaterMatrix (k ∘ i.succAbove) y).det) *
              conj (c * ((-1 : ℂ) ^ j.val * (palmSlaterMatrix (l ∘ j.succAbove) y).det)) =
            (c * (-1 : ℂ) ^ i.val * conj (c * (-1 : ℂ) ^ j.val)) *
              ((palmSlaterMatrix (k ∘ i.succAbove) y).det *
                conj ((palmSlaterMatrix (l ∘ j.succAbove) y).det)) := by
        simp only [map_mul]
        ring
      change (∫ y : Fin n → ℂ, c * _ * conj (c * _)) = 0
      simp_rw [hexp]
      rw [integral_const_mul, integral_palmSlaterMatrix_pair_eq_zero, mul_zero]
      rw [range_deleteOrbital k hk i, range_deleteOrbital l hl j, hi, hj]
      intro h
      apply hne
      ext b
      by_cases hab : b = a
      · subst b
        exact iff_of_true ⟨i, hi⟩ ⟨j, hj⟩
      · have he := congrArg (fun s : Set ℕ => b ∈ s) h
        simpa [hab] using Iff.of_eq he
    · simp [palmSlaterAnnihilate_eq_zero l hb]
  · simp [palmSlaterAnnihilate_eq_zero k ha]


private theorem integrable_palmSlaterAnnihilate_pair {n : ℕ} (k l : Fin (n + 1) → ℕ)
    (hk : Function.Injective k) (hl : Function.Injective l) (a : ℕ) :
    Integrable (fun y : Fin n → ℂ => palmSlaterAnnihilate k a y * conj (palmSlaterAnnihilate l a y)) := by
  by_cases ha : a ∈ Set.range k
  · by_cases hb : a ∈ Set.range l
    · obtain ⟨i, hi⟩ := ha
      obtain ⟨j, hj⟩ := hb
      have hki (y : Fin n → ℂ) := palmSlaterAnnihilate_eq_cofactor k hk i y
      have hlj (y : Fin n → ℂ) := palmSlaterAnnihilate_eq_cofactor l hl j y
      rw [hi] at hki
      rw [hj] at hlj
      simp_rw [hki, hlj]
      let c : ℂ := ((Real.sqrt (n + 1 : ℝ) / Real.sqrt ((n + 1).factorial : ℝ) : ℝ) : ℂ)
      refine ((integrable_palmSlaterMatrix_pair (k ∘ i.succAbove) (l ∘ j.succAbove)).const_mul
        (c * (-1 : ℂ) ^ i.val * conj (c * (-1 : ℂ) ^ j.val))).congr ?_
      exact ae_of_all _ fun y => by
        change _ = (c * ((-1 : ℂ) ^ i.val * _)) * conj (c * ((-1 : ℂ) ^ j.val * _))
        simp only [map_mul]
        ring
    · simp [palmSlaterAnnihilate_eq_zero l hb]
  · simp [palmSlaterAnnihilate_eq_zero k ha]

/-- The squared mass after contracting a finite Slater expansion is the sum of
squared coefficients over the determinants that occupy that orbital. -/
theorem palmSlaterAnnihilate_sum_square_mass {n : ℕ} {ι : Type*} (S : Finset ι)
    (k : ι → Fin (n + 1) → ℕ) (c : ι → ℂ)
    (hk : ∀ i ∈ S, Function.Injective (k i))
    (hne : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Set.range (k i) ≠ Set.range (k j)) (a : ℕ) :
    (∫ y : Fin n → ℂ, ‖∑ i ∈ S, c i * palmSlaterAnnihilate (k i) a y‖ ^ 2) =
      ∑ i ∈ S, if a ∈ Set.range (k i) then ‖c i‖ ^ 2 else 0 := by
  classical
  let A (i : ι) (y : Fin n → ℂ) := palmSlaterAnnihilate (k i) a y
  let H (i j : ι) (y : Fin n → ℂ) :=
    (c i * conj (c j)) * (A i y * conj (A j y))
  have hH (i) (hi : i ∈ S) (j) (hj : j ∈ S) : Integrable (H i j) :=
    (integrable_palmSlaterAnnihilate_pair _ _ (hk i hi) (hk j hj) a).const_mul _
  have hnorm (y : Fin n → ℂ) : ((‖∑ i ∈ S, c i * A i y‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, H i j y := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold H
    rw [map_mul]
    ring
  have hprod (i : ι) (hi : i ∈ S) :
      (∫ y : Fin n → ℂ, ∑ j ∈ S, H i j y) =
        ((if a ∈ Set.range (k i) then ‖c i‖ ^ 2 else 0 : ℝ) : ℂ) := by
    rw [integral_finsetSum _ (fun j hj => hH i hi j hj), Finset.sum_eq_single_of_mem i hi]
    · unfold H
      rw [integral_const_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hd : (∫ y : Fin n → ℂ, A i y * conj (A i y)) =
          ((if a ∈ Set.range (k i) then 1 else 0 : ℝ) : ℂ) := by
        simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [integral_complex_ofReal, palmSlaterAnnihilate_square_mass _ (hk i hi)]
      rw [hd]
      by_cases ha : a ∈ Set.range (k i) <;> simp [ha]
    · intro j hj hji
      unfold H A
      rw [integral_const_mul, integral_palmSlaterAnnihilate_pair_eq_zero
        _ _ (hk i hi) (hk j hj) (hne i hi j hj hji.symm), mul_zero]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  change (∫ y : Fin n → ℂ, ((‖∑ i ∈ S, c i * A i y‖ ^ 2 : ℝ) : ℂ)) = _
  simp_rw [hnorm]
  rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ fun j hj => hH i hi j hj)]
  exact Finset.sum_congr rfl hprod

/-- Counting the occupied high orbitals bounds the high part of a finite
expansion. Every high determinant contributes at least one copy of its
squared coefficient to the sum of contraction masses. -/
theorem palmHigh_occupation_finite {n : ℕ} {ι : Type*} (S : Finset ι) (T : Finset ℕ)
    (k : ι → Fin (n + 1) → ℕ) (c : ι → ℂ)
    (hk : ∀ i ∈ S, Function.Injective (k i))
    (hne : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Set.range (k i) ≠ Set.range (k j))
    (hT : ∀ i ∈ S, ∀ j : Fin (n + 1), n + 1 < k i j → k i j ∈ T) :
    (∑ i ∈ S, if ∃ j : Fin (n + 1), n + 1 < k i j then ‖c i‖ ^ 2 else 0) ≤
      ∑ a ∈ T, ∫ y : Fin n → ℂ, ‖∑ i ∈ S, c i * palmSlaterAnnihilate (k i) a y‖ ^ 2 := by
  classical
  simp_rw [palmSlaterAnnihilate_sum_square_mass S k c hk hne]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : ∃ j : Fin (n + 1), n + 1 < k i j
  · rw [ite_eq_left h]
    obtain ⟨j, hj⟩ := h
    simpa only [ite_eq_left (Set.mem_range_self j)] using
      (Finset.single_le_sum (f := fun a => if a ∈ Set.range (k i) then ‖c i‖ ^ 2 else 0)
        (fun a _ => by split <;> positivity) (hT i hi j hj))
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun a _ => by split <;> positivity

/-! ## Remaining finite estimates and the scalar limit step -/

/-- Closed holomorphic sector of the finite-product Gaussian space, using
complex-differentiable representatives. -/
def palmProductHolomorphicSpace (N : ℕ) :
    Submodule ℂ (Lp ℂ 2 (palmGaussianReference N)) :=
  (Submodule.span ℂ {v : Lp ℂ 2 (palmGaussianReference N) | ∃ g : (Fin N → ℂ) → ℂ,
    Differentiable ℂ g ∧ (v : (Fin N → ℂ) → ℂ) =ᵐ[palmGaussianReference N] g}).topologicalClosure

instance palmProductHolomorphicSpace_complete (N : ℕ) :
    CompleteSpace (palmProductHolomorphicSpace N) :=
  (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe

/-- Centered ground test in the Gaussian (holomorphic wave) representation. -/
def palmGaussianGroundTest {N : ℕ} (f : (Fin N → ℂ) → ℝ) (c : ℝ)
    (x : Fin N → ℂ) : ℂ :=
  ((f x - c : ℝ) : ℂ) * palmHolomorphicGround N x

/-- Slot derivative in the finite Gaussian product. -/
def palmGaussianGroundDbar {N : ℕ} (f : (Fin N → ℂ) → ℝ) (c : ℝ)
    (i : Fin N) (x : Fin N → ℂ) : ℂ :=
  palmDbar (fun z => palmGaussianGroundTest f c (Function.update x i z)) (x i)

/-- The remaining analytic projection estimate in (4.7) for actual ground
tests. The square-integrability conditions specify the derivative domain. -/
def PalmGaussianGroundProjection : Prop :=
  ∀ (N : ℕ) (f : (Fin N → ℂ) → ℝ) (c : ℝ), ContDiff ℝ 1 f →
    ∀ (u : Lp ℂ 2 (palmGaussianReference N)),
    (u : (Fin N → ℂ) → ℂ) =ᵐ[palmGaussianReference N] palmGaussianGroundTest f c →
    (∀ i, MemLp (palmGaussianGroundDbar f c i) 2 (palmGaussianReference N)) →
    ‖u - (palmProductHolomorphicSpace N).starProjection u‖ ^ 2 ≤
      ∑ i : Fin N, ∫ x, ‖palmGaussianGroundDbar f c i x‖ ^ 2 ∂palmGaussianReference N

/-- Closed span of area Slater waves with an orbital above the finite Palm
occupancy. The columns use increasing orbital numbers. -/
def palmAreaHighSpace (N : ℕ) : Submodule ℂ (Lp ℂ 2 (volume : Measure (Fin N → ℂ))) :=
  (Submodule.span ℂ {u : Lp ℂ 2 (volume : Measure (Fin N → ℂ)) | ∃ k : Fin N ↪o ℕ, (∃ i, N < k i) ∧
    (u : (Fin N → ℂ) → ℂ) =ᵐ[volume] (fun x => (palmSlaterMatrix k x).det)}).topologicalClosure

instance palmAreaHighSpace_complete (N : ℕ) : CompleteSpace (palmAreaHighSpace N) :=
  (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe

open Ginibre.ConfSpace (Conf ofTuple)

/-- The deletion-square statistic on labelled tuples. -/
def palmWindowDeletionSquare {n : ℕ} (B : Set ℂ) (f : Conf → ℝ) (x : Fin (n + 1) → ℂ) : ℝ :=
  open Classical in
  ∑ i : Fin (n + 1), if x i ∈ B then
    (f (ofTuple x) - f (ofTuple (x ∘ i.succAbove))) ^ 2 else 0

/-- The remaining projection estimate of (4.8) in the area realization.
A deletion outside the support window leaves the statistic unchanged. -/
def PalmHighOccupationEstimate : Prop :=
  ∀ (n : ℕ) (B : Set ℂ), MeasurableSet B → Bornology.IsBounded B →
    ∀ (f : Conf → ℝ) (c : ℝ),
      (∀ x : Fin (n + 1) → ℂ, ∀ i : Fin (n + 1), x i ∉ B →
        f (ofTuple x) = f (ofTuple (x ∘ i.succAbove))) →
      Integrable (palmWindowDeletionSquare B f) (Ginibre.Dyn.FiniteOrbit.shiftedFiniteLaw 1 (n + 1)) →
      ∀ (u : Lp ℂ 2 (volume : Measure (Fin (n + 1) → ℂ))),
        (u : (Fin (n + 1) → ℂ) → ℂ) =ᵐ[volume]
          (fun x => ((f (ofTuple x) - c : ℝ) : ℂ) * palmGroundArea (n + 1) x) →
        ‖(palmAreaHighSpace (n + 1)).starProjection u‖ ^ 2 ≤
          palmOrbitalTailMass B (n + 1) *
            ∫ x, palmWindowDeletionSquare B f x ∂Ginibre.Dyn.FiniteOrbit.shiftedFiniteLaw 1 (n + 1)


/-- The high-orbital error vanishes along the finite Palm sequence whenever
the deletion-square expectations have a uniform upper bound. -/
theorem tendsto_palmOrbitalTailMass_mul_of_bounded {B : Set ℂ} (hb : Bornology.IsBounded B)
    {b : ℕ → ℝ} {C : ℝ} (hb0 : ∀ n, 0 ≤ b n) (hbC : ∀ n, b n ≤ C) :
    Tendsto (fun n => palmOrbitalTailMass B n * b n) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => mul_nonneg (palmOrbitalTailMass_nonneg _ _) (hb0 n))
    (fun n => mul_le_mul_of_nonneg_left (hbC n) (palmOrbitalTailMass_nonneg _ _)) ?_
  simpa using (tendsto_palmOrbitalTailMass B hb).mul (tendsto_const_nhds (x := C))

/-- Passing the two finite norm identities to the intrinsic inequality.
`gradient` denotes the occurrence energy, including the factor one half. -/
theorem palmIntrinsic_limit_of_finite_parts
    {variance gradient nonholomorphic low high error : ℕ → ℝ} {v e : ℝ}
    (hv : Tendsto variance atTop (𝓝 v)) (he : Tendsto gradient atTop (𝓝 e))
    (herr : Tendsto error atTop (𝓝 0))
    (hdecomp : ∀ n, variance n = nonholomorphic n + low n + high n)
    (hnon : ∀ n, nonholomorphic n ≤ gradient n / 2)
    (hlow : ∀ n, low n ≤ variance n / 2) (hhigh : ∀ n, high n ≤ error n) :
    v ≤ e := by
  have hlim : Tendsto (fun n => gradient n + 2 * error n) atTop (𝓝 e) := by
    simpa using he.add (tendsto_const_nhds (x := (2 : ℝ)) |>.mul herr)
  exact le_of_tendsto_of_tendsto' hv hlim fun n => by linarith [hdecomp n, hnon n, hlow n, hhigh n]

/-- Passing the exact finite single-hole bound to (4.9). The limit
`coeff` is the sum of the two squared pairings with the pinned force. -/
theorem palmHole_limit_of_finite_parts
    {variance gradient nonholomorphic low high error coefficient : ℕ → ℝ} {v e coeff : ℝ}
    (hv : Tendsto variance atTop (𝓝 v)) (he : Tendsto gradient atTop (𝓝 e))
    (hcoeff : Tendsto coefficient atTop (𝓝 coeff)) (herr : Tendsto error atTop (𝓝 0))
    (hdecomp : ∀ n, variance n = nonholomorphic n + low n + high n)
    (hnon : ∀ n, nonholomorphic n ≤ gradient n / 2)
    (hlow : ∀ n, low n ≤ coefficient n) (hhigh : ∀ n, high n ≤ error n) :
    2 * v - 2 * coeff ≤ e := by
  have hlim : Tendsto (fun n => gradient n + 2 * error n) atTop (𝓝 e) := by
    simpa using he.add (tendsto_const_nhds (x := (2 : ℝ)) |>.mul herr)
  have h := (tendsto_const_nhds (x := (2 : ℝ))).mul hv
  have h' := (tendsto_const_nhds (x := (2 : ℝ))).mul hcoeff
  exact le_of_tendsto_of_tendsto' (h.sub h') hlim fun n => by
    linarith [hdecomp n, hnon n, hlow n, hhigh n]

end
end Ginibre.Fluct.Palm
