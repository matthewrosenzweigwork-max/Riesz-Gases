import Ginibre.Dyn.FiniteOrbit
import Ginibre.Dyn.Force
import Mathlib.Probability.Distributions.Poisson.Basic

/-! Exterior reciprocal moments for consecutive finite Ginibre orbitals. -/

namespace Ginibre.Dyn.PoleTail

open MeasureTheory Filter Set Finset Matrix ComplexConjugate
open Ginibre.Finite Ginibre.Finite.Gaudin Ginibre.Dyn.FiniteOrbit
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell
open scoped ENNReal NNReal Topology

noncomputable section

/-- Strict exterior pole. This uses the natural power of the inverse. -/
def outerIntegrand (T : ℝ) (a : ℕ) (z : ℂ) : ℂ :=
  {w : ℂ | T < ‖w‖}.indicator (fun w => w⁻¹ ^ a) z

/-- The finite exterior statistic, counted once per label. -/
def outerPole (T : ℝ) (a : ℕ) {N : ℕ} (x : Fin N → ℂ) : ℂ :=
  ∑ i : Fin N, outerIntegrand T a (x i)

private theorem measurable_exterior (T : ℝ) : MeasurableSet {w : ℂ | T < ‖w‖} :=
  measurableSet_lt measurable_const continuous_norm.measurable

theorem measurable_outerIntegrand (T : ℝ) (a : ℕ) : Measurable (outerIntegrand T a) :=
  (measurable_inv.pow_const a).indicator (measurable_exterior T)

private theorem norm_outerIntegrand_le {T : ℝ} (hT : 0 < T) (a : ℕ) (z : ℂ) :
    ‖outerIntegrand T a z‖ ≤ T⁻¹ ^ a := by
  by_cases hz : z ∈ {w : ℂ | T < ‖w‖}
  · rw [outerIntegrand, indicator_of_mem hz, norm_pow, norm_inv]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hT hz.le) a
  · rw [outerIntegrand, indicator_of_notMem hz, norm_zero]
    positivity

/-- Upper gamma tail, normalized by the orbital factorial. -/
def Q (T : ℝ) (j : ℕ) : ℝ :=
  (∫ u in Ioi (T ^ 2), Real.exp (-u) * u ^ j) / j.factorial

/-- One-orbital second moment with the integer exponent `j - a`. -/
def d (T : ℝ) (j a : ℕ) : ℝ :=
  (∫ u in Ioi (T ^ 2), Real.exp (-u) * u ^ ((j : ℤ) - (a : ℤ))) / j.factorial

/-- The radial integral defining `d` is integrable for every integer exponent `j - a`
at positive cutoff. -/
theorem integrableOn_d_integrand {T : ℝ} (hT : 0 < T) (j a : ℕ) :
    IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ ((j : ℤ) - (a : ℤ))) (Ioi (T ^ 2)) := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hI : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ j) (Ioi 0) := by
    have h := Real.GammaIntegral_convergent hj
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using h
  have hpow (n : ℤ) : Measurable (fun u : ℝ => u ^ n) := by
    cases n with
    | ofNat n => exact (measurable_id : Measurable (id : ℝ → ℝ)).pow_const n
    | negSucc n => exact ((measurable_id : Measurable (id : ℝ → ℝ)).pow_const (n + 1)).inv
  have hm : Measurable (fun u : ℝ => Real.exp (-u) * u ^ ((j : ℤ) - (a : ℤ))) :=
    (Real.continuous_exp.comp continuous_neg).measurable.mul (hpow _)
  refine ((hI.mono_set (Ioi_subset_Ioi (sq_nonneg T))).mul_const ((T ^ 2)⁻¹ ^ a)).mono
    hm.aestronglyMeasurable ?_
  filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (T ^ 2)))] with u hu
  have hu' : 0 < u := (sq_pos_of_pos hT).trans hu
  change ‖Real.exp (-u) * u ^ ((j : ℤ) - (a : ℤ))‖ ≤ ‖Real.exp (-u) * u ^ j * ((T ^ 2)⁻¹ ^ a)‖
  rw [zpow_sub₀ hu'.ne', zpow_natCast, zpow_natCast, div_eq_mul_inv, ← mul_assoc, ← inv_pow,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr hu'.le) (inv_anti₀ (sq_pos_of_pos hT) hu.le) _) (by positivity)

private theorem polar_norm {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    ‖Complex.polarCoord.symm p‖ = p.1 := by
  rw [Complex.polarCoord_symm_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp]
  simp

private theorem radial_square_integral {T : ℝ} (hT : 0 ≤ T) (F : ℝ → ℝ) :
    (∫ z : ℂ in {z | T < ‖z‖}, F (‖z‖ ^ 2)) =
      Real.pi * ∫ u in Ioi (T ^ 2), F u := by
  have hsq : (fun r : ℝ => r ^ 2) '' Ioi T = Ioi (T ^ 2) := by
    ext u
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact pow_lt_pow_left₀ hr hT (by decide)
    · intro hu
      have hu0 : 0 ≤ u := (sq_nonneg T).trans hu.le
      refine ⟨Real.sqrt u, ?_, Real.sq_sqrt hu0⟩
      rw [Set.mem_Ioi, ← Real.sqrt_sq hT]
      exact Real.sqrt_lt_sqrt (sq_nonneg T) hu
  have hi := integral_image_eq_integral_abs_deriv_smul
    (s := Ioi T) (f := fun r : ℝ => r ^ 2) (f' := fun r : ℝ => 2 * r) measurableSet_Ioi
    (fun r _ => by simpa using ((hasDerivAt_pow 2 r).hasDerivWithinAt (s := Ioi T)))
    (fun a ha b hb hab => by
      dsimp at hab
      have ha' := hT.trans ha.le
      have hb' := hT.trans hb.le
      nlinarith) F
  rw [hsq] at hi
  have hd : (∫ r in Ioi T, |2 * r| • F (r ^ 2)) = 2 * ∫ r in Ioi T, r * F (r ^ 2) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change |2 * r| • F (r ^ 2) = 2 * (r * F (r ^ 2))
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (hT.trans hr.le)), smul_eq_mul]
    ring
  have ht : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [← integral_indicator (measurable_exterior T), ← Complex.integral_comp_polarCoord_symm, ht]
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (Ioi T).indicator (fun r : ℝ => r * F (r ^ 2)) p.1 * (1 : ℝ) := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have hn := polar_norm hp.1.le
      simp only [smul_eq_mul, mul_one]
      by_cases h : T < p.1
      · rw [indicator_of_mem (show Complex.polarCoord.symm p ∈ {z | T < ‖z‖} by simpa only [mem_ofPred_eq, hn]),
          indicator_of_mem (show p.1 ∈ Ioi T from h), hn]
      · rw [indicator_of_notMem (show Complex.polarCoord.symm p ∉ {z | T < ‖z‖} by simpa only [mem_ofPred_eq, hn]),
          indicator_of_notMem (show p.1 ∉ Ioi T from h), mul_zero]
    _ = (∫ r in Ioi T, r * F (r ^ 2)) * (2 * Real.pi) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        integral_prod_mul ((Ioi T).indicator (fun r : ℝ => r * F (r ^ 2))) (fun _ : ℝ => (1 : ℝ)),
        setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hT)]
      simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo, smul_eq_mul, mul_one,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi)]
      ring
    _ = _ := by rw [hi, hd]; ring

private theorem orbital_norm_sq (j : ℕ) (z : ℂ) :
    ‖phi j z‖ ^ 2 = (Real.pi * j.factorial)⁻¹ * (Real.exp (-‖z‖ ^ 2) * (‖z‖ ^ 2) ^ j) := by
  have hf : (0 : ℝ) ≤ j.factorial := by positivity
  rw [phi_eq, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (cphi_pos j).le (Real.exp_pos _).le), mul_pow,
    mul_pow, ← Real.exp_nat_mul]
  unfold cphi
  rw [div_pow, inv_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hf]
  rw [← pow_mul]
  have he : (2 : ℝ) * (-‖z‖ ^ 2 / 2) = -‖z‖ ^ 2 := by ring
  norm_num at he ⊢
  rw [he, mul_comm j 2, pow_mul]
  ring

theorem orbitalOuterMass_eq_Q (T : ℝ) (hT : 0 ≤ T) (j : ℕ) :
    (∫ z : ℂ in {z | T < ‖z‖}, ‖phi j z‖ ^ 2) = Q T j := by
  simp only [orbital_norm_sq]
  rw [integral_const_mul, radial_square_integral hT (fun u => Real.exp (-u) * u ^ j), Q]
  field_simp [Real.pi_ne_zero, show (j.factorial : ℝ) ≠ 0 by positivity]

theorem outer_diag_eq_d {T : ℝ} (hT : 0 < T) (j a : ℕ) :
    (∫ z : ℂ, ‖outerIntegrand T a z * phi j z‖ ^ 2) = d T j a := by
  have hfun (z : ℂ) : ‖outerIntegrand T a z * phi j z‖ ^ 2 =
      {z : ℂ | T < ‖z‖}.indicator (fun z => (Real.pi * j.factorial)⁻¹ *
        (Real.exp (-‖z‖ ^ 2) * (‖z‖ ^ 2) ^ ((j : ℤ) - (a : ℤ)))) z := by
    by_cases hz : z ∈ {z : ℂ | T < ‖z‖}
    · have hz' : ‖z‖ ≠ 0 := (hT.trans hz).ne'
      rw [outerIntegrand, indicator_of_mem hz, indicator_of_mem hz, norm_mul, mul_pow, norm_pow,
        norm_inv, orbital_norm_sq, ← pow_mul, mul_comm a 2, pow_mul, zpow_sub₀ (pow_ne_zero _ hz'),
        zpow_natCast, zpow_natCast, inv_pow, inv_pow]
      ring
    · simp [outerIntegrand, indicator_of_notMem hz]
  simp_rw [hfun]
  rw [integral_indicator (measurable_exterior T), integral_const_mul,
    radial_square_integral hT.le (fun u => Real.exp (-u) * u ^ ((j : ℤ) - (a : ℤ))), d]
  field_simp [Real.pi_ne_zero, show (j.factorial : ℝ) ≠ 0 by positivity]

/-! ### Exterior orbital entries -/

private def entry (f : ℂ → ℂ) (j k : ℕ) (z : ℂ) : ℂ :=
  f z * phi j z * conj (phi k z)

private theorem phi_rot (u : Circle) (j : ℕ) (z : ℂ) :
    phi j (rotation u z) = (u : ℂ) ^ j * phi j z := by
  have hnorm : ‖rotation u z‖ = ‖z‖ := by simp [rotation_apply]
  rw [phi_eq, phi_eq, hnorm, rotation_apply, mul_pow]
  ring

private theorem outer_rot (u : Circle) (T : ℝ) (a : ℕ) (z : ℂ) :
    outerIntegrand T a (rotation u z) = ((u : ℂ)⁻¹) ^ a * outerIntegrand T a z := by
  have hnorm : ‖rotation u z‖ = ‖z‖ := by simp [rotation_apply]
  have he : rotation u z ∈ {w : ℂ | T < ‖w‖} ↔ z ∈ {w : ℂ | T < ‖w‖} := by
    simp only [mem_ofPred_eq, hnorm]
  unfold outerIntegrand
  by_cases h : z ∈ {w : ℂ | T < ‖w‖}
  · rw [indicator_of_mem (he.mpr h), indicator_of_mem h, rotation_apply, mul_inv, mul_pow]
  · rw [indicator_of_notMem (mt he.mp h), indicator_of_notMem h, mul_zero]

private theorem integral_entry_outer_off (T : ℝ) {j k a : ℕ}
    (hjk : j ≠ k + a) :
    (∫ z, entry (outerIntegrand T a) j k z) = 0 := by
  let b : ℝ := (j : ℝ) - k - a
  have hb : b ≠ 0 := by
    have h' : (j : ℝ) ≠ (k : ℝ) + (a : ℝ) := by exact_mod_cast hjk
    dsimp [b]
    intro h
    apply h'
    linarith
  let θ : ℝ := Real.pi / b
  let u : Circle := Circle.exp θ
  have hphase : ((u : ℂ)⁻¹) ^ a * (u : ℂ) ^ j * conj ((u : ℂ) ^ k) = -1 := by
    simp only [u, Circle.coe_exp, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_conj,
      ← Complex.exp_add]
    have hbθ : (b : ℂ) * (θ : ℂ) = (Real.pi : ℂ) := by
      norm_cast
      exact mul_div_cancel₀ _ hb
    have he :
        (a : ℂ) * -(θ * Complex.I) + (j : ℂ) * (θ * Complex.I) +
          conj ((k : ℂ) * (θ * Complex.I)) = Real.pi * Complex.I := by
      simp only [map_mul, Complex.conj_natCast, Complex.conj_ofReal, Complex.conj_I]
      have h : (b : ℂ) = (j : ℂ) - k - a := by simp [b]
      rw [h] at hbθ
      linear_combination hbθ * Complex.I
    rw [he, Complex.exp_pi_mul_I]
  have he (z : ℂ) : entry (outerIntegrand T a) j k (rotation u z) =
      -entry (outerIntegrand T a) j k z := by
    unfold entry
    rw [outer_rot, phi_rot, phi_rot, map_mul]
    calc
      _ = (((u : ℂ)⁻¹) ^ a * (u : ℂ) ^ j * conj ((u : ℂ) ^ k)) *
          (outerIntegrand T a z * phi j z * conj (phi k z)) := by ring
      _ = _ := by rw [hphase, neg_one_mul]
  have hi := (rotation u).measurePreserving.integral_comp
    (rotation u).toHomeomorph.measurableEmbedding (entry (outerIntegrand T a) j k)
  simp_rw [he, integral_neg] at hi
  linear_combination -(1 / 2 : ℂ) * hi

private theorem lower_phi (k a : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z⁻¹ ^ a * phi (k + a) z =
      (↑(cphi (k + a) / cphi k) : ℂ) * phi k z := by
  rw [phi_eq, phi_eq, pow_add]
  push_cast
  rw [inv_pow]
  field_simp [pow_ne_zero _ hz, (Complex.ofReal_ne_zero.mpr (cphi_pos k).ne')]

private theorem scalar_sq (k a : ℕ) :
    (cphi (k + a) / cphi k) ^ 2 = (k.factorial : ℝ) / (k + a).factorial := by
  unfold cphi
  have h (n : ℕ) : (0 : ℝ) < n.factorial := by positivity
  rw [div_pow, div_pow, div_pow, Real.sq_sqrt (h _).le, Real.sq_sqrt (h _).le]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos, (h k).ne', (h (k + a)).ne']

private theorem integral_entry_outer_lower {T : ℝ} (hT : 0 < T) (k a : ℕ) :
    (∫ z, entry (outerIntegrand T a) (k + a) k z) =
      (↑((cphi (k + a) / cphi k) * Q T k) : ℂ) := by
  have he (z : ℂ) : entry (outerIntegrand T a) (k + a) k z =
      (↑(cphi (k + a) / cphi k) : ℂ) *
        {w : ℂ | T < ‖w‖}.indicator (fun z => (↑(‖phi k z‖ ^ 2) : ℂ)) z := by
    unfold entry outerIntegrand
    by_cases hz : z ∈ {w : ℂ | T < ‖w‖}
    · have h : z ≠ 0 := norm_ne_zero_iff.mp (hT.trans hz).ne'
      rw [indicator_of_mem hz, indicator_of_mem hz, lower_phi _ _ h, mul_assoc,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul, zero_mul, mul_zero]
  simp_rw [he]
  rw [integral_const_mul, integral_indicator (measurable_exterior T), integral_complex_ofReal,
    orbitalOuterMass_eq_Q _ hT.le, Complex.ofReal_mul]

private theorem integrable_entry {f : ℂ → ℂ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ z, ‖f z‖ ≤ C) (j k : ℕ) : Integrable (entry f j k) := by
  have hm (i : ℕ) : Measurable (phi i) := by unfold phi; fun_prop
  refine ((integrable_phi_mul_conj j k).norm.const_mul C).mono
    (((hf.mul (hm _)).mul (Complex.continuous_conj.measurable.comp (hm _))).aestronglyMeasurable) ?_
  filter_upwards [] with z
  have hC := (norm_nonneg (f z)).trans (hb z)
  simp only [entry, norm_mul, Complex.norm_conj, Real.norm_eq_abs, abs_norm,
    abs_of_nonneg hC]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb z) (by positivity)

/-! ### Finite factorial moments and projection variance -/

private theorem kernel_conj (s N : ℕ) (z w : ℂ) :
    conj (Korbit s N z w) = Korbit s N w z := by
  simp only [Korbit, map_sum, map_mul, Complex.star_def, Complex.conj_conj]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem kernel_diag (s N : ℕ) (z : ℂ) :
    Korbit s N z z = (↑(∑ j : Fin N, ‖phi (s + j.val) z‖ ^ 2) : ℂ) := by
  simp only [Korbit, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

private def oneDensity (s N : ℕ) (z : ℂ) : ℝ :=
  ∑ j : Fin N, ‖phi (s + j.val) z‖ ^ 2

private theorem orbitDensity_one (s N : ℕ) (p : Fin 1 → ℂ) :
    orbitDensity s N 1 p = ENNReal.ofReal (oneDensity s N (p 0)) := by
  rw [orbitDensity, Matrix.det_fin_one, Matrix.of_apply, kernel_diag, Complex.ofReal_re]
  rfl

private theorem oneDensity_le (s N : ℕ) (z : ℂ) : oneDensity s N z ≤ Real.pi⁻¹ := by
  have h := Korbit_diag_le s N z
  rwa [kernel_diag, Complex.ofReal_re] at h

private theorem orbitDensity_two (s N : ℕ) (q : Fin 2 → ℂ) :
    (orbitDensity s N 2 q).toReal =
      oneDensity s N (q 0) * oneDensity s N (q 1) - ‖Korbit s N (q 0) (q 1)‖ ^ 2 := by
  have hp := (Korbit_posSemidef s N q).det_nonneg
  have hp' : 0 ≤ (Matrix.of fun i j => Korbit s N (q i) (q j)).det.re := hp.1
  rw [orbitDensity, ENNReal.toReal_ofReal hp', Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  rw [← kernel_conj s N (q 0) (q 1), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    kernel_diag, kernel_diag, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
  rfl

private theorem ordered_mark_measure (s N k : ℕ) :
    (∑ e : Fin k ↪ Fin N, (shiftedFiniteLaw s N).map (fun x => x ∘ e)) =
      (volume : Measure (Fin k → ℂ)).withDensity (orbitDensity s N k) := by
  classical
  ext A hA
  rw [Measure.finsetSum_apply, withDensity_apply _ hA]
  have h := lintegral_orderedSum_orbit s N k (measurable_one.indicator hA : Measurable
    (A.indicator (fun _ : Fin k → ℂ => (1 : ℝ≥0∞))))
  rw [← lintegral_indicator hA]
  calc
    _ = ∫⁻ x, orderedSum (fun q => A.indicator 1 q.1) x ∂shiftedFiniteLaw s N := by
      unfold orderedSum
      rw [lintegral_finsetSum]
      · apply Finset.sum_congr rfl
        intro e _
        rw [Measure.map_apply (measurable_comp_emb e) hA, ← lintegral_indicator_one
          ((measurable_comp_emb e) hA)]
        apply lintegral_congr
        intro x
        by_cases hx : x ∘ e ∈ A <;> simp [hx]
      · intro e _
        exact (((measurable_const : Measurable (fun _ : Fin k → ℂ => (1 : ℝ≥0∞))).indicator hA).comp
          (measurable_comp_emb e))
    _ = _ := h.trans (lintegral_congr fun p => by by_cases hp : p ∈ A <;> simp [hp])

private theorem ordered_integrable_and_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (s N k : ℕ) {g : (Fin k → ℂ) → E} (hg : Measurable g)
    (hi : Integrable (fun p => (orbitDensity s N k p).toReal • g p)) :
    Integrable (fun x => ∑ e : Fin k ↪ Fin N, g (x ∘ e)) (shiftedFiniteLaw s N) ∧
    (∫ x, ∑ e : Fin k ↪ Fin N, g (x ∘ e) ∂shiftedFiniteLaw s N) =
      ∫ p, (orbitDensity s N k p).toReal • g p := by
  classical
  have hlt : ∀ᵐ p ∂(volume : Measure (Fin k → ℂ)), orbitDensity s N k p < ⊤ :=
    Eventually.of_forall fun p => (orbitDensity_le s N k p).trans_lt (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hi' := (integrable_withDensity_iff_integrable_smul' (measurable_orbitDensity s N k) hlt).2 hi
  rw [← ordered_mark_measure] at hi'
  have hmap := integrable_finsetSum_measure.1 hi'
  have hleg (e : Fin k ↪ Fin N) : Integrable (fun x => g (x ∘ e)) (shiftedFiniteLaw s N) :=
    (integrable_map_measure hg.aestronglyMeasurable (measurable_comp_emb e).aemeasurable).1
      (hmap e (mem_univ e))
  refine ⟨integrable_finsetSum _ fun e _ => hleg e, ?_⟩
  rw [← integral_withDensity_eq_integral_toReal_smul (measurable_orbitDensity s N k) hlt,
    ← ordered_mark_measure, integral_finsetSum_measure hmap, integral_finsetSum _ (fun e _ => hleg e)]
  exact Finset.sum_congr rfl (fun e _ => (integral_map (measurable_comp_emb e).aemeasurable
    hg.aestronglyMeasurable).symm)

private def embOne (N : ℕ) : (Fin 1 ↪ Fin N) ≃ Fin N where
  toFun e := e 0
  invFun i := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  left_inv e := by ext j; fin_cases j; rfl
  right_inv _ := rfl

private theorem first_moment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (s N : ℕ) {f : ℂ → E} (hf : Measurable f)
    (hi : Integrable (fun z => oneDensity s N z • f z)) :
    Integrable (fun x => ∑ j : Fin N, f (x j)) (shiftedFiniteLaw s N) ∧
    (∫ x, ∑ j : Fin N, f (x j) ∂shiftedFiniteLaw s N) =
      ∫ z, oneDensity s N z • f z := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℂ
  have hv : MeasurePreserving e (volume : Measure (Fin 1 → ℂ)) volume :=
    volume_preserving_funUnique (Fin 1) ℂ
  have hfun (p : Fin 1 → ℂ) : (orbitDensity s N 1 p).toReal • f (p 0) =
      oneDensity s N (e p) • f (e p) := by
    rw [orbitDensity_one, ENNReal.toReal_ofReal (show 0 ≤ oneDensity s N (p 0) from sum_nonneg fun _ _ => sq_nonneg _)]
    rfl
  have hm : Measurable (fun p : Fin 1 → ℂ => f (p 0)) := hf.comp (measurable_pi_apply 0)
  have h := ordered_integrable_and_eq s N 1 hm (by
    simp_rw [hfun]
    exact hv.integrable_comp_of_integrable hi)
  simp_rw [hfun] at h
  rw [hv.integral_comp' (fun z => oneDensity s N z • f z)] at h
  have he (x : Fin N → ℂ) : (∑ j : Fin 1 ↪ Fin N, f ((x ∘ j) 0)) = ∑ j : Fin N, f (x j) :=
    (embOne N).sum_comp (fun j => f (x j))
  simpa only [he] using h

open private pairTest pointwise_moment integral_re_conj_product from Ginibre.Dyn.Force
open private occSum_ofTuple from Ginibre.Limit.JointWeight

private theorem statistic_ofTuple (f : ℂ → ℂ) {N : ℕ} (x : Fin N → ℂ) :
    Ginibre.Dyn.Force.statistic f (ofTuple x) = ∑ i : Fin N, f (x i) := by
  unfold Ginibre.Dyn.Force.statistic
  rw [ofTuple_toMeasure, Ginibre.Finite.conf, integral_finsetSum_measure]
  · simp [integral_dirac]
  · exact fun _ _ => integrable_dirac (by simp)

private theorem normSq_additive {N : ℕ} (x : Fin N → ℂ) (f : ℂ → ℂ) :
    ‖∑ i : Fin N, f (x i)‖ ^ 2 =
      (∑ i : Fin N, ‖f (x i)‖ ^ 2) + ∑ e : Fin 2 ↪ Fin N, pairTest f (x ∘ e) := by
  have hi : Integrable f (ofTuple x).toMeasure := by
    rw [ofTuple_toMeasure, Ginibre.Finite.conf, integrable_finsetSum_measure]
    exact fun _ _ => integrable_dirac (by simp)
  have h := pointwise_moment hi
  rw [statistic_ofTuple f x, ofTuple_toMeasure, Ginibre.Finite.conf, lintegral_finsetSum_measure,
    occSum_ofTuple x (fun p : Fin 2 → ℂ => ENNReal.ofReal (pairTest f p)),
    occSum_ofTuple x (fun p : Fin 2 → ℂ => ENNReal.ofReal (-pairTest f p))] at h
  simp only [lintegral_dirac, orderedSum] at h
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)] at h
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at h
  rw [h, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_or_gt 0 (pairTest f (x ∘ i)) with h' | h'
  · rw [ENNReal.toReal_ofReal h', ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h'),
      ENNReal.toReal_zero, sub_zero]
  · rw [ENNReal.toReal_ofReal (neg_nonneg.mpr h'.le), ENNReal.ofReal_eq_zero.mpr h'.le,
      ENNReal.toReal_zero, zero_sub, neg_neg]

private def crossPair (v : ℂ → ℂ) (q : Fin 2 → ℂ) : ℝ := (v (q 0) * conj (v (q 1))).re

private theorem integrable_crossPair {v : ℂ → ℂ} (hv : Integrable v) :
    Integrable (crossPair v) := by
  have hc : Integrable (fun z => conj (v z)) :=
    hv.mono (Complex.conjLIE.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (by filter_upwards [] with z; simp)
  have hi := (hv.mul_prod hc).re
  have ht := (volume_preserving_finTwoArrow ℂ).integrable_comp_of_integrable hi
  exact ht

private theorem integral_crossPair {v : ℂ → ℂ} (hv : Integrable v) :
    (∫ q : Fin 2 → ℂ, crossPair v q) = ‖∫ z, v z‖ ^ 2 := by
  rw [← (volume_preserving_finTwoArrow ℂ).symm.integral_comp'
    (crossPair v)]
  exact integral_re_conj_product hv

private theorem cross_expansion (s N : ℕ) (f : ℂ → ℂ) (q : Fin 2 → ℂ) :
    pairTest f q * ‖Korbit s N (q 0) (q 1)‖ ^ 2 =
      ∑ j : Fin N, ∑ k : Fin N, crossPair (entry f (s + j.val) (s + k.val)) q := by
  have H (z : ℂ) (r : ℝ) : (z * (r : ℂ)).re = z.re * r := by simp [Complex.mul_re]
  unfold pairTest
  rw [← H, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [Korbit, Complex.star_def, map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  unfold crossPair entry
  simp only [map_mul, Complex.conj_conj]
  congr 1
  ring

private theorem one_mul_entry (s N : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    oneDensity s N z • f z = ∑ j : Fin N, entry f (s + j.val) (s + j.val) z := by
  simp only [entry, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, oneDensity,
    Finset.sum_smul, Complex.real_smul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

private theorem projection_pair (s N : ℕ) {f : ℂ → ℂ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ z, ‖f z‖ ≤ C) :
    Integrable (fun q => pairTest f q * (orbitDensity s N 2 q).toReal) ∧
    (∫ q, pairTest f q * (orbitDensity s N 2 q).toReal) =
      ‖∫ z, oneDensity s N z • f z‖ ^ 2 -
        ∑ j : Fin N, ∑ k : Fin N, ‖∫ z, entry f (s + j.val) (s + k.val) z‖ ^ 2 := by
  let v := fun z => oneDensity s N z • f z
  have hv : Integrable v := by
    simp only [v, one_mul_entry]
    exact integrable_finsetSum _ fun j _ => integrable_entry hf hb _ _
  have he (q : Fin 2 → ℂ) : pairTest f q * (orbitDensity s N 2 q).toReal =
      crossPair v q - ∑ j : Fin N, ∑ k : Fin N,
        crossPair (entry f (s + j.val) (s + k.val)) q := by
    rw [orbitDensity_two, mul_sub, cross_expansion]
    congr 1
    simp [v, pairTest, crossPair, Complex.real_smul, map_mul, Complex.mul_re, Complex.mul_im]
    ring
  have h : ∀ j k : Fin N, Integrable (crossPair (entry f (s + j.val) (s + k.val))) :=
    fun j k => integrable_crossPair (integrable_entry hf hb _ _)
  have hsum : Integrable (fun q => ∑ j : Fin N, ∑ k : Fin N,
      crossPair (entry f (s + j.val) (s + k.val)) q) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => h j k
  simp_rw [he]
  refine ⟨(integrable_crossPair hv).sub hsum, ?_⟩
  rw [integral_sub (integrable_crossPair hv) hsum, integral_crossPair hv, integral_finsetSum _
    (fun j _ => integrable_finsetSum _ fun k _ => h j k)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun k _ => h j k)]
  exact Finset.sum_congr rfl fun k _ => integral_crossPair (integrable_entry hf hb _ _)

private theorem integrable_diag_entry {f : ℂ → ℂ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ z, ‖f z‖ ≤ C) (j : ℕ) :
    Integrable (fun z => ‖f z * phi j z‖ ^ 2) := by
  have hm : Measurable (phi j) := by unfold phi; fun_prop
  have hi := ((integrable_phi_mul_conj j j).norm.const_mul (C ^ 2))
  refine hi.mono ((hf.mul hm).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [] with z
  simp only [norm_mul, mul_pow, Complex.norm_conj, Real.norm_eq_abs, abs_norm,
    abs_of_nonneg (sq_nonneg C), abs_of_nonneg (sq_nonneg (‖phi j z‖)),
    abs_of_nonneg (sq_nonneg (‖f z‖))]
  simpa only [pow_two] using
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb z) 2)
      (sq_nonneg ‖phi j z‖))

private theorem projection_moments (s N : ℕ) {f : ℂ → ℂ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ z, ‖f z‖ ≤ C) :
    (∫ x, ∑ j : Fin N, f (x j) ∂shiftedFiniteLaw s N) =
        ∑ j : Fin N, ∫ z, entry f (s + j.val) (s + j.val) z ∧
    Integrable (fun x => ‖∑ j : Fin N, f (x j)‖ ^ 2) (shiftedFiniteLaw s N) ∧
    (∫ x, ‖∑ j : Fin N, f (x j)‖ ^ 2 ∂shiftedFiniteLaw s N) -
        ‖∫ x, ∑ j : Fin N, f (x j) ∂shiftedFiniteLaw s N‖ ^ 2 =
      (∑ j : Fin N, ∫ z, ‖f z * phi (s + j.val) z‖ ^ 2) -
        ∑ j : Fin N, ∑ k : Fin N, ‖∫ z, entry f (s + j.val) (s + k.val) z‖ ^ 2 := by
  have hF : Integrable (fun z => oneDensity s N z • f z) := by
    simp only [one_mul_entry]
    exact integrable_finsetSum _ fun j _ => integrable_entry hf hb _ _
  have hfirst := first_moment s N hf hF
  have hd (z : ℂ) : oneDensity s N z • ‖f z‖ ^ 2 =
      ∑ j : Fin N, ‖f z * phi (s + j.val) z‖ ^ 2 := by
    simp only [oneDensity, smul_eq_mul, sum_mul, norm_mul, mul_pow]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hD : Integrable (fun z => oneDensity s N z • ‖f z‖ ^ 2) := by
    simp only [hd]
    exact integrable_finsetSum _ fun j _ => integrable_diag_entry hf hb _
  have hdiag := first_moment s N (hf.norm.pow_const 2) hD
  have hpair := projection_pair s N hf hb
  have hm : Measurable (pairTest f) := by
    unfold pairTest
    fun_prop
  have htwo := ordered_integrable_and_eq s N 2 hm (by
    simpa only [smul_eq_mul, mul_comm] using hpair.1)
  refine ⟨?_, ?_, ?_⟩
  · rw [hfirst.2]
    simp_rw [one_mul_entry]
    exact integral_finsetSum _ fun j _ => integrable_entry hf hb _ _
  · simp_rw [normSq_additive]
    exact hdiag.1.add htwo.1
  · calc
      _ = (∫ x, ∑ j : Fin N, ‖f (x j)‖ ^ 2 ∂shiftedFiniteLaw s N) +
          (∫ x, ∑ e : Fin 2 ↪ Fin N, pairTest f (x ∘ e) ∂shiftedFiniteLaw s N) -
            ‖∫ z, oneDensity s N z • f z‖ ^ 2 := by
              rw [hfirst.2]
              simp_rw [normSq_additive, integral_add hdiag.1 htwo.1]
      _ = _ := by
        rw [hdiag.2, htwo.2]
        simp only [smul_eq_mul] at *
        rw [show (fun q => (orbitDensity s N 2 q).toReal * pairTest f q) =
          fun q => pairTest f q * (orbitDensity s N 2 q).toReal from funext fun _ => mul_comm _ _,
          hpair.2]
        have hd' (z : ℂ) : oneDensity s N z * ‖f z‖ ^ 2 =
            ∑ j : Fin N, ‖f z * phi (s + j.val) z‖ ^ 2 := hd z
        simp_rw [hd']
        rw [integral_finsetSum _ (fun j _ => integrable_diag_entry hf hb _)]
        ring

/-! ### Exact second moment -/

private def correction (s : ℕ) (T : ℝ) (a j : ℕ) : ℝ :=
  if a ≤ j ∧ s ≤ j - a then
    ((j - a).factorial : ℝ) / j.factorial * Q T (j - a) ^ 2
  else 0

private theorem sum_sq_entry (s N : ℕ) {T : ℝ} (hT : 0 < T) (a : ℕ) (i : Fin N) :
    (∑ l : Fin N, ‖∫ z, entry (outerIntegrand T a) (s + i.val) (s + l.val) z‖ ^ 2) =
      correction s T a (s + i.val) := by
  classical
  unfold correction
  split_ifs with h
  · let k : Fin N := ⟨s + i.val - a - s, by omega⟩
    have hk : s + k.val = s + i.val - a := by dsimp [k]; omega
    have hka : s + k.val + a = s + i.val := by omega
    rw [Finset.sum_eq_single_of_mem k (mem_univ k)]
    · rw [← hka, integral_entry_outer_lower hT, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, mul_pow, scalar_sq, hka, hk]
    · intro l _ hl
      have hne : s + i.val ≠ s + l.val + a := by
        intro he
        apply hl
        apply Fin.ext
        change l.val = s + i.val - a - s
        omega
      rw [integral_entry_outer_off T hne]
      simp
  · apply Finset.sum_eq_zero
    intro l _
    have hl : s + i.val ≠ s + l.val + a := by omega
    rw [integral_entry_outer_off T hl]
    simp

/-- The exterior pole sum has a finite second moment, given by (O4.1).
The test has zero complex mean for every positive integer pole power. -/
theorem outerPole_secondMoment_eq (s N : ℕ) {T : ℝ} (hT : 0 < T) {a : ℕ} (ha : 0 < a) :
    (∫ x, outerPole T a x ∂shiftedFiniteLaw s N) = 0 ∧
    Integrable (fun x => ‖outerPole T a x‖ ^ 2) (shiftedFiniteLaw s N) ∧
    (∫ x, ‖outerPole T a x‖ ^ 2 ∂shiftedFiniteLaw s N) =
      (∑ i : Fin N, d T (s + i.val) a) -
      ∑ i : Fin N, (if a ≤ s + i.val ∧ s ≤ s + i.val - a then
        ((s + i.val - a).factorial : ℝ) / (s + i.val).factorial * Q T (s + i.val - a) ^ 2
        else 0) := by
  have h := projection_moments s N (measurable_outerIntegrand T a) (norm_outerIntegrand_le hT a)
  have hm : (∫ x, outerPole T a x ∂shiftedFiniteLaw s N) = 0 := by
    unfold outerPole
    rw [h.1]
    exact Finset.sum_eq_zero fun j _ => integral_entry_outer_off T (by omega)
  refine ⟨hm, h.2.1, ?_⟩
  have he := h.2.2
  change (∫ x, ‖outerPole T a x‖ ^ 2 ∂shiftedFiniteLaw s N) -
    ‖∫ x, outerPole T a x ∂shiftedFiniteLaw s N‖ ^ 2 = _ at he
  simpa only [hm, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    outer_diag_eq_d hT, sum_sq_entry s N hT, correction] using he

private theorem d_succ_one (T : ℝ) (j : ℕ) : d T (j + 1) 1 = Q T j / (j + 1 : ℝ) := by
  unfold d Q
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, zpow_natCast]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_mul_eq_div_div]
  simp only [div_eq_mul_inv]; ring

/-- For the reciprocal, only the bottom orbital escapes the subtraction. -/
theorem outerPole_secondMoment_one_succ (s N : ℕ) {T : ℝ} (hT : 0 < T) :
    (∫ x, ‖outerPole T 1 x‖ ^ 2 ∂shiftedFiniteLaw s (N + 1)) =
      d T s 1 + ∑ i : Fin N, (1 - Q T (s + i.val)) * Q T (s + i.val) / (s + i.val + 1 : ℝ) := by
  have h := (outerPole_secondMoment_eq s (N + 1) hT (a := 1) (by decide)).2.2
  change _ = (∑ i : Fin (N + 1), d T (s + i.val) 1) - ∑ i : Fin (N + 1),
    correction s T 1 (s + i.val) at h
  rw [h, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hc : correction s T 1 (s + (0 : Fin (N + 1)).val) = 0 := by
    unfold correction
    simp only [Fin.val_zero, add_zero]
    split_ifs with hs
    · omega
    · rfl
  rw [hc, zero_add, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.val_succ, ← add_assoc, d_succ_one]
  have hi : 1 ≤ s + i.val + 1 ∧ s ≤ s + i.val + 1 - 1 := by omega
  rw [correction, ite_eq_left hi, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have h (n : ℕ) : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [show (↑(s + i.val + 1) : ℝ) = (s + i.val + 1 : ℝ) by push_cast; rfl]
  push_cast
  field_simp [h _]

/-! ### Uniform Poisson estimate -/

open ProbabilityTheory

private def mass (m : ℝ) (j : ℕ) : ℝ := Real.exp (-m) * m ^ j / j.factorial

private theorem mass_shift (m : ℝ) (j : ℕ) : mass m (j + 1) * (j + 1 : ℝ) = m * mass m j := by
  simp only [mass, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hj : (j + 1 : ℝ) ≠ 0 := by positivity
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private def cdf (m : ℝ) (j : ℕ) : ℝ := ∑ k ∈ Finset.range (j + 1), mass m k

private theorem deriv_mass_succ (j : ℕ) (u : ℝ) :
    HasDerivAt (fun m => mass m (j + 1)) (mass u j - mass u (j + 1)) u := by
  have h := (((hasDerivAt_id u).neg.exp).mul (hasDerivAt_pow (j + 1) u)).div_const
    ((j + 1).factorial : ℝ)
  convert h using 1
  · rfl
  · change mass u j - mass u (j + 1) =
      (Real.exp (-u) * (-1) * u ^ (j + 1) +
        Real.exp (-u) * ((j + 1 : ℕ) * u ^ (j + 1 - 1))) / (j + 1).factorial
    simp only [mass, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      Nat.factorial_succ, Nat.cast_mul]
    have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
    have hpos : (j + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    ring

private theorem deriv_cdf (j : ℕ) (u : ℝ) :
    HasDerivAt (fun m => cdf m j) (-mass u j) u := by
  induction j with
  | zero => simpa [cdf, mass] using (hasDerivAt_id u).neg.exp
  | succ j ih =>
    have he : (fun m => cdf m (j + 1)) = fun m => cdf m j + mass m (j + 1) := by
      funext m
      exact Finset.sum_range_succ _ _
    rw [he]
    convert ih.add (deriv_mass_succ j u) using 1
    ring

private theorem tendsto_cdf (j : ℕ) : Tendsto (fun u => cdf u j) atTop (𝓝 0) := by
  have hn (k : ℕ) : Tendsto (fun u => mass u k) atTop (𝓝 0) := by
    simpa [mass, mul_comm] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).div_const
      (k.factorial : ℝ)
  simpa only [cdf, sum_const_zero] using
    tendsto_finsetSum (Finset.range (j + 1)) (fun k _ => hn k)

theorem Q_eq_poisson_cdf (T : ℝ) (j : ℕ) :
    Q T j = ∑ k ∈ Finset.range (j + 1), Real.exp (-(T ^ 2)) * (T ^ 2) ^ k / k.factorial := by
  have hD (u : ℝ) (_ : u ∈ Ici (T ^ 2)) :
      HasDerivAt (fun m => -cdf m j) (mass u j) u := by
    have h := (deriv_cdf j u).neg
    rw [neg_neg] at h
    exact h
  have hb (u : ℝ) (hu : u ∈ Ioi (T ^ 2)) : 0 ≤ mass u j := by
    have : 0 ≤ u := (sq_nonneg T).trans hu.le
    unfold mass
    positivity
  have him := integral_Ioi_of_hasDerivAt_of_nonneg' hD hb (by simpa using (tendsto_cdf j).neg)
  simpa only [Q, mass, integral_div, sub_neg_eq_add, zero_add, cdf] using him

private theorem poisson_cdf_real (m : ℝ≥0) (j : ℕ) :
    (poissonMeasure m).real (Set.Iic j) = cdf m j := by
  have h : Set.Iic j = (Finset.range (j + 1) : Set ℕ) := by ext k; simp
  rw [h, ← sum_measureReal_singleton]
  simp only [cdf, mass, poissonMeasure_real_singleton]

private theorem poisson_mean (m : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure m) ∧
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure m) = m := by
  have hm : HasSum (fun n : ℕ => mass m n * (n : ℝ)) (m : ℝ) := by
    have h := (hasSum_one_poissonMeasure m).mul_left (m : ℝ)
    simp only [mul_one] at h
    have hh : HasSum (fun n : ℕ => mass m (n + 1) * ((n + 1 : ℕ) : ℝ)) (m : ℝ) := by
      change HasSum (fun n => (m : ℝ) * mass m n) _ at h
      simpa only [Nat.cast_add, Nat.cast_one, mass_shift] using h
    simpa using (hasSum_nat_add_iff 1 (f := fun n => mass m n * (n : ℝ))).1 hh
  refine ⟨integrable_poissonMeasure_iff.2 ?_, ?_⟩
  · simpa only [mass, Real.norm_of_nonneg (Nat.cast_nonneg _)] using hm.summable
  · rw [integral_poissonMeasure]
    exact hm.tsum_eq

private theorem poisson_second (m : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure m) ∧
    (∫ n : ℕ, (n : ℝ) ^ 2 ∂poissonMeasure m) = (m : ℝ) ^ 2 + m := by
  have hmean : HasSum (fun n : ℕ => mass m n * (n : ℝ)) (m : ℝ) :=
    hasSum_integral_poissonMeasure (poisson_mean m).1 |> fun h => (poisson_mean m).2 ▸ h
  have hf : HasSum (fun n : ℕ => mass m n * (n : ℝ) * ((n : ℝ) - 1)) ((m : ℝ) * m) := by
    have hs : HasSum (fun n : ℕ => mass m (n + 1) * ((n + 1 : ℕ) : ℝ) *
        (((n + 1 : ℕ) : ℝ) - 1)) ((m : ℝ) * m) := by
      simpa only [Nat.cast_add, Nat.cast_one, mass_shift, add_sub_cancel_right, mul_assoc] using
        hmean.mul_left (m : ℝ)
    simpa using (hasSum_nat_add_iff 1 (f := fun n => mass m n * (n : ℝ) * ((n : ℝ) - 1))).1 hs
  have hs : HasSum (fun n : ℕ => mass m n * (n : ℝ) ^ 2) ((m : ℝ) ^ 2 + m) := by
    convert hf.add hmean using 1
    · funext n
      ring
    · ring
  refine ⟨integrable_poissonMeasure_iff.2 ?_, ?_⟩
  · simpa only [mass, Real.norm_of_nonneg (sq_nonneg _)] using hs.summable
  · rw [integral_poissonMeasure]
    exact hs.tsum_eq

private def posDiff (p : ℕ × ℕ) : ℝ := max ((p.1 : ℝ) - p.2) 0
private def reciprocal (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹

private theorem poisson_posDiff (m : ℝ≥0) :
    MemLp posDiff 2 ((poissonMeasure m).prod (poissonMeasure m)) ∧
    (∫ p, posDiff p ^ 2 ∂(poissonMeasure m).prod (poissonMeasure m)) = m := by
  let μ := poissonMeasure m
  let h₁ := poisson_mean m
  let h₂ := poisson_second m
  let f : ℕ → ℝ := Nat.cast
  have hf : Measurable f := .of_discrete
  have h1 : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have h2 : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
  have i1 : Integrable (fun p : ℕ × ℕ => (p.1 : ℝ) ^ 2) (μ.prod μ) :=
    h1.integrable_comp_of_integrable h₂.1
  have i2 : Integrable (fun p : ℕ × ℕ => (p.2 : ℝ) ^ 2) (μ.prod μ) :=
    h2.integrable_comp_of_integrable h₂.1
  have im := h₁.1.mul_prod h₁.1
  have he (p : ℕ × ℕ) : ((p.1 : ℝ) - p.2) ^ 2 =
      (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 - 2 * ((p.1 : ℝ) * p.2) := by ring
  have iD : Integrable (fun p : ℕ × ℕ => ((p.1 : ℝ) - p.2) ^ 2) (μ.prod μ) := by
    simp only [he]
    exact (i1.add i2).sub (im.const_mul 2)
  have iP : Integrable (fun p => posDiff p ^ 2) (μ.prod μ) := by
    refine iD.mono (Measurable.of_discrete.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_or_gt ((p.1 : ℝ) - p.2) 0 with h | h
    · simp [posDiff, max_eq_right h, sq_nonneg]
    · simp [posDiff, max_eq_left h.le]
  have iS : Integrable (fun p : ℕ × ℕ => posDiff p.swap ^ 2) (μ.prod μ) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp_of_integrable iP
  refine ⟨(memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 iP, ?_⟩
  have hsum : (∫ p : ℕ × ℕ, ((p.1 : ℝ) - p.2) ^ 2 ∂μ.prod μ) =
      2 * ∫ p, posDiff p ^ 2 ∂μ.prod μ := by
    have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integral_comp'
      (f := MeasurableEquiv.prodComm) (fun p => posDiff p ^ 2)
    have heq (p : ℕ × ℕ) : ((p.1 : ℝ) - p.2) ^ 2 =
        posDiff p ^ 2 + posDiff p.swap ^ 2 := by
      unfold posDiff
      by_cases h : (p.1 : ℝ) ≤ p.2
      · simp only [Prod.fst_swap, Prod.snd_swap, max_eq_right (sub_nonpos.mpr h),
          max_eq_left (sub_nonneg.mpr h)]
        ring
      · have hl : (p.2 : ℝ) ≤ p.1 := le_of_lt (lt_of_not_ge h)
        simp only [Prod.fst_swap, Prod.snd_swap, max_eq_right (sub_nonpos.mpr hl),
          max_eq_left (sub_nonneg.mpr hl)]
        ring
    have eqSwap : (∫ p : ℕ × ℕ, posDiff p.swap ^ 2 ∂μ.prod μ) =
        ∫ p, posDiff p ^ 2 ∂μ.prod μ := hswap
    simp_rw [heq]
    rw [integral_add iP iS, eqSwap]
    ring
  have hD : (∫ p : ℕ × ℕ, ((p.1 : ℝ) - p.2) ^ 2 ∂μ.prod μ) = 2 * (m : ℝ) := by
    simp_rw [he]
    have hmI : Integrable (fun p : ℕ × ℕ => (p.1 : ℝ) * p.2) (μ.prod μ) := im
    have hsub := integral_sub (i1.add i2) (hmI.const_mul 2)
    have hadd := integral_add i1 i2
    simp only [Pi.add_apply] at hsub hadd
    rw [hsub, hadd, integral_const_mul,
      show (∫ p : ℕ × ℕ, (p.1 : ℝ) * p.2 ∂μ.prod μ) = (∫ n, f n ∂μ) * ∫ n, f n ∂μ from
        integral_prod_mul f f]
    · have e1 : (∫ p : ℕ × ℕ, (p.1 : ℝ) ^ 2 ∂μ.prod μ) = ∫ n : ℕ, (n : ℝ) ^ 2 ∂μ := by
        calc
          _ = ∫ n : ℕ, (n : ℝ) ^ 2 ∂(μ.prod μ).map Prod.fst :=
            (integral_map h1.measurable.aemeasurable (hf.pow_const 2).aestronglyMeasurable).symm
          _ = _ := by rw [h1.map_eq]
      have e2 : (∫ p : ℕ × ℕ, (p.2 : ℝ) ^ 2 ∂μ.prod μ) = ∫ n : ℕ, (n : ℝ) ^ 2 ∂μ := by
        calc
          _ = ∫ n : ℕ, (n : ℝ) ^ 2 ∂(μ.prod μ).map Prod.snd :=
            (integral_map h2.measurable.aemeasurable (hf.pow_const 2).aestronglyMeasurable).symm
          _ = _ := by rw [h2.map_eq]
      change (∫ p : ℕ × ℕ, (p.1 : ℝ) ^ 2 ∂μ.prod μ) + (∫ p : ℕ × ℕ, (p.2 : ℝ) ^ 2 ∂μ.prod μ) -
        2 * ((∫ n, f n ∂μ) * ∫ n, f n ∂μ) = _
      have hf' : (∫ n, f n ∂μ) = (m : ℝ) := h₁.2
      rw [e1, e2, show (∫ n : ℕ, (n : ℝ) ^ 2 ∂μ) = (m : ℝ) ^ 2 + m from h₂.2, hf']
      ring
  change (∫ p, posDiff p ^ 2 ∂μ.prod μ) = _
  linarith

private theorem poisson_reciprocal (m : ℝ≥0) (hm : 0 < m) :
    MemLp reciprocal 2 (poissonMeasure m) ∧
    (∫ n, reciprocal n ^ 2 ∂poissonMeasure m) ≤ 2 / (m : ℝ) ^ 2 := by
  have hI : Integrable (fun n => reciprocal n ^ 2) (poissonMeasure m) := by
    apply Integrable.of_mem_Icc 0 1 Measurable.of_discrete.aemeasurable
    refine Eventually.of_forall fun n => ⟨sq_nonneg _, ?_⟩
    apply (pow_le_pow_left₀ (by unfold reciprocal; positivity) ?_ 2).trans_eq (one_pow _)
    unfold reciprocal
    apply inv_le_one_of_one_le₀
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
  refine ⟨(memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 hI, ?_⟩
  have hs : Summable (fun n => mass m n * reciprocal n ^ 2) := by
    simpa only [mass, Real.norm_of_nonneg (sq_nonneg _)] using integrable_poissonMeasure_iff.1 hI
  have hS : Summable (fun n => mass m n) := (hasSum_one_poissonMeasure m).summable
  have htail := (summable_nat_add_iff 2).2 hS
  calc
    (∫ n, reciprocal n ^ 2 ∂poissonMeasure m) = ∑' n, mass m n * reciprocal n ^ 2 := by
      rw [integral_poissonMeasure]
      rfl
    _ ≤ ∑' n, (2 / (m : ℝ) ^ 2) * mass m (n + 2) := by
      apply hs.tsum_le_tsum _ (htail.mul_left _)
      intro n
      have hm' : (0 : ℝ) < m := hm
      have hpos : (0 : ℝ) < n + 1 := by positivity
      have hpos' : (0 : ℝ) < n + 2 := by positivity
      have hn := mass_shift m n
      have hnn := mass_shift m (n + 1)
      push_cast at hnn
      rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at hnn
      have hform : mass m (n + 2) =
          (m : ℝ) ^ 2 * mass m n / ((n + 1 : ℝ) * (n + 2 : ℝ)) := by
        rw [eq_div_iff (mul_ne_zero hpos.ne' hpos'.ne')]
        calc
          _ = (mass m (n + 2) * (n + 2 : ℝ)) * (n + 1 : ℝ) := by ring
          _ = _ := by rw [hnn, mul_assoc, hn]; ring
      rw [hform]
      unfold reciprocal
      have hmass : 0 ≤ mass m n := by unfold mass; positivity
      field_simp [hm'.ne', hpos.ne', hpos'.ne']
      nlinarith [mul_nonneg hmass (show (0 : ℝ) ≤ n by positivity)]
    _ ≤ 2 / (m : ℝ) ^ 2 := by
      rw [tsum_mul_left]
      apply mul_le_of_le_one_right (by positivity)
      have hA := hS.sum_add_tsum_nat_add 2
      have hOne : (∑' i, mass m i) = 1 := (hasSum_one_poissonMeasure m).tsum_eq
      rw [hOne] at hA
      have hnon : 0 ≤ ∑ i ∈ Finset.range 2, mass m i := sum_nonneg fun _ _ => by unfold mass; positivity
      linarith

private def cross (j : ℕ) : ℕ × ℕ → ℝ :=
  (Set.Ioi j ×ˢ Set.Iic j).indicator (fun _ => reciprocal j)

private theorem integrable_cross (m : ℝ≥0) (j : ℕ) :
    Integrable (cross j) ((poissonMeasure m).prod (poissonMeasure m)) :=
  (integrable_const (reciprocal j)).indicator (measurableSet_Ioi.prod measurableSet_Iic)

private theorem integral_cross (T : ℝ) (j : ℕ) :
    let m : ℝ≥0 := ⟨T ^ 2, sq_nonneg _⟩
    (∫ p, cross j p ∂(poissonMeasure m).prod (poissonMeasure m)) =
      (1 - Q T j) * Q T j / (j + 1 : ℝ) := by
  let m : ℝ≥0 := ⟨T ^ 2, sq_nonneg _⟩
  let μ := poissonMeasure m
  change (∫ p, cross j p ∂μ.prod μ) = _
  have hF : μ.real (Set.Iic j) = Q T j := by
    have hm : (m : ℝ) = T ^ 2 := rfl
    rw [Q_eq_poisson_cdf]
    simpa only [cdf, mass, hm] using poisson_cdf_real m j
  have hG : μ.real (Set.Ioi j) = 1 - Q T j := by
    rw [← hF, measureReal_def, measureReal_def, ← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
      ENNReal.toReal_sub_of_le (prob_le_one) (by simp)]
    simp
  rw [cross, integral_indicator_const _ (measurableSet_Ioi.prod measurableSet_Iic), smul_eq_mul]
  have hprod : (μ.prod μ).real (Set.Ioi j ×ˢ Set.Iic j) =
      μ.real (Set.Ioi j) * μ.real (Set.Iic j) := by
    simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  rw [hprod, hG, hF, reciprocal, div_eq_mul_inv]

private theorem sum_cross_le (A : Finset ℕ) (p : ℕ × ℕ) :
    (∑ j ∈ A, cross j p) ≤ posDiff p * reciprocal p.2 := by
  classical
  let J := A.filter (fun j => p.2 ≤ j ∧ j < p.1)
  have he (j : ℕ) : cross j p = if p.2 ≤ j ∧ j < p.1 then reciprocal j else 0 := by
    simp [cross, indicator, and_comm]
  simp_rw [he]
  rw [← Finset.sum_filter]
  have hcard : J.card ≤ p.1 - p.2 := by
    calc
      _ ≤ (Finset.Ico p.2 p.1).card := by
        exact Finset.card_le_card (fun j hj => Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2)
      _ = _ := Nat.card_Ico _ _
  have hpos : 0 ≤ reciprocal p.2 := by unfold reciprocal; positivity
  calc
    _ ≤ ∑ _j ∈ J, reciprocal p.2 := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2.1
      unfold reciprocal
      apply inv_anti₀ (by positivity)
      exact_mod_cast Nat.add_le_add_right hj' 1
    _ = (J.card : ℝ) * reciprocal p.2 := by simp
    _ ≤ ((p.1 - p.2 : ℕ) : ℝ) * reciprocal p.2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hpos
    _ = _ := by
      congr 1
      unfold posDiff
      by_cases h : p.2 ≤ p.1
      · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
      · rw [Nat.sub_eq_zero_of_le (le_of_lt (lt_of_not_ge h)), Nat.cast_zero,
          max_eq_right (sub_nonpos.mpr (by exact_mod_cast (le_of_lt (lt_of_not_ge h)) : (p.1 : ℝ) ≤ p.2))]

/-- Uniform over all finite subsets of orbital indices, by the independent Poisson-pair estimate. -/
theorem poisson_tail_sum_le (A : Finset ℕ) {T : ℝ} (hT : 0 < T) :
    (∑ j ∈ A, (1 - Q T j) * Q T j / (j + 1 : ℝ)) ≤ Real.sqrt 2 / T := by
  let m : ℝ≥0 := ⟨T ^ 2, sq_nonneg _⟩
  let μ := poissonMeasure m
  have hm : 0 < m := by change (0 : ℝ) < T ^ 2; positivity
  have ht := poisson_posDiff m
  have hr := poisson_reciprocal m hm
  have hmp : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
  let v : ℕ × ℕ → ℝ := fun p => reciprocal p.2
  have hV : MemLp v 2 (μ.prod μ) := hr.1.comp_measurePreserving hmp
  have hi : Integrable (fun p => posDiff p * v p) (μ.prod μ) := ht.1.integrable_mul hV
  have hC : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hCauchy := integral_mul_le_Lp_mul_Lq_of_nonneg (f := posDiff) (g := v) hC
    (Eventually.of_forall fun p => le_max_right ((p.1 : ℝ) - p.2) 0)
    (Eventually.of_forall (fun p => by dsimp [v, reciprocal]; positivity) : 0 ≤ᵐ[μ.prod μ] v)
    (show MemLp posDiff (ENNReal.ofReal 2) (μ.prod μ) by simpa using ht.1) (by simpa using hV)
  have hr' : (∫ p, v p ^ 2 ∂μ.prod μ) = ∫ n, reciprocal n ^ 2 ∂μ := by
    calc
      _ = ∫ n, reciprocal n ^ 2 ∂(μ.prod μ).map Prod.snd :=
        (integral_map hmp.measurable.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable).symm
      _ = _ := by rw [hmp.map_eq]
  have hDiff : (∫ p, posDiff p ^ 2 ∂μ.prod μ) = (m : ℝ) := ht.2
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hCauchy
  simp only [Real.rpow_two, hDiff, hr'] at hCauchy
  calc
    _ = ∫ p, ∑ j ∈ A, cross j p ∂μ.prod μ := by
      rw [integral_finsetSum _ (fun j _ => integrable_cross m j)]
      exact Finset.sum_congr rfl fun j _ => (integral_cross T j).symm
    _ ≤ ∫ p, posDiff p * v p ∂μ.prod μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun p => sum_nonneg fun j _ => by
        unfold cross
        by_cases hp : p ∈ Set.Ioi j ×ˢ Set.Iic j
        · rw [indicator_of_mem hp]
          unfold reciprocal
          positivity
        · rw [indicator_of_notMem hp]) hi
        (Eventually.of_forall (sum_cross_le A))
    _ ≤ Real.sqrt (m : ℝ) * Real.sqrt (∫ n, reciprocal n ^ 2 ∂μ) := hCauchy
    _ ≤ Real.sqrt (m : ℝ) * Real.sqrt (2 / (m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr.2) (Real.sqrt_nonneg _)
    _ = _ := by
      change Real.sqrt (T ^ 2) * Real.sqrt (2 / (T ^ 2) ^ 2) = _
      rw [Real.sqrt_div (by norm_num), Real.sqrt_sq (sq_nonneg T), Real.sqrt_sq hT.le]
      field_simp [hT.ne']

/-! ### Exterior moment bounds -/

private theorem d_zero_one_le {T : ℝ} (hT : 0 < T) :
    d T 0 1 ≤ Real.exp (-(T ^ 2)) / T ^ 2 := by
  have he : (∫ u in Ioi (T ^ 2), Real.exp (-u)) = Real.exp (-(T ^ 2)) := by
    have h := Q_eq_poisson_cdf T 0
    simpa [Q] using h
  have hI : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi (T ^ 2)) := by
    apply integrableOn_Ioi_deriv_of_nonneg' (g := fun u : ℝ => -Real.exp (-u)) (l := 0)
    · intro u _
      have h := ((hasDerivAt_id u).neg.exp).neg
      change HasDerivAt (fun u : ℝ => -Real.exp (-u)) (-(Real.exp (-u) * -1)) u at h
      simpa only [neg_neg, mul_neg_one] using h
    · intro u _
      exact (Real.exp_pos _).le
    · simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  have hd : d T 0 1 = ∫ u in Ioi (T ^ 2), Real.exp (-u) * u⁻¹ := by simp [d]
  rw [hd]
  calc
    _ ≤ ∫ u in Ioi (T ^ 2), (T ^ 2)⁻¹ * Real.exp (-u) := by
      refine integral_mono_of_nonneg ?_ (hI.const_mul _) ?_
      · filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (T ^ 2)))] with u hu
        exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr ((sq_nonneg T).trans hu.le))
      · filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (T ^ 2)))] with u hu
        change Real.exp (-u) * u⁻¹ ≤ (T ^ 2)⁻¹ * Real.exp (-u)
        rw [mul_comm ((T ^ 2)⁻¹)]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hT) hu.le) (Real.exp_pos _).le
    _ = _ := by rw [integral_const_mul, he, div_eq_mul_inv, mul_comm]

private theorem d_one_one_eq (T : ℝ) : d T 1 1 = Real.exp (-(T ^ 2)) := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, d_succ_one, Q_eq_poisson_cdf]
  simp

private theorem finite_index_poisson_bound (s N : ℕ) {T : ℝ} (hT : 0 < T) :
    (∑ i : Fin N, (1 - Q T (s + i.val)) * Q T (s + i.val) / (s + i.val + 1 : ℝ)) ≤
      Real.sqrt 2 / T := by
  let e : ℕ ↪ ℕ := ⟨fun i => s + i, fun _ _ h => Nat.add_left_cancel h⟩
  have h := poisson_tail_sum_le ((Finset.range N).map e) hT
  rw [Finset.sum_map] at h
  have h' : (∑ i : Fin N, (1 - Q T (s + i.val)) * Q T (s + i.val) / ((↑(s + i.val) : ℝ) + 1)) ≤
      Real.sqrt 2 / T := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      (1 - Q T (s + j)) * Q T (s + j) / ((↑(s + j) : ℝ) + 1))]
    exact h
  simpa only [Nat.cast_add] using h'

/-- The sharper bound for the finite Palm law. -/
theorem outerPole_secondMoment_one_palm_le (N : ℕ) {T : ℝ} (hT : 0 < T) :
    (∫ x, ‖outerPole T 1 x‖ ^ 2 ∂shiftedFiniteLaw 1 N) ≤
      Real.exp (-(T ^ 2)) + Real.sqrt 2 / T := by
  cases N with
  | zero =>
    simp only [outerPole, Finset.univ_eq_empty, Finset.sum_empty, norm_zero, zero_pow (by decide : 2 ≠ 0), integral_zero]
    positivity
  | succ N =>
    rw [outerPole_secondMoment_one_succ 1 N hT, d_one_one_eq]
    exact add_le_add_right (finite_index_poisson_bound 1 N hT) _

/-- The sharper bound for the unshifted finite law. -/
theorem outerPole_secondMoment_one_zero_le (N : ℕ) {T : ℝ} (hT : 0 < T) :
    (∫ x, ‖outerPole T 1 x‖ ^ 2 ∂shiftedFiniteLaw 0 N) ≤
      Real.exp (-(T ^ 2)) / T ^ 2 + Real.sqrt 2 / T := by
  cases N with
  | zero =>
    simp only [outerPole, Finset.univ_eq_empty, Finset.sum_empty, norm_zero, zero_pow (by decide : 2 ≠ 0), integral_zero]
    positivity
  | succ N =>
    rw [outerPole_secondMoment_one_succ 0 N hT]
    exact add_le_add (d_zero_one_le hT) (finite_index_poisson_bound 0 N hT)

private theorem outer_two_norm_sq (T : ℝ) (z : ℂ) :
    ‖outerIntegrand T 2 z‖ ^ 2 =
      {w : ℂ | T < ‖w‖}.indicator (fun w => (‖w‖ ^ 2)⁻¹ ^ 2) z := by
  by_cases hz : z ∈ {w : ℂ | T < ‖w‖}
  · rw [outerIntegrand, indicator_of_mem hz, indicator_of_mem hz, norm_pow, norm_inv, inv_pow]
  · simp [outerIntegrand, indicator_of_notMem hz]

private theorem integrable_outer_two_norm_sq {T : ℝ} (hT : 0 < T) :
    Integrable (fun z => ‖outerIntegrand T 2 z‖ ^ 2) := by
  simp_rw [outer_two_norm_sq]
  change Integrable (fun z : ℂ => (Ioi T).indicator (fun r : ℝ => (r ^ 2)⁻¹ ^ 2) ‖z‖)
  rw [integrable_fun_norm_addHaar volume, Complex.finrank_real_complex]
  have hI : IntegrableOn (fun r : ℝ => r ^ (-3 : ℝ)) (Ioi T) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT
  have h : Integrable ((Ioi T).indicator (fun r : ℝ => r ^ (-3 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).2 hI
  apply h.integrableOn.congr_fun _ measurableSet_Ioi
  intro r hr
  change (Ioi T).indicator (fun r : ℝ => r ^ (-3 : ℝ)) r =
    r ^ (2 - 1 : ℕ) • (Ioi T).indicator (fun r : ℝ => (r ^ 2)⁻¹ ^ 2) r
  by_cases ht : r ∈ Ioi T
  · have hne : r ≠ 0 := (hT.trans ht).ne'
    rw [indicator_of_mem ht, indicator_of_mem ht, show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]
    simp only [_root_.zpow_neg, Nat.reduceSub, pow_one, smul_eq_mul]
    field_simp [hne]
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]

private theorem integral_outer_two_norm_sq {T : ℝ} (hT : 0 < T) :
    (∫ z, ‖outerIntegrand T 2 z‖ ^ 2) = Real.pi * T⁻¹ ^ 2 := by
  simp_rw [outer_two_norm_sq]
  rw [integral_indicator (measurable_exterior T), radial_square_integral hT.le (fun u => u⁻¹ ^ 2)]
  congr 1
  have h := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) (sq_pos_of_pos hT)
  have hfun (u : ℝ) : u ^ (-2 : ℝ) = u⁻¹ ^ 2 := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
      _root_.zpow_neg, inv_pow]
    rfl
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one] at h
  simp_rw [hfun] at h
  simpa [inv_pow] using h

/-- For the second-order pole the one-point bound suffices for every shift. -/
theorem outerPole_secondMoment_two_le (s N : ℕ) {T : ℝ} (hT : 0 < T) :
    (∫ x, ‖outerPole T 2 x‖ ^ 2 ∂shiftedFiniteLaw s N) ≤ T⁻¹ ^ 2 := by
  let f := outerIntegrand T 2
  have he := (projection_moments s N (measurable_outerIntegrand T 2)
    (norm_outerIntegrand_le hT 2)).2.2
  change (∫ x, ‖outerPole T 2 x‖ ^ 2 ∂shiftedFiniteLaw s N) -
    ‖∫ x, outerPole T 2 x ∂shiftedFiniteLaw s N‖ ^ 2 =
      (∑ j : Fin N, ∫ z, ‖f z * phi (s + j.val) z‖ ^ 2) - _ at he
  rw [(outerPole_secondMoment_eq s N hT (a := 2) (by decide)).1, norm_zero,
    zero_pow (by decide : 2 ≠ 0), sub_zero] at he
  rw [he]
  apply (sub_le_self _ (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _)).trans
  have hd (z : ℂ) : (∑ j : Fin N, ‖f z * phi (s + j.val) z‖ ^ 2) =
      ‖f z‖ ^ 2 * oneDensity s N z := by
    simp only [oneDensity, Finset.mul_sum, norm_mul, mul_pow]
  rw [← integral_finsetSum _ (fun j _ => integrable_diag_entry (measurable_outerIntegrand T 2)
    (norm_outerIntegrand_le hT 2) _)]
  change (∫ z : ℂ, ∑ j : Fin N, ‖f z * phi (s + j.val) z‖ ^ 2) ≤ _
  simp_rw [hd]
  have hb : (∫ z, Real.pi⁻¹ * ‖f z‖ ^ 2) = T⁻¹ ^ 2 := by
    dsimp [f]
    rw [integral_const_mul, integral_outer_two_norm_sq hT, ← mul_assoc,
      inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
  rw [← hb]
  exact integral_mono_of_nonneg (Eventually.of_forall fun z => by
    unfold oneDensity
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
    ((integrable_outer_two_norm_sq hT).const_mul _)
    (Eventually.of_forall fun z => by
      change ‖f z‖ ^ 2 * oneDensity s N z ≤ Real.pi⁻¹ * ‖f z‖ ^ 2
      rw [mul_comm Real.pi⁻¹]
      exact mul_le_mul_of_nonneg_left (oneDensity_le s N z) (sq_nonneg _))

/-- The O4.1 uniform bounds for the two pole powers and the two orbital starts. -/
theorem outerPole_secondMoment_bound (s N : ℕ) (hs : s = 0 ∨ s = 1)
    {T : ℝ} (hT : 0 < T) (a : ℕ) (ha : a = 1 ∨ a = 2) :
    (∫ x, ‖outerPole T a x‖ ^ 2 ∂shiftedFiniteLaw s N) ≤
      if a = 1 then Real.exp (-(T ^ 2)) * max 1 (T⁻¹ ^ 2) + Real.sqrt 2 / T
      else T⁻¹ ^ 2 := by
  rcases ha with rfl | rfl
  · simp only [ite_true]
    rcases hs with rfl | rfl
    · apply (outerPole_secondMoment_one_zero_le N hT).trans
      rw [div_eq_mul_inv, inv_pow]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le) _
    · apply (outerPole_secondMoment_one_palm_le N hT).trans
      apply add_le_add_left
      have h := mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) (T⁻¹ ^ 2))
        (Real.exp_pos (-(T ^ 2))).le
      simpa only [mul_one] using h
  · simpa using outerPole_secondMoment_two_le s N hT

/-- The shared exterior-tail contract, with the exact expression and the uniform estimate. -/
theorem outerPole_secondMoment (s N : ℕ) (hs : s = 0 ∨ s = 1)
    {T : ℝ} (hT : 0 < T) (a : ℕ) (ha : a = 1 ∨ a = 2) :
    (∫ x, outerPole T a x ∂shiftedFiniteLaw s N) = 0 ∧
    Integrable (fun x => ‖outerPole T a x‖ ^ 2) (shiftedFiniteLaw s N) ∧
    (∫ x, ‖outerPole T a x‖ ^ 2 ∂shiftedFiniteLaw s N) =
      (∑ i : Fin N, d T (s + i.val) a) -
      (∑ i : Fin N, if a ≤ s + i.val ∧ s ≤ s + i.val - a then
        ((s + i.val - a).factorial : ℝ) / (s + i.val).factorial * Q T (s + i.val - a) ^ 2
       else 0) ∧
    (∫ x, ‖outerPole T a x‖ ^ 2 ∂shiftedFiniteLaw s N) ≤
      if a = 1 then Real.exp (-(T ^ 2)) * max 1 (T⁻¹ ^ 2) + Real.sqrt 2 / T
      else T⁻¹ ^ 2 := by
  obtain ⟨hm, hi, he⟩ := outerPole_secondMoment_eq s N hT (show 0 < a by omega)
  exact ⟨hm, hi, he, outerPole_secondMoment_bound s N hs hT a ha⟩

private theorem poisson_tail_sum_le_sq (A : Finset ℕ) (T : ℝ) :
    (∑ j ∈ A, (1 - Q T j) * Q T j / (j + 1 : ℝ)) ≤ T ^ 2 := by
  let m : ℝ≥0 := ⟨T ^ 2, sq_nonneg _⟩
  let μ := poissonMeasure m
  have hm : (m : ℝ) = T ^ 2 := rfl
  have hmp : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have hI : Integrable (fun p : ℕ × ℕ => (p.1 : ℝ)) (μ.prod μ) :=
    hmp.integrable_comp_of_integrable (poisson_mean m).1
  calc
    _ = ∫ p, ∑ j ∈ A, cross j p ∂μ.prod μ := by
      rw [integral_finsetSum _ (fun j _ => integrable_cross m j)]
      exact Finset.sum_congr rfl fun j _ => (integral_cross T j).symm
    _ ≤ ∫ p : ℕ × ℕ, (p.1 : ℝ) ∂μ.prod μ := by
      refine integral_mono (integrable_finsetSum _ fun j _ => integrable_cross m j) hI fun p => ?_
      apply (sum_cross_le A p).trans
      have hP : 0 ≤ posDiff p := le_max_right _ _
      have hR : reciprocal p.2 ≤ 1 := by
        unfold reciprocal
        apply inv_le_one_of_one_le₀
        exact_mod_cast (Nat.succ_le_succ (Nat.zero_le p.2))
      apply (mul_le_of_le_one_right hP hR).trans
      unfold posDiff
      apply max_le
      · exact sub_le_self _ (Nat.cast_nonneg _)
      · exact Nat.cast_nonneg _
    _ = ∫ n : ℕ, (n : ℝ) ∂(μ.prod μ).map Prod.fst :=
      (integral_map hmp.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm
    _ = _ := by rw [hmp.map_eq, (show (∫ n : ℕ, (n : ℝ) ∂μ) = m from (poisson_mean m).2), hm]

/-- The coarser first-order estimate in the M10 R1 interface for the unshifted law. -/
theorem outerPole_secondMoment_finLaw_one_le (N : ℕ) {T : ℝ} (hT : 0 < T) :
    (∫ x, ‖outerPole T 1 x‖ ^ 2 ∂finLaw N) ≤ T⁻¹ ^ 2 + T ^ 2 := by
  rw [← shiftedFiniteLaw_zero]
  cases N with
  | zero =>
    simp only [outerPole, Finset.univ_eq_empty, Finset.sum_empty, norm_zero, zero_pow (by decide : 2 ≠ 0), integral_zero]
    positivity
  | succ N =>
    rw [outerPole_secondMoment_one_succ 0 N hT]
    apply add_le_add
    · apply (d_zero_one_le hT).trans
      rw [div_eq_mul_inv, inv_pow]
      apply mul_le_of_le_one_left (by positivity)
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg T))
    · simpa only [zero_add, Nat.cast_zero, zero_add] using
        (show (∑ i : Fin N, (1 - Q T i.val) * Q T i.val / (i.val + 1 : ℝ)) ≤ T ^ 2 from by
          rw [Fin.sum_univ_eq_sum_range
            (fun j : ℕ => (1 - Q T j) * Q T j / (j + 1 : ℝ)) N]
          exact poisson_tail_sum_le_sq _ _)

/-- The exterior statistic lies in (L^2) for all positive pole powers. -/
theorem outerPole_memLp (s N : ℕ) {T : ℝ} (hT : 0 < T) {a : ℕ} (ha : 0 < a) :
    MemLp (outerPole T a) 2 (shiftedFiniteLaw s N) := by
  have h : Measurable (outerPole T a (N := N)) :=
    Finset.measurable_sum _ fun i _ => (measurable_outerIntegrand T a).comp (measurable_pi_apply i)
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).2
    (outerPole_secondMoment_eq s N hT ha).2.1

/-- The exterior sum on the configuration of a finite tuple equals the labelled sum. -/
theorem statistic_outerIntegrand_ofTuple (T : ℝ) (a : ℕ) {N : ℕ} (x : Fin N → ℂ) :
    Ginibre.Dyn.Force.statistic (outerIntegrand T a) (ofTuple x) = outerPole T a x :=
  statistic_ofTuple (outerIntegrand T a) x

/-- The same exterior second moment on the configuration image of the shifted law. -/
theorem outerPole_shiftedProcess_secondMoment (s N : ℕ) (T : ℝ) (a : ℕ) :
    (∫ η, ‖Ginibre.Dyn.Force.statistic (outerIntegrand T a) η‖ ^ 2 ∂(shiftedProcess s N : Measure Conf)) =
      ∫ x, ‖outerPole T a x‖ ^ 2 ∂shiftedFiniteLaw s N := by
  have hstat : Measurable (Ginibre.Dyn.Force.statistic (outerIntegrand T a)) :=
    ((measurable_outerIntegrand T a).stronglyMeasurable.integral_kernel (κ := confKernel)).measurable
  change (∫ η, ‖Ginibre.Dyn.Force.statistic (outerIntegrand T a) η‖ ^ 2
    ∂(shiftedFiniteLaw s N).map ofTuple) = _
  rw [integral_map (measurable_ofTuple N).aemeasurable (hstat.norm.pow_const 2).aestronglyMeasurable]
  simp_rw [statistic_outerIntegrand_ofTuple]

end
end Ginibre.Dyn.PoleTail
