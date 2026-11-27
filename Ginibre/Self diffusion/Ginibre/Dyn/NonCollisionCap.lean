import Ginibre.Dyn.UnmarkedDiffusion
import Ginibre.Dyn.Labeling
import Ginibre.Limit.PalmCorollary

/-!
# Polarity of multiple points and finite configurations

On each grid cell the smooth statistic `(ξ.stat h)² - ξ.stat (h²)` counts weighted
ordered distinct occurrences. Repulsion gives a sixth power of the cell radius for the
pair count. The third factorial bound gives the same power for the triple count.
After differentiation and summation over the grid the energy is quadratic in the mesh.

A separate expanding-window statistic treats finite configurations by centering at its
Ginibre mean. Closed polar covers allow the final all-time assertion to be integrated
under the configuration-space path kernel without choosing versions at individual times.
-/
noncomputable section
namespace Ginibre.Dyn.NonCollisionCap
open Filter MeasureTheory Set Metric Ginibre.ConfSpace GinibreLimit
open Ginibre.Dyn.UnmarkedCore Ginibre.Dyn.UnmarkedForm Ginibre.Dyn.UnmarkedFormAux
open Ginibre.Dyn.GinForm Ginibre.Dyn.ConfFormNest Ginibre.Dyn.UnmarkedDense
open scoped ContDiff ENNReal NNReal Topology RealInnerProductSpace

/-- The simple infinite state space of OT (2.8). -/
abbrev Ssi := Labeling.simpleInfinite

theorem twoPointDensity (q : Fin 2 → ℂ) :
    ginibreDensity 2 q =
      ENNReal.ofReal (Real.pi⁻¹ ^ 2 * (1 - Real.exp (-‖q 1 - q 0‖ ^ 2))) := by
  let p : Fin 1 → ℂ := fun _ => q 1 - q 0
  have he : (fun j => (Fin.cons 0 p : Fin 2 → ℂ) j + q 0) = q := by
    funext j
    fin_cases j
    · exact zero_add _
    · exact sub_add_cancel _ _
  have hg : ginibreDensity 2 q = ginibreDensity 2 (Fin.cons 0 p) := by
    unfold ginibreDensity
    exact congrArg (fun x : ℂ => ENNReal.ofReal x.re) (he ▸ GinibreLimit.Invariance.det_Kinf_add (q 0) (Fin.cons 0 p : Fin 2 → ℂ))
  rw [hg]
  have hh := GinibrePalm.PalmCorollary.rootedDensity_one p
  unfold GinibrePalm.PalmCorollary.rootedDensity at hh
  have hh' := congrArg (fun a : ℝ≥0∞ => ENNReal.ofReal Real.pi⁻¹ * a) hh
  change ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal Real.pi * ginibreDensity 2 (Fin.cons 0 p)) = _ at hh'
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ Real.pi_ne_zero,
    ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by positivity)] at hh'
  rw [hh']
  congr 1
  dsimp [p]
  ring

theorem twoPointDensity_le (q : Fin 2 → ℂ) :
    ginibreDensity 2 q ≤ ENNReal.ofReal (Real.pi⁻¹ ^ 2 * ‖q 1 - q 0‖ ^ 2) := by
  rw [twoPointDensity]
  apply ENNReal.ofReal_le_ofReal
  gcongr
  linarith [Real.add_one_le_exp (-‖q 1 - q 0‖ ^ 2)]

private def bump (c : ℂ) (r : ℝ) (hr : 0 < r) : ContDiffBump c :=
  ⟨r, 2*r, hr, by linarith⟩

def test (c : ℂ) (r : ℝ) (hr : 0 < r) : Test :=
  ⟨⟨⟨bump c r hr, (bump c r hr).continuous⟩, (bump c r hr).hasCompactSupport⟩,
    (bump c r hr).contDiff⟩

private def unitB := bump 0 1 zero_lt_one

private theorem test_eq (c : ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (test c r hr).1 z = unitB (r⁻¹ • (z - c)) := by
  change bump c r hr z = unitB _
  simp [ContDiffBump.apply, unitB, bump, hr.ne']

private theorem scaled_gradient (c : ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ‖gradient ((test c r hr).1 : ℂ → ℝ) z‖ =
      r⁻¹ * ‖gradient (unitB : ℂ → ℝ) (r⁻¹ • (z - c))‖ := by
  have h := ((unitB.contDiff (n := 1)).differentiable (by norm_num) (r⁻¹ • (z-c))).hasFDerivAt.comp z
    (((hasFDerivAt_id z).sub_const c).const_smul r⁻¹)
  rw [show ((test c r hr).1 : ℂ → ℝ) = _ from funext (test_eq c hr)]
  simp only [gradient, (InnerProductSpace.toDual ℝ ℂ).symm.norm_map]
  change ‖fderiv ℝ _ z‖ = _
  have he : fderiv ℝ (fun z => unitB (r⁻¹ • (z-c))) z = _ := h.fderiv
  rw [he]
  rw [show (fderiv ℝ (unitB : ℂ → ℝ) (r⁻¹ • (z-c))).comp
      (r⁻¹ • ContinuousLinearMap.id ℝ ℂ) =
      r⁻¹ • fderiv ℝ (unitB : ℂ → ℝ) (r⁻¹ • (z-c)) by ext; simp]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]

open private lintegral_stat_intensity from Ginibre.Dyn.ConfFormNest

private theorem mean_stat (h : Test) (hh : ∀ z, 0 ≤ h.1 z) :
    ∫ ξ, ξ.stat h.1 ∂mu = Real.pi⁻¹ * ∫ z, h.1 z := by
  have hi : Integrable (fun ξ : Conf => ξ.stat h.1) mu := (statisticCore h hh).2.2.1.integrable (by norm_num : 1 ≤ (2:ℝ≥0∞))
  have hj := h.1.continuous.integrable_of_hasCompactSupport (μ := volume) h.1.hasCompactSupport
  have hI := lintegral_stat_intensity h.1.continuous.measurable.ennreal_ofReal
  change (∫⁻ ξ : Conf, ∫⁻ z, ENNReal.ofReal (h.1 z) ∂ξ.toMeasure ∂mu) = _ at hI
  simp_rw [← Ginibre.Limit.BadWeight.ofReal_stat_eq _ _ hh] at hI
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ξ => integral_nonneg hh),
    ← ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall hh),
    ← ENNReal.ofReal_mul (by positivity)] at hI
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun ξ => integral_nonneg hh)
    (mul_nonneg (by positivity) (integral_nonneg hh))).mp hI

abbrev statVec (h : Test) (hh : ∀ z, 0 ≤ h.1 z) :=
  coreEmbed (statisticCore h hh)

private theorem statVec_ae (h : Test) (hh : ∀ z, 0 ≤ h.1 z) :
    (⇑(i (statVec h hh))) =ᵐ[mu] fun ξ => ξ.stat h.1 := by
  rw [i_coreEmbed]
  exact MemLp.coeFn_toLp _

private theorem inner_one_stat (h : Test) (hh : ∀ z, 0 ≤ h.1 z) :
    inner ℝ oneV (i (statVec h hh)) = Real.pi⁻¹ * ∫ z, h.1 z := by
  rw [MeasureTheory.L2.inner_def, ← mean_stat h hh]
  apply integral_congr_ae
  filter_upwards [oneV_ae, statVec_ae h hh] with ξ h₁ h₂
  rw [h₁, h₂]
  simp

private theorem norm_oneV : ‖oneV‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  calc
    _ = ∫ _ : Conf, (1 : ℝ) ∂mu := by
      apply integral_congr_ae
      filter_upwards [oneV_ae] with ξ hξ
      simp [hξ]
    _ = _ := by simp

/-- Centering removes the square of the intensity integral from the second factorial bound. -/
theorem statistic_variance_le (h : Test) (hh : ∀ z, 0 ≤ h.1 z) :
    ‖(Real.pi⁻¹ * ∫ z, h.1 z) • oneV - i (statVec h hh)‖ ^ 2 ≤
      Real.pi⁻¹ * ∫ z, h.1 z ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_oneV,
    real_inner_smul_left, inner_one_stat h hh]
  nlinarith [statistic_value_norm_sq_le h hh]

def massCoeff : ℝ := Real.pi⁻¹ * ∫ z : ℂ, unitB z
def varianceCoeff : ℝ := Real.pi⁻¹ * ∫ z : ℂ, unitB z ^ 2
def energyCoeff : ℝ := Real.pi⁻¹ / 2 * ∫ z : ℂ, ‖gradient (unitB : ℂ → ℝ) z‖ ^ 2

private theorem massCoeff_pos : 0 < massCoeff := by
  apply mul_pos (by positivity)
  apply integral_pos_of_integrable_nonneg_nonzero unitB.continuous
    (unitB.continuous.integrable_of_hasCompactSupport unitB.hasCompactSupport)
    (fun z => unitB.nonneg (x := z)) (x := 0)
  rw [unitB.one_of_mem_closedBall (mem_closedBall_self unitB.rIn_pos.le)]
  norm_num

private theorem scaleIntegral (g : ℂ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ z : ℂ, g (r⁻¹ • z)) = r ^ 2 * ∫ z, g z := by
  simpa only [Complex.finrank_real_complex, smul_eq_mul] using
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure ℂ) g hr.le

private abbrev scaledVec (r : ℝ) (hr : 0 < r) :=
  statVec (test 0 r hr) (fun _ => (bump 0 r hr).nonneg)

private theorem centered_scaled_estimates {r : ℝ} (hr : 0 < r) :
    let m := r ^ 2 * massCoeff
    let u := m • oneD - scaledVec r hr
    ‖i u‖ ^ 2 ≤ r ^ 2 * varianceCoeff ∧ E u u = energyCoeff := by
  dsimp only
  have ht (z : ℂ) : (test 0 r hr).1 z = unitB (r⁻¹ • z) := by
    rw [test_eq, sub_zero]
  have hm : Real.pi⁻¹ * (∫ z, (test 0 r hr).1 z) = r ^ 2 * massCoeff := by
    simp_rw [ht]
    rw [scaleIntegral _ hr, massCoeff]
    ring
  constructor
  · rw [map_sub, map_smul, i_oneD, ← hm]
    apply (statistic_variance_le _ _).trans_eq
    simp_rw [ht]
    rw [scaleIntegral (fun z => unitB z ^ 2) hr, varianceCoeff]
    ring
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      E_one_left, E_one_right, smul_zero, zero_sub, neg_neg, sub_zero]
    rw [statistic_energy (test 0 r hr) (fun _ => (bump 0 r hr).nonneg)]
    simp_rw [scaled_gradient _ hr, sub_zero, mul_pow]
    rw [integral_const_mul, scaleIntegral (fun z => ‖gradient (unitB : ℂ → ℝ) z‖ ^ 2) hr,
      energyCoeff]
    field_simp

private theorem centered_value {r : ℝ} (hr : 0 < r) (m : ℝ) :
    (⇑(i ((2/m) • (m • oneD - scaledVec r hr)))) =ᵐ[mu]
      fun ξ => 2/m * (m - ξ.stat (test 0 r hr).1) := by
  rw [map_smul, map_sub, map_smul, i_oneD]
  filter_upwards [Lp.coeFn_smul (2/m) (m • oneV - i (scaledVec r hr)),
    Lp.coeFn_sub (m • oneV) (i (scaledVec r hr)), Lp.coeFn_smul m oneV,
    oneV_ae, statVec_ae (test 0 r hr) (fun _ => (bump 0 r hr).nonneg)] with ξ h₁ h₂ h₃ h₄ h₅
  simp only [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₄, Pi.one_apply, h₅, smul_eq_mul, mul_one]

/-- A continuous statistic neighborhood of every configuration with at most k particles.
The variance and energy terms retain their separate scales. -/
theorem cap_mass_le {r : ℝ} (hr : 0 < r) (k : ℕ) (hk : (k:ℝ) < r ^ 2 * massCoeff / 2) :
    ginForm.cap {ξ : Conf | ξ.toMeasure univ ≤ k} ≤
      ENNReal.ofReal ((2 / (r ^ 2 * massCoeff)) ^ 2 * (r ^ 2 * varianceCoeff + energyCoeff)) := by
  let m := r ^ 2 * massCoeff
  have hm : 0 < m := mul_pos (sq_pos_of_pos hr) massCoeff_pos
  let u := m • oneD - scaledVec r hr
  let F := (2 / m) • u
  let O := {ξ : Conf | ξ.stat (test 0 r hr).1 < m/2}
  have ho : IsOpen O := isOpen_lt (continuous_stat _) continuous_const
  have sub : {ξ : Conf | ξ.toMeasure univ ≤ k} ⊆ O := by
    intro ξ hξ
    have hfin : IsFiniteMeasure ξ.toMeasure := ⟨lt_of_le_of_lt hξ (by simp)⟩
    have hst : ξ.stat (test 0 r hr).1 ≤ (ξ.toMeasure univ).toReal := by
      calc
        _ ≤ ∫ _ : ℂ, (1 : ℝ) ∂ξ.toMeasure := integral_mono (ξ.integrable _) (integrable_const _)
          fun z => (bump 0 r hr).le_one (x := z)
        _ = _ := by simp [Measure.real]
    exact lt_of_le_of_lt hst ((ENNReal.toReal_mono (by simp) hξ).trans_lt (by simpa using hk))
  have hval : ∀ᵐ ξ ∂mu, ginForm.incl F ξ = 2/m * (m - ξ.stat (test 0 r hr).1) :=
    centered_value hr m
  have had : F ∈ ginForm.admissible O := by
    filter_upwards [hval] with ξ hξ
    intro h
    rw [hξ, div_mul_eq_mul_div, le_div_iff₀ hm]
    change ξ.stat _ < m/2 at h
    linarith
  refine ((ginForm.cap_le_capOpen ho sub).trans (ginForm.capOpen_le had)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨hv, he⟩ := centered_scaled_estimates hr
  change ‖(2/m) • u‖^2 ≤ _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ginForm.graph_norm_sq]
  change (2/m)^2 * (‖i u‖ ^ 2 + E u u) ≤ _
  exact mul_le_mul_of_nonneg_left (add_le_add hv he.le) (sq_nonneg _)

/-- A bounded smooth cutoff of the scaled statistic, with uniform constants.
It is one when the statistic is at most half its mean and zero from three quarters on. -/
theorem exists_mass_cutoffs :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, ∀ hr : 0 < r,
    let m := r ^ 2 * massCoeff
    ∃ v : FormSpace, (∀ᵐ ξ ∂mu,
      (0 ≤ i v ξ ∧ i v ξ ≤ 1) ∧
      (ξ.stat (test 0 r hr).1 ≤ m/2 → i v ξ = 1) ∧
      (3*m/4 ≤ ξ.stat (test 0 r hr).1 → i v ξ = 0)) ∧
      ‖i v‖^2 ≤ (C * (2/m))^2 * (r^2 * varianceCoeff) ∧
      E v v ≤ (C * (2/m))^2 * energyCoeff := by
  let b : ContDiffBump (2:ℝ) := ⟨1, 3/2, by norm_num, by norm_num⟩
  obtain ⟨D,hD⟩ := b.hasCompactSupport.deriv.exists_bound_of_continuous
    ((b.contDiff (n := 2)).continuous_deriv (by norm_num))
  let C : ℝ≥0 := ⟨|D|,abs_nonneg D⟩
  have hd (x : ℝ) : ‖deriv (b : ℝ → ℝ) x‖ ≤ C := (hD x).trans (le_abs_self _)
  have hlip := lipschitzWith_of_nnnorm_deriv_le (C:=C) ((b.contDiff (n := 1)).differentiable (by simp)) hd
  have h0 : b 0 = 0 := b.zero_of_le_dist (by change 3/2 ≤ dist (0:ℝ) 2; norm_num [Real.dist_eq])
  refine ⟨C, C.coe_nonneg, ?_⟩
  intro r hr
  let m := r^2*massCoeff
  have hm : 0 < m := mul_pos (sq_pos_of_pos hr) massCoeff_pos
  let u := m • oneD - scaledVec r hr
  let F := (2/m) • u
  obtain ⟨v,hv,hg⟩ := FormCalculus.smooth_chain_rule F b.contDiff hd
  have hval : ∀ᵐ ξ ∂mu, i F ξ = (2/m) * (m - ξ.stat (test 0 r hr).1) :=
    centered_value hr m
  obtain ⟨hs, hen⟩ := centered_scaled_estimates hr
  have hV : ‖i v‖ ≤ C * ‖i F‖ := Lp.norm_le_mul_norm_of_ae_le_mul (hv.mono fun ξ hξ => by
    rw [hξ]; simpa only [h0, sub_zero] using hlip.norm_sub_le (i F ξ) 0)
  have hG : ‖grad v‖ ≤ C * ‖grad F‖ := Lp.norm_le_mul_norm_of_ae_le_mul (hg.mono fun q hq => by
    rw [hq, norm_smul]; exact mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _))
  refine ⟨v, ?_, ?_, ?_⟩
  · filter_upwards [hv,hval] with ξ hx hy
    rw [hx,hy]
    have hs0 : 0 ≤ ξ.stat (test 0 r hr).1 := integral_nonneg fun z => (bump 0 r hr).nonneg
    have hab : dist (2/m*(m-ξ.stat (test 0 r hr).1)) 2 = 2*ξ.stat (test 0 r hr).1/m := by
      rw [Real.dist_eq, show 2/m*(m-ξ.stat (test 0 r hr).1)-2 = -(2*ξ.stat (test 0 r hr).1/m) by field_simp; ring,
        abs_neg, abs_of_nonneg (by positivity)]
    refine ⟨⟨b.nonneg,b.le_one⟩, fun h => b.one_of_mem_closedBall ?_, fun h => b.zero_of_le_dist ?_⟩
    · rw [mem_closedBall,hab]; change _ ≤ (1:ℝ)
      rw [div_le_iff₀ hm]; change _ ≤ m/2 at h; linarith
    · rw [hab]; change 3/2 ≤ _; rw [le_div_iff₀ hm]
      change 3*m/4 ≤ _ at h; linarith
  · have hp := pow_le_pow_left₀ (norm_nonneg _) hV 2
    dsimp only [F] at hp
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),← mul_assoc,mul_pow] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  · have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hG 2) (by norm_num : 0 ≤ (1/2:ℝ))
    dsimp only [F] at hp
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),← mul_assoc,mul_pow] at hp
    change E u u = energyCoeff at hen
    rw [E_apply,real_inner_self_eq_norm_sq] at hen ⊢
    linarith only [hp, congrArg (fun x : ℝ => ((C:ℝ)*(2/m))^2*x) hen]

theorem cap_finite_eq_zero : ginForm.cap {ξ : Conf | ξ.toMeasure univ ≠ ⊤} = 0 := by
  have hzero (k : ℕ) : ginForm.cap {ξ : Conf | ξ.toMeasure univ ≤ k} = 0 := by
    have hlarge : Tendsto (fun n : ℕ => (n:ℝ)^2 * massCoeff / 2) atTop atTop :=
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
        |>.atTop_mul_const massCoeff_pos).atTop_mul_const (by norm_num : (0:ℝ) < 2⁻¹) |>.congr
          (fun n => by simp [div_eq_mul_inv])
    let f (n : ℕ) := 4 / massCoeff^2 * (varianceCoeff * ((n:ℝ)⁻¹)^2 +
      energyCoeff * ((n:ℝ)⁻¹)^4)
    have hlim : Tendsto f atTop (𝓝 0) := by
      have hi := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [f] using (tendsto_const_nhds (x := 4 / massCoeff ^ 2)).mul
        (((tendsto_const_nhds (x := varianceCoeff)).mul (hi.pow 2)).add
         ((tendsto_const_nhds (x := energyCoeff)).mul (hi.pow 4)))
    apply le_antisymm _ zero_le
    apply ge_of_tendsto (by simpa using ENNReal.tendsto_ofReal hlim)
    filter_upwards [hlarge.eventually_gt_atTop (k:ℝ), eventually_gt_atTop (0:ℕ)] with n hn hn'
    have hr : 0 < (n:ℝ) := by exact_mod_cast hn'
    apply (cap_mass_le hr k hn).trans_eq
    congr 1
    dsimp [f]
    field_simp
    ring
  apply le_antisymm _ zero_le
  calc
    _ ≤ ginForm.cap (⋃ k : ℕ, {ξ : Conf | ξ.toMeasure univ ≤ k}) := ginForm.cap_mono (by
      intro ξ h
      obtain ⟨n, hn⟩ := exists_nat_gt (ξ.toMeasure univ).toReal
      exact mem_iUnion.mpr ⟨n, (ENNReal.le_ofReal_iff_toReal_le h (by positivity)).mpr
        hn.le |>.trans_eq (by simp)⟩)
    _ ≤ _ := (ginForm.cap_iUnion_le ginForm_isDirichlet _).trans (by simp [hzero])

open Ginibre.ConfSpace.Campbell GinibreLimit.Moments

private theorem factorial_ball_eq (c : ℂ) (r : ℝ) (k : ℕ) :
    ∫⁻ ξ, facCount k (ball c r) ξ ∂mu =
      ∫⁻ q in Set.pi univ (fun _ : Fin k => ball c r), ginibreDensity k q := by
  let A := Set.pi univ (fun _ : Fin k => ball c r)
  have hm : MeasurableSet A := MeasurableSet.univ_pi fun _ => measurableSet_ball
  have h := congrArg (fun ν : Measure (Fin k → ℂ) => ν A) (ginInf_isGin k)
  change factorialMarks _ _ A = _ at h
  rw [factorialMarks, Measure.map_apply measurable_fst hm, withDensity_apply _ hm] at h
  have he : Prod.fst ⁻¹' A = marksIn k (ball c r) := by ext; simp [A, marksIn]
  rw [he, Gamma_marksIn _ _ measurableSet_ball] at h
  exact h

/-- Local pair suppression, including the extra two powers of the disk radius. -/
theorem factorial_two_ball_le (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ ξ, facCount 2 (ball c r) ξ ∂mu ≤ ENNReal.ofReal (4 * r ^ 6) := by
  rw [factorial_ball_eq]
  calc
    _ ≤ ∫⁻ _ in Set.pi univ (fun _ : Fin 2 => ball c r),
        ENNReal.ofReal (Real.pi⁻¹ ^ 2 * (2*r)^2) := by
      refine lintegral_mono_ae ((ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_ball)).mono
        fun q hq => (twoPointDensity_le q).trans (ENNReal.ofReal_le_ofReal ?_))
      have h₀ := hq 0 (mem_univ _)
      have h₁ := hq 1 (mem_univ _)
      change dist _ c < r at h₀ h₁
      have hd := dist_triangle_right (q 1) (q 0) c
      rw [dist_eq_norm] at hd
      gcongr
      linarith
    _ = _ := by
      rw [setLIntegral_const, volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Complex.volume_ball]
      simp only [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r),
        ← ENNReal.ofReal_pow (mul_nonneg (sq_nonneg r) Real.pi_pos.le),
        ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      congr 1
      field_simp
      ring

theorem factorial_three_ball_le (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ ξ, facCount 3 (ball c r) ξ ∂mu ≤ ENNReal.ofReal (r ^ 6) := by
  apply (lintegral_facCount_ginInf_le 3 isBounded_ball).trans_eq
  rw [mul_pow, ofReal_pi_inv_pow_mul_volume_ball 3 c hr]
  congr 1
  ring

/-- The same factorial estimates hold on closed disks, including radius zero. -/
theorem factorial_closedBall_bounds (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ ξ, facCount 2 (closedBall c r) ξ ∂mu) ≤ ENNReal.ofReal (4*r^6) ∧
    (∫⁻ ξ, facCount 3 (closedBall c r) ξ ∂mu) ≤ ENNReal.ofReal (r^6) := by
  have he (k : ℕ) : (∫⁻ ξ, facCount k (closedBall c r) ξ ∂mu) =
      ∫⁻ ξ, facCount k (ball c r) ξ ∂mu := by
    apply lintegral_congr_ae
    filter_upwards [ae_sphere_null_of_tendsto (s := id) unmarked_tendsto c r] with ξ hξ
    have hcount : ξ.toMeasure (closedBall c r) = ξ.toMeasure (ball c r) := by
      apply le_antisymm _ (measure_mono ball_subset_closedBall)
      rw [← ball_union_sphere]
      simpa [hξ] using measure_union_le (μ:=ξ.toMeasure) (ball c r) (sphere c r)
    simp only [facCount,hcount]
  rw [he 2, he 3]
  exact ⟨factorial_two_ball_le c hr, factorial_three_ball_le c hr⟩

private def capBump : ContDiffBump (0 : ℝ) := ⟨5/4, 3/2, by norm_num, by norm_num⟩
private def sat (x : ℝ) : ℝ := 1 - capBump x
private theorem sat_smooth : ContDiff ℝ ∞ sat := contDiff_const.sub capBump.contDiff

private theorem sat_flat {x : ℝ} (hx : |x| ≤ 1) : sat x = 0 ∧ deriv sat x = 0 := by
  have hloc : sat =ᶠ[𝓝 x] fun _ => 0 := by
    have hx' : x ∈ ball (0:ℝ) capBump.rIn := by simpa [capBump, Real.dist_eq] using
      (show |x| < 5/4 by linarith)
    filter_upwards [isOpen_ball.mem_nhds hx'] with x h
    simp [sat, capBump.one_of_mem_closedBall (ball_subset_closedBall h)]
  exact ⟨hloc.eq_of_nhds, by rw [hloc.deriv_eq, deriv_const]⟩

private def sqTest (h : Test) : Test :=
  ⟨h.1 * h.1, h.2.mul h.2⟩
def pairStat (h : Test) (ξ : Conf) := (ξ.stat h.1)^2 - ξ.stat (sqTest h).1

open private tsum_occ_sq from Ginibre.Dyn.ConfFormNest

/-- The diagonal subtraction counts ordered pairs of distinct occurrences even at a double atom. -/
theorem pairStat_ordered (h : Test) (hh : ∀ z, 0 ≤ h.1 z) (ξ : Conf) :
    pairStat h ξ = (∑' j : Fin 2 ↪ Occ ξ,
      ENNReal.ofReal (h.1 (tuple ξ j 0)) * ENNReal.ofReal (h.1 (tuple ξ j 1))).toReal := by
  have hs (z : ℂ) : 0 ≤ (sqTest h).1 z := mul_self_nonneg _
  have hsq (z : ℂ) : ENNReal.ofReal ((sqTest h).1 z) = (ENNReal.ofReal (h.1 z))^2 := by
    change ENNReal.ofReal (h.1 z * h.1 z) = _
    rw [ENNReal.ofReal_mul (hh z), sq]
  have he := tsum_occ_sq ξ (fun z => ENNReal.ofReal (h.1 z))
  rw [← Ginibre.Limit.BadWeight.ofReal_stat_eq ξ _ hh] at he
  simp_rw [← hsq] at he
  rw [← Ginibre.Limit.BadWeight.ofReal_stat_eq ξ _ hs] at he
  let a := ∑' j : Fin 2 ↪ Occ ξ,
    ENNReal.ofReal (h.1 (tuple ξ j 0)) * ENNReal.ofReal (h.1 (tuple ξ j 1))
  change ENNReal.ofReal (ξ.stat h.1) ^ 2 = ENNReal.ofReal (ξ.stat (sqTest h).1) + a at he
  have ha : a ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at he
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top he
  have hreal := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (show 0 ≤ ξ.stat h.1 from integral_nonneg hh),
    ENNReal.toReal_add ENNReal.ofReal_ne_top ha,
    ENNReal.toReal_ofReal (show 0 ≤ ξ.stat (sqTest h).1 from integral_nonneg hs)] at hreal
  change (ξ.stat h.1)^2 - ξ.stat (sqTest h).1 = a.toReal
  linarith

open private stat_mem_core particleGrad_stat from Ginibre.Dyn.UnmarkedDense
open private move_zero_ae from Ginibre.Dyn.FormCalculus

private theorem pair_core (h : Test) : pairStat h ∈ unmarkedCore :=
  Ginibre.Core.CsectorSubmodule.sub_mem
    (Ginibre.Core.comp_mem_Csector (contDiff_id.pow 2) (stat_mem_core h))
    (stat_mem_core (sqTest h))

private theorem pair_continuous (h : Test) : Continuous (pairStat h) :=
  ((continuous_stat _).pow 2).sub (continuous_stat _)

private theorem particleGrad_pair (h : Test) (p : Conf × ℂ) (hp : GinInst.kin.move p 0 = p.1) :
    particleGrad (pairStat h) p =
      (2*(p.1.stat h.1 - h.1 p.2)) • gradient (h.1 : ℂ → ℝ) p.2 := by
  let f := fun ξ : Conf => ξ.stat h.1
  let g := fun ξ : Conf => ξ.stat (sqTest h).1
  have hd := (Ginibre.Core.guard_kin_Csector (stat_mem_core h)).2 p
  have hg := (Ginibre.Core.guard_kin_Csector (stat_mem_core (sqTest h))).2 p
  have hsub : particleGrad (pairStat h) p =
      (2 * f (GinInst.kin.move p 0)) • particleGrad f p - particleGrad g p := by
    unfold particleGrad pairStat Ginibre.Static.Kinematics.grad
    simp only [sq]
    change gradient ((fun a => f (GinInst.kin.move p a)) *
      (fun a => f (GinInst.kin.move p a)) - fun a => g (GinInst.kin.move p a)) 0 = _
    unfold gradient
    rw [fderiv_sub (hd.mul hd) hg, fderiv_mul hd hd, map_sub, map_add, map_smul, ← two_smul ℝ,
      ← smul_assoc]
    rfl
  have hsq : gradient ((sqTest h).1 : ℂ → ℝ) p.2 =
      (2 * h.1 p.2) • gradient (h.1 : ℂ → ℝ) p.2 := by
    change gradient ((h.1 : ℂ → ℝ) * (h.1 : ℂ → ℝ)) _ = _
    unfold gradient
    rw [fderiv_mul (h.2.differentiable (by simp) _) (h.2.differentiable (by simp) _),
      map_add, map_smul, ← two_smul ℝ, ← smul_assoc]
    rfl
  rw [hsub, hp, particleGrad_stat, particleGrad_stat, hsq, ← sub_smul]
  congr 1
  dsimp [f]
  ring

def trial (c : ℂ) (r : ℝ) (hr : 0 < r) (ξ : Conf) := sat (pairStat (test c r hr) ξ)

private theorem trial_core (c : ℂ) {r : ℝ} (hr : 0 < r) : trial c r hr ∈ unmarkedCore :=
  Ginibre.Core.comp_mem_Csector sat_smooth (pair_core _)

private theorem grad_trial (c : ℂ) {r : ℝ} (hr : 0 < r) (p : Conf × ℂ)
    (hp : GinInst.kin.move p 0 = p.1) :
    particleGrad (trial c r hr) p =
    (deriv sat (pairStat (test c r hr) p.1) * (2 * (p.1.stat (test c r hr).1 - (test c r hr).1 p.2))) •
      gradient ((test c r hr).1 : ℂ → ℝ) p.2 := by
  change gradient (fun u => sat (pairStat _ (GinInst.kin.move p u))) 0 = _
  rw [Ginibre.Static.gradient_comp_hasDerivAt ((Ginibre.Core.guard_kin_Csector (pair_core _)).2 p)
    ((sat_smooth.differentiable (by simp) _).hasDerivAt)]
  change deriv sat (pairStat _ (GinInst.kin.move p 0)) • particleGrad (pairStat _) p = _
  rw [hp, particleGrad_pair _ _ hp, smul_smul]

private theorem bump_stat_bounds (ξ : Conf) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    let h := test c r hr
    0 ≤ ξ.stat h.1 ∧ ξ.stat h.1 ≤ (ξ.toMeasure (ball c (3*r))).toReal ∧
    0 ≤ ξ.stat (sqTest h).1 ∧ ξ.stat (sqTest h).1 ≤ ξ.stat h.1 := by
  dsimp only
  refine ⟨integral_nonneg (fun _ => (bump c r hr).nonneg), ?_, integral_nonneg (fun z =>
    mul_self_nonneg ((test c r hr).1 z)), integral_mono (ξ.integrable _) (ξ.integrable _) ?_⟩
  · apply stat_le_measure ξ measurableSet_ball (fun _ => ⟨(bump c r hr).nonneg,(bump c r hr).le_one⟩)
      _ (ξ.lt_top_of_bounded isBounded_ball).ne
    intro z hz
    exact (bump c r hr).zero_of_le_dist (by
      change 2*r ≤ dist z c
      have := not_lt.mp (show ¬ dist z c < 3*r from hz)
      linarith)
  · intro z
    exact mul_le_of_le_one_right (bump c r hr).nonneg (bump c r hr).le_one

open private core_chain from Ginibre.Dyn.FormCalculus
open private hasCompactSupport_grad continuous_grad from Ginibre.Dyn.UnmarkedDense

/-- The unsaturated ordered-pair statistic itself is a finite-energy ordinary-core test. -/
theorem pairStat_mem_D0 (c : ℂ) {r : ℝ} (hr : 0 < r) : pairStat (test c r hr) ∈ D0 mu := by
  classical
  let h := test c r hr
  let g (ξ : Conf) := ξ.stat h.1
  let B := ball c (3*r) ∪ tsupport (gradient (h.1 : ℂ → ℝ))
  have hB : MeasurableSet B := measurableSet_ball.union (hasCompactSupport_grad h).isCompact.isClosed.measurableSet
  have hb : Bornology.IsBounded B := isBounded_ball.union (hasCompactSupport_grad h).isCompact.isBounded
  let N (ξ : Conf) := (ξ.toMeasure B).toReal
  have hN : Measurable N := (measurable_count hB).ennreal_toReal
  have hpos (ξ : Conf) : 0 ≤ g ξ := integral_nonneg fun _ => (bump c r hr).nonneg
  have hdom (ξ : Conf) : g ξ ≤ N ξ := (bump_stat_bounds ξ c hr).2.1.trans
    (ENNReal.toReal_mono (ξ.lt_top_of_bounded hb).ne (measure_mono subset_union_left))
  have core : (fun ξ => g ξ ^ 2) ∈ unmarkedCore :=
    Ginibre.Core.comp_mem_Csector (contDiff_id.pow 2) (stat_mem_core h)
  have valueLp : MemLp (fun ξ => g ξ ^ 2) 2 mu := by
    apply (memLp_two_iff_integrable_sq_norm core.1.aestronglyMeasurable).2
    refine (integrable_count_pow_law none 4 hB hb).mono' (core.1.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with ξ
    change ‖‖g ξ ^ 2‖ ^ 2‖ ≤ N ξ ^ 4
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← pow_mul]
    exact pow_le_pow_left₀ (hpos ξ) (hdom ξ) 4
  let m (p : Conf × ℂ) : ℝ := B.indicator (fun _ => N p.1) p.2
  have hm : Measurable m := (hN.comp measurable_fst).ite (measurable_snd hB) measurable_const
  have mLp : MemLp m 2 (particleMeasure mu) := by
    rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
    let f (p : Conf × ℂ) := B.indicator (fun _ => (N p.1)^2) p.2
    have hf : Measurable f := (hN.comp measurable_fst |>.pow_const 2).ite (measurable_snd hB) measurable_const
    have he (p : Conf × ℂ) : ‖m p‖^2 = f p := by
      by_cases hz : p.2 ∈ B <;> simp [m,f,hz,Real.norm_eq_abs]
    simp_rw [he]
    apply (Measure.integrable_compProd_iff hf.aestronglyMeasurable).2
    constructor
    · exact Eventually.of_forall fun ξ => (integrable_indicator_iff hB).2
        (integrableOn_const (C := (N ξ)^2) (μ := ξ.toMeasure) (ξ.lt_top_of_bounded hb).ne)
    · apply (integrable_count_pow_law none 3 hB hb).congr
      filter_upwards with ξ
      have hnorm (z : ℂ) : ‖f (ξ,z)‖ = B.indicator (fun _ => (N ξ)^2) z := by
        by_cases hz : z ∈ B <;> simp [f,hz, Real.norm_eq_abs]
      simp_rw [hnorm]
      rw [integral_indicator hB,setIntegral_const]
      change N ξ ^ 3 = N ξ * N ξ ^ 2
      ring
  obtain ⟨G,hG⟩ := (hasCompactSupport_grad h).exists_bound_of_continuous (continuous_grad h)
  have chain := core_chain (f := statisticCore h (fun _ => (bump c r hr).nonneg))
    (φ := fun x : ℝ => x^2) (contDiff_id.pow 2)
  have gradLp : MemLp (particleGrad (fun ξ => g ξ ^ 2)) 2 (particleMeasure mu) := by
    refine (mLp.const_smul (2*|G|)).of_le (particleGrad_measurable core).aestronglyMeasurable ?_
    filter_upwards [chain] with p hp
    change particleGrad (fun ξ => g ξ ^ 2) p =
      deriv (fun x : ℝ => x^2) (g p.1) • particleGrad (fun ξ => ξ.stat h.1) p at hp
    rw [hp, (hasDerivAt_pow 2 (g p.1)).deriv, particleGrad_stat, norm_smul]
    by_cases hz : p.2 ∈ B
    · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.smul_apply, smul_eq_mul, m, indicator_of_mem hz, norm_mul,
        Real.norm_eq_abs, abs_of_nonneg (hpos _), abs_of_nonneg (show 0 ≤ N p.1 from ENNReal.toReal_nonneg),
        abs_abs, abs_of_pos (by norm_num : (0:ℝ)<2)]
      calc
        _ ≤ (2 * N p.1) * |G| := mul_le_mul (by gcongr; exact hdom _) ((hG _).trans (le_abs_self _)) (norm_nonneg _) (by dsimp [N]; positivity)
        _ = _ := by ring
    · have hz' : p.2 ∉ tsupport (gradient (h.1 : ℂ → ℝ)) := fun hs => hz (Or.inr hs)
      have hzero := Function.notMem_support.mp fun ha => hz' (subset_tsupport _ ha)
      rw [show gradient (h.1 : ℂ → ℝ) p.2 = 0 from hzero, norm_zero, mul_zero]
      exact norm_nonneg _
  exact (D0Submodule mu).sub_mem (show (fun ξ => g ξ^2) ∈ D0Submodule mu from ⟨core,valueLp,gradLp⟩)
    (statisticCore (sqTest h) (fun z => mul_self_nonneg (h.1 z))).2

private theorem trial_cost_constants :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ c : ℂ, ∀ r : ℝ, ∀ hr : 0 < r, ∀ p : Conf × ℂ,
    GinInst.kin.move p 0 = p.1 →
    let B := ball c (3*r)
    let n := (p.1.toMeasure B).toReal
    (|trial c r hr p.1| ≤ 1) ∧
    (n ≤ 1 → trial c r hr p.1 = 0 ∧ particleGrad (trial c r hr) p = 0) ∧
    (p.2 ∉ B → particleGrad (trial c r hr) p = 0) ∧
    (1 ≤ n → ‖particleGrad (trial c r hr) p‖ ≤ (A / r) * n) := by
  obtain ⟨G, hG⟩ := (unitB.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous ((unitB.contDiff (n := 2)).continuous_fderiv (by norm_num))
  obtain ⟨D, hD⟩ := capBump.hasCompactSupport.deriv.exists_bound_of_continuous ((capBump.contDiff (n := 2)).continuous_deriv (by norm_num))
  refine ⟨4 * |D| * |G|, by positivity, ?_⟩
  intro c r hr p hp
  dsimp only
  let h := test c r hr
  let n := (p.1.toMeasure (ball c (3*r))).toReal
  obtain ⟨hs, hsn, ht, hts⟩ := bump_stat_bounds p.1 c hr
  have hsat : |trial c r hr p.1| ≤ 1 := by
    change |1-capBump _| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr capBump.le_one)]
    linarith [capBump.nonneg (x := pairStat h p.1)]
  refine ⟨hsat, ?_, ?_, ?_⟩
  · intro hn
    have ha : |pairStat h p.1| ≤ 1 := by
      rw [abs_le]; dsimp [pairStat]
      constructor <;> nlinarith [sq_nonneg (p.1.stat h.1),
        mul_nonneg hs (sub_nonneg.mpr (hsn.trans hn))]
    exact ⟨(sat_flat ha).1, by rw [grad_trial _ _ _ hp, (sat_flat ha).2, zero_mul, zero_smul]⟩
  · intro hz
    have hz' : 2*r < dist p.2 c := by
      have := not_lt.mp (show ¬ dist p.2 c < 3*r from hz)
      linarith
    have he : (h.1 : ℂ → ℝ) =ᶠ[𝓝 p.2] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hz']
        with z hdist
      exact (bump c r hr).zero_of_le_dist hdist.le
    rw [grad_trial _ _ _ hp, he.gradient_eq, gradient_fun_const, smul_zero]
  · intro hn
    have hd (x : ℝ) : |deriv sat x| ≤ |D| := by
      rw [show sat = (fun x => 1 - capBump x) from rfl, deriv_const_sub]
      exact (abs_neg _).le.trans ((hD x).trans (le_abs_self _))
    have hg (x : ℂ) : ‖gradient (unitB : ℂ → ℝ) x‖ ≤ |G| := by
      rw [gradient, (InnerProductSpace.toDual ℝ ℂ).symm.norm_map]
      exact (hG x).trans (le_abs_self _)
    have hab : |p.1.stat h.1 - h.1 p.2| ≤ 2*n := by
      rw [abs_le]
      have hz := (bump c r hr).le_one (x := p.2)
      have hz0 := (bump c r hr).nonneg (x := p.2)
      change (h.1 p.2) ≤ 1 at hz
      change 0 ≤ h.1 p.2 at hz0
      change 1 ≤ n at hn
      change p.1.stat h.1 ≤ n at hsn
      constructor <;> linarith
    rw [grad_trial _ _ _ hp, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
      scaled_gradient _ hr]
    calc
      _ ≤ |D| * (2 * (2*n)) * (r⁻¹ * |G|) := by
        apply mul_le_mul _ (mul_le_mul_of_nonneg_left (hg _) (by positivity)) (by positivity) (by positivity)
        exact mul_le_mul (hd _) (mul_le_mul_of_nonneg_left hab (by norm_num)) (by positivity) (abs_nonneg D)
      _ = _ := by ring

private def crowded (B : Set ℂ) (ξ : Conf) : ℝ≥0∞ :=
  if 1 < ξ.toMeasure B then (ξ.toMeasure B)^2 else 0

private theorem crowded_mul_le {B : Set ℂ} (hm : MeasurableSet B) (hb : Bornology.IsBounded B)
    (ξ : Conf) : crowded B ξ * ξ.toMeasure B ≤ 4 * facCount 2 B ξ + facCount 3 B ξ := by
  obtain ⟨n,hn⟩ := ξ.count_nat B hm hb
  rw [crowded, facCount_eq hn, facCount_eq hn, hn]
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ n =>
      have h : 1 < ((n+2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 < n+2)
      simp only [h, ite_true]
      exact_mod_cast (show (n+2)^2*(n+2) ≤ 4*(n+2).descFactorial 2 + (n+2).descFactorial 3 by
        simp [Nat.descFactorial_succ]
        nlinarith)

private theorem trial_value_bound (c : ℂ) {r : ℝ} (hr : 0 < r) (ξ : Conf) :
    ‖trial c r hr ξ‖ₑ ^ 2 ≤ facCount 2 (ball c (3*r)) ξ := by
  let B := ball c (3*r)
  obtain ⟨k,hk⟩ := ξ.count_nat B measurableSet_ball isBounded_ball
  obtain ⟨hs, hsn, ht, hts⟩ := bump_stat_bounds ξ c hr
  change _ ≤ (ξ.toMeasure B).toReal at hsn
  rw [hk, ENNReal.toReal_natCast] at hsn
  rw [facCount_eq hk]
  by_cases hh : k ≤ 1
  · have h1 : ξ.stat (test c r hr).1 ≤ 1 := hsn.trans (by exact_mod_cast hh)
    have ha : |pairStat (test c r hr) ξ| ≤ 1 := by
      rw [abs_le]
      dsimp [pairStat]
      constructor <;> nlinarith [mul_nonneg hs (sub_nonneg.mpr h1)]
    simp [trial, (sat_flat ha).1]
  · have h1 : |trial c r hr ξ| ≤ 1 := by
      rw [trial, sat, abs_of_nonneg (sub_nonneg.mpr capBump.le_one)]
      linarith [capBump.nonneg (x := pairStat (test c r hr) ξ)]
    have h2 : 1 ≤ k.descFactorial 2 := by
      simp [Nat.descFactorial_succ]
      exact Nat.one_le_of_lt (Nat.mul_pos (by omega) (by omega))
    calc
      _ ≤ (1:ℝ≥0∞)^2 := by
        gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal h1
      _ ≤ _ := by simpa using (show (1:ℝ≥0∞) ≤ (k.descFactorial 2 : ℝ≥0∞) by exact_mod_cast h2)

private theorem trial_lintegrals :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ c : ℂ, ∀ r : ℝ, ∀ hr : 0 < r,
    let f := trial c r hr
    (∫⁻ ξ, ‖f ξ‖ₑ ^ 2 ∂mu) ≤ ENNReal.ofReal (4*(3*r)^6) ∧
    (∫⁻ p, ‖particleGrad f p‖ₑ ^ 2 ∂particleMeasure mu) ≤
      ENNReal.ofReal ((A/r)^2 * (17*(3*r)^6)) := by
  classical
  obtain ⟨A,hA,h⟩ := trial_cost_constants
  refine ⟨A,hA,?_⟩
  intro c r hr
  let B := ball c (3*r)
  let d := ENNReal.ofReal ((A/r)^2)
  have hr' : 0 ≤ 3*r := by positivity
  have hm : Measurable (crowded B) :=
    (measurable_count measurableSet_ball |>.pow_const 2).ite
      (measurableSet_lt measurable_const (measurable_count measurableSet_ball)) measurable_const
  refine ⟨(lintegral_mono (trial_value_bound c hr)).trans (factorial_two_ball_le _ hr'), ?_⟩
  let maj (p : Conf × ℂ) := d * B.indicator (fun _ => crowded B p.1) p.2
  have hmaj : Measurable maj := by
    change Measurable fun p : Conf × ℂ => d * (if p.2 ∈ B then crowded B p.1 else 0)
    exact measurable_const.mul ((hm.comp measurable_fst).ite (measurable_snd measurableSet_ball) measurable_const)
  have hpt : ∀ᵐ p ∂particleMeasure mu, ‖particleGrad (trial c r hr) p‖ₑ ^ 2 ≤ maj p := by
    filter_upwards [move_zero_ae] with p hp
    obtain ⟨_, hz, hout, hnorm⟩ := h c r hr p hp
    by_cases hb : p.2 ∈ B
    · dsimp only [maj]
      rw [indicator_of_mem hb]
      by_cases hc : 1 < p.1.toMeasure B
      · have ht := p.1.lt_top_of_bounded (s := B) isBounded_ball
        have hn : 1 ≤ (p.1.toMeasure B).toReal := by simpa using ENNReal.toReal_mono ht.ne hc.le
        simp only [crowded, hc, ite_true]
        rw [← ENNReal.ofReal_toReal ht.ne, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hnorm hn) 2
      · have hn : (p.1.toMeasure B).toReal ≤ 1 := by simpa using ENNReal.toReal_mono (by simp) (le_of_not_gt hc)
        rw [(hz hn).2]
        simp
    · dsimp only [maj]
      rw [indicator_of_notMem hb, hout hb]
      simp
  apply (lintegral_mono_ae hpt).trans
  rw [particleMeasure, Measure.lintegral_compProd hmaj]
  calc
    _ = d * ∫⁻ ξ, crowded B ξ * ξ.toMeasure B ∂mu := by
      rw [← lintegral_const_mul d (show Measurable (fun ξ : Conf => crowded B ξ * ξ.toMeasure B) from hm.mul (measurable_count measurableSet_ball))]
      apply lintegral_congr
      intro ξ
      change ∫⁻ z, d * B.indicator (fun _ => crowded B ξ) z ∂ξ.toMeasure = _
      rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_ball),
        lintegral_indicator measurableSet_ball, setLIntegral_const]
    _ ≤ d * (4 * ∫⁻ ξ, facCount 2 B ξ ∂mu + ∫⁻ ξ, facCount 3 B ξ ∂mu) := by
      gcongr
      rw [← lintegral_const_mul _ (measurable_facCount 2 measurableSet_ball),
        ← lintegral_add_left (show Measurable (fun ξ : Conf => 4 * facCount 2 B ξ) from measurable_const.mul (measurable_facCount 2 measurableSet_ball))]
      exact lintegral_mono (crowded_mul_le measurableSet_ball isBounded_ball)
    _ ≤ d * (4 * ENNReal.ofReal (4*(3*r)^6) + ENNReal.ofReal ((3*r)^6)) := by
      gcongr
      · exact factorial_two_ball_le c hr'
      · exact factorial_three_ball_le c hr'
    _ = _ := by
      change ENNReal.ofReal _ * _ = _
      rw [show (4:ℝ≥0∞) = ENNReal.ofReal (4:ℝ) by norm_num, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      ring


private theorem memLp_of_sq_bound {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {ν : Measure X} {f : X → Y} (hm : AEStronglyMeasurable f ν) {M : ℝ}
    (hb : (∫⁻ x, ‖f x‖ₑ^2 ∂ν) ≤ ENNReal.ofReal M) : MemLp f 2 ν := by
  rw [memLp_two_iff_integrable_sq_norm hm, Integrable,
    hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact ⟨(hm.norm.aemeasurable.pow_const 2).aestronglyMeasurable, hb.trans_lt ENNReal.ofReal_lt_top⟩

private theorem lp_sq_bound {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {ν : Measure X} {f : X → Y} (hf : MemLp f 2 ν) {M : ℝ} (hM : 0 ≤ M)
    (hb : (∫⁻ x, ‖f x‖ₑ^2 ∂ν) ≤ ENNReal.ofReal M) : ‖hf.toLp f‖^2 ≤ M := by
  apply (ENNReal.ofReal_le_ofReal_iff hM).mp
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← Ginibre.Static.lintegral_enorm_sq_Lp]
  exact (le_of_eq (lintegral_congr_ae ((MemLp.coeFn_toLp hf).mono fun x hx => by rw [hx]))).trans hb

private def level (c : ℂ) (r : ℝ) (hr : 0 < r) : Set Conf :=
  {ξ | 2 ≤ pairStat (test c r hr) ξ}

/-- The local ordered-pair trial lies in the ordinary finite-energy core.
The two estimates are given before summation over the grid. -/
theorem exists_pair_majorants :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ c : ℂ, ∀ r : ℝ, ∀ hr : 0 < r,
    ∃ f : D0Subtype mu, (∀ ξ, f.1 ξ = trial c r hr ξ) ∧
      ‖i (coreEmbed f)‖^2 ≤ 4*(3*r)^6 ∧
      E (coreEmbed f) (coreEmbed f) ≤ (1/2:ℝ)*(A/r)^2*(17*(3*r)^6) := by
  obtain ⟨A,hA,h⟩ := trial_lintegrals
  refine ⟨A,hA,?_⟩
  intro c r hr
  obtain ⟨hv,hg⟩ := h c r hr
  have hc := trial_core c hr
  let f : D0Subtype mu := ⟨trial c r hr, hc, memLp_of_sq_bound hc.1.aestronglyMeasurable hv,
    memLp_of_sq_bound (particleGrad_measurable hc).aestronglyMeasurable hg⟩
  refine ⟨f, fun _ => rfl, ?_, ?_⟩
  · rw [i_coreEmbed]
    exact lp_sq_bound f.2.2.1 (by positivity) hv
  · rw [E_apply, grad_coreEmbed, real_inner_self_eq_norm_sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (lp_sq_bound f.2.2.2 (by positivity) hg) (by norm_num)

private theorem cell_cap :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℂ, ∀ r : ℝ, ∀ hr : 0 < r, r ≤ 2 →
      ginForm.cap (level c r hr) ≤ ENNReal.ofReal (C*r^4) := by
  obtain ⟨A,hA,h⟩ := exists_pair_majorants
  refine ⟨(16 + 17*A^2)*3^6, by positivity, ?_⟩
  intro c r hr hr2
  obtain ⟨f,hf,hv,hg⟩ := h c r hr
  let O := {ξ | (3/2:ℝ) < pairStat (test c r hr) ξ}
  have ho : IsOpen O := isOpen_lt continuous_const (pair_continuous _)
  have hs : level c r hr ⊆ O := fun ξ hx => (by norm_num : (3/2:ℝ) < 2).trans_le hx
  have had : coreEmbed f ∈ ginForm.admissible O := by
    change ∀ᵐ ξ ∂mu, ξ ∈ O → 1 ≤ i (coreEmbed f) ξ
    rw [i_coreEmbed]
    filter_upwards [MemLp.coeFn_toLp f.2.2.1] with ξ he
    intro hx
    change (3/2:ℝ) < _ at hx
    rw [show (value f) ξ = f.1 ξ from he, hf]
    change 1 ≤ 1 - capBump _
    rw [capBump.zero_of_le_dist (by
      change 3/2 ≤ dist _ (0:ℝ)
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      exact hx.le)]
    simp
  apply ((ginForm.cap_le_capOpen ho hs).trans (ginForm.capOpen_le had)).trans
  apply ENNReal.ofReal_le_ofReal
  rw [ginForm.graph_norm_sq]
  apply (add_le_add hv hg).trans
  have hr4 : r^2 ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr2) (show 0 ≤ 2+r by positivity)]
  calc
    _ = (4*r^2 + 17/2*A^2) * 3^6 * r^4 := by field_simp
    _ ≤ _ := by gcongr <;> nlinarith [sq_nonneg A]

open GinibreLimit.Simple

def meshRadius (n : ℕ) : ℝ := 2 / ((n:ℝ)+1)
theorem meshRadius_pos (n : ℕ) : 0 < meshRadius n := by unfold meshRadius; positivity
/-- At mesh radius ε = 2/(n+1), the sum of the squared value norms is O_R(ε⁴)
and the sum of the ordinary energies is O_R(ε²) on the grid covering the R-box. -/
theorem grid_pair_budget (R : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
    let r := meshRadius n
    ∃ f : ℤ × ℤ → D0Subtype mu,
      (∀ p ξ, (f p).1 ξ = trial (gridPt n p) r (meshRadius_pos n) ξ) ∧
      (∑ p ∈ gridIdx R n, ‖i (coreEmbed (f p))‖^2) ≤ K*r^4 ∧
      (∑ p ∈ gridIdx R n, E (coreEmbed (f p)) (coreEmbed (f p))) ≤ K*r^2 := by
  classical
  obtain ⟨A,hA,h⟩ := exists_pair_majorants
  let D : ℝ := 4*(2*(R:ℝ)+1)^2
  let J : ℝ := (4+17*A^2)*3^6
  refine ⟨D*J, by dsimp [D,J]; positivity, ?_⟩
  intro n
  let r := meshRadius n
  have hr : 0 < r := meshRadius_pos n
  choose f hf hv hg using fun p : ℤ × ℤ => h (gridPt n p) r hr
  have hc : ((gridIdx R n).card:ℝ) * r^2 ≤ D := by
    rw [card_gridIdx]
    push_cast
    have hh : 2*((R:ℝ)*((n:ℝ)+1))+1 ≤ (2*R+1)*((n:ℝ)+1) := by nlinarith [n.cast_nonneg (α:=ℝ)]
    calc
      _ ≤ ((2*(R:ℝ)+1)*((n:ℝ)+1))^2 * r^2 := by gcongr
      _ = D := by dsimp [r,meshRadius,D]; field_simp; ring
  have hv' (p) : ‖i (coreEmbed (f p))‖^2 ≤ r^2 * (J*r^4) := by
    apply (hv p).trans
    dsimp [J]
    nlinarith [mul_nonneg (sq_nonneg A) (pow_nonneg hr.le 6)]
  have hg' (p) : E (coreEmbed (f p)) (coreEmbed (f p)) ≤ r^2 * (J*r^2) := by
    apply (hg p).trans
    calc
      _ = (17/2 * A^2 * 3^6)*r^4 := by field_simp
      _ ≤ _ := by dsimp [J]; nlinarith [mul_nonneg (sq_nonneg A) (pow_nonneg hr.le 4), pow_nonneg hr.le 4]
  have hsum (j : ℕ) : (∑ _p ∈ gridIdx R n, r^2 * (J*r^j)) ≤ D*J*r^j := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_assoc D J]
    exact mul_le_mul_of_nonneg_right hc (by dsimp [J]; positivity)
  refine ⟨f,hf,(Finset.sum_le_sum fun p _ => hv' p).trans (hsum 4),
    (Finset.sum_le_sum fun p _ => hg' p).trans (hsum 2)⟩

private def collisionHull (R : ℕ) : Set Conf :=
  ⋂ n : ℕ, ⋃ p ∈ gridIdx R n, level (gridPt n p) (meshRadius n) (meshRadius_pos n)

private theorem hull_closed (R : ℕ) : IsClosed (collisionHull R) :=
  isClosed_iInter fun n => (gridIdx R n).finite_toSet.isClosed_biUnion
    (fun _ _ => isClosed_le continuous_const (pair_continuous _))

private theorem nonsimple_subset : {ξ : Conf | ¬simple ξ} ⊆ ⋃ R : ℕ, collisionHull R := by
  classical
  intro ξ hx
  obtain ⟨z,hz⟩ : ∃ z, 1 < mult ξ z := by simpa [simple] using hx
  obtain ⟨R,hR⟩ := exists_nat_ge (max |z.re| |z.im|)
  apply mem_iUnion.mpr
  refine ⟨R, mem_iInter.mpr fun n => ?_⟩
  have hdiag : ((fun _ : Fin 2 => z), ξ) ∈ diagBox R :=
    ⟨rfl, (le_max_left _ _).trans hR, (le_max_right _ _).trans hR⟩
  obtain ⟨p,hp,hball⟩ := mem_iUnion₂.mp (diagBox_subset R n hdiag)
  refine mem_iUnion₂.mpr ⟨p,hp,?_⟩
  let c := gridPt n p
  let h := test c (meshRadius n) (meshRadius_pos n)
  have h₁ : h.1 z = 1 := (bump c _ _).one_of_mem_closedBall (ball_subset_closedBall (hball 0))
  have hcount := measure_le_stat ξ (f := h.1) (isCompact_singleton (x := z))
    (fun _ => ⟨(bump c _ _).nonneg,(bump c _ _).le_one⟩)
    (fun w hw => by simpa [mem_singleton_iff.mp hw] using h₁)
  rw [← mult_cast, ENNReal.toReal_natCast] at hcount
  have ht : (2:ℝ) ≤ ξ.stat h.1 := (by exact_mod_cast hz : (2:ℝ) ≤ mult ξ z) |>.trans hcount
  have h2 := (bump_stat_bounds ξ c (meshRadius_pos n)).2.2.2
  change 2 ≤ (ξ.stat h.1)^2 - ξ.stat (sqTest h).1
  change ξ.stat (sqTest h).1 ≤ ξ.stat h.1 at h2
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ ξ.stat h.1 + 1 by linarith)]

private theorem cap_hull (R : ℕ) : ginForm.cap (collisionHull R) = 0 := by
  classical
  obtain ⟨C,hC,h⟩ := cell_cap
  let B : ℝ := 16*C*(2*(R:ℝ)+1)^2
  have hb (n : ℕ) : ginForm.cap (collisionHull R) ≤ ENNReal.ofReal (B / (((n:ℝ)+1)^2)) := by
    let ℓ (p : ℤ × ℤ) := level (gridPt n p) (meshRadius n) (meshRadius_pos n)
    have hs : collisionHull R ⊆ ⋃ p ∈ gridIdx R n, ℓ p := iInter_subset _ n
    have hn : 0 < (n:ℝ)+1 := by positivity
    have hrad : meshRadius n ≤ 2 := by rw [meshRadius, div_le_iff₀ hn]; linarith [n.cast_nonneg (α:=ℝ)]
    calc
      _ ≤ ginForm.cap (⋃ p ∈ gridIdx R n, ℓ p) := ginForm.cap_mono hs
      _ ≤ ∑ p ∈ gridIdx R n, ginForm.cap (ℓ p) :=
        measure_biUnion_finset_le (μ := ginForm.capacityOuterMeasure ginForm_isDirichlet) _ _
      _ ≤ ∑ _p ∈ gridIdx R n, ENNReal.ofReal (C * meshRadius n ^ 4) :=
        Finset.sum_le_sum fun _ _ => h _ _ _ hrad
      _ = ENNReal.ofReal (((gridIdx R n).card:ℝ) * (C * meshRadius n ^ 4)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [card_gridIdx]
        push_cast
        have he : 2*((R:ℝ)*((n:ℝ)+1))+1 ≤ (2*R+1)*((n:ℝ)+1) := by nlinarith [n.cast_nonneg (α:=ℝ)]
        calc
          _ ≤ ((2*(R:ℝ)+1)*((n:ℝ)+1))^2 * (C*meshRadius n^4) := by gcongr
          _ = _ := by dsimp [B,meshRadius]; field_simp; ring
  have hl : Tendsto (fun n : ℕ => B / (((n:ℝ)+1)^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact le_antisymm (ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal hl) hb) zero_le

theorem cap_nonsimple_eq_zero : ginForm.cap {ξ : Conf | ¬simple ξ} = 0 :=
  measure_mono_null (μ := ginForm.capacityOuterMeasure ginForm_isDirichlet) nonsimple_subset
    (measure_iUnion_null cap_hull)

theorem cap_compl_Ssi : ginForm.cap Ssiᶜ = 0 := by
  apply measure_mono_null (μ := ginForm.capacityOuterMeasure ginForm_isDirichlet) _
    (measure_union_null (μ := ginForm.capacityOuterMeasure ginForm_isDirichlet)
      cap_nonsimple_eq_zero cap_finite_eq_zero)
  intro ξ hx
  exact not_and_or.mp hx

private theorem ae_avoids_closed {K : Set Conf} (hK : IsClosed K) (hc : ginForm.cap K = 0) :
    ∀ᵐ w : C(ℝ≥0, Conf) ∂mu.bind GinConfKernel.P, ∀ t, w t ∉ K := by
  obtain ⟨Y, hYK, hYm, hYcap, hstay⟩ := GinConfKernel.P_canRefineGood Kᶜ hK.measurableSet.compl
    (by simpa using hc)
  have hY : ∀ᵐ ξ ∂mu, ξ ∈ Y := mem_ae_iff.mpr (le_antisymm ((ginForm.measure_le_cap _).trans_eq hYcap) zero_le)
  have hwin (n : ℕ) : ∀ᵐ w : C(ℝ≥0, Conf) ∂mu.bind GinConfKernel.P,
      MapsTo w (Icc 0 (n : ℝ≥0)) Kᶜ := by
    let A := {w : C(ℝ≥0,Conf) | MapsTo w (Icc 0 (n:ℝ≥0)) Kᶜ}
    have hm : MeasurableSet A := (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hK.isOpen_compl).measurableSet
    change A ∈ ae _
    rw [mem_ae_iff, Measure.bind_apply hm.compl GinConfKernel.P.measurable.aemeasurable]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hY] with ξ hξ
    apply mem_ae_iff.mp
    filter_upwards [hstay ξ hξ] with w hw
    exact fun t _ => hYK (hw.2 t)
  filter_upwards [ae_all_iff.mpr hwin] with w hw t
  obtain ⟨n,hn⟩ := exists_nat_ge t
  exact hw n ⟨bot_le, hn⟩

/-- Simultaneous in all real times, under the stationary mixture of the fixed dB3 process. -/
theorem ae_allTime_Ssi :
    ∀ᵐ w : C(ℝ≥0, Conf) ∂mu.bind GinConfKernel.P, ∀ t : ℝ≥0, w t ∈ Ssi := by
  have hc (k : ℕ) : ginForm.cap {ξ : Conf | ξ.toMeasure univ ≤ k} = 0 :=
    measure_mono_null (μ := ginForm.capacityOuterMeasure ginForm_isDirichlet)
      (fun ξ (hξ : ξ.toMeasure univ ≤ k) => ne_top_of_le_ne_top (by simp) hξ) cap_finite_eq_zero
  have hf (k : ℕ) := ae_avoids_closed ((lowerSemicontinuous_count_open (U := (univ : Set ℂ))
    isOpen_univ).isClosed_preimage (k : ℝ≥0∞)) (hc k)
  filter_upwards [ae_all_iff.mpr hf, ae_all_iff.mpr (fun R => ae_avoids_closed (hull_closed R) (cap_hull R))]
    with w hfin hsimple t
  constructor
  · by_contra h
    obtain ⟨R,hR⟩ := mem_iUnion.mp (nonsimple_subset (show w t ∈ {ξ | ¬simple ξ} from h))
    exact hsimple R t hR
  · by_contra h
    obtain ⟨k,hk⟩ := exists_nat_gt ((w t).toMeasure univ).toReal
    apply hfin k t
    exact ((ENNReal.le_ofReal_iff_toReal_le h (by positivity)).mpr hk.le).trans_eq (by simp)

end Ginibre.Dyn.NonCollisionCap
