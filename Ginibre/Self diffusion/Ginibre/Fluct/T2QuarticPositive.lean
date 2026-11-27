import Ginibre.Fluct.T2WeakCorrection
import Ginibre.Fluct.PalmFactorialCore

/-! Static reductions for the sign of the quartic coefficient of the
normalized physical tilted mode. -/

noncomputable section

namespace Ginibre.Fluct.T2

open Ginibre.Fluct.T2.Core
open Ginibre.ConfSpace
open Filter MeasureTheory Set
open scoped ENNReal Topology RealInnerProductSpace

/-- The unique centered Poisson solution in direction one. -/
def quarticCorrector : D :=
  (mode_poisson_of_intrinsic Palm.p5Targets_holds.1 1).exists.choose

theorem quarticCorrector_poisson : Poisson 1 quarticCorrector :=
  (mode_poisson_of_intrinsic Palm.p5Targets_holds.1 1).exists.choose_spec

theorem eq_quarticCorrector {u : D} (hu : Poisson 1 u) : u = quarticCorrector := by
  obtain ⟨v, _, huniq⟩ := mode_poisson_of_intrinsic Palm.p5Targets_holds.1 1
  exact (huniq u hu).trans (huniq _ quarticCorrector_poisson).symm

private theorem energy_left_zero {h : D} (hh : RF.energy h h = 0) (j : D) :
    RF.energy h j = 0 := by
  change (1 / 2 : ℝ) * (inner ℝ (common h) (common h) + inner ℝ (occ h) (occ h)) = 0 at hh
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
  have hc : ‖common h‖ = 0 := by nlinarith [sq_nonneg ‖occ h‖]
  have ho : ‖occ h‖ = 0 := by nlinarith [sq_nonneg ‖common h‖]
  change (1 / 2 : ℝ) * (inner ℝ (common h) (common j) + inner ℝ (occ h) (occ j)) = 0
  simp [norm_eq_zero.mp hc, norm_eq_zero.mp ho]

private theorem energy_continuous_left (h : D) : Continuous (fun j => RF.energy h j) := by
  have he (j : D) : RF.energy h j = inner ℝ h j - inner ℝ (RF.incl h) (RF.incl j) := by
    rw [RF.graph_inner h j]
    ring
  simp_rw [he]
  exact (continuous_const.inner continuous_id).sub (continuous_const.inner RF.incl.continuous)

private theorem static_rate_iff {L : ModeData} {u u₂ h : D} (hs : H3Static L u u₂ h) :
    L.K = 0 ↔ (rateDensity 1 u =ᵐ[ν] fun _ => d) := by
  constructor
  · intro hz
    have hh : RF.energy h h = 0 := hs.2.2.1.symm.trans hz
    have hr : ∀ᵐ η ∂ν, rateDensity 1 u η - d = 0 := by
      apply ginInf_determiningTests (fun η => rateDensity 1 u η - d)
        ((densityPinAll 1 u).2.1.sub (integrable_const d))
      intro j hj
      have hw := hs.2.2.2 j hj
      rw [energy_left_zero hh j, mul_zero] at hw
      linarith
    exact hr.mono fun _ hη => sub_eq_zero.mp hη
  · intro hr
    have hc : IsClosed {j : D | RF.energy h j = 0} :=
      isClosed_eq (energy_continuous_left h) continuous_const
    have hsub : {j : D | ∃ f : Conf → ℝ, f ∈ Ginibre.Core.Csector ∧
        (∃ B : ℝ, ∀ η, |f η| ≤ B) ∧ RF.incl j =ᵐ[ν] f} ⊆
        {j : D | RF.energy h j = 0} := by
      rintro j ⟨f, _, ⟨B, hB⟩, he⟩
      have hw := hs.2.2.2 j ⟨B, he.mono fun η hη => hη ▸ hB η⟩
      have hz : (∫ η, (rateDensity 1 u η - d) * RF.incl j η ∂ν) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hr] with η hη
        simp [hη]
      change RF.energy h j = 0
      linarith
    have hfull := closure_minimal hsub hc
    rw [Palm.dense_bounded_sector.closure_eq] at hfull
    exact hs.2.2.1.trans (hfull (mem_univ h))

/-- The accepted static audit makes the pinned coefficient a nonnegative energy. -/
theorem tiltedSchurK_nonneg : 0 ≤ tiltedSchurK Palm.p5Targets_holds.1 := by
  obtain ⟨L, u, hF2, _, u₂, h, _, hs, _⟩ := ginInf_staticAudit_unconditional
  rw [← (tilted_F2_coefficient_pin Palm.p5Targets_holds.1 hF2).1, hs.2.2.1]
  exact RF.nonneg h

/-- Vanishing of the actual quartic coefficient is equivalent to an a.e.
constant clock rate at the pinned centered corrector. -/
theorem tiltedSchurK_zero_iff_rate_const :
    tiltedSchurK Palm.p5Targets_holds.1 = 0 ↔
      (rateDensity 1 quarticCorrector =ᵐ[ν] fun _ => d) := by
  obtain ⟨L, u, hF2, _, u₂, h, _, hs, _⟩ := ginInf_staticAudit_unconditional
  rw [← (tilted_F2_coefficient_pin Palm.p5Targets_holds.1 hF2).1,
    ← eq_quarticCorrector hF2.1]
  exact static_rate_iff hs

/-- Direct reduction of strict positivity to nonconstancy of the actual rate. -/
theorem tiltedSchurK_pos_of_rate_nonconst {u : D} (hu : Poisson 1 u)
    (hn : ¬ (rateDensity 1 u =ᵐ[ν] fun _ => d)) :
    0 < tiltedSchurK Palm.p5Targets_holds.1 := by
  rw [eq_quarticCorrector hu] at hn
  exact lt_of_le_of_ne tiltedSchurK_nonneg
    (Ne.symm fun hz => hn (tiltedSchurK_zero_iff_rate_const.mp hz))

/-- The remaining strictness target for the independent proof route. -/
def PinnedRateNonconstant : Prop :=
  ¬ (rateDensity 1 quarticCorrector =ᵐ[ν] fun _ => d)

/-- The scalar target and the pinned-rate target are equivalent. -/
theorem tiltedSchurK_pos_iff_rate_nonconst :
    0 < tiltedSchurK Palm.p5Targets_holds.1 ↔ PinnedRateNonconstant :=
  ⟨fun h hr => h.ne' (tiltedSchurK_zero_iff_rate_const.mpr hr),
    tiltedSchurK_pos_of_rate_nonconst quarticCorrector_poisson⟩

/-- At a constant rate, every typical configuration has a strictly positive
real directional component of the common derivative. -/
theorem common_re_lower_of_rate_const {u : D}
    (hr : rateDensity 1 u =ᵐ[ν] fun _ => d) :
    ∀ᵐ η ∂ν, 1 - Real.sqrt d ≤ (common u η).re := by
  filter_upwards [hr] with η hη
  have hbound : ‖(1 : ℂ) - common u η‖ ^ 2 ≤ d := by
    rw [← hη]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hn := Real.le_sqrt_of_sq_le hbound
  have hre := (Complex.re_le_norm ((1 : ℂ) - common u η)).trans hn
  simp only [Complex.sub_re, Complex.one_re] at hre
  linarith

theorem sqrt_diffusivity_lt_one : Real.sqrt d < 1 := by
  apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).2
  have h := Ginibre.Static.DS0.dCoef_le_41_47_uncond
  change d ≤ 41 / 47 at h
  norm_num
  linarith

/-- A positive-mass witness of a small common derivative suffices for the
pinned-rate obstruction. -/
theorem rate_nonconst_of_positive_mass_common_re
    (h : ν {η | (common quarticCorrector η).re < 1 - Real.sqrt d} ≠ 0) :
    PinnedRateNonconstant := by
  intro hr
  exact h (measure_eq_zero_iff_ae_notMem.mpr
    ((common_re_lower_of_rate_const hr).mono fun _ hη hbad => not_lt_of_ge hη hbad))


/-- The already proved mean identity and nonconstancy are equivalent to
positive Palm mass above the mean. -/
theorem rate_nonconst_iff_positive_mass_above_mean :
    PinnedRateNonconstant ↔ ν {η | d < rateDensity 1 quarticCorrector η} ≠ 0 := by
  constructor
  · intro hn hzero
    have hle : ∀ᵐ η ∂ν, rateDensity 1 quarticCorrector η ≤ d :=
      (measure_eq_zero_iff_ae_notMem.mp hzero).mono fun η hη => le_of_not_gt hη
    have hrate := (densityPinAll 1 quarticCorrector).2.1
    have hi := (integrable_const d).sub hrate
    have hI : (∫ η, d - rateDensity 1 quarticCorrector η ∂ν) = 0 := by
      rw [integral_sub (integrable_const d) hrate,
        (rateMean 1 quarticCorrector (by simp) quarticCorrector_poisson).2]
      simp
    have hz := (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun _ hη =>
      sub_nonneg.mpr hη) hi).mp hI
    exact hn (hz.mono fun _ hη => (sub_eq_zero.mp hη).symm)
  · intro hn hc
    exact hn (measure_eq_zero_iff_ae_notMem.mpr (hc.mono fun η hη => by
      show ¬ d < rateDensity 1 quarticCorrector η
      rw [hη]
      exact lt_irrefl d))

/-- A single nonzero centered-rate pairing with a bounded form test is
equivalent to positivity of the spectral coefficient. -/
theorem tiltedSchurK_pos_iff_test :
    0 < tiltedSchurK Palm.p5Targets_holds.1 ↔
      ∃ j : D, (∃ B : ℝ, ∀ᵐ η ∂ν, |RF.incl j η| ≤ B) ∧
        (∫ η, (rateDensity 1 quarticCorrector η - d) * RF.incl j η ∂ν) ≠ 0 := by
  rw [tiltedSchurK_pos_iff_rate_nonconst]
  constructor
  · intro hn
    by_contra! htest
    have hrate := (densityPinAll 1 quarticCorrector).2.1
    have hz := ginInf_determiningTests (fun η => rateDensity 1 quarticCorrector η - d)
      (hrate.sub (integrable_const d)) htest
    exact hn (hz.mono fun _ hη => sub_eq_zero.mp hη)
  · rintro ⟨j, _, htest⟩ hconst
    apply htest
    apply integral_eq_zero_of_ae
    filter_upwards [hconst] with η hη
    simp [hη]

/-- A constant rate would also uniformly bound the total occurrence-energy
density at the actual Poisson corrector. -/
theorem occEnergy_bound_of_rate_const {u : D}
    (hr : rateDensity 1 u =ᵐ[ν] fun _ => d) :
    ∀ᵐ η ∂ν, occEnergy u η ≤ ENNReal.ofReal d := by
  filter_upwards [hr, (densityPinAll 1 u).1] with η hη hfin
  have hw : (occEnergy u η).toReal ≤ d :=
    (le_add_of_nonneg_left (sq_nonneg ‖(1 : ℂ) - common u η‖)).trans (le_of_eq hη)
  rw [← ENNReal.ofReal_toReal hfin.ne]
  exact ENNReal.ofReal_le_ofReal hw


private theorem energy_pair_sq_le (h j : D) :
    RF.energy h j ^ 2 ≤ RF.energy h h * RF.energy j j := by
  let a := RF.energy h h
  let b := RF.energy h j
  let c := RF.energy j j
  by_cases hc : c = 0
  · have hz : RF.energy h j = 0 := (RF.energy_symm h j).trans (energy_left_zero hc h)
    rw [hz, show RF.energy j j = 0 from hc]
    simp
  · have hp : 0 < c := lt_of_le_of_ne (RF.nonneg j) (Ne.symm hc)
    have hn := RF.nonneg (c • h - b • j)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, RF.energy_symm j h] at hn
    change 0 ≤ c * (c * a - b * b) - b * (c * b - b * c) at hn
    change b^2 ≤ a*c
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ hp
    linear_combination hn

/-- A bounded test witnesses a quantitative lower bound on the same physical
quartic coefficient that occurs in the accepted weak correction. -/
theorem centered_rate_pair_sq_le (j : D) (hj : ∃ B : ℝ, ∀ᵐ η ∂ν, |RF.incl j η| ≤ B) :
    (∫ η, (rateDensity 1 quarticCorrector η - d) * RF.incl j η ∂ν) ^ 2 ≤
      4 * tiltedSchurK Palm.p5Targets_holds.1 * RF.energy j j := by
  obtain ⟨L, u, hF2, _, u₂, h, _, hs, _⟩ := ginInf_staticAudit_unconditional
  have hK := (tilted_F2_coefficient_pin Palm.p5Targets_holds.1 hF2).1
  have hr := hs.2.2.2 j hj
  rw [eq_quarticCorrector hF2.1] at hr
  have he : (∫ η, (rateDensity 1 quarticCorrector η - d) * RF.incl j η ∂ν) =
      -2 * RF.energy h j := by linarith
  rw [he, ← hK, hs.2.2.1]
  nlinarith [energy_pair_sq_le h j]

end Ginibre.Fluct.T2
