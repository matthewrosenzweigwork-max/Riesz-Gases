import Ginibre.Dyn.FormCalculus
import Ginibre.Dyn.UnmarkedFormAux
import Ginibre.Dyn.FormHyp
import Ginibre.Conf.CompactCaps
import Ginibre.Limit.ExpBound
import Ginibre.Limit.BadWeight
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! The 1-capacity and a compact form nest for the closed unmarked Ginibre form. -/

namespace Ginibre.Dyn.ConfFormNest

open Filter MeasureTheory Set Topology
open Ginibre.ConfSpace Ginibre.Dyn.UnmarkedCore Ginibre.Dyn.UnmarkedForm
open scoped ContDiff ENNReal NNReal CompactlySupported

noncomputable section

section Capacity

variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [AddCommMonoid D] [Module ℝ D]
variable (m : Measure X) (j : D → Lp ℝ 2 m) (e : D →ₗ[ℝ] D →ₗ[ℝ] ℝ)

/-- The 1-energy, including the squared value norm. -/
def energyOne (u : D) : ℝ := ‖j u‖ ^ 2 + e u u

/-- The open-set capacity formula (Fukushima–Oshima–Takeda (2.1.2)). -/
def capOpen (O : Set X) : ℝ≥0∞ :=
  ⨅ (u : D) (_ : ∀ᵐ x ∂m.restrict O, 1 ≤ j u x), ENNReal.ofReal (energyOne m j e u)

/-- Outer extension of the 1-capacity (Fukushima–Oshima–Takeda (2.1.3)). -/
def capacity (A : Set X) : ℝ≥0∞ :=
  ⨅ (O : Set X) (_ : IsOpen O) (_ : A ⊆ O), capOpen m j e O

omit [TopologicalSpace X] in
theorem capOpen_mono : Monotone (capOpen m j e) := by
  intro A B hAB
  refine le_iInf fun u => le_iInf fun hu => ?_
  exact iInf_le_of_le u (iInf_le_of_le (hu.filter_mono (ae_mono (Measure.restrict_mono hAB le_rfl)))
    le_rfl)

theorem capacity_eq_capOpen {O : Set X} (hO : IsOpen O) :
    capacity m j e O = capOpen m j e O := by
  apply le_antisymm
  · exact iInf_le_of_le O (iInf_le_of_le hO (iInf_le_of_le Subset.rfl le_rfl))
  · exact le_iInf fun _ => le_iInf fun _ => le_iInf fun h => capOpen_mono m j e h

theorem capacity_le_of_admissible {O : Set X} (hO : IsOpen O) (u : D)
    (hu : ∀ᵐ x ∂m.restrict O, 1 ≤ j u x) :
    capacity m j e O ≤ ENNReal.ofReal (energyOne m j e u) := by
  rw [capacity_eq_capOpen m j e hO]
  exact iInf_le_of_le u (iInf_le_of_le hu le_rfl)

end Capacity

/-- The 1-capacity for an energy on the unmarked form space with its pinned value map. -/
def Cap (e : FormSpace →ₗ[ℝ] FormSpace →ₗ[ℝ] ℝ) : Set Conf → ℝ≥0∞ := capacity mu i e

section Nest

variable {X D : Type*} [MeasurableSpace X] [NormedAddCommGroup D]
  [NormedSpace ℝ D] (m : Measure X) (j : D →L[ℝ] Lp ℝ 2 m)

/-- The part of the form domain with values zero almost everywhere off a closed set. -/
def supported (K : Set X) : Submodule ℝ D where
  carrier := {u | (⇑(j u)) =ᵐ[m.restrict Kᶜ] 0}
  zero_mem' := by
    change (⇑(j 0)) =ᵐ[m.restrict Kᶜ] 0
    rw [map_zero]
    exact (Lp.coeFn_zero ℝ 2 m).filter_mono (ae_mono Measure.restrict_le_self)
  add_mem' := by
    intro u v hu hv
    change (⇑(j (u + v))) =ᵐ[m.restrict Kᶜ] 0
    rw [map_add]
    filter_upwards [(Lp.coeFn_add (j u) (j v)).filter_mono
      (ae_mono (Measure.restrict_le_self : m.restrict Kᶜ ≤ m)), hu, hv] with x hx hux hvx
    rw [hx, Pi.add_apply, hux, hvx]
    exact add_zero _
  smul_mem' := by
    intro c u hu
    change (⇑(j (c • u))) =ᵐ[m.restrict Kᶜ] 0
    rw [map_smul]
    filter_upwards [(Lp.coeFn_smul c (j u)).filter_mono
      (ae_mono (Measure.restrict_le_self : m.restrict Kᶜ ≤ m)), hu] with x hx hux
    rw [hx, Pi.smul_apply, hux]
    exact smul_zero c

theorem supported_mono : Monotone (supported m j) := by
  intro A B hAB u hu
  change (⇑(j u)) =ᵐ[m.restrict Aᶜ] 0 at hu
  change (⇑(j u)) =ᵐ[m.restrict Bᶜ] 0
  exact hu.filter_mono (ae_mono (Measure.restrict_mono (compl_subset_compl.mpr hAB) le_rfl))

end Nest

/-- An increasing sequence of closed sets with supported-domain elements dense in the
1-energy topology. The definition uses the squared 1-energy of the approximation error. -/
def IsENest (e : FormSpace →ₗ[ℝ] FormSpace →ₗ[ℝ] ℝ) (K : ℕ → Set Conf) : Prop :=
  Monotone K ∧ (∀ n, IsClosed (K n)) ∧
    ∀ u : FormSpace, ∀ ε > (0 : ℝ), ∃ (n : ℕ) (v : FormSpace),
      v ∈ supported mu i (K n) ∧ energyOne mu i e (u - v) < ε

theorem isENest_iff_dense (K : ℕ → Set Conf) :
    IsENest E K ↔ Monotone K ∧ (∀ n, IsClosed (K n)) ∧
      Dense (⋃ n, (supported mu i (K n) : Set FormSpace)) := by
  have hs (u : FormSpace) : energyOne mu i E u = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_E1, E1, real_inner_self_eq_norm_sq]
    rfl
  unfold IsENest
  constructor
  · rintro ⟨hm, hc, hd⟩
    refine ⟨hm, hc, fun u => Metric.mem_closure_iff.2 fun ε hε => ?_⟩
    obtain ⟨n, v, hv, hvε⟩ := hd u (ε ^ 2) (sq_pos_of_pos hε)
    rw [hs] at hvε
    exact ⟨v, mem_iUnion.2 ⟨n, hv⟩, by
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 hvε⟩
  · rintro ⟨hm, hc, hd⟩
    refine ⟨hm, hc, fun u ε hε => ?_⟩
    obtain ⟨v, hv, hvε⟩ := Metric.mem_closure_iff.1 (hd u) (Real.sqrt ε) (Real.sqrt_pos.2 hε)
    obtain ⟨n, hn⟩ := mem_iUnion.1 hv
    refine ⟨n, v, hn, ?_⟩
    rw [hs, ← Real.sq_sqrt hε.le]
    apply (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2
    rw [dist_eq_norm] at hvε
    exact hvε

open private stat_mem_core particleGrad_stat memLp_particleGrad_stat continuous_grad from Ginibre.Dyn.UnmarkedDense

/-- Additive statistics of nonnegative smooth compactly supported tests are raw form trials. -/
def statisticCore (h : UnmarkedDense.Test) (hh : ∀ z, 0 ≤ h.1 z) : D0Subtype mu := by
  refine ⟨fun ξ => ξ.stat h.1, stat_mem_core h, ?_, memLp_particleGrad_stat h⟩
  let B := tsupport (h.1 : ℂ → ℝ)
  obtain ⟨C, hC⟩ := h.1.hasCompactSupport.exists_bound_of_continuous h.1.continuous
  have hB : IsCompact B := h.1.hasCompactSupport.isCompact
  have hM : MemLp (fun ξ : Conf => (ξ.toMeasure B).toReal) 2 mu :=
    (memLp_two_iff_integrable_sq_norm (((measurable_count hB.isClosed.measurableSet).ennreal_toReal).aestronglyMeasurable)).2 (by
      simpa only [Real.norm_eq_abs, sq_abs, GinibreLimit.law, mu] using
        GinibreLimit.integrable_count_pow_law none 2 hB.isClosed.measurableSet hB.isBounded)
  refine (hM.const_smul |C|).of_le (measurable_stat h.1).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  have hs : 0 ≤ ξ.stat h.1 := integral_nonneg hh
  rw [Real.norm_eq_abs, abs_of_nonneg hs, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
    abs_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  change (∫ z, h.1 z ∂ξ.toMeasure) ≤ |C| * (ξ.toMeasure B).toReal
  calc
    _ = ∫ z in B, h.1 z ∂ξ.toMeasure :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        fun z hz => Function.notMem_support.mp fun hs' => hz (subset_tsupport _ hs')).symm
    _ ≤ ∫ _ in B, |C| ∂ξ.toMeasure := by
      have : IsFiniteMeasure (ξ.toMeasure.restrict B) :=
        ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hB.measure_lt_top⟩
      exact integral_mono (ξ.integrable h.1).restrict (integrable_const _)
        fun z => (le_abs_self _).trans ((hC z).trans (le_abs_self _))
    _ = _ := by simp [Measure.real, mul_comm]

private theorem lintegral_stat_intensity {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ξ : Conf, ∫⁻ z, f z ∂ξ.toMeasure ∂mu) =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z, f z := by
  rw [← Measure.lintegral_bind measurable_toMeasure.aemeasurable hf.aemeasurable]
  change (∫⁻ z, f z ∂(GinibreLimit.ginInf : Measure Conf).bind Conf.toMeasure) = _
  rw [Ginibre.Limit.BadWeight.bind_ginInf_eq, lintegral_smul_measure, smul_eq_mul]

private theorem map_particleMeasure_snd :
    (particleMeasure mu).map Prod.snd =
      ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℂ) := by
  rw [← Ginibre.Limit.BadWeight.bind_ginInf_eq]
  ext S hS
  rw [Measure.map_apply measurable_snd hS, Measure.bind_apply hS measurable_toMeasure.aemeasurable,
    ← Set.univ_prod]
  rw [particleMeasure, Measure.compProd_apply_prod MeasurableSet.univ hS, Measure.restrict_univ]
  rfl

/-- Exact energy of a smooth additive statistic for the closed unmarked form. -/
theorem statistic_energy (h : UnmarkedDense.Test) (hh : ∀ z, 0 ≤ h.1 z) :
    let u := coreEmbed (statisticCore h hh)
    E u u = (Real.pi⁻¹ / 2) * ∫ z, ‖gradient (h.1 : ℂ → ℝ) z‖ ^ 2 := by
  dsimp only
  rw [E_coreEmbed, E0]
  have he (p : Conf × ℂ) :
      inner ℝ (particleGrad (statisticCore h hh).1 p) (particleGrad (statisticCore h hh).1 p) =
        ‖gradient (h.1 : ℂ → ℝ) p.2‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    change ‖particleGrad (fun ξ => ξ.stat h.1) p‖ ^ 2 = _
    rw [particleGrad_stat]
  simp_rw [he]
  have hg : Continuous fun z => ‖gradient (h.1 : ℂ → ℝ) z‖ ^ 2 := by
    exact (continuous_grad h).norm.pow 2
  rw [← integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable, map_particleMeasure_snd,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

open Ginibre.ConfSpace.Campbell

private def equalPair (A : Type*) : A ≃ {p : A × A // p.1 = p.2} where
  toFun u := ⟨(u,u), rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := by apply Subtype.ext; exact Prod.ext rfl p.2

private def unequalPair (A : Type*) : (Fin 2 ↪ A) ≃ {p : A × A // p.1 ≠ p.2} where
  toFun f := ⟨(f 0, f 1), fun h => (by decide : (0 : Fin 2) ≠ 1) (f.injective h)⟩
  invFun p := ⟨![p.1.1, p.1.2], by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (p.2 h).elim
    · exact (p.2 h.symm).elim
    · rfl⟩
  left_inv f := by ext j; fin_cases j <;> rfl
  right_inv p := by apply Subtype.ext; rfl

private theorem tsum_occ_sq (ξ : Conf) (f : ℂ → ℝ≥0∞) :
    (∫⁻ z, f z ∂ξ.toMeasure) ^ 2 =
      (∫⁻ z, f z ^ 2 ∂ξ.toMeasure) +
        ∑' j : Fin 2 ↪ Occ ξ, f (tuple ξ j 0) * f (tuple ξ j 1) := by
  classical
  let P (p : Occ ξ × Occ ξ) := p.1 = p.2
  let e := ((equalPair (Occ ξ)).sumCongr (unequalPair (Occ ξ))).trans (Equiv.sumCompl P)
  let g : Occ ξ × Occ ξ → ℝ≥0∞ := fun p => f p.1.1 * f p.2.1
  simp_rw [lintegral_eq_tsum_occ]
  calc
    _ = ∑' p, g p := by
      rw [ENNReal.tsum_prod', pow_two, ← ENNReal.tsum_mul_right]
      simp only [g, ENNReal.tsum_mul_left]
    _ = ∑' j, g (e j) := (e.tsum_eq g).symm
    _ = _ := by
      rw [ENNReal.summable.tsum_sum ENNReal.summable]
      simp [e, g, equalPair, unequalPair, tuple, P, pow_two, Equiv.sumCompl_apply_inl,
        Equiv.sumCompl_apply_inr]

private theorem lintegral_finTwo_mul (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : Fin 2 → ℂ, f (z 0) * f (z 1)) = (∫⁻ z, f z) ^ 2 := by
  let e : (Fin 2 → ℂ) ≃ᵐ ℂ × ℂ := MeasurableEquiv.finTwoArrow
  have he := (volume_preserving_finTwoArrow ℂ).lintegral_comp_emb
    e.measurableEmbedding (fun z : ℂ × ℂ => f z.1 * f z.2)
  change (∫⁻ z : Fin 2 → ℂ, f (z 0) * f (z 1)) = _ at he
  rw [he]
  change (∫⁻ z : ℂ × ℂ, f z.1 * f z.2 ∂(volume : Measure ℂ).prod volume) = _
  rw [lintegral_prod_mul hf.aemeasurable hf.aemeasurable, pow_two]

private theorem lintegral_stat_sq_le (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ξ : Conf, (∫⁻ z, f z ∂ξ.toMeasure) ^ 2 ∂mu) ≤
      ENNReal.ofReal Real.pi⁻¹ * (∫⁻ z, f z ^ 2) +
        (ENNReal.ofReal Real.pi⁻¹) ^ 2 * (∫⁻ z, f z) ^ 2 := by
  let F (z : Fin 2 → ℂ) := f (z 0) * f (z 1)
  have hF : Measurable F := (hf.comp (measurable_pi_apply 0)).mul (hf.comp (measurable_pi_apply 1))
  have hM : Measurable (fun ξ : Conf => ∫⁻ z, f z ^ 2 ∂ξ.toMeasure) :=
    (hf.pow_const 2).lintegral_kernel (κ := confKernel)
  simp_rw [tsum_occ_sq]
  rw [lintegral_add_left hM, lintegral_stat_intensity (hf.pow_const 2)]
  refine add_le_add_right ?_ _
  change (∫⁻ ξ, ∑' j : Fin 2 ↪ Occ ξ, F (tuple ξ j) ∂mu) ≤ _
  rw [GinibreLimit.lintegral_ordered_ginInf 2 hF]
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal Real.pi⁻¹ ^ 2 * F z := by
      apply lintegral_mono
      intro z
      change F z * GinibreLimit.ginibreDensity 2 z ≤ ENNReal.ofReal Real.pi⁻¹ ^ 2 * F z
      rw [mul_comm (F z)]
      have hρ : GinibreLimit.ginibreDensity 2 z ≤ ENNReal.ofReal Real.pi⁻¹ ^ 2 := by
        rw [← ENNReal.ofReal_pow (by positivity)]
        exact ENNReal.ofReal_le_ofReal (Ginibre.Dyn.formCorrelation_le 2 z)
      exact mul_le_mul_left hρ (F z)
    _ = _ := by rw [lintegral_const_mul _ hF, lintegral_finTwo_mul f hf]

/-- Sharp first/second factorial-majorant bound for the value norm of an additive statistic. -/
theorem statistic_value_norm_sq_le (h : UnmarkedDense.Test) (hh : ∀ z, 0 ≤ h.1 z) :
    ‖i (coreEmbed (statisticCore h hh))‖ ^ 2 ≤
      Real.pi⁻¹ * (∫ z, h.1 z ^ 2) + (Real.pi⁻¹) ^ 2 * (∫ z, h.1 z) ^ 2 := by
  let u := coreEmbed (statisticCore h hh)
  have hInt : Integrable (fun z => h.1 z) volume :=
    h.1.continuous.integrable_of_hasCompactSupport h.1.hasCompactSupport
  have hInt2 : Integrable (fun z => h.1 z ^ 2) volume := by
    simp only [pow_two]
    exact (h.1.continuous.mul h.1.continuous).integrable_of_hasCompactSupport
      h.1.hasCompactSupport.mul_right
  have hRhs : 0 ≤ Real.pi⁻¹ * (∫ z, h.1 z ^ 2) + (Real.pi⁻¹) ^ 2 * (∫ z, h.1 z) ^ 2 := by
    exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  apply (ENNReal.ofReal_le_ofReal_iff hRhs).1
  have he : ENNReal.ofReal (‖i u‖ ^ 2) =
      ∫⁻ ξ, ENNReal.ofReal (ξ.stat h.1) ^ 2 ∂mu := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← Ginibre.Static.lintegral_enorm_sq_Lp]
    have hv : (⇑(i u)) =ᵐ[mu] fun ξ => ξ.stat h.1 := by
      rw [show i u = value (statisticCore h hh) from i_coreEmbed _]
      exact MemLp.coeFn_toLp (statisticCore h hh).2.2.1
    apply lintegral_congr_ae
    filter_upwards [hv] with ξ hξ
    rw [hξ, ← ofReal_norm, Real.norm_of_nonneg (show 0 ≤ ξ.stat h.1 from integral_nonneg hh)]
  change ENNReal.ofReal (‖i u‖ ^ 2) ≤ _
  rw [he]
  simp_rw [Ginibre.Limit.BadWeight.ofReal_stat_eq _ _ hh]
  have h := lintegral_stat_sq_le (fun z => ENNReal.ofReal (h.1 z)) h.1.continuous.measurable.ennreal_ofReal
  simp_rw [← ENNReal.ofReal_pow (hh _)] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hh),
    ← ofReal_integral_eq_lintegral_ofReal hInt2 (Eventually.of_forall fun _ => sq_nonneg _),
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ Real.pi⁻¹),
    ← ENNReal.ofReal_pow (integral_nonneg hh), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  exact h

private def bump (j : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨(j : ℝ) + 1, (j : ℝ) + 2, by positivity, by linarith⟩

/-- Nonnegative planar test equal to one on the closed ball of radius j+1. -/
def capTest (j : ℕ) : UnmarkedDense.Test :=
  ⟨⟨⟨bump j, (bump j).continuous⟩, (bump j).hasCompactSupport⟩, (bump j).contDiff⟩

theorem capTest_nonneg (j : ℕ) (z : ℂ) : 0 ≤ (capTest j).1 z := (bump j).nonneg

theorem capTest_le_one (j : ℕ) (z : ℂ) : (capTest j).1 z ≤ 1 := (bump j).le_one

theorem capTest_eq_one (j : ℕ) {z : ℂ} (hz : z ∈ Metric.closedBall 0 ((j : ℝ) + 1)) :
    (capTest j).1 z = 1 := (bump j).one_of_mem_closedBall hz

theorem capTest_eq_zero (j : ℕ) {z : ℂ} (hz : z ∉ Metric.ball 0 ((j : ℝ) + 2)) :
    (capTest j).1 z = 0 := Function.notMem_support.mp fun h => hz ((bump j).support_eq ▸ h)

/-- The form-space representative of a cutoff count. -/
def countForm (j : ℕ) : FormSpace := coreEmbed (statisticCore (capTest j) (capTest_nonneg j))

theorem countForm_ae (j : ℕ) : (⇑(i (countForm j))) =ᵐ[mu] fun ξ => ξ.stat (capTest j).1 := by
  rw [countForm, i_coreEmbed]
  exact MemLp.coeFn_toLp (statisticCore (capTest j) (capTest_nonneg j)).2.2.1

theorem stat_nonneg (j : ℕ) (ξ : Conf) : 0 ≤ ξ.stat (capTest j).1 :=
  integral_nonneg (capTest_nonneg j)

theorem count_le_cutoff_stat (ξ : Conf) (j : ℕ) :
    ξ.toMeasure (CompactCaps.capBall j) ≤ ENNReal.ofReal (ξ.stat (capTest j).1) := by
  rw [Ginibre.Limit.BadWeight.ofReal_stat_eq ξ _ (capTest_nonneg j)]
  rw [← lintegral_indicator_one (s := CompactCaps.capBall j) Metric.isOpen_ball.measurableSet]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ CompactCaps.capBall j
  · rw [indicator_of_mem hz]
    change 1 ≤ ENNReal.ofReal ((capTest j).1 z)
    rw [capTest_eq_one j (Metric.ball_subset_closedBall hz), ENNReal.ofReal_one]
  · rw [indicator_of_notMem hz]
    exact bot_le

/-- The coefficient keeps the series absolutely summable in the form norm. -/
def capScale (j : ℕ) : ℝ := 2 ^ (j + 1) * (1 + ‖countForm j‖)

theorem capScale_pos (j : ℕ) : 0 < capScale j := by
  unfold capScale
  positivity

private def term (j : ℕ) : FormSpace := (capScale j)⁻¹ • countForm j

private theorem summable_norm_term : Summable (fun j => ‖term j‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ summable_geometric_two
  intro j
  rw [term, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (capScale_pos j)),
    ← div_eq_inv_mul, div_pow, one_pow, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ j),
    div_mul_eq_mul_div, div_le_iff₀ (capScale_pos j)]
  calc
    ‖countForm j‖ * (2 : ℝ) ^ j ≤ (1 + ‖countForm j‖) * 2 ^ j := by gcongr; linarith
    _ ≤ (1 + ‖countForm j‖) * 2 ^ (j + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ _)
    _ = _ := by rw [capScale, one_mul, mul_comm]

/-- The finite form-domain class obtained by summing the weighted count statistics. -/
def potential : FormSpace := ∑' j, term j

/-- The pointwise, extended-valued lower semicontinuous version of the sum. -/
def pointPotential (ξ : Conf) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal ((capScale j)⁻¹ * ξ.stat (capTest j).1)

theorem lowerSemicontinuous_pointPotential : LowerSemicontinuous pointPotential := by
  change LowerSemicontinuous (fun ξ : Conf => ∑' j, ENNReal.ofReal ((capScale j)⁻¹ * ξ.stat (capTest j).1))
  simp_rw [ENNReal.tsum_eq_iSup_nat]
  apply lowerSemicontinuous_iSup
  intro n
  apply Continuous.lowerSemicontinuous
  apply continuous_finsetSum
  intro j _
  exact ENNReal.continuous_ofReal.comp ((continuous_stat _).const_mul _)

theorem pointPotential_ae : ∀ᵐ ξ ∂mu,
    0 ≤ i potential ξ ∧ pointPotential ξ = ENNReal.ofReal (i potential ξ) := by
  have hs : Summable (fun j => ‖i (term j)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => i.le_opNorm (term j))
      (summable_norm_term.mul_left ‖i‖)
  have hfin : (∑' j, ‖i (term j)‖ₑ) ≠ ⊤ := by
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  have hmap : (∑' j, i (term j)) = i potential :=
    ((summable_norm_term.of_norm).hasSum.mapL i).tsum_eq
  have hvalues : ∀ᵐ ξ ∂mu, ∀ j, i (term j) ξ = (capScale j)⁻¹ * ξ.stat (capTest j).1 := by
    apply ae_all_iff.2
    intro j
    rw [term, map_smul]
    filter_upwards [Lp.coeFn_smul ((capScale j)⁻¹) (i (countForm j)), countForm_ae j]
      with ξ h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [Lp.hasSum_coeFn_tsum hfin, hvalues] with ξ hξ hv
  rw [hmap] at hξ
  simp only [hv] at hξ
  have hn (j : ℕ) : 0 ≤ (capScale j)⁻¹ * ξ.stat (capTest j).1 :=
    mul_nonneg (inv_nonneg.mpr (capScale_pos j).le) (stat_nonneg j ξ)
  refine ⟨hξ.tsum_eq ▸ tsum_nonneg hn, ?_⟩
  rw [pointPotential, ← ENNReal.ofReal_tsum_of_nonneg hn hξ.summable, hξ.tsum_eq]

/-- The positive level height for nest index n. -/
def levelHeight (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem radius_pos (n : ℕ) : 0 < levelHeight n := by unfold levelHeight; positivity

/-- Closed sublevels of the pointwise sum. Index zero uses threshold one. -/
def compactLevel (n : ℕ) : Set Conf := {ξ | pointPotential ξ ≤ ENNReal.ofReal (levelHeight n)}

theorem monotone_compactLevel : Monotone compactLevel := by
  intro n m hnm ξ hξ
  exact hξ.trans (ENNReal.ofReal_le_ofReal (by dsimp [levelHeight]; exact_mod_cast Nat.succ_le_succ hnm))

theorem isClosed_compactLevel (n : ℕ) : IsClosed (compactLevel n) :=
  lowerSemicontinuous_pointPotential.isClosed_preimage _

theorem count_cap_of_mem_compactLevel (n : ℕ) {ξ : Conf} (hξ : ξ ∈ compactLevel n) (j : ℕ) :
    ξ.toMeasure (CompactCaps.capBall j) ≤ (⌈levelHeight n * capScale j⌉₊ : ℝ≥0∞) := by
  have hbound : ENNReal.ofReal ((capScale j)⁻¹ * ξ.stat (capTest j).1) ≤
      ENNReal.ofReal (levelHeight n) := (ENNReal.le_tsum j).trans hξ
  have hs := (ENNReal.ofReal_le_ofReal_iff (radius_pos n).le).1 hbound
  have hc : ξ.stat (capTest j).1 ≤ levelHeight n * capScale j := by
    rw [← div_eq_inv_mul] at hs
    exact (div_le_iff₀ (capScale_pos j)).1 hs
  refine (count_le_cutoff_stat ξ j).trans (ENNReal.ofReal_le_ofReal hc) |>.trans ?_
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)

theorem isCompact_compactLevel (n : ℕ) : IsCompact (compactLevel n) :=
  (CompactCaps.isCompact_capped (fun j => ⌈levelHeight n * capScale j⌉₊)).of_isClosed_subset
    (isClosed_compactLevel n) (fun _ hξ j => count_cap_of_mem_compactLevel n hξ j)

theorem capacity_compactLevel_compl_le (n : ℕ) :
    Cap E (compactLevel n)ᶜ ≤ ENNReal.ofReal (‖potential‖ ^ 2 / levelHeight n ^ 2) := by
  let v : FormSpace := (levelHeight n)⁻¹ • potential
  have hv : ∀ᵐ ξ ∂mu.restrict (compactLevel n)ᶜ, 1 ≤ i v ξ := by
    apply (ae_restrict_iff' (isClosed_compactLevel n).measurableSet.compl).2
    have he : (⇑(i v)) =ᵐ[mu] (levelHeight n)⁻¹ • ⇑(i potential) := by
      dsimp [v]
      rw [map_smul]
      exact Lp.coeFn_smul _ _
    filter_upwards [pointPotential_ae, he] with ξ hξ hx hK
    have hp : ENNReal.ofReal (levelHeight n) < ENNReal.ofReal (i potential ξ) := by
      rw [← hξ.2]
      exact lt_of_not_ge hK
    rw [hx, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ (radius_pos n), one_mul]
    exact (lt_of_not_ge (fun hh => not_lt_of_ge (ENNReal.ofReal_le_ofReal hh) hp)).le
  refine (capacity_le_of_admissible mu i E (isClosed_compactLevel n).isOpen_compl v hv).trans_eq ?_
  congr 1
  calc
    energyOne mu i E v = ‖v‖ ^ 2 := by rw [norm_sq_eq_E1, E1, real_inner_self_eq_norm_sq]; rfl
    _ = _ := by
      simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (radius_pos n))]
      rw [← div_eq_inv_mul, div_pow]

theorem tendsto_capacity_compactLevel_compl :
    Tendsto (fun n => Cap E (compactLevel n)ᶜ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ : ℕ => (0 : ℝ≥0∞))
    (h := fun n => ENNReal.ofReal (‖potential‖ ^ 2 / levelHeight n ^ 2))
    tendsto_const_nhds ?_ (fun _ => bot_le) capacity_compactLevel_compl_le
  have h : Tendsto (fun n => 1 / levelHeight n) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := (ENNReal.continuous_ofReal.tendsto (‖potential‖ ^ 2 * (0 : ℝ) ^ 2)).comp
    ((h.pow 2).const_mul (‖potential‖ ^ 2))
  simpa only [Function.comp_def, one_div_pow, mul_one_div, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, ENNReal.ofReal_zero] using ht

open private ae_lift_fst from Ginibre.Dyn.FormCalculus

private theorem ae_value_add (u v : FormSpace) :
    (⇑(i (u + v))) =ᵐ[mu] fun ξ => i u ξ + i v ξ := by
  rw [map_add]
  exact Lp.coeFn_add _ _

private theorem ae_value_sub (u v : FormSpace) :
    (⇑(i (u - v))) =ᵐ[mu] fun ξ => i u ξ - i v ξ := by
  rw [map_sub]
  exact Lp.coeFn_sub _ _

private theorem ae_value_smul (c : ℝ) (u : FormSpace) :
    (⇑(i (c • u))) =ᵐ[mu] fun ξ => c * i u ξ := by
  rw [map_smul]
  exact Lp.coeFn_smul _ _

private theorem ae_norm_add_bound (u v : FormSpace) {C D : ℝ}
    (hu : ∀ᵐ ξ ∂mu, ‖i u ξ‖ ≤ C) (hv : ∀ᵐ ξ ∂mu, ‖i v ξ‖ ≤ D) :
    ∀ᵐ ξ ∂mu, ‖i (u + v) ξ‖ ≤ C + D := by
  filter_upwards [ae_value_add u v, hu, hv] with ξ h h₁ h₂
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

private theorem ae_norm_sub_bound (u v : FormSpace) {C D : ℝ}
    (hu : ∀ᵐ ξ ∂mu, ‖i u ξ‖ ≤ C) (hv : ∀ᵐ ξ ∂mu, ‖i v ξ‖ ≤ D) :
    ∀ᵐ ξ ∂mu, ‖i (u - v) ξ‖ ≤ C + D := by
  filter_upwards [ae_value_sub u v, hu, hv] with ξ h h₁ h₂
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

private theorem exists_square_on (M : ℝ) (hM : 0 ≤ M) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, ‖x‖ ≤ M → φ x = x ^ 2) ∧ (∀ x, ‖x‖ ≤ M → deriv φ x = 2 * x) := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨M + 1, M + 2, by linarith, by linarith⟩
  let φ : ℝ → ℝ := fun x => ψ x * x ^ 2
  have hφ : ContDiff ℝ ∞ φ := ψ.contDiff.mul (contDiff_id.pow 2)
  have hnear (x : ℝ) (hx : ‖x‖ ≤ M) : φ =ᶠ[𝓝 x] fun y => y ^ 2 := by
    have hb : x ∈ Metric.ball (0 : ℝ) ψ.rIn := by
      rw [Metric.mem_ball, dist_zero_right]
      change ‖x‖ < M + 1
      linarith
    filter_upwards [Metric.isOpen_ball.mem_nhds hb] with y hy
    dsimp [φ]
    rw [ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  refine ⟨φ, hφ, ψ.hasCompactSupport.mul_right, fun x hx => (hnear x hx).eq_of_nhds, ?_⟩
  intro x hx
  have hd := ((hasDerivAt_id x).pow 2).congr_of_eventuallyEq (hnear x hx)
  simpa using hd.deriv

private theorem square_in_form (u : FormSpace) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ ξ ∂mu, ‖i u ξ‖ ≤ M) :
    ∃ v : FormSpace, (⇑(i v)) =ᵐ[mu] (fun ξ => i u ξ ^ 2) ∧
      (⇑(grad v)) =ᵐ[particleMeasure mu] (fun q => (2 * i u q.1) • grad u q) := by
  obtain ⟨φ, hφ, hφc, hφv, hφg⟩ := exists_square_on M hM
  obtain ⟨C, hC⟩ := hφc.deriv.exists_bound_of_continuous (hφ.continuous_deriv (by simp))
  let C' : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  obtain ⟨v, hv, hg⟩ := FormCalculus.smooth_chain_rule u hφ
    (C := C') (fun x => (hC x).trans (le_max_left _ _))
  have hu' := ae_lift_fst (measurableSet_le (Lp.stronglyMeasurable _).measurable.norm
    measurable_const) hu
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [hv, hu] with ξ h1 h2
    exact h1.trans (hφv (i u ξ) h2)
  · filter_upwards [hg, hu'] with q h1 h2
    rw [h1, hφg (i u q.1) h2]

/-- The bounded part of the closed form domain is closed under products, with its
actual occurrence-space Leibniz rule. -/
theorem bounded_product_in_form (u v : FormSpace) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hu : ∀ᵐ ξ ∂mu, ‖i u ξ‖ ≤ M) (hv : ∀ᵐ ξ ∂mu, ‖i v ξ‖ ≤ N) :
    ∃ w : FormSpace, (⇑(i w)) =ᵐ[mu] (fun ξ => i u ξ * i v ξ) ∧
      (⇑(grad w)) =ᵐ[particleMeasure mu] (fun q =>
        (i v q.1) • grad u q + (i u q.1) • grad v q) := by
  obtain ⟨a, hav, hag⟩ := square_in_form (u + v) (add_nonneg hM hN) (ae_norm_add_bound u v hu hv)
  obtain ⟨b, hbv, hbg⟩ := square_in_form (u - v) (add_nonneg hM hN) (ae_norm_sub_bound u v hu hv)
  use (1 / 4 : ℝ) • (a - b)
  constructor
  · filter_upwards [ae_value_smul (1 / 4 : ℝ) (a - b), ae_value_sub a b, hav, hbv,
      ae_value_add u v, ae_value_sub u v] with ξ h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, h4, h5, h6]
    ring
  · have h1 : (⇑(grad ((1 / 4 : ℝ) • (a - b)))) =ᵐ[particleMeasure mu]
        (1 / 4 : ℝ) • ⇑(grad (a - b)) := by rw [map_smul]; exact Lp.coeFn_smul _ _
    have h2 : (⇑(grad (a - b))) =ᵐ[particleMeasure mu]
        ⇑(grad a) - ⇑(grad b) := by rw [map_sub]; exact Lp.coeFn_sub _ _
    have h3 : (⇑(grad (u + v))) =ᵐ[particleMeasure mu]
        ⇑(grad u) + ⇑(grad v) := by rw [map_add]; exact Lp.coeFn_add _ _
    have h4 : (⇑(grad (u - v))) =ᵐ[particleMeasure mu]
        ⇑(grad u) - ⇑(grad v) := by rw [map_sub]; exact Lp.coeFn_sub _ _
    have h5 := ae_lift_fst (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      ((Lp.stronglyMeasurable _).measurable.add (Lp.stronglyMeasurable _).measurable))
        (ae_value_add u v)
    have h6 := ae_lift_fst (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      ((Lp.stronglyMeasurable _).measurable.sub (Lp.stronglyMeasurable _).measurable))
        (ae_value_sub u v)
    filter_upwards [h1, h2, h3, h4, h5, h6, hag, hbg] with q g1 g2 g3 g4 g5 g6 g7 g8
    rw [g1, Pi.smul_apply, g2, Pi.sub_apply, g7, g8, g3, g4, Pi.add_apply, Pi.sub_apply, g5, g6, Pi.add_apply, Pi.sub_apply]
    module

open private weight unweight weight_unweight from Ginibre.Dyn.UnmarkedForm

private theorem form_tendsto_of_projections {v : ℕ → FormSpace} {u : FormSpace}
    (hi : Tendsto (fun n => i (v n)) atTop (𝓝 (i u)))
    (hg : Tendsto (fun n => grad (v n)) atTop (𝓝 (grad u))) :
    Tendsto v atTop (𝓝 u) := by
  apply tendsto_subtype_rng.mpr
  have h := (weight.continuous.tendsto (i u, grad u)).comp (hi.prodMk_nhds hg)
  change Tendsto (fun n => weight (unweight (v n).val)) atTop
    (𝓝 (weight (unweight u.val))) at h
  simpa only [weight_unweight] using h

/-- Smooth multiplier equal to one near zero and zero from one onward. -/
def nestCutoff : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private theorem nestCutoff_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) : nestCutoff s = 0 := by
  apply Function.notMem_support.mp
  rw [nestCutoff.support_eq, Metric.mem_ball, dist_zero_right]
  change ¬ ‖s‖ < 1
  rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hs)]
  exact not_lt.mpr hs

private theorem nestCutoff_zero_value : nestCutoff 0 = 1 :=
  nestCutoff.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_self]
    change (0 : ℝ) ≤ 1 / 2
    norm_num)

private theorem inv_radius_le_one (n : ℕ) : (levelHeight n)⁻¹ ≤ 1 := by
  apply inv_le_one_of_one_le₀
  unfold levelHeight
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem inv_radius_tendsto : Tendsto (fun n => (levelHeight n)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [levelHeight, one_div] using h

/-- The smooth cutoff products approximate every bounded form element in the form norm.
The cutoff is evaluated on the finite a.e. version of the potential. -/
theorem cutoff_approximates (u : FormSpace) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ ξ ∂mu, ‖i u ξ‖ ≤ M) :
    ∃ v : ℕ → FormSpace, (∀ n, v n ∈ supported mu i (compactLevel n)) ∧
      (∀ n, (⇑(i (v n))) =ᵐ[mu] (fun ξ => i u ξ * nestCutoff ((levelHeight n)⁻¹ * i potential ξ))) ∧
      Tendsto v atTop (𝓝 u) := by
  let ψ : ℝ → ℝ := nestCutoff
  let X (n : ℕ) : FormSpace := (levelHeight n)⁻¹ • potential
  let s (n : ℕ) (ξ : Conf) : ℝ := (levelHeight n)⁻¹ * i potential ξ
  have hs (n : ℕ) : (⇑(i (X n))) =ᵐ[mu] s n := ae_value_smul _ _
  have hψ : ContDiff ℝ ∞ ψ := nestCutoff.contDiff
  obtain ⟨B, hB⟩ := nestCutoff.hasCompactSupport.deriv.exists_bound_of_continuous
    (hψ.continuous_deriv (by simp))
  let C : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have hC (x : ℝ) : ‖deriv ψ x‖ ≤ C := (hB x).trans (le_max_left _ _)
  choose w hw hgw using fun n => FormCalculus.smooth_chain_rule (X n) hψ hC
  have hval (n : ℕ) : (⇑(i (w n))) =ᵐ[mu] fun ξ => ψ (s n ξ) := by
    filter_upwards [hw n, hs n] with ξ h₁ h₂
    rw [h₁, h₂]
  have hwb (n : ℕ) : ∀ᵐ ξ ∂mu, ‖i (w n) ξ‖ ≤ 1 := by
    filter_upwards [hval n] with ξ he
    rw [he, Real.norm_of_nonneg nestCutoff.nonneg]
    exact nestCutoff.le_one
  choose v hv hgv using fun n => bounded_product_in_form u (w n) hM zero_le_one hu (hwb n)
  have hv' (n : ℕ) : (⇑(i (v n))) =ᵐ[mu] fun ξ => i u ξ * ψ (s n ξ) := by
    filter_upwards [hv n, hval n] with ξ h₁ h₂
    rw [h₁, h₂]
  refine ⟨v, fun n => ?_, hv', form_tendsto_of_projections ?_ ?_⟩
  · change (⇑(i (v n))) =ᵐ[mu.restrict (compactLevel n)ᶜ] 0
    apply (ae_restrict_iff' (isClosed_compactLevel n).measurableSet.compl).2
    filter_upwards [pointPotential_ae, hv' n] with ξ hξ hx hK
    have hP : levelHeight n ≤ i potential ξ := by
      have hh : ENNReal.ofReal (levelHeight n) < ENNReal.ofReal (i potential ξ) := by
        rw [← hξ.2]
        exact lt_of_not_ge hK
      exact (lt_of_not_ge (fun h => not_lt_of_ge (ENNReal.ofReal_le_ofReal h) hh)).le
    have hS : 1 ≤ s n ξ := by
      dsimp [s]
      rw [← div_eq_inv_mul, le_div_iff₀ (radius_pos n), one_mul]
      exact hP
    rw [hx, show ψ (s n ξ) = 0 from nestCutoff_zero_of_one_le hS, mul_zero]
    rfl
  · let hvMem (n : ℕ) :
        MemLp (fun ξ => i u ξ * ψ (s n ξ)) 2 mu := (Lp.memLp (i (v n))).ae_eq (hv' n)
    have he (n : ℕ) : (hvMem n).toLp _ = i (v n) :=
      Lp.ext ((MemLp.coeFn_toLp (hvMem n)).trans (hv' n).symm)
    suffices Tendsto (fun n => (hvMem n).toLp _) atTop (𝓝 ((Lp.memLp (i u)).toLp ⇑(i u))) by
      simpa only [he, Lp.toLp_coeFn] using this
    refine Ginibre.Static.tendsto_toLp_of_dominated hvMem (Lp.memLp (i u)) (Lp.memLp (i u)) ?_ ?_
    · intro n
      refine Eventually.of_forall fun ξ => ?_
      rw [← mul_sub_one, norm_mul]
      have hb : ‖ψ (s n ξ) - 1‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · linarith [nestCutoff.nonneg (x := s n ξ)]
        · linarith [nestCutoff.le_one (x := s n ξ)]
      exact mul_le_of_le_one_right (norm_nonneg _) hb
    · refine Eventually.of_forall fun ξ => ?_
      have h₀ : Tendsto (fun n => s n ξ) atTop (𝓝 0) := by
        simpa only [zero_mul] using inv_radius_tendsto.mul_const (i potential ξ)
      have h₁ := (hψ.continuous.tendsto (0 : ℝ)).comp h₀
      simpa only [Function.comp_def, ψ, nestCutoff_zero_value, mul_one] using h₁.const_mul (i u ξ)
  · let P := particleMeasure mu
    let A (n : ℕ) (q : Conf × ℂ) := ψ (s n q.1)
    let B' (n : ℕ) (q : Conf × ℂ) := deriv ψ (s n q.1)
    let g (n : ℕ) (q : Conf × ℂ) : ℂ :=
      A n q • grad u q + (i u q.1 * B' n q * (levelHeight n)⁻¹) • grad potential q
    have liftVal (n : ℕ) :
        ∀ᵐ q ∂P, i (w n) q.1 = A n q := by
      apply ae_lift_fst _ (hval n)
      exact measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable (by
        exact hψ.continuous.measurable.comp
          ((Lp.stronglyMeasurable (i potential)).measurable.const_mul _))
    have liftX (n : ℕ) :
        ∀ᵐ q ∂P, i (X n) q.1 = s n q.1 := by
      apply ae_lift_fst _ (hs n)
      exact measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
        ((Lp.stronglyMeasurable (i potential)).measurable.const_mul _)
    have hgradX (n : ℕ) :
        (⇑(grad (X n))) =ᵐ[P] (levelHeight n)⁻¹ • ⇑(grad potential) := by
      dsimp [X]
      rw [map_smul]
      exact Lp.coeFn_smul _ _
    have hgv' (n : ℕ) : (⇑(grad (v n))) =ᵐ[P] g n := by
      filter_upwards [hgv n, liftVal n, liftX n, hgw n, hgradX n] with q h₁ h₂ h₃ h₄ h₅
      rw [h₁, h₂, h₄, h₃, h₅, Pi.smul_apply, smul_smul, smul_smul]
    let hmem (n : ℕ) : MemLp (g n) 2 P := (Lp.memLp (grad (v n))).ae_eq (hgv' n)
    have he (n : ℕ) : (hmem n).toLp _ = grad (v n) :=
      Lp.ext ((MemLp.coeFn_toLp (hmem n)).trans (hgv' n).symm)
    suffices Tendsto (fun n => (hmem n).toLp _) atTop (𝓝 ((Lp.memLp (grad u)).toLp ⇑(grad u))) by
      simpa only [he, Lp.toLp_coeFn] using this
    let dom : Conf × ℂ → ℝ :=
      (fun q => ‖grad u q‖) + (M * (C : ℝ)) • (fun q => ‖grad potential q‖)
    have hdom : MemLp dom 2 P :=
      (Lp.memLp (grad u)).norm.add ((Lp.memLp (grad potential)).norm.const_smul (M * (C : ℝ)))
    have hdomC : MemLp (Complex.ofReal ∘ dom) 2 P := Complex.ofRealCLM.comp_memLp' hdom
    have hu' := ae_lift_fst (measurableSet_le (Lp.stronglyMeasurable _).measurable.norm
      measurable_const) hu
    refine Ginibre.Static.tendsto_toLp_of_dominated (μ := P) (F := g)
      (f := ⇑(grad u)) hmem (Lp.memLp (grad u)) hdomC ?_ ?_
    · intro n
      filter_upwards [hu'] with q hq
      have hA : ‖A n q - 1‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · linarith [nestCutoff.nonneg (x := s n q.1)]
        · linarith [nestCutoff.le_one (x := s n q.1)]
      have hcoef : ‖i u q.1 * B' n q * (levelHeight n)⁻¹‖ ≤ M * (C : ℝ) := by
        simp only [norm_mul]
        rw [Real.norm_of_nonneg (inv_pos.mpr (radius_pos n)).le]
        exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (inv_radius_le_one n)).trans (mul_le_mul hq (hC (s n q.1)) (norm_nonneg _) hM)
      have hd : g n q - grad u q = (A n q - 1) • grad u q +
          (i u q.1 * B' n q * (levelHeight n)⁻¹) • grad potential q := by
        simp only [g, sub_smul, one_smul, add_sub_right_comm]
      have hd₀ : 0 ≤ dom q := by
        change 0 ≤ ‖grad u q‖ + (M * (C : ℝ)) * ‖grad potential q‖
        positivity
      rw [hd, Function.comp_apply, Complex.norm_real, Real.norm_of_nonneg hd₀]
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hA)
        (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
    · refine Eventually.of_forall fun q => ?_
      have h₀ : Tendsto (fun n => s n q.1) atTop (𝓝 0) := by
        simpa only [zero_mul] using inv_radius_tendsto.mul_const (i potential q.1)
      have hA : Tendsto (fun n => A n q) atTop (𝓝 1) := by
        simpa only [A, Function.comp_def, ψ, nestCutoff_zero_value] using
          (hψ.continuous.tendsto (0 : ℝ)).comp h₀
      have hB' : Tendsto (fun n => B' n q) atTop (𝓝 (deriv ψ 0)) :=
        ((hψ.continuous_deriv (by simp)).tendsto (0 : ℝ)).comp h₀
      have h := (hA.smul_const (grad u q)).add
        (((hB'.const_mul (i u q.1)).mul inv_radius_tendsto).smul_const (grad potential q))
      simpa only [g, one_smul, mul_zero, zero_smul, add_zero] using h

open private boundedClip boundedClip_mem_source tendsto_graphMap_boundedClip
  from Ginibre.Dyn.UnmarkedCore

theorem isENest_compactLevel : IsENest E compactLevel := by
  apply (isENest_iff_dense compactLevel).2
  refine ⟨monotone_compactLevel, isClosed_compactLevel, ?_⟩
  let S : Set FormSpace := ⋃ n, (supported mu i (compactLevel n) : Set FormSpace)
  have hb (u : FormSpace) {M : ℝ} (hM : 0 ≤ M) (hu : ∀ᵐ ξ ∂mu, ‖i u ξ‖ ≤ M) :
      u ∈ closure S := by
    obtain ⟨v, hv, _, hlim⟩ := cutoff_approximates u hM hu
    exact isClosed_closure.mem_of_tendsto hlim
      (Eventually.of_forall fun n => subset_closure (mem_iUnion.2 ⟨n, hv n⟩))
  have hc (f : D0Subtype mu) : coreEmbed f ∈ closure S := by
    have hlim := tendsto_graphMap_boundedClip f
    change Tendsto (fun n => (value (boundedClip f n), gradClass (boundedClip f n))) atTop
      (𝓝 (value f, gradClass f)) at hlim
    apply isClosed_closure.mem_of_tendsto
      (form_tendsto_of_projections (v := fun n => coreEmbed (boundedClip f n))
        (by simpa only [i_coreEmbed] using hlim.fst_nhds)
        (by simpa only [grad_coreEmbed] using hlim.snd_nhds))
    refine Eventually.of_forall fun n => ?_
    obtain ⟨M, hM⟩ := (boundedClip_mem_source f n).2
    apply hb _ (M := max M 0) (le_max_right _ _)
    rw [i_coreEmbed]
    filter_upwards [MemLp.coeFn_toLp (boundedClip f n).2.2.1] with ξ hξ
    rw [show value (boundedClip f n) ξ = (boundedClip f n).1 ξ from hξ]
    exact (hM ξ).trans (le_max_left _ _)
  exact fun u => closure_minimal (range_subset_iff.2 hc) isClosed_closure (denseRange_coreEmbed u)

/-- Compact 1-capacity tightness and the supporting form-norm nest at the infinite Ginibre law. -/
theorem ginInf_compact_form_nest :
    ∃ K : ℕ → Set Conf, Monotone K ∧ (∀ n, IsCompact (K n)) ∧ IsENest E K ∧
      Tendsto (fun n => Cap E (K n)ᶜ) atTop (𝓝 0) :=
  ⟨compactLevel, monotone_compactLevel, isCompact_compactLevel, isENest_compactLevel,
    tendsto_capacity_compactLevel_compl⟩

end

end Ginibre.Dyn.ConfFormNest
