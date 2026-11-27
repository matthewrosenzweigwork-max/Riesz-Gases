import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Algebra.Module.LinearPMap

namespace Ginibre.Dyn.Hamza

open MeasureTheory Filter Set Topology Function
open scoped ENNReal NNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

/-- An essential positive lower bound on each compact subset of the open region. -/
def CompactLowerBound (μ : Measure E) (ρ : E → ℝ≥0∞) (U : Set E) : Prop :=
  ∀ K : Set E, K ⊆ U → IsCompact K →
    ∃ c : ℝ≥0, 0 < c ∧ ∀ᵐ x ∂μ, x ∈ K → (c : ℝ≥0∞) ≤ ρ x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [Measure.IsAddHaarMeasure μ] in
private theorem restrict_le_weight {ρ : E → ℝ≥0∞} {K : Set E} (hK : MeasurableSet K)
    {c : ℝ≥0} (hc : 0 < c) (hρ : ∀ᵐ x ∂μ, x ∈ K → (c : ℝ≥0∞) ≤ ρ x) :
    μ.restrict K ≤ ((c : ℝ≥0∞)⁻¹) • μ.withDensity ρ := by
  have h : μ.withDensity (K.indicator (fun _ => (c : ℝ≥0∞))) ≤ μ.withDensity ρ := by
    apply withDensity_mono
    filter_upwards [hρ] with x hx
    by_cases hmem : x ∈ K
    · simpa [hmem] using hx hmem
    · simp [hmem]
  rw [withDensity_indicator hK, withDensity_const] at h
  calc
    μ.restrict K = (c : ℝ≥0∞)⁻¹ • ((c : ℝ≥0∞) • μ.restrict K) := by
      rw [smul_smul, ENNReal.inv_mul_cancel (by exact_mod_cast hc.ne') ENNReal.coe_ne_top, one_smul]
    _ ≤ _ := by gcongr

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem tendsto_lp_of_measure_le {ν m : Measure E} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hν : ν ≤ C • m) {F : Type*} [NormedAddCommGroup F]
    {u : ℕ → E → F} (hu : Tendsto (fun n => eLpNorm (u n) 2 m) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (u n) 2 ν) atTop (𝓝 0) := by
  have hfin : C ^ (1 / (2 : ℝ≥0∞)).toReal ≠ ⊤ := by
    exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) hC).ne
  have ht := ENNReal.Tendsto.const_mul hu (Or.inr hfin)
  simp only [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    fun _ => eLpNorm_le_of_measure_le_smul hν

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem tendsto_test_integral {ρ : E → ℝ≥0∞} {U : Set E}
    (hρ : CompactLowerBound μ ρ U) {b : E → ℝ} (hb : Continuous b)
    (hbc : HasCompactSupport b) (hbU : tsupport b ⊆ U)
    {f : ℕ → E → ℝ} {g : E → ℝ} (hf : ∀ n, MemLp (f n) 2 (μ.withDensity ρ))
    (hg : MemLp g 2 (μ.withDensity ρ))
    (hfg : Tendsto (fun n => eLpNorm (f n - g) 2 (μ.withDensity ρ)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, b x * f n x ∂μ) atTop (𝓝 (∫ x, b x * g x ∂μ)) := by
  let ν := μ.restrict (tsupport b)
  have : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hbc.measure_lt_top⟩
  obtain ⟨c, hc, hbound⟩ := hρ (tsupport b) hbU hbc
  have hc' : (c : ℝ≥0∞)⁻¹ ≠ ⊤ := by
    exact ENNReal.inv_ne_top.mpr (by exact_mod_cast hc.ne')
  have hν := restrict_le_weight (isClosed_tsupport b).measurableSet hc hbound
  have hfν (n : ℕ) : MemLp (f n) 2 ν := (hf n).of_measure_le_smul hc' hν
  have hgν : MemLp g 2 ν := hg.of_measure_le_smul hc' hν
  have hdiff := tendsto_lp_of_measure_le hc' hν hfg
  obtain ⟨M, hM⟩ := hb.bounded_above_of_compact_support hbc
  have hprod {u : E → ℝ} (hu : MemLp u 2 ν) : Integrable (fun x => b x * u x) ν :=
    (hu.integrable (by norm_num)).bdd_mul hb.aestronglyMeasurable (Eventually.of_forall hM)
  have hnorm1 : Tendsto (fun n => eLpNorm (f n - g) 1 ν) atTop (𝓝 0) := by
    have hMfin : ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)).ne
    have ht := ENNReal.Tendsto.mul_const hdiff (Or.inr hMfin)
    simp only [zero_mul] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
      fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
        ((hfν n).sub hgν).aestronglyMeasurable
  have hnorm : Tendsto (fun n => eLpNorm ((fun x => b x * f n x) - (fun x => b x * g x)) 1 ν)
      atTop (𝓝 0) := by
    have ht := ENNReal.Tendsto.const_mul hnorm1 (Or.inr (ENNReal.ofReal_ne_top (r := M)))
    simp only [mul_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    intro n
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hprod (hfν n)).aestronglyMeasurable.sub (hprod hgν).aestronglyMeasurable)
    refine Eventually.of_forall fun x => ?_
    change ‖b x * f n x - b x * g x‖ ≤ M * ‖f n x - g x‖
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have hlim := tendsto_integral_of_L1' (fun x => b x * g x) (Eventually.of_forall fun n => hprod (hfν n)) hnorm
  have heq (u : E → ℝ) : (∫ x, b x * u x ∂ν) = ∫ x, b x * u x ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have : b x = 0 := notMem_support.mp (fun h => hx (subset_tsupport _ h))
    simp [this]
  simp_rw [heq] at hlim
  exact hlim

private theorem ae_directional_eq_zero {ρ : E → ℝ≥0∞} {U : Set E}
    (hU : IsOpen U) (hNull : μ Uᶜ = 0) (hρ : CompactLowerBound μ ρ U)
    {f : ℕ → E → ℝ} (hs : ∀ n, ContDiff ℝ ∞ (f n)) (hc : ∀ n, HasCompactSupport (f n))
    (hf : ∀ n, MemLp (f n) 2 (μ.withDensity ρ))
    (h0 : Tendsto (fun n => eLpNorm (f n) 2 (μ.withDensity ρ)) atTop (𝓝 0))
    (v : E) {g : E → ℝ} (hg : MemLp g 2 (μ.withDensity ρ))
    (hd : ∀ n, MemLp (fun x => fderiv ℝ (f n) x v) 2 (μ.withDensity ρ))
    (hlim : Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (f n) x v) - g) 2
      (μ.withDensity ρ)) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ.withDensity ρ, g x = 0 := by
  have hloc : LocallyIntegrableOn g U μ := by
    apply (locallyIntegrableOn_iff hU.isLocallyClosed).2
    intro K hKU hK
    let : IsFiniteMeasure (μ.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hK.measure_lt_top⟩
    obtain ⟨c, hc', hbound⟩ := hρ K hKU hK
    have hfin : (c : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hc'.ne')
    exact (hg.of_measure_le_smul hfin
      (restrict_le_weight hK.isClosed.measurableSet hc' hbound)).integrable (by norm_num)
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
    intro b hb hbc hbU
    have hb' : Continuous (fun x => fderiv ℝ b x v) :=
      (hb.continuous_fderiv (by simp)).clm_apply continuous_const
    have hleft := tendsto_test_integral hρ hb.continuous hbc hbU hd hg hlim
    have hright := tendsto_test_integral hρ hb' (hbc.fderiv_apply ℝ v)
      ((tsupport_fderiv_apply_subset ℝ v).trans hbU) hf (g := 0) MemLp.zero
      (by simpa only [sub_zero] using h0)
    simp only [Pi.zero_apply, mul_zero, integral_zero] at hright
    have hibp (n : ℕ) :
        (∫ x, b x * fderiv ℝ (f n) x v ∂μ) = -∫ x, fderiv ℝ b x v * f n x ∂μ := by
      have hn : Continuous (fun x => fderiv ℝ (f n) x v) :=
        ((hs n).continuous_fderiv (by simp)).clm_apply continuous_const
      exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        ((hb'.mul (hs n).continuous).integrable_of_hasCompactSupport (hc n).mul_left)
        ((hb.continuous.mul hn).integrable_of_hasCompactSupport hbc.mul_right)
        ((hb.continuous.mul (hs n).continuous).integrable_of_hasCompactSupport hbc.mul_right)
        (fun x _ => hb.differentiable (by simp) x)
        (fun x _ => (hs n).differentiable (by simp) x)
    simp only [smul_eq_mul]
    apply tendsto_nhds_unique hleft
    apply (by simpa only [neg_zero] using hright.neg :
      Tendsto (fun n => -(∫ x, fderiv ℝ b x v * f n x ∂μ)) atTop (𝓝 0)).congr
    exact fun n => (hibp n).symm)
  apply (withDensity_absolutelyContinuous μ ρ).ae_le
  have hmem : ∀ᵐ x ∂μ, x ∈ U := hNull
  filter_upwards [hae, hmem] with x hx hxU using hx hxU

/-- Finite-dimensional gradient uniqueness under an essential compact lower bound.
The hypotheses on the two sequences use the weighted (L^2) seminorm. -/
theorem ae_fderiv_eq_zero {ρ : E → ℝ≥0∞} {U : Set E}
    (hU : IsOpen U) (hNull : μ Uᶜ = 0) (hρ : CompactLowerBound μ ρ U)
    {f : ℕ → E → ℝ} (hs : ∀ n, ContDiff ℝ ∞ (f n)) (hc : ∀ n, HasCompactSupport (f n))
    (hf : ∀ n, MemLp (f n) 2 (μ.withDensity ρ))
    (hd : ∀ n, MemLp (fderiv ℝ (f n)) 2 (μ.withDensity ρ))
    {G : E → (E →L[ℝ] ℝ)} (hG : MemLp G 2 (μ.withDensity ρ))
    (h0 : Tendsto (fun n => eLpNorm (f n) 2 (μ.withDensity ρ)) atTop (𝓝 0))
    (hlim : Tendsto (fun n => eLpNorm (fderiv ℝ (f n) - G) 2
      (μ.withDensity ρ)) atTop (𝓝 0)) :
    G =ᵐ[μ.withDensity ρ] 0 := by
  let b := Module.finBasis ℝ E
  have hb (j : Fin (Module.finrank ℝ E)) : ∀ᵐ x ∂μ.withDensity ρ, G x (b j) = 0 := by
    let A : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (b j)
    have hD (n : ℕ) := A.comp_memLp' (hd n)
    have hg := A.comp_memLp' hG
    apply ae_directional_eq_zero hU hNull hρ hs hc hf h0 (b j) hg hD
    have ht := ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.ofReal_ne_top (r := ‖b j‖)))
    simp only [mul_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    intro n
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hD n).sub hg).aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    change ‖(fderiv ℝ (f n) x - G x) (b j)‖ ≤ ‖b j‖ * ‖fderiv ℝ (f n) x - G x‖
    rw [mul_comm]
    exact (fderiv ℝ (f n) x - G x).le_opNorm (b j)
  filter_upwards [Filter.eventually_all.2 hb] with x hx
  apply ContinuousLinearMap.coe_injective
  exact b.ext hx

/-- Gradient uniqueness is preserved by a sum of measures of this type. For a finite
index type, `Measure.sum_fintype` identifies this with the finite sum of weighted forms. -/
theorem ae_fderiv_eq_zero_sum {ι : Type*} [Countable ι] (ρ : ι → E → ℝ≥0∞)
    (U : ι → Set E) (hU : ∀ j, IsOpen (U j)) (hNull : ∀ j, μ (U j)ᶜ = 0)
    (hρ : ∀ j, CompactLowerBound μ (ρ j) (U j))
    {f : ℕ → E → ℝ} (hs : ∀ n, ContDiff ℝ ∞ (f n)) (hc : ∀ n, HasCompactSupport (f n))
    (hf : ∀ n, MemLp (f n) 2 (Measure.sum fun j => μ.withDensity (ρ j)))
    (hd : ∀ n, MemLp (fderiv ℝ (f n)) 2 (Measure.sum fun j => μ.withDensity (ρ j)))
    {G : E → (E →L[ℝ] ℝ)} (hG : MemLp G 2 (Measure.sum fun j => μ.withDensity (ρ j)))
    (h0 : Tendsto (fun n => eLpNorm (f n) 2 (Measure.sum fun j => μ.withDensity (ρ j)))
      atTop (𝓝 0))
    (hlim : Tendsto (fun n => eLpNorm (fderiv ℝ (f n) - G) 2
      (Measure.sum fun j => μ.withDensity (ρ j))) atTop (𝓝 0)) :
    G =ᵐ[Measure.sum fun j => μ.withDensity (ρ j)] 0 := by
  apply Measure.ae_sum_iff.2
  intro j
  have hj := Measure.le_sum (fun i => μ.withDensity (ρ i)) j
  have hj' : μ.withDensity (ρ j) ≤ (1 : ℝ≥0∞) • (Measure.sum fun i => μ.withDensity (ρ i)) := by
    simpa only [one_smul] using hj
  exact ae_fderiv_eq_zero (hU j) (hNull j) (hρ j) hs hc (fun n => (hf n).mono_measure hj)
    (fun n => (hd n).mono_measure hj) (hG.mono_measure hj)
    (tendsto_lp_of_measure_le ENNReal.one_ne_top hj' h0)
    (tendsto_lp_of_measure_le ENNReal.one_ne_top hj' hlim)

/-- The measured graph of compactly supported smooth functions and their derivatives,
restricted to pairs of square-integrable classes. -/
noncomputable def smoothGradientGraph (m : Measure E) :
    Submodule ℝ (Lp ℝ 2 m × Lp (E →L[ℝ] ℝ) 2 m) where
  carrier := {p | ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    f =ᵐ[m] p.1 ∧ fderiv ℝ f =ᵐ[m] p.2}
  zero_mem' := by
    refine ⟨0, contDiff_const, HasCompactSupport.zero, (Lp.coeFn_zero ℝ 2 m).symm, ?_⟩
    change fderiv ℝ (0 : E → ℝ) =ᵐ[m] (↑(0 : Lp (E →L[ℝ] ℝ) 2 m))
    simpa only [fderiv_zero] using (Lp.coeFn_zero (E →L[ℝ] ℝ) 2 m).symm
  add_mem' := by
    rintro p q ⟨f, hfs, hfc, hfv, hfd⟩ ⟨g, hgs, hgc, hgv, hgd⟩
    refine ⟨f + g, hfs.add hgs, hfc.add hgc, (hfv.add hgv).trans (Lp.coeFn_add _ _).symm, ?_⟩
    have he : fderiv ℝ (f + g) = fderiv ℝ f + fderiv ℝ g := by
      funext x
      exact fderiv_add (hfs.differentiable (by simp) x) (hgs.differentiable (by simp) x)
    rw [he]
    exact (hfd.add hgd).trans (Lp.coeFn_add _ _).symm
  smul_mem' := by
    rintro c p ⟨f, hfs, hfc, hfv, hfd⟩
    refine ⟨c • f, hfs.const_smul c, ?_, ?_, ?_⟩
    · exact HasCompactSupport.smul_left (f := fun _ : E => c) hfc
    · exact (hfv.const_smul c).trans (Lp.coeFn_smul _ _).symm
    · rw [fderiv_const_smul_field]
      exact (hfd.const_smul c).trans (Lp.coeFn_smul _ _).symm

private def GradientUnique (m : Measure E) : Prop :=
  ∀ {f : ℕ → E → ℝ}, (∀ n, ContDiff ℝ ∞ (f n)) → (∀ n, HasCompactSupport (f n)) →
    (∀ n, MemLp (f n) 2 m) → (∀ n, MemLp (fderiv ℝ (f n)) 2 m) →
    ∀ {G : E → (E →L[ℝ] ℝ)}, MemLp G 2 m →
    Tendsto (fun n => eLpNorm (f n) 2 m) atTop (𝓝 0) →
    Tendsto (fun n => eLpNorm (fderiv ℝ (f n) - G) 2 m) atTop (𝓝 0) → G =ᵐ[m] 0

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem smoothGradientGraph_vertical_of_unique {m : Measure E}
    (hunique : GradientUnique m) {v : Lp (E →L[ℝ] ℝ) 2 m}
    (hv : (0, v) ∈ (smoothGradientGraph m).topologicalClosure) : v = 0 := by
  have hv' : ((0, v) : Lp ℝ 2 m × Lp (E →L[ℝ] ℝ) 2 m) ∈
      closure (smoothGradientGraph m : Set _) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hv
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hv'
  have hs' (n : ℕ) : ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      f =ᵐ[m] (s n).1 ∧ fderiv ℝ f =ᵐ[m] (s n).2 := hs n
  choose f hfs hfc hfv hfd using hs'
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => (s n).1) 0).mp
    (continuous_fst.continuousAt.tendsto.comp hlim)
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => (s n).2) v).mp
    (continuous_snd.continuousAt.tendsto.comp hlim)
  have h0 : Tendsto (fun n => eLpNorm (f n) 2 m) atTop (𝓝 0) := by
    apply h1.congr
    intro n
    apply eLpNorm_congr_ae
    simpa only [sub_zero] using
      ((hfv n).symm.sub (Lp.coeFn_zero ℝ 2 m))
  have hd : Tendsto (fun n => eLpNorm (fderiv ℝ (f n) - (v : E → (E →L[ℝ] ℝ))) 2 m)
      atTop (𝓝 0) := by
    apply h2.congr
    intro n
    exact eLpNorm_congr_ae (EventuallyEq.sub (hfd n).symm EventuallyEq.rfl)
  exact Lp.eq_zero_iff_ae_eq_zero.mpr (hunique hfs hfc
    (fun n => (Lp.memLp (s n).1).ae_eq (hfv n).symm)
    (fun n => (Lp.memLp (s n).2).ae_eq (hfd n).symm) (Lp.memLp v) h0 hd)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem smoothGradientGraph_closure_eq_graph_of_unique {m : Measure E}
    (hunique : GradientUnique m) :
    ∃ T : Lp ℝ 2 m →ₗ.[ℝ] Lp (E →L[ℝ] ℝ) 2 m,
      (smoothGradientGraph m).topologicalClosure = T.graph := by
  let S := (smoothGradientGraph m).topologicalClosure
  refine ⟨S.toLinearPMap, (S.toLinearPMap_graph_eq ?_).symm⟩
  rintro ⟨u, v⟩ hv hu
  change u = 0 at hu
  subst u
  exact smoothGradientGraph_vertical_of_unique hunique hv

/-- The weighted smooth derivative graph has no nonzero vertical vector in its closure. -/
theorem smoothGradientGraph_vertical {ρ : E → ℝ≥0∞} {U : Set E}
    (hU : IsOpen U) (hNull : μ Uᶜ = 0) (hρ : CompactLowerBound μ ρ U)
    {v : Lp (E →L[ℝ] ℝ) 2 (μ.withDensity ρ)}
    (hv : (0, v) ∈ (smoothGradientGraph (μ.withDensity ρ)).topologicalClosure) : v = 0 :=
  smoothGradientGraph_vertical_of_unique (ae_fderiv_eq_zero hU hNull hρ) hv

/-- Closability of the weighted smooth derivative graph, in Mathlib's partial-operator
formulation. -/
theorem smoothGradientGraph_closure_eq_graph {ρ : E → ℝ≥0∞} {U : Set E}
    (hU : IsOpen U) (hNull : μ Uᶜ = 0) (hρ : CompactLowerBound μ ρ U) :
    ∃ T : Lp ℝ 2 (μ.withDensity ρ) →ₗ.[ℝ] Lp (E →L[ℝ] ℝ) 2 (μ.withDensity ρ),
      (smoothGradientGraph (μ.withDensity ρ)).topologicalClosure = T.graph :=
  smoothGradientGraph_closure_eq_graph_of_unique (ae_fderiv_eq_zero hU hNull hρ)

/-- Closability for a common smooth core with a sum of weighted measures. -/
theorem smoothGradientGraph_sum_closure_eq_graph {ι : Type*} [Countable ι]
    (ρ : ι → E → ℝ≥0∞) (U : ι → Set E) (hU : ∀ j, IsOpen (U j))
    (hNull : ∀ j, μ (U j)ᶜ = 0) (hρ : ∀ j, CompactLowerBound μ (ρ j) (U j)) :
    let m := Measure.sum fun j => μ.withDensity (ρ j)
    ∃ T : Lp ℝ 2 m →ₗ.[ℝ] Lp (E →L[ℝ] ℝ) 2 m,
      (smoothGradientGraph m).topologicalClosure = T.graph :=
  smoothGradientGraph_closure_eq_graph_of_unique (ae_fderiv_eq_zero_sum ρ U hU hNull hρ)

end Ginibre.Dyn.Hamza
