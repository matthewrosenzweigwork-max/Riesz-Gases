import Ginibre.Dyn.Hamza

namespace Ginibre.Dyn.HamzaWin

open MeasureTheory Filter Set Topology Function Ginibre.Dyn.Hamza
open scoped ENNReal NNReal ContDiff

-- Reuse the checked local estimates and graph criterion in the frozen Hamza module.
open private restrict_le_weight tendsto_lp_of_measure_le tendsto_test_integral
  smoothGradientGraph_closure_eq_graph_of_unique from Ginibre.Dyn.Hamza

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

/-- The value measure controls Haar measure on each compact subset of the test region.
No uniform bound over the compacts is required. -/
def CompactDomination (μ m : Measure E) (U : Set E) : Prop :=
  ∀ K : Set E, K ⊆ U → IsCompact K →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ μ.restrict K ≤ C • m

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ] in
theorem compactDomination_of_lowerBound {ρ : E → ℝ≥0∞} {U : Set E}
    (hρ : CompactLowerBound μ ρ U) : CompactDomination μ (μ.withDensity ρ) U := by
  intro K hKU hK
  obtain ⟨c, hc, hbound⟩ := hρ K hKU hK
  refine ⟨(c : ℝ≥0∞)⁻¹, ENNReal.inv_ne_top.mpr (by exact_mod_cast hc.ne'), ?_⟩
  exact restrict_le_weight hK.isClosed.measurableSet hc hbound

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ] in
theorem compactDomination_of_weight {m : Measure E} {ρ : E → ℝ≥0∞} {U : Set E}
    (hρ : CompactLowerBound μ ρ U)
    (hdom : ∀ K : Set E, K ⊆ U → IsCompact K →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (μ.withDensity ρ).restrict K ≤ C • m) :
    CompactDomination μ m U := by
  intro K hKU hK
  obtain ⟨A, hA, hlocal⟩ := compactDomination_of_lowerBound hρ K hKU hK
  obtain ⟨C, hC, hCK⟩ := hdom K hKU hK
  have hrestrict := Measure.restrict_mono_measure hlocal K
  rw [Measure.restrict_restrict_of_subset Subset.rfl, Measure.restrict_smul] at hrestrict
  refine ⟨A * C, ENNReal.mul_ne_top hA hC, hrestrict.trans ?_⟩
  rw [← smul_smul]
  gcongr

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem tendsto_test_integral_of_domination {m : Measure E} {U : Set E}
    (hdom : CompactDomination μ m U) {b : E → ℝ} (hb : Continuous b)
    (hbc : HasCompactSupport b) (hbU : tsupport b ⊆ U)
    {f : ℕ → E → ℝ} (hf : ∀ n, MemLp (f n) 2 m)
    (h0 : Tendsto (fun n => eLpNorm (f n) 2 m) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, b x * f n x ∂μ) atTop (𝓝 0) := by
  let K := tsupport b
  let r : E → ℝ≥0∞ := K.indicator 1
  have hr : μ.withDensity r = μ.restrict K :=
    withDensity_indicator_one (isClosed_tsupport b).measurableSet
  have hK : CompactLowerBound μ r K := by
    intro J hJK _
    refine ⟨1, one_pos, Eventually.of_forall fun x hx => ?_⟩
    simp [r, hJK hx]
  obtain ⟨C, hC, hCK⟩ := hdom K hbU hbc
  have hl := tendsto_test_integral hK hb hbc (show tsupport b ⊆ K from Subset.rfl)
    (fun n => hr ▸ (hf n).of_measure_le_smul hC hCK) (g := 0) MemLp.zero
    (by rw [hr]; simpa only [sub_zero] using tendsto_lp_of_measure_le hC hCK h0)
  simpa only [Pi.zero_apply, mul_zero, integral_zero] using hl

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_mul_of_tsupport_subset {U : Set E} (hU : IsOpen U)
    {b u : E → ℝ} (hb : Continuous b) (hbU : tsupport b ⊆ U) (hu : ContinuousOn u U) :
    Continuous (fun x => b x * u x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport b
  · have hxU := hU.mem_nhds (hbU hx)
    exact hb.continuousAt.mul ((hu x (hbU hx)).continuousAt hxU)
  · have h : (tsupport b)ᶜ ∈ 𝓝 x := (isClosed_tsupport b).isOpen_compl.mem_nhds hx
    apply Filter.EventuallyEq.continuousAt (y := 0)
    filter_upwards [h] with y hy
    have hy0 := notMem_support.mp (fun hm => hy (subset_tsupport b hm))
    simp [hy0]

private theorem ae_directional_eq_zero {m : Measure E} {ρ : E → ℝ≥0∞} {U : Set E}
    (hU : IsOpen U) (hNull : (μ.withDensity ρ) Uᶜ = 0) (hρ : CompactLowerBound μ ρ U)
    (hdom : CompactDomination μ m U) {f : ℕ → E → ℝ} (hs : ∀ n, ContDiffOn ℝ 1 (f n) U)
    (hf : ∀ n, MemLp (f n) 2 m)
    (h0 : Tendsto (fun n => eLpNorm (f n) 2 m) atTop (𝓝 0))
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
    obtain ⟨C, hC, hbound⟩ := compactDomination_of_lowerBound hρ K hKU hK
    exact (hg.of_measure_le_smul hC hbound).integrable (by norm_num)
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
    intro b hb hbc hbU
    have hb' : Continuous (fun x => fderiv ℝ b x v) :=
      (hb.continuous_fderiv (by simp)).clm_apply continuous_const
    have hbc' := hbc.fderiv_apply ℝ v
    have hbU' := (tsupport_fderiv_apply_subset (f := b) ℝ v).trans hbU
    have hleft := tendsto_test_integral hρ hb.continuous hbc hbU hd hg hlim
    have hright := tendsto_test_integral_of_domination hdom hb' hbc' hbU' hf h0
    have hibp (n : ℕ) :
        (∫ x, b x * fderiv ℝ (f n) x v ∂μ) = -∫ x, fderiv ℝ b x v * f n x ∂μ := by
      have hn : ContinuousOn (fun x => fderiv ℝ (f n) x v) U :=
        ((hs n).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
      exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (Continuous.integrable_of_hasCompactSupport
          (continuous_mul_of_tsupport_subset hU hb' hbU' (hs n).continuousOn) hbc'.mul_right)
        (Continuous.integrable_of_hasCompactSupport
          (continuous_mul_of_tsupport_subset hU hb.continuous hbU hn) hbc.mul_right)
        (Continuous.integrable_of_hasCompactSupport
          (continuous_mul_of_tsupport_subset hU hb.continuous hbU (hs n).continuousOn) hbc.mul_right)
        (fun x _ => hb.differentiable (by simp) x)
        (fun x hx => ((hs n).contDiffAt (hU.mem_nhds (hbU hx))).differentiableAt (by simp))
    simp only [smul_eq_mul]
    apply tendsto_nhds_unique hleft
    apply (by simpa only [neg_zero] using hright.neg :
      Tendsto (fun n => -(∫ x, fderiv ℝ b x v * f n x ∂μ)) atTop (𝓝 0)).congr
    exact fun n => (hibp n).symm)
  have hmem : ∀ᵐ x ∂μ.withDensity ρ, x ∈ U := hNull
  have hae' := (withDensity_absolutelyContinuous μ ρ).ae_le hae
  filter_upwards [hae', hmem] with x hx hxU using hx hxU

/-- Gradient uniqueness when the values are measured in a fixed reference measure.
Only differentiability of class one inside the open region is required. -/
theorem ae_fderiv_eq_zero_of_domination {m : Measure E} {ρ : E → ℝ≥0∞} {U : Set E}
    (hU : IsOpen U) (hNull : (μ.withDensity ρ) Uᶜ = 0) (hρ : CompactLowerBound μ ρ U)
    (hdom : CompactDomination μ m U) {f : ℕ → E → ℝ} (hs : ∀ n, ContDiffOn ℝ 1 (f n) U)
    (hf : ∀ n, MemLp (f n) 2 m) (hd : ∀ n, MemLp (fderiv ℝ (f n)) 2 (μ.withDensity ρ))
    {G : E → (E →L[ℝ] ℝ)} (hG : MemLp G 2 (μ.withDensity ρ))
    (h0 : Tendsto (fun n => eLpNorm (f n) 2 m) atTop (𝓝 0))
    (hlim : Tendsto (fun n => eLpNorm (fderiv ℝ (f n) - G) 2 (μ.withDensity ρ)) atTop (𝓝 0)) :
    G =ᵐ[μ.withDensity ρ] 0 := by
  let b := Module.finBasis ℝ E
  have hb (j : Fin (Module.finrank ℝ E)) : ∀ᵐ x ∂μ.withDensity ρ, G x (b j) = 0 := by
    let A : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (b j)
    have hD (n : ℕ) := A.comp_memLp' (hd n)
    have hg := A.comp_memLp' hG
    apply ae_directional_eq_zero hU hNull hρ hdom hs hf h0 (b j) hg hD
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

/-- Window gradient uniqueness for functions that are `C¹` only inside the open region. -/
theorem ae_fderiv_eq_zero_contDiffOn {ρ : E → ℝ≥0∞} {U : Set E}
    (hU : IsOpen U) (hNull : (μ.withDensity ρ) Uᶜ = 0) (hρ : CompactLowerBound μ ρ U)
    {f : ℕ → E → ℝ} (hs : ∀ n, ContDiffOn ℝ 1 (f n) U)
    (hf : ∀ n, MemLp (f n) 2 (μ.withDensity ρ))
    (hd : ∀ n, MemLp (fderiv ℝ (f n)) 2 (μ.withDensity ρ))
    {G : E → (E →L[ℝ] ℝ)} (hG : MemLp G 2 (μ.withDensity ρ))
    (h0 : Tendsto (fun n => eLpNorm (f n) 2 (μ.withDensity ρ)) atTop (𝓝 0))
    (hlim : Tendsto (fun n => eLpNorm (fderiv ℝ (f n) - G) 2 (μ.withDensity ρ)) atTop (𝓝 0)) :
    G =ᵐ[μ.withDensity ρ] 0 :=
  ae_fderiv_eq_zero_of_domination hU hNull hρ (compactDomination_of_lowerBound hρ)
    hs hf hd hG h0 hlim

/-- The smooth-core variant of Hamza gradient uniqueness with a weighted-null complement. -/
theorem ae_fderiv_eq_zero' {ρ : E → ℝ≥0∞} {U : Set E}
    (hU : IsOpen U) (hNull : (μ.withDensity ρ) Uᶜ = 0) (hρ : CompactLowerBound μ ρ U)
    {f : ℕ → E → ℝ} (hs : ∀ n, ContDiff ℝ ∞ (f n)) (_hc : ∀ n, HasCompactSupport (f n))
    (hf : ∀ n, MemLp (f n) 2 (μ.withDensity ρ))
    (hd : ∀ n, MemLp (fderiv ℝ (f n)) 2 (μ.withDensity ρ))
    {G : E → (E →L[ℝ] ℝ)} (hG : MemLp G 2 (μ.withDensity ρ))
    (h0 : Tendsto (fun n => eLpNorm (f n) 2 (μ.withDensity ρ)) atTop (𝓝 0))
    (hlim : Tendsto (fun n => eLpNorm (fderiv ℝ (f n) - G) 2 (μ.withDensity ρ)) atTop (𝓝 0)) :
    G =ᵐ[μ.withDensity ρ] 0 :=
  ae_fderiv_eq_zero_contDiffOn hU hNull hρ
    (fun n => ((hs n).of_le (by simp)).contDiffOn) hf hd hG h0 hlim

/-- The same smooth derivative graph as in Hamza, with a weighted-null complement. -/
theorem closure_eq_graph' {ρ : E → ℝ≥0∞} {U : Set E}
    (hU : IsOpen U) (hNull : (μ.withDensity ρ) Uᶜ = 0) (hρ : CompactLowerBound μ ρ U) :
    ∃ T : Lp ℝ 2 (μ.withDensity ρ) →ₗ.[ℝ] Lp (E →L[ℝ] ℝ) 2 (μ.withDensity ρ),
      (smoothGradientGraph (μ.withDensity ρ)).topologicalClosure = T.graph :=
  smoothGradientGraph_closure_eq_graph_of_unique (ae_fderiv_eq_zero' hU hNull hρ)

/-- Componentwise uniqueness from a summed gradient error with a fixed value space.
The error sum uses extended nonnegative reals so that each term is bounded by the sum. -/
theorem ae_fderiv_eq_zero_fixed_sum {ι : Type*} {m : Measure E}
    (ρ : ι → E → ℝ≥0∞) (U : ι → Set E)
    (hU : ∀ j, IsOpen (U j)) (hNull : ∀ j, (μ.withDensity (ρ j)) (U j)ᶜ = 0)
    (hρ : ∀ j, CompactLowerBound μ (ρ j) (U j)) (hdom : ∀ j, CompactDomination μ m (U j))
    {f : ℕ → E → ℝ} (hs : ∀ j n, ContDiffOn ℝ 1 (f n) (U j))
    (hf : ∀ n, MemLp (f n) 2 m)
    (hd : ∀ j n, MemLp (fderiv ℝ (f n)) 2 (μ.withDensity (ρ j)))
    {G : ι → E → (E →L[ℝ] ℝ)} (hG : ∀ j, MemLp (G j) 2 (μ.withDensity (ρ j)))
    (h0 : Tendsto (fun n => eLpNorm (f n) 2 m) atTop (𝓝 0))
    (hlim : Tendsto (fun n => ∑' j, (eLpNorm (fderiv ℝ (f n) - G j) 2
      (μ.withDensity (ρ j))) ^ (2 : ℕ)) atTop (𝓝 0)) :
    ∀ j, G j =ᵐ[μ.withDensity (ρ j)] 0 := by
  intro j
  apply ae_fderiv_eq_zero_of_domination (hU j) (hNull j) (hρ j) (hdom j) (hs j) hf (hd j) (hG j) h0
  have hroot := hlim.ennrpow_const (1 / 2 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ))] at hroot
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hroot (fun _ => bot_le)
  intro n
  have hterm := ENNReal.rpow_le_rpow (ENNReal.le_tsum (f := fun i =>
    (eLpNorm (fderiv ℝ (f n) - G i) 2 (μ.withDensity (ρ i))) ^ (2 : ℕ)) j)
    (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hterm

end Ginibre.Dyn.HamzaWin
