import Mathlib























open MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GinibreLimit

section Portmanteau


variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

omit [MeasurableSpace X] in
/-- The frontier of a strict superlevel set lies in the level set or the discontinuity set. -/
lemma frontier_superlevel_subset (g : X → ℝ) (t : ℝ) :
    frontier {x | t < g x} ⊆ {x | g x = t} ∪ {x | ¬ ContinuousAt g x} := by
  intro x hx
  by_cases hc : ContinuousAt g x
  · left
    rcases lt_trichotomy (g x) t with h | h | h
    · exfalso
      have hn : {y | g y < t} ∈ 𝓝 x := hc.preimage_mem_nhds (Iio_mem_nhds h)
      have hcl := hx.1
      rw [mem_closure_iff_nhds] at hcl
      obtain ⟨y, hy1, hy2⟩ := hcl _ hn
      exact lt_asymm (show g y < t from hy1) (show t < g y from hy2)
    · exact h
    · exfalso
      have hn : {y | t < g y} ∈ 𝓝 x := hc.preimage_mem_nhds (Ioi_mem_nhds h)
      exact hx.2 (mem_interior_iff_mem_nhds.2 hn)
  · right; exact hc

variable [TopologicalSpace.PseudoMetrizableSpace X] [BorelSpace X]

/-- Probability-measure core: nonnegative bounded measurable `g`, continuous `μ`-a.e. -/
theorem tendsto_integral_of_ae_continuous_nonneg {μs : ℕ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ)) {g : X → ℝ} (hgm : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) {C : ℝ} (hgC : ∀ x, g x ≤ C)
    (hcont : ∀ᵐ x ∂(μ : Measure X), ContinuousAt g x) :
    Tendsto (fun n => ∫ x, g x ∂(μs n : Measure X)) atTop (𝓝 (∫ x, g x ∂(μ : Measure X))) := by
  have hint : ∀ ν : ProbabilityMeasure X, Integrable g (ν : Measure X) := fun ν =>
    Integrable.of_bound (C := C) hgm.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]; exact hgC x)
  have hlc : ∀ ν : ProbabilityMeasure X, ∫ x, g x ∂(ν : Measure X)
      = ∫ t in Set.Ioi 0, (ν : Measure X).real {x | t < g x} := fun ν =>
    (hint ν).integral_eq_integral_meas_lt (Eventually.of_forall hg0)
  simp_rw [hlc]
  -- dominated convergence in `t`
  set bound : ℝ → ℝ := (Set.Iic C).indicator (fun _ => (1 : ℝ)) with hbound
  have hbi : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hfin : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Iic C) ≠ ∞ := by
      rw [Measure.restrict_apply measurableSet_Iic]
      refine ne_of_lt (lt_of_le_of_lt (measure_mono (t := Set.Icc 0 C) ?_) ?_)
      · intro z hz; exact ⟨le_of_lt hz.2, hz.1⟩
      · rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    exact (integrableOn_const (C := (1 : ℝ)) hfin).integrable_indicator measurableSet_Iic
  refine tendsto_integral_of_dominated_convergence bound (fun n => ?_) hbi (fun n => ?_) ?_
  · refine (Antitone.measurable fun s t hst => ?_).aestronglyMeasurable
    exact measureReal_mono (fun x hx => lt_of_le_of_lt hst hx)
  · refine Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    by_cases ht : t ≤ C
    · rw [hbound, Set.indicator_of_mem (Set.mem_Iic.2 ht)]
      exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
    · have he : {x | t < g x} = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
        ht (le_of_lt (lt_of_lt_of_le hx (hgC x)))
      rw [he]; simp only [measureReal_empty]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
  · -- a.e. `t` avoids the countably many atoms of `g` under `μ`
    have hcount := Measure.countable_meas_level_set_pos (μ := (μ : Measure X)) hgm
    have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ {t : ℝ | 0 < (μ : Measure X) {a | g a = t}} :=
      hcount.ae_notMem volume
    refine ae_restrict_of_ae (hae.mono fun t ht => ?_)
    have hlev : (μ : Measure X) {a | g a = t} = 0 := by
      simpa [pos_iff_ne_zero] using ht
    have hdisc : (μ : Measure X) {x | ¬ ContinuousAt g x} = 0 := by
      rw [ae_iff] at hcont; exact hcont
    have hfr : (μ : Measure X) (frontier {x | t < g x}) = 0 :=
      measure_mono_null (frontier_superlevel_subset g t)
        (measure_union_null hlev hdisc)
    have key := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ hfr
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp key


/-- Probability-measure form: bounded measurable `f` (`|f| ≤ C`), continuous `μ`-a.e. -/
theorem tendsto_integral_of_ae_continuous_prob {μs : ℕ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ)) {f : X → ℝ} (hfm : Measurable f)
    {C : ℝ} (hfC : ∀ x, |f x| ≤ C) (hcont : ∀ᵐ x ∂(μ : Measure X), ContinuousAt f x) :
    Tendsto (fun n => ∫ x, f x ∂(μs n : Measure X)) atTop (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
  set g : X → ℝ := fun x => f x + C with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    have := neg_abs_le (f x); have := hfC x; simp only [hg]; linarith
  have hgC : ∀ x, g x ≤ C + C := fun x => by
    have := le_abs_self (f x); have := hfC x; simp only [hg]; linarith
  have hfi : ∀ ν : ProbabilityMeasure X, Integrable f (ν : Measure X) := fun ν =>
    Integrable.of_bound (C := C) hfm.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hfC x)
  have hgi : ∀ ν : ProbabilityMeasure X, ∫ x, g x ∂(ν : Measure X)
      = ∫ x, f x ∂(ν : Measure X) + C := fun ν => by
    simp only [hg]
    rw [integral_add (hfi ν) (integrable_const C), integral_const, probReal_univ,
      one_smul]
  have h := tendsto_integral_of_ae_continuous_nonneg (g := g) hμ (hfm.add_const C) hg0 hgC
    (hcont.mono fun x hx => hx.add continuousAt_const)
  simp_rw [hgi] at h
  have h2 := h.sub_const C
  simpa using h2

/-- **Portmanteau for a.e.-continuous bounded tests (finite measures).**
If `σ_n ⇒ σ` weakly as finite measures, and `f` is bounded (`|f| ≤ C`), measurable and continuous
`σ`-a.e., then `∫ f dσ_n → ∫ f dσ`. -/
theorem tendsto_integral_of_ae_continuous {σs : ℕ → FiniteMeasure X} {σ : FiniteMeasure X}
    (hσ : Tendsto σs atTop (𝓝 σ)) {f : X → ℝ} (hfm : Measurable f) {C : ℝ}
    (hfC : ∀ x, |f x| ≤ C) (hcont : ∀ᵐ x ∂(σ : Measure X), ContinuousAt f x) :
    Tendsto (fun n => ∫ x, f x ∂(σs n : Measure X)) atTop (𝓝 (∫ x, f x ∂(σ : Measure X))) := by
  have hmass := hσ.mass
  have hreal : ∀ ν : FiniteMeasure X, (ν : Measure X).real Set.univ = (ν.mass : ℝ) := fun ν => by
    rw [measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  by_cases h0 : σ = 0
  · subst h0
    have hz : ∫ x, f x ∂((0 : FiniteMeasure X) : Measure X) = 0 := by
      rw [FiniteMeasure.toMeasure_zero, integral_zero_measure]
    rw [hz]
    have hm0 : Tendsto (fun n => C * ((σs n).mass : ℝ)) atTop (𝓝 0) := by
      have := (NNReal.continuous_coe.tendsto _).comp hmass
      have hz0 : (0 : FiniteMeasure X).mass = 0 := by
        by_contra h; exact ((FiniteMeasure.mass_nonzero_iff _).1 h) rfl
      simpa [hz0] using this.const_mul C
    refine squeeze_zero_norm (fun n => ?_) hm0
    rw [← hreal]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hfC x)
  · have hmσ : (σ : Measure X) Set.univ ≠ 0 := by
      rw [← FiniteMeasure.ennreal_mass]
      exact_mod_cast (FiniteMeasure.mass_nonzero_iff σ).2 h0
    obtain ⟨x₀, -⟩ := nonempty_of_measure_ne_zero hmσ
    have : Nonempty X := ⟨x₀⟩
    have hnorm := FiniteMeasure.tendsto_normalize_of_tendsto hσ h0
    have hcont' : ∀ᵐ x ∂(σ.normalize : Measure X), ContinuousAt f x := by
      rw [σ.toMeasure_normalize_eq_of_nonzero h0]
      exact Measure.ae_smul_measure hcont _
    have hlim := tendsto_integral_of_ae_continuous_prob hnorm hfm hfC hcont'
    have hrep : ∀ ν : FiniteMeasure X, ν ≠ 0 →
        ∫ x, f x ∂(ν : Measure X) = (ν.mass : ℝ) * ∫ x, f x ∂(ν.normalize : Measure X) := by
      intro ν hν
      rw [ν.toMeasure_normalize_eq_of_nonzero hν, integral_smul_nnreal_measure, NNReal.smul_def,
        smul_eq_mul, ← mul_assoc]
      have hm : (ν.mass : ℝ) ≠ 0 := by
        exact_mod_cast (FiniteMeasure.mass_nonzero_iff ν).2 hν
      rw [NNReal.coe_inv, mul_inv_cancel₀ hm, one_mul]
    have hev : ∀ᶠ n in atTop, σs n ≠ 0 := by
      have hpos : (σ.mass : ℝ) ≠ 0 := by exact_mod_cast (FiniteMeasure.mass_nonzero_iff σ).2 h0
      have := ((NNReal.continuous_coe.tendsto _).comp hmass).eventually_ne hpos
      filter_upwards [this] with n hn
      intro h; apply hn; simp only [Function.comp_apply]; rw [h]
      have hz0 : (0 : FiniteMeasure X).mass = 0 := by
        by_contra h'; exact ((FiniteMeasure.mass_nonzero_iff _).1 h') rfl
      simp [hz0]
    have hprod := ((NNReal.continuous_coe.tendsto _).comp hmass).mul hlim
    rw [hrep σ h0]
    exact hprod.congr' (hev.mono fun n hn => (hrep (σs n) hn).symm)


end Portmanteau

section Domination

variable {Y : Type*} [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Domination of finite measures passes to weak limits (closed sets first, then inner
regularity by closed sets). -/
theorem le_smul_of_tendsto {μs νs : ℕ → FiniteMeasure Y} {μ ν : FiniteMeasure Y} {R : ℝ≥0∞}
    (hR : R ≠ ∞) (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hle : ∀ n, (μs n : Measure Y) ≤ R • (νs n : Measure Y)) :
    (μ : Measure Y) ≤ R • (ν : Measure Y) := by
  -- bounded continuous nonnegative tests
  have htest : ∀ f : Y →ᵇ ℝ≥0,
      ∫⁻ x, f x ∂(μ : Measure Y) ≤ R * ∫⁻ x, f x ∂(ν : Measure Y) := by
    intro f
    have h1 := (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hμ) f
    have h2 := (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hν) f
    have h2' := ENNReal.Tendsto.const_mul h2 (Or.inr hR)
    refine le_of_tendsto_of_tendsto' h1 h2' fun n => ?_
    calc ∫⁻ x, f x ∂(μs n : Measure Y) ≤ ∫⁻ x, f x ∂(R • (νs n : Measure Y)) :=
          lintegral_mono' (hle n) le_rfl
      _ = R * ∫⁻ x, f x ∂(νs n : Measure Y) := lintegral_smul_measure _ _
  -- closed sets
  have hclosed : ∀ F : Set Y, IsClosed F → (μ : Measure Y) F ≤ R * (ν : Measure Y) F := by
    intro F hF
    have h1 := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (μ : Measure Y)
    have h2 := ENNReal.Tendsto.const_mul
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (ν : Measure Y)) (Or.inr hR)
    exact le_of_tendsto_of_tendsto' h1 h2 fun n => htest (hF.apprSeq n)
  -- measurable sets by inner regularity
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨F, hFA, hFc, hF⟩ := hA.exists_isClosed_lt_add (μ := (μ : Measure Y))
    (measure_ne_top _ _) (ε := ε) (by simpa using hε.ne')
  calc (μ : Measure Y) A ≤ (μ : Measure Y) F + ε := hF.le
    _ ≤ R * (ν : Measure Y) F + ε := by gcongr; exact hclosed F hFc
    _ ≤ R * (ν : Measure Y) A + ε := by gcongr

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Domination passes to weak limits, with a continuous transport map.**
If `Φ` is continuous, `(Φ)_# σ_n ≤ R · τ_n` for all `n`, `σ_n ⇒ σ` and `τ_n ⇒ τ`, then
`(Φ)_# σ ≤ R · τ` as Borel measures. -/
theorem map_le_smul_of_tendsto {σs : ℕ → FiniteMeasure X} {σ : FiniteMeasure X}
    {τs : ℕ → FiniteMeasure Y} {τ : FiniteMeasure Y} {Φ : X → Y} (hΦ : Continuous Φ)
    {R : ℝ≥0∞} (hR : R ≠ ∞) (hσ : Tendsto σs atTop (𝓝 σ)) (hτ : Tendsto τs atTop (𝓝 τ))
    (hle : ∀ n, (σs n : Measure X).map Φ ≤ R • (τs n : Measure Y)) :
    (σ : Measure X).map Φ ≤ R • (τ : Measure Y) := by
  have hmap := FiniteMeasure.tendsto_map_of_tendsto_of_continuous σs σ hσ hΦ
  have := le_smul_of_tendsto hR hmap hτ (fun n => by
    rw [FiniteMeasure.toMeasure_map]; exact hle n)
  rwa [FiniteMeasure.toMeasure_map] at this

end Domination

section Threshold

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Threshold relaxation, sequence form.** If the exact source `σE` is below every relaxed
source `σ ℓ`, each relaxed source satisfies `Φ_# σ ℓ ≤ R ℓ · τ` with a fixed finite target `τ`, and
`R ℓ → RE`, then `Φ_# σE ≤ RE · τ`. -/
theorem map_le_smul_of_relax {σ : ℕ → Measure X} {σE : Measure X} {τ : Measure Y}
    [IsFiniteMeasure τ] {Φ : X → Y} (hΦ : Measurable Φ) {R : ℕ → ℝ≥0∞} {RE : ℝ≥0∞}
    (hR : Tendsto R atTop (𝓝 RE)) (hsub : ∀ ℓ, σE ≤ σ ℓ)
    (hle : ∀ ℓ, (σ ℓ).map Φ ≤ R ℓ • τ) : σE.map Φ ≤ RE • τ := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  have hlim : Tendsto (fun ℓ => R ℓ * τ A) atTop (𝓝 (RE * τ A)) :=
    ENNReal.Tendsto.mul_const hR (Or.inr (measure_ne_top τ A))
  refine ge_of_tendsto hlim (Eventually.of_forall fun ℓ => ?_)
  calc σE.map Φ A = σE (Φ ⁻¹' A) := Measure.map_apply hΦ hA
    _ ≤ σ ℓ (Φ ⁻¹' A) := hsub ℓ _
    _ = (σ ℓ).map Φ A := (Measure.map_apply hΦ hA).symm
    _ ≤ (R ℓ • τ) A := hle ℓ A
    _ = R ℓ * τ A := by rw [Measure.smul_apply, smul_eq_mul]





theorem map_le_ofReal_smul_of_relax_params {σ : ℝ → ℝ → Measure X} {τ : Measure Y}
    [IsFiniteMeasure τ] {Φ : X → Y} (hΦ : Measurable Φ) {R : ℝ → ℝ → ℝ}
    (hmono : ∀ M M' δ δ', M ≤ M' → δ' ≤ δ → σ M δ ≤ σ M' δ')
    {M δ : ℝ} {Ms δs : ℕ → ℝ} (hMs : ∀ ℓ, M ≤ Ms ℓ) (hδs : ∀ ℓ, δs ℓ ≤ δ)
    (hR : Tendsto (fun ℓ => R (Ms ℓ) (δs ℓ)) atTop (𝓝 (R M δ)))
    (hle : ∀ ℓ, (σ (Ms ℓ) (δs ℓ)).map Φ ≤ ENNReal.ofReal (R (Ms ℓ) (δs ℓ)) • τ) :
    (σ M δ).map Φ ≤ ENNReal.ofReal (R M δ) • τ :=
  map_le_smul_of_relax hΦ (ENNReal.tendsto_ofReal hR)
    (fun ℓ => hmono M (Ms ℓ) δ (δs ℓ) (hMs ℓ) (hδs ℓ)) hle

/-- The same with continuity of `R` at `(M, δ)` and convergent parameter sequences. -/
theorem map_le_ofReal_smul_of_relax_continuousAt {σ : ℝ → ℝ → Measure X} {τ : Measure Y}
    [IsFiniteMeasure τ] {Φ : X → Y} (hΦ : Measurable Φ) {R : ℝ → ℝ → ℝ}
    (hmono : ∀ M M' δ δ', M ≤ M' → δ' ≤ δ → σ M δ ≤ σ M' δ')
    {M δ : ℝ} {Ms δs : ℕ → ℝ} (hMs : ∀ ℓ, M ≤ Ms ℓ) (hδs : ∀ ℓ, δs ℓ ≤ δ)
    (hMlim : Tendsto Ms atTop (𝓝 M)) (hδlim : Tendsto δs atTop (𝓝 δ))
    (hRc : ContinuousAt (fun p : ℝ × ℝ => R p.1 p.2) (M, δ))
    (hle : ∀ ℓ, (σ (Ms ℓ) (δs ℓ)).map Φ ≤ ENNReal.ofReal (R (Ms ℓ) (δs ℓ)) • τ) :
    (σ M δ).map Φ ≤ ENNReal.ofReal (R M δ) • τ :=
  map_le_ofReal_smul_of_relax_params hΦ hmono hMs hδs
    (hRc.tendsto.comp (hMlim.prodMk_nhds hδlim)) hle

end Threshold

end GinibreLimit
