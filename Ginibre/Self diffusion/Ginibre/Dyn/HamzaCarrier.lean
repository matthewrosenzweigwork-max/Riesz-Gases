import Ginibre.Dyn.HamzaWin
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace Ginibre.Dyn.HamzaCarrier

open MeasureTheory Filter Set Topology Function Ginibre.Dyn.Hamza Ginibre.Dyn.HamzaWin
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace

/-- The chart uses the finite product of planar Lebesgue measures. -/
theorem tuple_volume_eq_pi (d : ℕ) :
    (volume : Measure (Fin d → ℂ)) = Measure.pi (fun _ : Fin d => (volume : Measure ℂ)) :=
  volume_pi

theorem tuple_volume_isAddHaar (d : ℕ) :
    (volume : Measure (Fin d → ℂ)).IsAddHaarMeasure := inferInstance

/-- The same vectors as the tuple chart, carrying the Euclidean norm. -/
abbrev TupleL2 (d : ℕ) := PiLp 2 (fun _ : Fin d => ℂ)

private noncomputable abbrev chartEquiv (d : ℕ) : TupleL2 d ≃L[ℝ] (Fin d → ℂ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)

/-- Precompose a real tuple functional with the Euclidean chart, then apply Riesz. -/
noncomputable def slotGradient (d : ℕ) :
    ((Fin d → ℂ) →L[ℝ] ℝ) ≃L[ℝ] TupleL2 d :=
  ((chartEquiv d).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
    (InnerProductSpace.toDual ℝ (TupleL2 d)).symm.toContinuousLinearEquiv

theorem slotGradient_apply_inner {d : ℕ} (A : (Fin d → ℂ) →L[ℝ] ℝ) (v : TupleL2 d) :
    ⟪slotGradient d A, v⟫ = A (WithLp.ofLp v) :=
  InnerProductSpace.toDual_symm_apply

theorem slotGradient_coordinate {d : ℕ} (A : (Fin d → ℂ) →L[ℝ] ℝ) (i : Fin d) (z : ℂ) :
    ⟪slotGradient d A i, z⟫ = A (Pi.single i z) := by
  rw [← slotGradient_apply_inner A (WithLp.toLp 2 (Pi.single i z))]
  simp [PiLp.inner_apply, apply_ite]

/-- The coordinate is the real gradient obtained by changing just that slot. -/
theorem slotGradient_fderiv_coordinate {d : ℕ} {f : (Fin d → ℂ) → ℝ} {x : Fin d → ℂ}
    (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    fderiv ℝ (fun z : ℂ => f (x + Pi.single i z)) 0 =
      InnerProductSpace.toDual ℝ ℂ (slotGradient d (fderiv ℝ f x) i) := by
  let S : ℂ →L[ℝ] (Fin d → ℂ) := ContinuousLinearMap.single ℝ (fun _ : Fin d => ℂ) i
  have hx : HasFDerivAt (fun z : ℂ => x + S z) S 0 := S.hasFDerivAt.const_add x
  have hx0 : x + S 0 = x := by simp
  have hx' : HasFDerivAt f (fderiv ℝ f x) (x + S 0) := by
    simpa only [hx0] using hf.hasFDerivAt
  have h := hx'.comp 0 hx
  change fderiv ℝ (f ∘ fun z : ℂ => x + S z) 0 = _
  rw [h.fderiv]
  ext z
  exact (slotGradient_coordinate (fderiv ℝ f x) i z).symm

theorem norm_sq_slotGradient {d : ℕ} (A : (Fin d → ℂ) →L[ℝ] ℝ) :
    ‖slotGradient d A‖ ^ 2 = ∑ i : Fin d, ‖slotGradient d A i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ _

private theorem chart_norm_le {d : ℕ} (v : TupleL2 d) : ‖chartEquiv d v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 (PiLp.norm_apply_le v)

private theorem chart_symm_norm_le {d : ℕ} (x : Fin d → ℂ) :
    ‖(chartEquiv d).symm x‖ ≤ Real.sqrt d * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    (∑ i : Fin d, ‖x i‖ ^ 2) ≤ ∑ _i : Fin d, ‖x‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_le_pi_norm x i)
    _ = (d : ℝ) * ‖x‖ ^ 2 := by simp

theorem norm_slotGradient_bounds {d : ℕ} (A : (Fin d → ℂ) →L[ℝ] ℝ) :
    ‖slotGradient d A‖ ≤ ‖A‖ ∧ ‖A‖ ≤ Real.sqrt d * ‖slotGradient d A‖ := by
  let B := A.comp (chartEquiv d).toContinuousLinearMap
  have hB : ‖slotGradient d A‖ = ‖B‖ :=
    (InnerProductSpace.toDual ℝ (TupleL2 d)).symm.norm_map B
  rw [hB]
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_⟩
  · exact (A.le_opNorm (chartEquiv d v)).trans
      (mul_le_mul_of_nonneg_left (chart_norm_le v) (norm_nonneg _))
  · have hx : B ((chartEquiv d).symm x) = A x :=
      congrArg A ((chartEquiv d).apply_symm_apply x)
    rw [← hx]
    calc
      _ ≤ ‖B‖ * ‖(chartEquiv d).symm x‖ := B.le_opNorm _
      _ ≤ ‖B‖ * (Real.sqrt d * ‖x‖) :=
        mul_le_mul_of_nonneg_left (chart_symm_norm_le x) (norm_nonneg _)
      _ = _ := by ring

theorem norm_sq_slotGradient_bounds {d : ℕ} (A : (Fin d → ℂ) →L[ℝ] ℝ) :
    (∑ i : Fin d, ‖slotGradient d A i‖ ^ 2) ≤ ‖A‖ ^ 2 ∧
      ‖A‖ ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, ‖slotGradient d A i‖ ^ 2 := by
  rw [← norm_sq_slotGradient]
  obtain ⟨h₁, h₂⟩ := norm_slotGradient_bounds A
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h₁, ?_⟩
  simpa only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d)] using
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h₂

theorem memLp_slotGradient_iff {d : ℕ} {θ : Measure (Fin d → ℂ)}
    {A : (Fin d → ℂ) → ((Fin d → ℂ) →L[ℝ] ℝ)} :
    MemLp (slotGradient d ∘ A) 2 θ ↔ MemLp A 2 θ := by
  constructor
  · intro h
    simpa [Function.comp_def] using (slotGradient d).symm.toContinuousLinearMap.comp_memLp' h
  · exact (slotGradient d).toContinuousLinearMap.comp_memLp'

private theorem tendsto_eLpNorm_comp {X F G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {θ : Measure X} (L : F →L[ℝ] G) {u : ℕ → X → F}
    (hu : ∀ n, MemLp (u n) 2 θ)
    (h0 : Tendsto (fun n => eLpNorm (u n) 2 θ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (L ∘ u n) 2 θ) atTop (𝓝 0) := by
  have hb := ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.ofReal_ne_top (r := ‖L‖)))
  simp only [mul_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le)
  intro n
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (L.comp_memLp' (hu n)).aestronglyMeasurable
    (Eventually.of_forall fun x => L.le_opNorm (u n x)) 2

/-- The slot-vector and derivative descriptions give the same weighted L² convergence. -/
theorem tendsto_eLpNorm_slotGradient_iff {d : ℕ} {θ : Measure (Fin d → ℂ)}
    {A : ℕ → (Fin d → ℂ) → ((Fin d → ℂ) →L[ℝ] ℝ)}
    {G : (Fin d → ℂ) → ((Fin d → ℂ) →L[ℝ] ℝ)}
    (hA : ∀ n, MemLp (A n) 2 θ) (hG : MemLp G 2 θ) :
    Tendsto (fun n => eLpNorm ((slotGradient d ∘ A n) - (slotGradient d ∘ G)) 2 θ) atTop (𝓝 0) ↔
      Tendsto (fun n => eLpNorm (A n - G) 2 θ) atTop (𝓝 0) := by
  change Tendsto (fun n => eLpNorm (fun x => slotGradient d (A n x) - slotGradient d (G x)) 2 θ)
    atTop (𝓝 0) ↔ Tendsto (fun n => eLpNorm (fun x => A n x - G x) 2 θ) atTop (𝓝 0)
  constructor
  · intro h
    have hs (n : ℕ) :=
      ((memLp_slotGradient_iff.mpr (hA n)).sub (memLp_slotGradient_iff.mpr hG))
    simpa only [Function.comp_def, Pi.sub_apply, ContinuousLinearEquiv.coe_coe, map_sub,
      ContinuousLinearEquiv.symm_apply_apply] using
      tendsto_eLpNorm_comp (slotGradient d).symm.toContinuousLinearMap hs h
  · intro h
    simpa only [Function.comp_def, Pi.sub_apply, ContinuousLinearEquiv.coe_coe, map_sub] using
      tendsto_eLpNorm_comp (slotGradient d).toContinuousLinearMap (fun n => (hA n).sub hG) h

section Window

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}

theorem restrict_eq_withDensity_indicator (hΩ : MeasurableSet Ω) :
    μ.restrict Ω = μ.withDensity (Ω.indicator 1) :=
  (withDensity_indicator_one hΩ).symm

theorem restrict_withDensity_eq_indicator (hΩ : MeasurableSet Ω) (ρ : E → ℝ≥0∞) :
    (μ.restrict Ω).withDensity ρ = μ.withDensity (Ω.indicator ρ) :=
  (withDensity_indicator hΩ ρ).symm

theorem withDensity_indicator_compl (hΩ : MeasurableSet Ω) (ρ : E → ℝ≥0∞) :
    (μ.withDensity (Ω.indicator ρ)) Ωᶜ = 0 := by
  rw [withDensity_indicator hΩ, ← restrict_withDensity hΩ, Measure.restrict_apply hΩ.compl]
  simp

theorem withDensity_indicator_compl_of_null {U : Set E} (hΩ : MeasurableSet Ω)
    (hU : MeasurableSet U) (h : μ (Uᶜ ∩ Ω) = 0) (ρ : E → ℝ≥0∞) :
    (μ.withDensity (Ω.indicator ρ)) Uᶜ = 0 := by
  rw [withDensity_indicator hΩ, withDensity_apply _ hU.compl, Measure.restrict_restrict hU.compl]
  have hz : μ.restrict (Uᶜ ∩ Ω) = 0 := Measure.restrict_eq_zero.mpr h
  rw [hz, lintegral_zero_measure]

variable [NormedAddCommGroup E] [BorelSpace E]

omit [BorelSpace E] in
theorem compactLowerBound_indicator {U : Set E} {ρ : E → ℝ≥0∞}
    (hUΩ : U ⊆ Ω) (hρ : CompactLowerBound μ ρ U) :
    CompactLowerBound μ (Ω.indicator ρ) U := by
  intro K hKU hK
  obtain ⟨c, hc, hb⟩ := hρ K hKU hK
  refine ⟨c, hc, ?_⟩
  filter_upwards [hb] with x hx hKx
  simpa [hUΩ (hKU hKx)] using hx hKx

theorem compactLowerBound_of_restrict {U : Set E} {ρ : E → ℝ≥0∞}
    (hρ : ∀ K : Set E, K ⊆ U → IsCompact K →
      ∃ c : ℝ≥0, 0 < c ∧ ∀ᵐ x ∂μ.restrict K, (c : ℝ≥0∞) ≤ ρ x) :
    CompactLowerBound μ ρ U := by
  intro K hKU hK
  obtain ⟨c, hc, hb⟩ := hρ K hKU hK
  exact ⟨c, hc, (ae_restrict_iff' hK.isClosed.measurableSet).1 hb⟩

theorem compactDomination_window {U : Set E} {σ : E → ℝ≥0∞}
    (hΩ : MeasurableSet Ω) (hUΩ : U ⊆ Ω) (hσ : CompactLowerBound μ σ U) :
    CompactDomination μ ((μ.restrict Ω).withDensity σ) U := by
  rw [restrict_withDensity_eq_indicator hΩ]
  exact compactDomination_of_lowerBound (compactLowerBound_indicator hUΩ hσ)

end Window

/-- The window Hamza criterion in slot-gradient coordinates for the finite tuple chart. -/
theorem ae_slotGradient_eq_zero_window {d : ℕ} {Ω U : Set (Fin d → ℂ)}
    (hΩ : MeasurableSet Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hNull : volume (Uᶜ ∩ Ω) = 0) (ρ : (Fin d → ℂ) → ℝ≥0∞)
    (hρ : ∀ K : Set (Fin d → ℂ), K ⊆ U → IsCompact K →
      ∃ c : ℝ≥0, 0 < c ∧ ∀ᵐ x ∂volume.restrict K, (c : ℝ≥0∞) ≤ ρ x)
    {f : ℕ → (Fin d → ℂ) → ℝ} (hs : ∀ n, ContDiffOn ℝ 1 (f n) U)
    {G : (Fin d → ℂ) → TupleL2 d} :
    let θ := (volume.restrict Ω).withDensity ρ
    (∀ n, MemLp (f n) 2 θ) → (∀ n, MemLp (slotGradient d ∘ fderiv ℝ (f n)) 2 θ) →
    MemLp G 2 θ → Tendsto (fun n => eLpNorm (f n) 2 θ) atTop (𝓝 0) →
    Tendsto (fun n => eLpNorm ((slotGradient d ∘ fderiv ℝ (f n)) - G) 2 θ) atTop (𝓝 0) →
    G =ᵐ[θ] 0 := by
  intro θ hf hd hG h0 hlim
  let B := (slotGradient d).symm ∘ G
  have hB : MemLp B 2 θ := (slotGradient d).symm.toContinuousLinearMap.comp_memLp' hG
  have he : slotGradient d ∘ B = G := funext fun x => (slotGradient d).apply_symm_apply (G x)
  have hd' (n : ℕ) := memLp_slotGradient_iff.mp (hd n)
  have hlim' := (tendsto_eLpNorm_slotGradient_iff hd' hB).mp (by rwa [he])
  have hw : θ = volume.withDensity (Ω.indicator ρ) := restrict_withDensity_eq_indicator hΩ ρ
  rw [hw] at hf hd' hB h0 hlim'
  have hb := ae_fderiv_eq_zero_contDiffOn hU
    (withDensity_indicator_compl_of_null hΩ hU.measurableSet hNull ρ)
    (compactLowerBound_indicator hUΩ (compactLowerBound_of_restrict hρ)) hs hf hd' hB h0 hlim'
  rw [← hw] at hb
  filter_upwards [hb] with x hx
  calc
    G x = slotGradient d (B x) := ((slotGradient d).apply_symm_apply (G x)).symm
    _ = 0 := by rw [hx, Pi.zero_apply, map_zero]

section Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {ι : Type*}

/-- The raw graph with one value class and a derivative class for each weight. -/
noncomputable def fixedGradientGraph (m : Measure E) (θ : ι → Measure E) (U : ι → Set E)
    (hU : ∀ j, IsOpen (U j)) (hNull : ∀ j, θ j (U j)ᶜ = 0) :
    Submodule ℝ (Lp ℝ 2 m × (∀ j, Lp (E →L[ℝ] ℝ) 2 (θ j))) where
  carrier := {p | ∃ f : E → ℝ, (∀ j, ContDiffOn ℝ 1 f (U j)) ∧ f =ᵐ[m] p.1 ∧
    ∀ j, fderiv ℝ f =ᵐ[θ j] p.2 j}
  zero_mem' := by
    refine ⟨0, fun _ => contDiffOn_const, (Lp.coeFn_zero ℝ 2 m).symm, fun j => ?_⟩
    change fderiv ℝ (0 : E → ℝ) =ᵐ[θ j] (↑(0 : Lp (E →L[ℝ] ℝ) 2 (θ j)))
    simpa only [fderiv_zero] using (Lp.coeFn_zero (E →L[ℝ] ℝ) 2 (θ j)).symm
  add_mem' := by
    rintro p q ⟨f, hfs, hfv, hfd⟩ ⟨g, hgs, hgv, hgd⟩
    refine ⟨f + g, fun j => (hfs j).add (hgs j), (hfv.add hgv).trans (Lp.coeFn_add _ _).symm,
      fun j => ?_⟩
    have hmem : ∀ᵐ x ∂θ j, x ∈ U j := hNull j
    have he : fderiv ℝ (f + g) =ᵐ[θ j] fderiv ℝ f + fderiv ℝ g := by
      filter_upwards [hmem] with x hx
      exact fderiv_add ((hfs j).differentiableOn_one.differentiableAt ((hU j).mem_nhds hx))
        ((hgs j).differentiableOn_one.differentiableAt ((hU j).mem_nhds hx))
    exact he.trans (((hfd j).add (hgd j)).trans (Lp.coeFn_add _ _).symm)
  smul_mem' := by
    rintro c p ⟨f, hfs, hfv, hfd⟩
    refine ⟨c • f, fun j => (hfs j).const_smul c, (hfv.const_smul c).trans (Lp.coeFn_smul _ _).symm,
      fun j => ?_⟩
    rw [fderiv_const_smul_field]
    exact ((hfd j).const_smul c).trans (Lp.coeFn_smul _ _).symm

variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]

/-- The product closure has trivial vertical kernel. Each coordinate can be tested on
a sequence in the corresponding projected graph, even for an arbitrary index type. -/
theorem fixedGradientGraph_vertical {m : Measure E} (ρ : ι → E → ℝ≥0∞) (U : ι → Set E)
    (hU : ∀ j, IsOpen (U j)) (hNull : ∀ j, (μ.withDensity (ρ j)) (U j)ᶜ = 0)
    (hρ : ∀ j, CompactLowerBound μ (ρ j) (U j)) (hdom : ∀ j, CompactDomination μ m (U j)) :
    let θ := fun j => μ.withDensity (ρ j)
    ∀ {v : ∀ j, Lp (E →L[ℝ] ℝ) 2 (θ j)},
      (0, v) ∈ (fixedGradientGraph m θ U hU hNull).topologicalClosure → v = 0 := by
  intro θ v hv
  let S := fixedGradientGraph m θ U hU hNull
  funext j
  let proj : (Lp ℝ 2 m × (∀ i, Lp (E →L[ℝ] ℝ) 2 (θ i))) →
      Lp ℝ 2 m × Lp (E →L[ℝ] ℝ) 2 (θ j) := fun p => (p.1, p.2 j)
  have hp : Continuous proj := continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)
  have hv' : ((0, v) : Lp ℝ 2 m × (∀ i, Lp (E →L[ℝ] ℝ) 2 (θ i))) ∈ closure (S : Set _) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hv
  have hj : proj (0, v) ∈ closure (proj '' (S : Set _)) :=
    image_closure_subset_closure_image hp (mem_image_of_mem proj hv')
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hj
  have hchart (n : ℕ) : ∃ f : E → ℝ, ContDiffOn ℝ 1 f (U j) ∧ f =ᵐ[m] (s n).1 ∧
      fderiv ℝ f =ᵐ[θ j] (s n).2 := by
    obtain ⟨p, hp, hps⟩ := hs n
    obtain ⟨f, hfs, hfv, hfd⟩ := hp
    rw [← hps]
    exact ⟨f, hfs j, hfv, hfd j⟩
  choose f hfs hfv hfd using hchart
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => (s n).1) 0).mp
    (continuous_fst.continuousAt.tendsto.comp hlim)
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => (s n).2) (v j)).mp
    (continuous_snd.continuousAt.tendsto.comp hlim)
  have h0 : Tendsto (fun n => eLpNorm (f n) 2 m) atTop (𝓝 0) := by
    apply h1.congr
    intro n
    apply eLpNorm_congr_ae
    simpa only [sub_zero] using ((hfv n).symm.sub (Lp.coeFn_zero ℝ 2 m))
  have hd : Tendsto (fun n => eLpNorm (fderiv ℝ (f n) - (v j : E → (E →L[ℝ] ℝ))) 2 (θ j))
      atTop (𝓝 0) := by
    apply h2.congr
    exact fun n => eLpNorm_congr_ae (EventuallyEq.sub (hfd n).symm EventuallyEq.rfl)
  exact Lp.eq_zero_iff_ae_eq_zero.mpr (ae_fderiv_eq_zero_of_domination
    (hU j) (hNull j) (hρ j) (hdom j) hfs
    (fun n => (Lp.memLp (s n).1).ae_eq (hfv n).symm)
    (fun n => (Lp.memLp (s n).2).ae_eq (hfd n).symm) (Lp.memLp (v j)) h0 hd)

/-- Closability over the fixed value measure, in the product topology on the
weighted L² gradient classes. -/
theorem fixedGradientGraph_closure_eq_graph {m : Measure E} (ρ : ι → E → ℝ≥0∞) (U : ι → Set E)
    (hU : ∀ j, IsOpen (U j)) (hNull : ∀ j, (μ.withDensity (ρ j)) (U j)ᶜ = 0)
    (hρ : ∀ j, CompactLowerBound μ (ρ j) (U j)) (hdom : ∀ j, CompactDomination μ m (U j)) :
    let θ := fun j => μ.withDensity (ρ j)
    ∃ T : Lp ℝ 2 m →ₗ.[ℝ] (∀ j, Lp (E →L[ℝ] ℝ) 2 (θ j)),
      (fixedGradientGraph m θ U hU hNull).topologicalClosure = T.graph := by
  let S := (fixedGradientGraph m (fun j => μ.withDensity (ρ j)) U hU hNull).topologicalClosure
  refine ⟨S.toLinearPMap, (S.toLinearPMap_graph_eq ?_).symm⟩
  rintro ⟨u, v⟩ hv hu
  change u = 0 at hu
  subst u
  exact fixedGradientGraph_vertical ρ U hU hNull hρ hdom hv

end Graph

end Ginibre.Dyn.HamzaCarrier
