import Ginibre.Dyn.VanIdentification
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-! Simultaneous Borel versions of probability rows on the raw path σ-algebra. -/

namespace Ginibre.OsadaMatch

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Every measurable evaluation is measurable in the completion of each finite start law. -/
def UniversallyMeasurableRows (p : α → Measure β) : Prop :=
  ∀ (ν : Measure α) [IsFiniteMeasure ν], ∀ s : Set β, MeasurableSet s →
    NullMeasurable (fun x => p x s) ν

/-- The pinned unmarked continuous-path σ-algebra is countably generated. -/
theorem uPath_countablyGenerated :
    MeasurableSpace.CountablyGenerated Ginibre.Dyn.VanIdentification.UPath := by
  infer_instance

/-- A countable family of scalar versions gives one Borel set on which the original
probability rows can be kept intact. A fixed probability row is used off that set. -/
theorem exists_markovKernel_version_of_piSystem (μ : Measure α) (p : α → Measure β)
    (hp : ∀ x, IsProbabilityMeasure (p x)) {S : Set (Set β)}
    (hSc : S.Countable) (hS : ‹MeasurableSpace β› = MeasurableSpace.generateFrom S)
    (hPi : IsPiSystem S)
    (hEval : ∀ s ∈ S, NullMeasurable (fun x => p x s) μ) :
    ∃ (R : Kernel α β) (G : Set α), IsMarkovKernel R ∧ MeasurableSet G ∧
      μ Gᶜ = 0 ∧ ∀ x ∈ G, R x = p x := by
  classical
  by_cases hα : Nonempty α
  · let f (s : S) := (hEval s s.property).aemeasurable.mk (fun x => p x s)
    have hf (s : S) : Measurable (f s) := (hEval s s.property).aemeasurable.measurable_mk
    have hEq (s : S) : ∀ᵐ x ∂μ, p x s = f s x :=
      (hEval s s.property).aemeasurable.ae_eq_mk
    let _ : Countable S := hSc.to_subtype
    have hAll : ∀ᵐ x ∂μ, ∀ s : S, p x s = f s x := ae_all_iff.2 hEq
    let bad : Set α := {x | ¬ ∀ s : S, p x s = f s x}
    let G : Set α := (toMeasurable μ bad)ᶜ
    have hG : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
    have hGfull : μ Gᶜ = 0 := by
      change μ ((toMeasurable μ bad)ᶜ)ᶜ = 0
      rw [compl_compl, measure_toMeasurable]
      exact ae_iff.1 hAll
    have hGagree (x : α) (hx : x ∈ G) (s : S) : p x s = f s x := by
      by_contra hne
      exact hx (subset_toMeasurable μ bad (show x ∈ bad from fun h => hne (h s)))
    let p₀ := p (Classical.choice hα)
    let r := G.piecewise p (fun _ => p₀)
    let hr (x : α) : IsProbabilityMeasure (r x) := by
      by_cases hx : x ∈ G
      · simpa [r, hx] using hp x
      · simpa [r, hx, p₀] using hp (Classical.choice hα)
    have hmeas : Measurable r := by
      apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hS hPi
      intro s hs
      let t : S := ⟨s, hs⟩
      have heq : (fun x => r x s) = G.piecewise (f t) (fun _ => p₀ s) := by
        funext x
        by_cases hx : x ∈ G
        · simpa [r, hx] using hGagree x hx t
        · simp [r, hx]
      rw [heq]
      exact (hf t).piecewise hG measurable_const
    let R : Kernel α β := ⟨r, hmeas⟩
    refine ⟨R, G, ⟨hr⟩, hG, hGfull, ?_⟩
    intro x hx
    exact Set.piecewise_eq_of_mem G p (fun _ => p₀) hx
  · let _ : IsEmpty α := not_nonempty_iff.mp hα
    exact ⟨⟨p, measurable_of_empty p⟩, univ, ⟨hp⟩, MeasurableSet.univ,
      by simp, fun _ _ => rfl⟩

/-- All measurable scalar evaluations suffice for a simultaneous version. -/
theorem exists_markovKernel_version_of_evaluations [MeasurableSpace.CountablyGenerated β]
    (μ : Measure α) (p : α → Measure β) (hp : ∀ x, IsProbabilityMeasure (p x))
    (hEval : ∀ s : Set β, MeasurableSet s → NullMeasurable (fun x => p x s) μ) :
    ∃ (R : Kernel α β) (G : Set α), IsMarkovKernel R ∧ MeasurableSet G ∧
      μ Gᶜ = 0 ∧ ∀ x ∈ G, R x = p x := by
  classical
  let base := MeasurableSpace.natGeneratingSequence β
  let basic (t : Finset ℕ) : Set β := ⋂ n ∈ t, base n
  let S := range basic
  have hBasic (t : Finset ℕ) : MeasurableSet (basic t) :=
    MeasurableSet.biInter t.countable_toSet fun n _ =>
      MeasurableSpace.measurableSet_natGeneratingSequence n
  have hS : ‹MeasurableSpace β› = MeasurableSpace.generateFrom S := by
    apply le_antisymm
    · rw [← MeasurableSpace.generateFrom_natGeneratingSequence β]
      apply MeasurableSpace.generateFrom_mono
      rintro _ ⟨n, rfl⟩
      exact ⟨{n}, by simp [basic, base]⟩
    · exact MeasurableSpace.generateFrom_le (by rintro _ ⟨t, rfl⟩; exact hBasic t)
  have hPi : IsPiSystem S := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
    exact ⟨s ∪ t, by ext x; simp [basic, or_imp, forall_and]⟩
  refine exists_markovKernel_version_of_piSystem μ p hp (countable_range _) hS hPi ?_
  rintro _ ⟨t, rfl⟩
  exact hEval _ (hBasic t)

/-- Universally measurable probability rows have a Borel Markov kernel version
for any finite start law, with equality of full measures on a single Borel conull set. -/
theorem exists_markovKernel_version [MeasurableSpace.CountablyGenerated β]
    (μ : Measure α) [IsFiniteMeasure μ] (p : α → Measure β)
    (hp : ∀ x, IsProbabilityMeasure (p x)) (h : UniversallyMeasurableRows p) :
    ∃ (R : Kernel α β) (G : Set α), IsMarkovKernel R ∧ MeasurableSet G ∧
      μ Gᶜ = 0 ∧ ∀ x ∈ G, R x = p x :=
  exists_markovKernel_version_of_evaluations μ p hp (h μ)

/-- A simultaneous version can keep its agreement set inside a supplied Borel
conull domain, as needed when the raw family comes from a q.e. construction. -/
theorem exists_markovKernel_version_on [MeasurableSpace.CountablyGenerated β]
    (μ : Measure α) [IsFiniteMeasure μ] (p : α → Measure β)
    (hp : ∀ x, IsProbabilityMeasure (p x)) (h : UniversallyMeasurableRows p)
    {G₀ : Set α} (hG₀ : MeasurableSet G₀) (hFull : μ G₀ᶜ = 0) :
    ∃ (R : Kernel α β) (G : Set α), IsMarkovKernel R ∧ MeasurableSet G ∧
      μ Gᶜ = 0 ∧ G ⊆ G₀ ∧ ∀ x ∈ G, R x = p x := by
  obtain ⟨R, G, hR, hG, hGfull, heq⟩ := exists_markovKernel_version μ p hp h
  refine ⟨R, G ∩ G₀, hR, hG.inter hG₀, ?_, inter_subset_right, fun x hx => heq x hx.1⟩
  rw [compl_inter]
  exact measure_union_null hGfull hFull

/-- Agreement of full rows transfers any almost-everywhere row predicate. -/
theorem ae_row_iff {μ : Measure α} {R : Kernel α β} {p : α → Measure β}
    (h : ∀ᵐ x ∂μ, R x = p x) (Q : α → Measure β → Prop) :
    (∀ᵐ x ∂μ, Q x (R x)) ↔ ∀ᵐ x ∂μ, Q x (p x) := by
  apply eventually_congr
  filter_upwards [h] with x hx using by rw [hx]

/-- The Borel mixture integrates the unchanged evaluations of the raw rows. -/
theorem bind_apply_eq_lintegral_raw {μ : Measure α} {R : Kernel α β} {p : α → Measure β}
    (h : ∀ᵐ x ∂μ, R x = p x) {s : Set β} (hs : MeasurableSet s) :
    μ.bind R s = ∫⁻ x, p x s ∂μ := by
  rw [Measure.bind_apply hs R.aemeasurable]
  exact lintegral_congr_ae (h.mono fun x hx => congrArg (fun m : Measure β => m s) hx)

/-- The raw row function is a.e. measurable into the Giry measurable space. -/
theorem aemeasurable_raw_of_ae_kernel {μ : Measure α} {R : Kernel α β} {p : α → Measure β}
    (h : ∀ᵐ x ∂μ, R x = p x) : AEMeasurable p μ :=
  R.aemeasurable.congr h

/-- Mathlib's bind is defined for the raw rows via their a.e. measurability. -/
theorem bind_eq_bind_raw {μ : Measure α} {R : Kernel α β} {p : α → Measure β}
    (h : ∀ᵐ x ∂μ, R x = p x) : μ.bind R = μ.bind p := by
  ext s hs
  rw [Measure.bind_apply hs (aemeasurable_raw_of_ae_kernel h)]
  exact bind_apply_eq_lintegral_raw h hs

/-- The scalar finite-law interface is equivalent to the paper contract of
whole-row null measurability under every probability start law. -/
theorem universallyMeasurableRows_iff_probability_nullMeasurable
    [MeasurableSpace.CountablyGenerated β] (p : α → Measure β)
    (hp : ∀ x, IsProbabilityMeasure (p x)) :
    UniversallyMeasurableRows p ↔
      ∀ ν : ProbabilityMeasure α, NullMeasurable p (ν : Measure α) := by
  constructor
  · intro h ν
    obtain ⟨R, G, _, _, hFull, heq⟩ := exists_markovKernel_version (ν : Measure α) p hp h
    have hae : ∀ᵐ x ∂(ν : Measure α), R x = p x :=
      (ae_iff.2 hFull).mono heq
    exact (aemeasurable_raw_of_ae_kernel hae).nullMeasurable
  · intro h ν _ s hs t ht
    by_cases hν : ν = 0
    · subst ν
      exact NullMeasurableSet.of_null (by simp)
    · let c : ℝ≥0∞ := (ν univ)⁻¹
      have hfin : ν univ ≠ ⊤ := measure_ne_top ν univ
      have hpos : ν univ ≠ 0 := fun hz => hν (Measure.measure_univ_eq_zero.mp hz)
      have hc : c ≠ 0 := ENNReal.inv_ne_zero.2 hfin
      let ρ : ProbabilityMeasure α := ⟨c • ν, ⟨by
        rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.inv_mul_cancel hpos hfin⟩⟩
      have hm : NullMeasurable (fun x => p x s) (c • ν) :=
        (Measure.measurable_coe hs).comp_nullMeasurable (h ρ)
      exact (nullMeasurableSet_smul_measure_iff hc).1 (hm ht)

end Ginibre.OsadaMatch

