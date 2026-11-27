import Ginibre.Witness.Center
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Null modifications of starting measures and row families in the fixed-label collapse test. -/

namespace Ginibre.OsadaMatch

open Set Filter MeasureTheory ProbabilityTheory GinibreCenter
open scoped NNReal BoundedContinuousFunction

variable {α Ω W E : Type*} [MeasurableSpace α] [MeasurableSpace Ω] [MeasurableSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The single bad event in the published fixed-label collapse statement. -/
def collapseBad (K : Ω → Measure W) (X : ℕ → W → C(ℝ≥0, E)) (i : ℕ)
    (F : C(ℝ≥0, E) →ᵇ ℝ) (κ ε : ℝ) : Set Ω :=
  {x | κ < |∫ w, F (rescale ε (X i w)) ∂(K x) - F 0|}

/-- Equality of full rows gives a.e. equality of each bad event, with the same
row-agreement event for every choice of test and scaling. -/
theorem collapseBad_ae_eq {P : Measure Ω} {K K' : Ω → Measure W} (h : K =ᵐ[P] K')
    (X : ℕ → W → C(ℝ≥0, E)) (i : ℕ) (F : C(ℝ≥0, E) →ᵇ ℝ) (κ ε : ℝ) :
    collapseBad K X i F κ ε =ᵐ[P] collapseBad K' X i F κ ε :=
  h.mono fun x hx => by simp only [collapseBad, mem_ofPred_eq, hx]

/-- The published collapse assertion depends only on the a.e. version of its rows. -/
theorem publishedCollapse_congr_rows {P : Measure Ω} {K K' : Ω → Measure W}
    {X : ℕ → W → C(ℝ≥0, E)} (h : K =ᵐ[P] K') :
    PublishedCollapse P K X ↔ PublishedCollapse P K' X := by
  have hProb (i : ℕ) (F : C(ℝ≥0, E) →ᵇ ℝ) (κ : ℝ) :
      (fun ε => P (collapseBad K X i F κ ε)) =
        (fun ε => P (collapseBad K' X i F κ ε)) :=
    funext fun ε => measure_congr (collapseBad_ae_eq h X i F κ ε)
  constructor
  · intro hc i F κ hκ
    change Tendsto (fun ε => P (collapseBad K' X i F κ ε)) _ _
    rw [← hProb i F κ]
    exact hc i F κ hκ
  · intro hc i F κ hκ
    change Tendsto (fun ε => P (collapseBad K X i F κ ε)) _ _
    rw [hProb i F κ]
    exact hc i F κ hκ

/-- The published collapse assertion respects equality of start laws. -/
theorem publishedCollapse_congr_start {P P' : Measure Ω} {K : Ω → Measure W}
    {X : ℕ → W → C(ℝ≥0, E)} (h : P = P') :
    PublishedCollapse P K X ↔ PublishedCollapse P' K X := by
  subst P'
  rfl

private theorem continuous_rescale (ε : ℝ) :
    Continuous (rescale ε : C(ℝ≥0, E) → C(ℝ≥0, E)) := by
  let clock : C(ℝ≥0, ℝ≥0) :=
    ⟨fun t => Real.toNNReal ((t : ℝ) / ε ^ 2),
      continuous_real_toNNReal.comp (NNReal.continuous_coe.div_const _)⟩
  let scale : C(E, E) := ⟨fun x => ε • x, continuous_id.const_smul ε⟩
  change Continuous (fun γ : C(ℝ≥0, E) => scale.comp (γ.comp clock))
  exact (ContinuousMap.continuous_postcomp scale).comp (ContinuousMap.continuous_precomp clock)

/-- A Borel row version and a measurable trajectory make every collapse test
event measurable in the completion of the starting law. -/
theorem collapseBad_nullMeasurableSet {P : Measure Ω} {K : Ω → Measure W}
    (hK : AEMeasurable K P) {X : ℕ → W → C(ℝ≥0, E)} (hX : ∀ i, Measurable (X i))
    (i : ℕ) (F : C(ℝ≥0, E) →ᵇ ℝ) (κ ε : ℝ) :
    NullMeasurableSet (collapseBad K X i F κ ε) P := by
  let R : Kernel Ω W := ⟨hK.mk K, hK.measurable_mk⟩
  have hTest : Measurable (fun w => F (rescale ε (X i w))) :=
    F.continuous.measurable.comp ((continuous_rescale ε).measurable.comp (hX i))
  have hInt : Measurable (fun x => ∫ w, F (rescale ε (X i w)) ∂(R x)) :=
    (hTest.stronglyMeasurable.integral_kernel (κ := R)).measurable
  have hBad : MeasurableSet (collapseBad R X i F κ ε) :=
    measurableSet_lt measurable_const (hInt.sub measurable_const).abs
  exact hBad.nullMeasurableSet.congr (collapseBad_ae_eq hK.ae_eq_mk X i F κ ε).symm

/-- A label pushforward evaluates each collapse probability on its unmarked
pullback. A Borel a.e. version suffices for the raw row family. -/
theorem collapseBad_map_apply (μ : Measure α) {ell : α → Ω} (hell : Measurable ell)
    {K : Ω → Measure W} (hK : AEMeasurable K (μ.map ell))
    {X : ℕ → W → C(ℝ≥0, E)} (hX : ∀ i, Measurable (X i))
    (i : ℕ) (F : C(ℝ≥0, E) →ᵇ ℝ) (κ ε : ℝ) :
    μ.map ell (collapseBad K X i F κ ε) = μ (collapseBad (K ∘ ell) X i F κ ε) :=
  Measure.map_apply₀ hell.aemeasurable (collapseBad_nullMeasurableSet hK hX i F κ ε)

/-- Collapse under the labelled start law is equivalent to collapse of the
pulled-back rows under the unmarked start law. -/
theorem publishedCollapse_map_iff (μ : Measure α) {ell : α → Ω} (hell : Measurable ell)
    {K : Ω → Measure W} (hK : AEMeasurable K (μ.map ell))
    {X : ℕ → W → C(ℝ≥0, E)} (hX : ∀ i, Measurable (X i)) :
    PublishedCollapse (μ.map ell) K X ↔ PublishedCollapse μ (K ∘ ell) X := by
  have hProb (i : ℕ) (F : C(ℝ≥0, E) →ᵇ ℝ) (κ : ℝ) :
      (fun ε => μ.map ell (collapseBad K X i F κ ε)) =
        (fun ε => μ (collapseBad (K ∘ ell) X i F κ ε)) :=
    funext fun ε => collapseBad_map_apply μ hell hK hX i F κ ε
  constructor
  · intro hc i F κ hκ
    change Tendsto (fun ε => μ (collapseBad (K ∘ ell) X i F κ ε)) _ _
    rw [← hProb i F κ]
    exact hc i F κ hκ
  · intro hc i F κ hκ
    change Tendsto (fun ε => μ.map ell (collapseBad K X i F κ ε)) _ _
    rw [hProb i F κ]
    exact hc i F κ hκ

/-- The measurable label may be replaced by an a.e.-equal label map. -/
theorem publishedCollapse_map_label_congr {μ : Measure α} {ell ell' : α → Ω}
    {K : Ω → Measure W} {X : ℕ → W → C(ℝ≥0, E)} (h : ell =ᵐ[μ] ell') :
    PublishedCollapse (μ.map ell) K X ↔ PublishedCollapse (μ.map ell') K X :=
  publishedCollapse_congr_start (Measure.map_congr h)

/-- When the label is a Borel embedding on a Borel conull domain, agreement of
rows at labelled configurations implies agreement under the labelled start law,
even for raw, non-Borel row functions. -/
theorem ae_rows_map_of_ae_comp_on {μ : Measure α} {ell : α → Ω} (hell : Measurable ell)
    {G : Set α} (hG : MeasurableSet G) (hFull : μ Gᶜ = 0)
    (hemb : MeasurableEmbedding (fun x : G => ell x))
    {K K' : Ω → Measure W} (h : (K ∘ ell) =ᵐ[μ] (K' ∘ ell)) :
    K =ᵐ[μ.map ell] K' := by
  let bad : Set α := {x | K (ell x) ≠ K' (ell x)}
  let good := G ∩ (toMeasurable μ bad)ᶜ
  have hg : MeasurableSet good := hG.inter (measurableSet_toMeasurable _ _).compl
  have hμbad : μ bad = 0 := ae_iff.1 h
  have hae : ∀ᵐ x ∂μ, x ∈ good := by
    filter_upwards [ae_iff.2 hFull, ae_iff.2 (by rwa [compl_compl, measure_toMeasurable] :
        μ ((toMeasurable μ bad)ᶜ)ᶜ = 0)] with x hx hxb
    exact ⟨hx, hxb⟩
  have himg : MeasurableSet (ell '' good) := by
    have heq : ell '' good =
        (fun x : G => ell x) '' (Subtype.val ⁻¹' good : Set G) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx.1⟩, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [heq]
    exact hemb.measurableSet_image.2 (measurable_subtype_coe hg)
  have hImgFull : ∀ᵐ y ∂μ.map ell, y ∈ ell '' good :=
    (ae_map_iff hell.aemeasurable himg).2 (hae.mono fun x hx => mem_image_of_mem ell hx)
  filter_upwards [hImgFull] with y hy
  obtain ⟨x, hx, rfl⟩ := hy
  by_contra hne
  exact hx.2 (subset_toMeasurable μ bad hne)

end Ginibre.OsadaMatch

