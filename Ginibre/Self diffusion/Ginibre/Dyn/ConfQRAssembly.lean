import Ginibre.Dyn.ConfFormNest
import Ginibre.Dyn.ConfQuasiRegular
import Ginibre.Dyn.GinForm

/-! Quasi-regularity and support capacity for the closed unmarked Ginibre form. -/

namespace Ginibre.Dyn.ConfQRAssembly

open Filter Function MeasureTheory Set Topology
open Ginibre.Dirichlet Ginibre.ConfSpace
open Ginibre.Dyn.UnmarkedCore Ginibre.Dyn.UnmarkedForm
open Ginibre.Dyn.ConfFormNest Ginibre.Dyn.ConfQuasiRegular Ginibre.Dyn.GinForm
open scoped ENNReal

noncomputable section

section ClosedFormPredicates

variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure X} (F : ClosedForm (Lp ℝ 2 m) D)

/-- The supported parts are dense in the exact form norm supplied by the closed form. -/
def FormNest (K : ℕ → Set X) : Prop :=
  Monotone K ∧ (∀ n, IsClosed (K n)) ∧
    Dense (⋃ n, (supported m F.incl (K n) : Set D))

def FormExceptional (N : Set X) : Prop :=
  ∃ K : ℕ → Set X, FormNest F K ∧ N ⊆ (⋃ n, K n)ᶜ

/-- Each quasi-continuous function may use its own form nest. -/
def FormQuasiContinuous (f : X → ℝ) : Prop :=
  Measurable f ∧ ∃ K : ℕ → Set X, FormNest F K ∧
    ∀ n, Continuous (fun x : K n => f x.1)

/-- The three quasi-regularity clauses for a closed form on its value space. -/
def QuasiRegular : Prop :=
  (∃ K : ℕ → Set X, FormNest F K ∧ ∀ n, IsCompact (K n)) ∧
    Dense {u : D | ∃ f : X → ℝ, (⇑(F.incl u)) =ᵐ[m] f ∧ FormQuasiContinuous F f} ∧
    ∃ (s : Set (D × (X → ℝ))) (N : Set X), s.Countable ∧ FormExceptional F N ∧
      (∀ p ∈ s, (⇑(F.incl p.1)) =ᵐ[m] p.2 ∧ FormQuasiContinuous F p.2) ∧
      ∀ x y : X, x ∉ N → y ∉ N → x ≠ y → ∃ p ∈ s, p.2 x ≠ p.2 y

/-- FOT (C.1)–(C.3). The algebra is generated over ℝ without a requirement that it contain 1. -/
def FOTConditionC : Prop :=
  ∃ s : Set (X → ℝ), s.Countable ∧
    (∀ f ∈ NonUnitalAlgebra.adjoin ℝ s, Continuous f ∧ (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) ∧
      ∃ u : D, (⇑(F.incl u)) =ᵐ[m] f) ∧
    Dense {u : D | ∃ f ∈ NonUnitalAlgebra.adjoin ℝ s, (⇑(F.incl u)) =ᵐ[m] f} ∧
    (∀ x y : X, x ≠ y → ∃ f ∈ NonUnitalAlgebra.adjoin ℝ s, f x ≠ f y) ∧
    ∀ x : X, ∃ f ∈ NonUnitalAlgebra.adjoin ℝ s, f x ≠ 0

/-- Energy-capacity tightness for the outer 1-capacity. -/
def TightCapacity : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧ capacity m F.incl F.energy Kᶜ < ε

private theorem quasiRegular_of_continuous_family [OpensMeasurableSpace X] {Y : Type*}
    {K : ℕ → Set X} (hn : FormNest F K) (hc : ∀ n, IsCompact (K n))
    (s : Set Y) (u : Y → D) (f : Y → X → ℝ)
    (hcount : s.Countable) (hdense : Dense (u '' s))
    (hrep : ∀ a ∈ s, (⇑(F.incl (u a))) =ᵐ[m] f a ∧ Continuous (f a))
    (hsep : ∀ x y : X, x ≠ y → ∃ a ∈ s, f a x ≠ f a y) : QuasiRegular F := by
  have hversion (a : Y) (ha : a ∈ s) :
      (⇑(F.incl (u a))) =ᵐ[m] f a ∧ FormQuasiContinuous F (f a) := by
    obtain ⟨he, hcont⟩ := hrep a ha
    exact ⟨he, hcont.measurable, K, hn, fun n => hcont.comp continuous_subtype_val⟩
  refine ⟨⟨K, hn, hc⟩, hdense.mono ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨f a, hversion a ha⟩
  · let t := (fun a => (u a, f a)) '' s
    refine ⟨t, ∅, hcount.image _, ⟨K, hn, empty_subset _⟩, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact hversion a ha
    · intro x y _ _ hxy
      obtain ⟨a, ha, hne⟩ := hsep x y hxy
      exact ⟨(u a, f a), ⟨a, ha, rfl⟩, hne⟩

end ClosedFormPredicates

/-- The same closed form with its value space identified with L² on the support. -/
def ginSupportForm : ClosedForm SupportV FormSpace where
  incl := supportValue
  injective := supportValue_injective
  dense := denseRange_supportValue
  energy := restrictFormToSupport
  nonneg := UnmarkedFormAux.E_nonneg
  graph_inner u v := (UnmarkedFormAux.graph_inner u v).trans (supportE1_eq u v).symm

theorem ginSupportForm_isDirichlet : ginSupportForm.IsDirichlet :=
  ginSupportForm.isDirichlet_of_normalContractions
    (fun u _ hc h0 => support_normalContraction_operates u hc h0)

/-- The same 1-capacity definition, evaluated for the supported form. -/
def CapSupport : Set GinSupport → ℝ≥0∞ :=
  capacity supportMeasure ginSupportForm.incl ginSupportForm.energy

private theorem support_ae_restrict_iff (B : Set Conf) (p : Conf → Prop) :
    (∀ᵐ x ∂supportMeasure.restrict ((Subtype.val : GinSupport → Conf) ⁻¹' B), p x.1) ↔
      ∀ᵐ ξ ∂mu.restrict B, p ξ := by
  have hEmb := MeasurableEmbedding.subtype_coe support_closed.measurableSet
  have hmap : (supportMeasure.restrict ((Subtype.val : GinSupport → Conf) ⁻¹' B)).map
      Subtype.val = mu.restrict B := by
    rw [← hEmb.restrict_map, support_measurePreserving.map_eq]
  rw [← hmap, hEmb.ae_map_iff]

private theorem support_value_ae_restrict_iff (B : Set Conf) (u : FormSpace) (p : ℝ → Prop) :
    (∀ᵐ x ∂supportMeasure.restrict ((Subtype.val : GinSupport → Conf) ⁻¹' B),
      p (ginSupportForm.incl u x)) ↔ ∀ᵐ ξ ∂mu.restrict B, p (i u ξ) := by
  refine Iff.trans ?_ (support_ae_restrict_iff B (fun ξ => p (i u ξ)))
  apply Filter.eventually_congr
  filter_upwards [(restrictValue_ae (i u)).filter_mono (ae_mono Measure.restrict_le_self)] with x hx
  change ginSupportForm.incl u x = i u x.1 at hx
  rw [hx]

private theorem support_energyOne (u : FormSpace) :
    energyOne supportMeasure ginSupportForm.incl ginSupportForm.energy u = energyOne mu i E u := by
  change ‖restrictValue (i u)‖ ^ 2 + E u u = ‖i u‖ ^ 2 + E u u
  rw [restrictValue.norm_map]

private theorem support_capOpen_preimage (O : Set Conf) :
    capOpen supportMeasure ginSupportForm.incl ginSupportForm.energy
      ((Subtype.val : GinSupport → Conf) ⁻¹' O) = capOpen mu i E O := by
  unfold capOpen
  apply le_antisymm
  · refine le_iInf fun u => le_iInf fun hu => ?_
    exact iInf_le_of_le u (iInf_le_of_le ((support_value_ae_restrict_iff O u (1 ≤ ·)).2 hu)
      (by rw [support_energyOne]))
  · refine le_iInf fun u => le_iInf fun hu => ?_
    exact iInf_le_of_le u (iInf_le_of_le ((support_value_ae_restrict_iff O u (1 ≤ ·)).1 hu)
      (by rw [support_energyOne]))

/-- The open complement of the support has zero ambient 1-capacity. -/
theorem capacity_compl_support : Cap E mu.supportᶜ = 0 := by
  apply le_antisymm _ bot_le
  have hnull : mu.restrict mu.supportᶜ = 0 := Measure.restrict_eq_zero.2 support_compl_null
  have hadm : ∀ᵐ ξ ∂mu.restrict mu.supportᶜ, 1 ≤ i (0 : FormSpace) ξ := by
    rw [hnull]
    simp
  have h := capacity_le_of_admissible mu i E support_closed.isOpen_compl 0 hadm
  simpa [Cap, energyOne] using h

/-- Ambient capacity is determined by the pullback to the full-measure support. -/
theorem capacity_support_preimage (A : Set Conf) :
    CapSupport ((Subtype.val : GinSupport → Conf) ⁻¹' A) = Cap E A := by
  unfold CapSupport Cap capacity
  apply le_antisymm
  · refine le_iInf fun O => le_iInf fun hO => le_iInf fun hAO => ?_
    exact iInf_le_of_le ((Subtype.val : GinSupport → Conf) ⁻¹' O)
      (iInf_le_of_le (hO.preimage continuous_subtype_val)
        (iInf_le_of_le (preimage_mono hAO) (by rw [support_capOpen_preimage])))
  · refine le_iInf fun U => le_iInf fun hU => le_iInf fun hAU => ?_
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hU
    have hcover : A ⊆ O ∪ mu.supportᶜ := by
      intro ξ hξ
      by_cases hξs : ξ ∈ mu.support
      · exact Or.inl (hAU (show (⟨ξ, hξs⟩ : GinSupport) ∈
          (Subtype.val : GinSupport → Conf) ⁻¹' A from hξ))
      · exact Or.inr hξs
    have hpre : (Subtype.val : GinSupport → Conf) ⁻¹' (O ∪ mu.supportᶜ) =
        (Subtype.val : GinSupport → Conf) ⁻¹' O := by
      ext x
      change (x.1 ∈ O ∨ x.1 ∉ mu.support) ↔ x.1 ∈ O
      simp [x.property]
    exact iInf_le_of_le (O ∪ mu.supportᶜ)
      (iInf_le_of_le (hO.union support_closed.isOpen_compl)
        (iInf_le_of_le hcover (by rw [← support_capOpen_preimage, hpre])))

/-- Support capacity is exactly ambient capacity of the image, for every subset of the support. -/
theorem capacity_support_image (A : Set GinSupport) :
    CapSupport A = Cap E ((Subtype.val : GinSupport → Conf) '' A) := by
  simpa only [Subtype.val_injective.preimage_image] using
    capacity_support_preimage ((Subtype.val : GinSupport → Conf) '' A)

/-- Restricting the state space to its support preserves each supported domain. -/
theorem supported_preimage_support (K : Set Conf) :
    supported supportMeasure ginSupportForm.incl ((Subtype.val : GinSupport → Conf) ⁻¹' K) =
      supported mu i K := by
  ext u
  change (∀ᵐ x ∂supportMeasure.restrict ((Subtype.val : GinSupport → Conf) ⁻¹' Kᶜ),
      ginSupportForm.incl u x = 0) ↔ (∀ᵐ ξ ∂mu.restrict Kᶜ, i u ξ = 0)
  exact support_value_ae_restrict_iff Kᶜ u (· = 0)

/-- The compact form nest on the support, with vanishing complement capacity. -/
theorem ginInf_support_compact_form_nest :
    ∃ K : ℕ → Set GinSupport, FormNest ginSupportForm K ∧ (∀ n, IsCompact (K n)) ∧
      Tendsto (fun n => CapSupport (K n)ᶜ) atTop (𝓝 0) := by
  obtain ⟨K, _, hcomp, hnest, ht⟩ := ginInf_compact_form_nest
  obtain ⟨hmono, hclosed, hdense⟩ := (isENest_iff_dense K).1 hnest
  let L (n : ℕ) := (Subtype.val : GinSupport → Conf) ⁻¹' K n
  refine ⟨L, ⟨fun _ _ hab => preimage_mono (hmono hab),
    fun n => (hclosed n).preimage continuous_subtype_val, ?_⟩,
    fun n => support_closed.isClosedEmbedding_subtypeVal.isCompact_preimage (hcomp n), ?_⟩
  · change Dense (⋃ n, (supported supportMeasure ginSupportForm.incl
      ((Subtype.val : GinSupport → Conf) ⁻¹' K n) : Set FormSpace))
    simp_rw [supported_preimage_support]
    exact hdense
  · have hseq : (fun n => CapSupport (L n)ᶜ) = (fun n => Cap E (K n)ᶜ) := by
      funext n
      exact capacity_support_preimage (K n)ᶜ
    rwa [hseq]

theorem ginInf_tightCapacity_support : TightCapacity ginSupportForm := by
  intro ε hε
  obtain ⟨K, _, hc, ht⟩ := ginInf_support_compact_form_nest
  obtain ⟨n, hn⟩ := ((tendsto_order.1 ht).2 ε hε).exists
  exact ⟨K n, hc n, hn⟩

/-- Quasi-regularity of the actual ambient Ginibre closed form. -/
theorem ginInf_quasiRegular : QuasiRegular ginForm := by
  obtain ⟨K, _, hc, hn, _⟩ := ginInf_compact_form_nest
  obtain ⟨s, hs, hd, hsep⟩ := exists_core_generators
  exact quasiRegular_of_continuous_family ginForm ((isENest_iff_dense K).1 hn) hc s
    boundedEmbed (fun f => f.1) hs hd
    (fun f _ => ⟨boundedEmbed_value_ae f, continuous_of_mem_boundedCore f.2⟩) hsep

/-- Quasi-regularity also holds for the supported realization used in FOT Appendix A.4. -/
theorem ginInf_quasiRegular_support : QuasiRegular ginSupportForm := by
  obtain ⟨K, hn, hc, _⟩ := ginInf_support_compact_form_nest
  obtain ⟨s, hs, hd, hsep⟩ := exists_core_generators
  refine quasiRegular_of_continuous_family ginSupportForm (K := K) hn hc s
    boundedEmbed (fun f x => f.1 x.1) hs hd
    (fun f _ => ⟨supportValue_core_ae f, (continuous_of_mem_boundedCore f.2).comp
      continuous_subtype_val⟩) ?_
  exact fun x y hxy => hsep x.1 y.1 (fun h => hxy (Subtype.ext h))

/-- FOT condition (C) for Ginibre's closed form over its full-support value measure. -/
theorem ginInf_fotConditionC_support : FOTConditionC ginSupportForm := by
  obtain ⟨s, hs, hrep, hd, hsep, hne⟩ := fotConditionC_on_support
  let A := NonUnitalAlgebra.adjoin ℝ (insert (1 : GinSupport → ℝ) s)
  have hone : 1 ∈ A := NonUnitalAlgebra.subset_adjoin ℝ (mem_insert _ _)
  have hleft : Algebra.adjoin ℝ s ≤ A.toSubalgebra hone := Algebra.adjoin_le
    (fun _ hf => NonUnitalAlgebra.subset_adjoin ℝ (mem_insert_of_mem _ hf))
  have hright : A ≤ (Algebra.adjoin ℝ s).toNonUnitalSubalgebra :=
    NonUnitalAlgebra.adjoin_le (by
      intro f hf
      rcases mem_insert_iff.1 hf with rfl | hf
      · exact (Algebra.adjoin ℝ s).one_mem
      · exact Algebra.subset_adjoin hf)
  refine ⟨insert 1 s, hs.insert 1, (fun _ hf => hrep _ (hright hf)), hd.mono ?_, ?_, ?_⟩
  · rintro u ⟨f, hf, hu⟩
    exact ⟨f, hleft hf, hu⟩
  · intro x y hxy
    obtain ⟨f, hf, h⟩ := hsep x y hxy
    exact ⟨f, hleft hf, h⟩
  · intro x
    obtain ⟨f, hf, h⟩ := hne x
    exact ⟨f, hleft hf, h⟩

end

end Ginibre.Dyn.ConfQRAssembly
