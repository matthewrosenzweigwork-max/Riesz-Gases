import Ginibre.Dyn.ConfQRAssembly
import Ginibre.Dirichlet.RegularRepresentation

/-! The regular representation of the supported unmarked Ginibre form. -/

namespace Ginibre.Dyn.GinRegular

open MeasureTheory Set
open Ginibre.ConfSpace Ginibre.Dirichlet
open Ginibre.Dyn.ConfQRAssembly Ginibre.Dyn.ConfQuasiRegular
open Ginibre.Dyn.GinForm Ginibre.Dyn.UnmarkedForm Ginibre.Dyn.UnmarkedFormAux
open scoped ENNReal

noncomputable section

instance ginSupportBorelSpace : BorelSpace GinSupport := Subtype.borelSpace _

instance ginSupportPolishSpace : PolishSpace GinSupport := support_polish

instance ginSupportStandardBorelSpace : StandardBorelSpace GinSupport := inferInstance

instance supportMeasureIsOpenPosMeasure : supportMeasure.IsOpenPosMeasure :=
  supportMeasure_open_pos

/-- P6 and P3 use the same outer 1-capacity on the supported form. -/
theorem cap_eq_capSupport (A : Set GinSupport) : ginSupportForm.cap A = CapSupport A := by
  rw [ClosedForm.cap_eq_restricted_iInf]
  rfl

section Bridges

variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure X} (F : ClosedForm (Lp ℝ 2 m) D)

/-- Bundle the generators of the pointwise formulation of FOT (C) as continuous maps. -/
theorem exists_conditionC_of_fotConditionC (h : FOTConditionC F) :
    ∃ c, F.ConditionC c := by
  obtain ⟨S, hS, hrep, hd, hsep, hne⟩ := h
  let ι := (ContinuousMap.coeFnAlgHom ℝ : C(X, ℝ) →ₐ[ℝ] (X → ℝ)).toNonUnitalAlgHom
  let T := ι ⁻¹' S
  have hT : T.Countable := hS.preimage DFunLike.coe_injective
  have himage : ι '' T = S := by
    apply le_antisymm
    · rintro _ ⟨g, hg, rfl⟩
      exact hg
    · intro f hf
      exact ⟨⟨f, (hrep f (NonUnitalAlgebra.subset_adjoin ℝ hf)).1⟩, hf, rfl⟩
  have hmap : (NonUnitalAlgebra.adjoin ℝ T).map ι = NonUnitalAlgebra.adjoin ℝ S := by
    rw [NonUnitalAlgHom.map_adjoin, himage]
  have hmem (g : C(X, ℝ)) (hg : g ∈ NonUnitalAlgebra.adjoin ℝ T) :
      ι g ∈ NonUnitalAlgebra.adjoin ℝ S := by
    rw [← hmap]
    exact ⟨g, hg, rfl⟩
  have hlift (f : X → ℝ) (hf : f ∈ NonUnitalAlgebra.adjoin ℝ S) :
      ∃ g ∈ NonUnitalAlgebra.adjoin ℝ T, ι g = f := by
    rw [← hmap] at hf
    exact hf
  apply F.conditionC_of_nonunital hT
  · intro g hg
    exact (hrep _ (NonUnitalAlgebra.subset_adjoin ℝ (show ι g ∈ S from hg))).2.1
  · intro g hg
    exact (hrep _ (hmem g hg)).2.2
  · apply hd.mono
    rintro u ⟨f, hf, hu⟩
    obtain ⟨g, hg, rfl⟩ := hlift f hf
    exact ⟨g, hg, hu⟩
  · intro x y hxy
    obtain ⟨f, hf, hne⟩ := hsep x y hxy
    obtain ⟨g, hg, rfl⟩ := hlift f hf
    exact ⟨g, hg, hne⟩
  · intro x
    obtain ⟨f, hf, hne⟩ := hne x
    obtain ⟨g, hg, rfl⟩ := hlift f hf
    exact ⟨g, hg, hne⟩

/-- The two supported-domain definitions and hence the form nests agree for closed sets. -/
theorem formNest_iff_isENest [OpensMeasurableSpace X] (K : ℕ → Set X)
    (hK : ∀ n, IsClosed (K n)) : FormNest F K ↔ F.IsENest K := by
  have hs (n : ℕ) :
      (ConfFormNest.supported m F.incl (K n) : Set D) = F.supported (K n) := by
    ext u
    change (∀ᵐ x ∂m.restrict (K n)ᶜ, F.incl u x = 0) ↔
      ∀ᵐ x ∂m, x ∉ K n → F.incl u x = 0
    rw [ae_restrict_iff' (hK n).isOpen_compl.measurableSet]
    rfl
  unfold FormNest ClosedForm.IsENest
  simp_rw [hs]

/-- A domain representative of 1 converts the form nest of a QC function to a capacity nest. -/
theorem formQuasiContinuous_to_quasiContinuous [OpensMeasurableSpace X]
    (one : D) (hone : (⇑(F.incl one)) =ᵐ[m] (1 : X → ℝ)) {f : X → ℝ}
    (hf : FormQuasiContinuous F f) : F.QuasiContinuous f := by
  obtain ⟨_, K, hnest, hcont⟩ := hf
  have hE := (formNest_iff_isENest F K hnest.2.1).1 hnest
  exact ⟨K, F.capNest_of_eNest_of_one hE one hone,
    fun n => continuousOn_iff_continuous_domRestrict.2 (hcont n)⟩

end Bridges

/-- The supported value of the original zero-energy constant is still 1 almost everywhere. -/
theorem supportValue_oneD_ae :
    (⇑(supportValue oneD)) =ᵐ[supportMeasure] (1 : GinSupport → ℝ) := by
  refine (restrictValue_ae (i oneD)).trans ?_
  rw [i_oneD]
  exact support_measurePreserving.quasiMeasurePreserving.ae oneV_ae

theorem quasiContinuous_ambient {f : Conf → ℝ} (hf : FormQuasiContinuous ginForm f) :
    ginForm.QuasiContinuous f :=
  formQuasiContinuous_to_quasiContinuous ginForm oneD
    (by rw [show ginForm.incl oneD = oneV from i_oneD]; exact oneV_ae) hf

theorem quasiContinuous_support {f : GinSupport → ℝ} (hf : FormQuasiContinuous ginSupportForm f) :
    ginSupportForm.QuasiContinuous f :=
  formQuasiContinuous_to_quasiContinuous ginSupportForm oneD supportValue_oneD_ae hf

/-- Instantiate P6 using the bounded, unital core algebra from P4. -/
theorem ginInf_conditionC_support : ∃ c, ginSupportForm.ConditionC c := by
  obtain ⟨_, hs, hrep, hd, hsep, _⟩ := fotConditionC_on_support
  exact ginSupportForm.conditionC_of_pointwise hs hrep hd hsep

theorem ginInf_regularRepresentation_tight :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set GinSupport, IsCompact K ∧
      ginSupportForm.cap Kᶜ < ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨K, hK, hcap⟩ := ginInf_tightCapacity_support (ENNReal.ofReal ε) (by simpa using hε)
  exact ⟨K, hK, (cap_eq_capSupport Kᶜ).trans_lt hcap⟩

theorem ginInf_regularRepresentation : ∃ c K, ginSupportForm.IsRegularRepresentation c K :=
  ginSupportForm.exists_regularRepresentation ginSupportForm_isDirichlet
    ginInf_conditionC_support ginInf_regularRepresentation_tight

end

end Ginibre.Dyn.GinRegular
