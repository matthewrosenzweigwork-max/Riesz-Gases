import Ginibre.Dirichlet.QCRepresentatives
import Ginibre.Dyn.GinRegular

/-! Form transport along the support inclusion and the given P6 representation. -/

noncomputable section

namespace Ginibre.Dirichlet.FormTransport

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
open ClosedForm

section Hilbert

variable {V W D : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  (F : ClosedForm V D) (G : ClosedForm W D) (U : W ≃ₗᵢ[ℝ] V)
  (hi : ∀ u, U (G.incl u) = F.incl u)

include hi in
theorem solve_isometry (a : ℝ) (ha : 0 < a) (f : W) :
    G.solve a ha f = F.solve a ha (U f) := by
  apply F.solve_unique ha
  intro v
  have hE (u : D) : G.energy u v = F.energy u v := by
    have hh : ⟪G.incl u, G.incl v⟫ = ⟪F.incl u, F.incl v⟫ := by
      rw [← hi u, ← hi v, U.inner_map_map]
    have hF := F.graph_inner u v
    have hG := G.graph_inner u v
    rw [hh] at hG
    linarith
  have h := G.solve_spec a ha f v
  rwa [hE, ← U.inner_map_map (G.incl (G.solve a ha f)) (G.incl v),
    ← U.inner_map_map f (G.incl v), hi, hi] at h

include hi in
theorem resolvent_isometry (a : ℝ) (ha : 0 < a) (f : W) :
    U (G.resolvent a ha f) = F.resolvent a ha (U f) := by
  change U (G.incl (G.solve a ha f)) = F.incl (F.solve a ha (U f))
  rw [hi, solve_isometry F G U hi]

include hi in
theorem semigroup_isometry (t : ℝ≥0) (f : W) :
    U (G.semigroup t f) = F.semigroup t (U f) := by
  let T (s : ℝ≥0) : V →L[ℝ] V := U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((G.semigroup s).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have apply_T (s : ℝ≥0) (x : V) : T s x = U (G.semigroup s (U.symm x)) := rfl
  have hT : F.IsAssociated T := by
    constructor
    · ext x
      simp [apply_T, G.semigroup_zero]
    · intro s r
      ext x
      simp [apply_T, G.semigroup_add]
    · intro s x
      simpa only [apply_T, U.norm_map, U.symm.norm_map] using G.semigroup_bound s (U.symm x)
    · intro s x y
      have hh := G.semigroup_symm s (U.symm x) (U.symm y)
      simpa only [← U.inner_map_map, U.apply_symm_apply, apply_T] using hh
    · intro x
      exact U.continuous.comp (G.semigroup_continuous (U.symm x))
    · intro a ha x
      calc
        _ = U (∫ t in Ioi (0 : ℝ), Real.exp (-a*t) • G.semigroup t.toNNReal (U.symm x)) := by
          simpa only [apply_T, LinearIsometryEquiv.coe_toLinearIsometry, map_smul] using
            (U.toLinearIsometry.integral_comp_comm (μ := volume.restrict (Ioi (0 : ℝ)))
              (fun t : ℝ => Real.exp (-a*t) • G.semigroup t.toNNReal (U.symm x)))
        _ = _ := by
          rw [G.laplace_semigroup ha, resolvent_isometry F G U hi, U.apply_symm_apply]
  have e := congrArg (fun A : ℝ≥0 → V →L[ℝ] V => A t (U f))
    (F.associated_unique hT F.isAssociated)
  simpa only [apply_T, U.symm_apply_apply] using e

end Hilbert

section Measures

variable {X Y D : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {μ : Measure X} (F : ClosedForm (Lp ℝ 2 μ) D) {q : X → Y}
  (hq : MeasurableEmbedding q)

theorem pushForm_solve (a : ℝ) (ha : 0 < a) (f : Lp ℝ 2 (μ.map q)) :
    (F.pushForm hq).solve a ha f = F.solve a ha (pullLp μ hq f) :=
  solve_isometry F (F.pushForm hq) (pullLp μ hq) (F.pullLp_pushForm_incl hq) a ha f

theorem pushForm_semigroup (t : ℝ≥0) (f : Lp ℝ 2 (μ.map q)) :
    pullLp μ hq ((F.pushForm hq).semigroup t f) = F.semigroup t (pullLp μ hq f) :=
  semigroup_isometry F (F.pushForm hq) (pullLp μ hq) (F.pullLp_pushForm_incl hq) t f

/-- Measure-theoretic level-set locality on the closed form domain. -/
def LevelLocal : Prop :=
  ∀ (u v : D) (c : ℝ), (∀ᵐ x ∂μ, F.incl u x = c ∨ F.incl v x = 0) → F.energy u v = 0

theorem levelLocal_pushForm (hloc : LevelLocal F) : LevelLocal (F.pushForm hq) := by
  intro u v c h
  apply hloc u v c
  have h' := hq.ae_map_iff.mp h
  filter_upwards [F.pushForm_value hq u, F.pushForm_value hq v, h'] with x hu hv hx
  exact hx.imp (hu.symm.trans) (hv.symm.trans)

/-- The usual constant-on-a-neighborhood-of-support test follows from the
level-set statement. In fact equality on the topological support suffices. -/
theorem LevelLocal.energy_eq_zero_of_eqOn_tsupport [TopologicalSpace X] (hloc : LevelLocal F)
    (u v : D) (c : ℝ) {f g : X → ℝ}
    (hf : ⇑(F.incl u) =ᵐ[μ] f) (hg : ⇑(F.incl v) =ᵐ[μ] g)
    (hc : EqOn f (fun _ => c) (tsupport g)) : F.energy u v = 0 := by
  apply hloc u v c
  filter_upwards [hf, hg] with x hu hv
  by_cases hz : g x = 0
  · exact Or.inr (hv.trans hz)
  · exact Or.inl (hu.trans (hc (subset_closure hz)))

variable [TopologicalSpace X] [TopologicalSpace Y]
  {ν : Measure Y} (G : ClosedForm (Lp ℝ 2 ν) D)

private theorem qc_comp
    (hc : Continuous q) (hcap : ∀ A : Set Y, G.cap A = F.cap (q ⁻¹' A))
    {g : Y → ℝ} (hg : G.QuasiContinuous g) : F.QuasiContinuous (g ∘ q) := by
  obtain ⟨K, hK, hg⟩ := hg
  refine ⟨fun n => q ⁻¹' K n, ⟨fun _ _ h => preimage_mono (hK.1 h),
    fun n => (hK.2.1 n).preimage hc, ?_⟩, fun n => (hg n).comp hc.continuousOn (fun _ h => h)⟩
  simpa only [← preimage_compl, ← hcap] using hK.2.2

private theorem qc_image_levels
    (hcap : ∀ A : Set Y, G.cap A = F.cap (q ⁻¹' A))
    (hi : Function.Injective q) {K : ℕ → Set X} (hK : F.IsCapNest K)
    (hclosed : ∀ n, IsClosed (q '' K n))
    (hhomeo : ∀ n, ∃ e : K n ≃ₜ (q '' K n), ∀ x, (e x : Y) = q x)
    {g : Y → ℝ} (hg : ∀ n, ContinuousOn (g ∘ q) (K n)) : G.QuasiContinuous g := by
  refine ⟨fun n => q '' K n, ⟨fun _ _ h => image_mono (hK.1 h), hclosed, ?_⟩, ?_⟩
  · simpa only [hcap, preimage_compl, hi.preimage_image] using hK.2.2
  · intro n
    obtain ⟨e, he⟩ := hhomeo n
    have hh := (hg n).domRestrict.comp e.symm.continuous
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert hh using 1
    funext y
    have hy : q (e.symm y : X) = y.val := (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply y))
    exact (congrArg g hy).symm

/-- A compact capacity nest upgrades validity of the pullback to validity of the
original function. Values at the added boundary do not affect the equivalence. -/
theorem quasiContinuous_iff_comp_of_capNest [T2Space Y]
    (hc : Continuous q) (hi : Function.Injective q)
    (hcap : ∀ A : Set Y, G.cap A = F.cap (q ⁻¹' A))
    (hD : F.IsDirichlet) {K : ℕ → Set X} (hK : F.IsCapNest K)
    (hcompact : ∀ n, IsCompact (K n)) (g : Y → ℝ) :
    G.QuasiContinuous g ↔ F.QuasiContinuous (g ∘ q) := by
  refine ⟨qc_comp F G hc hcap, ?_⟩
  rintro ⟨L, hL, hcont⟩
  have hC n : IsCompact (K n ∩ L n) := (hcompact n).inter_right (hL.2.1 n)
  exact qc_image_levels F G hcap hi (F.capNest_inter hD hK hL)
    (fun n => ((hC n).image hc).isClosed)
    (fun n => ⟨compactPieceHomeomorph hc hi (hC n), fun _ => rfl⟩)
    (fun n => (hcont n).mono inter_subset_right)

private def closedPieceHomeomorph (he : IsClosedEmbedding q) (K : Set X) :
    K ≃ₜ (q '' K) := by
  let f : K → (q '' K) := fun x => ⟨q x, mem_image_of_mem _ x.property⟩
  have hf : IsEmbedding f :=
    (IsEmbedding.subtypeVal (p := fun y => y ∈ q '' K)).of_comp_iff.mp
      (he.isEmbedding.comp IsEmbedding.subtypeVal)
  exact hf.toHomeomorphOfSurjective (fun ⟨_, x, hx, e⟩ => ⟨⟨x, hx⟩, Subtype.ext e⟩)

/-- Quasi-continuity for a closed embedding can be transported without a compactness
assumption on the source. -/
theorem quasiContinuous_iff_comp_of_closedEmbedding
    (he : IsClosedEmbedding q) (hcap : ∀ A : Set Y, G.cap A = F.cap (q ⁻¹' A))
    (g : Y → ℝ) : G.QuasiContinuous g ↔ F.QuasiContinuous (g ∘ q) := by
  refine ⟨qc_comp F G he.continuous hcap, ?_⟩
  rintro ⟨K, hK, hg⟩
  exact qc_image_levels F G hcap he.injective hK (fun n => he.isClosedMap _ (hK.2.1 n))
    (fun n => ⟨closedPieceHomeomorph he (K n), fun _ => rfl⟩) hg

include hq in
/-- Identifying QC functions and a.e. values yields the QC-representative dictionary
for any measurable extension to the target. -/
theorem isQRep_iff_comp
    (hm : MeasurePreserving q μ ν) {g : Y → ℝ} (hg : Measurable g)
    {w : Lp ℝ 2 ν} {v : Lp ℝ 2 μ}
    (hQC : G.QuasiContinuous g ↔ F.QuasiContinuous (g ∘ q))
    (hv : ⇑v =ᵐ[μ] ⇑w ∘ q) :
    G.IsQRep w g ↔ F.IsQRep v (g ∘ q) := by
  have he : (⇑w =ᵐ[ν] g) ↔ (⇑w ∘ q =ᵐ[μ] g ∘ q) := by
    let w₀ : Y → ℝ := w
    change (w₀ =ᵐ[ν] g) ↔ (w₀ ∘ q =ᵐ[μ] g ∘ q)
    exact (congrArg (fun m : Measure Y => w₀ =ᵐ[m] g) hm.map_eq).symm.to_iff.trans hq.ae_map_iff
  exact ⟨fun h => ⟨hg.comp hq.measurable, hQC.mp h.2.1, hv.trans (he.mp h.2.2)⟩,
    fun h => ⟨hg, hQC.mpr h.2.1, he.mpr (hv.symm.trans h.2.2)⟩⟩

/-- Every source function can be transported by zero extension. The QC equivalence
uses only its values on the embedded source. -/
theorem quasiContinuous_extend (hi : Function.Injective q)
    (hQC : ∀ g : Y → ℝ, G.QuasiContinuous g ↔ F.QuasiContinuous (g ∘ q))
    {f : X → ℝ} (hf : F.QuasiContinuous f) :
    G.QuasiContinuous (Function.extend q f (fun _ => 0)) := by
  apply (hQC _).mpr
  rw [Function.extend_comp hi]
  exact hf

include hq in
/-- Zero extension transports a Borel QC representative, including its pointwise
restriction to the source, when the two values correspond a.e. -/
theorem isQRep_extend (hm : MeasurePreserving q μ ν)
    (hQC : ∀ g : Y → ℝ, G.QuasiContinuous g ↔ F.QuasiContinuous (g ∘ q))
    {w : Lp ℝ 2 ν} {v : Lp ℝ 2 μ} (hv : ⇑v =ᵐ[μ] ⇑w ∘ q)
    {f : X → ℝ} (hf : F.IsQRep v f) :
    G.IsQRep w (Function.extend q f (fun _ => 0)) := by
  apply (isQRep_iff_comp F hq G hm (hq.measurable_extend hf.1 measurable_const) (hQC _) hv).mpr
  rw [Function.extend_comp hq.injective]
  exact hf

end Measures

open Ginibre.ConfSpace Ginibre.Dyn.UnmarkedCore Ginibre.Dyn.UnmarkedForm
open Ginibre.Dyn.ConfQuasiRegular Ginibre.Dyn.ConfQRAssembly
open Ginibre.Dyn.GinForm Ginibre.Dyn.GinRegular

section Ginibre

/-- Support restriction intertwines the positive-rate variational solves. -/
theorem ginSupport_solve (a : ℝ) (ha : 0 < a) (f : V) :
    ginSupportForm.solve a ha (restrictValue f) = ginForm.solve a ha f := by
  have h := solve_isometry ginForm ginSupportForm restrictValue.symm
    (fun u => restrictValue.symm_apply_apply (i u)) a ha (restrictValue f)
  simpa only [LinearIsometryEquiv.symm_apply_apply] using h

theorem ginSupport_semigroup (t : ℝ≥0) (f : V) :
    ginSupportForm.semigroup t (restrictValue f) = restrictValue (ginForm.semigroup t f) := by
  apply restrictValue.symm.injective
  have h := semigroup_isometry ginForm ginSupportForm restrictValue.symm
    (fun u => restrictValue.symm_apply_apply (i u)) t (restrictValue f)
  simpa only [LinearIsometryEquiv.symm_apply_apply] using h

/-- The generic closed form capacity agrees with the unmarked nest capacity. -/
theorem ginForm_cap_eq (A : Set Conf) : ginForm.cap A = Ginibre.Dyn.ConfFormNest.Cap E A := by
  rw [ClosedForm.cap_eq_restricted_iInf]
  rfl

theorem ginSupport_cap_preimage (A : Set Conf) :
    ginForm.cap A = ginSupportForm.cap ((Subtype.val : GinSupport → Conf) ⁻¹' A) := by
  rw [ginForm_cap_eq, cap_eq_capSupport, capacity_support_preimage]

theorem ginSupport_cap_image (A : Set GinSupport) :
    ginSupportForm.cap A = ginForm.cap ((Subtype.val : GinSupport → Conf) '' A) := by
  rw [ginSupport_cap_preimage]
  simp only [Subtype.val_injective.preimage_image]

theorem ginForm_cap_compl_support : ginForm.cap mu.supportᶜ = 0 := by
  rw [ginForm_cap_eq]
  exact capacity_compl_support

theorem ginSupport_quasiContinuous_iff (g : Conf → ℝ) :
    ginForm.QuasiContinuous g ↔
      ginSupportForm.QuasiContinuous (g ∘ (Subtype.val : GinSupport → Conf)) :=
  quasiContinuous_iff_comp_of_closedEmbedding ginSupportForm ginForm
    support_closed.isClosedEmbedding_subtypeVal ginSupport_cap_preimage g

theorem ginSupport_isQRep_iff (w : V) {g : Conf → ℝ} (hg : Measurable g) :
    ginForm.IsQRep w g ↔
      ginSupportForm.IsQRep (restrictValue w) (g ∘ (Subtype.val : GinSupport → Conf)) :=
  isQRep_iff_comp ginSupportForm
    (MeasurableEmbedding.subtype_coe support_closed.measurableSet) ginForm
    support_measurePreserving hg (ginSupport_quasiContinuous_iff g) (restrictValue_ae w)

theorem ginSupport_isQRep_extend (w : V) {f : GinSupport → ℝ}
    (hf : ginSupportForm.IsQRep (restrictValue w) f) :
    ginForm.IsQRep w (Function.extend (Subtype.val : GinSupport → Conf) f (fun _ => 0)) :=
  isQRep_extend ginSupportForm (MeasurableEmbedding.subtype_coe support_closed.measurableSet)
    ginForm support_measurePreserving ginSupport_quasiContinuous_iff (restrictValue_ae w) hf

theorem ginSupport_levelLocal : LevelLocal ginSupportForm :=
  support_energy_eq_zero_of_ae_level_or_zero

variable (c : Coordinates GinSupport)

/-- The compact form in the already chosen coordinates, with the same graph domain. -/
abbrev ginCompactForm := ginSupportForm.pushForm c.measurableEmbedding_embed

theorem ginCompact_solve (a : ℝ) (ha : 0 < a) (f : Lp ℝ 2 (supportMeasure.map c.embed)) :
    (ginCompactForm c).solve a ha f =
      ginSupportForm.solve a ha (pullLp supportMeasure c.measurableEmbedding_embed f) :=
  pushForm_solve ginSupportForm c.measurableEmbedding_embed a ha f

theorem ginCompact_semigroup (t : ℝ≥0) (f : Lp ℝ 2 (supportMeasure.map c.embed)) :
    pullLp supportMeasure c.measurableEmbedding_embed ((ginCompactForm c).semigroup t f) =
      ginSupportForm.semigroup t (pullLp supportMeasure c.measurableEmbedding_embed f) :=
  pushForm_semigroup ginSupportForm c.measurableEmbedding_embed t f

theorem ginCompact_solve_ambient (a : ℝ) (ha : 0 < a) (f : Lp ℝ 2 (supportMeasure.map c.embed)) :
    (ginCompactForm c).solve a ha f =
      ginForm.solve a ha (restrictValue.symm (pullLp supportMeasure c.measurableEmbedding_embed f)) := by
  rw [ginCompact_solve, ← ginSupport_solve, restrictValue.apply_symm_apply]

theorem ginCompact_semigroup_ambient (t : ℝ≥0) (f : Lp ℝ 2 (supportMeasure.map c.embed)) :
    restrictValue.symm (pullLp supportMeasure c.measurableEmbedding_embed ((ginCompactForm c).semigroup t f)) =
      ginForm.semigroup t (restrictValue.symm (pullLp supportMeasure c.measurableEmbedding_embed f)) := by
  rw [ginCompact_semigroup]
  have h := congrArg restrictValue.symm
    (ginSupport_semigroup t (restrictValue.symm (pullLp supportMeasure c.measurableEmbedding_embed f)))
  simpa only [restrictValue.apply_symm_apply, restrictValue.symm_apply_apply] using h

theorem ginCompact_levelLocal : LevelLocal (ginCompactForm c) :=
  levelLocal_pushForm ginSupportForm c.measurableEmbedding_embed ginSupport_levelLocal

variable {K : ℕ → Set GinSupport}
  (hrep : ginSupportForm.IsRegularRepresentation c K)

include hrep in
private theorem ginCompact_nest : (∀ n, IsCompact (K n)) ∧ ginSupportForm.IsCapNest K := by
  rcases hrep with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hK, hcap, _⟩
  exact ⟨hK, hcap⟩

include hrep in
/-- Capacity equality holds on all sets of the fixed P6 compact space. -/
theorem ginCompact_cap (A : Set c.Space) :
    (ginCompactForm c).cap A = ginSupportForm.cap (c.embed ⁻¹' A) := by
  rcases hrep with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcap, _⟩
  exact hcap A

include hrep in
theorem ginCompact_cap_image (A : Set GinSupport) :
    (ginCompactForm c).cap (c.embed '' A) = ginForm.cap ((Subtype.val : GinSupport → Conf) '' A) := by
  rw [ginCompact_cap c hrep, c.measurableEmbedding_embed.injective.preimage_image, ginSupport_cap_image]

include hrep in
theorem ginCompact_cap_ambient (A : Set c.Space) :
    (ginCompactForm c).cap A =
      ginForm.cap ((Subtype.val : GinSupport → Conf) '' (c.embed ⁻¹' A)) :=
  (ginCompact_cap c hrep A).trans (ginSupport_cap_image _)

include hrep in
theorem ginCompact_cap_compl_range : (ginCompactForm c).cap (range c.embed)ᶜ = 0 := by
  rw [ginCompact_cap c hrep, preimage_compl, preimage_range, compl_univ, ClosedForm.cap_empty]

include hrep in
theorem ginCompact_quasiContinuous_iff (g : c.Space → ℝ) :
    (ginCompactForm c).QuasiContinuous g ↔ ginSupportForm.QuasiContinuous (g ∘ c.embed) :=
  quasiContinuous_iff_comp_of_capNest ginSupportForm (ginCompactForm c) c.embed.continuous
    c.measurableEmbedding_embed.injective (ginCompact_cap c hrep) ginSupportForm_isDirichlet
    (ginCompact_nest c hrep).2 (ginCompact_nest c hrep).1 g

include hrep in
theorem ginCompact_isQRep_iff (w : Lp ℝ 2 (supportMeasure.map c.embed))
    {g : c.Space → ℝ} (hg : Measurable g) :
    (ginCompactForm c).IsQRep w g ↔ ginSupportForm.IsQRep
      (pullLp supportMeasure c.measurableEmbedding_embed w) (g ∘ c.embed) :=
  isQRep_iff_comp ginSupportForm c.measurableEmbedding_embed (ginCompactForm c)
    ⟨c.measurableEmbedding_embed.measurable, rfl⟩ hg
    (ginCompact_quasiContinuous_iff c hrep g) (pullLp_ae c.measurableEmbedding_embed w)

include hrep in
theorem ginCompact_isQRep_extend (w : Lp ℝ 2 (supportMeasure.map c.embed)) {f : GinSupport → ℝ}
    (hf : ginSupportForm.IsQRep (pullLp supportMeasure c.measurableEmbedding_embed w) f) :
    (ginCompactForm c).IsQRep w (Function.extend c.embed f (fun _ => 0)) :=
  isQRep_extend ginSupportForm c.measurableEmbedding_embed (ginCompactForm c)
    ⟨c.measurableEmbedding_embed.measurable, rfl⟩ (ginCompact_quasiContinuous_iff c hrep)
    (pullLp_ae c.measurableEmbedding_embed w) hf

end Ginibre

end Ginibre.Dirichlet.FormTransport
