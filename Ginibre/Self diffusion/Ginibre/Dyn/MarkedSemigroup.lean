import Ginibre.Dyn.ChartEnergyC5
import Ginibre.Dyn.MarkedCounted
import Ginibre.Dyn.MarkedUniqueness
import Ginibre.Dyn.OccurrenceSemigroup
import Ginibre.Dyn.TaggedCutoff

/-! The stationary transition semigroup of the marked Ginibre law, in laboratory coordinates. -/

namespace Ginibre.Dyn.MarkedSemigroup

open MeasureTheory ProbabilityTheory Filter Set Ginibre.ConfSpace Ginibre.Dirichlet
open Ginibre.Dyn.TaggedCore Ginibre.Dyn.UnmarkedCore
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

local notation "Occ" => OccurrenceSemigroup.State
local notation "m" => OccurrenceSemigroup.m

def mark (a : Occ) : Lab := MarkedLaw.atomLab a.1 a.2

def unmark (q : Lab) : Occ := (MarkedLaw.kappa q, q.1)

theorem measurable_mark : Measurable mark := MarkedLaw.measurable_atomLab

theorem measurable_unmark : Measurable unmark := MarkedLaw.measurable_kappa.prodMk measurable_fst

@[simp] theorem mark_unmark (q : Lab) : mark (unmark q) = q := MarkedLaw.atomLab_kappa q

theorem unmark_mark {a : Occ} (ha : 1 ≤ a.1.toMeasure {a.2}) : unmark (mark a) = a :=
  Prod.ext (MarkedLaw.kappa_atomLab ha) rfl

theorem measurePreserving_mark : MeasurePreserving mark m Γ := by
  refine ⟨measurable_mark, ?_⟩
  rw [← gamma_mu]
  ext B hB
  let f : Lab → ℝ≥0∞ := B.indicator fun _ => 1
  have hf : Measurable f := measurable_const.indicator hB
  let e : (Fin 1 → ℂ) × Conf → Lab := fun y => (y.1 0, y.2)
  have he : Measurable e := (measurable_pi_apply 0 |>.comp measurable_fst).prodMk measurable_snd
  calc
    _ = ∫⁻ q, f q ∂Measure.map mark m := (lintegral_indicator_one hB).symm
    _ = ∫⁻ a, f (mark a) ∂m := lintegral_map hf measurable_mark
    _ = ∫⁻ ξ, ∫⁻ z, f (MarkedLaw.atomLab ξ z) ∂ξ.toMeasure ∂mu :=
      Measure.lintegral_compProd (hf.comp measurable_mark)
    _ = ∫⁻ y, f (e y) ∂Campbell.Gamma mu 1 :=
      (GinibrePalm.lintegral_Gamma_one _ (hf.comp he)).symm
    _ = ∫⁻ q, f q ∂gamma mu := (lintegral_map hf he).symm
    _ = gamma mu B := lintegral_indicator_one hB

theorem measurePreserving_unmark : MeasurePreserving unmark Γ m := by
  refine ⟨measurable_unmark, ?_⟩
  rw [← measurePreserving_mark.map_eq, Measure.map_map measurable_unmark measurable_mark]
  calc
    _ = Measure.map id m := Measure.map_congr
      (OccurrenceSemigroup.ae_incidence.mono fun a h => unmark_mark (h.ge))
    _ = m := Measure.map_id

/-- The time-`t` marginal of the pinned marked path law. -/
def transition (t : ℝ≥0) : Kernel Lab Lab := DiffusionUniqueness.pt MarkedCounted.Qgin t

instance transition_isMarkov (t : ℝ≥0) : IsMarkovKernel (transition t) := by
  unfold transition DiffusionUniqueness.pt
  exact Kernel.IsMarkovKernel.map _ (ContinuousMap.measurable_eval t)

theorem transition_occurrence {a : Occ} (hξ : a.1 ∈ MarkedCounted.Sgin)
    (ha : 1 ≤ a.1.toMeasure {a.2}) (t : ℝ≥0) :
    transition t (mark a) = (OccurrenceSemigroup.T t a).map mark := by
  have hk : MarkedLaw.kappa (mark a) = a.1 := MarkedLaw.kappa_atomLab ha
  have hvalid := MarkedLaw.ae_valid_and_stay NonCollision.equilibrium_WNE_eq_one
    (q := mark a) (show MarkedLaw.kappa (mark a) ∈ MarkedCounted.Sgin from hk ▸ hξ)
  rw [hk] at hvalid
  change (MarkedCounted.Qgin.map (fun w : MarkedLaw.MarkPath => w t)) (mark a) = _
  rw [Kernel.map_apply _ (ContinuousMap.measurable_eval t),
    (show MarkedCounted.Qgin (mark a) =
      (GinConfKernel.P a.1).map (MarkedLaw.tagMap (mark a)) from MarkedCounted.Qgin_atom_row hξ ha), Measure.map_map (ContinuousMap.measurable_eval t)
      (MarkedLaw.measurable_tagMap_at _)]
  ext B hB
  rw [Measure.map_apply ((ContinuousMap.measurable_eval t).comp
    (MarkedLaw.measurable_tagMap_at _)) hB, Measure.map_apply measurable_mark hB]
  have hp := OccurrenceSemigroup.act_eq
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hB |>.comp measurable_mark) t a
  change (∫⁻ b, B.indicator (fun _ => 1) (mark b) ∂OccurrenceSemigroup.T t a) = _ at hp
  have he : (fun b : Occ => B.indicator (fun _ => (1 : ℝ≥0∞)) (mark b)) =
      (mark ⁻¹' B).indicator (fun _ => 1) := rfl
  have hv : (∫⁻ b, (mark ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) b
      ∂OccurrenceSemigroup.T t a) = OccurrenceSemigroup.T t a (mark ⁻¹' B) :=
    lintegral_indicator_one (measurable_mark hB)
  rw [he, hv] at hp
  rw [hp, ← lintegral_indicator_one (((ContinuousMap.measurable_eval t).comp
    (MarkedLaw.measurable_tagMap_at _)) hB)]
  apply lintegral_congr_ae
  filter_upwards [hvalid] with w hw
  obtain ⟨hpoint, herase, _⟩ := (MarkedLaw.taggedPath_of_valid hw.1).2 t
  rw [OccurrenceSemigroup.value_eq]
  change B.indicator (fun _ => (1 : ℝ≥0∞)) (MarkedLaw.tagMap (mark a) w t) =
    (AtomBranches.«continue?» w 0 t a.2).elim 0
      (fun y => B.indicator (fun _ => 1) (mark (w t, y)))
  change AtomBranches.«continue?» w 0 t a.2 = _ at hpoint
  rw [hpoint]
  exact congrArg (B.indicator fun _ => (1 : ℝ≥0∞))
    (Prod.ext rfl herase)

theorem ae_transition_occurrence (t : ℝ≥0) :
    ∀ᵐ a ∂m, transition t (mark a) = (OccurrenceSemigroup.T t a).map mark := by
  have h := Measure.ae_compProd_of_ae_fst Campbell.confKernel MarkedCounted.Sgin_spec.2.1
    (MarkedCounted.ae_counted.mono fun _ h => h.1)
  filter_upwards [h, OccurrenceSemigroup.ae_incidence] with a hξ ha
  exact transition_occurrence hξ ha.ge t

/-- The reviewed invariant configuration carrier transfers to marked transitions. -/
theorem exists_invariant_carrier :
    ∃ Y : Set Conf, Y ⊆ NonCollisionCap.Ssi ∧
      DiffusionUniqueness.good GinForm.ginForm GinConfKernel.P Y ∧
      (∀ᵐ q : Lab ∂Γ, MarkedLaw.kappa q ∈ Y) ∧
      ∀ t : ℝ≥0, ∀ᵐ q : Lab ∂Γ, transition t q (MarkedLaw.kappa ⁻¹' Yᶜ) = 0 := by
  obtain ⟨Y, hsub, hY, hm, hT⟩ := OccurrenceSemigroup.invariant_carrier
  have hfull : ∀ᵐ q : Lab ∂Γ, MarkedLaw.kappa q ∈ Y :=
    measurePreserving_unmark.quasiMeasurePreserving.ae hm
  refine ⟨Y, hsub, hY, hfull, fun t => ?_⟩
  have ht := measurePreserving_unmark.quasiMeasurePreserving.ae (ae_transition_occurrence t)
  filter_upwards [hfull, ht] with q hq hr
  change transition t (mark (unmark q)) =
    (OccurrenceSemigroup.T t (unmark q)).map mark at hr
  rw [mark_unmark] at hr
  rw [hr, Measure.map_apply measurable_mark (MarkedLaw.measurable_kappa hY.1.compl)]
  have hc : ∀ᵐ b ∂OccurrenceSemigroup.T t (unmark q), b ∈ OccurrenceSemigroup.incidence :=
    mem_ae_iff.mpr (OccurrenceSemigroup.T_concentrated t (unmark q))
  have hz : ∀ᵐ b ∂OccurrenceSemigroup.T t (unmark q), b.1 ∈ Y :=
    mem_ae_iff.mpr (hT (unmark q) hq t)
  apply ae_iff.mp
  filter_upwards [hc, hz] with b hb hy
  have he : MarkedLaw.kappa (mark b) = b.1 := MarkedLaw.kappa_atomLab hb.ge
  simpa only [mem_preimage, mem_compl_iff, not_not, he] using hy

theorem detailedBalance {f g : Lab → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (t : ℝ≥0) :
    (∫⁻ q, f q * (∫⁻ r, g r ∂transition t q) ∂Γ) =
      ∫⁻ q, g q * (∫⁻ r, f r ∂transition t q) ∂Γ := by
  have pair (f g : Lab → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
      (∫⁻ q, f q * (∫⁻ r, g r ∂transition t q) ∂Γ) =
        ∫⁻ a, (f ∘ mark) a * OccurrenceSemigroup.act t (g ∘ mark) a ∂m := by
    rw [← measurePreserving_mark.map_eq,
      lintegral_map ((show Measurable (fun q => f q * (∫⁻ r, g r ∂transition t q)) from
        hf.mul ((Measure.measurable_lintegral hg).comp (transition t).measurable)))
        measurable_mark]
    apply lintegral_congr_ae
    filter_upwards [ae_transition_occurrence t] with a ha
    rw [ha, lintegral_map hg measurable_mark]
    rfl
  rw [pair f g hf hg, pair g f hg hf]
  exact OccurrenceSemigroup.symmetric (hf.comp measurable_mark) (hg.comp measurable_mark) t

theorem stationary (t : ℝ≥0) : Γ.bind (transition t) = Γ := by
  ext B hB
  rw [Measure.bind_apply hB (transition t).aemeasurable]
  have hi (q : Lab) : (∫⁻ r, B.indicator (fun _ => (1 : ℝ≥0∞)) r ∂transition t q) =
      transition t q B := lintegral_indicator_one hB
  let f : Lab → ℝ≥0∞ := B.indicator fun _ => 1
  have hb := detailedBalance (f := fun _ => 1) (g := f)
      measurable_const (measurable_const.indicator hB) t
  have hi' (q : Lab) : (∫⁻ r, f r ∂transition t q) = transition t q B := hi q
  simp only [one_mul, hi', lintegral_const, measure_univ, mul_one] at hb
  exact hb.trans (lintegral_indicator_one hB)

private theorem measurable_marked_shift (t : ℝ≥0) :
    Measurable (DiffusionUniqueness.shift (X := Lab) t) :=
  ContinuousMap.measurable_iff_eval.mpr fun s => ContinuousMap.measurable_eval (t + s)

/-- Deterministic whole-future identity, taken in the completed history of one row
and evaluated on a Borel future event. -/
theorem shift_row (t : ℝ≥0) (q : Lab) {B : Set MarkedLaw.MarkPath} (hB : MeasurableSet B) :
    MarkedCounted.Qgin q (DiffusionUniqueness.shift t ⁻¹' B) =
      ∫⁻ w : MarkedLaw.MarkPath, MarkedCounted.Qgin (w t) B ∂MarkedCounted.Qgin q := by
  open AugmentedFiltration FiltrationTransportGeneric in
  let Q := MarkedCounted.Qgin
  let F := GinConfFiltration.fixed (Q q)
  let τ : MarkedLaw.MarkPath → WithTop ℝ≥0 := fun _ => t
  have he : (Measure.dirac q).bind Q = Q q := Measure.dirac_bind Q.measurable q
  have h := (MarkedLaw.Q_fixed_laws NonCollision.equilibrium_WNE_eq_one (Measure.dirac q)).2
  change Whole ((Measure.dirac q).bind Q) Q DiffusionUniqueness.ev DiffusionUniqueness.shift
    (GinConfFiltration.fixed ((Measure.dirac q).bind Q)) at h
  rw [he] at h
  have hτ : IsStoppingTime F τ := isStoppingTime_const F _
  have hU : StoppedEvent (ambient (Q q)) F τ univ :=
    ⟨@MeasurableSet.univ _ (ambient (Q q)),
      fun s => by rw [univ_inter]; exact hτ s⟩
  have hb := h τ hτ univ hU B hB
  simp only [τ, WithTop.coe_lt_top, WithTop.untopD_coe, Set.ofPred_true, inter_univ,
    univ_inter, Measure.restrict_univ] at hb
  change _ = ∫⁻ w, Q (w t) B ∂completedLaw (Q q) at hb
  have hm : Measurable (fun w : MarkedLaw.MarkPath => Q (w t) B) :=
    (Q.measurable_coe hB).comp (ContinuousMap.measurable_eval t)
  have hi : @Measurable MarkedLaw.MarkPath MarkedLaw.MarkPath (ambient (Q q))
      inferInstance id := measurable_id'' le_eventuallyMeasurableSpace
  have hmap : @Measure.map MarkedLaw.MarkPath MarkedLaw.MarkPath (ambient (Q q)) inferInstance id
      (completedLaw (Q q)) = Q q := by
    ext A hA
    rw [Measure.map_apply hi hA]
    exact Measure.completion_apply _ _
  have hlin := @lintegral_map MarkedLaw.MarkPath MarkedLaw.MarkPath
    (ambient (Q q)) inferInstance (completedLaw (Q q))
      (fun w => Q (w t) B) id hm hi
  exact (Measure.completion_apply (Q q) _).symm.trans (hb.trans
    (hlin.symm.trans
      (congrArg (fun ν : Measure MarkedLaw.MarkPath => ∫⁻ w, Q (w t) B ∂ν) hmap)))

/-- Stationarity of the whole marked path law under every deterministic shift. -/
theorem stationary_shift (t : ℝ≥0) :
    (Γ.bind MarkedCounted.Qgin).map (DiffusionUniqueness.shift t) = Γ.bind MarkedCounted.Qgin := by
  let Q := MarkedCounted.Qgin
  ext B hB
  rw [Measure.map_apply (measurable_marked_shift t) hB,
    Measure.bind_apply (measurable_marked_shift t hB) Q.aemeasurable,
    Measure.bind_apply hB Q.aemeasurable]
  calc
    _ = ∫⁻ q, ∫⁻ w : MarkedLaw.MarkPath, Q (w t) B ∂Q q ∂Γ :=
      lintegral_congr fun q => shift_row t q hB
    _ = ∫⁻ q, ∫⁻ r, Q r B ∂transition t q ∂Γ := by
      apply lintegral_congr
      intro q
      change _ = ∫⁻ r, Q r B ∂(Q.map (fun w : MarkedLaw.MarkPath => w t)) q
      rw [Kernel.map_apply Q (ContinuousMap.measurable_eval t),
        lintegral_map (Q.measurable_coe hB) (ContinuousMap.measurable_eval t)]
    _ = ∫⁻ r, Q r B ∂Γ := by
      rw [← Measure.lintegral_bind (transition t).aemeasurable (Q.measurable_coe hB).aemeasurable,
        stationary]

/-- Pullback by the counted-occurrence map, with inverse obtained by reinsertion. -/
def pull : LabH ≃ₗᵢ[ℝ] OccurrenceSemigroup.L2 := by
  refine LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℝ mark measurePreserving_mark)
    (Lp.compMeasurePreservingₗ ℝ unmark measurePreserving_unmark) ?_ ?_
  · ext1 f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving unmark measurePreserving_unmark f) measurePreserving_mark,
      measurePreserving_mark.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving f measurePreserving_unmark),
      OccurrenceSemigroup.ae_incidence] with a ha hb hc
    exact ha.trans (hb.trans (congrArg (fun y => f y) (unmark_mark hc.ge)))
  · ext1 f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving mark measurePreserving_mark f) measurePreserving_unmark,
      measurePreserving_unmark.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving f measurePreserving_mark)] with q ha hb
    exact ha.trans (hb.trans (congrArg (fun y => f y) (mark_unmark q)))

theorem pull_apply (f : LabH) : ⇑(pull f) =ᵐ[m] f ∘ mark :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_mark

theorem pull_symm_apply (f : OccurrenceSemigroup.L2) :
    ⇑(pull.symm f) =ᵐ[Γ] f ∘ unmark :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_unmark

/-- The (L^2(\Gamma)) transition operator of the pinned marked path law. -/
def QL2 (t : ℝ≥0) : LabH →L[ℝ] LabH :=
  pull.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((OccurrenceSemigroup.operator t).comp pull.toContinuousLinearEquiv.toContinuousLinearMap)

theorem pull_QL2 (t : ℝ≥0) (f : LabH) :
    pull (QL2 t f) = OccurrenceSemigroup.operator t (pull f) :=
  pull.apply_symm_apply _

theorem QL2_apply (t : ℝ≥0) (f : LabH) :
    ⇑(QL2 t f) =ᵐ[Γ] fun q => ∫ r, f r ∂transition t q := by
  have hh : ∀ᵐ a ∂m, ∀ᵐ b ∂OccurrenceSemigroup.T t a, pull f b = f (mark b) :=
    Measure.ae_ae_of_ae_comp (κ := OccurrenceSemigroup.T t)
      (ae_mono (OccurrenceSemigroup.subinvariant t) (pull_apply f))
  have hrow : ∀ᵐ a ∂m, OccurrenceSemigroup.operator t (pull f) a =
      ∫ r, f r ∂transition t (mark a) := by
    filter_upwards [OccurrenceSemigroup.operator_apply t (pull f), hh, ae_transition_occurrence t]
      with a ha hb hc
    rw [ha, integral_congr_ae hb, hc,
      integral_map measurable_mark.aemeasurable
        (Lp.stronglyMeasurable f).aestronglyMeasurable]
  change ⇑(pull.symm (OccurrenceSemigroup.operator t (pull f))) =ᵐ[Γ] _
  filter_upwards [pull_symm_apply (OccurrenceSemigroup.operator t (pull f)),
    measurePreserving_unmark.quasiMeasurePreserving.ae hrow] with q hq hr
  exact hq.trans (by simpa only [mark_unmark, Function.comp_apply] using hr)

theorem QL2_norm_le (t : ℝ≥0) (f : LabH) : ‖QL2 t f‖ ≤ ‖f‖ := by
  rw [← pull.norm_map (QL2 t f), pull_QL2, ← pull.norm_map f]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (by simpa using (mul_le_mul_of_nonneg_right (OccurrenceSemigroup.operator_norm_le t)
      (norm_nonneg (pull f))))

theorem QL2_zero : QL2 0 = 1 := by
  ext1 f
  apply pull.injective
  rw [pull_QL2, OccurrenceSemigroup.operator_zero]
  rfl

theorem QL2_add (s t : ℝ≥0) : QL2 (s + t) = (QL2 s).comp (QL2 t) := by
  ext1 f
  apply pull.injective
  rw [pull_QL2, ContinuousLinearMap.comp_apply, pull_QL2, pull_QL2,
    OccurrenceSemigroup.operator_add, ContinuousLinearMap.comp_apply]

theorem QL2_symmetric (t : ℝ≥0) : (QL2 t).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪QL2 t f, g⟫ = ⟪f, QL2 t g⟫
  rw [← pull.inner_map_map (QL2 t f) g, ← pull.inner_map_map f (QL2 t g), pull_QL2, pull_QL2]
  exact OccurrenceSemigroup.operator_symmetric t (pull f) (pull g)

theorem QL2_nonnegative (t : ℝ≥0) {f : LabH} (hf : 0 ≤ᵐ[Γ] ⇑f) :
    0 ≤ᵐ[Γ] ⇑(QL2 t f) := by
  have h := Measure.ae_ae_of_ae_comp (κ := transition t) (μ := Γ)
    (by rw [stationary]; exact hf)
  filter_upwards [QL2_apply t f, h] with q hq hrow
  exact hq ▸ integral_nonneg_of_ae hrow

theorem QL2_submarkov (t : ℝ≥0) {f : LabH} (hf : 0 ≤ᵐ[Γ] ⇑f) (hf₁ : ⇑f ≤ᵐ[Γ] 1) :
    0 ≤ᵐ[Γ] ⇑(QL2 t f) ∧ ⇑(QL2 t f) ≤ᵐ[Γ] 1 := by
  have h₀ : 0 ≤ᵐ[m] ⇑(pull f) := by
    filter_upwards [measurePreserving_mark.quasiMeasurePreserving.ae hf, pull_apply f]
      with a ha he
    exact he ▸ ha
  have h₁ : ⇑(pull f) ≤ᵐ[m] 1 := by
    filter_upwards [measurePreserving_mark.quasiMeasurePreserving.ae hf₁, pull_apply f]
      with a ha he
    exact he ▸ ha
  obtain ⟨h₀, h₁⟩ := OccurrenceSemigroup.operator_submarkov t h₀ h₁
  refine ⟨?_, ?_⟩
  · filter_upwards [measurePreserving_unmark.quasiMeasurePreserving.ae h₀,
      pull_symm_apply (OccurrenceSemigroup.operator t (pull f))] with q hq he
    exact he ▸ hq
  · filter_upwards [measurePreserving_unmark.quasiMeasurePreserving.ae h₁,
      pull_symm_apply (OccurrenceSemigroup.operator t (pull f))] with q hq he
    exact he ▸ hq

private theorem QL2_row_ae (t : ℝ≥0) {f : Lab → ℝ} (hf : MemLp f 2 Γ) :
    ⇑(QL2 t (hf.toLp f)) =ᵐ[Γ] fun q => ∫ r, f r ∂transition t q := by
  have he := Measure.ae_ae_of_ae_comp (κ := transition t) (μ := Γ)
    (by rw [stationary]; exact hf.coeFn_toLp)
  filter_upwards [QL2_apply t (hf.toLp f), he] with q hq hrow
  exact hq.trans (integral_congr_ae hrow)

private theorem row_normal (q : Lab) : ∀ᵐ w ∂MarkedCounted.Qgin q, w 0 = q :=
  MarkedLaw.Q_normal NonCollision.equilibrium_WNE_eq_one q

private theorem row_tendsto {f : Lab → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ q, ‖f q‖ ≤ C)
    {s : ℕ → ℝ≥0} (hs : Tendsto s atTop (𝓝 0)) (q : Lab) :
    Tendsto (fun n => ∫ r, f r ∂transition (s n) q) atTop (𝓝 (f q)) := by
  have he (t : ℝ≥0) : (∫ r, f r ∂transition t q) =
      ∫ w : MarkedLaw.MarkPath, f (w t) ∂MarkedCounted.Qgin q := by
    change (∫ r, f r ∂(MarkedCounted.Qgin.map
      (fun w : MarkedLaw.MarkPath => w t)) q) = _
    rw [Kernel.map_apply _ (ContinuousMap.measurable_eval t),
      integral_map (ContinuousMap.measurable_eval t).aemeasurable hf.aestronglyMeasurable]
  simp_rw [he]
  have h := tendsto_integral_of_dominated_convergence (μ := MarkedCounted.Qgin q)
    (fun _ => C)
    (fun n => (hf.measurable.comp (ContinuousMap.measurable_eval (s n))).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun w => hC (w (s n)))
    (f := fun w : MarkedLaw.MarkPath => f q)
    (by
      filter_upwards [row_normal q] with w hw
      have hh : Tendsto (fun n => f (w (s n))) atTop (𝓝 (f (w 0))) :=
        (hf.comp w.continuous).continuousAt.tendsto.comp hs
      rwa [hw] at hh)
  simpa using h

private theorem pairing_tendsto {f : Lab → ℝ} (hf : Continuous f) (hLp : MemLp f 2 Γ)
    {C : ℝ} (hC : ∀ q, ‖f q‖ ≤ C) {A : Set ℂ} (hA : IsCompact A)
    (hsupp : ∀ q : Lab, q.1 ∉ A → f q = 0)
    {s : ℕ → ℝ≥0} (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => ⟪QL2 (s n) (hLp.toLp f), hLp.toLp f⟫) atTop
      (𝓝 (‖hLp.toLp f‖ ^ 2)) := by
  let B := A ×ˢ (univ : Set Conf)
  have hB : MeasurableSet B := hA.measurableSet.prod MeasurableSet.univ
  have hmass : Γ B < ⊤ := by
    rw [show Γ B = _ from MarkedWindowBounds.gamma_tag_mass hA.measurableSet]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA.measure_lt_top
  have hC0 := (norm_nonneg (f (0, ofTuple (fun i : Fin 0 => i.elim0)))).trans (hC (0, ofTuple (fun i : Fin 0 => i.elim0)))
  let g (n : ℕ) (q : Lab) := (∫ r, f r ∂transition (s n) q) * f q
  have hg n : AEStronglyMeasurable (g n) Γ :=
    ((hf.stronglyMeasurable.integral_kernel (κ := transition (s n))).mul
      hf.stronglyMeasurable).aestronglyMeasurable
  have hb : Integrable (B.indicator fun _ => C * C) Γ := by
    exact (integrable_indicator_iff hB).mpr (integrableOn_const hmass.ne)
  have hbound n : ∀ᵐ q ∂Γ, ‖g n q‖ ≤ B.indicator (fun _ => C * C) q := by
    refine ae_of_all _ fun q => ?_
    by_cases hq : q ∈ B
    · rw [indicator_of_mem hq]
      change ‖(∫ r, f r ∂transition (s n) q) * f q‖ ≤ C * C
      rw [norm_mul]
      exact mul_le_mul
        (by simpa using (norm_integral_le_of_norm_le_const (μ := transition (s n) q)
          (ae_of_all _ hC))) (hC q) (norm_nonneg _) hC0
    · have hq' : q.1 ∉ A := fun ha => hq ⟨ha, mem_univ _⟩
      simp [g, hsupp q hq', indicator_of_notMem hq]
  have hleft n : ⟪QL2 (s n) (hLp.toLp f), hLp.toLp f⟫ = ∫ q, g n q ∂Γ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [QL2_row_ae (s n) hLp, hLp.coeFn_toLp] with q hq he
    simp [g, hq, he, mul_comm]
  have hright : ‖hLp.toLp f‖ ^ 2 = ∫ q, f q * f q ∂Γ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hLp.coeFn_toLp] with q hq
    simp [hq, pow_two]
  simp_rw [hleft]
  rw [hright]
  exact tendsto_integral_of_dominated_convergence _ hg hb hbound
    (ae_of_all _ fun q => (row_tendsto hf hC hs q).mul_const (f q))

private theorem tendsto_zero_of_test {f : Lab → ℝ} (hf : Continuous f) (hLp : MemLp f 2 Γ)
    {C : ℝ} (hC : ∀ q, ‖f q‖ ≤ C) {A : Set ℂ} (hA : IsCompact A)
    (hsupp : ∀ q : Lab, q.1 ∉ A → f q = 0)
    {s : ℕ → ℝ≥0} (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => QL2 (s n) (hLp.toLp f)) atTop (𝓝 (hLp.toLp f)) := by
  let u := hLp.toLp f
  have h := pairing_tendsto hf hLp hC hA hsupp hs
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (ε ^ 2 / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hh := hN n hn
  rw [Real.dist_eq] at hh
  have hb : ‖QL2 (s n) u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (QL2_norm_le _ _) _
  rw [dist_eq_norm]
  have hsq : ‖QL2 (s n) u - u‖ ^ 2 < ε ^ 2 := by
    rw [norm_sub_sq_real]
    linarith [neg_lt_of_abs_lt hh]
  exact lt_of_not_ge fun he => hsq.not_ge (pow_le_pow_left₀ hε.le he 2)

/-- Strong continuity at time zero, proved with bounded raw tensors of compact tag support. -/
theorem QL2_tendsto_zero (u : LabH) :
    Tendsto (fun t => QL2 t u) (𝓝 0) (𝓝 u) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro s hs
  have htest (b : TaggedCutoff.BoundedCore) :
      let w := TaggedForm.markedForm.incl (TaggedCutoff.boundedCoreEmbed b)
      Tendsto (fun n => QL2 (s n) w) atTop (𝓝 w) := by
    rcases b with ⟨b, C, hC⟩
    change Tendsto (fun n => QL2 (s n) (value b)) atTop (𝓝 (value b))
    obtain ⟨A, hA, hA', _⟩ := TaggedCutoff.labTensor_window b.property.1
    exact tendsto_zero_of_test (TaggedCutoff.continuous_of_mem_LabTensor b.property.1)
        b.property.2.1 hC hA hA' hs
  have hd : DenseRange (TaggedForm.markedForm.incl ∘ TaggedCutoff.boundedCoreEmbed) :=
    TaggedForm.markedForm.dense.comp TaggedCutoff.denseRange_boundedCoreEmbed
      TaggedForm.markedForm.incl.continuous
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨b, hb⟩ := Metric.denseRange_iff.mp hd u (ε / 3) (by positivity)
  let w := TaggedForm.markedForm.incl (TaggedCutoff.boundedCoreEmbed b)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (htest b) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have huv : dist u w < ε / 3 := hb
  have hleft : dist (QL2 (s n) u) (QL2 (s n) w) ≤ dist u w := by
    simpa only [dist_eq_norm, map_sub] using QL2_norm_le (s n) (u - w)
  have hmid := hN n hn
  change dist (QL2 (s n) w) w < ε / 3 at hmid
  change dist (QL2 (s n) u) u < ε
  linarith [dist_triangle (QL2 (s n) u) (QL2 (s n) w) u,
    dist_triangle_right (QL2 (s n) w) u w]

theorem QL2_continuous (u : LabH) : Continuous (fun t => QL2 t u) := by
  have hdist (s t : ℝ≥0) (hst : s ≤ t) :
      dist (QL2 t u) (QL2 s u) ≤ ‖QL2 (t - s) u - u‖ := by
    rw [show QL2 t u = QL2 s (QL2 (t - s) u) by
      rw [← ContinuousLinearMap.comp_apply, ← QL2_add, add_comm, tsub_add_cancel_of_le hst]]
    rw [dist_eq_norm, ← map_sub]
    exact QL2_norm_le _ _
  rw [continuous_iff_continuousAt]
  intro s
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hh := Metric.tendsto_nhds.mp (QL2_tendsto_zero u) ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨δ, hδ, ?_⟩
  intro t ht
  have aux (a b : ℝ≥0) (hab : a ≤ b) (hd : dist b a < δ) :
      dist (QL2 b u) (QL2 a u) < ε := by
    have hh : b - a ∈ Metric.ball (0 : ℝ≥0) δ := by
      rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero, NNReal.coe_sub hab,
        abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab))]
      rwa [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab))] at hd
    exact (hdist a b hab).trans_lt (by
      have he : dist (QL2 (b - a) u) u < ε := hδ' hh
      simpa only [dist_eq_norm] using he)
  rcases le_total s t with h | h
  · exact aux s t h ht
  · rw [dist_comm] at ht ⊢
    exact aux t s h ht

/-- The bounded symmetric form at a fixed positive time. -/
def secant (t : ℝ≥0) (u v : LabH) : ℝ := (t : ℝ)⁻¹ * ⟪u - QL2 t u, v⟫

private theorem secant_symm (t : ℝ≥0) (u v : LabH) : secant t u v = secant t v u := by
  unfold secant
  rw [inner_sub_left, inner_sub_left, real_inner_comm u v,
    (show ⟪QL2 t u, v⟫ = ⟪u, QL2 t v⟫ from QL2_symmetric t u v),
    real_inner_comm u (QL2 t v)]

private theorem secant_nonneg (t : ℝ≥0) (u : LabH) : 0 ≤ secant t u u := by
  unfold secant
  rw [inner_sub_left, real_inner_self_eq_norm_sq]
  refine mul_nonneg (inv_nonneg.mpr t.coe_nonneg) (sub_nonneg.mpr ?_)
  exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (QL2_norm_le t u)
    (norm_nonneg u)).trans_eq (by ring))

private theorem secant_add_left (t : ℝ≥0) (u v w : LabH) :
    secant t (u + v) w = secant t u w + secant t v w := by
  unfold secant
  rw [map_add, add_sub_add_comm, inner_add_left, mul_add]

private theorem secant_smul_left (t : ℝ≥0) (c : ℝ) (u v : LabH) :
    secant t (c • u) v = c * secant t u v := by
  unfold secant
  rw [map_smul, ← smul_sub, real_inner_smul_left]
  ring

private theorem secant_sub_left (t : ℝ≥0) (u v w : LabH) :
    secant t (u - v) w = secant t u w - secant t v w := by
  unfold secant
  rw [map_sub, sub_sub_sub_comm, inner_sub_left, mul_sub]

private theorem secant_continuous (t : ℝ≥0) : Continuous (fun u => secant t u u) := by
  unfold secant
  fun_prop

-- A chord bounds a continuous midpoint-convex function. Use the leftmost
-- maximizer after subtracting the chord.
private theorem chord_le (f : ℝ → ℝ) (hf : Continuous f)
    (hm : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f ((x + y) / 2) ≤ (f x + f y) / 2)
    {a b z : ℝ} (ha : 0 ≤ a) (hab : a < b) (hz : z ∈ Icc a b) :
    f z ≤ f a + (z - a) / (b - a) * (f b - f a) := by
  let g (x : ℝ) := f x - (f a + (x - a) / (b - a) * (f b - f a))
  have hg : Continuous g := by unfold g; fun_prop
  have hb0 : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have ga : g a = 0 := by simp [g]
  have gb : g b = 0 := by simp [g, hb0]
  by_contra! h
  have hgz : 0 < g z := sub_pos.mpr h
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨z, hz⟩ hg.continuousOn
  let M := g v
  have hmpos : 0 < M := hgz.trans_le (hmax hz)
  let K := Icc a b ∩ g ⁻¹' {M}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage hg)
  obtain ⟨u, hu, hmin⟩ := hK.exists_isLeast ⟨v, hv, rfl⟩
  have huM : g u = M := hu.2
  have hua : a < u := hu.1.1.lt_of_ne (by rintro rfl; linarith [ga])
  have hub : u < b := hu.1.2.lt_of_ne (by rintro rfl; linarith [gb])
  let d := min (u - a) (b - u)
  have hd : 0 < d := lt_min (sub_pos.mpr hua) (sub_pos.mpr hub)
  have h₁ : u - d ∈ Icc a b := ⟨by linarith [min_le_left (u-a) (b-u)], by linarith⟩
  have h₂ : u + d ∈ Icc a b := ⟨by linarith, by linarith [min_le_right (u-a) (b-u)]⟩
  have hmid := hm (u - d) (u + d) (ha.trans h₁.1) (ha.trans h₂.1)
  rw [show (u - d + (u + d)) / 2 = u by ring] at hmid
  have hch := show g u ≤ (g (u - d) + g (u + d)) / 2 by
    unfold g
    linarith [show
      (u - d - a) / (b - a) * (f b - f a) + (u + d - a) / (b - a) * (f b - f a) =
      2 * ((u - a) / (b - a) * (f b - f a)) by ring]
  have hL : g (u-d) ≤ M := hmax h₁
  have hR : g (u+d) ≤ M := hmax h₂
  have hh : g (u-d) = M := by linarith
  have hle : u ≤ u - d := hmin ⟨h₁, hh⟩
  linarith

private def correlation (u : LabH) (t : ℝ) : ℝ := ⟪QL2 t.toNNReal u, u⟫

private theorem continuous_correlation (u : LabH) : Continuous (correlation u) :=
  ((QL2_continuous u).comp continuous_real_toNNReal).inner continuous_const

private theorem correlation_add (u : LabH) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    correlation u (s + t) = ⟪QL2 t.toNNReal u, QL2 s.toNNReal u⟫ := by
  unfold correlation
  rw [Real.toNNReal_add hs ht, QL2_add, ContinuousLinearMap.comp_apply]
  exact QL2_symmetric s.toNNReal _ _

private theorem correlation_midpoint (u : LabH) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    correlation u ((s + t) / 2) ≤ (correlation u s + correlation u t) / 2 := by
  have hs₂ : 0 ≤ s / 2 := by positivity
  have ht₂ : 0 ≤ t / 2 := by positivity
  have h₁ : correlation u s = ⟪QL2 (s / 2).toNNReal u, QL2 (s / 2).toNNReal u⟫ := by
    convert correlation_add u hs₂ hs₂ using 2
    ring
  have h₂ : correlation u t = ⟪QL2 (t / 2).toNNReal u, QL2 (t / 2).toNNReal u⟫ := by
    convert correlation_add u ht₂ ht₂ using 2
    ring
  rw [show (s + t) / 2 = s / 2 + t / 2 by ring, correlation_add u hs₂ ht₂, h₁, h₂,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  nlinarith [norm_sub_sq_real (QL2 (t / 2).toNNReal u) (QL2 (s / 2).toNNReal u),
    sq_nonneg ‖QL2 (t / 2).toNNReal u - QL2 (s / 2).toNNReal u‖]

private theorem correlation_zero (u : LabH) : correlation u 0 = ‖u‖ ^ 2 := by
  simp [correlation, QL2_zero]

private theorem secant_diag (t : ℝ≥0) (u : LabH) :
    secant t u u = (correlation u 0 - correlation u t) / t := by
  simp [secant, correlation, QL2_zero, inner_sub_left, div_eq_mul_inv, mul_comm]

theorem secant_antitone (u : LabH) {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) :
    secant t u u ≤ secant s u u := by
  rcases eq_or_lt_of_le hst with rfl | hst
  · rfl
  have ht : 0 < (t : ℝ) := hs.trans hst
  have hsr : 0 < (s : ℝ) := hs
  have h := chord_le (correlation u) (continuous_correlation u) (correlation_midpoint u)
    (a := 0) (b := (t : ℝ)) (z := (s : ℝ)) le_rfl ht ⟨hsr.le, hst.le⟩
  simp only [sub_zero] at h
  rw [secant_diag, secant_diag, div_le_div_iff₀ ht hsr]
  have h' : correlation u s - correlation u 0 ≤ (s : ℝ) / t *
      (correlation u t - correlation u 0) := by linarith
  rw [div_mul_eq_mul_div] at h'
  have h'' := (le_div_iff₀ ht).mp h'
  nlinarith [show
    (correlation u 0 - correlation u s) * (t : ℝ) =
      -((correlation u s - correlation u 0) * (t : ℝ)) by ring]

private theorem secant_add_bound (t : ℝ≥0) (u v : LabH) :
    secant t (u + v) (u + v) ≤ 2 * (secant t u u + secant t v v) := by
  have h := secant_nonneg t (u - v)
  rw [secant_sub_left, secant_symm t u (u - v), secant_symm t v (u - v),
    secant_sub_left, secant_sub_left] at h
  rw [secant_add_left, secant_symm t u (u + v), secant_symm t v (u + v),
    secant_add_left, secant_add_left]
  linarith

/-- The value domain is determined by bounded positive-time secants. -/
def valueDomain : Submodule ℝ LabH where
  carrier := {u | ∃ C : ℝ, ∀ t : ℝ≥0, 0 < t → secant t u u ≤ C}
  zero_mem' := ⟨0, fun t _ => by simp [secant]⟩
  add_mem' := by
    intro u v hu hv
    obtain ⟨C, hC⟩ := hu
    obtain ⟨D, hD⟩ := hv
    exact ⟨2 * (C + D), fun t ht => (secant_add_bound t u v).trans
      (by linarith [hC t ht, hD t ht])⟩
  smul_mem' := by
    intro c u hu
    obtain ⟨C, hC⟩ := hu
    refine ⟨c ^ 2 * C, fun t ht => ?_⟩
    rw [secant_smul_left, secant_symm t u (c • u), secant_smul_left]
    calc
      _ = c ^ 2 * secant t u u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC t ht) (sq_nonneg c)

theorem mem_valueDomain (u : LabH) :
    u ∈ valueDomain ↔ ∃ C : ℝ, ∀ t : ℝ≥0, 0 < t → secant t u u ≤ C := Iff.rfl

private def secantRange (u : LabH) : Set ℝ :=
  range (fun t : Ioi (0 : ℝ≥0) => secant t.val u u)

private theorem secantRange_nonempty (u : LabH) : (secantRange u).Nonempty :=
  ⟨secant 1 u u, ⟨⟨1, mem_Ioi.mpr zero_lt_one⟩, rfl⟩⟩

private theorem secantRange_bdd {u : LabH} (hu : u ∈ valueDomain) : BddAbove (secantRange u) := by
  obtain ⟨C, hC⟩ := hu
  exact ⟨C, by rintro _ ⟨⟨t, ht⟩, rfl⟩; exact hC t ht⟩

private theorem tendsto_secant_diag {u : LabH} (hu : u ∈ valueDomain) :
    Tendsto (fun t => secant t u u) (𝓝[>] 0) (𝓝 (sSup (secantRange u))) := by
  have hb := secantRange_bdd hu
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_, ⟨⟨δ, hδ⟩, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (secantRange_nonempty u) ha
    have hδ' : Iio δ ∈ 𝓝[>] (0 : ℝ≥0) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0)), hδ'] with t ht htδ
    exact hlt.trans_le (secant_antitone u ht htδ.le)
  · intro a ha
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with t ht
    exact (le_csSup hb ⟨⟨t, ht⟩, rfl⟩).trans_lt ha

/-- Carrier of the closed form. Its norm is the graph norm of the secant limit. -/
def FormDomain : Type := ↥valueDomain

namespace FormDomain

instance : AddCommGroup FormDomain := inferInstanceAs (AddCommGroup ↥valueDomain)

instance : Module ℝ FormDomain := inferInstanceAs (Module ℝ ↥valueDomain)

def val (u : FormDomain) : LabH := (show ↥valueDomain from u).val

theorem mem (u : FormDomain) : val u ∈ valueDomain := (show ↥valueDomain from u).property

def ofMem (u : LabH) (h : u ∈ valueDomain) : FormDomain := ⟨u, h⟩

theorem val_injective : Function.Injective val := fun _ _ h => Subtype.ext h

@[simp] theorem val_ofMem (u : LabH) (h : u ∈ valueDomain) : val (ofMem u h) = u := rfl

@[simp] theorem val_add (u v : FormDomain) : val (u + v) = val u + val v := rfl

@[simp] theorem val_sub (u v : FormDomain) : val (u - v) = val u - val v := rfl

@[simp] theorem val_smul (c : ℝ) (u : FormDomain) : val (c • u) = c • val u := rfl

@[simp] theorem val_zero : val 0 = 0 := rfl

/-- Polarize the limits of the diagonal secants. -/
def energy (u v : FormDomain) : ℝ :=
  (sSup (secantRange (val (u + v))) - sSup (secantRange (val (u - v)))) / 4

private theorem secant_polarization (t : ℝ≥0) (u v : LabH) :
    secant t u v = (secant t (u + v) (u + v) - secant t (u - v) (u - v)) / 4 := by
  conv_rhs =>
    rw [secant_add_left, secant_symm t u (u + v), secant_symm t v (u + v),
      secant_add_left, secant_add_left, secant_sub_left, secant_symm t u (u - v),
      secant_symm t v (u - v), secant_sub_left, secant_sub_left]
  rw [secant_symm t v u]
  ring

theorem tendsto_energy (u v : FormDomain) :
    Tendsto (fun t => secant t (val u) (val v)) (𝓝[>] 0) (𝓝 (energy u v)) := by
  unfold energy
  simpa only [val_add, val_sub, ← secant_polarization] using
    ((tendsto_secant_diag (mem (u + v))).sub (tendsto_secant_diag (mem (u - v)))).div_const 4

theorem energy_diag (u : FormDomain) : energy u u = sSup (secantRange (val u)) :=
  tendsto_nhds_unique (tendsto_energy u u) (tendsto_secant_diag (mem u))

theorem energy_nonneg (u : FormDomain) : 0 ≤ energy u u := by
  rw [energy_diag]
  exact (secant_nonneg 1 _).trans (le_csSup (secantRange_bdd (mem u)) ⟨⟨1, mem_Ioi.mpr zero_lt_one⟩, rfl⟩)

theorem energy_symm (u v : FormDomain) : energy u v = energy v u :=
  tendsto_nhds_unique ((tendsto_energy u v).congr fun t => secant_symm t _ _) (tendsto_energy v u)

theorem energy_add_left (u v w : FormDomain) : energy (u + v) w = energy u w + energy v w :=
  tendsto_nhds_unique (tendsto_energy (u + v) w) (by
    simpa only [val_add, secant_add_left] using (tendsto_energy u w).add (tendsto_energy v w))

theorem energy_smul_left (c : ℝ) (u v : FormDomain) : energy (c • u) v = c * energy u v :=
  tendsto_nhds_unique (tendsto_energy (c • u) v) (by
    simpa only [val_smul, secant_smul_left] using (tendsto_energy u v).const_mul c)

@[instance_reducible] private def innerCore : InnerProductSpace.Core ℝ FormDomain where
  inner u v := ⟪val u, val v⟫ + energy u v
  conj_inner_symm u v := by rw [RCLike.conj_to_real, real_inner_comm, energy_symm v u]
  re_inner_nonneg u := add_nonneg real_inner_self_nonneg (energy_nonneg u)
  add_left u v w := by rw [val_add, inner_add_left, energy_add_left]; ring
  smul_left u v c := by rw [val_smul, real_inner_smul_left, RCLike.conj_to_real,
    energy_smul_left, mul_add]
  definite u hu := by
    apply val_injective
    have hz : ⟪val u, val u⟫ + energy u u = 0 := hu
    rw [real_inner_self_eq_norm_sq] at hz
    have h := energy_nonneg u
    have hn : ‖val u‖ = 0 := by nlinarith [norm_nonneg (val u)]
    simpa using hn

instance : NormedAddCommGroup FormDomain := innerCore.toNormedAddCommGroup

instance : InnerProductSpace ℝ FormDomain := InnerProductSpace.ofCore innerCore.toCore

theorem graph_norm (u : FormDomain) : ‖u‖ ^ 2 = ‖val u‖ ^ 2 + energy u u := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪val u, val u⟫ + energy u u = _
  rw [real_inner_self_eq_norm_sq]

theorem norm_val_le (u : FormDomain) : ‖val u‖ ≤ ‖u‖ := by
  apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
  simp only [← pow_two, graph_norm]
  linarith [energy_nonneg u]

def incl : FormDomain →L[ℝ] LabH :=
  (show FormDomain →ₗ[ℝ] LabH from ⟨⟨val, val_add⟩, val_smul⟩).mkContinuous 1
    fun u => by simpa using norm_val_le u

@[simp] theorem incl_apply (u : FormDomain) : incl u = val u := rfl

end FormDomain

private theorem correlation_shift (r t : ℝ≥0) (u : LabH) :
    correlation (QL2 r u) t = correlation u ((t : ℝ) + 2 * (r : ℝ)) := by
  have hr : (t : ℝ) + 2 * (r : ℝ) = ((r + (t + r) : ℝ≥0) : ℝ) := by push_cast; ring
  rw [hr]
  simp only [correlation, Real.toNNReal_coe]
  rw [QL2_add r (t + r), ContinuousLinearMap.comp_apply]
  rw [show ⟪QL2 r (QL2 (t + r) u), u⟫ = ⟪QL2 (t + r) u, QL2 r u⟫
    from QL2_symmetric r _ _]
  rw [QL2_add t r, ContinuousLinearMap.comp_apply]

theorem QL2_mem_valueDomain {r : ℝ≥0} (hr : 0 < r) (u : LabH) :
    QL2 r u ∈ valueDomain := by
  let a : ℝ := 2 * (r : ℝ)
  have ha : 0 < a := mul_pos (by norm_num) (show 0 < (r : ℝ) from hr)
  refine ⟨(correlation u 0 - correlation u a) / a, fun t ht => ?_⟩
  have ht' : 0 < (t : ℝ) := ht
  have hzero : correlation (QL2 r u) 0 = correlation u a := by
    simpa only [NNReal.coe_zero, zero_add, a] using correlation_shift r 0 u
  rw [secant_diag, hzero, correlation_shift r t u]
  change (correlation u a - correlation u ((t : ℝ) + a)) / (t : ℝ) ≤ _
  have h := chord_le (correlation u) (continuous_correlation u) (correlation_midpoint u)
    (a := 0) (b := (t : ℝ) + a) (z := a) le_rfl (by positivity)
    ⟨ha.le, le_add_of_nonneg_left ht'.le⟩
  simp only [sub_zero] at h
  have h₁ : correlation u a - correlation u 0 ≤
      a / ((t : ℝ) + a) * (correlation u ((t : ℝ) + a) - correlation u 0) := by linarith
  rw [div_mul_eq_mul_div] at h₁
  have h₂ := (le_div_iff₀ (by positivity : 0 < (t : ℝ) + a)).mp h₁
  rw [div_le_div_iff₀ ht' ha]
  linarith [show
    (correlation u a - correlation u 0) * ((t : ℝ) + a) -
      a * (correlation u ((t : ℝ) + a) - correlation u 0) =
    (correlation u a - correlation u ((t : ℝ) + a)) * a -
      (correlation u 0 - correlation u a) * (t : ℝ) by ring]

namespace FormDomain

theorem dense_incl : DenseRange incl := by
  intro u
  have h : Tendsto (fun t : ℝ≥0 => QL2 t u) (𝓝[>] 0) (𝓝 u) :=
    (QL2_tendsto_zero u).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto h
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with t ht
  exact ⟨ofMem _ (QL2_mem_valueDomain ht u), rfl⟩

private theorem continuous_secant_norm (t : ℝ≥0) (u : LabH) :
    Continuous (fun v : LabH => ‖u - v‖ ^ 2 + secant t (u - v) (u - v)) :=
  ((continuous_const.sub continuous_id).norm.pow 2).add
    ((secant_continuous t).comp (continuous_const.sub continuous_id))

theorem secant_le_energy (u : FormDomain) {t : ℝ≥0} (ht : 0 < t) :
    secant t (val u) (val u) ≤ energy u u := by
  rw [energy_diag]
  exact le_csSup (secantRange_bdd (mem u)) ⟨⟨t, ht⟩, rfl⟩

private theorem graph_bound_of_secants (u : FormDomain) (C : ℝ)
    (h : ∀ t : ℝ≥0, 0 < t → ‖val u‖ ^ 2 + secant t (val u) (val u) ≤ C) :
    ‖u‖ ^ 2 ≤ C := by
  rw [graph_norm]
  apply le_of_tendsto (tendsto_const_nhds.add (tendsto_energy u u))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with t ht
  exact h t ht

private theorem cauchy_secants (f : ℕ → FormDomain) (hf : CauchySeq f) {u : LabH}
    (hu : Tendsto (fun n => val (f n)) atTop (𝓝 u)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ≥0, 0 < t →
      ‖val (f n) - u‖ ^ 2 + secant t (val (f n) - u) (val (f n) - u) ≤ ε ^ 2 := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf ε hε
  refine ⟨N, fun n hn t ht => ?_⟩
  have hlim := (continuous_secant_norm t (val (f n))).continuousAt.tendsto.comp hu
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop N] with k hk
  have hdist : ‖f n - f k‖ < ε := by simpa only [dist_eq_norm] using hN n hn k hk
  calc
    _ = ‖val (f n - f k)‖ ^ 2 + secant t (val (f n - f k)) (val (f n - f k)) := rfl
    _ ≤ ‖f n - f k‖ ^ 2 := by
      rw [graph_norm]
      exact add_le_add_right (secant_le_energy _ ht) _
    _ ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist.le 2

instance : CompleteSpace FormDomain := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (incl.uniformContinuous.comp_cauchySeq hf)
  obtain ⟨N, hN⟩ := cauchy_secants f hf hu zero_lt_one
  have hd : val (f N) - u ∈ valueDomain :=
    ⟨1, fun t ht => by linarith [hN N le_rfl t ht, sq_nonneg ‖val (f N) - u‖]⟩
  have hdu : u ∈ valueDomain := by
    simpa using valueDomain.sub_mem (mem (f N)) hd
  let v := ofMem u hdu
  refine ⟨v, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N', hN'⟩ := cauchy_secants f hf hu (show 0 < ε / 2 by positivity)
  refine ⟨N', fun n hn => ?_⟩
  have h : ‖f n - v‖ ^ 2 ≤ (ε / 2) ^ 2 := graph_bound_of_secants _ _ (hN' n hn)
  rw [dist_eq_norm]
  have hn' : ‖f n - v‖ ≤ ε / 2 := by
    simp only [pow_two] at h
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) h
  linarith

end FormDomain

/-- The nonnegative closed symmetric form determined by the marked transition semigroup. -/
def form : ClosedForm LabH FormDomain where
  incl := FormDomain.incl
  injective := FormDomain.val_injective
  dense := FormDomain.dense_incl
  energy :=
    { toFun := fun u => {
        toFun := FormDomain.energy u
        map_add' := fun v w => by
          rw [FormDomain.energy_symm u (v + w), FormDomain.energy_add_left,
            FormDomain.energy_symm v u, FormDomain.energy_symm w u]
        map_smul' := fun c v => by
          rw [FormDomain.energy_symm u (c • v), FormDomain.energy_smul_left,
            FormDomain.energy_symm v u]
          rfl }
      map_add' := fun u v => by ext1 w; exact FormDomain.energy_add_left u v w
      map_smul' := fun c u => by ext1 v; exact FormDomain.energy_smul_left c u v }
  nonneg := FormDomain.energy_nonneg
  graph_inner := fun _ _ => rfl

theorem form_domain : form.domain = valueDomain := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    exact FormDomain.mem v
  · intro hu
    exact ⟨FormDomain.ofMem u hu, rfl⟩

theorem form_energy_tendsto (u v : FormDomain) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * ⟪form.incl u - QL2 t (form.incl u), form.incl v⟫)
      (𝓝[>] 0) (𝓝 (form.energy u v)) :=
  FormDomain.tendsto_energy u v

/-- A computed finite right secant places an ambient value in the closed form domain. -/
theorem mem_valueDomain_of_tendsto {u : LabH} {L : ℝ}
    (h : Tendsto (fun t => secant t u u) (𝓝[>] 0) (𝓝 L)) :
    u ∈ valueDomain := by
  refine ⟨L, fun t ht => ?_⟩
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs hst
  exact secant_antitone u hs hst.le

private def discounted (a : ℝ) (u : LabH) (s : ℝ) : LabH :=
  Real.exp (-a * s) • QL2 s.toNNReal u

private theorem continuous_discounted (a : ℝ) (u : LabH) : Continuous (discounted a u) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    ((QL2_continuous u).comp continuous_real_toNNReal)

private theorem integrable_discounted {a : ℝ} (ha : 0 < a) (u : LabH) :
    IntegrableOn (discounted a u) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).mul_const ‖u‖).mono'
    (continuous_discounted a u).aestronglyMeasurable
  exact ae_of_all _ fun s => by
    simp only [discounted, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (QL2_norm_le _ _) (Real.exp_pos _).le

private def laplace (a : ℝ) (u : LabH) : LabH := ∫ s in Ioi (0 : ℝ), discounted a u s

private theorem discount_shift {a : ℝ} (ha : 0 < a) (u : LabH) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-a * t) • QL2 t.toNNReal (laplace a u) =
      laplace a u - ∫ r in (0 : ℝ)..t, discounted a u r := by
  have htr := (measurePreserving_add_right (volume : Measure ℝ) t).setIntegral_preimage_emb
    (MeasurableEquiv.addRight t).measurableEmbedding (discounted a u) (Ioi t)
  have hpre : (fun r : ℝ => r + t) ⁻¹' Ioi t = Ioi 0 := by ext r; simp
  change (∫ r in (fun s : ℝ => s + t) ⁻¹' Ioi t, discounted a u (r + t)) = _ at htr
  rw [hpre] at htr
  have hi := intervalIntegral.integral_interval_add_Ioi (integrable_discounted ha u)
    ((integrable_discounted ha u).mono_set (Ioi_subset_Ioi ht))
  rw [laplace, ← (QL2 t.toNNReal).integral_comp_comm (integrable_discounted ha u),
    ← integral_smul, ← hi, add_sub_cancel_left, ← htr]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 ≤ r := (mem_Ioi.mp hr).le
  simp only [discounted, map_smul, smul_smul, Real.toNNReal_add hr' ht]
  rw [add_comm r.toNNReal, QL2_add, ContinuousLinearMap.comp_apply, ← Real.exp_add]
  rw [show -a * t + -a * r = -a * (r + t) by ring]

private theorem laplace_derivative {a : ℝ} (ha : 0 < a) (u : LabH) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (laplace a u - QL2 t (laplace a u)))
      (𝓝[>] 0) (𝓝 (u - a • laplace a u)) := by
  let I (s : ℝ) : LabH := ∫ r in (0 : ℝ)..s, discounted a u r
  let L := laplace a u
  have hI : HasDerivAt I u 0 := by
    have hc := continuous_discounted a u
    have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    simpa [I, discounted, QL2_zero] using h
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (a * s)) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).exp
  have hder : HasDerivAt (fun s : ℝ => L - Real.exp (a * s) • (L - I s))
      (u - a • L) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) L).sub
      (hexp.smul ((hasDerivAt_const (0 : ℝ) L).sub hI))
    convert h using 1
    simp [I, sub_eq_add_neg, add_comm]
  have he (s : ℝ) (hs : 0 ≤ s) :
      Real.exp (a * s) • (L - I s) = QL2 s.toNNReal L := by
    rw [show L - I s = _ from (discount_shift ha u hs).symm, smul_smul, ← Real.exp_add,
      show a * s + -a * s = 0 by ring, Real.exp_zero, one_smul]
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(NNReal.tendsto_coe.mpr tendsto_id).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with t ht
    exact ht
  have h := hder.tendsto_slope_zero_right.comp ht
  apply h.congr
  intro t
  simp only [Function.comp_apply, zero_add]
  rw [show I 0 = 0 by simp [I], mul_zero, Real.exp_zero, one_smul, sub_zero, sub_self,
    sub_zero, he (t : ℝ) t.coe_nonneg, Real.toNNReal_coe]

private theorem laplace_resolvent {a : ℝ} (ha : 0 < a) (u : LabH) :
    laplace a u = form.resolvent a ha u := by
  let L := laplace a u
  have hlim (v : LabH) : Tendsto (fun t => secant t L v) (𝓝[>] 0)
      (𝓝 ⟪u - a • L, v⟫) := by
    simpa only [secant, real_inner_smul_left] using
      (laplace_derivative ha u).inner (𝕜 := ℝ) (tendsto_const_nhds (x := v))
  have hL : L ∈ valueDomain := mem_valueDomain_of_tendsto (hlim L)
  let l := FormDomain.ofMem L hL
  have hs : l = form.solve a ha u := by
    apply form.solve_unique ha
    intro v
    have he : form.energy l v = ⟪u - a • L, form.incl v⟫ :=
      tendsto_nhds_unique (FormDomain.tendsto_energy l v) (hlim (form.incl v))
    rw [he, inner_sub_left, real_inner_smul_left]
    change ⟪u, form.incl v⟫ - a * ⟪L, form.incl v⟫ +
      a * ⟪L, form.incl v⟫ = ⟪u, form.incl v⟫
    ring
  exact congrArg form.incl hs

/-- The closed form's variational resolvents are the Laplace transforms of the marked rows. -/
theorem form_isAssociated : form.IsAssociated QL2 where
  zero := QL2_zero
  add := QL2_add
  bound := QL2_norm_le
  symm t u v := QL2_symmetric t u v
  strong := QL2_continuous
  laplace _ ha u := laplace_resolvent ha u

theorem form_semigroup : form.semigroup = QL2 :=
  form.associated_unique form.isAssociated form_isAssociated

/-- Under Campbell equilibrium, the ordered pair of states at times zero and `t`. -/
def joint (t : ℝ≥0) : Measure (Lab × Lab) := Γ ⊗ₘ transition t

theorem joint_fst_preserving (t : ℝ≥0) : MeasurePreserving Prod.fst (joint t) Γ :=
  ⟨measurable_fst, Measure.fst_compProd Γ (transition t)⟩

theorem joint_snd_preserving (t : ℝ≥0) : MeasurePreserving Prod.snd (joint t) Γ :=
  ⟨measurable_snd, (Measure.snd_compProd Γ (transition t)).trans (stationary t)⟩

theorem joint_swap (t : ℝ≥0) : (joint t).map Prod.swap = joint t := by
  symm
  let S (n : ℕ) : Set (Lab × Lab) := spanningSets Γ n ×ˢ (univ : Set Lab)
  apply Measure.ext_of_generateFrom_of_iUnion _ S generateFrom_prod.symm isPiSystem_prod
  · ext p
    have hp : p.1 ∈ ⋃ n, spanningSets Γ n := by rw [iUnion_spanningSets]; trivial
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    exact ⟨fun _ => trivial, fun _ => mem_iUnion.mpr ⟨n, hn, mem_univ _⟩⟩
  · intro n
    refine ⟨spanningSets Γ n, ?_, univ, ?_, rfl⟩
    · change MeasurableSet (spanningSets Γ n)
      exact measurableSet_spanningSets Γ n
    · change MeasurableSet (univ : Set Lab)
      exact MeasurableSet.univ
  · intro n
    have h : joint t (S n) = Γ (spanningSets Γ n) := by
      have hm := congrArg (fun μ : Measure Lab => μ (spanningSets Γ n))
        (joint_fst_preserving t).map_eq
      change (Measure.map Prod.fst (joint t)) (spanningSets Γ n) = _ at hm
      rw [Measure.map_apply measurable_fst (measurableSet_spanningSets Γ n)] at hm
      convert hm using 2
      ext p
      simp [S]
    rw [h]
    exact measure_spanningSets_lt_top Γ n |>.ne
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    change MeasurableSet A at hA
    change MeasurableSet B at hB
    rw [Measure.map_apply measurable_swap (hA.prod hB)]
    have hpre : Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A := by ext p; exact and_comm
    rw [hpre]
    have hrect (C D : Set Lab) (hC : MeasurableSet C) (hD : MeasurableSet D) :
        joint t (C ×ˢ D) = ∫⁻ q, C.indicator (fun _ => (1 : ℝ≥0∞)) q *
          (∫⁻ r, D.indicator (fun _ => (1 : ℝ≥0∞)) r ∂transition t q) ∂Γ := by
      rw [joint, Measure.compProd_apply (hC.prod hD)]
      apply lintegral_congr
      intro q
      have hi : (∫⁻ r, D.indicator (fun _ => (1 : ℝ≥0∞)) r ∂transition t q) =
        transition t q D := lintegral_indicator_one hD
      rw [hi]
      by_cases hq : q ∈ C
      · rw [indicator_of_mem hq, one_mul]
        congr 1
        ext x
        simp [hq]
      · rw [indicator_of_notMem hq, zero_mul]
        have hpre : Prod.mk q ⁻¹' (C ×ˢ D) = ∅ := by ext x; simp [hq]
        rw [hpre, measure_empty]
    rw [hrect A B hA hB, hrect B A hB hA]
    exact detailedBalance (measurable_const.indicator hA) (measurable_const.indicator hB) t

/-- The quadratic secant equals the squared endpoint increment divided by twice the lag. -/
theorem secant_eq_increment (t : ℝ≥0) (u : LabH) :
    secant t u u = (2 * (t : ℝ))⁻¹ * ∫ p : Lab × Lab, (u p.2 - u p.1)^2 ∂joint t := by
  let X (p : Lab × Lab) : ℝ := u p.1
  let Y (p : Lab × Lab) : ℝ := u p.2
  have hx : MemLp X 2 (joint t) := (Lp.memLp u).comp_measurePreserving (joint_fst_preserving t)
  have hy : MemLp Y 2 (joint t) := (Lp.memLp u).comp_measurePreserving (joint_snd_preserving t)
  have hxy : Integrable (fun p => X p * Y p) (joint t) := hx.integrable_mul hy
  have hi : (∫ p, X p * Y p ∂joint t) = ⟪QL2 t u, u⟫ := by
    unfold joint at hxy ⊢
    rw [Measure.integral_compProd hxy, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [QL2_apply t u] with q hq
    change (∫ r, u q * u r ∂transition t q) = _
    rw [integral_const_mul, ← hq]
    simp
  have hs (f : Lab × Lab → Lab) (hf : MeasurePreserving f (joint t) Γ) :
      (∫ p, u (f p) ^ 2 ∂joint t) = ‖u‖ ^ 2 := by
    let g (q : Lab) : ℝ := u q ^ 2
    have hm : AEStronglyMeasurable g (Measure.map f (joint t)) := by
      rw [hf.map_eq]
      exact (Lp.memLp u).integrable_sq.1
    calc
      _ = ∫ q, g q ∂(joint t).map f := (integral_map hf.measurable.aemeasurable hm).symm
      _ = ∫ q, g q ∂Γ := congrArg (fun μ : Measure Lab => ∫ q, g q ∂μ) hf.map_eq
      _ = _ := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        exact integral_congr_ae (ae_of_all _ fun q => by simp [g])
  have hx' : (∫ p, (X p)^2 ∂joint t) = ‖u‖ ^ 2 := hs Prod.fst (joint_fst_preserving t)
  have hy' : (∫ p, (Y p)^2 ∂joint t) = ‖u‖ ^ 2 := hs Prod.snd (joint_snd_preserving t)
  change secant t u u = _ * ∫ p, (Y p - X p)^2 ∂joint t
  have expand : (fun p => (Y p - X p)^2) =
      fun p => (Y p)^2 + (X p)^2 - 2 * (X p * Y p) := by ext p; ring
  have ha : Integrable (fun p => Y p ^ 2 + X p ^ 2) (joint t) :=
    hy.integrable_sq.add hx.integrable_sq
  have hb : Integrable (fun p => 2 * (X p * Y p)) (joint t) := hxy.const_mul _
  rw [expand, integral_sub ha hb, integral_add hy.integrable_sq hx.integrable_sq,
    integral_const_mul, hx', hy', hi]
  simp only [secant, inner_sub_left, real_inner_self_eq_norm_sq]
  rw [mul_inv]
  norm_num
  ring

private theorem integrable_increment (t : ℝ≥0) (u : LabH) :
    Integrable (fun p : Lab × Lab => (u p.2 - u p.1)^2) (joint t) :=
  (((Lp.memLp u).comp_measurePreserving (joint_snd_preserving t)).sub
    ((Lp.memLp u).comp_measurePreserving (joint_fst_preserving t))).integrable_sq

/-- Every real normal contraction acts on the secant form. -/
theorem normalContraction_operates (u : FormDomain) (c : ℝ → ℝ)
    (hc : LipschitzWith 1 c) (h₀ : c 0 = 0) :
    ∃ v : FormDomain, (∀ᵐ q ∂Γ, form.incl v q = c (form.incl u q)) ∧
      form.energy v v ≤ form.energy u u := by
  have hd (x y : ℝ) : ‖c x - c y‖ ≤ ‖x - y‖ := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hc.dist_le_mul x y
  let f := form.incl u
  have hm : MemLp (fun q => c (f q)) 2 Γ :=
    (Lp.memLp f).mono (hc.continuous.measurable.comp (Lp.stronglyMeasurable f).measurable
      |>.aestronglyMeasurable) (ae_of_all _ fun q => by simpa [h₀] using hd (f q) 0)
  let g := hm.toLp _
  have hle (t : ℝ≥0) : secant t g g ≤ secant t f f := by
    rw [secant_eq_increment, secant_eq_increment]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (by positivity))
    refine integral_mono_ae (integrable_increment t g) (integrable_increment t f) ?_
    filter_upwards [(joint_fst_preserving t).quasiMeasurePreserving.ae hm.coeFn_toLp,
      (joint_snd_preserving t).quasiMeasurePreserving.ae hm.coeFn_toLp] with p hp hq
    change (g p.2 - g p.1)^2 ≤ (f p.2 - f p.1)^2
    change g p.1 = c (f p.1) at hp
    change g p.2 = c (f p.2) at hq
    rw [hp, hq]
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (hd (f p.2) (f p.1)) 2
  have hg : g ∈ valueDomain := ⟨form.energy u u, fun t ht =>
    (hle t).trans (FormDomain.secant_le_energy u ht)⟩
  let v := FormDomain.ofMem g hg
  refine ⟨v, hm.coeFn_toLp, ?_⟩
  apply le_of_tendsto (FormDomain.tendsto_energy v v)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with t ht
  exact (hle t).trans (FormDomain.secant_le_energy u ht)

/-- The form of the pinned transition semigroup is Dirichlet on the full Campbell space. -/
theorem form_isDirichlet : form.IsDirichlet (μ := Γ) :=
  form.isDirichlet_of_normalContractions normalContraction_operates

section TagTest

open Ginibre.Dyn.ChartEnergy
open scoped ContDiff CompactlySupported

private theorem tag_measurePreserving :
    MeasurePreserving (Prod.fst : Lab → ℂ) Γ (ENNReal.ofReal Real.pi⁻¹ • volume) :=
  (show MeasurePreserving (Prod.snd : Occ → ℂ) m (ENNReal.ofReal Real.pi⁻¹ • volume)
    from ⟨measurable_snd, particleMeasure_position_marginal⟩).comp measurePreserving_unmark

private theorem tagTest_gradient (b : UnmarkedDense.Test) (q : Lab) :
    tagGrad (fun p : Lab => b.1 p.1) q = gradient (b.1 : ℂ → ℝ) q.1 := by
  let f : ℂ → ℝ := b.1
  have h : HasFDerivAt f (fderiv ℝ f q.1) (q.1 + 0) := by
    simpa using (b.2.differentiable (by simp) q.1).hasFDerivAt
  have ht : HasGradientAt (fun h : ℂ => f (q.1 + h)) (gradient f q.1) 0 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa [Function.comp_def, gradient] using
      h.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).const_add q.1)
  exact ht.gradient

/-- A smooth compactly supported laboratory tag test belongs to the actual marked raw core. -/
def tagTest (b : UnmarkedDense.Test) : LabD0 := by
  refine ⟨fun q => b.1 q.1, ?_, ?_, ?_, ?_⟩
  · simpa using tensor_mem_LabTensor b.2 b.1.hasCompactSupport TaggedForm.one_mem_Csector
  · exact ((b.1.continuous.memLp_of_hasCompactSupport b.1.hasCompactSupport).smul_measure
      ENNReal.ofReal_ne_top).comp_measurePreserving tag_measurePreserving
  · have hc : Continuous (gradient (b.1 : ℂ → ℝ)) :=
      (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp (b.2.continuous_fderiv (by simp))
    have hs : HasCompactSupport (gradient (b.1 : ℂ → ℝ)) :=
      (b.1.hasCompactSupport.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ ℂ).symm)
    have he : tagGrad (fun q : Lab => b.1 q.1) = gradient (b.1 : ℂ → ℝ) ∘ Prod.fst :=
      funext (tagTest_gradient b)
    rw [he]
    exact (((hc.memLp_of_hasCompactSupport hs).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
      tag_measurePreserving)
  · have he : otherGrad (fun q : Lab => b.1 q.1) = 0 := by ext q; simp [otherGrad]
    rw [he]
    exact MemLp.zero

private theorem pull_tagTest (b : UnmarkedDense.Test) :
    pull (value (tagTest b)) = (memLp_liftedTest b).toLp (liftedTest b) := by
  apply Lp.ext
  filter_upwards [pull_apply (value (tagTest b)),
    measurePreserving_mark.quasiMeasurePreserving.ae
      ((tagTest b).2.2.1.coeFn_toLp : value (tagTest b) =ᵐ[Γ] (tagTest b).val),
    (memLp_liftedTest b).coeFn_toLp] with a ha hb hc
  exact ha.trans (hb.trans hc.symm)

private theorem tagTest_core_energy (b : UnmarkedDense.Test) :
    labEnergy (tagTest b) (tagTest b) =
      (Real.pi⁻¹ / 2) * ∫ z : ℂ, ‖gradient (b.1 : ℂ → ℝ) z‖ ^ 2 := by
  rw [labEnergy_eq_integrals]
  have htag : (∫ q : Lab, ⟪tagGrad (tagTest b).val q, tagGrad (tagTest b).val q⟫ ∂Γ) =
      ∫ z : ℂ, ‖gradient (b.1 : ℂ → ℝ) z‖ ^ 2 ∂(ENNReal.ofReal Real.pi⁻¹ • volume) := by
    have hfun (q : Lab) : tagGrad (tagTest b).val q = gradient (b.1 : ℂ → ℝ) q.1 :=
      tagTest_gradient b q
    simp_rw [hfun, real_inner_self_eq_norm_sq]
    have hm : AEStronglyMeasurable (fun z : ℂ => ‖gradient (b.1 : ℂ → ℝ) z‖ ^ 2)
        (Measure.map Prod.fst Γ) := by
      exact (((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
        (b.2.continuous_fderiv (by simp))).norm.pow 2).aestronglyMeasurable
    rw [← integral_map measurable_fst.aemeasurable hm, tag_measurePreserving.map_eq]
  have hother (q : PointedLab) : otherGrad (tagTest b).val q = 0 := by
    change gradient (fun _ : ℂ => b.1 q.1.1) 0 = 0
    simp
  rw [htag]
  simp only [hother, inner_zero_left, integral_zero, add_zero, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le), smul_eq_mul]
  ring

/-- Retain the quadratic secant estimate in the reviewed C5 approximation, prior to its
conversion to the squared operator norm estimate. -/
theorem tagTest_secant_le (b : UnmarkedDense.Test) (hb : ∀ z, 0 ≤ b.1 z)
    {t : ℝ≥0} (ht : 0 < t) :
    secant t (value (tagTest b)) (value (tagTest b)) ≤ labEnergy (tagTest b) (tagTest b) := by
  obtain ⟨θ, hθ, hbuffer⟩ := exists_theta b (ε := 1) one_pos
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
  have hp (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hlt (n : ℕ) : ε n < 1 := by
    dsimp [ε]
    exact (div_lt_iff₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlim : Tendsto ε atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun n => (hp n).le) ?_
    intro n
    exact one_div_le_one_div_of_le (by positivity) (by dsimp; linarith)
  have hc (n : ℕ) := ChartEnergyC5.exists_smooth_cell_partition θ b (hp n) (hlt n) hb
    (fun z => (hθ z).1) (fun z x hx hz => hbuffer z x hx (hz.trans (hlt n).le))
  choose s C hC hsum using hc
  let f (n : ℕ) := maskedLift θ b (hp n) (hlt n)
  let T := OccurrenceSemigroup.operator
  let E (n : ℕ) := ∑ j ∈ s n, GinForm.ginForm.energy
    (UnmarkedForm.coreEmbed (C n j).F) (UnmarkedForm.coreEmbed (C n j).G)
  have hE (n : ℕ) : E n = (1 / 2 : ℝ) * ‖ChartEnergyC5.arrayLp θ b (hp n) (hlt n)‖^2 :=
    ChartEnergyC5.mixed_energy_eq_array (s n) (C n) θ b (hp n) (hlt n)
      (fun j _ => hC n j) (hsum n)
  have hEn : Tendsto E atTop (𝓝 (labEnergy (tagTest b) (tagTest b))) := by
    rw [tagTest_core_energy]
    exact (ChartEnergyC5.array_energy_tendsto θ b hp hlt hlim).congr fun n => (hE n).symm
  have hpair (n : ℕ) (r : ℝ≥0) :
      ⟪f n, T r (f n)⟫ = ∑ j ∈ s n, cellPair r (C n j).ψ (C n j).bi (C n j).b :=
    ChartEnergyC5.operator_pairing_cells (s n) (C n) θ b (hp n) (hlt n) hb
      (fun j _ => ⟨(hC n j).1, (hC n j).2.1⟩) (hsum n) r
  have hbound (n : ℕ) : ⟪f n, f n - T t (f n)⟫ ≤ (t : ℝ) * E n :=
    loss_le_of_right_secant T (f n) (E n)
      (fun d n => by simpa only [nsmul_eq_mul] using OccurrenceSemigroup.operator_subdivide d n)
      OccurrenceSemigroup.operator_symmetric OccurrenceSemigroup.operator_positive
      (secant_of_cell_partition (s n) (C n) T (f n) (hpair n)
        (by dsimp [T]; rw [OccurrenceSemigroup.operator_zero]; rfl)) t ht
  let u := value (tagTest b)
  have hf : Tendsto f atTop (𝓝 (pull u)) := by
    rw [show pull u = _ from pull_tagTest b]
    exact maskedLift_tendsto θ b hp hlt hlim
  have hTf := (T t).continuous.continuousAt.tendsto.comp hf
  have h := le_of_tendsto_of_tendsto' (hf.inner (𝕜 := ℝ) (hf.sub hTf))
    (hEn.const_mul (t : ℝ)) hbound
  change secant t u u ≤ _
  rw [secant, ← pull.inner_map_map, map_sub, pull_QL2, real_inner_comm]
  exact (inv_mul_le_iff₀ (show (0 : ℝ) < t from ht)).mpr h

/-- Nonnegative pure-tag tests embed in the marked row form with the raw core energy bound. -/
theorem tagTest_in_form (b : UnmarkedDense.Test) (hb : ∀ z, 0 ≤ b.1 z) :
    ∃ v : FormDomain, form.incl v = value (tagTest b) ∧
      form.energy v v ≤ labEnergy (tagTest b) (tagTest b) := by
  have hv : value (tagTest b) ∈ valueDomain := ⟨_, fun _ ht => tagTest_secant_le b hb ht⟩
  let v := FormDomain.ofMem (value (tagTest b)) hv
  refine ⟨v, rfl, ?_⟩
  apply le_of_tendsto (FormDomain.tendsto_energy v v)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with t ht
  exact tagTest_secant_le b hb ht

end TagTest

end

end Ginibre.Dyn.MarkedSemigroup
