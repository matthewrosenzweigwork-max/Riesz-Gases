import Ginibre.Dyn.TagLift
import Ginibre.Dyn.RelDense
import Ginibre.Dyn.UnmarkedClosableGin

/-! The relative vertical criterion from the unmarked criterion, by shrinking tag windows. -/

namespace Ginibre.Dyn.RelVertical

open Filter MeasureTheory ProbabilityTheory Set
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Static Ginibre.Core
open GinibrePalm GinibreLimit Ginibre.Dyn.TagLift Ginibre.Dyn.IBPCore
open scoped ENNReal Topology RealInnerProductSpace BigOperators

noncomputable section

def RelativeVertical : Prop :=
  ∀ t ∈ relativeSectorGraph, t.1 = 0 → t.2 = 0

def hole (ε : ℝ) : Set Conf := {η | η.toMeasure (Metric.ball 0 (3 * ε)) = 0}

theorem measurableSet_hole (ε : ℝ) : MeasurableSet (hole ε) :=
  (measurable_count Metric.isOpen_ball.measurableSet) (measurableSet_singleton 0)

variable {ε : ℝ}

theorem tagMass_pos (d : LiftCutoff ε) : 0 < tagMass d := by
  rw [tagMass, pos_iff_ne_zero]
  apply mul_ne_zero (ne_of_gt (ENNReal.ofReal_pos.2 (inv_pos.2 Real.pi_pos)))
  intro hz
  have hs : ∀ᵐ x ∂(volume : Measure ℂ), TagLift.sq (d.φ x) = 0 :=
    (lintegral_eq_zero_iff (f := fun z => TagLift.sq (d.φ z))
      (measurable_sq.comp d.smoothφ.continuous.measurable)).1 hz
  let O := {z : ℂ | d.φ z ≠ 0}
  have hO : IsOpen O := isOpen_ne_fun d.smoothφ.continuous continuous_const
  have hn : (0 : ℂ) ∈ O := by simp [O, d.φ_zero]
  have hnull : (volume : Measure ℂ) O = 0 := by
    apply ae_iff.1
    exact hs.mono fun _ hx => by simpa [TagLift.sq] using hx
  exact (ne_of_gt (hO.measure_pos (volume : Measure ℂ) ⟨0, hn⟩)) hnull

open private countWeight_addDirac from Ginibre.Dyn.TagLift

private theorem cutoff_on_hole (d : LiftCutoff ε) {x : ℂ} (hx : d.φ x ≠ 0) {η : Conf}
    (hη : η ∈ hole ε) :
    d.θ (countWeight d (GinInst.addDirac (shift x η) x)) = 1 := by
  have hx' : x ∈ Metric.ball 0 ε := d.supportφ (subset_tsupport _ hx)
  have hxnorm : ‖x‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hx'
  have hsub : (· + x) ⁻¹' Metric.ball (0 : ℂ) (2 * ε) ⊆ Metric.ball 0 (3 * ε) := by
    intro z hz
    have hzn : ‖z + x‖ < 2 * ε := by
      change z + x ∈ Metric.ball 0 (2 * ε) at hz
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖z‖ = ‖(z + x) - x‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖z + x‖ + ‖x‖ := norm_sub_le _ _
      _ < _ := by linarith
  have he : (shift x η).toMeasure (Metric.ball 0 (2 * ε)) = 0 := by
    rw [shift_apply _ _ Metric.isOpen_ball.measurableSet]
    exact measure_mono_null hsub hη
  have hcount : countWeight d (shift x η) = 0 := by
    change (∫ z, d.χ z ∂(shift x η).toMeasure) = 0
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (Eventually.of_forall fun z hz =>
      chi_zero_outside d (x := z) hz), Measure.restrict_eq_zero.2 he, integral_zero_measure]
  have hchi : d.χ x = 1 := by simp [LiftCutoff.χ, d.plateauϑ x (subset_tsupport _ hx)]
  rw [countWeight_addDirac, hcount, hchi, zero_add]
  exact d.plateauθ 1 (by norm_num)

/-- L8 on the actual (L^2) derivative coordinate of a zero-value triple. -/
theorem vertical_lift_sq_eq (d : LiftCutoff ε) (G : Lp ℂ 2 palmLaw) (H : Lp ℂ 2 GinInst.νs) :
    (∫⁻ p, TagLift.sq ((tagLiftCLM d (0, G, H)).2 p) ∂TagLift.μs) =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ x, ∫⁻ η,
        (TagLift.sq (d.φ x) * TagLift.sq (d.θ (countWeight d (GinInst.addDirac (shift x η) x)))) *
          relativeDensity G H η ∂palmLaw ∂(volume : Measure ℂ) := by
  have hG := (Lp.stronglyMeasurable G).measurable
  have hH := (Lp.stronglyMeasurable H).measurable
  have he := tagLiftCLM_field d (0, G, H) (u := fun _ => 0) (G := G) (H := H)
    measurable_const hG hH (Lp.coeFn_zero ℝ 2 palmLaw) EventuallyEq.rfl EventuallyEq.rfl
  have he' : ((tagLiftCLM d (0, G, H)).2 : Conf × ℂ → ℂ) =ᵐ[TagLift.μs]
      derivativeField d G H := he.mono fun p hp => by
    simpa [liftField, tagField, countField, tagSum] using hp
  exact (lintegral_congr_ae (he'.mono fun _ hx => congrArg TagLift.sq hx)).trans
    (derivativeField_sq_eq d hG hH)

/-- The real squared norm in L8 with the weighted count split at the reinserted tag. -/
theorem vertical_lift_norm_sq_eq (d : LiftCutoff ε) (G : Lp ℂ 2 palmLaw) (H : Lp ℂ 2 GinInst.νs) :
    ‖(tagLiftCLM d (0, G, H)).2‖ ^ 2 =
      (ENNReal.ofReal Real.pi⁻¹ * ∫⁻ x, ∫⁻ η,
        (TagLift.sq (d.φ x) * TagLift.sq (d.θ (1 + countWeight d (shift x η)))) *
          relativeDensity G H η ∂palmLaw ∂(volume : Measure ℂ)).toReal := by
  rw [norm_Lp_sq, vertical_lift_sq_eq]
  congr 2
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro η
  by_cases hx : d.φ x = 0
  · simp [hx]
  · have hχ : d.χ x = 1 := by simp [LiftCutoff.χ, d.plateauϑ x (subset_tsupport _ hx)]
    rw [countWeight_addDirac, hχ, add_comm (countWeight d (shift x η))]

/-- L9, prior to use of either vertical criterion. -/
theorem vertical_lift_sq_lower (d : LiftCutoff ε) (G : Lp ℂ 2 palmLaw) (H : Lp ℂ 2 GinInst.νs) :
    tagMass d * ((∫⁻ η in hole ε, TagLift.sq (G η) ∂palmLaw) +
      ∫⁻ p in Prod.fst ⁻¹' hole ε, TagLift.sq (H p) ∂GinInst.νs) ≤
        ∫⁻ p, TagLift.sq ((tagLiftCLM d (0, G, H)).2 p) ∂TagLift.μs := by
  have hG := (Lp.stronglyMeasurable G).measurable
  have hH := (Lp.stronglyMeasurable H).measurable
  have hme := measurableSet_hole ε
  have hrel := measurable_relativeDensity hG hH
  have he : (∫⁻ η in hole ε, relativeDensity G H η ∂palmLaw) =
      (∫⁻ η in hole ε, TagLift.sq (G η) ∂palmLaw) +
        ∫⁻ p in Prod.fst ⁻¹' hole ε, TagLift.sq (H p) ∂GinInst.νs := by
    have hh : GinInst.νs.restrict (Prod.fst ⁻¹' hole ε) =
        UnmarkedCore.particleMeasure (palmLaw.restrict (hole ε)) := by
      change (palmLaw ⊗ₘ confKernel).restrict (Prod.fst ⁻¹' hole ε) =
        palmLaw.restrict (hole ε) ⊗ₘ confKernel
      apply Measure.ext
      intro S hS
      rw [Measure.restrict_apply hS, Measure.compProd_apply (hS.inter (measurable_fst hme)),
        Measure.compProd_apply hS, ← lintegral_indicator hme]
      apply lintegral_congr
      intro η
      by_cases hη : η ∈ hole ε
      · rw [indicator_of_mem hη]
        congr 1
        ext x
        simp [hη]
      · rw [indicator_of_notMem hη]
        suffices ((fun z : ℂ => (η, z)) ⁻¹' (S ∩ Prod.fst ⁻¹' hole ε)) = ∅ by rw [this, measure_empty]
        ext x
        simp [hη]
    rw [hh, lintegral_sq_particleMeasure hH]
    exact lintegral_add_left (f := fun η => TagLift.sq (G η)) (measurable_sq.comp hG) _
  rw [vertical_lift_sq_eq, ← he, tagMass, mul_assoc,
    ← lintegral_mul_const _ (f := fun x => TagLift.sq (d.φ x)) (measurable_sq.comp d.smoothφ.continuous.measurable)]
  apply mul_le_mul_right
  apply lintegral_mono
  intro x
  change TagLift.sq (d.φ x) * (∫⁻ η in hole ε, relativeDensity G H η ∂palmLaw) ≤ _
  rw [← lintegral_const_mul _ hrel, ← lintegral_indicator hme]
  apply lintegral_mono
  intro η
  by_cases hx : d.φ x = 0
  · simp [hx]
  by_cases hη : η ∈ hole ε
  · simp [indicator_of_mem hη, cutoff_on_hole d hx hη, TagLift.sq]
  · simp [indicator_of_notMem hη]

private def εseq (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

private theorem εseq_pos (j : ℕ) : 0 < εseq j := by unfold εseq; positivity

theorem exists_hole_of_count_zero (η : Conf) (hη : η.toMeasure ({0} : Set ℂ) = 0) :
    ∃ j : ℕ, η.toMeasure (Metric.ball 0 (3 / ((j : ℝ) + 1))) = 0 := by
  obtain ⟨n, w, hw⟩ := exists_tuple_restrict η 0 3
  have hw0 (i : Fin n) : w i ≠ 0 := by
    intro hi
    have hz : Ginibre.Finite.conf w ({0} : Set ℂ) = 0 := by
      rw [← hw, Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null inter_subset_left hη
    rw [Ginibre.Finite.conf, Measure.finsetSum_apply] at hz
    have h1 := Finset.single_le_sum (f := fun j => Measure.dirac (w j) ({0} : Set ℂ))
      (fun _ _ => zero_le) (Finset.mem_univ i)
    rw [hz, hi, Measure.dirac_apply_of_mem (mem_singleton 0)] at h1
    exact one_ne_zero (nonpos_iff_eq_zero.1 h1)
  have ht : Tendsto (fun j : ℕ => 3 * εseq j) atTop (𝓝 0) := by
    simpa only [εseq, mul_zero] using
      (tendsto_const_nhds (x := (3 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : ∀ᶠ j : ℕ in atTop, ∀ i ∈ (Finset.univ : Finset (Fin n)), 3 * εseq j < ‖w i‖ := by
    rw [eventually_all_finset]
    exact fun i _ => ht.eventually_lt_const (norm_pos_iff.2 (hw0 i))
  obtain ⟨j, hj, hr⟩ := (hb.and (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 3))).exists
  have hs : Metric.ball (0 : ℂ) (3 * εseq j) ⊆ Metric.ball 0 3 :=
    Metric.ball_subset_ball hr.le
  have hzero : η.toMeasure (Metric.ball 0 (3 * εseq j)) = 0 := by
    rw [← Set.inter_eq_left.2 hs, ← Measure.restrict_apply Metric.isOpen_ball.measurableSet, hw,
      Ginibre.Finite.conf, Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet, indicator_of_notMem]
    exact fun hi' => ((hj i hi).trans (by simpa only [Metric.mem_ball, dist_zero_right] using hi')).false
  exact ⟨j, by simpa only [εseq, mul_one_div] using hzero⟩

private theorem ae_in_hole : ∀ᵐ η ∂palmLaw, ∃ j : ℕ, η ∈ hole (εseq j) :=
  PalmCorollary.ae_palmLaw_simpleNoOrigin.mono fun η hη => by
    obtain ⟨j, hj⟩ := exists_hole_of_count_zero η hη.2
    exact ⟨j, by simpa only [hole, mem_ofPred_eq, εseq, mul_one_div] using hj⟩

private theorem ae_marked_in_hole : ∀ᵐ p ∂GinInst.νs, ∃ j : ℕ, p.1 ∈ hole (εseq j) := by
  apply Measure.ae_compProd_of_ae_fst confKernel _ ae_in_hole
  rw [show {η : Conf | ∃ j : ℕ, η ∈ hole (εseq j)} = ⋃ j, hole (εseq j) by ext; simp]
  exact MeasurableSet.iUnion fun j => measurableSet_hole (εseq j)

theorem ginInf_relative_vertical_of_unmarked
    (hB2 : ∀ J : Lp ℂ 2 TagLift.μs,
      ((0 : Lp ℝ 2 TagLift.μ), J) ∈ (UnmarkedCore.coreGraph TagLift.μ).topologicalClosure → J = 0) :
    RelativeVertical := by
  rintro ⟨u, G, H⟩ ht hv
  change u = 0 at hv
  subst u
  have hloc (j : ℕ) :
      (∫⁻ η in hole (εseq j), TagLift.sq (G η) ∂palmLaw) = 0 ∧
      (∫⁻ p in Prod.fst ⁻¹' hole (εseq j), TagLift.sq (H p) ∂GinInst.νs) = 0 := by
    let d : LiftCutoff (εseq j) := Classical.choice (exists_liftCutoff _ (εseq_pos j))
    have hm := tagLift_closure d ht
    have hv : (tagLiftCLM d (0, G, H)).1 = 0 := by
      apply Lp.ext
      have he := tagLiftCLM_value d (0, G, H) (u := fun _ => 0) measurable_const (Lp.coeFn_zero ℝ 2 palmLaw)
      have he' : ((tagLiftCLM d (0, G, H)).1 : Conf → ℝ) =ᵐ[TagLift.μ] 0 :=
        he.mono fun _ hx => by simpa [liftValue, tagSum] using hx
      exact he'.trans (Lp.coeFn_zero ℝ 2 TagLift.μ).symm
    have hz : (tagLiftCLM d (0, G, H)).2 = 0 :=
      hB2 _ (show ((0 : Lp ℝ 2 TagLift.μ), (tagLiftCLM d (0,G,H)).2) ∈
        (UnmarkedCore.coreGraph TagLift.μ).topologicalClosure by
          have he : (0, (tagLiftCLM d (0,G,H)).2) = tagLiftCLM d (0,G,H) := Prod.ext hv.symm rfl
          exact he ▸ hm)
    have hl := vertical_lift_sq_lower d G H
    rw [show (∫⁻ p, TagLift.sq ((tagLiftCLM d (0,G,H)).2 p) ∂TagLift.μs) = 0 by
      rw [hz]
      exact lintegral_eq_zero_of_ae_eq_zero ((Lp.coeFn_zero ℂ 2 TagLift.μs).mono fun p hp => by
        change TagLift.sq ((0 : Lp ℂ 2 TagLift.μs) p) = 0
        rw [show (0 : Lp ℂ 2 TagLift.μs) p = 0 from hp, sq_zero])] at hl
    have he := (mul_eq_zero.1 (nonpos_iff_eq_zero.1 hl)).resolve_left (ne_of_gt (tagMass_pos d))
    exact add_eq_zero.1 he
  have hGlocal (j : ℕ) : ∀ᵐ η ∂palmLaw, η ∈ hole (εseq j) → G η = 0 := by
    apply (ae_restrict_iff' (measurableSet_hole _)).1
    exact ((lintegral_eq_zero_iff (f := fun η => TagLift.sq (G η))
      (measurable_sq.comp (Lp.stronglyMeasurable G).measurable)).1 (hloc j).1).mono
      fun _ hx => by simpa [TagLift.sq] using hx
  have hHlocal (j : ℕ) : ∀ᵐ p ∂GinInst.νs, p.1 ∈ hole (εseq j) → H p = 0 := by
    apply (ae_restrict_iff' (measurable_fst (measurableSet_hole _))).1
    exact ((lintegral_eq_zero_iff (f := fun p => TagLift.sq (H p))
      (measurable_sq.comp (Lp.stronglyMeasurable H).measurable)).1 (hloc j).2).mono
      fun _ hx => by simpa [TagLift.sq] using hx
  apply Prod.ext <;> apply Lp.ext
  · have hG : (G : Conf → ℂ) =ᵐ[palmLaw] 0 := by
      filter_upwards [ae_all_iff.2 hGlocal, ae_in_hole] with η h ⟨j, hj⟩
      exact h j hj
    exact hG.trans (Lp.coeFn_zero ℂ 2 palmLaw).symm
  · have hH : (H : Conf × ℂ → ℂ) =ᵐ[GinInst.νs] 0 := by
      filter_upwards [ae_all_iff.2 hHlocal, ae_marked_in_hole] with p h ⟨j, hj⟩
      exact h j hj
    exact hH.trans (Lp.coeFn_zero ℂ 2 GinInst.νs).symm

theorem ginInf_relative_vertical : RelativeVertical :=
  ginInf_relative_vertical_of_unmarked UnmarkedClosableGin.ginInf_unmarked_closable.2.2

theorem integral_transDir_eq_force_closedDomain_ginInf (e : ℂ)
    (w : relativeSectorGraph.toLinearPMap.domain) :
    (∫ η, inner ℝ e ((relativeSectorGraph.toLinearPMap w).1 η) ∂palmLaw) =
      2 * ∫ η, inner ℝ e (Force2.b η) * (w : Lp ℝ 2 palmLaw) η ∂palmLaw :=
  integral_transDir_eq_force_closedDomain e ginInf_relative_vertical w

/-! The clipped multiplied-test argument for the common derivative alone. -/

open scoped ContDiff
open private mul_mem_Csector L2_pair_eq_integral from Ginibre.Dyn.IBPCore

private abbrev sectorTrials := kinD.trials Csector

private abbrev boundedSectorGraph : Set R3 :=
  trialGraph palmLaw GinInst.νs (boundedPart sectorTrials)

private def sectorTruncation : Truncation palmLaw GinInst.νs sectorTrials (boundedPart sectorTrials) :=
  Truncation.ofClip' kinD tanhClip (fun _ hg => guard_kinD_Cdist (Csector_subset_Cdist hg))
    (fun _ hg => tanhClip_clip_mem_Csector hg) (fun _ hg => hg.1)
    kinD_shift_zero πD measurable_πD kinD_move_zero

private theorem relativeSectorGraph_eq_closure_bounded :
    (relativeSectorGraph : Set R3) = closure boundedSectorGraph := by
  have hn := relaxedGraph_eq_closure (ν := palmLaw) (νs := GinInst.νs)
    (graphSpanClosed_of_isLinearClass DS0.isLinearClass_kinD_Csector)
  rw [show (relativeSectorGraph : Set R3) =
    closure (coreGraph palmLaw GinInst.νs kinD Csector) from hn]
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    intro x hx
    obtain ⟨t, ht, h, rfl⟩ := exists_of_mem_trialGraph hx
    exact mem_closure_of_tendsto (sectorTruncation.tendsto t ht h)
      (Eventually.of_forall fun k =>
        toH3_mem_trialGraph (sectorTruncation.trunc_mem k t ht) (sectorTruncation.trunc_isL2 k t ht h))
  · apply closure_mono
    rintro _ ⟨t, ht, h⟩
    exact ⟨t, ht.1, h⟩

private theorem bounded_real_mul_memLp {f g : Conf → ℝ} {B : ℝ} (hf : Measurable f)
    (hb : ∀ η, |f η| ≤ B) (hg : MemLp g 2 palmLaw) : MemLp (fun η => f η * g η) 2 palmLaw := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb (ofTuple (fun i : Fin 0 => i.elim0)))
  apply (hg.const_mul B).of_le (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  exact Eventually.of_forall fun η => by
    change ‖f η * g η‖ ≤ ‖B * g η‖
    rw [norm_mul, norm_mul, Real.norm_eq_abs (f η), Real.norm_eq_abs B, abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (hb η) (norm_nonneg _)

private theorem kinD_D_mul {f g : Conf → ℝ} (hf : f ∈ Csector) (hg : g ∈ Csector) :
    kinD.D (f * g) = fun η => g η • kinD.D f η + f η • kinD.D g η := by
  funext η
  unfold Kinematics.D gradient
  have hd := fderiv_mul ((guard_kinD_Cdist (Csector_subset_Cdist hf)).1 η)
    ((guard_kinD_Cdist (Csector_subset_Cdist hg)).1 η)
  change (InnerProductSpace.toDual ℝ ℂ).symm
    (fderiv ℝ ((fun a => f (kinD.shift a η)) * (fun a => g (kinD.shift a η))) 0) = _
  simp only [hd, map_add, map_smul, kinD_shift_zero, add_comm]

private theorem weighted_translation_pair {f : Conf → ℝ} (e : ℂ)
    (hf : MemLp (fun η => f η • e) 2 palmLaw) (D : Lp ℂ 2 palmLaw) :
    inner ℝ (hf.toLp _) D = ∫ η, f η * inner ℝ e (D η) ∂palmLaw := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hf] with η hη
  rw [hη, real_inner_smul_left]

private theorem weighted_relative_IBP (e : ℂ) {f : Conf → ℝ} {B : ℝ}
    (hf : f ∈ Csector) (hfB : ∀ η, |f η| ≤ B) (hfD : MemLp (kinD.D f) 2 palmLaw)
    {t : R3} (ht : t ∈ relativeSectorGraph) :
    (∫ η, f η * inner ℝ e (t.2.1 η) ∂palmLaw) =
      ∫ η, (2 * (f η * Force2.bDir e η) - inner ℝ e (kinD.D f η)) * t.1 η ∂palmLaw := by
  have hnonneg : 0 ≤ B := (abs_nonneg _).trans (hfB (ofTuple (fun i : Fin 0 => i.elim0)))
  have hmA : MemLp (fun η => f η • e) 2 palmLaw :=
    (memLp_const (B * ‖e‖)).of_le (hf.1.aestronglyMeasurable.smul stronglyMeasurable_const.aestronglyMeasurable)
      (Eventually.of_forall fun η => by
        rw [norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hnonneg (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hfB η) (norm_nonneg _))
  let q (η : Conf) : ℝ := 2 * (f η * Force2.bDir e η) - inner ℝ e (kinD.D f η)
  have hq : MemLp q 2 palmLaw :=
    ((bounded_real_mul_memLp hf.1 hfB (Force2.bDir_memLp e)).const_mul 2).sub (hfD.const_inner e)
  let a := hmA.toLp _
  let b := hq.toLp q
  let K : Set R3 := {y | inner ℝ a y.2.1 = inner ℝ b y.1}
  have hK : IsClosed K :=
    isClosed_eq (continuous_const.inner continuous_snd.fst) (continuous_const.inner continuous_fst)
  have hp (y : R3) : inner ℝ b y.1 = ∫ η, q η * y.1 η ∂palmLaw := by
    rw [L2_pair_eq_integral]
    exact integral_congr_ae ((MemLp.coeFn_toLp hq).mono fun η hy => congrArg (· * y.1 η) hy)
  rw [← weighted_translation_pair e hmA t.2.1, ← hp]
  change t ∈ K
  have hmem : t ∈ closure boundedSectorGraph := by
    rw [← relativeSectorGraph_eq_closure_bounded]
    exact ht
  apply closure_minimal _ hK hmem
  rintro y ⟨_, ⟨⟨g, hg, rfl⟩, C, hgC⟩, hv, hD, _⟩
  change inner ℝ a y.2.1 = inner ℝ b y.1
  rw [weighted_translation_pair, hp]
  change (y.1 : Conf → ℝ) =ᵐ[palmLaw] g at hv
  change (y.2.1 : Conf → ℂ) =ᵐ[palmLaw] kinD.D g at hD
  rw [integral_congr_ae (hD.mono fun η hy => congrArg (fun v => f η * inner ℝ e v) hy),
    integral_congr_ae (hv.mono fun η hy => congrArg (q η * ·) hy)]
  have hgL := (Lp.memLp y.1).ae_eq hv
  have hgDL := (Lp.memLp y.2.1).ae_eq hD
  have hI := bounded_real_mul_memLp hf.1 hfB (hgDL.const_inner e)
  have hJ := bounded_real_mul_memLp hg.1 hgC (hfD.const_inner e)
  have hF : Integrable (fun η => Force2.bDir e η * (f η * g η)) palmLaw :=
    (Force2.bDir_memLp e).integrable_mul (bounded_real_mul_memLp hf.1 hfB hgL)
  have hgd : MemLp (kinD.D (f * g)) 2 palmLaw := by
    rw [kinD_D_mul hf hg]
    have term (a : Conf → ℝ) (L : ℝ) (ha : Measurable a) (hb : ∀ η, |a η| ≤ L)
        {v : Conf → ℂ} (hv : MemLp v 2 palmLaw) : MemLp (fun η => a η • v η) 2 palmLaw := by
      apply (hv.const_smul L).of_le (ha.aestronglyMeasurable.smul hv.aestronglyMeasurable)
      exact Eventually.of_forall fun η => by
        change ‖a η • v η‖ ≤ ‖L • v η‖
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hb η).trans (le_abs_self L)) (norm_nonneg _)
    exact (term g C hg.1 hgC hfD).add (term f B hf.1 hfB hgDL)
  have hi := integral_transDir_eq_force_kinD e (mul_mem_Csector hf hg)
    (bounded_real_mul_memLp hf.1 hfB hgL) hgd
  rw [kinD_D_mul hf hg] at hi
  simp only [inner_add_right, real_inner_smul_right] at hi
  rw [integral_add (hJ.integrable (by norm_num)) (hI.integrable (by norm_num))] at hi
  have hqo : ∀ η, q η * g η = 2 * (Force2.bDir e η * (f η * g η)) -
      g η * inner ℝ e (kinD.D f η) := by intro η; dsimp [q]; ring
  simp_rw [hqo]
  have hF2 : Integrable (fun η => 2 * (Force2.bDir e η * (f η * g η))) palmLaw := hF.const_mul 2
  rw [integral_sub hF2 (hJ.integrable (by norm_num)), integral_const_mul]
  change _ + _ = 2 * (∫ η, Force2.bDir e η * (f η * g η) ∂palmLaw) at hi
  linarith

/-- Independent check of the common-translation coordinate using core IBP and clipped tests. -/
theorem ginInf_relative_common_zero_of_coreIBP {t : R3} (ht : t ∈ relativeSectorGraph)
    (hv : t.1 = 0) : t.2.1 = 0 := by
  have hdir (e : ℂ) : ∀ᵐ η ∂palmLaw, inner ℝ e (t.2.1 η) = 0 := by
    have hD := (Lp.memLp t.2.1).const_inner (𝕜 := ℝ) e
    let D := hD.toLp _
    let K : Set R3 := {y | inner ℝ y.1 D = 0}
    have hK : IsClosed K := isClosed_eq (continuous_fst.inner continuous_const) continuous_const
    have hsub : boundedSectorGraph ⊆ K := by
      rintro y ⟨_, ⟨⟨g, hg, rfl⟩, B, hB⟩, hval, hder, _⟩
      change inner ℝ y.1 D = 0
      rw [L2_pair_eq_integral]
      have he : (∫ η, y.1 η * D η ∂palmLaw) =
          ∫ η, g η * inner ℝ e (t.2.1 η) ∂palmLaw :=
        integral_congr_ae (hval.mul (MemLp.coeFn_toLp hD))
      rw [he, weighted_relative_IBP e hg hB ((Lp.memLp y.2.1).ae_eq hder) ht, hv]
      let q : Conf → ℝ := fun η => 2 * (g η * Force2.bDir e η) - inner ℝ e (kinD.D g η)
      have hnull : (fun η => q η * (0 : Lp ℝ 2 palmLaw) η) =ᵐ[palmLaw] 0 := by
        filter_upwards [Lp.coeFn_zero ℝ 2 palmLaw] with η hη
        change q η * (0 : Lp ℝ 2 palmLaw) η = 0
        rw [show (0 : Lp ℝ 2 palmLaw) η = 0 from hη, mul_zero]
      exact (integral_congr_ae hnull).trans (integral_zero _ _)
    have hdense := RelDense.relative_core_dense
    let L : Set (Lp ℝ 2 palmLaw) := {y | inner ℝ y D = 0}
    have hL : IsClosed L := isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hproj : Prod.fst '' (coreGraph palmLaw GinInst.νs kinD Csector : Set R3) ⊆ L := by
      rintro _ ⟨y, hy, rfl⟩
      change y ∈ K
      apply closure_minimal hsub hK
      rw [← relativeSectorGraph_eq_closure_bounded]
      exact subset_closure (Submodule.subset_span hy)
    have hmem := closure_minimal hproj hL (hdense D)
    have hz : D = 0 := inner_self_eq_zero.mp hmem
    have he : (D : Conf → ℝ) =ᵐ[palmLaw] 0 := by
      rw [hz]
      exact Lp.coeFn_zero ℝ 2 palmLaw
    exact (MemLp.coeFn_toLp hD).symm.trans he
  have he : (t.2.1 : Conf → ℂ) =ᵐ[palmLaw] 0 := by
    filter_upwards [hdir 1, hdir Complex.I] with η hr hi
    apply Complex.ext
    · simpa [Complex.inner, Complex.mul_re] using hr
    · simpa [Complex.inner, Complex.mul_re] using hi
  exact Lp.ext (he.trans (Lp.coeFn_zero ℂ 2 palmLaw).symm)

end

end Ginibre.Dyn.RelVertical
