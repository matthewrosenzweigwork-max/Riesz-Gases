import Ginibre.Dyn.OccurrenceSemigroup
import Ginibre.Dyn.MarkedCounted
import Ginibre.Dyn.CoupledCoordinates
import Ginibre.Dyn.VarA4

/-! Occupation estimates for the pinned labels of the equilibrium unmarked law. -/

noncomputable section
namespace Ginibre.Dyn.LabelOccupation

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ComplexConjugate
open Ginibre.ConfSpace Ginibre.Dirichlet
open DiffusionUniqueness (Path past ev)
open FiltrationTransportGeneric (completeAt history_eval)
open GinibrePalm (palmLaw)
open UnmarkedCore (mu)
open GinConfKernel (P)
open CoupledCoordinates (I tagMeasure)
open MarkedLaw (atomLab)
open TaggedCore (Lab Γ)

/-! ## Pinned labels and completed past -/

abbrev ConfigPath := Path Conf
def equilibrium : Measure ConfigPath := mu.bind P

instance equilibrium_probability : IsProbabilityMeasure equilibrium := by
  unfold equilibrium
  infer_instance

def labelX (i : ℕ) (t : ℝ≥0) (w : ConfigPath) : ℂ :=
  PathLift.extend PathLift.lpath w t i

def labelY (i : ℕ) (t : ℝ≥0) (w : ConfigPath) : Conf :=
  (I (atomLab (w t) (labelX i t w))).2

def TimeL2 {Ω : Type*} (Y : ℝ≥0 → Ω → Conf) (w : Ω) : Prop :=
  ∀ T : ℝ≥0, IntegrableOn (fun r : ℝ => ‖Force2.b (Y r.toNNReal w)‖ ^ 2)
    (Icc 0 (T : ℝ)) volume

theorem measurable_labelX (i : ℕ) :
    Measurable (fun p : ℝ≥0 × ConfigPath => labelX i p.1 p.2) := by
  have h : Measurable (fun p : ℝ≥0 × PathLift.Labels => p.2 p.1) :=
    (continuous_snd.eval continuous_fst).measurable
  exact (measurable_pi_apply i).comp (h.comp
    (measurable_fst.prodMk ((PathLift.measurable_extend PathLift.measurable_lpath).comp measurable_snd)))

theorem measurable_labelY (i : ℕ) :
    Measurable (fun p : ℝ≥0 × ConfigPath => labelY i p.1 p.2) :=
  measurable_snd.comp (CoupledCoordinates.measurable_I.comp
    (MarkedLaw.measurable_atomLab.comp
      ((continuous_snd.eval continuous_fst).measurable.prodMk (measurable_labelX i))))

theorem continuous_labelX (i : ℕ) (w : ConfigPath) : Continuous (fun t => labelX i t w) :=
  (continuous_apply i).comp (PathLift.extend PathLift.lpath w).continuous

theorem tagMap_labelX (w : PathLift.W) (i : ℕ) (t : ℝ≥0) :
    (MarkedLaw.tagMap (MarkedCounted.labelMark i (w.val 0)) w.val t).1 =
      labelX i t w.val := by
  rw [labelX, PathLift.extend_coe]
  exact MarkedLaw.tagMap_eq_lpath_coordinate w
    (MarkedCounted.kappa_labelMark (w.property.1 0) i).symm i rfl t

private def held (t : ℝ≥0) (w : ConfigPath) : ConfigPath :=
  ⟨fun s => w (min s t), w.continuous.comp (continuous_id.min continuous_const)⟩

private theorem measurable_held (t : ℝ≥0) :
    Measurable[past t, _] (held t) := by
  exact (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _
    ConfigPath (past t) (held t)).mpr fun s => history_eval ev (min_le_right s t)

private def causalLab (i : ℕ) (t : ℝ≥0) (w : ConfigPath) : Lab :=
  MarkedLaw.causalEval (MarkedCounted.labelMark i (w 0)) t w

private theorem measurable_causalLab (i : ℕ) (t : ℝ≥0) :
    Measurable[past t, _] (causalLab i t) := by
  have h0 : Measurable[past t, _] (ev (X := Conf) 0) := history_eval ev zero_le
  have hm := MarkedLaw.measurable_atomLab.comp (h0.prodMk
    ((Labeling.measurable_labelAt i).comp h0))
  have he : Measurable (fun p : Lab × ConfigPath =>
      (AtomBranches.endpoint (p.2, 0, t, p.1.1)).elim id (fun _ => 0)) :=
    (measurable_id.sumElim measurable_const).comp
      (AtomBranches.measurable_endpoint.comp
        (measurable_snd.prodMk (measurable_const.prodMk
          (measurable_const.prodMk measurable_fst.fst))))
  exact MarkedLaw.measurable_atomLab.comp ((history_eval ev le_rfl).prodMk
    (he.comp (hm.prodMk (measurable_held t))))

private theorem causalLab_eq (w : PathLift.W) (i : ℕ) (t : ℝ≥0) :
    causalLab i t w.val = atomLab (w.val t) (labelX i t w.val) := by
  have hvalid : MarkedLaw.Valid (MarkedCounted.labelMark i (w.val 0)) w.val :=
    ⟨(MarkedCounted.kappa_labelMark (w.property.1 0) i).symm, w.property.1, fun n => by
      change AtomBranches.«continue?» w.val 0 n (Labeling.labelAt i (w.val 0)) ≠ none
      rw [PathLift.lpath_carried w i n]
      simp⟩
  rw [causalLab, MarkedLaw.causalEval_eq hvalid]
  have hx := tagMap_labelX w i t
  have hζ := ((MarkedLaw.taggedPath_of_valid hvalid).2 t).2.1
  exact Prod.ext hx (by rw [hζ, hx]; rfl)

theorem label_past_of_ae_WNE (m : Measure ConfigPath)
    (hm : ∀ᵐ w ∂m, w ∈ AtomBranches.WNE) (i : ℕ) (t : ℝ≥0) :
    Measurable[completeAt m (past t), _] (labelX i t) ∧
      Measurable[completeAt m (past t), _] (labelY i t) := by
  have he : (fun w => atomLab (w t) (labelX i t w)) =ᵐ[m] causalLab i t := by
    filter_upwards [hm] with w hw using (causalLab_eq ⟨w, hw⟩ i t).symm
  exact ⟨(measurable_causalLab i t).fst.eventuallyMeasurable_of_eventuallyEq
      (he.fun_comp Prod.fst),
    (measurable_snd.comp (CoupledCoordinates.measurable_I.comp
      (measurable_causalLab i t))).eventuallyMeasurable_of_eventuallyEq
        (he.fun_comp (fun q => (I q).2))⟩

theorem label_past_equilibrium (i : ℕ) (t : ℝ≥0) :
    Measurable[completeAt equilibrium (past t), _] (labelX i t) ∧
      Measurable[completeAt equilibrium (past t), _] (labelY i t) :=
  label_past_of_ae_WNE equilibrium NonCollision.ae_WNE i t

theorem ae_label_past_rows : ∀ᵐ ξ ∂mu, ∀ (i : ℕ) (t : ℝ≥0),
    Measurable[completeAt (P ξ) (past t), _] (labelX i t) ∧
      Measurable[completeAt (P ξ) (past t), _] (labelY i t) := by
  filter_upwards [Measure.ae_ae_of_ae_bind P.aemeasurable NonCollision.ae_WNE] with ξ hξ
  exact label_past_of_ae_WNE (P ξ) hξ

/-! ## Spatial and time occupation -/

theorem equilibrium_eval (s : ℝ≥0) :
    equilibrium.map (fun w : ConfigPath => w s) = mu := by
  have h0 : equilibrium.map (fun w : ConfigPath => w 0) = mu := by
    ext B hB
    rw [equilibrium, Measure.map_apply (ContinuousMap.measurable_eval 0) hB,
      Measure.bind_apply ((ContinuousMap.measurable_eval 0) hB) P.aemeasurable,
      ← lintegral_indicator_one hB]
    apply lintegral_congr
    intro ξ
    have hh : (P ξ).map (fun w : ConfigPath => w 0) = (P ξ).map (fun _ => ξ) :=
      Measure.map_congr (GinConfKernel.P_normal ξ)
    rw [Measure.map_const, measure_univ, one_smul] at hh
    rw [← Measure.map_apply (ContinuousMap.measurable_eval 0) hB]
    exact (congrArg (fun ν : Measure Conf => ν B) hh).trans (Measure.dirac_apply' _ hB)
  have h := congrArg (Measure.map (fun w : ConfigPath => w 0))
    (OccurrenceSemigroup.stationary_shift s)
  rw [Measure.map_map (ContinuousMap.measurable_eval 0)
    (ContinuousMap.measurable_iff_eval.mpr fun q => ContinuousMap.measurable_eval (s+q))] at h
  simpa [equilibrium, DiffusionUniqueness.shift, Function.comp_def] using h.trans h0

def localSum (B : Set ℂ) (g : Conf → ℝ≥0∞) (ξ : Conf) : ℝ≥0∞ :=
  ∫⁻ x in B, g ((I (atomLab ξ x)).2) ∂ξ.toMeasure

private theorem measurable_remainder :
    Measurable (fun p : Conf × ℂ => (I (atomLab p.1 p.2)).2) :=
  measurable_snd.comp (CoupledCoordinates.measurable_I.comp MarkedLaw.measurable_atomLab)

theorem measurable_localSum {B : Set ℂ} (hB : MeasurableSet B)
    {g : Conf → ℝ≥0∞} (hg : Measurable g) : Measurable (localSum B g) := by
  have h := (hg.comp measurable_remainder).indicator (measurable_snd hB)
  have he (ξ : Conf) : localSum B g ξ =
      ∫⁻ x, (Prod.snd ⁻¹' B : Set (Conf × ℂ)).indicator
        (g ∘ fun p => (I (atomLab p.1 p.2)).2) (ξ, x) ∂Campbell.confKernel ξ := by
    rw [localSum, ← lintegral_indicator hB]
    rfl
  simpa only [funext he] using h.lintegral_kernel_prod_right' (κ := Campbell.confKernel)

private theorem lintegral_gamma {F : Lab → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂Γ = ∫⁻ ξ, ∫⁻ x, F (atomLab ξ x) ∂ξ.toMeasure ∂mu := by
  rw [← TaggedCore.gamma_mu, TaggedCore.gamma,
    lintegral_map hF (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)]
  exact GinibrePalm.lintegral_Gamma_one _ (hF.comp
    (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd))

theorem lintegral_localSum {B : Set ℂ} (hB : MeasurableSet B)
    {g : Conf → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ξ, localSum B g ξ ∂mu = tagMeasure B * ∫⁻ η, g η ∂palmLaw := by
  let H : Lab → ℝ≥0∞ := fun p => B.indicator (fun _ => 1) p.1 * g p.2
  have hi : Measurable (B.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hB
  have hH : Measurable H := (hi.comp measurable_fst).mul (hg.comp measurable_snd)
  have h := lintegral_gamma (hH.comp CoupledCoordinates.measurable_I)
  change (∫⁻ q : Lab, H (I q) ∂Γ) = _ at h
  rw [← lintegral_map hH CoupledCoordinates.measurable_I,
    CoupledCoordinates.map_recentre_gamma] at h
  have h' : (∫⁻ p, H p ∂CoupledCoordinates.M) =
      tagMeasure B * ∫⁻ η, g η ∂palmLaw := by
    rw [CoupledCoordinates.M, lintegral_prod_mul hi.aemeasurable hg.aemeasurable]
    have hInd : B.indicator (fun _ : ℂ => (1 : ℝ≥0∞)) = B.indicator 1 := rfl
    rw [hInd, lintegral_indicator_one hB]
  rw [h'] at h
  rw [h]
  unfold localSum
  apply lintegral_congr
  intro ξ
  rw [← lintegral_indicator hB]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ B <;> simp [H, CoupledCoordinates.I, GinibrePalm.recentre,
    atomLab, hx]

def occupation (B : Set ℂ) (g : Conf → ℝ≥0∞) (T : ℝ≥0) (w : ConfigPath) : ℝ≥0∞ :=
  ∫⁻ r : ℝ in Icc 0 (T : ℝ), localSum B g (w r.toNNReal)

theorem measurable_occupation {B : Set ℂ} (hB : MeasurableSet B)
    {g : Conf → ℝ≥0∞} (hg : Measurable g) (T : ℝ≥0) :
    Measurable (occupation B g T) := by
  exact Measurable.lintegral_prod_right' (ν := volume.restrict (Icc 0 (T : ℝ)))
    ((measurable_localSum hB hg).comp
      (continuous_fst.eval (continuous_real_toNNReal.comp continuous_snd)).measurable)

theorem lintegral_occupation {B : Set ℂ} (hB : MeasurableSet B)
    {g : Conf → ℝ≥0∞} (hg : Measurable g) (T : ℝ≥0) :
    ∫⁻ w, occupation B g T w ∂equilibrium =
      ENNReal.ofReal (T : ℝ) * (tagMeasure B * ∫⁻ η, g η ∂palmLaw) := by
  have hm : Measurable (fun p : ConfigPath × ℝ => localSum B g (p.1 p.2.toNNReal)) :=
    (measurable_localSum hB hg).comp
      (continuous_fst.eval (continuous_real_toNNReal.comp continuous_snd)).measurable
  simp only [occupation]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have he (r : ℝ) : ∫⁻ w : ConfigPath, localSum B g (w r.toNNReal) ∂equilibrium =
      tagMeasure B * ∫⁻ η, g η ∂palmLaw := by
    rw [← lintegral_map (measurable_localSum hB hg) (ContinuousMap.measurable_eval r.toNNReal),
      equilibrium_eval, lintegral_localSum hB hg]
  simp_rw [he]
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, mul_comm]

private theorem label_le_localSum (w : PathLift.W) (i : ℕ) (t : ℝ≥0)
    {B : Set ℂ} (hB : MeasurableSet B) {g : Conf → ℝ≥0∞} (hg : Measurable g)
    (hx : labelX i t w.val ∈ B) :
    g (labelY i t w.val) ≤ localSum B g (w.val t) := by
  let G := B.indicator (fun x => g ((I (atomLab (w.val t) x)).2))
  have hG : Measurable G := (hg.comp (measurable_remainder.comp
    (measurable_const.prodMk measurable_id))).indicator hB
  have hle : Measure.dirac (labelX i t w.val) ≤ (w.val t).toMeasure := by
    rw [labelX, PathLift.extend_coe, ← PathLift.lpath_unlabel]
    exact Measure.le_sum (fun j : ℕ => Measure.dirac (PathLift.lpath w t j)) i
  have h := lintegral_mono' hle (le_refl G)
  rw [lintegral_dirac' _ hG, lintegral_indicator hB] at h
  simpa [G, labelY, hx, localSum] using h

private theorem time_le_occupation (w : PathLift.W) (i : ℕ)
    {T : ℝ≥0} {B : Set ℂ} (hB : MeasurableSet B) {g : Conf → ℝ≥0∞}
    (hg : Measurable g)
    (hx : ∀ᵐ r : ℝ ∂volume.restrict (Icc 0 (T : ℝ)),
      labelX i r.toNNReal w.val ∈ B) :
    (∫⁻ r : ℝ in Icc 0 (T : ℝ), g (labelY i r.toNNReal w.val)) ≤ occupation B g T w.val := by
  apply lintegral_mono_ae
  exact hx.mono fun r hr => label_le_localSum w i r.toNNReal hB hg hr

private theorem label_fits_disk (i : ℕ) (w : ConfigPath) (T : ℝ≥0) :
    ∃ n : ℕ, ∀ r : ℝ, r ∈ Icc 0 (T : ℝ) →
      labelX i r.toNNReal w ∈ Metric.closedBall (0 : ℂ) n := by
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).image
    ((continuous_labelX i w).comp continuous_real_toNNReal)
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  exact ⟨n, fun r hr => Metric.closedBall_subset_closedBall hn (hR ⟨r, hr, rfl⟩)⟩

private theorem occupation_lt_top {B : Set ℂ} (hB : MeasurableSet B)
    (hfinite : tagMeasure B < ⊤) {g : Conf → ℝ≥0∞} (hg : Measurable g)
    (hgfin : (∫⁻ η, g η ∂palmLaw) < ⊤) (T : ℝ≥0) :
    ∀ᵐ w ∂equilibrium, occupation B g T w < ⊤ :=
  ae_lt_top (measurable_occupation hB hg T) (by
    rw [lintegral_occupation hB hg]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hfinite hgfin)).ne)

private theorem tagMeasure_disk_lt_top (n : ℕ) :
    tagMeasure (Metric.closedBall (0 : ℂ) n) < ⊤ := by
  rw [CoupledCoordinates.tagMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall _ _).measure_lt_top

theorem ae_allLabel_timeLIntegral_lt_top {g : Conf → ℝ≥0∞} (hg : Measurable g)
    (hgfin : (∫⁻ η, g η ∂palmLaw) < ⊤) :
    ∀ᵐ w ∂equilibrium, ∀ (i : ℕ) (T : ℝ≥0),
      (∫⁻ r : ℝ in Icc 0 (T : ℝ), g (labelY i r.toNNReal w)) < ⊤ := by
  have hcount : ∀ᵐ w ∂equilibrium, ∀ n m : ℕ,
      occupation (Metric.closedBall (0 : ℂ) n) g m w < ⊤ := by
    simp only [ae_all_iff]
    exact fun n m => occupation_lt_top Metric.isClosed_closedBall.measurableSet
      (tagMeasure_disk_lt_top n) hg hgfin m
  filter_upwards [NonCollision.ae_WNE, hcount] with w hw hcount i T
  obtain ⟨m, hm⟩ := exists_nat_ge (T : ℝ)
  obtain ⟨n, hn⟩ := label_fits_disk i w (m : ℝ≥0)
  have hh := time_le_occupation ⟨w, hw⟩ i Metric.isClosed_closedBall.measurableSet hg
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hn))
  exact ((lintegral_mono_set (Icc_subset_Icc_right hm)).trans hh).trans_lt (hcount n m)

theorem measurable_b : Measurable Force2.b :=
  (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable Force2.S).measurable).neg

private theorem measurable_time_labelY (i : ℕ) (w : ConfigPath) :
    Measurable (fun r : ℝ => labelY i r.toNNReal w) := by
  have h : Measurable (fun r : ℝ => (r.toNNReal, w)) :=
    measurable_real_toNNReal.prodMk measurable_const
  simpa only [Function.comp_def] using (measurable_labelY i).comp h

theorem ae_allLabel_memLp_time {f : Conf → ℂ} (hf : Measurable f)
    (hfp : MemLp f 2 palmLaw) :
    ∀ᵐ w ∂equilibrium, ∀ (i : ℕ) (T : ℝ≥0),
      MemLp (fun r : ℝ => f (labelY i r.toNNReal w)) 2
        (volume.restrict (Icc 0 (T : ℝ))) := by
  let g : Conf → ℝ≥0∞ := fun η => ENNReal.ofReal (‖f η‖ ^ 2)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (hf.norm.pow_const 2)
  have hfi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hfp
  have hfin : (∫⁻ η, g η ∂palmLaw) < ⊤ := by
    rw [show (∫⁻ η, g η ∂palmLaw) = ENNReal.ofReal (∫ η, ‖f η‖ ^ 2 ∂palmLaw)
      from (ofReal_integral_eq_lintegral_ofReal hfi
        (Eventually.of_forall fun η => sq_nonneg ‖f η‖)).symm]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_allLabel_timeLIntegral_lt_top hg hfin] with w hw i T
  have hm := hf.comp (measurable_time_labelY i w)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
  refine ⟨(hm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun r : ℝ =>
    sq_nonneg ‖f (labelY i r.toNNReal w)‖)).mpr (hw i T)

theorem ae_allLabel_TimeL2 : ∀ᵐ w ∂equilibrium, ∀ i, TimeL2 (labelY i) w := by
  filter_upwards [ae_allLabel_memLp_time measurable_b Force2.b_memLp] with w hw i T
  exact (memLp_two_iff_integrable_sq_norm (hw i T).aestronglyMeasurable).mp (hw i T)

theorem ae_sameVersion {f g : Conf → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfg : f =ᵐ[palmLaw] g) :
    ∀ᵐ w ∂equilibrium, ∀ (i : ℕ) (T : ℝ≥0),
      (fun r : ℝ => f (labelY i r.toNNReal w)) =ᵐ[volume.restrict (Icc 0 (T : ℝ))]
        (fun r : ℝ => g (labelY i r.toNNReal w)) := by
  let d : Conf → ℝ≥0∞ := {η | f η ≠ g η}.indicator fun _ => 1
  have hd : Measurable d := measurable_const.indicator (measurableSet_eq_fun hf hg).compl
  have hz : (∫⁻ η, d η ∂palmLaw) = 0 := by
    apply (lintegral_eq_zero_iff hd).mpr
    filter_upwards [hfg] with η hη
    simp [d, hη]
  have hcount : ∀ᵐ w ∂equilibrium, ∀ n m : ℕ,
      occupation (Metric.closedBall (0 : ℂ) n) d m w = 0 := by
    simp only [ae_all_iff]
    intro n m
    have hB := (Metric.isClosed_closedBall (x := (0 : ℂ)) (ε := (n : ℝ))).measurableSet
    apply (lintegral_eq_zero_iff (measurable_occupation hB hd m)).mp
    rw [lintegral_occupation hB hd, hz, mul_zero, mul_zero]
  filter_upwards [NonCollision.ae_WNE, hcount] with w hw hcount i T
  obtain ⟨m, hm⟩ := exists_nat_ge (T : ℝ)
  obtain ⟨n, hn⟩ := label_fits_disk i w (m : ℝ≥0)
  have hh := time_le_occupation ⟨w, hw⟩ i Metric.isClosed_closedBall.measurableSet hd
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hn))
  have hle := (lintegral_mono_set (Icc_subset_Icc_right hm)).trans hh
  rw [hcount n m] at hle
  have ht := (lintegral_eq_zero_iff (hd.comp (measurable_time_labelY i w))).mp
    (nonpos_iff_eq_zero.mp hle)
  filter_upwards [ht] with r hr
  by_contra hn
  have : (1 : ℝ≥0∞) = 0 := by
    change d (labelY i r.toNNReal w) = 0 at hr
    have hm : labelY i r.toNNReal w ∈ {η | f η ≠ g η} := hn
    simpa only [d, Set.indicator_of_mem hm] using hr
  exact one_ne_zero this

/-! ## Stopped cutoff estimate -/

/-- The literal reciprocal cutoff about the tag, conjugated and negated as for the Palm force. -/
abbrev cutoff := VarA4.bCutoff

theorem measurable_cutoff (R : ℝ) : Measurable (cutoff R) :=
  (Complex.continuous_conj.measurable.comp (Force.measurable_poleCutoff R)).neg

def errorEnergy (R : ℝ) (η : Conf) : ℝ≥0∞ :=
  ‖cutoff R η - Force2.b η‖ₑ ^ (2 : ℕ)

theorem measurable_errorEnergy (R : ℝ) : Measurable (errorEnergy R) :=
  ((measurable_cutoff R).sub measurable_b).enorm.pow_const 2

theorem tendsto_palm_errorEnergy :
    Tendsto (fun R => ∫⁻ η, errorEnergy R η ∂palmLaw) atTop (𝓝 0) := by
  let c (R : ℝ) := (Force.forceOfLp_memLp (Force.poleCutoffLp R)).toLp
    (Force.forceOfLp (Force.poleCutoffLp R))
  let b := Force2.b_memLp.toLp Force2.b
  have hc (R : ℝ) : (c R : Conf → ℂ) =ᵐ[palmLaw] cutoff R := by
    refine (Force.forceOfLp_memLp (Force.poleCutoffLp R)).coeFn_toLp.trans ?_
    exact ((Force.pole_memLp R).coeFn_toLp).fun_comp (fun z => -conj z)
  have he (R : ℝ) :
      (∫⁻ η, errorEnergy R η ∂palmLaw) = ENNReal.ofReal (‖c R - b‖ ^ 2) := by
    have h := Force.norm_toLp_sq_eq_integral (Lp.memLp (c R - b))
    rw [Lp.toLp_coeFn] at h
    rw [h, ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp (c R-b)).aestronglyMeasurable).mp
        (Lp.memLp (c R-b))) (Eventually.of_forall fun η => sq_nonneg ‖(c R-b) η‖)]
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_sub (c R) b, hc R, Force2.b_memLp.coeFn_toLp] with η hd hR hb
    change (c R - b) η = c R η - b η at hd
    change b η = Force2.b η at hb
    rw [errorEnergy, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hd, hR, hb]
  have hlim : Tendsto (fun R => c R - b) atTop (𝓝 (0 : Lp ℂ 2 palmLaw)) := by
    have hcb : Tendsto c atTop (𝓝 b) := Force2.tendsto_forceCutoffLp
    simpa only [sub_self] using hcb.sub_const b
  simpa only [he, Function.comp_def, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim.norm.pow 2)

private theorem integral_sq_le (f : ℝ → ℂ) (hf : Measurable f) (s : ℝ≥0) :
    ‖∫ r in Icc 0 (s : ℝ), f r‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal (s : ℝ) *
      ∫⁻ r in Icc 0 (s : ℝ), ‖f r‖ₑ ^ (2 : ℕ) := by
  let ν : Measure ℝ := volume.restrict (Icc 0 (s : ℝ))
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    hf.enorm.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have hnorm : (∫⁻ a, ‖f a‖ₑ ∂ν) ≤
      (∫⁻ a, ‖f a‖ₑ ^ (2 : ℕ) ∂ν) ^ (1 / (2 : ℝ)) * (ν univ) ^ (1 / (2 : ℝ)) := by
    convert h using 1 <;> simp [Pi.mul_apply, lintegral_const]
  have hm := pow_le_pow_left' (enorm_integral_le_lintegral_enorm (μ := ν) f) (2 : ℕ)
  have hh := hm.trans (pow_le_pow_left' hnorm (2 : ℕ))
  have hr (a : ℝ≥0∞) : (a ^ (1 / (2 : ℝ))) ^ (2 : ℕ) = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hν : ν univ = ENNReal.ofReal (s : ℝ) := by
    change (volume.restrict (Icc (0 : ℝ) (s : ℝ))) univ = _
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
  simpa only [mul_pow, hr, hν, mul_comm] using hh

/-- First exit from a spatial window, capped at the observation horizon. -/
def exit (B : Set ℂ) (i : ℕ) (T : ℝ≥0) (w : ConfigPath) : ℝ≥0 :=
  sInf (insert T {s | labelX i s w ∉ B})

theorem measurable_exit {B : Set ℂ} (hB : IsClosed B) (i : ℕ) (T : ℝ≥0) :
    Measurable (exit B i T) := by
  let out (v : PathLift.Labels) : ℝ≥0 := sInf (insert T {r | v r i ∉ B})
  have ho : Measurable out := by
    apply measurable_of_Iio
    intro a
    by_cases ha : T < a
    · have he : out ⁻¹' Iio a = univ := eq_univ_of_forall fun v =>
        (csInf_le (OrderBot.bddBelow _) (mem_insert T _)).trans_lt ha
      rw [he]
      exact MeasurableSet.univ
    · have he : out ⁻¹' Iio a = ⋃ r : Iio a, (fun v : PathLift.Labels => v r.val i) ⁻¹' Bᶜ := by
        ext v
        change out v < a ↔ _
        change sInf (insert T {r | v r i ∉ B}) < a ↔ _
        rw [csInf_lt_iff (OrderBot.bddBelow _) ⟨T, mem_insert _ _⟩]
        simp only [mem_insert_iff, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_compl_iff]
        exact ⟨fun ⟨r, hr, hra⟩ => ⟨⟨r, hra⟩, hr.resolve_left (fun h => ha (h ▸ hra))⟩,
          fun ⟨r, hr⟩ => ⟨r.val, Or.inr hr, r.property⟩⟩
      rw [he]
      exact (isOpen_iUnion fun r : Iio a => hB.isOpen_compl.preimage
        ((continuous_apply i).comp (continuous_id.eval continuous_const))).measurableSet
  exact ho.comp (PathLift.measurable_extend PathLift.measurable_lpath)

private theorem exit_le (B : Set ℂ) (i : ℕ) (T : ℝ≥0) (w : ConfigPath) :
    exit B i T w ≤ T :=
  csInf_le (OrderBot.bddBelow _) (mem_insert _ _)

private theorem before_exit {B : Set ℂ} {i : ℕ} {T s : ℝ≥0} {w : ConfigPath}
    (hs : s < exit B i T w) : labelX i s w ∈ B := by
  by_contra hn
  exact hs.not_ge (csInf_le (OrderBot.bddBelow _) (mem_insert_of_mem _ hn))

def stoppedError (B : Set ℂ) (R : ℝ) (i : ℕ) (T t : ℝ≥0) (w : ConfigPath) : ℂ :=
  ∫ r in Icc 0 ((min t (exit B i T w) : ℝ≥0) : ℝ),
    cutoff R (labelY i r.toNNReal w) - Force2.b (labelY i r.toNNReal w)

theorem stoppedError_le (B : Set ℂ) (hB : MeasurableSet B)
    (R : ℝ) (i : ℕ) (T : ℝ≥0) (w : PathLift.W) (t : ℝ≥0) :
    ‖stoppedError B R i T t w.val‖ₑ ^ (2 : ℕ) ≤
      ENNReal.ofReal (T : ℝ) * occupation B (errorEnergy R) T w.val := by
  let s := min t (exit B i T w.val)
  have hs : s ≤ T := (min_le_right _ _).trans (exit_le B i T w.val)
  have hx : ∀ᵐ r : ℝ ∂volume.restrict (Icc 0 (s : ℝ)),
      labelX i r.toNNReal w.val ∈ B := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have avoid : ∀ᵐ r : ℝ ∂volume, r ≠ (s : ℝ) := volume.ae_ne _
    filter_upwards [avoid] with r hr hmem
    have hlt : r < (s : ℝ) := lt_of_le_of_ne hmem.2 hr
    apply before_exit
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hmem.1]
    exact hlt.trans_le (by exact_mod_cast min_le_right t (exit B i T w.val))
  have htime := time_le_occupation w i hB (measurable_errorEnergy R) hx
  have hmon : occupation B (errorEnergy R) s w.val ≤ occupation B (errorEnergy R) T w.val :=
    lintegral_mono_set (Icc_subset_Icc_right (by exact_mod_cast hs))
  apply (integral_sq_le _ (((measurable_cutoff R).sub measurable_b).comp
    (measurable_time_labelY i w.val)) s).trans
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by exact_mod_cast hs)) (htime.trans hmon)

theorem lintegral_sup_stoppedError_le {B : Set ℂ} (hB : MeasurableSet B)
    (R : ℝ) (i : ℕ) (T : ℝ≥0) :
    (∫⁻ w, ⨆ t : ℝ≥0, ‖stoppedError B R i T t w‖ₑ ^ (2 : ℕ) ∂equilibrium) ≤
      ENNReal.ofReal (T : ℝ) ^ (2 : ℕ) *
        (tagMeasure B * ∫⁻ η, errorEnergy R η ∂palmLaw) := by
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (T : ℝ) * occupation B (errorEnergy R) T w ∂equilibrium := by
      apply lintegral_mono_ae
      filter_upwards [NonCollision.ae_WNE] with w hw
      exact iSup_le fun t => stoppedError_le B hB R i T ⟨w, hw⟩ t
    _ = _ := by
      rw [lintegral_const_mul _ (measurable_occupation hB (measurable_errorEnergy R) T),
        lintegral_occupation hB (measurable_errorEnergy R), pow_two, mul_assoc]

theorem tendsto_stoppedError {B : Set ℂ} (hB : MeasurableSet B) (hfinite : tagMeasure B < ⊤)
    (i : ℕ) (T : ℝ≥0) :
    Tendsto (fun R =>
      ∫⁻ w, ⨆ t : ℝ≥0, ‖stoppedError B R i T t w‖ₑ ^ (2 : ℕ) ∂equilibrium) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le)
    (fun R => lintegral_sup_stoppedError_le hB R i T)
  have h₁ := ENNReal.Tendsto.const_mul tendsto_palm_errorEnergy (a := tagMeasure B) (Or.inr hfinite.ne)
  have h₂ := ENNReal.Tendsto.const_mul h₁ (a := ENNReal.ofReal (T : ℝ) ^ (2 : ℕ)) (Or.inr (by simp))
  simpa only [mul_zero] using h₂

theorem cutoff_eq_laboratory (R : ℝ) (i : ℕ) (t : ℝ≥0) (w : ConfigPath) :
    (2 : ℝ) • cutoff R (labelY i t w) =
      (2 : ℝ) • (-conj (∑' o : Campbell.Occ (Campbell.eraseAt (w t) (labelX i t w)),
        Force.poleIntegrand R (o.1 - labelX i t w))) :=
  VarA4.d_r_eq_laboratory_sum R _ _

/-! ## Progressive observation and time primitives -/

open FiltrationTransportGeneric (ambient fixedHistory)

def completedHistory (m : Measure ConfigPath) : Filtration ℝ≥0 (ambient m) :=
  fixedHistory m ev (fun t => ContinuousMap.measurable_eval t)

theorem progressive_label_of_ae_WNE (m : Measure ConfigPath)
    (hm : ∀ᵐ w ∂m, w ∈ AtomBranches.WNE) (i : ℕ) :
    IsProgressive (completedHistory m) (labelX i) ∧
      IsProgressive (completedHistory m) (labelY i) := by
  have hx : IsProgressive (completedHistory m) (labelX i) :=
    AugmentedFiltration.progressive_of_adapted_rightContinuous
      (fun t => (label_past_of_ae_WNE m hm i t).1)
      (fun w t => (continuous_labelX i w).continuousAt.continuousWithinAt)
  have hw : IsProgressive (completedHistory m) (ev (X := Conf)) :=
    AugmentedFiltration.progressive_of_adapted_rightContinuous
      (fun t => (history_eval ev le_rfl).eventuallyMeasurable)
      (fun w t => w.continuous.continuousAt.continuousWithinAt)
  refine ⟨hx, fun t => ?_⟩
  exact measurable_snd.comp (CoupledCoordinates.measurable_I.comp
    (MarkedLaw.measurable_atomLab.comp ((hw t).prodMk (hx t))))

def forceTime (i : ℕ) (t : ℝ≥0) (w : ConfigPath) : ℂ :=
  ∫ r in (0 : ℝ)..(t : ℝ), Force2.b (labelY i r.toNNReal w)

private theorem measurable_primitive_of_progressive {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → Ω → ℂ} (hf : IsProgressive F f) (t : ℝ≥0) :
    Measurable[F t, _] (fun w => ∫ r in (0 : ℝ)..(t : ℝ), f r.toNNReal w) := by
  let cap (r : ℝ) : Iic t := ⟨min r.toNNReal t, mem_Iic.mpr (min_le_right _ _)⟩
  have hcap : Measurable cap :=
    (measurable_real_toNNReal.min measurable_const).subtype_mk
  let _ : MeasurableSpace Ω := F t
  let G (p : Ω × ℝ) := f (cap p.2).val p.1
  have hpair : Measurable (fun p : Ω × ℝ => (cap p.2, p.1)) :=
    (hcap.comp measurable_snd).prodMk measurable_fst
  have hg : Measurable G := (hf t).comp hpair
  have hi : Measurable (fun w : Ω => ∫ r in Ioc (0 : ℝ) (t : ℝ), G (w, r)) :=
    (hg.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) t))).measurable
  have he (w : Ω) : (∫ r in (0 : ℝ)..(t : ℝ), f r.toNNReal w) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), G (w, r) := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hr' : r.toNNReal ≤ t := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1.le]
      exact hr.2
    simp [G, cap, min_eq_left hr']
  simp_rw [he]
  exact hi

theorem forceTime_past_of_ae_WNE (m : Measure ConfigPath)
    (hm : ∀ᵐ w ∂m, w ∈ AtomBranches.WNE) (i : ℕ) (t : ℝ≥0) :
    Measurable[completeAt m (past t), _] (forceTime i t) := by
  have h : IsProgressive (completedHistory m) (fun r w => Force2.b (labelY i r w)) :=
    fun s => measurable_b.comp ((progressive_label_of_ae_WNE m hm i).2 s)
  exact measurable_primitive_of_progressive h t

theorem forceTime_past_equilibrium (i : ℕ) (t : ℝ≥0) :
    Measurable[completeAt equilibrium (past t), _] (forceTime i t) :=
  forceTime_past_of_ae_WNE equilibrium NonCollision.ae_WNE i t

theorem ae_forceTime_past_rows : ∀ᵐ ξ ∂mu, ∀ (i : ℕ) (t : ℝ≥0),
    Measurable[completeAt (P ξ) (past t), _] (forceTime i t) := by
  filter_upwards [Measure.ae_ae_of_ae_bind P.aemeasurable NonCollision.ae_WNE] with ξ hξ
  exact forceTime_past_of_ae_WNE (P ξ) hξ

theorem ae_allLabel_TimeL2_rows :
    ∀ᵐ ξ ∂mu, ∀ᵐ w ∂(P ξ), ∀ i, TimeL2 (labelY i) w :=
  Measure.ae_ae_of_ae_bind P.aemeasurable ae_allLabel_TimeL2

theorem ae_sameVersion_primitive {f g : Conf → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfg : f =ᵐ[palmLaw] g) :
    ∀ᵐ w ∂equilibrium, ∀ (i : ℕ) (T : ℝ≥0),
      (∫ r in (0 : ℝ)..(T : ℝ), f (labelY i r.toNNReal w)) =
        ∫ r in (0 : ℝ)..(T : ℝ), g (labelY i r.toNNReal w) := by
  filter_upwards [ae_sameVersion hf hg hfg] with w hw i T
  rw [intervalIntegral.integral_of_le T.coe_nonneg, intervalIntegral.integral_of_le T.coe_nonneg,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  exact integral_congr_ae (hw i T)

private theorem cutoff_memLp (R : ℝ) : MemLp (cutoff R) 2 palmLaw :=
  (Force.pole_memLp R).congr_norm (measurable_cutoff R).aestronglyMeasurable
    (Eventually.of_forall fun η => by simp [cutoff, VarA4.bCutoff])

theorem ae_stoppedError_eq_primitive_sub (R : ℝ) :
    ∀ᵐ w ∂equilibrium, ∀ (i : ℕ) (T t : ℝ≥0) (B : Set ℂ),
      let s := min t (exit B i T w)
      stoppedError B R i T t w =
        (∫ r in (0 : ℝ)..(s : ℝ), cutoff R (labelY i r.toNNReal w)) - forceTime i s w := by
  filter_upwards [ae_allLabel_memLp_time (measurable_cutoff R) (cutoff_memLp R),
    ae_allLabel_memLp_time measurable_b Force2.b_memLp] with w hc hb i T t B
  let s := min t (exit B i T w)
  have hc' := (hc i s).integrable (by norm_num)
  have hb' := (hb i s).integrable (by norm_num)
  change (∫ r in Icc (0 : ℝ) (s : ℝ),
    cutoff R (labelY i r.toNNReal w) - Force2.b (labelY i r.toNNReal w)) =
      (∫ r in (0 : ℝ)..(s : ℝ), cutoff R (labelY i r.toNNReal w)) -
         ∫ r in (0 : ℝ)..(s : ℝ), Force2.b (labelY i r.toNNReal w)
  rw [intervalIntegral.integral_of_le s.coe_nonneg, intervalIntegral.integral_of_le s.coe_nonneg,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  exact integral_sub hc' hb'

private theorem ae_error_integrable (R : ℝ) :
    ∀ᵐ w ∂equilibrium, ∀ (i : ℕ) (T : ℝ≥0),
      IntegrableOn (fun r : ℝ => cutoff R (labelY i r.toNNReal w) -
        Force2.b (labelY i r.toNNReal w)) (Icc 0 (T : ℝ)) := by
  filter_upwards [ae_allLabel_memLp_time ((measurable_cutoff R).sub measurable_b)
    ((cutoff_memLp R).sub Force2.b_memLp)] with w hw i T
  exact (hw i T).integrable (by norm_num)

private theorem measurable_integral_until {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω × ℝ → ℂ} (hf : Measurable f) {s : Ω → ℝ≥0} (hs : Measurable s) :
    Measurable (fun w => ∫ r in Icc 0 (s w : ℝ), f (w, r)) := by
  let C : Set (Ω × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ (s p.1 : ℝ)}
  have hC : MeasurableSet C := (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_coe_nnreal_real.comp (hs.comp measurable_fst)))
  have hi : Measurable (fun w : Ω => ∫ r, C.indicator f (w, r)) :=
    ((hf.indicator hC).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hEq (w : Ω) : (∫ r in Icc 0 (s w : ℝ), f (w, r)) =
      ∫ r, C.indicator f (w, r) := by
    rw [← integral_indicator measurableSet_Icc]
    rfl
  simp_rw [hEq]
  exact hi

private theorem measurable_errorIntegral (R : ℝ) (i : ℕ) {s : ConfigPath → ℝ≥0}
    (hs : Measurable s) :
    Measurable (fun w => ∫ r in Icc 0 (s w : ℝ),
      cutoff R (labelY i r.toNNReal w) - Force2.b (labelY i r.toNNReal w)) := by
  let U (p : ConfigPath × ℝ) : ℝ≥0 × ConfigPath := (p.2.toNNReal, p.1)
  let f (p : ConfigPath × ℝ) := cutoff R (labelY i (U p).1 (U p).2) -
    Force2.b (labelY i (U p).1 (U p).2)
  have hfst : Measurable (Prod.fst : ConfigPath × ℝ → ConfigPath) := measurable_fst
  have hsnd : Measurable (Prod.snd : ConfigPath × ℝ → ℝ) := measurable_snd
  have hU : Measurable U := (measurable_real_toNNReal.comp hsnd).prodMk hfst
  have hsub : Measurable (fun η : Conf => cutoff R η - Force2.b η) :=
    (measurable_cutoff R).sub measurable_b
  have hy : Measurable (fun p : ConfigPath × ℝ => labelY i (U p).1 (U p).2) :=
    (measurable_labelY i).comp hU
  have hf : Measurable f := hsub.comp hy
  exact @measurable_integral_until ConfigPath inferInstance f hf s hs

theorem measurable_stoppedError {B : Set ℂ} (hB : IsClosed B)
    (R : ℝ) (i : ℕ) (T t : ℝ≥0) : Measurable (stoppedError B R i T t) :=
  measurable_errorIntegral R i (measurable_const.min (measurable_exit hB i T))

private theorem continuous_stoppedError (B : Set ℂ) (R : ℝ) (i : ℕ) (T : ℝ≥0)
    (w : ConfigPath) (hw : IntegrableOn (fun r : ℝ =>
      cutoff R (labelY i r.toNNReal w) - Force2.b (labelY i r.toNNReal w))
      (Icc 0 (T : ℝ))) : Continuous (fun t => stoppedError B R i T t w) := by
  let f (r : ℝ) := cutoff R (labelY i r.toNNReal w) - Force2.b (labelY i r.toNNReal w)
  let C := Icc (0 : ℝ) (T : ℝ)
  have hi : Integrable (C.indicator f) volume := (integrable_indicator_iff measurableSet_Icc).2 hw
  have h := hi.continuous_primitive (a := 0)
  have hh := h.comp (NNReal.continuous_coe.comp
    (continuous_id.min (continuous_const : Continuous fun _ : ℝ≥0 => exit B i T w)))
  convert hh using 1
  funext t
  let s := min t (exit B i T w)
  have hs : s ≤ T := (min_le_right _ _).trans (exit_le _ _ _ _)
  change (∫ r in Icc 0 (s : ℝ), f r) = ∫ r in (0 : ℝ)..(s : ℝ), C.indicator f r
  rw [intervalIntegral.integral_of_le s.coe_nonneg, integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioc (fun r hr =>
    (Set.indicator_of_mem (show r ∈ C from ⟨hr.1.le, hr.2.trans (by exact_mod_cast hs)⟩) f).symm)

theorem aemeasurable_sup_stoppedError {B : Set ℂ} (hB : IsClosed B)
    (R : ℝ) (i : ℕ) (T : ℝ≥0) :
    AEMeasurable (fun w => ⨆ t : ℝ≥0, ‖stoppedError B R i T t w‖ₑ ^ (2 : ℕ)) equilibrium := by
  let e (r : ℚ) := (r : ℝ).toNNReal
  have hd : DenseRange e :=
    (show Function.Surjective Real.toNNReal from fun t => ⟨t, by simp⟩).denseRange.comp
      Rat.denseRange_cast continuous_real_toNNReal
  have hm : Measurable (fun w => ⨆ r : ℚ, ‖stoppedError B R i T (e r) w‖ₑ ^ (2 : ℕ)) :=
    Measurable.iSup fun r => (measurable_stoppedError hB R i T (e r)).enorm.pow_const 2
  apply hm.aemeasurable.congr
  filter_upwards [ae_error_integrable R] with w hw
  apply le_antisymm
  · exact iSup_le fun r => le_iSup (fun t : ℝ≥0 => ‖stoppedError B R i T t w‖ₑ ^ (2 : ℕ)) (e r)
  · apply iSup_le
    intro t
    have hc := (ENNReal.continuous_pow 2).comp
      (continuous_enorm.comp (continuous_stoppedError B R i T w (hw i T)))
    exact hd.induction_on t (isClosed_le hc continuous_const) (fun r =>
      le_iSup (fun r : ℚ => ‖stoppedError B R i T (e r) w‖ₑ ^ (2 : ℕ)) r)

/-- The occupation identity for the actual force, whose Palm squared norm is one. -/
theorem lintegral_force_occupation {B : Set ℂ} (hB : MeasurableSet B) (T : ℝ≥0) :
    (∫⁻ w, occupation B (fun η => ENNReal.ofReal (‖Force2.b η‖ ^ 2)) T w ∂equilibrium) =
      ENNReal.ofReal (T : ℝ) * tagMeasure B := by
  have hg : Measurable (fun η => ENNReal.ofReal (‖Force2.b η‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_b.norm.pow_const 2)
  rw [lintegral_occupation hB hg,
    ← ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm measurable_b.aestronglyMeasurable).mp Force2.b_memLp)
      (Eventually.of_forall fun η => sq_nonneg ‖Force2.b η‖),
    ← Force.norm_toLp_sq_eq_integral Force2.b_memLp, Force2.b_norm_sq]
  simp

/-! ## Removing the spatial stop -/

private def fits (i : ℕ) (T : ℝ≥0) (n : ℕ) : Set ConfigPath :=
  {w | ∀ t ≤ T, labelX i t w ∈ Metric.closedBall (0 : ℂ) n}

private theorem measurableSet_fits (i : ℕ) (T : ℝ≥0) (n : ℕ) : MeasurableSet (fits i T n) := by
  let C := ⋂ t : Iic T, (fun v : PathLift.Labels => v t.val i) ⁻¹' Metric.closedBall (0 : ℂ) n
  have hc : IsClosed C := isClosed_iInter fun _ => Metric.isClosed_closedBall.preimage
    ((continuous_apply i).comp (continuous_id.eval continuous_const))
  have he : fits i T n = PathLift.extend PathLift.lpath ⁻¹' C := by
    ext w
    simp only [fits, C, mem_ofPred_eq, mem_preimage, mem_iInter]
    exact ⟨fun h t => h t.val t.property, fun h t ht => h ⟨t, ht⟩⟩
  rw [he]
  exact (PathLift.measurable_extend PathLift.measurable_lpath) hc.measurableSet

private theorem tendsto_not_fits (i : ℕ) (T : ℝ≥0) :
    Tendsto (fun n : ℕ => equilibrium (fits i T n)ᶜ) atTop (𝓝 0) := by
  have he : (⋂ n : ℕ, (fits i T n)ᶜ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨n, hn⟩ := label_fits_disk i w T
    exact (mem_iInter.mp hw n) (fun t ht => by
      simpa using hn (t : ℝ) ⟨t.coe_nonneg, by exact_mod_cast ht⟩)
  have hm : Monotone (fits i T) := fun n m hnm _ hw t ht =>
    Metric.closedBall_subset_closedBall (by exact_mod_cast hnm) (hw t ht)
  have hl := tendsto_measure_iInter_atTop (μ := equilibrium)
    (fun n => (measurableSet_fits i T n).compl.nullMeasurableSet)
    (fun n m hnm => compl_subset_compl.mpr (hm hnm)) ⟨0, measure_ne_top _ _⟩
  simpa only [Function.comp_def, he, measure_empty] using hl

private theorem exit_eq_horizon {i : ℕ} {T : ℝ≥0} {n : ℕ} {w : ConfigPath}
    (hw : w ∈ fits i T n) : exit (Metric.closedBall (0 : ℂ) n) i T w = T := by
  apply le_antisymm (exit_le _ _ _ _)
  refine le_csInf ⟨T, mem_insert _ _⟩ ?_
  intro r hr
  rcases mem_insert_iff.mp hr with rfl | hr
  · exact le_rfl
  · exact le_of_not_ge fun h => hr (hw r h)

private theorem exit_univ (i : ℕ) (T : ℝ≥0) (w : ConfigPath) : exit univ i T w = T := by
  simp [exit]

/-- The unstopped primitive, using the whole spatial window and capping time at T. -/
abbrev unstoppedError := stoppedError univ

theorem tendsto_unstoppedError_inProbability (i : ℕ) (T : ℝ≥0) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) (hε' : ε ≠ ⊤) :
    Tendsto (fun R => equilibrium {w | ε ≤
      ⨆ t : ℝ≥0, ‖unstoppedError R i T t w‖ₑ ^ (2 : ℕ)}) atTop (𝓝 0) := by
  let B (n : ℕ) := Metric.closedBall (0 : ℂ) (n : ℝ)
  let prob (R : ℝ) (n : ℕ) := equilibrium {w | ε ≤
    ⨆ t : ℝ≥0, ‖stoppedError (B n) R i T t w‖ₑ ^ (2 : ℕ)}
  have hprob (n : ℕ) : Tendsto (fun R => prob R n) atTop (𝓝 0) := by
    have hlim := tendsto_stoppedError (Metric.isClosed_closedBall.measurableSet)
      (tagMeasure_disk_lt_top n) i T
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (h := fun R => (∫⁻ w, ⨆ t : ℝ≥0, ‖stoppedError (B n) R i T t w‖ₑ ^ (2 : ℕ) ∂equilibrium) / ε)
      tendsto_const_nhds ?_ (fun _ => bot_le) ?_
    · have hmul := ENNReal.Tendsto.mul_const hlim (b := ε⁻¹)
        (Or.inr (ENNReal.inv_ne_top.mpr hε))
      simpa only [div_eq_mul_inv, zero_mul] using hmul
    · intro R
      exact meas_ge_le_lintegral_div (aemeasurable_sup_stoppedError
        Metric.isClosed_closedBall R i T) hε hε'
  have hle (R : ℝ) (n : ℕ) :
      equilibrium {w | ε ≤ ⨆ t : ℝ≥0, ‖unstoppedError R i T t w‖ₑ ^ (2 : ℕ)} ≤
      equilibrium (fits i T n)ᶜ + prob R n := by
    refine (measure_mono (t := (fits i T n)ᶜ ∪ {w | ε ≤
      ⨆ t : ℝ≥0, ‖stoppedError (B n) R i T t w‖ₑ ^ (2 : ℕ)}) ?_).trans (measure_union_le _ _)
    intro w hw
    by_cases h : w ∈ fits i T n
    · apply Or.inr
      have he (t : ℝ≥0) : stoppedError (B n) R i T t w = unstoppedError R i T t w := by
        simp only [unstoppedError, stoppedError, B, exit_eq_horizon h, exit_univ]
      change ε ≤ ⨆ t : ℝ≥0, ‖unstoppedError R i T t w‖ₑ ^ (2 : ℕ) at hw
      change ε ≤ ⨆ t : ℝ≥0, ‖stoppedError (B n) R i T t w‖ₑ ^ (2 : ℕ)
      simpa only [he] using hw
    · exact Or.inl h
  apply tendsto_order.mpr
  refine ⟨fun d hd => (not_lt_bot hd).elim, ?_⟩
  intro d hd
  have hdhalf : 0 < d / 2 := ENNReal.div_pos hd.ne' (by simp)
  obtain ⟨n, hn⟩ := ((tendsto_not_fits i T).eventually_lt_const hdhalf).exists
  filter_upwards [(hprob n).eventually_lt_const hdhalf] with R hR
  apply (hle R n).trans_lt
  by_cases hfin : d = ⊤
  · rw [hfin] at hdhalf hn hR ⊢
    exact ENNReal.add_lt_top.mpr ⟨hn.trans_le le_top, hR.trans_le le_top⟩
  · exact (ENNReal.add_lt_add hn hR).trans_eq (ENNReal.add_halves d)

end Ginibre.Dyn.LabelOccupation
