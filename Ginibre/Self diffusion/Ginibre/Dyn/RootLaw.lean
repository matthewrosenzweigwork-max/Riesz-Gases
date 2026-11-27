import Ginibre.Dyn.JointCovariance
import Ginibre.Dyn.CoupledInvariance

/-! The counted rooted path law and the removal of an observation-time window
weight on the pinned coupled paths. -/

noncomputable section
namespace Ginibre.Dyn.RootLaw

open Filter Set MeasureTheory ProbabilityTheory
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Dirichlet
open DiffusionUniqueness (Path ev pt competitor)
open GinibrePalm (palmLaw)
open CoupledCoordinates (M tagMeasure I measurable_I map_recentre_gamma)
open CoupledInvariance (ae_Pxy_normal Pxy_stationary)
open TaggedCore (Lab Γ)
open JointCovariance
open JointCoupledIdentification (Pxy PI measurable_PI)
open MarkedCounted (Qgin)
open MarkedLaw (tagMap atomLab)
open UnmarkedCore (mu)
open GinConfKernel (P)
open scoped ENNReal NNReal ProbabilityTheory

theorem sigmaFinite_M : SigmaFinite M := CoupledInvariance.sigmaFinite_M

def rootLaw : Measure JointPath := palmLaw.bind rootKernel

instance instRootLawProbability : IsProbabilityMeasure rootLaw where
  measure_univ := by rw [rootLaw, Measure.bind_apply MeasurableSet.univ rootKernel.aemeasurable]; simp

def countedWindow (B : Set ℂ) : Measure JointPath :=
  (tagMeasure B)⁻¹ • (Γ.restrict (Prod.fst ⁻¹' B)).bind (Qgin.map (rootPath ∘ PI))

def weightedJoint (h : ℂ → ℝ≥0∞) : Measure JointPath :=
  (M.withDensity (h ∘ Prod.fst)).bind Pxy

def physicalPath (x : ℂ) (ξ : Conf) (w : Path Conf) : JointPath :=
  displacementPath x (PI (tagMap (atomLab ξ x) w))

theorem measurable_physicalPath :
    Measurable (fun p : (ℂ × Conf) × Path Conf => physicalPath p.1.1 p.1.2 p.2) := by
  have ha : Measurable (fun p : (ℂ × Conf) × Path Conf => atomLab p.1.2 p.1.1) :=
    MarkedLaw.measurable_atomLab.comp (measurable_fst.snd.prodMk measurable_fst.fst)
  have hw : Measurable (fun p : (ℂ × Conf) × Path Conf =>
      PI (tagMap (atomLab p.1.2 p.1.1) p.2)) :=
    measurable_PI.comp (MarkedLaw.measurable_tagMap.comp (ha.prodMk measurable_snd))
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have he := (ContinuousMap.measurable_eval t).comp hw
  exact (he.fst.sub measurable_fst.fst).prodMk he.snd

def CountedFormula (B : Set ℂ) : Prop :=
  ∀ f : JointPath → ℝ≥0∞, Measurable f →
    (∫⁻ v, f v ∂countedWindow B) =
      (tagMeasure B)⁻¹ * ∫⁻ ξ : Conf, ∫⁻ x in B,
        ∫⁻ w, f (physicalPath x ξ w) ∂(P ξ) ∂ξ.toMeasure ∂mu

def D4 : Prop :=
  IsProbabilityMeasure rootLaw ∧
  (∀ (c : ℂ) (r : ℝ), 0 < r →
    countedWindow (Metric.ball c r) = rootLaw ∧ CountedFormula (Metric.ball c r)) ∧
  (∀ s : ℝ≥0, rootLaw.map (fun w => (w s).2) = palmLaw) ∧
  (∀ (h : ℂ → ℝ≥0∞) (C : ℝ≥0∞), Measurable h →
    (∫⁻ x, h x ∂tagMeasure) = 1 → (∀ x, h x ≤ C) → C < ⊤ →
    IsProbabilityMeasure (weightedJoint h) ∧
      ∀ s : ℝ≥0, (weightedJoint h).map (fun w => w s) ≤ C • M)

private theorem lintegral_gamma {F : Lab → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂Γ = ∫⁻ ξ, ∫⁻ x, F (atomLab ξ x) ∂ξ.toMeasure ∂mu := by
  rw [← TaggedCore.gamma_mu, TaggedCore.gamma,
    lintegral_map hF (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)]
  exact GinibrePalm.lintegral_Gamma_one _ (hF.comp
    (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd))

private theorem rootPath_PI_tagMap (ξ : Conf) (x : ℂ) (w : Path Conf) :
    rootPath (PI (tagMap (atomLab ξ x) w)) = physicalPath x ξ w := by
  have h : tagMap (atomLab ξ x) w 0 = atomLab ξ x := by
    classical
    by_cases hv : MarkedLaw.Valid (atomLab ξ x) w
    · exact (MarkedLaw.taggedPath_of_valid hv).1
    · simp [MarkedLaw.tagMap, hv]
  unfold rootPath physicalPath
  rw [JointCoupledIdentification.PI_apply, h]
  rfl

/-- The counted formula is already available from the physical single-atom rows. -/
theorem countedFormula {B : Set ℂ} (hB : MeasurableSet B) : CountedFormula B := by
  intro f hf
  let K := Qgin.map (rootPath ∘ PI)
  let H (q : Lab) := ∫⁻ v, f v ∂K q
  have hK := measurable_rootPath.comp measurable_PI
  have hH : Measurable H := hf.lintegral_kernel
  rw [countedWindow, lintegral_smul_measure, smul_eq_mul,
    Measure.lintegral_bind K.aemeasurable hf.aemeasurable, ← lintegral_indicator (measurable_fst hB)]
  congr 1
  rw [lintegral_gamma (hH.indicator (measurable_fst hB))]
  apply lintegral_congr_ae
  filter_upwards [MarkedCounted.ae_counted_and_labeled] with ξ hξ
  have he : (Prod.fst ⁻¹' B).indicator H ∘ atomLab ξ =
      B.indicator (fun x => H (atomLab ξ x)) := by
    funext x
    by_cases hx : x ∈ B <;> simp [atomLab, hx]
  change (∫⁻ x, ((Prod.fst ⁻¹' B).indicator H ∘ atomLab ξ) x ∂ξ.toMeasure) = _
  rw [he, ← lintegral_indicator hB, lintegral_eq_tsum_occ, lintegral_eq_tsum_occ]
  apply tsum_congr
  intro o
  by_cases hx : o.1 ∈ B
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    change (∫⁻ v, f v ∂K (atomLab ξ o.1)) = _
    rw [show K (atomLab ξ o.1) = (Qgin (atomLab ξ o.1)).map (rootPath ∘ PI) from
      Kernel.map_apply _ hK _, hξ.2.1 _ (GinibrePalm.one_le_of_occ ξ o),
      lintegral_map hf hK]
    have hf' : Measurable (fun v : JointPath => f ((rootPath ∘ PI) v)) := hf.comp hK
    rw [lintegral_map hf' (MarkedLaw.measurable_tagMap_at _)]
    exact lintegral_congr fun w => congrArg f (rootPath_PI_tagMap ξ o.1 w)
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

private theorem map_bind_eval (m : Measure Lab) (s : ℝ≥0) :
    (m.bind Pxy).map (fun w : JointPath => w s) = m.bind (pt Pxy s) := by
  ext B hB
  have he : Measurable (ev (X := Lab) s) := ContinuousMap.measurable_eval s
  change (m.bind Pxy).map (ev s) B = _
  rw [Measure.map_apply he hB, Measure.bind_apply (he hB) Pxy.aemeasurable,
    Measure.bind_apply hB (pt Pxy s).aemeasurable]
  exact lintegral_congr fun q => by rw [pt, Kernel.map_apply _ he, Measure.map_apply he hB]

theorem joint_eval (hMarked : competitor TaggedForm.markedForm Qgin) (s : ℝ≥0) :
    (M.bind Pxy).map (fun w : JointPath => w s) = M :=
  (map_bind_eval M s).trans (Pxy_stationary hMarked s)

theorem weightedJoint_eval (h : ℂ → ℝ≥0∞) (s : ℝ≥0) :
    (weightedJoint h).map (fun w : JointPath => w s) =
      (M.withDensity (h ∘ Prod.fst)).bind (pt Pxy s) :=
  map_bind_eval _ s

private theorem lintegral_tag_translate {h : ℂ → ℝ≥0∞} (hh : Measurable h) (a : ℂ) :
    ∫⁻ x, h (x + a) ∂tagMeasure = ∫⁻ x, h x ∂tagMeasure := by
  have hm : MeasurePreserving (fun x : ℂ => x + a) tagMeasure tagMeasure :=
    (measurePreserving_add_right volume a).smul_measure _
  rw [← lintegral_map hh hm.measurable, hm.map_eq]

/-- Removing any normalized endpoint weight gives the same rooted path law. -/
theorem endpoint_weight_removal (hMarked : competitor TaggedForm.markedForm Qgin)
    (s : ℝ≥0) {h : ℂ → ℝ≥0∞} (hh : Measurable h) (hn : ∫⁻ x, h x ∂tagMeasure = 1) :
    ((M.bind Pxy).withDensity (fun w : JointPath => h (w s).1)).map rootPath = rootLaw := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  let J := palmLaw ⊗ₘ rootKernel
  let G (x : ℂ) (v : JointPath) := h (x + (v s).1) * F v
  have he := ContinuousMap.measurable_eval (Y := Lab) s
  have hw : Measurable (fun w : JointPath => h (w s).1) := hh.comp he.fst
  have hG : Measurable (fun p : ℂ × JointPath => G p.1 p.2) :=
    (hh.comp (measurable_fst.add (he.fst.comp measurable_snd))).mul (hF.comp measurable_snd)
  have hG' : Measurable (fun p : ℂ × (Conf × JointPath) => G p.1 p.2.2) :=
    hG.comp (measurable_fst.prodMk measurable_snd.snd)
  have hF' : Measurable (fun w : JointPath => F (rootPath w)) := hF.comp measurable_rootPath
  rw [lintegral_map hF measurable_rootPath, lintegral_withDensity_eq_lintegral_mul _ hw hF',
    Measure.lintegral_bind Pxy.aemeasurable (hw.mul hF').aemeasurable]
  calc
    _ = ∫⁻ q, ∫⁻ v, G q.1 v ∂rootKernel q.2 ∂M := by
      apply lintegral_congr_ae
      filter_upwards [ae_Pxy_normal hMarked, ae_centerKernel_eq_rootKernel hMarked] with q hq hrow
      have hgq : Measurable (fun v : JointPath => G q.1 v) :=
        hG.comp (measurable_const.prodMk measurable_id)
      rw [← hrow, centerKernel_apply, lintegral_map hgq measurable_rootPath]
      apply lintegral_congr_ae
      filter_upwards [hq] with w hw0
      have hh' : q.1 + (rootPath w s).1 = (w s).1 := by
        change q.1 + ((w s).1 - (w 0).1) = (w s).1
        rw [hw0, add_comm, sub_add_cancel]
      change h (w s).1 * F (rootPath w) = h (q.1 + (rootPath w s).1) * F (rootPath w)
      rw [hh']
    _ = ∫⁻ x, ∫⁻ p, G x p.2 ∂J ∂tagMeasure := by
      have hm : Measurable (fun q : Lab => ∫⁻ v, G q.1 v ∂rootKernel q.2) :=
        Measurable.lintegral_kernel_prod_right
          (κ := rootKernel.comap Prod.snd measurable_snd)
          (hG.comp (measurable_fst.fst.prodMk measurable_snd))
      rw [show M = tagMeasure.prod palmLaw from rfl, lintegral_prod _ hm.aemeasurable]
      apply lintegral_congr
      intro x
      exact (Measure.lintegral_compProd (hG.comp (measurable_const.prodMk measurable_snd))).symm
    _ = ∫⁻ p, ∫⁻ x, G x p.2 ∂tagMeasure ∂J :=
      lintegral_lintegral_swap hG'.aemeasurable
    _ = ∫⁻ p, F p.2 ∂J := by
      apply lintegral_congr
      intro p
      unfold G
      have hm : Measurable (fun x : ℂ => h (x + (p.2 s).1)) :=
        hh.comp (measurable_add_const _)
      rw [lintegral_mul_const _ hm, lintegral_tag_translate hh, hn, one_mul]
    _ = _ := by
      have hm : Measurable (fun p : Conf × JointPath => F p.2) := hF.comp measurable_snd
      rw [show J = palmLaw ⊗ₘ rootKernel from rfl,
        Measure.lintegral_compProd hm, rootLaw,
        Measure.lintegral_bind rootKernel.aemeasurable hF.aemeasurable]

theorem initial_weightedJoint (hMarked : competitor TaggedForm.markedForm Qgin)
    {h : ℂ → ℝ≥0∞} (hh : Measurable h) :
    (M.bind Pxy).withDensity (fun w : JointPath => h (w 0).1) = weightedJoint h := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hm : Measurable (fun w : JointPath => h (w 0).1) :=
    hh.comp (ContinuousMap.measurable_eval 0).fst
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hf,
    Measure.lintegral_bind Pxy.aemeasurable (hm.mul hf).aemeasurable, weightedJoint,
    Measure.lintegral_bind Pxy.aemeasurable hf.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (hh.comp measurable_fst) hf.lintegral_kernel]
  apply lintegral_congr_ae
  filter_upwards [ae_Pxy_normal hMarked] with q hq
  change (∫⁻ w, h (w 0).1 * f w ∂Pxy q) = h q.1 * ∫⁻ w, f w ∂Pxy q
  rw [← lintegral_const_mul _ hf]
  exact lintegral_congr_ae (hq.mono fun w hw => by
    change h (w 0).1 * f w = h q.1 * f w
    rw [hw])

def diskWeight (B : Set ℂ) : ℂ → ℝ≥0∞ := B.indicator (fun _ => (tagMeasure B)⁻¹)

theorem measurable_diskWeight {B : Set ℂ} (hB : MeasurableSet B) : Measurable (diskWeight B) :=
  measurable_const.indicator hB

theorem lintegral_diskWeight {B : Set ℂ} (hB : MeasurableSet B)
    (hp : tagMeasure B ≠ 0) (ht : tagMeasure B ≠ ⊤) :
    ∫⁻ x, diskWeight B x ∂tagMeasure = 1 := by
  rw [diskWeight, lintegral_indicator hB, setLIntegral_const, ENNReal.inv_mul_cancel hp ht]

private theorem density_diskWeight {B : Set ℂ} (hB : MeasurableSet B) :
    M.withDensity (diskWeight B ∘ Prod.fst) = (tagMeasure B)⁻¹ • M.restrict (Prod.fst ⁻¹' B) := by
  have he : diskWeight B ∘ Prod.fst = (Prod.fst ⁻¹' B : Set Lab).indicator
      (fun _ => (tagMeasure B)⁻¹) := by
    funext q
    by_cases hq : q.1 ∈ B <;> simp [diskWeight, hq]
  rw [he, withDensity_indicator (measurable_fst hB), withDensity_const]

private theorem transport_countedWindow {B : Set ℂ} (hB : MeasurableSet B) (K : Kernel Lab JointPath)
    (L : Kernel Lab JointPath) (hL : ∀ q, L (I q) = K q) :
    (M.restrict (Prod.fst ⁻¹' B)).bind L = (Γ.restrict (Prod.fst ⁻¹' B)).bind K := by
  have hM : (Γ.restrict (Prod.fst ⁻¹' B)).map I = M.restrict (Prod.fst ⁻¹' B) := by
    rw [← map_recentre_gamma, Measure.restrict_map measurable_I (measurable_fst hB)]
    rfl
  ext A hA
  rw [Measure.bind_apply hA L.aemeasurable, Measure.bind_apply hA K.aemeasurable,
    ← hM, lintegral_map (L.measurable_coe hA) measurable_I]
  exact lintegral_congr fun q => congrArg (fun m : Measure JointPath => m A) (hL q)

/-- Physical uncentered window projection, with the normalization retained. -/
theorem physical_window_projection {B : Set ℂ} (hB : MeasurableSet B) :
    (tagMeasure B)⁻¹ • (Γ.restrict (Prod.fst ⁻¹' B)).bind (Qgin.map PI) =
      weightedJoint (diskWeight B) := by
  rw [weightedJoint, density_diskWeight hB, Measure.bind_smul _ _ Pxy.aemeasurable,
    transport_countedWindow hB _ Pxy]
  intro q
  exact JointCoupledIdentification.transportLaw_apply_I _ q |>.trans
    (Kernel.map_apply _ measurable_PI q).symm

theorem countedWindow_eq (hMarked : competitor TaggedForm.markedForm Qgin)
    {B : Set ℂ} (hB : MeasurableSet B) (hp : tagMeasure B ≠ 0) (ht : tagMeasure B ≠ ⊤) :
    countedWindow B = rootLaw := by
  have hK : Measurable (rootPath ∘ PI) := measurable_rootPath.comp measurable_PI
  have hm : (weightedJoint (diskWeight B)).map rootPath = countedWindow B := by
    rw [← physical_window_projection hB, Measure.map_smul _ measurable_rootPath.aemeasurable]
    unfold countedWindow
    congr 1
    ext A hA
    rw [Measure.map_apply measurable_rootPath hA,
      Measure.bind_apply (measurable_rootPath hA) (Qgin.map PI).aemeasurable,
      Measure.bind_apply hA (Qgin.map (rootPath ∘ PI)).aemeasurable]
    exact lintegral_congr fun q => by
      rw [Kernel.map_apply _ measurable_PI, Kernel.map_apply _ hK,
        Measure.map_apply measurable_PI (measurable_rootPath hA), Measure.map_apply hK hA]
      rfl
  rw [← hm, ← initial_weightedJoint hMarked (measurable_diskWeight hB)]
  exact endpoint_weight_removal hMarked 0 (measurable_diskWeight hB) (lintegral_diskWeight hB hp ht)

theorem tagMeasure_ball (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    tagMeasure (Metric.ball c r) = ENNReal.ofReal (r ^ 2) := by
  simpa [tagMeasure, one_div, Measure.smul_apply, smul_eq_mul] using
    GinibreLimit.Moments.ofReal_pi_inv_pow_mul_volume_ball 1 c hr

theorem rootLaw_stationary (hMarked : competitor TaggedForm.markedForm Qgin) (s : ℝ≥0) :
    rootLaw.map (fun w : JointPath => (w s).2) = palmLaw := by
  let B := Metric.ball (0 : ℂ) 1
  let h := diskWeight B
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hh : Measurable h := measurable_diskWeight hB
  have hn : ∫⁻ x, h x ∂tagMeasure = 1 :=
    lintegral_diskWeight hB (by simp [B, tagMeasure_unitBall]) (by simp [B, tagMeasure_unitBall])
  have he := ContinuousMap.measurable_eval (Y := Lab) s
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf' : Measurable (fun w : JointPath => f (w s).2) := hf.comp he.snd
  have hfs : Measurable (fun w : JointPath => f (rootPath w s).2) :=
    hf'.comp measurable_rootPath
  have hhs : Measurable (fun w : JointPath => h (w s).1) := hh.comp he.fst
  rw [lintegral_map hf he.snd, ← endpoint_weight_removal hMarked s hh hn,
    lintegral_map hf' measurable_rootPath, lintegral_withDensity_eq_lintegral_mul _ hhs hfs]
  change (∫⁻ w : JointPath, h (w s).1 * f (w s).2 ∂M.bind Pxy) = _
  have hg : Measurable (fun q : Lab => h q.1 * f q.2) :=
    (hh.comp measurable_fst).mul (hf.comp measurable_snd)
  change (∫⁻ w, (fun q : Lab => h q.1 * f q.2) (w s) ∂M.bind Pxy) = _
  rw [← lintegral_map hg he, joint_eval hMarked, show M = tagMeasure.prod palmLaw from rfl,
    lintegral_prod_mul hh.aemeasurable hf.aemeasurable, hn, one_mul]

theorem weightedJoint_probability {h : ℂ → ℝ≥0∞} (hh : Measurable h)
    (hn : ∫⁻ x, h x ∂tagMeasure = 1) : IsProbabilityMeasure (weightedJoint h) where
  measure_univ := by
    have hzero : Measurable (1 : Conf → ℝ≥0∞) := measurable_const
    rw [weightedJoint, Measure.bind_apply MeasurableSet.univ Pxy.aemeasurable]
    simp only [measure_univ, lintegral_const, one_mul]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have he : (∫⁻ q : Lab, h q.1 ∂M) =
        ∫⁻ q : Lab, h q.1 * (1 : Conf → ℝ≥0∞) q.2 ∂tagMeasure.prod palmLaw := by
      simp [show M = tagMeasure.prod palmLaw from rfl]
    change (∫⁻ q : Lab, h q.1 ∂M) = 1
    rw [he, lintegral_prod_mul hh.aemeasurable hzero.aemeasurable, hn]
    simp

theorem weightedJoint_eval_le (hMarked : competitor TaggedForm.markedForm Qgin)
    {h : ℂ → ℝ≥0∞} {C : ℝ≥0∞} (hC : ∀ x, h x ≤ C) (s : ℝ≥0) :
    (weightedJoint h).map (fun w : JointPath => w s) ≤ C • M := by
  rw [weightedJoint_eval]
  have hle : M.withDensity (h ∘ Prod.fst) ≤ C • M := by
    rw [← withDensity_const]
    exact withDensity_mono (Eventually.of_forall fun q => hC q.1)
  calc
    _ ≤ (C • M).bind (pt Pxy s) := by
      refine Measure.le_iff.mpr fun A hA => ?_
      rw [Measure.bind_apply hA (pt Pxy s).aemeasurable,
        Measure.bind_apply hA (pt Pxy s).aemeasurable]
      exact lintegral_mono' hle le_rfl
    _ = _ := by rw [Measure.bind_smul _ _ (pt Pxy s).aemeasurable, Pxy_stationary hMarked s]

/-- A weighted initial environment event projects to the corresponding rooted rows. -/
theorem lintegral_initial_environment (hMarked : competitor TaggedForm.markedForm Qgin)
    {f : JointPath → ℝ≥0∞} (hf : Measurable f) {g : Conf → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ w, g (w 0).2 * f w ∂rootLaw) =
      ∫⁻ η, g η * (∫⁻ w, f w ∂rootKernel η) ∂palmLaw := by
  have hm : Measurable (fun w : JointPath => g (w 0).2 * f w) :=
    (hg.comp (ContinuousMap.measurable_eval 0).snd).mul hf
  rw [rootLaw, Measure.lintegral_bind rootKernel.aemeasurable hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_rootKernel_normal hMarked] with η hη
  rw [← lintegral_const_mul _ hf]
  exact lintegral_congr_ae (hη.mono fun w hw => by
    change g (w 0).2 * f w = g η * f w
    rw [hw])

/-- A physical counted window weighted by the initial residual gives the same rooted rows. -/
theorem counted_initial_environment (hMarked : competitor TaggedForm.markedForm Qgin)
    {B : Set ℂ} (hB : MeasurableSet B) (hp : tagMeasure B ≠ 0) (ht : tagMeasure B ≠ ⊤)
    {f : JointPath → ℝ≥0∞} (hf : Measurable f) {g : Conf → ℝ≥0∞} (hg : Measurable g) :
    (tagMeasure B)⁻¹ * (∫⁻ ξ : Conf, ∫⁻ x in B,
        ∫⁻ w, g (physicalPath x ξ w 0).2 * f (physicalPath x ξ w) ∂(P ξ) ∂ξ.toMeasure ∂mu) =
      ∫⁻ η, g η * (∫⁻ w, f w ∂rootKernel η) ∂palmLaw := by
  have hm : Measurable (fun w : JointPath => g (w 0).2 * f w) :=
    (hg.comp (ContinuousMap.measurable_eval 0).snd).mul hf
  rw [← countedFormula hB _ hm, countedWindow_eq hMarked hB hp ht]
  exact lintegral_initial_environment hMarked hf hg

theorem rootLaw_initial (hMarked : competitor TaggedForm.markedForm Qgin) :
    rootLaw.map (fun w : JointPath => w 0) = (Measure.dirac (0 : ℂ)).prod palmLaw := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have he := ContinuousMap.measurable_eval (Y := Lab) (0 : ℝ≥0)
  have hf' : Measurable (fun w : JointPath => f (w 0)) := hf.comp he
  rw [lintegral_map hf he, rootLaw, Measure.lintegral_bind rootKernel.aemeasurable hf'.aemeasurable,
    lintegral_prod _ hf.aemeasurable, lintegral_dirac' _ hf.lintegral_prod_right']
  apply lintegral_congr_ae
  filter_upwards [ae_rootKernel_normal hMarked] with η hη
  rw [lintegral_congr_ae (hη.mono fun w hw => congrArg f hw), lintegral_const]
  simp

theorem ginInf_rootLaw_dep (hMarked : competitor TaggedForm.markedForm Qgin) : D4 := by
  refine ⟨inferInstance, ?_, rootLaw_stationary hMarked, ?_⟩
  · intro c r hr
    have hB := (Metric.isOpen_ball (x := c) (ε := r)).measurableSet
    refine ⟨countedWindow_eq hMarked hB ?_ ?_, countedFormula hB⟩
    · rw [tagMeasure_ball c hr.le]
      exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne'
    · rw [tagMeasure_ball c hr.le]
      exact ENNReal.ofReal_ne_top
  · intro h C hh hn hC _
    exact ⟨weightedJoint_probability hh hn, weightedJoint_eval_le hMarked hC⟩

theorem rootLaw_indep_prob (h : D4) :
    IsProbabilityMeasure rootLaw ∧
      ∀ (c : ℂ) (r : ℝ), 0 < r → countedWindow (Metric.ball c r) = rootLaw :=
  ⟨h.1, fun c r hr => (h.2.1 c r hr).1⟩

end Ginibre.Dyn.RootLaw
