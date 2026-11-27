import Ginibre.Dyn.CoupledTranslation
import Ginibre.Dyn.CoupledInvariance
import Ginibre.Dyn.MarkedUniqueness

/-! Translate the pinned coupled path law, then average the centered rows
against the normalized unit-disk tag window. -/

noncomputable section

namespace Ginibre.Dyn.JointCovariance

open Filter Set MeasureTheory ProbabilityTheory
open Ginibre.ConfSpace Ginibre.Dirichlet DiffusionUniqueness
open GinibrePalm (palmLaw)
open Ginibre.Dyn.TaggedCore (Lab)
open Ginibre.Dyn.CoupledCoordinates (M tagMeasure XH)
open Ginibre.Dyn.CoupledForm (coupledForm coupledForm_isDirichlet)
open Ginibre.Dyn.CoupledTranslation
open Ginibre.Dyn.CoupledInvariance (sigmaFinite_M Pxy_competitor ae_Pxy_normal)
open Ginibre.Dyn.JointCoupledIdentification (Pxy)
open Ginibre.Dyn.MarkedCounted (Qgin)
open scoped NNReal ENNReal ProbabilityTheory

abbrev JointPath := Path Lab

def translatePath (a : ℂ) (w : JointPath) : JointPath :=
  (⟨CoupledTranslation.translate a, continuous_translate a⟩ : C(Lab, Lab)).comp w

@[simp] theorem translatePath_apply (a : ℂ) (w : JointPath) (t : ℝ≥0) :
    translatePath a w t = CoupledTranslation.translate a (w t) := rfl

private theorem translate_inverse (a : ℂ) (q : Lab) :
    CoupledTranslation.translate (-a) (CoupledTranslation.translate a q) = q := by
  ext <;> simp [CoupledTranslation.translate]

private theorem translatePath_inverse (a : ℂ) (w : JointPath) :
    translatePath (-a) (translatePath a w) = w :=
  ContinuousMap.ext fun t => translate_inverse a (w t)

private def pathTranslateHomeomorph (a : ℂ) : JointPath ≃ₜ JointPath where
  toFun := translatePath a
  invFun := translatePath (-a)
  left_inv := translatePath_inverse a
  right_inv w := by simpa only [neg_neg] using translatePath_inverse (-a) w
  continuous_toFun := ContinuousMap.continuous_postcomp ⟨CoupledTranslation.translate a, continuous_translate a⟩
  continuous_invFun := ContinuousMap.continuous_postcomp ⟨CoupledTranslation.translate (-a), continuous_translate (-a)⟩

theorem measurable_translatePath (a : ℂ) : Measurable (translatePath a) :=
  (pathTranslateHomeomorph a).continuous.measurable

@[simp] theorem translatePath_shift (a : ℂ) (t : ℝ≥0) (w : JointPath) :
    translatePath a (shift t w) = shift t (translatePath a w) :=
  ContinuousMap.ext fun _ => rfl

private def translatedKernel (a : ℂ) : Kernel Lab JointPath :=
  (Pxy.map (translatePath a)).comap (CoupledTranslation.translate (-a)) (continuous_translate (-a)).measurable

private theorem translatedKernel_apply (a : ℂ) (q : Lab) :
    translatedKernel a q = (Pxy (CoupledTranslation.translate (-a) q)).map (translatePath a) := by
  rw [translatedKernel, Kernel.comap_apply, Kernel.map_apply _ (measurable_translatePath a)]

private theorem translatedKernel_apply_translate (a : ℂ) (q : Lab) :
    translatedKernel a (CoupledTranslation.translate a q) = (Pxy q).map (translatePath a) := by
  rw [translatedKernel_apply, translate_inverse]

private instance (a : ℂ) : IsMarkovKernel (translatedKernel a) := by
  let := Kernel.IsMarkovKernel.map Pxy (measurable_translatePath a)
  unfold translatedKernel
  infer_instance

private theorem translated_good (a : ℂ) {Y : Set Lab} (hY : good coupledForm Pxy Y) :
    good coupledForm (translatedKernel a) (CoupledTranslation.translate (-a) ⁻¹' Y) := by
  refine ⟨(continuous_translate (-a)).measurable hY.1, ?_, ?_⟩
  · rw [← preimage_compl, cap_translate, hY.2.1]
  · intro y hy
    rw [translatedKernel_apply]
    apply (pathTranslateHomeomorph a).toMeasurableEquiv.measurableEmbedding.ae_map_iff.mpr
    filter_upwards [hY.2.2 _ hy] with w hw
    constructor
    · change CoupledTranslation.translate a (ev 0 w) = y
      rw [hw.1]
      simpa only [neg_neg] using translate_inverse (-a) y
    · intro t
      change CoupledTranslation.translate (-a) (CoupledTranslation.translate a (ev t w)) ∈ Y
      rw [translate_inverse]
      exact hw.2 t

private theorem translated_wholeAt (a : ℂ) {q : Lab} {t : ℝ≥0}
    {A B : Set JointPath} (hA : MeasurableSet[past t] A) (hB : MeasurableSet B)
    (h : ∀ C : Set JointPath, MeasurableSet[past t] C →
      ∀ D : Set JointPath, MeasurableSet D →
        Pxy q (C ∩ shift t ⁻¹' D) = ∫⁻ w in C, Pxy (ev t w) D ∂(Pxy q)) :
    translatedKernel a (CoupledTranslation.translate a q) (A ∩ shift t ⁻¹' B) =
      ∫⁻ w in A, translatedKernel a (ev t w) B ∂(translatedKernel a (CoupledTranslation.translate a q)) := by
  have hev (s : ℝ≥0) : Measurable (ev (X := Lab) s) := ContinuousMap.measurable_eval s
  have hAr : MeasurableSet A := (iSup_le fun s : Iic t => (hev s.val).comap_le) A hA
  have hshift : Measurable (shift (X := Lab) t) :=
    (ContinuousMap.continuous_precomp
      (⟨fun s => t+s, continuous_const.add continuous_id⟩ : C(ℝ≥0, ℝ≥0))).measurable
  have hm := measurable_translatePath a
  have hpast := FiltrationTransportGeneric.raw_pullback ev ev (translatePath a)
    (continuous_translate a).measurable (fun _ _ => rfl) t hA
  have he : translatePath a ⁻¹' (A ∩ shift t ⁻¹' B) =
      translatePath a ⁻¹' A ∩ shift t ⁻¹' (translatePath a ⁻¹' B) := by
    ext w
    simp only [mem_preimage, mem_inter_iff, translatePath_shift]
  have hrow : Measurable (fun w => translatedKernel a (ev t w) B) :=
    ((translatedKernel a).measurable_coe hB).comp (hev t)
  rw [translatedKernel_apply_translate, Measure.map_apply hm (hAr.inter (hshift hB)), he,
    h _ hpast _ (hm hB), Measure.restrict_map hm hAr, lintegral_map hrow hm]
  apply lintegral_congr
  intro w
  change Pxy (ev t w) (translatePath a ⁻¹' B) = translatedKernel a (CoupledTranslation.translate a (ev t w)) B
  rw [translatedKernel_apply_translate, Measure.map_apply hm hB]

private theorem translated_act (a : ℂ) (t : ℝ≥0) {f : Lab → ℝ} (hf : Measurable f) :
    ClosedForm.act (pt (translatedKernel a) t) f ∘ CoupledTranslation.translate a =
      ClosedForm.act (pt Pxy t) (f ∘ CoupledTranslation.translate a) := by
  have hev : Measurable (ev (X := Lab) t) := ContinuousMap.measurable_eval t
  have htr := (continuous_translate a).measurable
  funext q
  simp only [Function.comp_apply, ClosedForm.act, pt, Kernel.map_apply _ hev,
    translatedKernel_apply_translate, Measure.map_map hev (measurable_translatePath a)]
  rw [show ev t ∘ translatePath a = CoupledTranslation.translate a ∘ ev t from rfl,
    ← Measure.map_map htr hev, integral_map htr.aemeasurable hf.aestronglyMeasurable]

private theorem pullValue_toLp (a : ℂ) (f : Lab → ℝ) (hf : MemLp f 2 M) :
    pullValue a (hf.toLp f) =
      (hf.comp_measurePreserving (measurePreserving_translate a)).toLp (f ∘ CoupledTranslation.translate a) := by
  apply Lp.ext
  exact ((pullValue_ae a (hf.toLp f)).trans
    ((measurePreserving_translate a).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)).trans
    (hf.comp_measurePreserving (measurePreserving_translate a)).coeFn_toLp.symm

private theorem translated_representsQC (a : ℂ) (t : ℝ≥0)
    (h : coupledForm.RepresentsQC (coupledForm.semigroup t) (pt Pxy t)) :
    coupledForm.RepresentsQC (coupledForm.semigroup t) (pt (translatedKernel a) t) := by
  intro f hf hb hL2
  apply (isQRep_translate_iff a _ (ClosedForm.measurable_act _ hf)).mpr
  rw [pull_semigroup, pullValue_toLp, translated_act a t hf]
  obtain ⟨C, hC⟩ := hb
  exact h (f ∘ CoupledTranslation.translate a) (hf.comp (continuous_translate a).measurable)
    ⟨C, fun q => hC (CoupledTranslation.translate a q)⟩ (hL2.comp_measurePreserving (measurePreserving_translate a))

private theorem translated_competitor (a : ℂ) (h : competitor coupledForm Pxy) :
    competitor coupledForm (translatedKernel a) := by
  obtain ⟨_, Y, hY, hQC, hWhole⟩ := h
  refine ⟨inferInstance, CoupledTranslation.translate (-a) ⁻¹' Y, translated_good a hY,
    fun t ht => translated_representsQC a t (hQC t ht), ?_⟩
  intro y hy t A hA B hB
  have he : CoupledTranslation.translate a (CoupledTranslation.translate (-a) y) = y := by
    simpa only [neg_neg] using translate_inverse (-a) y
  simpa only [he] using translated_wholeAt a hA hB (hWhole (CoupledTranslation.translate (-a) y) hy t)

/-- A fixed translation transports the entire coupled row on an (M)-full set. -/
theorem Pxy_translate_ae (hMarked : competitor TaggedForm.markedForm Qgin) (a : ℂ) :
    ∀ᵐ q ∂M, Pxy (CoupledTranslation.translate a q) = (Pxy q).map (translatePath a) := by
  let : SigmaFinite M := sigmaFinite_M
  have h := Pxy_competitor hMarked
  obtain ⟨Y, _, hY, hrows⟩ := exists_pathLaw_eq_sigmaFinite coupledForm coupledForm_isDirichlet h
    (translated_competitor a h)
  have hae : ∀ᵐ y ∂M, y ∈ Y := ae_iff.mpr (measure_zero_of_polar coupledForm hY)
  filter_upwards [(measurePreserving_translate a).quasiMeasurePreserving.ae hae] with q hq
  rw [← translatedKernel_apply_translate a q]
  exact hrows _ hq

/-- Subtract the initial tag from the tag path and retain the moving-frame residual. -/
def displacementPath (x : ℂ) (w : JointPath) : JointPath :=
  ⟨fun t => ((w t).1 - x, (w t).2),
    ((continuous_fst.comp w.continuous).sub continuous_const).prodMk
      (continuous_snd.comp w.continuous)⟩

def rootPath (w : JointPath) : JointPath := displacementPath (w 0).1 w

theorem measurable_rootPath : Measurable rootPath := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (((ContinuousMap.measurable_eval t).fst).sub (ContinuousMap.measurable_eval 0).fst).prodMk
    (ContinuousMap.measurable_eval t).snd

theorem rootPath_translatePath (a : ℂ) (w : JointPath) :
    rootPath (translatePath a w) = rootPath w := by
  apply ContinuousMap.ext
  intro t
  change ((w t).1 + a - ((w 0).1 + a), (w t).2) = ((w t).1 - (w 0).1, (w t).2)
  rw [add_sub_add_right_eq_sub]

def centerKernel : Kernel Lab JointPath := Pxy.map rootPath

theorem centerKernel_apply (q : Lab) : centerKernel q = (Pxy q).map rootPath :=
  Kernel.map_apply _ measurable_rootPath q

instance instCenterKernelMarkov : IsMarkovKernel centerKernel := Kernel.IsMarkovKernel.map Pxy measurable_rootPath

def tagWindow (B : Set ℂ) : Measure ℂ := (tagMeasure B)⁻¹ • tagMeasure.restrict B

instance instTagWindowSFinite (B : Set ℂ) : SFinite (tagWindow B) := by
  unfold tagWindow
  infer_instance

theorem tagWindow_absolutelyContinuous (B : Set ℂ) : tagWindow B ≪ tagMeasure :=
  Measure.restrict_le_self.absolutelyContinuous.smul_left _

def windowStarts (B : Set ℂ) : Kernel Conf Lab :=
  (Kernel.const Conf (tagWindow B)) ⊗ₖ Kernel.prodMkRight ℂ (Kernel.id : Kernel Conf Conf)

theorem windowStarts_apply (B : Set ℂ) (η : Conf) :
    windowStarts B η = (tagWindow B).map (fun x => (x, η)) := by
  ext A hA
  rw [windowStarts, Kernel.compProd_apply hA, Kernel.const_apply,
    Measure.map_apply measurable_prodMk_right hA]
  simp only [Kernel.prodMkRight_apply, Kernel.id_apply]
  rw [← lintegral_indicator_one (measurable_prodMk_right hA)]
  apply lintegral_congr
  intro x
  rw [Measure.dirac_apply' η (measurable_prodMk_left hA)]
  rfl

theorem tagMeasure_unitBall : tagMeasure (Metric.ball (0 : ℂ) 1) = 1 := by
  rw [tagMeasure, Measure.smul_apply, smul_eq_mul, GinibrePalm.volume_ball_one, one_div]
  exact GinibrePalm.ofReal_pi_inv_mul_ofReal_pi

instance instTagWindowUnitProbability : IsProbabilityMeasure (tagWindow (Metric.ball (0 : ℂ) 1)) where
  measure_univ := by simp [tagWindow, tagMeasure_unitBall, Measure.restrict_apply]

instance instWindowStartsUnitMarkov : IsMarkovKernel (windowStarts (Metric.ball (0 : ℂ) 1)) where
  isProbabilityMeasure η := by
    rw [windowStarts_apply]
    infer_instance

/-- The canonical mixture of centered rows over a normalized tag window. -/
def rootKernel : Kernel Conf JointPath :=
  centerKernel ∘ₖ windowStarts (Metric.ball (0 : ℂ) 1)

instance instRootKernelMarkov : IsMarkovKernel rootKernel := inferInstanceAs (IsMarkovKernel (_ ∘ₖ _))

theorem rootKernel_apply (η : Conf) {A : Set JointPath} (hA : MeasurableSet A) :
    rootKernel η A = ∫⁻ x, centerKernel (x, η) A ∂tagWindow (Metric.ball (0 : ℂ) 1) := by
  rw [rootKernel, Kernel.comp_apply' _ _ _ hA, windowStarts_apply,
    lintegral_map (centerKernel.measurable_coe hA) measurable_prodMk_right]

private theorem centerKernel_translate_ae (hMarked : competitor TaggedForm.markedForm Qgin) (a : ℂ) :
    ∀ᵐ q ∂M, centerKernel (CoupledTranslation.translate a q) = centerKernel q := by
  filter_upwards [Pxy_translate_ae hMarked a] with q hq
  rw [centerKernel_apply, centerKernel_apply, hq,
    Measure.map_map measurable_rootPath (measurable_translatePath a)]
  congr 1
  exact funext (rootPath_translatePath a)

private theorem tagMeasurePreserving_add_left (x : ℂ) :
    MeasurePreserving (fun a : ℂ => x + a) tagMeasure tagMeasure :=
  (measurePreserving_add_left volume x).smul_measure _

/-- The window mixture gives the centered row on one common full-measure set. -/
theorem ae_centerKernel_eq_rootKernel (hMarked : competitor TaggedForm.markedForm Qgin) :
    ∀ᵐ q ∂M, centerKernel q = rootKernel q.2 := by
  classical
  let C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet JointPath)
  let : Countable C := countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have hgen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace JointPath) :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  have hm (A : C) : MeasurableSet (A : Set JointPath) :=
    (congrArg (fun m => @MeasurableSet JointPath m A.val) hgen).mp
      (MeasurableSpace.measurableSet_generateFrom A.property)
  have hrow (A : C) : ∀ᵐ q ∂M, centerKernel q A = rootKernel q.2 A := by
    let F (q : Lab) := centerKernel q (A : Set JointPath)
    have hF : Measurable F := centerKernel.measurable_coe (hm A)
    have htrans : Measurable (fun p : ℂ × Lab => CoupledTranslation.translate p.1 p.2) :=
      ((measurable_snd.fst.add measurable_fst).prodMk measurable_snd.snd)
    have hset : MeasurableSet {p : ℂ × Lab | F (CoupledTranslation.translate p.1 p.2) = F p.2} :=
      measurableSet_eq_fun (hF.comp htrans) (hF.comp measurable_snd)
    have hj : ∀ᵐ a ∂tagMeasure, ∀ᵐ q ∂M, F (CoupledTranslation.translate a q) = F q :=
      Eventually.of_forall fun a => (centerKernel_translate_ae hMarked a).mono
        fun q hq => congrArg (fun m : Measure JointPath => m A) hq
    have hk : ∀ᵐ q ∂M, ∀ᵐ a ∂tagMeasure, F (CoupledTranslation.translate a q) = F q :=
      (Measure.ae_ae_comm hset).mp hj
    filter_upwards [hk] with q hq
    have hq' : ∀ᵐ x ∂tagMeasure, F (x, q.2) = F q := by
      have he (a : ℂ) : CoupledTranslation.translate a q = (q.1+a, q.2) := rfl
      simp only [he] at hq
      have hms : MeasurableSet {x : ℂ | F (x, q.2) = F q} :=
        measurableSet_eq_fun (hF.comp measurable_prodMk_right) measurable_const
      rwa [← (tagMeasurePreserving_add_left q.1).map_eq, ae_map_iff
        (tagMeasurePreserving_add_left q.1).measurable.aemeasurable hms]
    rw [rootKernel_apply q.2 (hm A)]
    change F q = ∫⁻ x, F (x, q.2) ∂tagWindow (Metric.ball (0 : ℂ) 1)
    have hwindow := (tagWindow_absolutelyContinuous (Metric.ball (0 : ℂ) 1)).ae_le hq'
    rw [lintegral_congr_ae hwindow, lintegral_const]
    simp
  filter_upwards [ae_all_iff.mpr hrow] with q hq
  apply ext_of_generate_finite C hgen.symm
  · exact fun A hA B hB _ => isSetAlgebra_generateSetAlgebra.inter_mem hA hB
  · exact fun A hA => hq ⟨A, hA⟩
  · simp

theorem ae_rootKernel_normal (hMarked : competitor TaggedForm.markedForm Qgin) :
    ∀ᵐ η ∂palmLaw, ∀ᵐ w ∂rootKernel η, w 0 = (0, η) := by
  have hnorm : ∀ᵐ q ∂M, ∀ᵐ v ∂centerKernel q, v 0 = (0, q.2) := by
    filter_upwards [ae_Pxy_normal hMarked] with q hq
    rw [centerKernel_apply]
    have hme : MeasurableSet {v : JointPath | v 0 = (0, q.2)} :=
      measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
    apply (ae_map_iff measurable_rootPath.aemeasurable hme).mpr
    filter_upwards [hq] with w hw
    change ((w 0).1 - (w 0).1, (w 0).2) = (0, q.2)
    simp [hw]
  have hEv : MeasurableSet {p : Lab × JointPath | p.2 0 = (0, p.1.2)} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd)
      (measurable_const.prodMk measurable_fst.snd)
  have htest : Measurable (fun q : Lab => centerKernel q {v | v 0 ≠ (0, q.2)}) :=
    Kernel.measurable_kernel_prodMk_left hEv.compl
  have hset : MeasurableSet {q : Lab | ∀ᵐ v ∂centerKernel q, v 0 = (0, q.2)} := by
    simp only [ae_iff]
    exact measurableSet_eq_fun htest measurable_const
  have hswap := (Measure.ae_ae_comm hset).mp ((Measure.ae_prod_iff_ae_ae hset).mp hnorm)
  filter_upwards [hswap] with η hη
  have hη' : ∀ᵐ x ∂tagWindow (Metric.ball (0 : ℂ) 1), ∀ᵐ w ∂centerKernel (x, η),
      w 0 = (0, η) := by
    exact (tagWindow_absolutelyContinuous _).ae_le hη
  have hm : MeasurableSet {v : JointPath | v 0 ≠ (0, η)} :=
    (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const).compl
  have hf : Measurable (fun x : ℂ => centerKernel (x, η) {v | v 0 ≠ (0, η)}) :=
    (centerKernel.measurable_coe hm).comp measurable_prodMk_right
  rw [ae_iff, rootKernel_apply η hm]
  exact (lintegral_eq_zero_iff hf).mpr (hη'.mono fun _ hv => ae_iff.mp hv)

/-- The D3 joint translation and rooted-row contract on the pinned coupled kernel. -/
def D3 : Prop :=
  IsMarkovKernel rootKernel ∧
    (∀ a : ℂ, ∀ᵐ q ∂M, Pxy (CoupledTranslation.translate a q) = (Pxy q).map (translatePath a)) ∧
    (∀ᵐ q ∂M, centerKernel q = rootKernel q.2) ∧
    (∀ᵐ η ∂palmLaw, ∀ᵐ w ∂rootKernel η, w 0 = (0, η))

theorem ginInf_jointTranslationCovariance_dep
    (hMarked : competitor TaggedForm.markedForm Qgin) : D3 :=
  ⟨inferInstance, Pxy_translate_ae hMarked, ae_centerKernel_eq_rootKernel hMarked,
    ae_rootKernel_normal hMarked⟩

end Ginibre.Dyn.JointCovariance
