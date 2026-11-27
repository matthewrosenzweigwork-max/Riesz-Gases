import Ginibre.Dyn.CoupledForm
import Ginibre.Dyn.MarkedLaw
import Ginibre.Dyn.NonCollision

/-! The ordinary coupled form in coordinates (5.1)–(5.3) of [Tagged].
The path transport uses the closed ordinary one-mark form. -/

noncomputable section

namespace Ginibre.Dyn.JointCoupledIdentification

open Filter MeasureTheory ProbabilityTheory Set
open Ginibre.ConfSpace Ginibre.Dirichlet
open DiffusionUniqueness (Path ev shift past pt good competitor)
open FiltrationTransportGeneric
open TaggedCore (Lab)
open CoupledCoordinates (I J M XH U0 I_J J_I continuous_I continuous_J measurable_I measurable_J
  measurePreserving_I)
open CoupledForm (coupledForm coupledForm_cap coupledForm_semigroup coupledForm_isQRep_iff)
open scoped NNReal

/-- Recenter the residual configuration about the current tag at every time. -/
def PI (w : Path Lab) : Path Lab := (⟨I, continuous_I⟩ : C(Lab, Lab)).comp w

/-- Undo the recentering at every time. -/
def PJ (w : Path Lab) : Path Lab := (⟨J, continuous_J⟩ : C(Lab, Lab)).comp w

@[simp] theorem PI_apply (w : Path Lab) (t : ℝ≥0) : PI w t = I (w t) := rfl

@[simp] theorem PJ_apply (w : Path Lab) (t : ℝ≥0) : PJ w t = J (w t) := rfl

@[simp] theorem PI_PJ (w : Path Lab) : PI (PJ w) = w := by
  apply ContinuousMap.ext
  intro t
  exact I_J _

@[simp] theorem PJ_PI (w : Path Lab) : PJ (PI w) = w := by
  apply ContinuousMap.ext
  intro t
  exact J_I _

/-- The state homeomorphism induces a homeomorphism for the compact-open path topology. -/
def pathHomeomorph : Path Lab ≃ₜ Path Lab where
  toFun := PI
  invFun := PJ
  left_inv := PJ_PI
  right_inv := PI_PJ
  continuous_toFun := ContinuousMap.continuous_postcomp ⟨I, continuous_I⟩
  continuous_invFun := ContinuousMap.continuous_postcomp ⟨J, continuous_J⟩

theorem measurable_PI : Measurable PI := pathHomeomorph.continuous_toFun.measurable

theorem measurable_PJ : Measurable PJ := pathHomeomorph.continuous_invFun.measurable

@[simp] theorem PI_shift (t : ℝ≥0) (w : Path Lab) : PI (shift t w) = shift t (PI w) := by
  exact ContinuousMap.ext fun _ => rfl

/-- Push the path row and pull its starting point back to the lab frame. -/
def transportLaw (L : Kernel Lab (Path Lab)) : Kernel Lab (Path Lab) :=
  (L.map PI).comap J measurable_J

theorem transportLaw_apply (L : Kernel Lab (Path Lab)) (y : Lab) :
    transportLaw L y = (L (J y)).map PI := by
  rw [transportLaw, Kernel.comap_apply, Kernel.map_apply _ measurable_PI]

@[simp] theorem transportLaw_apply_I (L : Kernel Lab (Path Lab)) (q : Lab) :
    transportLaw L (I q) = (L q).map PI := by
  rw [transportLaw_apply, J_I]

instance transportLaw_markov (L : Kernel Lab (Path Lab)) [IsMarkovKernel L] :
    IsMarkovKernel (transportLaw L) := by
  let := Kernel.IsMarkovKernel.map L measurable_PI
  unfold transportLaw
  infer_instance

theorem transportLaw_good (L : Kernel Lab (Path Lab)) {Y : Set Lab}
    (hY : good TaggedForm.markedForm L Y) : good coupledForm (transportLaw L) (J ⁻¹' Y) := by
  refine ⟨hY.1.preimage measurable_J, ?_, ?_⟩
  · rw [coupledForm_cap, ← Set.preimage_compl, Set.preimage_preimage]
    change TaggedForm.markedForm.cap ((J ∘ I) ⁻¹' Yᶜ) = 0
    rw [show J ∘ I = id from funext J_I, Set.preimage_id]
    exact hY.2.1
  · intro y hy
    rw [transportLaw_apply]
    apply (pathHomeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff).2
    filter_upwards [hY.2.2 (J y) hy] with w hw
    refine ⟨?_, fun t => ?_⟩
    · change I (ev 0 w) = y
      rw [hw.1, I_J]
    · change J (I (ev t w)) ∈ Y
      rw [J_I]
      exact hw.2 t

private theorem measurable_ev (t : ℝ≥0) : Measurable (ev (X := Lab) t) :=
  ContinuousMap.measurable_eval t

private theorem joint_ev : Measurable (Function.uncurry (ev (X := Lab))) :=
  (continuous_snd.eval continuous_fst).measurable

private theorem joint_shift : Measurable (Function.uncurry (shift (X := Lab))) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  exact joint_ev.comp ((measurable_fst.add_const s).prodMk measurable_snd)

private theorem past_le (t : ℝ≥0) : past (X := Lab) t ≤ ContinuousMap.measurableSpace :=
  iSup_le fun s : Iic t => (measurable_ev s.val).comap_le

theorem transportLaw_wholeAt (L : Kernel Lab (Path Lab)) {q : Lab} {t : ℝ≥0}
    {A B : Set (Path Lab)} (hA : MeasurableSet[past t] A) (hB : MeasurableSet B)
    (h : ∀ C : Set (Path Lab), MeasurableSet[past t] C →
      ∀ D : Set (Path Lab), MeasurableSet D →
        L q (C ∩ shift t ⁻¹' D) = ∫⁻ w in C, L (ev t w) D ∂(L q)) :
    transportLaw L (I q) (A ∩ shift t ⁻¹' B) =
      ∫⁻ w in A, transportLaw L (ev t w) B ∂(transportLaw L (I q)) := by
  have hAr : MeasurableSet A := past_le t A hA
  have hshift : Measurable (shift (X := Lab) t) :=
    joint_shift.comp (measurable_const.prodMk measurable_id)
  have hpast := raw_pullback ev ev PI measurable_I (fun _ _ => rfl) t hA
  have he : PI ⁻¹' (A ∩ shift t ⁻¹' B) = PI ⁻¹' A ∩ shift t ⁻¹' (PI ⁻¹' B) := by
    ext w
    simp only [mem_preimage, mem_inter_iff, PI_shift]
  have hrow : Measurable (fun w => transportLaw L (ev t w) B) :=
    ((transportLaw L).measurable_coe hB).comp (measurable_ev t)
  rw [transportLaw_apply_I, Measure.map_apply measurable_PI (hAr.inter (hshift hB)), he,
    h _ hpast _ (measurable_PI hB), Measure.restrict_map measurable_PI hAr,
    lintegral_map hrow measurable_PI]
  apply lintegral_congr
  intro w
  change L (ev t w) (PI ⁻¹' B) = transportLaw L (I (ev t w)) B
  rw [transportLaw_apply_I, Measure.map_apply measurable_PI hB]

theorem transportLaw_act (L : Kernel Lab (Path Lab)) (t : ℝ≥0)
    {f : Lab → ℝ} (hf : Measurable f) :
    ClosedForm.act (pt (transportLaw L) t) f ∘ I =
      ClosedForm.act (pt L t) (f ∘ I) := by
  funext q
  simp only [Function.comp_apply, ClosedForm.act, pt, Kernel.map_apply _ (measurable_ev t),
    transportLaw_apply_I, Measure.map_map (measurable_ev t) measurable_PI]
  rw [show ev t ∘ PI = I ∘ ev t from rfl, ← Measure.map_map measurable_I (measurable_ev t),
    integral_map measurable_I.aemeasurable hf.aestronglyMeasurable]

private theorem U0_toLp (f : Lab → ℝ) (hf : MemLp f 2 M) :
    U0 (hf.toLp f) = (hf.comp_measurePreserving measurePreserving_I).toLp (f ∘ I) := by
  apply Lp.ext
  exact ((Lp.coeFn_compMeasurePreserving (hf.toLp f) measurePreserving_I).trans
    (measurePreserving_I.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)).trans
    (hf.comp_measurePreserving measurePreserving_I).coeFn_toLp.symm

theorem transportLaw_representsQC (L : Kernel Lab (Path Lab)) (t : ℝ≥0)
    (hL : TaggedForm.markedForm.RepresentsQC (TaggedForm.markedForm.semigroup t) (pt L t)) :
    coupledForm.RepresentsQC (coupledForm.semigroup t) (pt (transportLaw L) t) := by
  intro f hf hb hL2
  apply (coupledForm_isQRep_iff _ (ClosedForm.measurable_act _ hf)).mpr
  rw [coupledForm_semigroup, U0_toLp, transportLaw_act L t hf]
  obtain ⟨C, hC⟩ := hb
  exact hL (f ∘ I) (hf.comp measurable_I) ⟨C, fun q => hC (I q)⟩
    (hL2.comp_measurePreserving measurePreserving_I)

/-- Transport every clause of the continuous-path competitor contract. -/
theorem transport_competitor (L : Kernel Lab (Path Lab))
    (hL : competitor TaggedForm.markedForm L) : competitor coupledForm (transportLaw L) := by
  obtain ⟨hMarkov, Y, hY, hQC, hWhole⟩ := hL
  let := hMarkov
  refine ⟨inferInstance, J ⁻¹' Y, transportLaw_good L hY,
    fun t ht => transportLaw_representsQC L t (hQC t ht), ?_⟩
  intro y hy t A hA B hB
  rw [← I_J y]
  exact transportLaw_wholeAt L hA hB (hWhole (J y) hy t)

private theorem transport_fixed (L : Kernel Lab (Path Lab))
    (hL : GinConfFiltration.CanonicalHunt L) (v : ProbabilityMeasure Lab) :
    let Q := (v : Measure Lab).bind (transportLaw L)
    (GinConfFiltration.fixed Q).IsRightContinuous ∧
      Whole Q (transportLaw L) ev shift (GinConfFiltration.fixed Q) := by
  let v' := v.map J
  have hs : MeasurePreserving I (v' : Measure Lab) (v : Measure Lab) := by
    refine ⟨measurable_I, ?_⟩
    change ((v : Measure Lab).map J).map I = v
    rw [Measure.map_map measurable_I measurable_J, show I ∘ J = id from funext I_J,
      Measure.map_id]
  let P := (v' : Measure Lab).bind L
  let Q := (v : Measure Lab).bind (transportLaw L)
  have hp : MeasurePreserving PI P Q :=
    preserving_mix hs measurable_PI L (transportLaw L)
      (Eventually.of_forall fun q => (transportLaw_apply_I L q).symm)
  have hj : MeasurePreserving PJ Q P := by
    refine ⟨measurable_PJ, ?_⟩
    rw [← hp.map_eq, Measure.map_map measurable_PJ measurable_PI,
      show PJ ∘ PI = id from funext PJ_PI, Measure.map_id]
  obtain ⟨F, hF, hrc, hw⟩ := hL.1 v'
  have he : F = GinConfFiltration.fixed P := Filtration.ext (funext hF)
  subst F
  change (GinConfFiltration.fixed Q).IsRightContinuous ∧
    Whole Q (transportLaw L) ev shift (GinConfFiltration.fixed Q)
  refine ⟨?_, ?_⟩
  · apply rightContinuous_of_preimage PI _ hrc
    intro t A
    exact completed_preimage_iff
      (completed_history_pullback hp ev ev measurable_I (fun _ => EventuallyEq.rfl) t)
      (completed_history_pullback hj ev ev measurable_J (fun _ => EventuallyEq.rfl) t)
      (Eventually.of_forall PI_PJ) A
  · exact whole_fixedHistory_map hp L (transportLaw L) ev measurable_ev ev joint_ev
      shift shift joint_shift measurable_I (fun _ => EventuallyEq.rfl)
      (Eventually.of_forall fun w t => PI_shift t w)
      (Eventually.of_forall fun w t => (transportLaw_apply_I L (ev t w)).symm) hw

/-- Transport the completed filtrations and their whole-future stopped identities. -/
theorem transport_canonicalHunt (L : Kernel Lab (Path Lab))
    (hL : GinConfFiltration.CanonicalHunt L) :
    GinConfFiltration.CanonicalHunt (transportLaw L) := by
  obtain ⟨hr, hw⟩ := universalHistory_laws
    (fun v : ProbabilityMeasure Lab => (v : Measure Lab).bind (transportLaw L))
    (transportLaw L) ev measurable_ev shift
    (fun v => (transport_fixed L hL v).1) (fun v => (transport_fixed L hL v).2)
  exact ⟨fun v => ⟨GinConfFiltration.fixed ((v : Measure Lab).bind (transportLaw L)),
    fun _ => rfl, transport_fixed L hL v⟩,
    ⟨GinConfFiltration.universal (transportLaw L), fun _ => rfl, hr, hw⟩⟩

open MarkedLaw (Q startSet kappa tagMap atomLab)
open AtomBranches (WNE «continue?»)
open UnmarkedCore (mu)
open GinConfKernel (P)

theorem wne_eq_one : (mu.bind P) WNE = 1 := NonCollision.equilibrium_WNE_eq_one

/-- The coupled path kernel from the existing marked lift of the dB3 kernel. -/
def Pxy : Kernel Lab (Path Lab) := transportLaw (Q wne_eq_one)

instance Pxy_markov : IsMarkovKernel Pxy := inferInstanceAs (IsMarkovKernel (transportLaw _))

theorem Pxy_canonicalHunt : GinConfFiltration.CanonicalHunt Pxy :=
  transport_canonicalHunt _ (MarkedLaw.canonicalHunt_Q wne_eq_one)

/-- Equation (5.3): at each physical start, recenter the tracked marked path. -/
theorem Pxy_apply_physical {q : Lab} (hq : q ∈ kappa ⁻¹' startSet wne_eq_one) :
    Pxy (I q) = (P (kappa q)).map (PI ∘ tagMap q) := by
  rw [Pxy, transportLaw_apply_I, MarkedLaw.Q_apply wne_eq_one hq,
    Measure.map_map measurable_PI (MarkedLaw.measurable_tagMap_at q)]

/-- The counted start is obtained by erasing one occurrence at the chosen point. -/
theorem Pxy_counted_from_row :
    ∀ᵐ ξ ∂mu, ξ ∈ startSet wne_eq_one ∧ ∀ x : ℂ, 1 ≤ ξ.toMeasure {x} →
      Pxy (I (atomLab ξ x)) = (P ξ).map (PI ∘ tagMap (atomLab ξ x)) := by
  filter_upwards [MarkedLaw.counted_from_row wne_eq_one] with ξ hξ
  refine ⟨hξ.1, fun x hx => ?_⟩
  rw [Pxy, transportLaw_apply_I, hξ.2 x hx,
    Measure.map_map measurable_PI (MarkedLaw.measurable_tagMap_at (atomLab ξ x))]

/-- The lifted path tracks the chosen occurrence, erases it, and recenters the remainder. -/
theorem ae_coupledTaggedPath {q : Lab} (hq : q ∈ kappa ⁻¹' startSet wne_eq_one) :
    ∀ᵐ w ∂(P (kappa q)),
      let v := PI (tagMap q w)
      ev 0 v = I q ∧ ∀ t,
        «continue?» w 0 t q.1 = some (v t).1 ∧
          (v t).2 = GinibrePalm.shift (-(v t).1) (Campbell.eraseAt (w t) (v t).1) ∧
          kappa (J (v t)) = w t := by
  filter_upwards [MarkedLaw.ae_taggedPath wne_eq_one hq] with w hw
  refine ⟨congrArg I hw.1, fun t => ?_⟩
  obtain ⟨htrack, herase, hrecover⟩ := hw.2 t
  rw [PI_apply, J_I]
  exact ⟨htrack, congrArg (GinibrePalm.shift (-(tagMap q w t).1)) herase, hrecover⟩

/-- The repaired dD1 path contract for the fixed coupled form and fixed marked lift. -/
def pathTarget : Prop :=
  competitor coupledForm Pxy ∧ GinConfFiltration.CanonicalHunt Pxy ∧
    (∀ q ∈ kappa ⁻¹' startSet wne_eq_one, Pxy (I q) = (P (kappa q)).map (PI ∘ tagMap q)) ∧
    ∀ᵐ ξ ∂mu, ξ ∈ startSet wne_eq_one ∧ ∀ x : ℂ, 1 ≤ ξ.toMeasure {x} →
      Pxy (I (atomLab ξ x)) = (P ξ).map (PI ∘ tagMap (atomLab ξ x))

/-- The remaining input is the one-mark competitor theorem for the actual dC3 lift. -/
theorem ginInf_coupled_pathTarget_of_markedCompetitor
    (hMarked : competitor TaggedForm.markedForm (Q wne_eq_one)) : pathTarget :=
  ⟨transport_competitor _ hMarked, Pxy_canonicalHunt, fun _ => Pxy_apply_physical,
    Pxy_counted_from_row⟩

end Ginibre.Dyn.JointCoupledIdentification
