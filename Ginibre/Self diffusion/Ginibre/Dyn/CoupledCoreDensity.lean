import Ginibre.Dyn.CoupledCore
import Ginibre.Dyn.LocalTensorApprox
import Ginibre.Dyn.MarkedWindowBounds

/-! Form-norm approximation of sheared one-tag trials by local tensors. -/

noncomputable section

namespace Ginibre.Dyn.CoupledCoreDensity

open MeasureTheory ProbabilityTheory Set Filter Function
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core Ginibre.Static GinibrePalm
open Ginibre.Dyn.TaggedCore Ginibre.Dyn.CoupledCoordinates Ginibre.Dyn.CoupledCore
open Ginibre.Dyn.LocalTensorApprox
open scoped ContDiff ENNReal Topology CompactlySupported

/-- The tag displacement and common residual displacement in the same germ.
The parameter is zero in the lab coordinates and minus one in the coupled coordinates. -/
def tagStep (c : ℝ) (q : Lab) (a : ℂ) : Lab := (q.1 + a, shift (c • a) q.2)

def physicalTag (c : ℝ) (H : Lab → ℝ) (q : Lab) : ℂ :=
  gradient (fun a => H (tagStep c q a)) 0

@[simp] theorem tagStep_zero (c : ℝ) (q : Lab) : tagStep c q 0 = q := by simp [tagStep, shift_zero]

theorem physicalTag_lab (H : Lab → ℝ) : physicalTag 0 H = tagGrad H := by
  funext q
  simp [physicalTag, tagStep, tagGrad, shift_zero]

theorem physicalTag_coupled {H : Lab → ℝ} (hH : H ∈ LabTensor) :
    physicalTag (-1) H = G H := by
  funext q
  have e (a : ℂ) : I ((J q).1 + a, (J q).2) = tagStep (-1) q a := by
    rcases q with ⟨x, ξ⟩
    simp [tagStep, J, recentre, shift_shift, add_comm]
  have hh := tagGrad_pull_recentre hH (J q)
  simpa only [physicalTag,tagGrad, Function.comp_apply, e, I_J] using hh

/-- Smooth finite sectors, uniform residual locality on bounded tag windows,
and one compact support in the tag variable. -/
structure JointLocal (H : Lab → ℝ) : Prop where
  measurable : Measurable H
  smooth : ∀ n, ContDiff ℝ ∞ (chartRep (fun x η => H (x,η)) n)
  localOn : ∀ S : ℝ, ∃ R : ℝ, ∀ x : ℂ, ‖x‖ ≤ S → IsLocal R (fun η => H (x,η))
  compactTag : ∃ K : Set ℂ, IsCompact K ∧ ∀ q : Lab, q.1 ∉ K → H q = 0

private theorem restrict_shift_eq {R B : ℝ} {a : ℂ} (hRB : R + ‖a‖ ≤ B)
    {ξ η : Conf} (h : ξ.toMeasure.restrict (Metric.ball 0 B) =
      η.toMeasure.restrict (Metric.ball 0 B)) :
    (shift a ξ).toMeasure.restrict (Metric.ball 0 R) =
      (shift a η).toMeasure.restrict (Metric.ball 0 R) := by
  ext s hs
  have he : ((fun z : ℂ => z + a) ⁻¹' (s ∩ Metric.ball 0 R)) ⊆ Metric.ball 0 B := by
    intro z hz
    have hz' : ‖z+a‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖z‖ = ‖(z+a)-a‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖z+a‖+‖a‖ := norm_sub_le _ _
      _ < B := (add_lt_add_of_lt_of_le hz' le_rfl).trans_le hRB
  have hm : MeasurableSet ((fun z : ℂ => z + a) ⁻¹' (s ∩ Metric.ball 0 R)) :=
    measurable_add_const a (hs.inter measurableSet_ball)
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, shift_toMeasure, shift_toMeasure,
    Measure.map_apply (measurable_add_const a) (hs.inter measurableSet_ball),
    Measure.map_apply (measurable_add_const a) (hs.inter measurableSet_ball)]
  have heq := congrArg (fun μ : Measure ℂ => μ ((fun z => z + a) ⁻¹' (s ∩ Metric.ball 0 R))) h
  simpa only [Measure.restrict_apply hm, inter_eq_left.mpr he] using heq

private theorem local_shear {R S : ℝ} {g : Conf → ℝ} (hg : IsLocal R g)
    {a : ℂ} (ha : ‖a‖ ≤ S) : IsLocal (R + S) (fun ξ => g (shift a ξ)) :=
  fun _ _ h => hg _ _ (restrict_shift_eq (add_le_add le_rfl ha) h)

private def shear (s : ℝ) (q : Lab) : Lab := (q.1, shift (s • q.1) q.2)

private theorem shear_neg_one : shear (-1) = I := by
  funext q
  simp [shear, recentre]

private theorem shear_one : shear 1 = J := by
  funext q
  simp [shear, J]

private theorem shear_zero : shear 0 = id := by
  funext q
  simp [shear,shift_zero]

/-- A finite tensor sum remains smooth and uniformly local on bounded windows
after a simultaneous shear of its residual coordinate. -/
theorem jointLocal_shear (s : ℝ) {F : Lab → ℝ} (hF : F ∈ LabTensor) :
    JointLocal (F ∘ shear s) := by
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨φ, g, hφ, hc, hg, rfl⟩ := h
    refine ⟨?_, ?_, ?_, ⟨tsupport φ,hc,?_⟩⟩
    · exact (hφ.continuous.measurable.comp measurable_fst).mul
        (hg.1.comp (measurable_shiftPair.comp ((measurable_fst.const_smul s).prodMk measurable_snd)))
    · intro n
      have ht : ContDiff ℝ ∞ (fun q : Chart n => fun j => q.2 j + s • q.1) :=
        contDiff_pi.mpr fun j => ((contDiff_apply ℝ ℂ j).comp contDiff_snd).add
          (contDiff_fst.const_smul s)
      have e : chartRep (fun x η => ((fun p => φ p.1 * g p.2) ∘ shear s) (x,η)) n =
          (fun q : Chart n => φ q.1 * g (ofTuple (fun j => q.2 j + s • q.1))) := by
        funext q
        simp [chartRep, shear, shift_ofTuple]
      rw [e]
      exact (hφ.comp contDiff_fst).mul ((hg.2.2 n).comp ht)
    · obtain ⟨R,hR⟩ := hg.2.1
      intro S
      refine ⟨R + ‖s‖ * S, fun x hx ξ η he => ?_⟩
      have hlocal := local_shear hR (show ‖s • x‖ ≤ ‖s‖ * S by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg s))
      exact congrArg (φ x * ·) (hlocal ξ η he)
    · intro q hq
      simp [shear, image_eq_zero_of_notMem_tsupport hq]
  | zero =>
    exact ⟨measurable_const, fun _ => contDiff_const, fun _ => ⟨0, fun _ _ _ _ _ => rfl⟩,
      ⟨∅, isCompact_empty, fun _ _ => rfl⟩⟩
  | add F G _ _ hF hG =>
    obtain ⟨K,hK,hFK⟩ := hF.compactTag
    obtain ⟨L,hL,hGL⟩ := hG.compactTag
    refine ⟨hF.measurable.add hG.measurable,fun n => (hF.smooth n).add (hG.smooth n),
      ?_,⟨K ∪ L,hK.union hL,?_⟩⟩
    · intro S
      obtain ⟨R,hR⟩ := hF.localOn S
      obtain ⟨T,hT⟩ := hG.localOn S
      exact ⟨max R T, fun x hx ξ η he => congrArg₂ (· + ·)
        ((hR x hx).mono (le_max_left _ _) ξ η he)
        ((hT x hx).mono (le_max_right _ _) ξ η he)⟩
    · intro q hq
      change (F ∘ shear s) q + (G ∘ shear s) q = 0
      rw [hFK q (fun h => hq (Or.inl h)),hGL q (fun h => hq (Or.inr h)),add_zero]
  | smul c F _ hF =>
    obtain ⟨K,hK,hFK⟩ := hF.compactTag
    refine ⟨hF.measurable.const_smul c,fun n => (hF.smooth n).const_smul c, ?_,⟨K,hK,?_⟩⟩
    · intro S
      obtain ⟨R,hR⟩ := hF.localOn S
      exact ⟨R,fun x hx ξ η he => congrArg (c • ·) (hR x hx ξ η he)⟩
    · intro q hq
      change c • (F ∘ shear s) q = 0
      rw [hFK q hq,smul_zero]

theorem jointLocal_pull {F : Lab → ℝ} (hF : F ∈ LabTensor) : JointLocal (F ∘ I) :=
  shear_neg_one ▸ jointLocal_shear (-1) hF

theorem jointLocal_push {F : Lab → ℝ} (hF : F ∈ LabTensor) : JointLocal (F ∘ J) :=
  shear_one ▸ jointLocal_shear 1 hF

private theorem JointLocal.comp {H : Lab → ℝ} (hH : JointLocal H) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hzero : χ 0 = 0) : JointLocal (χ ∘ H) := by
  obtain ⟨K,hK,hHK⟩ := hH.compactTag
  refine ⟨hχ.continuous.measurable.comp hH.measurable,fun n => hχ.comp (hH.smooth n),?_,
    ⟨K,hK,fun q hq => by rw [Function.comp_apply,hHK q hq,hzero]⟩⟩
  intro S
  obtain ⟨R,hR⟩ := hH.localOn S
  exact ⟨R,fun x hx ξ η he => congrArg χ (hR x hx ξ η he)⟩

@[simp] private theorem clip_zero (b : ℕ) : tanhClip.χ b 0 = 0 := by
  change ((b : ℝ) + 1) * Real.tanh (0 / ((b : ℝ) + 1)) = 0
  simp

theorem jointLocal_clip {H : Lab → ℝ} (hH : JointLocal H) (b : ℕ) :
    JointLocal (tanhClip.χ b ∘ H) := hH.comp (contDiff_tanhClip b) (clip_zero b)


theorem physicalTag_push {F : Lab → ℝ} (hF : F ∈ LabTensor) :
    physicalTag (-1) (F ∘ J) = G (F ∘ J) := by
  rw [(push_unrecentre_gradients hF).1]
  funext q
  have e (a : ℂ) : J (tagStep (-1) q a) = ((J q).1+a,(J q).2) := by
    rcases q with ⟨x,ξ⟩
    simp [J,tagStep,shift_shift]
  simp [physicalTag,tagGrad,e]

open private move_restrict_eq_tuple mem_window_of_tuple kin_move_toMeasure
  from Ginibre.Core.CoreSum

private def direction (c : ℝ) (n : ℕ) : ℂ →L[ℝ] Chart n :=
  (ContinuousLinearMap.id ℝ ℂ).prod
    (ContinuousLinearMap.pi fun _ => c • ContinuousLinearMap.id ℝ ℂ)

private def slot (n : ℕ) (j : Fin n) : ℂ →L[ℝ] Chart n :=
  (0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℂ) j)

private theorem gradient_chart {n : ℕ} {f : Chart n → ℝ} {p : Chart n}
    (hf : DifferentiableAt ℝ f p) (d : ℂ →L[ℝ] Chart n) {g : ℂ → ℝ}
    (he : g =ᶠ[𝓝 0] fun a => f (p + d a)) :
    HasGradientAt g ((InnerProductSpace.toDual ℝ ℂ).symm ((fderiv ℝ f p).comp d)) 0 := by
  have h : HasFDerivAt f (fderiv ℝ f p) (p + d 0) := by
    simpa only [map_zero, add_zero] using hf.hasFDerivAt
  exact ((h.comp 0 (d.hasFDerivAt.const_add p)).congr_of_eventuallyEq he).hasGradientAt

private theorem restrict_eq_smaller {ξ η : Conf} {R B : ℝ} (hRB : R ≤ B)
    (h : ξ.toMeasure.restrict (Metric.ball 0 B) = η.toMeasure.restrict (Metric.ball 0 B)) :
    ξ.toMeasure.restrict (Metric.ball 0 R) = η.toMeasure.restrict (Metric.ball 0 R) := by
  have he := congrArg (fun μ : Measure ℂ => μ.restrict (Metric.ball 0 R)) h
  simpa only [Measure.restrict_restrict_of_subset (Metric.ball_subset_ball hRB)] using he

/-- A single buffered tuple computes the genuine tag derivative. It can be
used for both the pure and the coupled tag directions. -/
theorem hasGradientAt_physicalTag_chart {H : Lab → ℝ} (hH : JointLocal H)
    {R B S : ℝ} {q : Lab} (hq : ‖q.1‖ < S)
    (hlocal : ∀ x : ℂ, ‖x‖ ≤ S → IsLocal R (fun η => H (x,η)))
    (hRB : R < B) (c : ℝ) {n : ℕ} {w : Fin n → ℂ}
    (hw : q.2.toMeasure.restrict (Metric.ball 0 B) = (ofTuple w).toMeasure) :
    HasGradientAt (fun a => H (tagStep c q a))
      ((InnerProductSpace.toDual ℝ ℂ).symm
        ((fderiv ℝ (chartRep (fun x η => H (x,η)) n) (q.1,w)).comp (direction c n))) 0 := by
  apply gradient_chart ((hH.smooth n).differentiable (by simp) (q.1,w))
  have htag : ∀ᶠ a : ℂ in 𝓝 0, ‖q.1 + a‖ < S := by
    have hc : ContinuousAt (fun a : ℂ => ‖q.1+a‖) 0 :=
      (continuous_const.add continuous_id).norm.continuousAt
    exact hc.eventually_lt (continuousAt_const (y := S)) (by simpa using hq)
  have hres : ∀ᶠ a : ℂ in 𝓝 0, R + ‖c • a‖ < B := by
    have hc : ContinuousAt (fun a : ℂ => R + ‖c • a‖) 0 :=
      (continuous_const.add (continuous_const_smul c).norm).continuousAt
    exact hc.eventually_lt (continuousAt_const (y := B)) (by simpa using hRB)
  filter_upwards [htag,hres] with a ha hb
  have hrest := congrArg (fun μ : Measure ℂ => μ.restrict (Metric.ball 0 B)) hw
  rw [Measure.restrict_restrict_of_subset Subset.rfl] at hrest
  have he := hlocal (q.1 + a) ha.le _ _
    (restrict_shift_eq (ξ := q.2) (η := ofTuple w) hb.le hrest)
  change H (q.1+a,shift (c • a) q.2) = H (q.1+a,ofTuple (fun i => w i + c • a))
  simpa only [shift_ofTuple] using he

/-- At a tuple slot the physical move changes exactly that occurrence. -/
theorem hasGradientAt_other_chart {H : Lab → ℝ} (hH : JointLocal H)
    {R B : ℝ} {q : Lab} (hlocal : IsLocal R (fun η => H (q.1,η)))
    (hRB : R ≤ B) {n : ℕ} {w : Fin n → ℂ}
    (hw : q.2.toMeasure.restrict (Metric.ball 0 B) = (ofTuple w).toMeasure) (j : Fin n) :
    HasGradientAt (fun a => H (q.1, GinInst.kin.move (q.2,w j) a))
      ((InnerProductSpace.toDual ℝ ℂ).symm
        ((fderiv ℝ (chartRep (fun x η => H (x,η)) n) (q.1,w)).comp (slot n j))) 0 := by
  apply gradient_chart ((hH.smooth n).differentiable (by simp) (q.1,w))
  apply Eventually.of_forall
  intro a
  have he := hlocal _ _
    (restrict_eq_smaller hRB (move_restrict_eq_tuple (by simpa [ofTuple_toMeasure] using hw) j a))
  simpa [slot,chartRep,ContinuousLinearMap.single_apply] using he

private theorem other_const_outside {H : Lab → ℝ} {q : Lab} {z : ℂ} {R B : ℝ}
    (hlocal : IsLocal R (fun η => H (q.1,η))) (hRB : R < B)
    (hz : 1 ≤ q.2.toMeasure {z}) (hout : z ∉ Metric.ball 0 B) :
    (fun a => H (q.1, GinInst.kin.move (q.2,z) a)) =ᶠ[𝓝 (0 : ℂ)] fun _ => H q := by
  classical
  have hzR : z ∉ Metric.ball 0 R := fun h => hout (Metric.ball_subset_ball hRB.le h)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (sub_pos.mpr hRB)] with a ha
  have haz : z+a ∉ Metric.ball 0 R := by
    intro hza
    apply hout
    rw [Metric.mem_ball, dist_zero_right] at ha hza ⊢
    calc
      ‖z‖ = ‖(z+a)-a‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖z+a‖+‖a‖ := norm_sub_le _ _
      _ < B := by linarith
  apply hlocal
  rw [kin_move_toMeasure]
  conv_rhs => rw [eraseAt_add q.2 z hz]
  rw [Measure.restrict_add, Measure.restrict_add, restrict_dirac, restrict_dirac,
    ite_eq_right haz, ite_eq_right hzR, add_zero]

private theorem exists_index_of_atom {ξ : Conf} {B : Set ℂ} {n : ℕ} {w : Fin n → ℂ}
    {z : ℂ} (hw : ξ.toMeasure.restrict B = (ofTuple w).toMeasure)
    (hz : 1 ≤ ξ.toMeasure {z}) (hzB : z ∈ B) : ∃ j, w j = z := by
  classical
  have hcnt : 1 ≤ Ginibre.Finite.conf w {z} := by
    rwa [← ofTuple_toMeasure, ← hw, Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (singleton_subset_iff.mpr hzB)]
  rw [conf_apply_eq_card w (measurableSet_singleton _)] at hcnt
  have hp : 0 < (Finset.univ.filter fun j => w j ∈ ({z} : Set ℂ)).card := by
    exact_mod_cast (zero_lt_one.trans_le hcnt)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hp
  exact ⟨j,by simpa using (Finset.mem_filter.mp hj).2⟩

theorem differentiable_tag {H : Lab → ℝ} (hH : JointLocal H) (c : ℝ) (q : Lab) :
    DifferentiableAt ℝ (fun a => H (tagStep c q a)) 0 := by
  obtain ⟨R,hR⟩ := hH.localOn (‖q.1‖ + 1)
  obtain ⟨n,w,hw⟩ := exists_tuple_restrict q.2 0 (R+1)
  exact (hasGradientAt_physicalTag_chart hH (lt_add_one _) hR (lt_add_one _) c
    (hw.trans (ofTuple_toMeasure (x := w)).symm)).differentiableAt

theorem differentiable_other {H : Lab → ℝ} (hH : JointLocal H) (q : PointedLab)
    (hz : 1 ≤ q.1.2.toMeasure {q.2}) :
    DifferentiableAt ℝ (fun a => H (q.1.1,GinInst.kin.move (q.1.2,q.2) a)) 0 := by
  obtain ⟨R,hR⟩ := hH.localOn ‖q.1.1‖
  have hloc := hR q.1.1 le_rfl
  by_cases hq : q.2 ∈ Metric.ball 0 (R+1)
  · obtain ⟨n,w,hw⟩ := exists_tuple_restrict q.1.2 0 (R+1)
    have hw' := hw.trans (ofTuple_toMeasure (x := w)).symm
    obtain ⟨j,hj⟩ := exists_index_of_atom hw' hz hq
    simpa only [hj] using
      (hasGradientAt_other_chart hH hloc (le_add_of_nonneg_right (by norm_num)) hw' j).differentiableAt
  · exact (differentiableAt_const (H q.1)).congr_of_eventuallyEq
      (other_const_outside hloc (lt_add_one _) hz hq)


/-- The raw finite-energy filter over a base measure and its pointed law. -/
structure GraphFields (c : ℝ) (μ : Measure Lab) (μs : Measure PointedLab)
    (H : Lab → ℝ) : Prop where
  val : MemLp H 2 μ
  tag : MemLp (physicalTag c H) 2 μ
  other : MemLp (otherGrad H) 2 μs

/-- Use the actual derivative L² classes of a test. -/
def GraphFields.triple {c : ℝ} {μ : Measure Lab} {μs : Measure PointedLab} {H : Lab → ℝ}
    (h : GraphFields c μ μs H) : Lp ℝ 2 μ × (Lp ℂ 2 μ × Lp ℂ 2 μs) :=
  (h.val.toLp H, h.tag.toLp (physicalTag c H), h.other.toLp (otherGrad H))

private theorem memLp_value_clip {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {H : A → ℝ} (h : MemLp H 2 μ) (b : ℕ) : MemLp (tanhClip.χ b ∘ H) 2 μ := by
  refine h.of_le ((tanhClip.continuous b).comp_aestronglyMeasurable h.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  simpa only [Function.comp_apply,Real.norm_eq_abs] using tanhClip.abs_le b (H x)

private theorem tendsto_value_clip {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {H : A → ℝ} (h : MemLp H 2 μ) :
    Tendsto (fun b => (memLp_value_clip h b).toLp (tanhClip.χ b ∘ H)) atTop (𝓝 (h.toLp H)) := by
  apply tendsto_toLp_of_dominated (hh := h.const_smul (2 : ℝ))
  · intro b
    exact Eventually.of_forall fun x => by
      simp only [Function.comp_apply,Pi.smul_apply,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), two_mul]
      exact (abs_sub _ _).trans (add_le_add (tanhClip.abs_le b (H x)) le_rfl)
  · exact Eventually.of_forall fun x => tanhClip.tendsto_val (H x)

private theorem memLp_vector_clip {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {H : A → ℝ} {v : A → ℂ} (hH : Measurable H) (hv : MemLp v 2 μ) (b : ℕ) :
    MemLp (fun x => tanhClip.χ' b (H x) • v x) 2 μ :=
  memLp_smul_of_le_one hv ((tanhClip.continuous_deriv b).measurable.comp hH).aestronglyMeasurable
    (fun x => tanhClip.deriv_nonneg b (H x)) (fun x => tanhClip.deriv_le_one b (H x))

private theorem tendsto_vector_clip {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {H : A → ℝ} {v : A → ℂ} (hH : Measurable H) (hv : MemLp v 2 μ) :
    Tendsto (fun b => (memLp_vector_clip hH hv b).toLp (fun x => tanhClip.χ' b (H x) • v x))
      atTop (𝓝 (hv.toLp v)) := by
  apply tendsto_toLp_of_dominated (hh := hv)
  · intro b
    exact Eventually.of_forall fun x =>
      norm_smul_sub_le (tanhClip.deriv_nonneg b (H x)) (tanhClip.deriv_le_one b (H x))
  · exact Eventually.of_forall fun x => by
      simpa only [one_smul] using (tanhClip.tendsto_deriv (H x)).smul_const (v x)

private theorem physicalTag_clip {H : Lab → ℝ} (hH : JointLocal H) (c : ℝ) (b : ℕ) (q : Lab) :
    physicalTag c (tanhClip.χ b ∘ H) q = tanhClip.χ' b (H q) • physicalTag c H q := by
  simpa only [physicalTag,Function.comp_apply,tagStep_zero] using
    gradient_comp_hasDerivAt (differentiable_tag hH c q) (tanhClip.hasDerivAt b (H (tagStep c q 0)))

private theorem otherGrad_clip {H : Lab → ℝ} (hH : JointLocal H) (b : ℕ) (q : PointedLab)
    (hq : 1 ≤ q.1.2.toMeasure {q.2}) :
    otherGrad (tanhClip.χ b ∘ H) q = tanhClip.χ' b (H q.1) • otherGrad H q := by
  have hzero : GinInst.kin.move (q.1.2,q.2) 0 = q.1.2 := by
    apply Conf.ext
    simpa only [kin_move_toMeasure, add_zero] using (eraseAt_add q.1.2 q.2 hq).symm
  simpa only [otherGrad,Function.comp_apply,hzero] using
    gradient_comp_hasDerivAt (differentiable_other hH q hq)
      (tanhClip.hasDerivAt b (H (q.1.1,GinInst.kin.move (q.1.2,q.2) 0)))

theorem GraphFields.clip {c : ℝ} {μ : Measure Lab} {μs : Measure PointedLab}
    {H : Lab → ℝ} (h : GraphFields c μ μs H) (hH : JointLocal H)
    (hocc : ∀ᵐ q ∂μs, 1 ≤ q.1.2.toMeasure {q.2}) (b : ℕ) :
    GraphFields c μ μs (tanhClip.χ b ∘ H) :=
  ⟨memLp_value_clip h.val b,
   (memLp_vector_clip hH.measurable h.tag b).ae_eq
     (Eventually.of_forall fun q => (physicalTag_clip hH c b q).symm),
   (memLp_vector_clip (hH.measurable.comp measurable_fst) h.other b).ae_eq
     (hocc.mono fun q hq => (otherGrad_clip hH b q hq).symm)⟩

theorem GraphFields.tendsto_clip {c : ℝ} {μ : Measure Lab} {μs : Measure PointedLab}
    {H : Lab → ℝ} (h : GraphFields c μ μs H) (hH : JointLocal H)
    (hocc : ∀ᵐ q ∂μs, 1 ≤ q.1.2.toMeasure {q.2}) :
    Tendsto (fun b => (h.clip hH hocc b).triple) atTop (𝓝 h.triple) := by
  have ht (b : ℕ) : (h.clip hH hocc b).triple.2.1 =
      (memLp_vector_clip hH.measurable h.tag b).toLp _ :=
    MemLp.toLp_congr (h.clip hH hocc b).tag (memLp_vector_clip hH.measurable h.tag b)
      (Eventually.of_forall fun q => physicalTag_clip hH c b q)
  have ho (b : ℕ) : (h.clip hH hocc b).triple.2.2 =
      (memLp_vector_clip (hH.measurable.comp measurable_fst) h.other b).toLp _ :=
    MemLp.toLp_congr (h.clip hH hocc b).other
      (memLp_vector_clip (hH.measurable.comp measurable_fst) h.other b)
      (hocc.mono fun q hq => otherGrad_clip hH b q hq)
  exact (tendsto_value_clip h.val).prodMk_nhds
    (((tendsto_vector_clip hH.measurable h.tag).congr fun b => (ht b).symm).prodMk_nhds
      ((tendsto_vector_clip (hH.measurable.comp measurable_fst) h.other).congr fun b => (ho b).symm))

theorem ae_residual_atom_coupled : ∀ᵐ q ∂Ms, 1 ≤ q.1.2.toMeasure {q.2} := by
  filter_upwards [
    (measurePreserving_Js.quasiMeasurePreserving.ae MarkedWindowBounds.ae_residual_atom)]
    with q hq
  rw [unrecentre_counted_singleton] at hq
  exact hq


open private stat_mem_core particleGrad_stat hasCompactSupport_grad continuous_grad
  from Ginibre.Dyn.UnmarkedDense

private abbrev capTest := ConfFormNest.capTest

/-- A compact smooth count cutoff. Its flat top grows with n. -/
def countCut (j n : ℕ) (ξ : Conf) : ℝ :=
  ConfFormNest.nestCutoff (ξ.stat (capTest j).1 / ((n : ℝ)+1))

private theorem smooth_countCut_scalar (n : ℕ) :
    ContDiff ℝ ∞ (fun v : ℝ => ConfFormNest.nestCutoff (v / ((n : ℝ)+1))) :=
  ConfFormNest.nestCutoff.contDiff.comp (contDiff_id.div_const _)

theorem countCut_mem_Csector (j n : ℕ) : countCut j n ∈ Csector :=
  comp_mem_Csector (smooth_countCut_scalar n) (stat_mem_core (capTest j))

theorem countCut_nonneg (j n : ℕ) (ξ : Conf) : 0 ≤ countCut j n ξ :=
  ConfFormNest.nestCutoff.nonneg

theorem countCut_le_one (j n : ℕ) (ξ : Conf) : countCut j n ξ ≤ 1 :=
  ConfFormNest.nestCutoff.le_one

theorem tendsto_countCut (j : ℕ) (ξ : Conf) :
    Tendsto (fun n => countCut j n ξ) atTop (𝓝 1) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ξ.stat (capTest j).1)
  have hh : Tendsto (fun n : ℕ => ξ.stat (capTest j).1 / ((n : ℝ)+1)) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_one_div] using h
  have h1 : ConfFormNest.nestCutoff 0 = 1 :=
    ConfFormNest.nestCutoff.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,dist_self]
      exact (ConfFormNest.nestCutoff.rIn_pos).le)
  rw [← h1]
  exact ConfFormNest.nestCutoff.continuous.continuousAt.tendsto.comp hh

private theorem countCut_zero {j n : ℕ} {ξ : Conf}
    (h : (n : ℝ)+1 ≤ ξ.stat (capTest j).1) : countCut j n ξ = 0 := by
  apply notMem_support.mp
  change ξ.stat (capTest j).1 / ((n : ℝ)+1) ∉ support (ConfFormNest.nestCutoff : ℝ → ℝ)
  rw [ConfFormNest.nestCutoff.support_eq,Metric.mem_ball,dist_zero_right]
  change ¬ ‖ξ.stat (capTest j).1 / ((n : ℝ)+1)‖ < 1
  have h' : (1 : ℝ) ≤ ξ.stat (capTest j).1 / ((n : ℝ)+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa using h
  exact not_lt_of_ge (h'.trans (le_abs_self _))

/-- A count cutoff preserves full-sector smoothness and compact tag support. -/
theorem jointLocal_countCut {H : Lab → ℝ} (hH : JointLocal H) (j n : ℕ) :
    JointLocal (fun q => countCut j n q.2 * H q) := by
  have hc := countCut_mem_Csector j n
  obtain ⟨r,hr⟩ := hc.2.1
  obtain ⟨K,hK,hzero⟩ := hH.compactTag
  refine ⟨(hc.1.comp measurable_snd).mul hH.measurable,fun m =>
    ((hc.2.2 m).comp contDiff_snd).mul (hH.smooth m),?_,⟨K,hK,?_⟩⟩
  · intro S
    obtain ⟨R,hR⟩ := hH.localOn S
    exact ⟨max r R,fun x hx ξ η he => congrArg₂ (· * ·)
      (hr.mono (le_max_left _ _) ξ η he)
      ((hR x hx).mono (le_max_right _ _) ξ η he)⟩
  · intro q hq
    rw [hzero q hq,mul_zero]

/-- Every chart arising where the cutoff can contribute has at most n+1 slots,
counted with multiplicities. -/
theorem card_le_of_countCut {j n m : ℕ} {ξ : Conf} {w : Fin m → ℂ}
    (ht : ξ.toMeasure.restrict (Metric.ball 0 ((j : ℝ)+1)) = (ofTuple w).toMeasure)
    (hV : ξ.stat (capTest j).1 ≤ (n : ℝ)+1) : m ≤ n+1 := by
  have he := congrArg (fun μ : Measure ℂ => μ univ) ht
  rw [Measure.restrict_apply_univ,ofTuple_toMeasure,conf_apply_eq_card _ MeasurableSet.univ] at he
  simp at he
  have hle := ConfFormNest.count_le_cutoff_stat ξ j
  change ξ.toMeasure (Metric.ball 0 ((j : ℝ)+1)) ≤ _ at hle
  rw [he] at hle
  have h : (m : ℝ≥0∞) ≤ ((n+1 : ℕ) : ℝ≥0∞) := by
    refine hle.trans ?_
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hV)
  exact_mod_cast h

open private measurable_gradient_family measurable_move_at from Ginibre.Dyn.UnmarkedCore

theorem JointLocal.measurable_tag {H : Lab → ℝ} (hH : JointLocal H) (c : ℝ) :
    Measurable (physicalTag c H) := by
  apply measurable_gradient_family
  · intro a
    exact hH.measurable.comp ((measurable_fst.add_const a).prodMk
      ((measurable_shift (c • a)).comp measurable_snd))
  · intro q
    exact (differentiable_tag hH c q).hasFDerivAt.hasGradientAt

private theorem measurable_move_germ (a : ℂ) :
    Measurable (fun q : PointedLab => (q.1.1,GinInst.kin.move (q.1.2,q.2) a)) := by
  have hm : Measurable (fun q : PointedLab => GinInst.kin.move (q.1.2,q.2) a) :=
    (measurable_move_at a).comp (measurable_fst.snd.prodMk measurable_snd)
  exact measurable_fst.fst.prodMk hm

private theorem JointLocal.aemeasurable_other {H : Lab → ℝ} (hH : JointLocal H)
    {μs : Measure PointedLab}
    (hocc : ∀ᵐ q ∂μs, 1 ≤ q.1.2.toMeasure {q.2}) :
    AEStronglyMeasurable (otherGrad H) μs := by
  let atom : Set PointedLab := {q | 1 ≤ q.1.2.toMeasure {q.2}}
  have hatom : MeasurableSet atom :=
    (measurable_snd.prodMk measurable_fst.snd) measurableSet_atomSet
  let f (q : PointedLab) (a : ℂ) : ℝ :=
    atom.indicator (fun p => H (p.1.1,GinInst.kin.move (p.1.2,p.2) a)) q
  have hf (a : ℂ) : Measurable (fun q => f q a) :=
    (hH.measurable.comp (measurable_move_germ a)).indicator hatom
  have hd (q : PointedLab) : DifferentiableAt ℝ (f q) 0 := by
    by_cases hq : q ∈ atom
    · have he : f q = fun a => H (q.1.1,GinInst.kin.move (q.1.2,q.2) a) :=
        funext fun a => indicator_of_mem hq _
      rw [he]
      exact differentiable_other hH q hq
    · have he : f q = fun _ => 0 := funext fun a => indicator_of_notMem hq _
      rw [he]
      exact differentiableAt_const _
  have hm : Measurable (fun q => gradient (f q) 0) :=
    measurable_gradient_family hf fun q => (hd q).hasFDerivAt.hasGradientAt
  apply hm.aestronglyMeasurable.congr
  filter_upwards [hocc] with q hq
  have hqa : q ∈ atom := hq
  have he : f q = fun a => H (q.1.1,GinInst.kin.move (q.1.2,q.2) a) :=
    funext fun a => indicator_of_mem hqa _
  exact congrArg (fun g : ℂ → ℝ => gradient g 0) he


private abbrev tagWindow (A : Set ℂ) : Set Lab := A ×ˢ (univ : Set Conf)
private abbrev pointedWindow (A B : Set ℂ) : Set PointedLab := tagWindow A ×ˢ B
private def windowCount (A B : Set ℂ) : Lab → ℝ :=
  (tagWindow A).indicator (fun q => (q.2.toMeasure B).toReal)

/-- The moment bounds needed to approximate in a fixed bounded tag window. -/
structure WindowBounds (μ : Measure Lab) (μs : Measure PointedLab) : Prop where
  atom : ∀ᵐ q ∂μs, 1 ≤ q.1.2.toMeasure {q.2}
  tag : ∀ {A : Set ℂ}, MeasurableSet A → Bornology.IsBounded A → μ (tagWindow A) ≠ ⊤
  pointed : ∀ {A B : Set ℂ}, MeasurableSet A → MeasurableSet B →
    Bornology.IsBounded A → Bornology.IsBounded B → μs (pointedWindow A B) ≠ ⊤
  count : ∀ {A B : Set ℂ}, MeasurableSet A → MeasurableSet B →
    Bornology.IsBounded A → Bornology.IsBounded B → MemLp (windowCount A B) 2 μ

theorem labWindowBounds : WindowBounds Γ Γsharp := by
  refine ⟨MarkedWindowBounds.ae_residual_atom,?_,?_,?_⟩
  · intro A hA hbA
    rw [MarkedWindowBounds.gamma_tag_mass hA]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbA.measure_lt_top).ne
  · intro A B hA hB hbA hbB
    exact ((MarkedWindowBounds.gammaSharp_window_mass_le hA hB).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
        hbA.measure_lt_top) hbB.measure_lt_top)).ne
  · intro A B hA hB hbA hbB
    rw [windowCount, memLp_indicator_iff_restrict (hA.prod MeasurableSet.univ)]
    have hm : Measurable (fun q : Lab => q.2.toMeasure B) :=
      (measurable_count hB).comp measurable_snd
    rw [memLp_two_iff_integrable_sq hm.ennreal_toReal.aestronglyMeasurable]
    simp_rw [← ENNReal.toReal_pow]
    apply integrable_toReal_of_lintegral_ne_top (hm.pow_const 2).aemeasurable
    have h := MarkedWindowBounds.lintegral_residual_sq_le hA
      (measurable_one.indicator hB : Measurable (B.indicator fun _ => (1 : ℝ≥0∞)))
    simp_rw [lintegral_indicator_one hB] at h
    have he : (fun y => (B.indicator (fun _ => (1 : ℝ≥0∞)) y) ^ 2) =
        B.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext y
      by_cases hy : y ∈ B <;> simp [hy]
    have hV : (∫⁻ y : ℂ, (B.indicator (fun _ => (1 : ℝ≥0∞)) y)^2) = volume B := by
      exact (congrArg (fun f : ℂ → ℝ≥0∞ => ∫⁻ y, f y) he).trans (lintegral_indicator_one hB)
    rw [show (∫⁻ y : ℂ, (B.indicator 1 y : ℝ≥0∞)^2) = volume B from hV] at h
    exact (h.trans_lt (ENNReal.mul_lt_top hbA.measure_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
        hbB.measure_lt_top,ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
        (ENNReal.pow_lt_top hbB.measure_lt_top)⟩))).ne

private theorem tagMeasure_window_ne_top {A : Set ℂ} (hbA : Bornology.IsBounded A) :
    tagMeasure A ≠ ⊤ := by
  rw [tagMeasure,Measure.smul_apply,smul_eq_mul]
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbA.measure_lt_top).ne

open private memLp_scaled_product from Ginibre.Dyn.CoupledCore

theorem coupledWindowBounds : WindowBounds M Ms := by
  refine ⟨ae_residual_atom_coupled,?_,?_,?_⟩
  · intro A _ hbA
    simpa [M,Measure.prod_prod] using tagMeasure_window_ne_top hbA
  · intro A B hA hB hbA hbB
    rw [Ms,Measure.compProd_apply_prod (hA.prod MeasurableSet.univ) hB]
    change (∫⁻ q in tagWindow A, q.2.toMeasure B ∂M) ≠ ⊤
    rw [M,← Measure.prod_restrict,Measure.restrict_univ]
    rw [lintegral_prod (fun q : Lab => q.2.toMeasure B)
      ((measurable_count hB).comp measurable_snd).aemeasurable]
    change (∫⁻ _ in A, ∫⁻ η : Conf, η.toMeasure B ∂palmLaw ∂tagMeasure) ≠ ⊤
    rw [lintegral_const,Measure.restrict_apply_univ]
    exact (ENNReal.mul_lt_top
      ((Ginibre.Dyn.RelDense.palm_count_first_le hB hbB).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbB.measure_lt_top))
      (tagMeasure_window_ne_top hbA).lt_top).ne
  · intro A B hA hB hbA hbB
    have hi := memLp_indicator_const (μ := tagMeasure) 2 hA (1 : ℝ)
      (Or.inr (tagMeasure_window_ne_top hbA))
    unfold M
    convert memLp_scaled_product hi (Ginibre.Dyn.RelDense.palm_count_moments hB hbB).2 using 1
    funext q
    by_cases hq : q.1 ∈ A <;> simp [windowCount,hq]

private def height (n : ℕ) : ℝ := (n : ℝ) + 1
private theorem height_one_le (n : ℕ) : 1 ≤ height n :=
  le_add_of_nonneg_left (Nat.cast_nonneg n)

private theorem height_pos (n : ℕ) : 0 < height n := zero_lt_one.trans_le (height_one_le n)

private theorem continuous_nestCutoff_deriv :
    Continuous (deriv (ConfFormNest.nestCutoff : ℝ → ℝ)) := by
  have h : ContDiff ℝ ∞ (ConfFormNest.nestCutoff : ℝ → ℝ) :=
    ConfFormNest.nestCutoff.contDiff
  exact h.continuous_deriv (by simp)

private def slope (n : ℕ) (v : ℝ) : ℝ :=
  (height n)⁻¹ * deriv ConfFormNest.nestCutoff (v / height n)

private theorem hasDerivAt_count (n : ℕ) (v : ℝ) :
    HasDerivAt (fun u : ℝ => ConfFormNest.nestCutoff (u / height n)) (slope n v) v := by
  have hd : Differentiable ℝ (ConfFormNest.nestCutoff : ℝ → ℝ) :=
    (show ContDiff ℝ ∞ (ConfFormNest.nestCutoff : ℝ → ℝ) from
      ConfFormNest.nestCutoff.contDiff).differentiable (by simp)
  have ha := (hd (v / height n)).hasDerivAt
  simpa [slope,div_eq_mul_inv,mul_comm,Function.comp_def] using
    ha.comp v ((hasDerivAt_id v).div_const (height n))

private theorem tendsto_slope (v : ℝ) : Tendsto (fun n => slope n v) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => (height n)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    rw [show (fun n => (height n)⁻¹) = (fun n : ℕ => 1 / ((n : ℝ)+1)) from
      funext fun n => (one_div (height n)).symm]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have harg : Tendsto (fun n => v / height n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv,mul_zero] using hi.const_mul v
  simpa only [slope,zero_mul,Function.comp_apply] using
    hi.mul (continuous_nestCutoff_deriv.continuousAt.tendsto.comp harg)

private theorem slope_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n v, |slope n v| ≤ C / height n := by
  obtain ⟨C,hC⟩ := ConfFormNest.nestCutoff.hasCompactSupport.deriv.exists_bound_of_continuous
    continuous_nestCutoff_deriv
  refine ⟨max C 0,le_max_right _ _,fun n v => ?_⟩
  rw [slope,abs_mul,abs_of_nonneg (by unfold height; positivity),div_eq_mul_inv (max C 0),mul_comm (max C 0)]
  exact mul_le_mul_of_nonneg_left ((hC (v / height n)).trans (le_max_left _ _))
    (by unfold height; positivity)

private theorem other_stat (j : ℕ) (p : Conf × ℂ) :
    GinInst.kin.grad (fun ξ => ξ.stat (capTest j).1) p = gradient (capTest j).1 p.2 :=
  particleGrad_stat (capTest j) p

private theorem tag_stat_germ (j : ℕ) (c : ℝ) (q : Lab) :
    HasGradientAt (fun a => (tagStep c q a).2.stat (capTest j).1)
      (c • GinInst.kin.D (fun ξ => ξ.stat (capTest j).1) q.2) 0 := by
  have h := (guard_kin_Csector (stat_mem_core (capTest j))).1 q.2
  have h' : DifferentiableAt ℝ (fun a => (shift a q.2).stat (capTest j).1) 0 := h
  let A : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  have h'' : HasFDerivAt (fun a => (shift a q.2).stat (capTest j).1)
      (fderiv ℝ (fun a => (shift a q.2).stat (capTest j).1) 0) (A 0) := by
    simpa only [map_zero] using h'.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt,map_smul]
  have he : GinInst.kin.D (fun ξ => ξ.stat (capTest j).1) q.2 =
      (InnerProductSpace.toDual ℝ ℂ).symm
        (fderiv ℝ (fun a => (shift a q.2).stat (capTest j).1) 0) := rfl
  rw [he,LinearIsometryEquiv.apply_symm_apply]
  change HasFDerivAt (fun a => (shift (c • a) q.2).stat (capTest j).1)
    (c • fderiv ℝ (fun a => (shift a q.2).stat (capTest j).1) 0) 0
  simpa [A,Function.comp_def,ContinuousLinearMap.comp_smul] using
    h''.comp 0 A.hasFDerivAt

private theorem grad_mul {f g : ℂ → ℝ} {u v : ℂ}
    (hf : HasGradientAt f u 0) (hg : HasGradientAt g v 0) :
    HasGradientAt (fun a => f a * g a) (f 0 • v + g 0 • u) 0 := by
  rw [hasGradientAt_iff_hasFDerivAt,map_add,map_smul,map_smul]
  exact hf.hasFDerivAt.mul hg.hasFDerivAt

private theorem hasGradientAt_scomp {f : ℂ → ℝ} {χ : ℝ → ℝ} {v : ℂ} {d : ℝ}
    (hf : HasGradientAt f v 0) (hχ : HasDerivAt χ d (f 0)) :
    HasGradientAt (χ ∘ f) (d • v) 0 := by
  have hd := hχ.comp_hasFDerivAt 0 hf.hasFDerivAt
  rwa [hasGradientAt_iff_hasFDerivAt,map_smul]

private theorem physicalTag_countCut_mul {H : Lab → ℝ} (hH : JointLocal H) (j n : ℕ)
    (c : ℝ) (q : Lab) :
    physicalTag c (fun p => countCut j n p.2 * H p) q =
      countCut j n q.2 • physicalTag c H q +
        (H q * slope n (q.2.stat (capTest j).1)) •
          (c • GinInst.kin.D (fun ξ => ξ.stat (capTest j).1) q.2) := by
  have hc := hasGradientAt_scomp (tag_stat_germ j c q)
    (hasDerivAt_count n ((tagStep c q 0).2.stat (capTest j).1))
  have hh : HasGradientAt (fun a => H (tagStep c q a)) (physicalTag c H q) 0 :=
    (differentiable_tag hH c q).hasFDerivAt.hasGradientAt
  simpa only [physicalTag,countCut,height,tagStep_zero,Function.comp_apply,smul_smul,mul_assoc] using
    (grad_mul hc hh).gradient

private theorem move_zero_of_occ (q : PointedLab) (hocc : 1 ≤ q.1.2.toMeasure {q.2}) :
    GinInst.kin.move (q.1.2,q.2) 0 = q.1.2 := by
  apply Conf.ext
  simpa only [kin_move_toMeasure,add_zero] using (eraseAt_add q.1.2 q.2 hocc).symm

private theorem otherGrad_countCut_mul {H : Lab → ℝ} (hH : JointLocal H) (j n : ℕ)
    (q : PointedLab) (hocc : 1 ≤ q.1.2.toMeasure {q.2}) :
    otherGrad (fun p => countCut j n p.2 * H p) q =
      countCut j n q.1.2 • otherGrad H q +
        (H q.1 * slope n (q.1.2.stat (capTest j).1)) • gradient (capTest j).1 q.2 := by
  have hv : HasGradientAt
      (fun a => (GinInst.kin.move (q.1.2,q.2) a).stat (capTest j).1)
      (GinInst.kin.grad (fun ξ => ξ.stat (capTest j).1) (q.1.2,q.2)) 0 :=
    ((guard_kin_Csector (stat_mem_core (capTest j))).2 (q.1.2,q.2)).hasFDerivAt.hasGradientAt
  rw [other_stat] at hv
  have hc := hasGradientAt_scomp hv
    (hasDerivAt_count n ((GinInst.kin.move (q.1.2,q.2) 0).stat (capTest j).1))
  have hh : HasGradientAt (fun a => H (q.1.1,GinInst.kin.move (q.1.2,q.2) a))
      (otherGrad H q) 0 := (differentiable_other hH q hocc).hasFDerivAt.hasGradientAt
  simpa only [otherGrad,countCut,height,move_zero_of_occ q hocc,Function.comp_apply,smul_smul] using
    (grad_mul hc hh).gradient


open private D_eq_sum_grad_of_tuple from Ginibre.Core.CoreSum

private theorem memLp_D_stat {μ : Measure Lab} {μs : Measure PointedLab}
    (hb : WindowBounds μ μs) {A : Set ℂ} (hA : MeasurableSet A) (hbA : Bornology.IsBounded A)
    (j : ℕ) :
    MemLp ((tagWindow A).indicator (fun q =>
      GinInst.kin.D (fun ξ => ξ.stat (capTest j).1) q.2)) 2 μ := by
  let g : Conf → ℝ := fun ξ => ξ.stat (capTest j).1
  have hg : g ∈ Csector := stat_mem_core (capTest j)
  obtain ⟨R,hR⟩ := hg.2.1
  let B : Set ℂ := Metric.ball 0 (R+1)
  obtain ⟨C,hC⟩ := (hasCompactSupport_grad (capTest j)).exists_bound_of_continuous
    (continuous_grad (capTest j))
  have hm : Measurable (GinInst.kin.D g) := by
    apply measurable_gradient_family
    · intro a
      exact hg.1.comp (measurable_shift a)
    · intro ξ
      exact ((guard_kin_Csector hg).1 ξ).hasFDerivAt.hasGradientAt
  have hw := (hb.count hA (B := B) measurableSet_ball hbA Metric.isBounded_ball).const_smul (max C 0)
  refine hw.of_le ((hm.comp measurable_snd).indicator (hA.prod MeasurableSet.univ)).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  by_cases hq : q.1 ∈ A
  · rw [indicator_of_mem (show q ∈ tagWindow A from ⟨hq,mem_univ _⟩)]
    obtain ⟨m,w,ht⟩ := exists_tuple_restrict q.2 0 (R+1)
    have hcard : q.2.toMeasure B = (m : ℝ≥0∞) := by
      have he := congrArg (fun μ : Measure ℂ => μ univ) ht
      rw [Measure.restrict_apply_univ,conf_apply_eq_card _ MeasurableSet.univ] at he
      simpa only [mem_univ,Finset.filter_true,Finset.card_univ,Fintype.card_fin] using he
    change ‖GinInst.kin.D g q.2‖ ≤ ‖max C 0 * windowCount A B q‖
    rw [D_eq_sum_grad_of_tuple hR q.2 ht ((hg.2.2 m).differentiable (by simp) w)]
    have hWin : windowCount A B q = (m : ℝ) := by
      simp only [windowCount,indicator_of_mem (show q ∈ tagWindow A from ⟨hq,mem_univ _⟩),
        hcard,ENNReal.toReal_natCast]
    rw [hWin,Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ∑ i : Fin m, ‖GinInst.kin.grad g (q.2,w i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin m, max C 0 :=
        Finset.sum_le_sum fun i _ => (by rw [show g = _ from rfl,other_stat]
                                         exact (hC _).trans (le_max_left _ _))
      _ = _ := by simp [mul_comm]
  · rw [indicator_of_notMem (show q ∉ tagWindow A from fun h => hq h.1),norm_zero]
    exact norm_nonneg _

private theorem memLp_other_stat {μ : Measure Lab} {μs : Measure PointedLab}
    (hb : WindowBounds μ μs) {A : Set ℂ} (hA : MeasurableSet A) (hbA : Bornology.IsBounded A)
    (j : ℕ) :
    MemLp ((tagWindow A ×ˢ (univ : Set ℂ)).indicator (fun q =>
      gradient (capTest j).1 q.2)) 2 μs := by
  let K := tsupport (gradient ((capTest j).1 : ℂ → ℝ))
  have hK : IsCompact K := (hasCompactSupport_grad (capTest j)).isCompact
  have hW : MeasurableSet (pointedWindow A K) :=
    (hA.prod MeasurableSet.univ).prod hK.isClosed.measurableSet
  obtain ⟨C,hC⟩ := (hasCompactSupport_grad (capTest j)).exists_bound_of_continuous
    (continuous_grad (capTest j))
  refine (memLp_indicator_const 2 hW C
    (Or.inr (hb.pointed hA hK.isClosed.measurableSet hbA hK.isBounded))).of_le
    (((continuous_grad (capTest j)).measurable.comp measurable_snd).indicator
      ((hA.prod MeasurableSet.univ).prod MeasurableSet.univ)).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  by_cases hq : q.1.1 ∈ A ∧ q.2 ∈ K
  · rw [indicator_of_mem (show q ∈ tagWindow A ×ˢ (univ : Set ℂ) from ⟨⟨hq.1,mem_univ _⟩,mem_univ _⟩),
      indicator_of_mem (show q ∈ pointedWindow A K from ⟨⟨hq.1,mem_univ _⟩,hq.2⟩)]
    exact (hC q.2).trans (le_abs_self _)
  · have hzero : (tagWindow A ×ˢ (univ : Set ℂ)).indicator
        (fun q : PointedLab => gradient (capTest j).1 q.2) q = 0 := by
      by_cases ht : q.1.1 ∈ A
      · rw [indicator_of_mem (show q ∈ tagWindow A ×ˢ (univ : Set ℂ) from
          ⟨⟨ht,mem_univ _⟩,mem_univ _⟩)]
        apply image_eq_zero_of_notMem_tsupport
        exact fun hz => hq ⟨ht,hz⟩
      · exact indicator_of_notMem (fun h => ht h.1.1) _
    rw [hzero,norm_zero]
    exact norm_nonneg _

private theorem cutoff_vector_mem {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {a b : ℕ → A → ℝ} {v w : A → ℂ}
    (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    (ha : ∀ n, AEStronglyMeasurable (a n) μ) (hb : ∀ n, AEStronglyMeasurable (b n) μ)
    (ha₀ : ∀ n x, 0 ≤ a n x) (ha₁ : ∀ n x, a n x ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ n x, |b n x| ≤ C) (n : ℕ) :
    MemLp (fun x => a n x • v x + b n x • w x) 2 μ := by
  have hv' := memLp_smul_of_le_one hv (ha n) (ha₀ n) (ha₁ n)
  have hw' : MemLp (fun x => b n x • w x) 2 μ :=
    (hw.const_smul C).of_le ((hb n).smul hw.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hbd n x) (norm_nonneg _))
  exact hv'.add hw'

private theorem tendsto_toLp_of_real_dominated {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] {μ : Measure A} {F : ℕ → A → E} {f : A → E} {m : A → ℝ}
    (hF : ∀ n, MemLp (F n) 2 μ) (hf : MemLp f 2 μ) (hm : MemLp m 2 μ)
    (hbd : ∀ n, ∀ᵐ x ∂μ, ‖F n x - f x‖ ≤ ‖m x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)) := by
  let gn (n : ℕ) (x : A) := ‖F n x - f x‖
  have hm' (n : ℕ) : MemLp (gn n) 2 μ := ((hF n).sub hf).norm
  have ht := tendsto_toLp_of_dominated (F := gn) (f := (0 : A → ℝ))
    hm' MemLp.zero hm
    (fun n => (hbd n).mono fun x hx => by simpa [gn] using hx)
    (hlim.mono fun x hx => by
      simpa only [gn,Pi.zero_apply] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hx))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hm' _ (MemLp.zero : MemLp (0 : A → ℝ) 2 μ)] at ht
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hF _ hf]
  simp only [sub_zero] at ht
  convert ht using 1
  funext n
  exact (eLpNorm_norm (F n - f) ((hF n).sub hf).aestronglyMeasurable).symm

private theorem cutoff_vector_tendsto {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {a b : ℕ → A → ℝ} {v w : A → ℂ}
    (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    (ha : ∀ n, AEStronglyMeasurable (a n) μ) (hb : ∀ n, AEStronglyMeasurable (b n) μ)
    (ha₀ : ∀ n x, 0 ≤ a n x) (ha₁ : ∀ n x, a n x ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ n x, |b n x| ≤ C)
    (ha_lim : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 1))
    (hb_lim : ∀ x, Tendsto (fun n => b n x) atTop (𝓝 0)) :
    Tendsto (fun n => (cutoff_vector_mem hv hw ha hb ha₀ ha₁ hC hbd n).toLp
      (fun x => a n x • v x + b n x • w x)) atTop (𝓝 (hv.toLp v)) := by
  refine tendsto_toLp_of_real_dominated (fun n => cutoff_vector_mem hv hw ha hb ha₀ ha₁ hC hbd n)
    hv (hv.norm.add ((hw.const_smul C).norm)) ?_ ?_
  · intro n
    apply Eventually.of_forall
    intro x
    have he : a n x • v x + b n x • w x - v x =
        (a n x • v x - v x) + b n x • w x := by abel
    rw [he]
    change ‖(a n x • v x - v x) + b n x • w x‖ ≤ |‖v x‖ + ‖C • w x‖|
    rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      norm_smul C,Real.norm_eq_abs C,abs_of_nonneg hC]
    have hs : ‖b n x • w x‖ ≤ C * ‖w x‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hbd n x) (norm_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add (norm_smul_sub_le (ha₀ n x) (ha₁ n x)) hs)
  · exact Eventually.of_forall fun x => by
      simpa only [zero_smul,one_smul,add_zero] using
        ((ha_lim x).smul_const (v x)).add ((hb_lim x).smul_const (w x))

private theorem cutoff_value_mem {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {a : ℕ → A → ℝ} {H : A → ℝ} (hv : MemLp H 2 μ)
    (ha : ∀ n, AEStronglyMeasurable (a n) μ) (ha₀ : ∀ n x, 0 ≤ a n x)
    (ha₁ : ∀ n x, a n x ≤ 1) (n : ℕ) : MemLp (fun x => a n x * H x) 2 μ := by
  refine hv.of_le ((ha n).mul hv.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ha₀ n x),← Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (ha₁ n x)

private theorem cutoff_value_tendsto {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {a : ℕ → A → ℝ} {H : A → ℝ} (hv : MemLp H 2 μ)
    (ha : ∀ n, AEStronglyMeasurable (a n) μ) (ha₀ : ∀ n x, 0 ≤ a n x)
    (ha₁ : ∀ n x, a n x ≤ 1) (ha_lim : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 1)) :
    Tendsto (fun n => (cutoff_value_mem hv ha ha₀ ha₁ n).toLp (fun x => a n x * H x))
      atTop (𝓝 (hv.toLp H)) := by
  apply tendsto_toLp_of_dominated (hh := hv)
  · intro n
    apply Eventually.of_forall
    intro x
    rw [show a n x * H x - H x = (a n x - 1) * H x by ring,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith [ha₀ n x],by linarith [ha₁ n x]⟩)
  · exact Eventually.of_forall fun x => by simpa only [one_mul] using (ha_lim x).mul_const (H x)


/-- Increasing the height of the count cutoff converges in all three fields
for a bounded joint test of finite energy. The extra differentiated-cutoff
terms are controlled by the square count moment and the pointed window mass. -/
theorem GraphFields.exists_tendsto_countCut {c : ℝ} {μ : Measure Lab} {μs : Measure PointedLab}
    {H : Lab → ℝ} (h : GraphFields c μ μs H) (hH : JointLocal H)
    (hb : WindowBounds μ μs) {b : ℝ} (hb₀ : 0 ≤ b) (hbound : ∀ q, |H q| ≤ b) (j : ℕ) :
    ∃ fields : ∀ n, GraphFields c μ μs (fun q => countCut j n q.2 * H q),
      Tendsto (fun n => (fields n).triple) atTop (𝓝 h.triple) := by
  obtain ⟨A,hA,hzero⟩ := hH.compactTag
  obtain ⟨C,hC,hSlope⟩ := slope_bound
  have hmA := hA.isClosed.measurableSet
  have hcontSlope (n : ℕ) : Continuous (slope n) :=
    continuous_const.mul (continuous_nestCutoff_deriv.comp
      (continuous_id.div_const _))
  let a (n : ℕ) (q : Lab) := countCut j n q.2
  let b' (n : ℕ) (q : Lab) := H q * slope n (q.2.stat (capTest j).1)
  let w : Lab → ℂ := (tagWindow A).indicator (fun q =>
    GinInst.kin.D (fun ξ => ξ.stat (capTest j).1) q.2)
  let ws : PointedLab → ℂ := (tagWindow A ×ˢ (univ : Set ℂ)).indicator
    (fun q => gradient (capTest j).1 q.2)
  have ha (n : ℕ) : Measurable (a n) := ((countCut_mem_Csector j n).1.comp measurable_snd)
  have hbm (n : ℕ) : Measurable (b' n) :=
    hH.measurable.mul ((hcontSlope n).measurable.comp ((measurable_stat _).comp measurable_snd))
  have hbd (n : ℕ) (q : Lab) : |b' n q| ≤ b*C := by
    have hh := height_one_le n
    rw [show b' n q = H q * slope n (q.2.stat (capTest j).1) from rfl,abs_mul]
    exact mul_le_mul (hbound q) ((hSlope n _).trans (div_le_self hC hh)) (abs_nonneg _) hb₀
  have ha_lim (q : Lab) : Tendsto (fun n => a n q) atTop (𝓝 1) := tendsto_countCut j q.2
  have hb_lim (q : Lab) : Tendsto (fun n => b' n q) atTop (𝓝 0) := by
    simpa only [b',mul_zero] using (tendsto_slope (q.2.stat (capTest j).1)).const_mul (H q)
  have hw := (memLp_D_stat hb hmA hA.isBounded j).const_smul c
  have hws := memLp_other_stat hb hmA hA.isBounded j
  have htag (n : ℕ) (q : Lab) :
      physicalTag c (fun p => countCut j n p.2 * H p) q =
        a n q • physicalTag c H q + b' n q • (c • w q) := by
    rw [physicalTag_countCut_mul hH]
    by_cases hq : q.1 ∈ A
    · rw [show w q = _ from indicator_of_mem (show q ∈ tagWindow A from ⟨hq,mem_univ _⟩) _]
    · simp [a,b',hzero q hq]
  have hoth (n : ℕ) (q : PointedLab) (hq : 1 ≤ q.1.2.toMeasure {q.2}) :
      otherGrad (fun p => countCut j n p.2 * H p) q =
        a n q.1 • otherGrad H q + b' n q.1 • ws q := by
    rw [otherGrad_countCut_mul hH j n q hq]
    by_cases hq' : q.1.1 ∈ A
    · rw [show ws q = _ from indicator_of_mem
        (show q ∈ tagWindow A ×ˢ (univ : Set ℂ) from ⟨⟨hq',mem_univ _⟩,mem_univ _⟩) _]
    · simp [a,b',hzero q.1 hq']
  have hv' n := cutoff_value_mem h.val (fun n => (ha n).aestronglyMeasurable)
    (fun n q => countCut_nonneg j n q.2) (fun n q => countCut_le_one j n q.2) n
  have ht' n := cutoff_vector_mem h.tag hw (fun n => (ha n).aestronglyMeasurable)
    (fun n => (hbm n).aestronglyMeasurable) (fun n q => countCut_nonneg j n q.2)
    (fun n q => countCut_le_one j n q.2) (mul_nonneg hb₀ hC) hbd n
  have ho' n := cutoff_vector_mem h.other hws (fun n => ((ha n).comp measurable_fst).aestronglyMeasurable)
    (fun n => ((hbm n).comp measurable_fst).aestronglyMeasurable)
    (fun n (q : PointedLab) => countCut_nonneg j n q.1.2)
    (fun n (q : PointedLab) => countCut_le_one j n q.1.2) (mul_nonneg hb₀ hC)
    (fun n (q : PointedLab) => hbd n q.1) n
  have hTeq (n : ℕ) : physicalTag c (fun p => countCut j n p.2 * H p)
      =ᵐ[μ] (fun q => a n q • physicalTag c H q + b' n q • (c • w q)) :=
    Eventually.of_forall (htag n)
  have hOeq (n : ℕ) : otherGrad (fun p => countCut j n p.2 * H p)
      =ᵐ[μs] (fun q => a n q.1 • otherGrad H q + b' n q.1 • ws q) :=
    hb.atom.mono (hoth n)
  let f (n : ℕ) : GraphFields c μ μs (fun q => countCut j n q.2 * H q) :=
    ⟨hv' n,(ht' n).ae_eq (hTeq n).symm,(ho' n).ae_eq (hOeq n).symm⟩
  refine ⟨f,?_⟩
  have ht'lim := cutoff_vector_tendsto h.tag hw (fun n => (ha n).aestronglyMeasurable)
    (fun n => (hbm n).aestronglyMeasurable) (fun n q => countCut_nonneg j n q.2)
    (fun n q => countCut_le_one j n q.2) (mul_nonneg hb₀ hC) hbd ha_lim hb_lim
  have ho'lim := cutoff_vector_tendsto h.other hws (fun n => ((ha n).comp measurable_fst).aestronglyMeasurable)
    (fun n => ((hbm n).comp measurable_fst).aestronglyMeasurable)
    (fun n (q : PointedLab) => countCut_nonneg j n q.1.2)
    (fun n (q : PointedLab) => countCut_le_one j n q.1.2) (mul_nonneg hb₀ hC)
    (fun n (q : PointedLab) => hbd n q.1) (fun q => ha_lim q.1) (fun q => hb_lim q.1)
  exact (cutoff_value_tendsto h.val (fun n => (ha n).aestronglyMeasurable)
    (fun n q => countCut_nonneg j n q.2) (fun n q => countCut_le_one j n q.2) ha_lim).prodMk_nhds
    ((ht'lim.congr fun n => (MemLp.toLp_congr (f n).tag (ht' n) (hTeq n)).symm).prodMk_nhds
      (ho'lim.congr fun n => (MemLp.toLp_congr (f n).other (ho' n) (hOeq n)).symm))


/-- In the sup norm of the labelled chart, the coupled tag direction has
the same unit-vector bound as the pure tag or any single slot. -/
private theorem direction_norm {c : ℝ} (hc : ‖c‖ ≤ 1) (n : ℕ) (a : ℂ) :
    ‖direction c n a‖ ≤ ‖a‖ := by
  apply max_le le_rfl
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  change ‖c • a‖ ≤ ‖a‖
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hc

private theorem slot_norm (n : ℕ) (j : Fin n) (a : ℂ) : ‖slot n j a‖ ≤ ‖a‖ := by
  classical
  apply max_le (by change ‖(0 : ℂ)‖ ≤ ‖a‖; simp)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  change ‖Pi.single (M := fun _ : Fin n => ℂ) j a i‖ ≤ ‖a‖
  by_cases hi : i = j <;> simp [hi]

private theorem norm_gradient_chart_le {n : ℕ} {f : Chart n → ℝ} {p : Chart n}
    {d : ℂ →L[ℝ] Chart n} (hd : ∀ a, ‖d a‖ ≤ ‖a‖) {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : ∀ u : Chart n, ‖u‖ ≤ 1 → |fderiv ℝ f p u| ≤ ε) :
    ‖(InnerProductSpace.toDual ℝ ℂ).symm ((fderiv ℝ f p).comp d)‖ ≤ ε := by
  rw [LinearIsometryEquiv.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro a
  by_cases ha : a = 0
  · simp [ha]
  · have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
    let u : ℂ := ‖a‖⁻¹ • a
    have hu : ‖u‖ ≤ 1 := by
      rw [show ‖u‖ = ‖‖a‖⁻¹‖ * ‖a‖ from norm_smul _ _, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr ha'.le),inv_mul_cancel₀ ha'.ne']
    have hb := hbound (d u) ((hd u).trans hu)
    have he : a = ‖a‖ • u := by
      dsimp only [u]
      rw [smul_smul,mul_inv_cancel₀ ha'.ne',one_smul]
    calc
      ‖((fderiv ℝ f p).comp d) a‖ = ‖a‖ * |fderiv ℝ f p (d u)| := by
        conv_lhs => rw [he]
        rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha'.le]
        rfl
      _ ≤ ε * ‖a‖ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hb ha'.le

private theorem JointLocal.sub {H T : Lab → ℝ} (hH : JointLocal H) (hT : JointLocal T) :
    JointLocal (H - T) := by
  obtain ⟨A,hA,hHA⟩ := hH.compactTag
  obtain ⟨B,hB,hTB⟩ := hT.compactTag
  refine ⟨hH.measurable.sub hT.measurable,fun n => (hH.smooth n).sub (hT.smooth n),?_,
    ⟨A ∪ B,hA.union hB,?_⟩⟩
  · intro S
    obtain ⟨R,hR⟩ := hH.localOn S
    obtain ⟨Q,hQ⟩ := hT.localOn S
    exact ⟨max R Q,fun x hx ξ η he => congrArg₂ (· - ·)
      ((hR x hx).mono (le_max_left _ _) ξ η he)
      ((hQ x hx).mono (le_max_right _ _) ξ η he)⟩
  · intro q hq
    change H q - T q = 0
    rw [hHA q (fun h => hq (Or.inl h)),hTB q (fun h => hq (Or.inr h)),sub_zero]

private theorem value_tuple {H : Lab → ℝ} {R B : ℝ} {q : Lab}
    (hLoc : IsLocal R (fun ξ => H (q.1,ξ))) (hRB : R ≤ B)
    {m : ℕ} {w : Fin m → ℂ}
    (hw : q.2.toMeasure.restrict (Metric.ball 0 B) = (ofTuple w).toMeasure) :
    H q = chartRep (fun x ξ => H (x,ξ)) m (q.1,w) := by
  apply hLoc
  apply restrict_eq_smaller hRB
  have he := congrArg (fun μ : Measure ℂ => μ.restrict (Metric.ball 0 B)) hw
  simpa only [Measure.restrict_restrict_of_subset Subset.rfl] using he

private theorem valueGradient_zero_outside {H : Lab → ℝ} {A : Set ℂ} (hA : IsClosed A)
    (hzero : ∀ q : Lab, q.1 ∉ A → H q = 0) (c : ℝ) (q : Lab) (hq : q.1 ∉ A) :
    H q = 0 ∧ physicalTag c H q = 0 := by
  refine ⟨hzero q hq,?_⟩
  have hcont : Continuous (fun a : ℂ => q.1 + a) := continuous_const.add continuous_id
  have hE : ∀ᶠ a : ℂ in 𝓝 0, q.1 + a ∉ A :=
    hcont.continuousAt (hA.isOpen_compl.mem_nhds (by simpa using hq))
  have he : (fun a => H (tagStep c q a)) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
    hE.mono fun a ha => hzero (tagStep c q a) ha
  simpa only [physicalTag,gradient_fun_const] using he.gradient_eq

private theorem other_zero_off_tag {H : Lab → ℝ} {A : Set ℂ}
    (hzero : ∀ q : Lab, q.1 ∉ A → H q = 0) (q : PointedLab) (hq : q.1.1 ∉ A) :
    otherGrad H q = 0 := by
  unfold otherGrad
  rw [show (fun a : ℂ => H (q.1.1,GinInst.kin.move (q.1.2,q.2) a)) = fun _ => 0
    from funext fun a => hzero _ hq,gradient_fun_const]

private theorem cutSlope_zero_of_lt {j n : ℕ} {ξ : Conf}
    (hlarge : (n : ℝ)+1 < ξ.stat (capTest j).1) :
    slope n (ξ.stat (capTest j).1) = 0 := by
  let v := ξ.stat (capTest j).1
  have hn : 0 < height n := by unfold height; positivity
  have he : (fun t => ConfFormNest.nestCutoff (t / height n)) =ᶠ[𝓝 v] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hlarge] with t ht
    apply notMem_support.mp
    rw [ConfFormNest.nestCutoff.support_eq,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
    change ¬ |t / height n| < 1
    refine fun he => (not_lt_of_ge ?_) he
    exact ((le_div_iff₀ hn).mpr (by simpa only [height,one_mul] using ht.le)).trans (le_abs_self _)
  exact ((hasDerivAt_count n v).congr_of_eventuallyEq he.symm).unique (hasDerivAt_const _ _)

private theorem sub_chart {H T : Lab → ℝ} (hH : JointLocal H) (hT : JointLocal T)
    {m : ℕ} {p : Chart m} {ε : ℝ}
    (hv : dist (chartRep (fun x ξ => H (x,ξ)) m p) (chartRep (fun x ξ => T (x,ξ)) m p) < ε)
    (hd : ∀ u : Chart m, ‖u‖ ≤ 1 →
      dist (fderiv ℝ (chartRep (fun x ξ => H (x,ξ)) m) p u)
        (fderiv ℝ (chartRep (fun x ξ => T (x,ξ)) m) p u) < ε) :
    |chartRep (fun x ξ => (H-T) (x,ξ)) m p| ≤ ε ∧
      ∀ u : Chart m, ‖u‖ ≤ 1 → |fderiv ℝ (chartRep (fun x ξ => (H-T) (x,ξ)) m) p u| ≤ ε := by
  refine ⟨(Real.dist_eq _ _ ▸ hv).le,fun u hu => ?_⟩
  change |fderiv ℝ ((chartRep (fun x ξ => H (x,ξ)) m) -
    (chartRep (fun x ξ => T (x,ξ)) m)) p u| ≤ ε
  rw [fderiv_sub ((hH.smooth m).differentiable (by simp) p)
    ((hT.smooth m).differentiable (by simp) p),sub_apply]
  simpa only [Real.dist_eq] using (hd u hu).le

/-- Multiplying each sampled residual coefficient by the chosen smooth
count cutoff keeps the approximation in the algebraic tensor span. -/
theorem countCut_mul_mem_LabTensor {F : Lab → ℝ} (hF : F ∈ LabTensor) (j n : ℕ) :
    (fun q => countCut j n q.2 * F q) ∈ LabTensor := by
  have hc := countCut_mem_Csector j n
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨φ,g,hφ,hφc,hg,rfl⟩ := h
    have he : (fun q : Lab => countCut j n q.2 * (φ q.1 * g q.2)) =
        fun q => φ q.1 * (countCut j n q.2 * g q.2) := by
      funext q; ring
    rw [he]
    exact tensor_mem_LabTensor hφ hφc (ConfQuasiRegular.mul_mem_Csector hc hg)
  | zero =>
    convert LabTensor.zero_mem using 1
    funext q; exact mul_zero _
  | add F T _ _ hf ht =>
    convert LabTensor.add_mem hf ht using 1
    funext q; exact mul_add _ _ _
  | smul c F _ hf =>
    convert LabTensor.smul_mem c hf using 1
    funext q
    change countCut j n q.2 * (c * F q) = c * (countCut j n q.2 * F q)
    ring


/-- Pointwise control of one approximation inside its count bound, including
off-window vanishing of the error fields. Here (B) is the tuple window. -/
structure ChartError (H T : Lab → ℝ) (A B : Set ℂ) (j n : ℕ) (c ε : ℝ) : Prop where
  value_tag : ∀ q : Lab, q.1 ∈ A → q.2.stat (capTest j).1 ≤ height n →
    |(T-H) q| ≤ ε ∧ ‖physicalTag c (T-H) q‖ ≤ ε
  other : ∀ q : PointedLab, q.1.1 ∈ A → q.1.2.stat (capTest j).1 ≤ height n →
    1 ≤ q.1.2.toMeasure {q.2} → ‖otherGrad (T-H) q‖ ≤ B.indicator (fun _ => ε) q.2
  outside : ∀ q : Lab, q.1 ∉ A → (T-H) q = 0

private theorem choose_chart_data {H : Lab → ℝ} (hH : JointLocal H) :
    ∃ t j : ℕ, ∃ R : ℝ, R < (j : ℝ)+1 ∧
      (∀ x : ℂ, ‖x‖ ≤ (t : ℝ)+3 → IsLocal R (fun ξ => H (x,ξ))) ∧
      ∀ q : Lab, q.1 ∉ Metric.closedBall 0 ((t : ℝ)+1) → H q = 0 := by
  obtain ⟨K,hK,hzero⟩ := hH.compactTag
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
  obtain ⟨t,ht⟩ := exists_nat_gt R
  obtain ⟨R',hR'⟩ := hH.localOn ((t : ℝ)+3)
  obtain ⟨j,hj⟩ := exists_nat_gt R'
  refine ⟨t,j,R',by linarith,hR',?_⟩
  exact fun q hq => hzero q fun h =>
    hq (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) (hR h)))

private theorem exists_chart_error {H : Lab → ℝ} (hH : JointLocal H)
    {t j : ℕ} {R : ℝ} (hRB : R < (j : ℝ)+1)
    (hlocal : ∀ x : ℂ, ‖x‖ ≤ (t : ℝ)+3 → IsLocal R (fun ξ => H (x,ξ)))
    (hzero : ∀ q : Lab, q.1 ∉ Metric.closedBall 0 ((t : ℝ)+1) → H q = 0)
    {c ε : ℝ} (hc : ‖c‖ ≤ 1) (hε : 0 < ε) (n : ℕ) :
    ∃ T : Lab → ℝ, T ∈ LabTensor ∧ ChartError H T (Metric.closedBall 0 ((t : ℝ)+2))
      (Metric.ball 0 ((j : ℝ)+1)) j n c ε := by
  classical
  let A : Set ℂ := Metric.closedBall 0 ((t : ℝ)+2)
  let U : Set ℂ := Metric.ball 0 ((t : ℝ)+3)
  let B : Set ℂ := Metric.ball 0 ((j : ℝ)+1)
  let β : ℂ → ℝ := (capTest t).1
  have hbSupp : tsupport β ⊆ A := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro z hz
    apply Metric.ball_subset_closedBall
    by_contra he
    exact hz (ConfFormNest.capTest_eq_zero t he)
  have hbwindow : tsupport β ⊆ U :=
    hbSupp.trans (Metric.closedBall_subset_ball (by linarith))
  have he : (fun q : Lab => β q.1 * H q) = H := by
    funext q
    by_cases hq : q.1 ∈ Metric.closedBall (0 : ℂ) ((t : ℝ)+1)
    · rw [show β q.1 = 1 from ConfFormNest.capTest_eq_one t hq,one_mul]
    · rw [hzero q hq,mul_zero]
  let K (m : Fin (n+2)) : Set (Chart m.val) :=
    A ×ˢ (univ.pi fun _ : Fin m.val => Metric.closedBall (0 : ℂ) ((j : ℝ)+1))
  have hK (m : Fin (n+2)) : IsCompact (K m) :=
    (isCompact_closedBall _ _).prod (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have hU' (y : ℂ) (hy : y ∈ U) :
      Measurable (fun ξ => H (y,ξ)) ∧ ∃ R, IsLocal R (fun ξ => H (y,ξ)) := by
    have hy' : ‖y‖ < (t : ℝ)+3 := by simpa [U,Metric.mem_ball,dist_zero_right] using hy
    exact ⟨hH.measurable.comp (measurable_prodMk_left (x := y)),⟨R,hlocal y hy'.le⟩⟩
  obtain ⟨s,φ,hs,hφ,herr⟩ :=
    exists_local_tensor (fun x ξ => H (x,ξ)) U Metric.isOpen_ball hU' hH.smooth β
      (capTest t).2 (capTest t).1.hasCompactSupport hbwindow Fin.val K hK hε
  let T (q : Lab) := ∑ y ∈ s, φ y q.1 * H (y,q.2)
  have hT : T ∈ LabTensor := by
    have ht : (∑ y ∈ s, fun q : Lab => φ y q.1 * H (y,q.2)) ∈ LabTensor :=
      Submodule.sum_mem LabTensor fun y hy =>
        tensor_mem_LabTensor (hφ y hy).1 (hφ y hy).2.1 (hφ y hy).2.2.2
    convert ht using 1
    funext q; rw [Finset.sum_apply]
  have hTJ : JointLocal T := by simpa only [shear_zero,Function.comp_id] using jointLocal_shear 0 hT
  have hLocD (x : ℂ) (hx : ‖x‖ ≤ (t : ℝ)+3) :
      IsLocal R (fun ξ => (T-H) (x,ξ)) := by
    intro ξ η h
    change T (x,ξ) - H (x,ξ) = T (x,η) - H (x,η)
    have hEq : H (x,ξ) = H (x,η) := hlocal x hx ξ η h
    rw [hEq]
    congr 1
    apply Finset.sum_congr rfl
    intro y hy
    have hy' : ‖y‖ < (t : ℝ)+3 := by simpa [U,Metric.mem_ball,dist_zero_right] using hs hy
    have hEq' : H (y,ξ) = H (y,η) := hlocal y hy'.le ξ η h
    rw [hEq']
  have hD := hTJ.sub hH
  have hsmall (q : Lab) (hq : q.1 ∈ A) (hV : q.2.stat (capTest j).1 ≤ height n) :
      ∃ (m : ℕ) (w : Fin m → ℂ),
        q.2.toMeasure.restrict B = (ofTuple w).toMeasure ∧
        |chartRep (fun x ξ => (T-H) (x,ξ)) m (q.1,w)| ≤ ε ∧
        ∀ u : Chart m, ‖u‖ ≤ 1 →
          |fderiv ℝ (chartRep (fun x ξ => (T-H) (x,ξ)) m) (q.1,w) u| ≤ ε := by
    obtain ⟨m,w,hw⟩ := exists_tuple_restrict q.2 0 ((j : ℝ)+1)
    have hw' := hw.trans (ofTuple_toMeasure (x := w)).symm
    have hm := card_le_of_countCut hw' hV
    let i : Fin (n+2) := ⟨m,by omega⟩
    have hp : ((q.1,w) : Chart i.val) ∈ K i := by
      refine ⟨hq,mem_univ_pi.mpr fun k => Metric.ball_subset_closedBall ?_⟩
      exact mem_window_of_tuple hw k
    have hh := herr i (q.1,w) hp
    dsimp only at hh
    have he' : (fun v : Chart m => β v.1 * chartRep (fun x ξ => H (x,ξ)) m v) =
        chartRep (fun x ξ => H (x,ξ)) m :=
      funext fun p => congrFun he (p.1,ofTuple p.2)
    rw [he'] at hh
    have hv : dist (chartRep (fun x ξ => T (x,ξ)) m (q.1,w))
        (chartRep (fun x ξ => H (x,ξ)) m (q.1,w)) < ε := by
      rw [dist_comm]
      simpa only [chartRep,Function.comp_apply,T,congrFun he (q.1,ofTuple w)] using hh.1
    have hd (u : Chart m) (hu : ‖u‖ ≤ 1) :
        dist (fderiv ℝ (chartRep (fun x ξ => T (x,ξ)) m) (q.1,w) u)
          (fderiv ℝ (chartRep (fun x ξ => H (x,ξ)) m) (q.1,w) u) < ε := by
      rw [dist_comm]
      exact hh.2 u hu
    exact ⟨m,w,hw',sub_chart hTJ hH hv hd⟩
  refine ⟨T,hT,⟨?_,?_,?_⟩⟩
  · intro q hq hV
    obtain ⟨m,w,hw,hv,hd⟩ := hsmall q hq hV
    have ht : ‖q.1‖ < (t : ℝ)+3 := by
      have hn : ‖q.1‖ ≤ (t : ℝ)+2 := by simpa [A,Metric.mem_closedBall,dist_zero_right] using hq
      linarith
    refine ⟨?_,?_⟩
    · rw [value_tuple (hLocD q.1 ht.le) hRB.le hw]
      exact hv
    · rw [physicalTag,(hasGradientAt_physicalTag_chart hD ht hLocD hRB c hw).gradient]
      exact norm_gradient_chart_le (direction_norm hc m) hε.le hd
  · intro q hq hV hz
    have ht : ‖q.1.1‖ < (t : ℝ)+3 := by
      have hn : ‖q.1.1‖ ≤ (t : ℝ)+2 := by simpa [A,Metric.mem_closedBall,dist_zero_right] using hq
      linarith
    by_cases hB : q.2 ∈ B
    · obtain ⟨m,w,hw,_,hd⟩ := hsmall q.1 hq hV
      obtain ⟨k,hk⟩ := exists_index_of_atom hw hz hB
      rw [indicator_of_mem hB]
      have hh := (hasGradientAt_other_chart hD (hLocD q.1.1 ht.le) hRB.le hw k).gradient
      rw [hk] at hh
      unfold otherGrad
      rw [hh]
      exact norm_gradient_chart_le (slot_norm m k) hε.le hd
    · rw [indicator_of_notMem hB]
      have he := other_const_outside (hLocD q.1.1 ht.le) hRB hz hB
      change ‖gradient (fun a => (T-H) (q.1.1,GinInst.kin.move (q.1.2,q.2) a)) 0‖ ≤ 0
      rw [he.gradient_eq,gradient_fun_const,norm_zero]
  · intro q hq
    change T q - H q = 0
    rw [hzero q (fun h => hq (Metric.closedBall_subset_closedBall (by linarith) h)),sub_zero]
    apply Finset.sum_eq_zero
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (fun h => hq (hbSupp ((hφ y hy).2.2.1 h))),zero_mul]


private theorem physicalTag_sub {H T : Lab → ℝ} (hH : JointLocal H) (hT : JointLocal T)
    (c : ℝ) (q : Lab) : physicalTag c (T-H) q = physicalTag c T q - physicalTag c H q := by
  have h₁ := (differentiable_tag hT c q).hasFDerivAt
  have h₂ := (differentiable_tag hH c q).hasFDerivAt
  change (InnerProductSpace.toDual ℝ ℂ).symm
      (fderiv ℝ ((fun a => T (tagStep c q a)) - (fun a => H (tagStep c q a))) 0) = _
  rw [(h₁.sub h₂).fderiv, map_sub]
  rfl

private theorem otherGrad_sub {H T : Lab → ℝ} (hH : JointLocal H) (hT : JointLocal T)
    (q : PointedLab) (hz : 1 ≤ q.1.2.toMeasure {q.2}) :
    otherGrad (T-H) q = otherGrad T q - otherGrad H q := by
  have h₁ := (differentiable_other hT q hz).hasFDerivAt
  have h₂ := (differentiable_other hH q hz).hasFDerivAt
  change (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ
    ((fun a => T (q.1.1,GinInst.kin.move (q.1.2,q.2) a)) -
     (fun a => H (q.1.1,GinInst.kin.move (q.1.2,q.2) a))) 0) = _
  rw [(h₁.sub h₂).fderiv, map_sub]
  rfl

private def tagMajorant (A : Set ℂ) (j : ℕ) (c C : ℝ) (q : Lab) : ℝ :=
  (tagWindow A).indicator 1 q + C * ‖(tagWindow A).indicator
    (fun p => c • GinInst.kin.D (fun ξ => ξ.stat (capTest j).1) p.2) q‖

private def otherMajorant (A B : Set ℂ) (j : ℕ) (C : ℝ) (q : PointedLab) : ℝ :=
  (pointedWindow A B).indicator 1 q + C * ‖(tagWindow A ×ˢ (univ : Set ℂ)).indicator
    (fun p => gradient (capTest j).1 p.2) q‖

private theorem cutoff_chart_value_le {H T : Lab → ℝ} {A B : Set ℂ} {j n : ℕ} {c ε : ℝ}
    (err : ChartError H T A B j n c ε) (hε : 0 ≤ ε) (q : Lab) :
    ‖countCut j n q.2 * (T-H) q‖ ≤ ε * (tagWindow A).indicator 1 q := by
  by_cases hq : q.1 ∈ A
  · rw [indicator_of_mem (show q ∈ tagWindow A from ⟨hq,mem_univ _⟩),Pi.one_apply,mul_one,
      Real.norm_eq_abs,abs_mul,abs_of_nonneg (countCut_nonneg _ _ _)]
    by_cases hsmall : q.2.stat (capTest j).1 ≤ height n
    · exact (mul_le_of_le_one_left (abs_nonneg _) (countCut_le_one _ _ _)).trans
        (err.value_tag q hq hsmall).1
    · rw [countCut_zero (le_of_lt (not_le.mp hsmall)),zero_mul]
      exact hε
  · rw [err.outside q hq,indicator_of_notMem (show q ∉ tagWindow A from fun h => hq h.1),
      mul_zero,mul_zero,norm_zero]

private theorem cutoff_chart_tag_le {H T : Lab → ℝ} (hE : JointLocal (T-H)) {A B : Set ℂ}
    (hA : IsClosed A) {j n : ℕ} {c ε C : ℝ}
    (err : ChartError H T A B j n c ε) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hSlope : ∀ k v, |slope k v| ≤ C / height k) (q : Lab) :
    ‖physicalTag c (fun q => countCut j n q.2 * (T-H) q) q‖ ≤ ε * tagMajorant A j c C q := by
  by_cases hq : q.1 ∈ A
  · have hW : q ∈ tagWindow A := ⟨hq,mem_univ _⟩
    rw [tagMajorant,indicator_of_mem hW,Pi.one_apply,indicator_of_mem hW,
      physicalTag_countCut_mul hE]
    by_cases hsmall : q.2.stat (capTest j).1 ≤ height n
    · have h := err.value_tag q hq hsmall
      have hs := (hSlope n (q.2.stat (capTest j).1)).trans
        (div_le_self hC (height_one_le n))
      calc
        _ ≤ ‖countCut j n q.2 • physicalTag c (T-H) q‖ +
            ‖((T-H) q * slope n (q.2.stat (capTest j).1)) •
              (c • GinInst.kin.D (fun ξ => ξ.stat (capTest j).1) q.2)‖ := norm_add_le _ _
        _ ≤ ε + (ε*C) * ‖c • GinInst.kin.D (fun ξ => ξ.stat (capTest j).1) q.2‖ := by
          rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,
            abs_of_nonneg (countCut_nonneg _ _ _)]
          exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (countCut_le_one _ _ _)).trans h.2)
            (mul_le_mul_of_nonneg_right (mul_le_mul h.1 hs (abs_nonneg _) hε) (norm_nonneg _))
        _ = _ := by ring
    · have hlt := not_le.mp hsmall
      rw [countCut_zero hlt.le,cutSlope_zero_of_lt hlt]
      simp only [zero_smul,mul_zero,add_zero,norm_zero]
      positivity
  · have hW : q ∉ tagWindow A := fun h => hq h.1
    rw [(valueGradient_zero_outside hA (fun p hp => by rw [err.outside p hp,mul_zero]) c q hq).2]
    simp [tagMajorant,indicator_of_notMem hW]

private theorem cutoff_chart_other_le {H T : Lab → ℝ} (hE : JointLocal (T-H))
    {A B : Set ℂ} {j n : ℕ} {c ε C : ℝ}
    (err : ChartError H T A B j n c ε) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hSlope : ∀ k v, |slope k v| ≤ C / height k) (q : PointedLab)
    (hz : 1 ≤ q.1.2.toMeasure {q.2}) :
    ‖otherGrad (fun q => countCut j n q.2 * (T-H) q) q‖ ≤ ε * otherMajorant A B j C q := by
  by_cases ht : q.1.1 ∈ A
  · have hW : q ∈ tagWindow A ×ˢ (univ : Set ℂ) := ⟨⟨ht,mem_univ _⟩,mem_univ _⟩
    rw [otherMajorant,indicator_of_mem hW,otherGrad_countCut_mul hE _ _ _ hz]
    by_cases hsmall : q.1.2.stat (capTest j).1 ≤ height n
    · have hv := (err.value_tag q.1 ht hsmall).1
      have hve := err.other q ht hsmall hz
      have hi : B.indicator (fun _ => ε) q.2 = ε * (pointedWindow A B).indicator 1 q := by
        by_cases hq : q.2 ∈ B <;> simp [hq,ht]
      have hs := (hSlope n (q.1.2.stat (capTest j).1)).trans
        (div_le_self hC (height_one_le n))
      calc
        _ ≤ ‖countCut j n q.1.2 • otherGrad (T-H) q‖ +
            ‖((T-H) q.1 * slope n (q.1.2.stat (capTest j).1)) • gradient (capTest j).1 q.2‖ :=
          norm_add_le _ _
        _ ≤ ε * (pointedWindow A B).indicator 1 q + (ε*C) * ‖gradient (capTest j).1 q.2‖ := by
          rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,
            abs_of_nonneg (countCut_nonneg _ _ _)]
          exact add_le_add
            ((mul_le_of_le_one_left (norm_nonneg _) (countCut_le_one _ _ _)).trans (hve.trans_eq hi))
            (mul_le_mul_of_nonneg_right (mul_le_mul hv hs (abs_nonneg _) hε) (norm_nonneg _))
        _ = _ := by ring
    · have hlt := not_le.mp hsmall
      rw [countCut_zero hlt.le,cutSlope_zero_of_lt hlt]
      simp only [zero_smul,mul_zero,add_zero,norm_zero]
      exact mul_nonneg hε (add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (mul_nonneg hC (norm_nonneg _)))
  · have hW : q ∉ tagWindow A ×ˢ (univ : Set ℂ) := fun h => ht h.1.1
    have hW' : q ∉ pointedWindow A B := fun h => ht h.1.1
    rw [other_zero_off_tag (fun p hp => by rw [err.outside p hp,mul_zero]) q ht]
    simp [otherMajorant,indicator_of_notMem hW,indicator_of_notMem hW']


private theorem approx_Lp {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    {μ : Measure A} {f : A → E} {F : ℕ → A → E} {m : A → ℝ}
    (hf : MemLp f 2 μ) (hm : MemLp m 2 μ) (hF : ∀ i, AEStronglyMeasurable (F i) μ)
    (hbd : ∀ i, ∀ᵐ x ∂μ, ‖F i x - f x‖ ≤ (1 / height i) * ‖m x‖) :
    ∃ h : ∀ i, MemLp (F i) 2 μ, Tendsto (fun i => (h i).toLp (F i)) atTop (𝓝 (hf.toLp f)) := by
  have hε (i : ℕ) : 1 / height i ≤ 1 := by
    exact div_le_one_of_le₀ (height_one_le i) (height_pos i).le
  have hdiff (i : ℕ) : MemLp (F i - f) 2 μ :=
    hm.of_le ((hF i).sub hf.aestronglyMeasurable)
      ((hbd i).mono fun x hx => hx.trans (mul_le_of_le_one_left (norm_nonneg _) (hε i)))
  have hg (i : ℕ) : MemLp (F i) 2 μ := by
    have h := (hdiff i).add hf
    rwa [sub_add_cancel] at h
  refine ⟨hg,tendsto_toLp_of_real_dominated hg hf hm (fun i =>
    (hbd i).mono fun x hx => hx.trans (mul_le_of_le_one_left (norm_nonneg _) (hε i))) ?_⟩
  have hAll := ae_all_iff.mpr hbd
  filter_upwards [hAll] with x hx
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) hx
  simpa only [height,zero_mul] using
    tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (‖m x‖)

/-- For a fixed count cutoff, one sequence of compact tag tensors approximates
the localized function in all three graph slots. -/
theorem exists_countCut_tensor_tendsto {c : ℝ} (hc : ‖c‖ ≤ 1)
    {μ : Measure Lab} {μs : Measure PointedLab} (hb : WindowBounds μ μs)
    {H : Lab → ℝ} (hH : JointLocal H) {t j : ℕ} {R : ℝ} (hRB : R < (j : ℝ)+1)
    (hlocal : ∀ x : ℂ, ‖x‖ ≤ (t : ℝ)+3 → IsLocal R (fun ξ => H (x,ξ)))
    (hzero : ∀ q : Lab, q.1 ∉ Metric.closedBall 0 ((t : ℝ)+1) → H q = 0) (n : ℕ)
    (h : GraphFields c μ μs (fun q => countCut j n q.2 * H q)) :
    ∃ T : ℕ → Lab → ℝ, (∀ i, T i ∈ LabTensor) ∧
      ∃ fields : ∀ i, GraphFields c μ μs (T i),
        Tendsto (fun i => (fields i).triple) atTop (𝓝 h.triple) := by
  classical
  let A : Set ℂ := Metric.closedBall 0 ((t : ℝ)+2)
  let B : Set ℂ := Metric.ball 0 ((j : ℝ)+1)
  let ε (i : ℕ) := 1 / height i
  have hp (i : ℕ) : 0 < ε i := by dsimp [ε,height]; positivity
  choose T hT hE using fun i => exists_chart_error hH hRB hlocal hzero hc (hp i) n
  let T' (i : ℕ) (q : Lab) := countCut j n q.2 * T i q
  let H' (q : Lab) := countCut j n q.2 * H q
  have hJ (i : ℕ) : JointLocal (T i) := by
    simpa only [shear_zero,Function.comp_id] using
      jointLocal_shear 0 (hT i)
  have hJ' (i : ℕ) := jointLocal_countCut (hJ i) j n
  have hH' := jointLocal_countCut hH j n
  obtain ⟨C,hC,hSlope⟩ := slope_bound
  have hmA : MeasurableSet A := measurableSet_closedBall
  have hmW : MeasurableSet (pointedWindow A B) :=
    (hmA.prod MeasurableSet.univ).prod measurableSet_ball
  have hMv : MemLp ((tagWindow A).indicator (1 : Lab → ℝ)) 2 μ :=
    memLp_indicator_const 2 (hmA.prod MeasurableSet.univ) 1
      (Or.inr (hb.tag hmA Metric.isBounded_closedBall))
  have hMg : MemLp (tagMajorant A j c C) 2 μ := by
    refine hMv.add ?_
    have hm := ((memLp_D_stat hb hmA Metric.isBounded_closedBall j).const_smul c).norm.const_smul C
    convert hm using 1
    funext q
    by_cases hq : q ∈ tagWindow A <;> simp [hq]
  have hMo : MemLp (otherMajorant A B j C) 2 μs :=
    (memLp_indicator_const 2 hmW (1 : ℝ)
      (Or.inr (hb.pointed hmA measurableSet_ball Metric.isBounded_closedBall Metric.isBounded_ball))).add
      ((memLp_other_stat hb hmA Metric.isBounded_closedBall j).norm.const_smul C)
  have hdiff (i : ℕ) : T' i - H' = fun q => countCut j n q.2 * (T i-H) q := by
    funext q
    exact (mul_sub _ _ _).symm
  have hvs (i : ℕ) : ∀ᵐ q ∂μ, ‖T' i q - H' q‖ ≤
      ε i * ‖(tagWindow A).indicator (1 : Lab → ℝ) q‖ := by
    apply Eventually.of_forall
    intro q
    change ‖(T' i - H') q‖ ≤ _
    rw [hdiff]
    exact (cutoff_chart_value_le (hE i) (hp i).le q).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (hp i).le)
  have hgs (i : ℕ) : ∀ᵐ q ∂μ, ‖physicalTag c (T' i) q - physicalTag c H' q‖ ≤
      ε i * ‖tagMajorant A j c C q‖ := by
    apply Eventually.of_forall
    intro q
    rw [← physicalTag_sub hH' (hJ' i),hdiff]
    exact (cutoff_chart_tag_le ((hJ i).sub hH) Metric.isClosed_closedBall (hE i)
      (hp i).le hC hSlope q).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (hp i).le)
  have hos (i : ℕ) : ∀ᵐ q ∂μs, ‖otherGrad (T' i) q - otherGrad H' q‖ ≤
      ε i * ‖otherMajorant A B j C q‖ := by
    filter_upwards [hb.atom] with q hq
    rw [← otherGrad_sub hH' (hJ' i) q hq,hdiff]
    exact (cutoff_chart_other_le ((hJ i).sub hH) (hE i) (hp i).le hC hSlope q hq).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (hp i).le)
  obtain ⟨hv,hvlim⟩ := approx_Lp (F := T') h.val hMv
    (fun i => (hJ' i).measurable.aestronglyMeasurable) hvs
  obtain ⟨hg,hglim⟩ := approx_Lp h.tag hMg
    (fun i => ((hJ' i).measurable_tag c).aestronglyMeasurable) hgs
  obtain ⟨ho,holim⟩ := approx_Lp h.other hMo
    (fun i => (hJ' i).aemeasurable_other hb.atom) hos
  exact ⟨T',fun i => countCut_mul_mem_LabTensor (hT i) j n,
    fun i => ⟨hv i,hg i,ho i⟩,hvlim.prodMk_nhds (hglim.prodMk_nhds holim)⟩

private theorem mem_closed_of_jointLocal {c : ℝ} (hc : ‖c‖ ≤ 1)
    {μ : Measure Lab} {μs : Measure PointedLab} (hb : WindowBounds μ μs)
    (S : Submodule ℝ (Lp ℝ 2 μ × (Lp ℂ 2 μ × Lp ℂ 2 μs)))
    (hS : ∀ {H : Lab → ℝ} (_ : H ∈ LabTensor) (h : GraphFields c μ μs H), h.triple ∈ S)
    {H : Lab → ℝ} (hH : JointLocal H) (h : GraphFields c μ μs H) :
    h.triple ∈ S.topologicalClosure := by
  apply S.isClosed_topologicalClosure.mem_of_tendsto (h.tendsto_clip hH hb.atom)
  apply Eventually.of_forall
  intro b
  obtain ⟨C,hC⟩ := tanhClip.bounded b
  let H' : Lab → ℝ := tanhClip.χ b ∘ H
  have hH' := jointLocal_clip hH b
  have hfields := h.clip hH hb.atom b
  obtain ⟨t,j,R,hRB,hlocal,hzero⟩ := choose_chart_data hH'
  obtain ⟨fields,hlim⟩ := hfields.exists_tendsto_countCut hH' hb
    (le_trans (abs_nonneg _) (hC 0)) (fun q => hC (H q)) j
  apply S.isClosed_topologicalClosure.mem_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  obtain ⟨T,hT,field,ht⟩ :=
    exists_countCut_tensor_tendsto hc hb hH' hRB hlocal hzero n (fields n)
  apply S.isClosed_topologicalClosure.mem_of_tendsto ht
  exact Eventually.of_forall fun i => S.le_topologicalClosure (hS (hT i) (field i))



theorem pull_xyRaw_mem_labClosure (F : xyD0) :
    U (xyGraphMap F) ∈ labGraph.topologicalClosure := by
  obtain ⟨hv,hg,ho⟩ := pull_recentre_memLp F
  have h : GraphFields 0 Γ Γsharp (F.1 ∘ I) := ⟨hv,(physicalTag_lab _) ▸ hg,ho⟩
  have hx : h.triple ∈ labGraph.topologicalClosure := by
    apply mem_closed_of_jointLocal (by simp) labWindowBounds labGraph _ (jointLocal_pull F.2.1) h
    intro H hH hV
    let f : LabD0 := ⟨H,hH,hV.val,(physicalTag_lab _) ▸ hV.tag,hV.other⟩
    refine ⟨f,Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · exact MemLp.toLp_congr f.2.2.1 hV.val (show H =ᵐ[Γ] H from EventuallyEq.rfl)
    · exact MemLp.toLp_congr f.2.2.2.1 hV.tag
        (EventuallyEq.of_eq (physicalTag_lab H).symm)
    · exact MemLp.toLp_congr f.2.2.2.2 hV.other
        (show otherGrad H =ᵐ[Γsharp] otherGrad H from EventuallyEq.rfl)
  suffices e : U (xyGraphMap F) = h.triple by rw [e]; exact hx
  obtain ⟨eV,eT,eO⟩ := U_representatives (xyGraphMap F)
  obtain ⟨fV,fT,fO⟩ := xyGraphMap_representatives F
  refine Prod.ext (Lp.ext ?_) (Prod.ext (Lp.ext ?_) (Lp.ext ?_))
  · exact eV.trans ((measurePreserving_I.quasiMeasurePreserving.ae_eq_comp fV).trans
      (MemLp.coeFn_toLp h.val).symm)
  · have e := measurePreserving_I.quasiMeasurePreserving.ae_eq_comp fT
    rw [← (pull_recentre_gradients F.2.1).1, ← physicalTag_lab] at e
    exact eT.trans (e.trans (MemLp.coeFn_toLp h.tag).symm)
  · have e := measurePreserving_Is.quasiMeasurePreserving.ae_eq_comp fO
    rw [← (pull_recentre_gradients F.2.1).2] at e
    exact eO.trans (e.trans (MemLp.coeFn_toLp h.other).symm)

/-- Every laboratory raw trial transports back to the independently defined
ordinary coupled graph closure. -/
theorem push_labRaw_mem_xyClosure (F : LabD0) :
    U.symm (graphMap F) ∈ xyGraph.topologicalClosure := by
  obtain ⟨hv,hg,ho⟩ := push_unrecentre_memLp F
  have h : GraphFields (-1) M Ms (F.1 ∘ J) := ⟨hv,(physicalTag_push F.2.1) ▸ hg,ho⟩
  have hx : h.triple ∈ xyGraph.topologicalClosure := by
    apply mem_closed_of_jointLocal (by norm_num) coupledWindowBounds xyGraph _ (jointLocal_push F.2.1) h
    intro H hH hV
    let f : xyD0 := ⟨H,hH,hV.val,(physicalTag_coupled hH) ▸ hV.tag,hV.other⟩
    refine ⟨f,Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · exact MemLp.toLp_congr f.2.2.1 hV.val (show H =ᵐ[M] H from EventuallyEq.rfl)
    · exact MemLp.toLp_congr f.2.2.2.1 hV.tag
        (EventuallyEq.of_eq (physicalTag_coupled hH).symm)
    · exact MemLp.toLp_congr f.2.2.2.2 hV.other
        (show otherGrad H =ᵐ[Ms] otherGrad H from EventuallyEq.rfl)
  suffices e : U.symm (graphMap F) = h.triple by rw [e]; exact hx
  obtain ⟨eV,eT,eO⟩ := U_symm_representatives (graphMap F)
  have fV : ((graphMap F).1 : Lab → ℝ) =ᵐ[Γ] F.1 := MemLp.coeFn_toLp F.2.2.1
  have fT : ((graphMap F).2.1 : Lab → ℂ) =ᵐ[Γ] tagGrad F.1 := MemLp.coeFn_toLp F.2.2.2.1
  have fO : ((graphMap F).2.2 : PointedLab → ℂ) =ᵐ[Γsharp] otherGrad F.1 := MemLp.coeFn_toLp F.2.2.2.2
  refine Prod.ext (Lp.ext ?_) (Prod.ext (Lp.ext ?_) (Lp.ext ?_))
  · exact eV.trans ((measurePreserving_J.quasiMeasurePreserving.ae_eq_comp fV).trans
      (MemLp.coeFn_toLp h.val).symm)
  · have e := measurePreserving_J.quasiMeasurePreserving.ae_eq_comp fT
    rw [← (push_unrecentre_gradients F.2.1).1, ← physicalTag_push F.2.1] at e
    exact eT.trans (e.trans (MemLp.coeFn_toLp h.tag).symm)
  · have e := measurePreserving_Js.quasiMeasurePreserving.ae_eq_comp fO
    rw [← (push_unrecentre_gradients F.2.1).2] at e
    exact eO.trans (e.trans (MemLp.coeFn_toLp h.other).symm)

end Ginibre.Dyn.CoupledCoreDensity
