import Ginibre.Dyn.MarkedCharts
import Ginibre.Dyn.CoupledCoreDensity
import Ginibre.Dyn.MarkedCounted

/-! Closed-form maps for local laboratory cutoffs and isolation sheets. -/

noncomputable section

namespace Ginibre.Dyn.MarkedChartsFull

open Filter Function MeasureTheory ProbabilityTheory Set
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core Ginibre.Static
open Ginibre.Dyn.UnmarkedCore Ginibre.Dyn.TaggedCore Ginibre.Dyn.MarkedCharts
open Ginibre.Dyn.CoupledCoreDensity
open scoped ContDiff ENNReal NNReal Topology RealInnerProductSpace Function CompactlySupported

local notation "μp" => particleMeasure mu
local notation "Ub" => UnmarkedForm.FormSpace
local notation "Mb" => TaggedForm.FormSpace
local notation "sqₑ" => TagLift.sq

open private integral_sq_lt_top memLp_of_integral_sq_lt_top sq_smul sq_mul
  from Ginibre.Dyn.TagLift
open private toLp_norm_sq atom_ae from Ginibre.Dyn.MarkedCharts

private theorem lintegral_pointed {f : PointedLab → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂Γsharp = ∫⁻ q, ∫⁻ z, f (q,z) ∂q.2.toMeasure ∂Γ := by
  have h := MarkedWindowBounds.lintegral_pointed_tag_window
    (A := Set.univ) MeasurableSet.univ hf
  simpa only [univ_prod_univ, Measure.restrict_univ] using h

private theorem measurePreserving_tag :
    MeasurePreserving (fun q : Lab => (kappa q,q.1)) Γ μp := by
  have hf := measurable_kappa.prodMk measurable_fst
  refine ⟨hf,?_⟩
  ext A hA
  let g : Conf × ℂ → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hA
  rw [show ((Measure.map _ Γ) A) = ∫⁻ q, g q ∂Measure.map (fun q : Lab => (kappa q,q.1)) Γ from
    (lintegral_indicator_one hA).symm,lintegral_map hg hf,
    lintegral_lab (show Measurable (fun q => g (kappa q,q.1)) from hg.comp hf)]
  have hi : ∫⁻ ξ, ∫⁻ x, g (kappa (atomLab ξ x),x) ∂ξ.toMeasure ∂mu =
      ∫⁻ ξ, ∫⁻ x, g (ξ,x) ∂ξ.toMeasure ∂mu := by
    apply lintegral_congr
    intro ξ
    apply lintegral_congr_ae
    filter_upwards [atom_ae ξ] with x hx
    rw [kappa_atomLab hx]
  change (∫⁻ ξ, ∫⁻ x, g (kappa (atomLab ξ x),x) ∂ξ.toMeasure ∂mu) = _
  rw [hi]
  have he : (∫⁻ p, g p ∂μp) = ∫⁻ ξ, ∫⁻ x, g (ξ,x) ∂ξ.toMeasure ∂mu := by
    rw [particleMeasure,Measure.lintegral_compProd hg]
    simp only [confKernel_apply]
  exact he.symm.trans (lintegral_indicator_one hA)

private theorem qmp_kappa : Measure.QuasiMeasurePreserving kappa Γ mu := by
  refine ⟨measurable_kappa, Measure.AbsolutelyContinuous.mk ?_⟩
  intro A hA hnull
  rw [Measure.map_apply measurable_kappa hA]
  have hh : ∀ᵐ q ∂Γ, kappa q ∉ A :=
    ae_reinsert hA.compl (ae_iff.2 (by simpa only [not_not,Set.ofPred_mem_eq] using hnull))
  change Γ {q | kappa q ∈ A} = 0
  simpa only [not_not] using ae_iff.mp hh

private theorem qmp_fst_pointed :
    Measure.QuasiMeasurePreserving (Prod.fst : PointedLab → Lab) Γsharp Γ := by
  refine ⟨measurable_fst,Measure.AbsolutelyContinuous.mk ?_⟩
  intro A hA hnull
  rw [Measure.map_apply measurable_fst hA]
  have ha : ∀ᵐ q ∂Γ, q ∉ A := ae_iff.2 (by simpa only [not_not,Set.ofPred_mem_eq] using hnull)
  have h := MarkedWindowBounds.ae_lift_lab hA.compl ha
  change Γsharp {q | q.1 ∈ A} = 0
  simpa only [not_not] using ae_iff.mp h

private theorem qmp_other :
    Measure.QuasiMeasurePreserving (fun p : PointedLab => (kappa p.1,p.2)) Γsharp μp := by
  let k : PointedLab → Conf × ℂ := fun p => (kappa p.1,p.2)
  have hk : Measurable k := (measurable_kappa.comp measurable_fst).prodMk measurable_snd
  refine ⟨hk,Measure.AbsolutelyContinuous.mk ?_⟩
  intro A hA hnull
  let f : Conf × ℂ → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hA
  let g (ξ : Conf) := ∫⁻ z, f (ξ,z) ∂ξ.toMeasure
  have hg : Measurable g := by
    simpa only [g,confKernel_apply] using hf.lintegral_kernel_prod_right' (κ := confKernel)
  have hg₀ : ∫⁻ ξ, g ξ ∂mu = 0 := by
    have he : (∫⁻ p, f p ∂μp) = 0 := (lintegral_indicator_one hA).trans hnull
    rw [particleMeasure,Measure.lintegral_compProd hf] at he
    simpa only [confKernel_apply,g] using he
  have hzero : ∀ᵐ ξ ∂mu, g ξ = 0 :=
    (lintegral_eq_zero_iff' hg.aemeasurable).mp hg₀
  rw [Measure.map_apply hk hA]
  have he : (∫⁻ p, (f ∘ k) p ∂Γsharp) = Γsharp (k ⁻¹' A) :=
    lintegral_indicator_one (hk hA)
  rw [← he,lintegral_pointed (hf.comp hk)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_reinsert (measurableSet_eq_fun hg measurable_const) hzero] with q hq
  change (∫⁻ z, f (kappa q,z) ∂q.2.toMeasure) = 0
  have hle : q.2.toMeasure ≤ (kappa q).toMeasure := Measure.le_add_right le_rfl
  exact le_antisymm ((lintegral_mono' hle le_rfl).trans hq.le) bot_le

/-- Turn a measurable fibrewise linear formula and its square-integral bound
into an operator on the actual L² classes. -/
private def fieldMap {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    {m : Measure X} {ν : Measure Y} {k : X → Y}
    (hk : Measure.QuasiMeasurePreserving k m ν)
    (B : X → E →ₗ[ℝ] F) (hm : Measurable (fun p : X × E => B p.1 p.2))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ (v : Y → E), Measurable v →
      (∫⁻ x, sqₑ (B x (v (k x))) ∂m) ≤ ENNReal.ofReal (C^2) * ∫⁻ y, sqₑ (v y) ∂ν) :
    Lp E 2 ν →L[ℝ] Lp F 2 m := by
  let f (v : Lp E 2 ν) : X → F := fun x => B x (v (k x))
  have hf (v : Lp E 2 ν) : MemLp (f v) 2 m := by
    have hv := (Lp.stronglyMeasurable v).measurable
    exact memLp_of_integral_sq_lt_top
      (hm.comp (measurable_id.prodMk (hv.comp hk.measurable))).aestronglyMeasurable
      ((hb v hv).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integral_sq_lt_top (Lp.memLp v))))
  let L : Lp E 2 ν →ₗ[ℝ] Lp F 2 m :=
    { toFun := fun v => (hf v).toLp _
      map_add' := fun v w => by
        rw [← MemLp.toLp_add (hf v) (hf w)]
        apply MemLp.toLp_congr
        filter_upwards [hk.ae_eq_comp (Lp.coeFn_add v w)] with x hx
        simp only [Function.comp_apply,Pi.add_apply] at hx
        simp only [f,hx,Pi.add_apply,map_add]
      map_smul' := fun c v => by
        change (hf (c • v)).toLp _ = c • (hf v).toLp _
        rw [← MemLp.toLp_const_smul c (hf v)]
        apply MemLp.toLp_congr
        filter_upwards [hk.ae_eq_comp (Lp.coeFn_smul c v)] with x hx
        simp only [Function.comp_apply,Pi.smul_apply] at hx
        simp only [f,hx,Pi.smul_apply,map_smul] }
  refine L.mkContinuous C fun v => ?_
  have h := hb v (Lp.stronglyMeasurable v).measurable
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (integral_sq_lt_top (Lp.memLp v)).ne) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg C),← TagLift.norm_Lp_sq] at h2
  have he : ‖L v‖ ^ 2 ≤ (C * ‖v‖)^2 := by
    change ‖(hf v).toLp _‖ ^ 2 ≤ _
    rw [toLp_norm_sq (hf v),mul_pow]
    exact h2
  nlinarith [norm_nonneg (L v), mul_nonneg hC (norm_nonneg v)]

private theorem fieldMap_ae {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    {m : Measure X} {ν : Measure Y} {k : X → Y}
    (hk : Measure.QuasiMeasurePreserving k m ν)
    (B : X → E →ₗ[ℝ] F) (hm : Measurable (fun p : X × E => B p.1 p.2))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ (v : Y → E), Measurable v →
      (∫⁻ x, sqₑ (B x (v (k x))) ∂m) ≤ ENNReal.ofReal (C^2) * ∫⁻ y, sqₑ (v y) ∂ν)
    (v : Lp E 2 ν) : (⇑(fieldMap hk B hm hC hb v)) =ᵐ[m] fun x => B x (v (k x)) := by
  have hv := (Lp.stronglyMeasurable v).measurable
  have h := memLp_of_integral_sq_lt_top
    (hm.comp (measurable_id.prodMk (hv.comp hk.measurable))).aestronglyMeasurable
    ((hb v hv).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integral_sq_lt_top (Lp.memLp v))))
  change (⇑(h.toLp _)) =ᵐ[m] _
  exact h.coeFn_toLp

open private shear_zero from Ginibre.Dyn.CoupledCoreDensity

private theorem pull_jointLocal {θ : Lab → ℝ} (hθ : θ ∈ LabTensor)
    {u : Conf → ℝ} (hu : u ∈ Csector) : JointLocal (pull θ u) := by
  obtain ⟨A,hA,hzero,j,hj⟩ := TaggedCutoff.labTensor_window hθ
  obtain ⟨R,hR⟩ := hu.2.1
  refine ⟨measurable_pull (measurable_of_mem_LabTensor hθ) hu.1,?_,?_,⟨A,hA,fun q hq => by
    simp [pull,hzero q hq]⟩⟩
  · intro n
    have hcons (p : LocalTensorApprox.Chart n) :
        kappa (p.1,ofTuple p.2) = ofTuple (Fin.cons p.1 p.2) := by
      apply Conf.ext
      change (ofTuple p.2).toMeasure + Measure.dirac p.1 = (ofTuple (Fin.cons p.1 p.2)).toMeasure
      simp [ofTuple_toMeasure, Ginibre.Finite.conf, Fin.sum_univ_succ, add_comm]
    have hm : ContDiff ℝ ∞ (fun p : LocalTensorApprox.Chart n => (Fin.cons p.1 p.2 : Fin (n+1) → ℂ)) := by
      refine contDiff_pi.2 fun i => Fin.cases ?_ (fun l => ?_) i
      · exact contDiff_fst
      · change ContDiff ℝ ∞ (fun p : LocalTensorApprox.Chart n => p.2 l)
        exact (contDiff_apply ℝ ℂ l).comp contDiff_snd
    have hθ' : JointLocal θ := by
      simpa only [shear_zero,Function.comp_id] using jointLocal_shear 0 hθ
    change ContDiff ℝ ∞ (fun p : LocalTensorApprox.Chart n =>
      θ (p.1,ofTuple p.2) * u (kappa (p.1,ofTuple p.2)))
    simp_rw [hcons]
    exact (hθ'.smooth n).mul ((hu.2.2 (n+1)).comp hm)
  · intro S
    refine ⟨max R (j+1),fun x _ ξ ζ h => ?_⟩
    have hzh : ξ.toMeasure.restrict (Metric.ball 0 R) = ζ.toMeasure.restrict (Metric.ball 0 R) := by
      have he := congrArg (fun m : Measure ℂ => m.restrict (Metric.ball 0 R)) h
      simpa only [Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
        inter_eq_left.2 (Metric.ball_subset_ball (le_max_left R (j+1)))] using he
    apply congrArg₂ (· * ·) ((hj x).mono (le_max_right R (j+1)) ξ ζ h)
    apply hR
    change (ξ.toMeasure + Measure.dirac x).restrict (Metric.ball 0 R) =
      (ζ.toMeasure + Measure.dirac x).restrict (Metric.ball 0 R)
    rw [Measure.restrict_add,Measure.restrict_add,hzh]

open private mem_closed_of_jointLocal from Ginibre.Dyn.CoupledCoreDensity

/-- The finite-chart approximants and the auxiliary count ceiling converge in
the full one-mark graph as soon as the three actual coordinate fields are L². -/
theorem pull_mem_marked_graph_of_fields {θ : Lab → ℝ} (hθ : θ ∈ LabTensor)
    {u : Conf → ℝ} (hu : u ∈ Csector)
    (h : GraphFields 0 Γ Γsharp (pull θ u)) : h.triple ∈ labGraph.topologicalClosure := by
  apply mem_closed_of_jointLocal (by simp) labWindowBounds labGraph _ (pull_jointLocal hθ hu) h
  intro H hH hV
  let f : LabD0 := ⟨H,hH,hV.val,(physicalTag_lab _) ▸ hV.tag,hV.other⟩
  refine ⟨f,Prod.ext rfl (Prod.ext ?_ rfl)⟩
  change tagClass f = hV.tag.toLp _
  unfold tagClass
  exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq (physicalTag_lab _).symm)

/-- A smooth compact-tag multiplier with controlled residual energy and
a bound on the number of contributing occurrences per full configuration. -/
structure Gate where
  θ : Lab → ℝ
  tensor : θ ∈ LabTensor
  nonneg : ∀ q, 0 ≤ θ q
  le_one : ∀ q, θ q ≤ 1
  count : ℝ≥0
  tagBound : ℝ≥0
  otherBound : ℝ≥0
  fibre : ∀ ξ : Conf, ξ.toMeasure {x | θ (atomLab ξ x) ≠ 0} ≤ ENNReal.ofReal count
  tag : ∀ q, sqₑ (tagGrad θ q) ≤ ENNReal.ofReal tagBound
  other : ∀ q, (∫⁻ z, sqₑ (otherGrad θ (q,z)) ∂q.2.toMeasure) ≤ ENNReal.ofReal otherBound

namespace Gate

variable (d : Gate)

theorem measurable : Measurable d.θ := measurable_of_mem_LabTensor d.tensor

theorem tag_zero {q : Lab} (h : d.θ q = 0) : tagGrad d.θ q = 0 := by
  have hm : IsLocalMin (fun t : ℂ => d.θ (q.1+t,q.2)) 0 :=
    Eventually.of_forall fun t => by simpa only [add_zero,Prod.eta,h] using d.nonneg (q.1+t,q.2)
  simp [tagGrad,gradient,hm.fderiv_eq_zero]

theorem other_zero {q : Lab} {z : ℂ} (hz : 1 ≤ q.2.toMeasure {z})
    (h : d.θ q = 0) : otherGrad d.θ (q,z) = 0 := by
  have h0 : GinInst.kin.move (q.2,z) 0 = q.2 := by
    simpa only [GinInst.kin,add_zero] using (show GinInst.addDirac (eraseAt q.2 z) z = q.2 from kappa_atomLab hz)
  have hm : IsLocalMin (fun t : ℂ => d.θ (q.1,GinInst.kin.move (q.2,z) t)) 0 :=
    Eventually.of_forall fun t => by simpa only [h0,Prod.eta,h] using d.nonneg (q.1,GinInst.kin.move (q.2,z) t)
  simp [otherGrad,gradient,hm.fderiv_eq_zero]

private def active : Set Lab := {q | d.θ q ≠ 0}

private theorem measurableSet_active : MeasurableSet d.active :=
  (measurableSet_eq_fun d.measurable measurable_const).compl

private theorem lintegral_active {f : Conf → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, d.active.indicator (f ∘ kappa) q ∂Γ) ≤ ENNReal.ofReal d.count * ∫⁻ ξ, f ξ ∂mu := by
  classical
  rw [lintegral_lab ((hf.comp measurable_kappa).indicator d.measurableSet_active)]
  calc
    _ = ∫⁻ ξ, f ξ * ξ.toMeasure {x | d.θ (atomLab ξ x) ≠ 0} ∂mu := by
      apply lintegral_congr
      intro ξ
      have hA : MeasurableSet {x | d.θ (atomLab ξ x) ≠ 0} :=
        (measurable_atomLab.comp (measurable_const.prodMk measurable_id)) d.measurableSet_active
      have he : ∫⁻ x, d.active.indicator (f ∘ kappa) (atomLab ξ x) ∂ξ.toMeasure =
          ∫⁻ x, f ξ * ({x | d.θ (atomLab ξ x) ≠ 0} : Set ℂ).indicator (fun _ => 1) x ∂ξ.toMeasure := by
        apply lintegral_congr_ae
        filter_upwards [atom_ae ξ] with x hx
        by_cases hh : d.θ (atomLab ξ x) = 0
        · simp [active,hh]
        · simp [active,hh,kappa_atomLab hx]
      rw [he,lintegral_const_mul _ (measurable_const.indicator hA)]
      exact congrArg (f ξ * ·) (lintegral_indicator_one hA)
    _ ≤ ∫⁻ ξ, ENNReal.ofReal d.count * f ξ ∂mu :=
      lintegral_mono fun ξ => by rw [mul_comm]; exact mul_le_mul_left (d.fibre ξ) _
    _ = _ := lintegral_const_mul _ hf

private theorem lintegral_active_weight {f : Conf → ℝ≥0∞} (hf : Measurable f)
    {w : Lab → ℝ≥0∞} (C : ℝ≥0) (hb : ∀ q, w q ≤ ENNReal.ofReal C)
    (hzero : ∀ q ∉ d.active, w q = 0) :
    (∫⁻ q, w q * f (kappa q) ∂Γ) ≤ ENNReal.ofReal (C * d.count) * ∫⁻ ξ, f ξ ∂mu := by
  calc
    _ ≤ ∫⁻ q, ENNReal.ofReal C * d.active.indicator (f ∘ kappa) q ∂Γ := by
      apply lintegral_mono
      intro q
      change w q * f (kappa q) ≤ ENNReal.ofReal C * d.active.indicator (f ∘ kappa) q
      by_cases hq : q ∈ d.active
      · rw [indicator_of_mem hq]
        exact mul_le_mul_left (hb q) _
      · rw [indicator_of_notMem hq,hzero q hq,zero_mul,mul_zero]
    _ ≤ _ := by
      rw [lintegral_const_mul _ ((hf.comp measurable_kappa).indicator d.measurableSet_active),
        ENNReal.ofReal_mul C.coe_nonneg,mul_assoc]
      exact mul_le_mul_right (d.lintegral_active hf) _

private theorem sq_theta_le (q : Lab) : sqₑ (d.θ q) ≤ 1 := by
  rw [TagLift.sq_eq_ofReal,← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.norm_of_nonneg (d.nonneg q)]
  exact (pow_le_pow_left₀ (d.nonneg q) (d.le_one q) 2).trans (by norm_num)

private theorem lintegral_value {f : Conf → ℝ} (hf : Measurable f) :
    (∫⁻ q, sqₑ (d.θ q * f (kappa q)) ∂Γ) ≤ ENNReal.ofReal d.count * ∫⁻ ξ, sqₑ (f ξ) ∂mu := by
  simp_rw [sq_mul]
  have h := d.lintegral_active_weight (TagLift.measurable_sq.comp hf) 1
    (fun q => by simpa using d.sq_theta_le q)
    (fun q hq => by rw [show d.θ q = 0 from not_not.mp hq,TagLift.sq_zero])
  simpa using h

private theorem lintegral_tag_grad {f : Conf × ℂ → ℂ} (hf : Measurable f) :
    (∫⁻ q, sqₑ (d.θ q • f (kappa q,q.1)) ∂Γ) ≤ ∫⁻ p, sqₑ (f p) ∂μp := by
  calc
    _ ≤ ∫⁻ q, sqₑ (f (kappa q,q.1)) ∂Γ := by
      apply lintegral_mono
      intro q
      change sqₑ (d.θ q • f (kappa q,q.1)) ≤ sqₑ (f (kappa q,q.1))
      rw [sq_smul]
      simpa only [one_mul] using mul_le_mul_left (d.sq_theta_le q) (sqₑ (f (kappa q,q.1)))
    _ = _ := measurePreserving_tag.lintegral_comp (TagLift.measurable_sq.comp hf)

private theorem lintegral_tag_extra {f : Conf → ℝ} (hf : Measurable f) :
    (∫⁻ q, sqₑ (f (kappa q) • tagGrad d.θ q) ∂Γ) ≤
      ENNReal.ofReal (d.tagBound * d.count) * ∫⁻ ξ, sqₑ (f ξ) ∂mu := by
  simp_rw [sq_smul, mul_comm (sqₑ (f _))]
  exact d.lintegral_active_weight (TagLift.measurable_sq.comp hf) _ d.tag
    (fun q hq => by rw [d.tag_zero (not_not.mp hq),TagLift.sq_zero])

private theorem lintegral_other_grad {f : Conf × ℂ → ℂ} (hf : Measurable f) :
    (∫⁻ p, sqₑ (d.θ p.1 • f (kappa p.1,p.2)) ∂Γsharp) ≤
      ENNReal.ofReal d.count * ∫⁻ p, sqₑ (f p) ∂μp := by
  have hm : Measurable (fun p : PointedLab => sqₑ (d.θ p.1 • f (kappa p.1,p.2))) :=
    TagLift.measurable_sq.comp ((d.measurable.comp measurable_fst).smul
      (hf.comp ((measurable_kappa.comp measurable_fst).prodMk measurable_snd)))
  rw [lintegral_pointed hm]
  let g (ξ : Conf) := ∫⁻ z, sqₑ (f (ξ,z)) ∂ξ.toMeasure
  have hG : Measurable g := by
    simpa only [g,confKernel_apply,Function.comp_apply] using
      (TagLift.measurable_sq.comp hf).lintegral_kernel_prod_right' (κ := confKernel)
  calc
    _ ≤ ∫⁻ q, d.active.indicator (g ∘ kappa) q ∂Γ := by
      apply lintegral_mono
      intro q
      by_cases hq : d.θ q = 0
      · simp [hq,active]
      · rw [indicator_of_mem (show q ∈ d.active from hq)]
        have hle : q.2.toMeasure ≤ (kappa q).toMeasure := Measure.le_add_right le_rfl
        apply (lintegral_mono' (le_refl q.2.toMeasure) ?_).trans (lintegral_mono' hle le_rfl)
        intro z
        change sqₑ (d.θ q • f (kappa q,z)) ≤ sqₑ (f (kappa q,z))
        rw [sq_smul]
        simpa only [one_mul] using mul_le_mul_left (d.sq_theta_le q) (sqₑ (f (kappa q,z)))
    _ ≤ _ := by
      have h : ∫⁻ ξ, g ξ ∂mu = ∫⁻ p, sqₑ (f p) ∂μp := by
        rw [particleMeasure, Measure.lintegral_compProd (f := fun p => sqₑ (f p))
          (TagLift.measurable_sq.comp hf)]
        simp only [g,confKernel_apply]
      exact h ▸ d.lintegral_active hG

private theorem lintegral_other_extra {f : Conf → ℝ} (hf : Measurable f) :
    (∫⁻ p, sqₑ (f (kappa p.1) • otherGrad d.θ p) ∂Γsharp) ≤
      ENNReal.ofReal (d.otherBound * d.count) * ∫⁻ ξ, sqₑ (f ξ) ∂mu := by
  let w (q : Lab) := ∫⁻ z, sqₑ (otherGrad d.θ (q,z)) ∂q.2.toMeasure
  have hm : Measurable (fun p : PointedLab => sqₑ (f (kappa p.1) • otherGrad d.θ p)) :=
    TagLift.measurable_sq.comp ((hf.comp (measurable_kappa.comp measurable_fst)).smul
      (measurable_otherGrad d.tensor))
  rw [lintegral_pointed hm]
  calc
    _ = ∫⁻ q, w q * sqₑ (f (kappa q)) ∂Γ := by
      apply lintegral_congr
      intro q
      have hrow : Measurable (fun z => sqₑ (otherGrad d.θ (q,z))) :=
        TagLift.measurable_sq.comp ((measurable_otherGrad d.tensor).comp (measurable_const.prodMk measurable_id))
      simp_rw [sq_smul]
      rw [lintegral_const_mul _ hrow, mul_comm]
    _ ≤ _ := d.lintegral_active_weight (TagLift.measurable_sq.comp hf) _ d.other fun q hq => by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [atom_ae q.2] with z hz
      simp only [d.other_zero hz (not_not.mp hq),TagLift.sq_zero,Pi.zero_apply]

end Gate

section CoordinateOperators

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]
  {m : Measure X} {ν : Measure Y} {k : X → Y}

private def scalarMap (hk : Measure.QuasiMeasurePreserving k m ν)
    (a : X → ℝ) (ha : Measurable a) (C : ℝ≥0)
    (hb : ∀ (v : Y → E), Measurable v →
      (∫⁻ x, sqₑ (a x • v (k x)) ∂m) ≤ ENNReal.ofReal C * ∫⁻ y, sqₑ (v y) ∂ν) :
    Lp E 2 ν →L[ℝ] Lp E 2 m :=
  fieldMap hk (fun x => a x • LinearMap.id) ((ha.comp measurable_fst).smul measurable_snd)
    (Real.sqrt_nonneg C) (fun v hv => by
      change (∫⁻ x, sqₑ (a x • v (k x)) ∂m) ≤ ENNReal.ofReal ((Real.sqrt C)^2) * _
      simpa only [Real.sq_sqrt C.coe_nonneg] using hb v hv)

private theorem scalarMap_ae (hk : Measure.QuasiMeasurePreserving k m ν)
    (a : X → ℝ) (ha : Measurable a) (C : ℝ≥0)
    (hb : ∀ (v : Y → E), Measurable v →
      (∫⁻ x, sqₑ (a x • v (k x)) ∂m) ≤ ENNReal.ofReal C * ∫⁻ y, sqₑ (v y) ∂ν)
    (v : Lp E 2 ν) : (⇑(scalarMap hk a ha C hb v)) =ᵐ[m] fun x => a x • v (k x) :=
  fieldMap_ae _ _ _ _ _ _

private def vectorMap (hk : Measure.QuasiMeasurePreserving k m ν)
    (a : X → E) (ha : Measurable a) (C : ℝ≥0)
    (hb : ∀ (v : Y → ℝ), Measurable v →
      (∫⁻ x, sqₑ (v (k x) • a x) ∂m) ≤ ENNReal.ofReal C * ∫⁻ y, sqₑ (v y) ∂ν) :
    Lp ℝ 2 ν →L[ℝ] Lp E 2 m :=
  fieldMap hk (fun x => (LinearMap.id (R := ℝ) (M := ℝ)).smulRight (a x))
    (measurable_snd.smul (ha.comp measurable_fst)) (Real.sqrt_nonneg C)
    (fun v hv => by
      change (∫⁻ x, sqₑ (v (k x) • a x) ∂m) ≤ ENNReal.ofReal ((Real.sqrt C)^2) * _
      simpa only [Real.sq_sqrt C.coe_nonneg] using hb v hv)

private theorem vectorMap_ae (hk : Measure.QuasiMeasurePreserving k m ν)
    (a : X → E) (ha : Measurable a) (C : ℝ≥0)
    (hb : ∀ (v : Y → ℝ), Measurable v →
      (∫⁻ x, sqₑ (v (k x) • a x) ∂m) ≤ ENNReal.ofReal C * ∫⁻ y, sqₑ (v y) ∂ν)
    (v : Lp ℝ 2 ν) : (⇑(vectorMap hk a ha C hb v)) =ᵐ[m] fun x => v (k x) • a x :=
  fieldMap_ae _ _ _ _ _ _

end CoordinateOperators

namespace Gate

variable (d : Gate)

private def valueMap : UnmarkedForm.V →L[ℝ] LabH :=
  scalarMap qmp_kappa d.θ d.measurable d.count (fun _ h => d.lintegral_value h)

private def tagMap : UnmarkedForm.H →L[ℝ] Lp ℂ 2 Γ :=
  scalarMap measurePreserving_tag.quasiMeasurePreserving d.θ d.measurable 1
    (fun _ h => by simpa using d.lintegral_tag_grad h)

private def otherMap : UnmarkedForm.H →L[ℝ] Lp ℂ 2 Γsharp :=
  scalarMap qmp_other (d.θ ∘ Prod.fst) (d.measurable.comp measurable_fst) d.count
    (fun _ h => d.lintegral_other_grad h)

private def tagExtra : UnmarkedForm.V →L[ℝ] Lp ℂ 2 Γ :=
  vectorMap qmp_kappa (tagGrad d.θ) (measurable_tagGrad d.tensor) (d.tagBound*d.count)
    (fun _ h => d.lintegral_tag_extra h)

private def otherExtra : UnmarkedForm.V →L[ℝ] Lp ℂ 2 Γsharp :=
  vectorMap (qmp_kappa.comp qmp_fst_pointed) (otherGrad d.θ) (measurable_otherGrad d.tensor)
    (d.otherBound*d.count) (fun _ h => d.lintegral_other_extra h)

private def pullFields : Ub →L[ℝ] LabH × LabK :=
  (d.valueMap.comp UnmarkedForm.i).prod
    (((d.tagExtra.comp UnmarkedForm.i) + (d.tagMap.comp UnmarkedForm.grad)).prod
      ((d.otherExtra.comp UnmarkedForm.i) + (d.otherMap.comp UnmarkedForm.grad)))

private theorem pullFields_val (u : Ub) :
    (⇑(d.pullFields u).1) =ᵐ[Γ] fun q => pull d.θ (UnmarkedForm.i u) q :=
  scalarMap_ae qmp_kappa d.θ d.measurable d.count
    (fun _ h => d.lintegral_value h) (UnmarkedForm.i u)

private theorem pullFields_tag (u : Ub) :
    (⇑(d.pullFields u).2.1) =ᵐ[Γ] (fun q =>
      UnmarkedForm.i u (kappa q) • tagGrad d.θ q +
        d.θ q • UnmarkedForm.grad u (kappa q,q.1)) := by
  have h₁ := vectorMap_ae qmp_kappa (tagGrad d.θ) (measurable_tagGrad d.tensor)
    (d.tagBound*d.count) (fun _ h => d.lintegral_tag_extra h) (UnmarkedForm.i u)
  have h₂ := scalarMap_ae measurePreserving_tag.quasiMeasurePreserving d.θ d.measurable 1
    (fun _ h => by simpa using d.lintegral_tag_grad h) (UnmarkedForm.grad u)
  exact (Lp.coeFn_add (d.tagExtra (UnmarkedForm.i u)) (d.tagMap (UnmarkedForm.grad u))).trans
    (h₁.fun_add h₂)

private theorem pullFields_other (u : Ub) :
    (⇑(d.pullFields u).2.2) =ᵐ[Γsharp] (fun p =>
      UnmarkedForm.i u (kappa p.1) • otherGrad d.θ p +
        d.θ p.1 • UnmarkedForm.grad u (kappa p.1,p.2)) := by
  have h₁ := vectorMap_ae (qmp_kappa.comp qmp_fst_pointed) (otherGrad d.θ)
    (measurable_otherGrad d.tensor) (d.otherBound*d.count)
    (fun _ h => d.lintegral_other_extra h) (UnmarkedForm.i u)
  have h₂ := scalarMap_ae qmp_other (d.θ ∘ Prod.fst) (d.measurable.comp measurable_fst)
    d.count (fun _ h => d.lintegral_other_grad h) (UnmarkedForm.grad u)
  exact (Lp.coeFn_add (d.otherExtra (UnmarkedForm.i u)) (d.otherMap (UnmarkedForm.grad u))).trans
    (h₁.fun_add h₂)

private theorem pullFields_core (f : D0Subtype mu) :
    d.pullFields (UnmarkedForm.coreEmbed f) ∈ labGraph.topologicalClosure := by
  let u := UnmarkedForm.coreEmbed f
  let z := d.pullFields u
  let w := pull d.θ f.val
  have hv : (⇑(UnmarkedForm.i u)) =ᵐ[mu] f.val := by
    rw [UnmarkedForm.i_coreEmbed]
    exact MemLp.coeFn_toLp f.2.2.1
  have hg : (⇑(UnmarkedForm.grad u)) =ᵐ[μp] particleGrad f.val := by
    rw [UnmarkedForm.grad_coreEmbed]
    exact MemLp.coeFn_toLp f.2.2.2
  have wv : (⇑z.1) =ᵐ[Γ] w := by
    filter_upwards [d.pullFields_val u,qmp_kappa.ae_eq_comp hv] with q h₁ h₂
    change _ = pull d.θ f.val q
    simp only [Function.comp_apply] at h₂
    rw [h₁,pull,pull,h₂]
  have wt : (⇑z.2.1) =ᵐ[Γ] physicalTag 0 w := by
    filter_upwards [d.pullFields_tag u,qmp_kappa.ae_eq_comp hv,
        measurePreserving_tag.quasiMeasurePreserving.ae_eq_comp hg] with q h₁ h₂ h₃
    simp only [Function.comp_apply] at h₂ h₃
    rw [h₁,h₂,h₃,physicalTag_lab,tagGrad_pull d.tensor f.2.1]
  have wo : (⇑z.2.2) =ᵐ[Γsharp] otherGrad w := by
    filter_upwards [d.pullFields_other u,(qmp_kappa.comp qmp_fst_pointed).ae_eq_comp hv,
        qmp_other.ae_eq_comp hg,otherGrad_pull d.tensor f.2.1] with p h₁ h₂ h₃ h₄
    simp only [Function.comp_apply] at h₂ h₃
    exact h₁.trans (by rw [h₄, h₂,h₃])
  let hw : GraphFields 0 Γ Γsharp w :=
    ⟨(Lp.memLp z.1).ae_eq wv,(Lp.memLp z.2.1).ae_eq wt,(Lp.memLp z.2.2).ae_eq wo⟩
  have he : z = hw.triple :=
    Prod.ext (Lp.ext (wv.trans (MemLp.coeFn_toLp hw.val).symm)) <| Prod.ext
      (Lp.ext (wt.trans (MemLp.coeFn_toLp hw.tag).symm))
      (Lp.ext (wo.trans (MemLp.coeFn_toLp hw.other).symm))
  change z ∈ labGraph.topologicalClosure
  rw [he]
  exact pull_mem_marked_graph_of_fields d.tensor f.2.1 hw

private theorem pullFields_mem (u : Ub) :
    d.pullFields u ∈ labGraph.topologicalClosure :=
  UnmarkedForm.denseRange_coreEmbed.induction_on (p := fun u => d.pullFields u ∈ labGraph.topologicalClosure)
    u (labGraph.isClosed_topologicalClosure.preimage d.pullFields.continuous)
    fun f => d.pullFields_core f

open private unweight from Ginibre.Dyn.TaggedForm

/-- Bounded localized pullback on the full closed ordinary form domain. -/
def Ltheta : Ub →L[ℝ] Mb :=
  (unweight.symm.toContinuousLinearMap.comp d.pullFields).codRestrict TaggedForm.formSubspace
    (fun u => by
      change unweight (unweight.symm (d.pullFields u)) ∈ labGraph.topologicalClosure
      rw [unweight.apply_symm_apply]
      exact d.pullFields_mem u)

private theorem Ltheta_eq (u : Ub) : d.Ltheta u = TaggedForm.ofGraph (d.pullFields u) (d.pullFields_mem u) :=
  rfl

theorem Ltheta_value (u : Ub) :
    (⇑(TaggedForm.i (d.Ltheta u))) =ᵐ[Γ] pull d.θ (UnmarkedForm.i u) := by
  rw [d.Ltheta_eq,TaggedForm.i_ofGraph]
  exact d.pullFields_val u

theorem Ltheta_tag (u : Ub) :
    (⇑(TaggedForm.tagDer (d.Ltheta u))) =ᵐ[Γ] (fun q =>
      UnmarkedForm.i u (kappa q) • tagGrad d.θ q +
        d.θ q • UnmarkedForm.grad u (kappa q,q.1)) := by
  rw [d.Ltheta_eq,TaggedForm.tagDer_ofGraph]
  exact d.pullFields_tag u

theorem Ltheta_other (u : Ub) :
    (⇑(TaggedForm.otherDer (d.Ltheta u))) =ᵐ[Γsharp] (fun p =>
      UnmarkedForm.i u (kappa p.1) • otherGrad d.θ p +
        d.θ p.1 • UnmarkedForm.grad u (kappa p.1,p.2)) := by
  rw [d.Ltheta_eq,TaggedForm.otherDer_ofGraph]
  exact d.pullFields_other u

theorem cap_pull_plateau {V : Set Lab} (hV : IsOpen V) (hv : EqOn d.θ 1 V) (A : Set Conf) :
    TaggedForm.markedForm.cap (V ∩ kappa ⁻¹' A) ≤
      ENNReal.ofReal ((‖d.Ltheta‖+1)^2) * GinForm.ginForm.cap A := by
  apply cap_lab_pull_of_map hV d.θ hv d.Ltheta d.Ltheta_value (by positivity)
  intro u
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((d.Ltheta.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u))) 2

end Gate

section SmoothGates

open private gradient_eq_zero_outside continuous_gradient from Ginibre.Dyn.TagLift
open private hasGradientAt_scomp from Ginibre.Dyn.CoupledCoreDensity

private def sqBump {a : ℂ} (b : ContDiffBump a) : C_c(ℂ,ℝ) :=
  let f : C_c(ℂ,ℝ) := ⟨⟨b,b.continuous⟩,b.hasCompactSupport⟩
  f*f

private theorem sqBump_smooth {a : ℂ} (b : ContDiffBump a) :
    ContDiff ℝ ∞ (sqBump b : ℂ → ℝ) :=
  b.contDiff.mul b.contDiff

private theorem sqBump_nonneg {a : ℂ} (b : ContDiffBump a) (x : ℂ) : 0 ≤ sqBump b x :=
  mul_nonneg b.nonneg b.nonneg

private theorem bump_grad_bound {a : ℂ} (b : ContDiffBump a) :
    ∃ M : ℝ≥0, ∀ z, ‖gradient (b : ℂ → ℝ) z‖ ≤ M := by
  have hs : HasCompactSupport (gradient (b : ℂ → ℝ)) := HasCompactSupport.intro b.hasCompactSupport
    fun _ hz => gradient_eq_zero_outside hz
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous (continuous_gradient b.contDiff)
  exact ⟨⟨M,(norm_nonneg _).trans (hM a)⟩,hM⟩

private theorem sqBump_gradient_le {a : ℂ} (b : ContDiffBump a) {M : ℝ≥0}
    (hM : ∀ z, ‖gradient (b : ℂ → ℝ) z‖ ≤ M) (z : ℂ) :
    ‖gradient (sqBump b : ℂ → ℝ) z‖^2 ≤ 4 * (M : ℝ)^2 * sqBump b z := by
  have h := (((b.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) z).hasFDerivAt.mul
    ((b.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) z).hasFDerivAt).fderiv
  change fderiv ℝ (sqBump b : ℂ → ℝ) z = _ at h
  have he : gradient (sqBump b : ℂ → ℝ) z = (2*b z) • gradient (b : ℂ → ℝ) z := by
    unfold gradient
    rw [h,map_add,map_smul,← add_smul,two_mul]
  rw [he,norm_smul,Real.norm_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) b.nonneg),mul_pow]
  change (2 * b z)^2 * ‖gradient (b : ℂ → ℝ) z‖^2 ≤ 4 * (M : ℝ)^2 * (b z * b z)
  calc
    _ ≤ (2 * b z)^2 * (M : ℝ)^2 := by gcongr; exact hM z
    _ = _ := by ring

private def bumpGateRaw {a : ℂ} (β b : ContDiffBump a) (h : ℝ) : Lab → ℝ :=
  fun q => β q.1 * TaggedCutoff.χ (q.2.stat (sqBump b) / h)

private theorem bumpGateRaw_tensor {a : ℂ} (β b : ContDiffBump a) (h : ℝ) :
    bumpGateRaw β b h ∈ LabTensor :=
  tensor_mem_LabTensor β.contDiff β.hasCompactSupport
    (TaggedForm.scaled_cutoff_mem_Csector ConfFormNest.nestCutoff.contDiff
      (TaggedCutoff.stat_mem_Csector (sqBump b) (sqBump_smooth b)) h)

private theorem stat_addDirac (f : C_c(ℂ,ℝ)) (q : Lab) :
    (kappa q).stat f = q.2.stat f + f q.1 := by
  change (∫ z, f z ∂(q.2.toMeasure + Measure.dirac q.1)) = _
  rw [integral_add_measure (q.2.integrable f) (integrable_dirac (by simp)),integral_dirac]
  rfl

private theorem tagGrad_bumpGateRaw {a : ℂ} (β b : ContDiffBump a) (h : ℝ) (q : Lab) :
    tagGrad (bumpGateRaw β b h) q =
      TaggedCutoff.χ (q.2.stat (sqBump b) / h) • gradient (β : ℂ → ℝ) q.1 := by
  have hd := ((((β.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (q.1+0)).hasFDerivAt).comp 0
    ((hasFDerivAt_id (0 : ℂ)).const_add q.1)).mul_const
      (TaggedCutoff.χ (q.2.stat (sqBump b) / h))
  unfold tagGrad gradient
  change (InnerProductSpace.toDual ℝ ℂ).symm
    (fderiv ℝ (fun t : ℂ => β (q.1+t) * TaggedCutoff.χ (q.2.stat (sqBump b) / h)) 0) = _
  rw [show fderiv ℝ (fun t : ℂ => β (q.1+t) * TaggedCutoff.χ (q.2.stat (sqBump b) / h)) 0 = _ from hd.fderiv]
  simp [ContinuousLinearMap.comp_id]

private theorem residualGrad_bumpGateRaw {a : ℂ} (β b : ContDiffBump a) (h : ℝ)
    (q : Lab) (z : ℂ) (hz : 1 ≤ q.2.toMeasure {z}) :
    otherGrad (bumpGateRaw β b h) (q,z) =
      (β q.1 * (deriv TaggedCutoff.χ (q.2.stat (sqBump b) / h) / h)) •
        gradient (sqBump b : ℂ → ℝ) z := by
  let f (t : ℂ) := (GinInst.kin.move (q.2,z) t).stat (sqBump b)
  have hf : HasGradientAt f (gradient (sqBump b : ℂ → ℝ) z) 0 := by
    have he : f = fun t => (eraseAt q.2 z).stat (sqBump b) + sqBump b (z+t) :=
      funext fun t => stat_addDirac _ (z+t,eraseAt q.2 z)
    rw [he,hasGradientAt_iff_hasFDerivAt]
    have hd := (((sqBump_smooth b).differentiable (by simp) (z+0)).hasFDerivAt).comp 0
      ((hasFDerivAt_id (0 : ℂ)).const_add z)
    simpa [gradient] using hd.const_add ((eraseAt q.2 z).stat (sqBump b))
  have hf0 : f 0 = q.2.stat (sqBump b) := by
    change (kappa (z+0,eraseAt q.2 z)).stat _ = _
    rw [add_zero]
    exact congrArg (fun ξ : Conf => ξ.stat (sqBump b)) (kappa_atomLab hz)
  let c (s : ℝ) := β q.1 * TaggedCutoff.χ (s / h)
  have hc : HasDerivAt c (β q.1 * (deriv TaggedCutoff.χ (q.2.stat (sqBump b) / h) / h)) (f 0) := by
    have hd := (((ConfFormNest.nestCutoff.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (f 0 / h)).hasDerivAt).comp
      (f 0) ((hasDerivAt_id (f 0)).div_const h)
    have hh := hd.const_mul (β q.1)
    simpa only [c,Function.comp_apply,id_eq,one_div,div_eq_mul_inv,hf0,one_mul] using hh
  exact (hasGradientAt_scomp hf hc).gradient

private theorem bumpGateRaw_other_bound {a : ℂ} (β b : ContDiffBump a) {h : ℝ} (hh : 0 < h)
    {M : ℝ≥0} (hM : ∀ z, ‖gradient (b : ℂ → ℝ) z‖ ≤ M) (q : Lab) :
    (∫⁻ z, sqₑ (otherGrad (bumpGateRaw β b h) (q,z)) ∂q.2.toMeasure) ≤
      ENNReal.ofReal (4 * (M : ℝ)^2 * TaggedCutoff.Cχ^2 / h) := by
  let W : ℝ := 4 * (M : ℝ)^2 * TaggedCutoff.Cχ^2 / h^2
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hstat : 0 ≤ q.2.stat (sqBump b) := integral_nonneg (sqBump_nonneg b)
  by_cases hq : q.2.stat (sqBump b) ≤ h
  · calc
      _ ≤ ∫⁻ z, ENNReal.ofReal W * ENNReal.ofReal (sqBump b z) ∂q.2.toMeasure := by
        apply lintegral_mono_ae
        filter_upwards [atom_ae q.2] with z hz
        rw [residualGrad_bumpGateRaw β b h q z hz, TagLift.sq_eq_ofReal,
          ← ENNReal.ofReal_mul hW, norm_smul, mul_pow]
        apply ENNReal.ofReal_le_ofReal
        have hc : ‖β q.1 * (deriv TaggedCutoff.χ (q.2.stat (sqBump b) / h) / h)‖^2 ≤
            TaggedCutoff.Cχ^2 / h^2 := by
          rw [norm_mul,Real.norm_of_nonneg β.nonneg,norm_div,Real.norm_of_nonneg hh.le,mul_pow,div_pow]
          have he := pow_le_pow_left₀ (norm_nonneg _) (TaggedCutoff.norm_deriv_χ_le (q.2.stat (sqBump b) / h)) 2
          calc
            _ ≤ 1 * (TaggedCutoff.Cχ^2 / h^2) := by
              gcongr
              simpa only [one_pow] using pow_le_pow_left₀ β.nonneg β.le_one 2
            _ = _ := one_mul _
        calc
          _ ≤ (TaggedCutoff.Cχ^2 / h^2) * (4 * (M : ℝ)^2 * sqBump b z) :=
            mul_le_mul hc (sqBump_gradient_le b hM z) (sq_nonneg _) (by positivity)
          _ = _ := by unfold W; ring
      _ = ENNReal.ofReal (W * q.2.stat (sqBump b)) := by
        have hm : Measurable (fun z => ENNReal.ofReal (sqBump b z)) :=
          (sqBump b).continuous.measurable.ennreal_ofReal
        rw [lintegral_const_mul _ hm,← Ginibre.Limit.BadWeight.ofReal_stat_eq q.2 _ (sqBump_nonneg b),
          ← ENNReal.ofReal_mul hW]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (calc
        _ ≤ W*h := mul_le_mul_of_nonneg_left hq hW
        _ = _ := by unfold W; field_simp)
  · have hz : deriv TaggedCutoff.χ (q.2.stat (sqBump b) / h) = 0 :=
      TaggedCutoff.deriv_χ_eq_zero ((lt_div_iff₀ hh).2 (by simpa using lt_of_not_ge hq))
    have he : (fun z => sqₑ (otherGrad (bumpGateRaw β b h) (q,z))) =ᵐ[q.2.toMeasure] 0 := by
      filter_upwards [atom_ae q.2] with z hp
      simp only [residualGrad_bumpGateRaw β b h q z hp,hz,zero_div,mul_zero,zero_smul,TagLift.sq_zero,Pi.zero_apply]
    rw [lintegral_congr_ae he]
    simp

private theorem bumpGateRaw_fibre {a : ℂ} (β b : ContDiffBump a) (hbr : β.rOut ≤ b.rIn)
    {h : ℝ} (hh : 0 < h) (ξ : Conf) :
    ξ.toMeasure {x | bumpGateRaw β b h (atomLab ξ x) ≠ 0} ≤ ENNReal.ofReal (h+1) := by
  let A : Set ℂ := {x | bumpGateRaw β b h (atomLab ξ x) ≠ 0}
  have hA : MeasurableSet A := (measurableSet_eq_fun
    ((measurable_of_mem_LabTensor (bumpGateRaw_tensor β b h)).comp
      (measurable_atomLab.comp (measurable_const.prodMk measurable_id))) measurable_const).compl
  have hcap (x : ℂ) (hx : x ∈ A) : sqBump b x = 1 := by
    have ha : β x ≠ 0 := fun e => hx (by simp [bumpGateRaw,atomLab,e])
    have hm : x ∈ Metric.ball a β.rOut := β.support_eq ▸ ha
    have hmb : x ∈ Metric.closedBall a b.rIn :=
      Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hm).le.trans hbr)
    change b x * b x = 1
    rw [b.one_of_mem_closedBall hmb,mul_one]
  have hb : ξ.toMeasure A ≤ ENNReal.ofReal (ξ.stat (sqBump b)) := by
    calc
      _ = ∫⁻ z, A.indicator (fun _ => (1 : ℝ≥0∞)) z ∂ξ.toMeasure := (lintegral_indicator_one hA).symm
      _ ≤ ∫⁻ z, ENNReal.ofReal (sqBump b z) ∂ξ.toMeasure := ?_
      _ = _ := (Ginibre.Limit.BadWeight.ofReal_stat_eq ξ _ (sqBump_nonneg b)).symm
    apply lintegral_mono
    intro z
    by_cases hz : z ∈ A <;> simp [hz,hcap]
  by_cases hz : ξ.toMeasure A = 0
  · exact hz ▸ bot_le
  have hex : ∃ x ∈ A, 1 ≤ ξ.toMeasure {x} := by
    by_contra! hn
    have he : ∀ᵐ x ∂ξ.toMeasure, x ∉ A :=
      (atom_ae ξ).mono fun x hx hxA => (hn x hxA).not_ge hx
    exact hz (by simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp he)
  obtain ⟨x,hx,hxocc⟩ := hex
  have hlt : (eraseAt ξ x).stat (sqBump b) < h := by
    by_contra! hge
    apply hx
    have hz' : TaggedCutoff.χ ((eraseAt ξ x).stat (sqBump b) / h) = 0 :=
      TaggedCutoff.χ_eq_zero ((le_div_iff₀ hh).2 (by simpa using hge))
    simp only [bumpGateRaw,atomLab,hz',mul_zero]
  have hstat := stat_addDirac (sqBump b) (atomLab ξ x)
  rw [kappa_atomLab hxocc] at hstat
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hstat]
  change (eraseAt ξ x).stat (sqBump b) + sqBump b x ≤ h+1
  rw [hcap x hx]
  exact add_le_add_left hlt.le _

/-- A real bump times a smooth residual-count cutoff is a closed-form gate. -/
def bumpGate {a : ℂ} (β b : ContDiffBump a) (hbr : β.rOut ≤ b.rIn)
    (h : ℝ) (hh : 0 < h) : Gate := by
  let T := Classical.choose (bump_grad_bound β)
  let M := Classical.choose (bump_grad_bound b)
  let e : ℝ := 4 * (M : ℝ)^2 * TaggedCutoff.Cχ^2 / h
  refine ⟨bumpGateRaw β b h,bumpGateRaw_tensor β b h,?_,?_,⟨h+1,by positivity⟩,
    T^2,⟨e,by dsimp [e]; positivity⟩, bumpGateRaw_fibre β b hbr hh,?_,?_⟩
  · exact fun q => mul_nonneg β.nonneg ConfFormNest.nestCutoff.nonneg
  · exact fun q => (mul_le_of_le_one_left ConfFormNest.nestCutoff.nonneg β.le_one).trans
      ConfFormNest.nestCutoff.le_one
  · intro q
    rw [tagGrad_bumpGateRaw,TagLift.sq_eq_ofReal,NNReal.coe_pow,norm_smul,
      Real.norm_of_nonneg ConfFormNest.nestCutoff.nonneg]
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_left₀ (mul_nonneg ConfFormNest.nestCutoff.nonneg (norm_nonneg _)) ((mul_le_of_le_one_left
      (norm_nonneg _) ConfFormNest.nestCutoff.le_one).trans (Classical.choose_spec (bump_grad_bound β) _)) 2
  · exact bumpGateRaw_other_bound β b hh (Classical.choose_spec (bump_grad_bound b))

end SmoothGates

section Polar

private def radialBump (j : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨(j : ℝ)+1,(j : ℝ)+2,by positivity,by linarith⟩

private def fibreGate (j n : ℕ) : Gate :=
  bumpGate (radialBump j) (radialBump (j+1)) (by change (j : ℝ)+2 ≤ ((j+1 : ℕ) : ℝ)+1; push_cast; linarith)
    (2*((n : ℝ)+1)) (by positivity)

private def fibrePlateau (j n : ℕ) : Set Lab :=
  {q | q.1 ∈ Metric.ball 0 ((j : ℝ)+1) ∧ q.2.stat (sqBump (radialBump (j+1))) < (n : ℝ)+1}

private theorem isOpen_fibrePlateau (j n : ℕ) : IsOpen (fibrePlateau j n) :=
  (Metric.isOpen_ball.preimage continuous_fst).inter
    (isOpen_Iio.preimage ((continuous_stat _).comp continuous_snd))

private theorem fibreGate_plateau (j n : ℕ) : EqOn (fibreGate j n).θ 1 (fibrePlateau j n) := by
  intro q hq
  have h₀ : 0 ≤ q.2.stat (sqBump (radialBump (j+1))) := integral_nonneg (sqBump_nonneg _)
  have hp : TaggedCutoff.χ (q.2.stat (sqBump (radialBump (j+1))) / (2*((n : ℝ)+1))) = 1 := by
    apply ConfFormNest.nestCutoff.one_of_mem_closedBall
    change dist (_ / _) 0 ≤ (1/2 : ℝ)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    have h : q.2.stat (sqBump (radialBump (j+1))) < (n : ℝ)+1 := hq.2
    linarith
  change radialBump j q.1 * TaggedCutoff.χ _ = 1
  rw [(radialBump j).one_of_mem_closedBall (Metric.ball_subset_closedBall hq.1),hp,mul_one]

/-- Full-fibre pullback of every unmarked polar set, including arbitrary subsets
and reinsertions with repeated positions. -/
theorem cap_kappa_preimage_zero {A : Set Conf} (hA : GinForm.ginForm.cap A = 0) :
    TaggedForm.markedForm.cap (kappa ⁻¹' A) = 0 := by
  let V (k : ℕ) := fibrePlateau (Nat.unpair k).1 (Nat.unpair k).2
  let D (k : ℕ) := fibreGate (Nat.unpair k).1 (Nat.unpair k).2
  have hV : ⋃ k, V k = univ := by
    apply eq_univ_of_forall
    intro q
    obtain ⟨j,hj⟩ := exists_nat_gt ‖q.1‖
    obtain ⟨n,hn⟩ := exists_nat_gt (q.2.stat (sqBump (radialBump (j+1))))
    apply mem_iUnion.2
    refine ⟨Nat.pair j n,?_⟩
    rw [show V (Nat.pair j n) = fibrePlateau j n by simp only [V,Nat.unpair_pair]]
    exact ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith),by linarith⟩
  exact cap_lab_preimage_eq_zero_of_cover hA V hV
    (fun k => ENNReal.ofReal ((‖(D k).Ltheta‖+1)^2))
    (fun k => (D k).cap_pull_plateau (isOpen_fibrePlateau _ _) (fibreGate_plateau _ _) A)

theorem kappa_eq_markedLaw : kappa = MarkedLaw.kappa := by
  funext q
  exact Conf.ext (MarkedLaw.kappa_toMeasure q).symm

/-- The marked carrier is the full fibre of the very same start set used by Q. -/
theorem cap_marked_startSet_compl
    (h : (mu.bind GinConfKernel.P) AtomBranches.WNE = 1) :
    TaggedForm.markedForm.cap (MarkedLaw.kappa ⁻¹' MarkedLaw.startSet h)ᶜ = 0 := by
  rw [← kappa_eq_markedLaw,← preimage_compl]
  exact cap_kappa_preimage_zero (MarkedLaw.startSet_spec h).2.1.2.1

theorem cap_marked_Sgin_compl :
    TaggedForm.markedForm.cap (MarkedLaw.kappa ⁻¹' MarkedCounted.Sgin)ᶜ = 0 :=
  cap_marked_startSet_compl NonCollision.equilibrium_WNE_eq_one

end Polar

namespace Gate

variable (d : Gate)

private theorem sq_smul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (v : E) : sqₑ (a • v) = sqₑ a * sqₑ v := by
  rw [TagLift.sq_eq_ofReal,TagLift.sq_eq_ofReal,TagLift.sq_eq_ofReal,norm_smul,mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _)]

private theorem cutoff_sq_bound {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : Measure X) (a : X → Lab) (v : X → E) :
    (∫⁻ x, sqₑ (d.θ (a x) • v x) ∂m) ≤ ENNReal.ofReal (1:ℝ) * ∫⁻ x, sqₑ (v x) ∂m := by
  rw [ENNReal.ofReal_one,one_mul]
  apply lintegral_mono
  intro x
  change sqₑ (d.θ (a x) • v x) ≤ sqₑ (v x)
  rw [sq_smul_real]
  simpa only [one_mul] using mul_le_mul_left (d.sq_theta_le (a x)) (sqₑ (v x))

private theorem tag_extra_marked_bound {v : Lab → ℝ} (hv : Measurable v) :
    (∫⁻ q, sqₑ (v q • tagGrad d.θ q) ∂Γ) ≤ ENNReal.ofReal d.tagBound * ∫⁻ q, sqₑ (v q) ∂Γ := by
  have hm : Measurable (fun q => sqₑ (v q)) := TagLift.measurable_sq.comp hv
  rw [← lintegral_const_mul _ hm]
  apply lintegral_mono
  intro q
  change sqₑ (v q • tagGrad d.θ q) ≤ _
  rw [sq_smul,mul_comm]
  exact mul_le_mul_left (d.tag q) _

private theorem other_extra_marked_bound {v : Lab → ℝ} (hv : Measurable v) :
    (∫⁻ p, sqₑ (v p.1 • otherGrad d.θ p) ∂Γsharp) ≤ ENNReal.ofReal d.otherBound * ∫⁻ q, sqₑ (v q) ∂Γ := by
  have hm : Measurable (fun p : PointedLab => sqₑ (v p.1 • otherGrad d.θ p)) :=
    TagLift.measurable_sq.comp ((hv.comp measurable_fst).smul (measurable_otherGrad d.tensor))
  have hv' : Measurable (fun q => sqₑ (v q)) := TagLift.measurable_sq.comp hv
  rw [lintegral_pointed hm,← lintegral_const_mul _ hv']
  apply lintegral_mono
  intro q
  have hp : Measurable (fun z => sqₑ (otherGrad d.θ (q,z))) :=
    TagLift.measurable_sq.comp ((measurable_otherGrad d.tensor).comp (measurable_const.prodMk measurable_id))
  change (∫⁻ z, sqₑ (v q • otherGrad d.θ (q,z)) ∂q.2.toMeasure) ≤ _
  simp_rw [sq_smul]
  rw [lintegral_const_mul _ hp,mul_comm (sqₑ (v q))]
  exact mul_le_mul_left (d.other q) _

private def cutVal : LabH →L[ℝ] LabH :=
  scalarMap (Measure.QuasiMeasurePreserving.id Γ) d.θ d.measurable 1
    (fun v _ => d.cutoff_sq_bound Γ id v)

private def cutTag : Lp ℂ 2 Γ →L[ℝ] Lp ℂ 2 Γ :=
  scalarMap (Measure.QuasiMeasurePreserving.id Γ) d.θ d.measurable 1
    (fun v _ => d.cutoff_sq_bound Γ id v)

private def cutOther : Lp ℂ 2 Γsharp →L[ℝ] Lp ℂ 2 Γsharp :=
  scalarMap (Measure.QuasiMeasurePreserving.id Γsharp) (d.θ ∘ Prod.fst)
    (d.measurable.comp measurable_fst) 1 (fun v _ => d.cutoff_sq_bound Γsharp Prod.fst v)

private def cutTagExtra : LabH →L[ℝ] Lp ℂ 2 Γ :=
  vectorMap (Measure.QuasiMeasurePreserving.id Γ) (tagGrad d.θ) (measurable_tagGrad d.tensor)
    d.tagBound (fun _ h => d.tag_extra_marked_bound h)

private def cutOtherExtra : LabH →L[ℝ] Lp ℂ 2 Γsharp :=
  vectorMap qmp_fst_pointed (otherGrad d.θ) (measurable_otherGrad d.tensor)
    d.otherBound (fun _ h => d.other_extra_marked_bound h)

private def cutFields : Mb →L[ℝ] LabH × LabK :=
  (d.cutVal.comp TaggedForm.i).prod
    (((d.cutTagExtra.comp TaggedForm.i) + (d.cutTag.comp TaggedForm.tagDer)).prod
      ((d.cutOtherExtra.comp TaggedForm.i) + (d.cutOther.comp TaggedForm.otherDer)))

private theorem cutFields_val (v : Mb) :
    (⇑(d.cutFields v).1) =ᵐ[Γ] (fun q => d.θ q * TaggedForm.i v q) :=
  scalarMap_ae (Measure.QuasiMeasurePreserving.id Γ) d.θ d.measurable 1
    (fun v _ => d.cutoff_sq_bound Γ id v) (TaggedForm.i v)

private theorem cutFields_tag (v : Mb) :
    (⇑(d.cutFields v).2.1) =ᵐ[Γ] (fun q =>
      TaggedForm.i v q • tagGrad d.θ q + d.θ q • TaggedForm.tagDer v q) := by
  have h₁ := vectorMap_ae (Measure.QuasiMeasurePreserving.id Γ) (tagGrad d.θ)
    (measurable_tagGrad d.tensor) d.tagBound (fun _ h => d.tag_extra_marked_bound h) (TaggedForm.i v)
  have h₂ := scalarMap_ae (Measure.QuasiMeasurePreserving.id Γ) d.θ d.measurable 1
    (fun v _ => d.cutoff_sq_bound Γ id v) (TaggedForm.tagDer v)
  exact (Lp.coeFn_add (d.cutTagExtra (TaggedForm.i v)) (d.cutTag (TaggedForm.tagDer v))).trans
    (h₁.fun_add h₂)

private theorem cutFields_other (v : Mb) :
    (⇑(d.cutFields v).2.2) =ᵐ[Γsharp] (fun p =>
      TaggedForm.i v p.1 • otherGrad d.θ p + d.θ p.1 • TaggedForm.otherDer v p) := by
  have h₁ := vectorMap_ae qmp_fst_pointed (otherGrad d.θ) (measurable_otherGrad d.tensor)
    d.otherBound (fun _ h => d.other_extra_marked_bound h) (TaggedForm.i v)
  have h₂ := scalarMap_ae (Measure.QuasiMeasurePreserving.id Γsharp) (d.θ ∘ Prod.fst)
    (d.measurable.comp measurable_fst) 1 (fun v _ => d.cutoff_sq_bound Γsharp Prod.fst v)
    (TaggedForm.otherDer v)
  exact (Lp.coeFn_add (d.cutOtherExtra (TaggedForm.i v)) (d.cutOther (TaggedForm.otherDer v))).trans
    (h₁.fun_add h₂)

private theorem cutFields_core (f : LabD0) :
    ∃ F : LabD0, F.val = d.θ * f.val ∧ TaggedCore.graphMap F = d.cutFields (TaggedForm.coreEmbed f) := by
  let u := TaggedForm.coreEmbed f
  let z := d.cutFields u
  let w := d.θ * f.val
  have hv : (⇑(TaggedForm.i u)) =ᵐ[Γ] f.val := by
    rw [TaggedForm.i_coreEmbed]
    exact f.2.2.1.coeFn_toLp
  have ht : (⇑(TaggedForm.tagDer u)) =ᵐ[Γ] tagGrad f.val := by
    rw [TaggedForm.tagDer_coreEmbed]
    exact f.2.2.2.1.coeFn_toLp
  have ho : (⇑(TaggedForm.otherDer u)) =ᵐ[Γsharp] otherGrad f.val := by
    rw [TaggedForm.otherDer_coreEmbed]
    exact f.2.2.2.2.coeFn_toLp
  have wv : (⇑z.1) =ᵐ[Γ] w := by
    filter_upwards [d.cutFields_val u,hv] with q h₁ h₂
    rw [h₁,h₂]
    rfl
  have wt : (⇑z.2.1) =ᵐ[Γ] tagGrad w := by
    filter_upwards [d.cutFields_tag u,hv,ht] with q h₁ h₂ h₃
    rw [h₁,h₂,h₃,TaggedFormCalculus.tagGrad_mul d.tensor f.2.1]
    exact add_comm _ _
  have wo : (⇑z.2.2) =ᵐ[Γsharp] otherGrad w := by
    filter_upwards [d.cutFields_other u,qmp_fst_pointed.ae_eq_comp hv,ho,
      TaggedFormCalculus.ae_otherGrad_mul d.tensor f.2.1] with p h₁ h₂ h₃ h₄
    simp only [Function.comp_apply] at h₂
    rw [h₁,h₂,h₃,h₄,add_comm]
  let F : LabD0 := ⟨w,TaggedFormCalculus.mul_mem_LabTensor d.tensor f.2.1,
    (Lp.memLp z.1).ae_eq wv,(Lp.memLp z.2.1).ae_eq wt,(Lp.memLp z.2.2).ae_eq wo⟩
  exact ⟨F,rfl,Prod.ext (Lp.ext (F.2.2.1.coeFn_toLp.trans wv.symm))
    (Prod.ext (Lp.ext (F.2.2.2.1.coeFn_toLp.trans wt.symm))
      (Lp.ext (F.2.2.2.2.coeFn_toLp.trans wo.symm)))⟩

private theorem cutFields_mem (v : Mb) : d.cutFields v ∈ labGraph.topologicalClosure := by
  apply TaggedForm.denseRange_coreEmbed.induction_on (p := fun v => d.cutFields v ∈ labGraph.topologicalClosure)
    v (labGraph.isClosed_topologicalClosure.preimage d.cutFields.continuous)
  intro f
  obtain ⟨F,_,hF⟩ := d.cutFields_core f
  exact labGraph.le_topologicalClosure ⟨F,hF⟩

open private unweight from Ginibre.Dyn.TaggedForm

/-- Multiplication by the same gate is bounded on the entire marked closed form. -/
def Mtheta : Mb →L[ℝ] Mb :=
  (unweight.symm.toContinuousLinearMap.comp d.cutFields).codRestrict TaggedForm.formSubspace
    (fun v => by
      change unweight (unweight.symm (d.cutFields v)) ∈ labGraph.topologicalClosure
      rw [unweight.apply_symm_apply]
      exact d.cutFields_mem v)

private theorem Mtheta_eq (v : Mb) : d.Mtheta v = TaggedForm.ofGraph (d.cutFields v) (d.cutFields_mem v) :=
  rfl

theorem Mtheta_value (v : Mb) :
    (⇑(TaggedForm.i (d.Mtheta v))) =ᵐ[Γ] (fun q => d.θ q * TaggedForm.i v q) := by
  rw [d.Mtheta_eq,TaggedForm.i_ofGraph]
  exact d.cutFields_val v

theorem Mtheta_tag (v : Mb) :
    (⇑(TaggedForm.tagDer (d.Mtheta v))) =ᵐ[Γ] (fun q =>
      TaggedForm.i v q • tagGrad d.θ q + d.θ q • TaggedForm.tagDer v q) := by
  rw [d.Mtheta_eq,TaggedForm.tagDer_ofGraph]
  exact d.cutFields_tag v

theorem Mtheta_other (v : Mb) :
    (⇑(TaggedForm.otherDer (d.Mtheta v))) =ᵐ[Γsharp] (fun p =>
      TaggedForm.i v p.1 • otherGrad d.θ p + d.θ p.1 • TaggedForm.otherDer v p) := by
  rw [d.Mtheta_eq,TaggedForm.otherDer_ofGraph]
  exact d.cutFields_other v

private theorem Mtheta_core (f : LabD0) : ∃ F : LabD0,
    F.val = d.θ * f.val ∧ d.Mtheta (TaggedForm.coreEmbed f) = TaggedForm.coreEmbed F := by
  obtain ⟨F,hF,hG⟩ := d.cutFields_core f
  refine ⟨F,hF,?_⟩
  apply TaggedForm.i_injective
  rw [d.Mtheta_eq,TaggedForm.i_ofGraph,TaggedForm.i_coreEmbed,← hG]
  rfl

end Gate

section Pushdown

variable {a : ℂ} {r R : ℝ}

private def markedRawEmbed : LabD0 →ₗ[ℝ] Mb where
  toFun := TaggedForm.coreEmbed
  map_add' F G := by
    apply TaggedForm.i_injective
    simp only [map_add,TaggedForm.i_coreEmbed]
    exact MemLp.toLp_add F.2.2.1 G.2.2.1
  map_smul' c F := by
    apply TaggedForm.i_injective
    simp only [map_smul,TaggedForm.i_coreEmbed]
    exact MemLp.toLp_const_smul c F.2.2.1

namespace Gate

variable (d : Gate) (hr : r < R)
  (hs : ∀ q ∉ labSheet a r R, d.θ q = 0)

private def gatedCore (F : LabD0) : LabD0 := (d.Mtheta_core F).choose

private theorem gatedCore_eq (F : LabD0) : (d.gatedCore F).val = d.θ * F.val :=
  (d.Mtheta_core F).choose_spec.1

private theorem gatedCore_embed (F : LabD0) :
    d.Mtheta (TaggedForm.coreEmbed F) = TaggedForm.coreEmbed (d.gatedCore F) :=
  (d.Mtheta_core F).choose_spec.2

include hs in
private theorem gatedCore_support (F : LabD0) : ∀ q ∉ labSheet a r R, (d.gatedCore F).val q = 0 := by
  intro q hq
  rw [d.gatedCore_eq,Pi.mul_apply,hs q hq,zero_mul]

private def rawPushCore (F : LabD0) : D0Subtype mu :=
  ⟨push (d.gatedCore F).val,push_mem_D0_of_sheet hr (d.gatedCore F) (d.gatedCore_support hs F)⟩

private def rawPush (F : LabD0) : Ub := UnmarkedForm.coreEmbed (d.rawPushCore hr hs F)

private theorem rawPush_value (F : LabD0) :
    (⇑(UnmarkedForm.i (d.rawPush hr hs F))) =ᵐ[mu] push (d.θ * F.val) := by
  rw [rawPush,UnmarkedForm.i_coreEmbed]
  have h := (d.rawPushCore hr hs F).property.2.1.coeFn_toLp
  change (⇑(UnmarkedCore.value (d.rawPushCore hr hs F))) =ᵐ[mu]
    push (d.gatedCore F).val at h
  rwa [d.gatedCore_eq] at h

open private integrable_conf_of_bounded_support from Ginibre.Dyn.TagLift

include hs in
private theorem integrable_push_kernel (F : LabD0) (ξ : Conf) :
    Integrable (fun x => (d.θ * F.val) (atomLab ξ x)) ξ.toMeasure := by
  refine integrable_conf_of_bounded_support ξ _ (‖a‖+|r|+1) fun x hx => ?_
  have hn : atomLab ξ x ∉ labSheet a r R := by
    intro h
    have h' : dist x a ≤ r := Metric.mem_closedBall.mp h.1
    rw [dist_eq_norm] at h'
    apply hx
    rw [Metric.mem_ball,dist_zero_right]
    calc
      ‖x‖ = ‖x-a+a‖ := by rw [sub_add_cancel]
      _ ≤ ‖x-a‖+‖a‖ := norm_add_le _ _
      _ < _ := by linarith [le_abs_self r]
  simp only [Pi.mul_apply,hs _ hn,zero_mul]

private def rawPushLinear : LabD0 →ₗ[ℝ] Ub where
  toFun := d.rawPush hr hs
  map_add' F G := by
    apply UnmarkedForm.i_injective
    rw [map_add]
    apply Lp.ext
    filter_upwards [d.rawPush_value hr hs (F+G),d.rawPush_value hr hs F,d.rawPush_value hr hs G,
      Lp.coeFn_add (UnmarkedForm.i (d.rawPush hr hs F)) (UnmarkedForm.i (d.rawPush hr hs G))]
      with ξ h₁ h₂ h₃ h₄
    rw [h₁,h₄,Pi.add_apply,h₂,h₃]
    unfold push
    simpa only [Pi.mul_apply,Submodule.coe_add,Pi.add_apply,mul_add] using
      integral_add (d.integrable_push_kernel hs F ξ) (d.integrable_push_kernel hs G ξ)
  map_smul' c F := by
    apply UnmarkedForm.i_injective
    rw [map_smul]
    apply Lp.ext
    filter_upwards [d.rawPush_value hr hs (c • F),d.rawPush_value hr hs F,
      Lp.coeFn_smul c (UnmarkedForm.i (d.rawPush hr hs F))] with ξ h₁ h₂ h₃
    change UnmarkedForm.i (d.rawPush hr hs (c • F)) ξ = (c • UnmarkedForm.i (d.rawPush hr hs F)) ξ
    rw [h₁,h₃,Pi.smul_apply,h₂]
    unfold push
    change (∫ x, d.θ (atomLab ξ x) * (c * F.val (atomLab ξ x)) ∂ξ.toMeasure) =
      c * ∫ x, d.θ (atomLab ξ x) * F.val (atomLab ξ x) ∂ξ.toMeasure
    simp_rw [mul_left_comm (d.θ _) c]
    exact integral_const_mul _ _

private theorem rawPushLinear_bound (F : LabD0) :
    ‖d.rawPushLinear hr hs F‖ ≤ ‖d.Mtheta‖ * ‖markedRawEmbed F‖ := by
  have he := (push_to_core_norms hr (d.gatedCore F) (d.gatedCore_support hs F)).1
  change ‖d.rawPush hr hs F‖ = ‖TaggedForm.coreEmbed (d.gatedCore F)‖ at he
  change ‖d.rawPush hr hs F‖ ≤ ‖d.Mtheta‖ * ‖TaggedForm.coreEmbed F‖
  rw [he,← d.gatedCore_embed]
  exact d.Mtheta.le_opNorm _

/-- Push down the product with a gate supported on one closed sheet.
This map has the full marked closed form as its input space. -/
def Jtheta : Mb →L[ℝ] Ub :=
  LinearMap.extendOfNorm (d.rawPushLinear hr hs) markedRawEmbed

private theorem Jtheta_core (F : LabD0) :
    d.Jtheta hr hs (TaggedForm.coreEmbed F) = d.rawPush hr hs F :=
  LinearMap.extendOfNorm_eq
    (f := d.rawPushLinear hr hs) (e := markedRawEmbed)
    TaggedForm.denseRange_coreEmbed ⟨‖d.Mtheta‖,d.rawPushLinear_bound hr hs⟩ F

end Gate

private def restrictLp {X : Type*} [MeasurableSpace X] (m : Measure X) (V : Set X) :
    Lp ℝ 2 m →L[ℝ] Lp ℝ 2 (m.restrict V) :=
  scalarMap ⟨measurable_id, by simpa only [Measure.map_id] using
      (Measure.restrict_le_self : m.restrict V ≤ m).absolutelyContinuous⟩
    (fun _ => 1) measurable_const 1
    (fun v _ => by simpa only [id_eq,one_smul,NNReal.coe_one,ENNReal.ofReal_one,one_mul] using
      (lintegral_mono' (f := fun x => sqₑ (v x)) (g := fun x => sqₑ (v x)) Measure.restrict_le_self le_rfl))

private theorem restrictLp_ae {X : Type*} [MeasurableSpace X] {m : Measure X} {V : Set X}
    (v : Lp ℝ 2 m) : (⇑(restrictLp m V v)) =ᵐ[m.restrict V] v := by
  unfold restrictLp
  exact (scalarMap_ae _ _ _ _ _ v).trans (ae_of_all _ fun _ => one_smul _ _)

namespace Gate

variable (d : Gate) (hr : r < R)
  (hs : ∀ q ∉ labSheet a r R, d.θ q = 0)

private def inverseOnSheet : Lp ℝ 2 (Γ.restrict (labSheet a r R)) →L[ℝ]
    Lp ℝ 2 (mu.restrict (KilledRows.isolationSheet a r R)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (sheetInverse a hr)
    ⟨measurable_sheetInverse a hr,map_sheetInverse a hr⟩).toContinuousLinearMap

private theorem inverseOnSheet_ae (v : Lp ℝ 2 (Γ.restrict (labSheet a r R))) :
    (⇑(inverseOnSheet (a := a) hr v)) =ᵐ[mu.restrict (KilledRows.isolationSheet a r R)]
      (⇑v ∘ sheetInverse a hr) :=
  Lp.coeFn_compMeasurePreserving v ⟨measurable_sheetInverse a hr,map_sheetInverse a hr⟩

private theorem Jtheta_restrict (v : Mb) :
    restrictLp mu (KilledRows.isolationSheet a r R) (UnmarkedForm.i (d.Jtheta hr hs v)) =
      inverseOnSheet (a := a) hr (restrictLp Γ (labSheet a r R) (TaggedForm.i (d.Mtheta v))) := by
  let K := KilledRows.isolationSheet a r R
  let U := labSheet a r R
  let X₁ := (restrictLp mu K).comp (UnmarkedForm.i.comp (d.Jtheta hr hs))
  let X₂ := (inverseOnSheet (a := a) hr).comp ((restrictLp Γ U).comp (TaggedForm.i.comp d.Mtheta))
  change X₁ v = X₂ v
  apply TaggedForm.denseRange_coreEmbed.induction_on (p := fun u => X₁ u = X₂ u) v
    (isClosed_eq X₁.continuous X₂.continuous)
  intro f
  dsimp only [X₁,X₂,ContinuousLinearMap.comp_apply]
  rw [d.Jtheta_core hr hs f]
  apply Lp.ext
  have hp := d.rawPush_value hr hs f
  have hm := d.Mtheta_value (TaggedForm.coreEmbed f)
  have hf : (⇑(TaggedForm.i (TaggedForm.coreEmbed f))) =ᵐ[Γ] f.val := by
    rw [TaggedForm.i_coreEmbed]; exact f.2.2.1.coeFn_toLp
  have hQ : MeasurePreserving (sheetInverse a hr) (mu.restrict K) (Γ.restrict U) :=
    ⟨measurable_sheetInverse a hr,map_sheetInverse a hr⟩
  filter_upwards [restrictLp_ae (V := K) (UnmarkedForm.i (d.rawPush hr hs f)),
    ae_restrict_of_ae hp,
    inverseOnSheet_ae hr (restrictLp Γ U (TaggedForm.i (d.Mtheta (TaggedForm.coreEmbed f)))),
    hQ.quasiMeasurePreserving.ae_eq_comp (restrictLp_ae (V := U) (TaggedForm.i (d.Mtheta (TaggedForm.coreEmbed f)))),
    hQ.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae hm),
    hQ.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae hf),
    ae_restrict_mem (KilledRows.isClosed_isolationSheet a r R).measurableSet]
    with ξ h₁ h₂ h₃ h₄ h₅ h₆ hξ
  simp only [Function.comp_apply] at h₃ h₄ h₅ h₆
  rw [h₁,h₂,h₃,h₄,h₅,h₆]
  exact push_eq_sheetInverse hr (d.measurable.mul (measurable_of_mem_LabTensor f.2.1))
    (fun q hq => by simp only [Pi.mul_apply,hs q hq,zero_mul]) hξ

/-- On its chart the value of the full pushdown is the localized value at
the selected atom, for every element of the marked form. -/
theorem Jtheta_value (v : Mb) :
    (⇑(UnmarkedForm.i (d.Jtheta hr hs v))) =ᵐ[mu.restrict (KilledRows.isolationSheet a r R)]
      fun ξ => d.θ (sheetInverse a hr ξ) * TaggedForm.i v (sheetInverse a hr ξ) := by
  let K := KilledRows.isolationSheet a r R
  let U := labSheet a r R
  let w := TaggedForm.i (d.Mtheta v)
  have hm := d.Jtheta_restrict hr hs v
  have hQ : MeasurePreserving (sheetInverse a hr) (mu.restrict K) (Γ.restrict U) :=
    ⟨measurable_sheetInverse a hr,map_sheetInverse a hr⟩
  filter_upwards [restrictLp_ae (V := K) (UnmarkedForm.i (d.Jtheta hr hs v)),
    inverseOnSheet_ae hr (restrictLp Γ U w),
    hQ.quasiMeasurePreserving.ae_eq_comp (restrictLp_ae (V := U) w),
    hQ.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae (d.Mtheta_value v))] with ξ h₁ h₂ h₃ h₄
  rw [← h₁,hm,h₂]
  exact h₃.trans h₄

/-- The pushdown vanishes off the closed base sheet in the ordinary form. -/
theorem Jtheta_supported (v : Mb) :
    d.Jtheta hr hs v ∈ GinForm.ginForm.supportedSpace (KilledRows.isolationSheet a r R) := by
  let K := KilledRows.isolationSheet a r R
  let X := (restrictLp mu Kᶜ).comp (UnmarkedForm.i.comp (d.Jtheta hr hs))
  have hZ : X v = 0 := by
    apply TaggedForm.denseRange_coreEmbed.induction_on (p := fun u => X u = 0) v
      (isClosed_eq X.continuous continuous_const)
    intro f
    dsimp only [X,ContinuousLinearMap.comp_apply]
    rw [d.Jtheta_core hr hs f]
    apply Lp.ext
    filter_upwards [restrictLp_ae (V := Kᶜ) (UnmarkedForm.i (d.rawPush hr hs f)),
      ae_restrict_of_ae (d.rawPush_value hr hs f),
      ae_restrict_mem (KilledRows.isClosed_isolationSheet a r R).isOpen_compl.measurableSet,
      Lp.coeFn_zero ℝ 2 (mu.restrict Kᶜ)] with ξ h₁ h₂ hξ h₀
    rw [h₁,h₂,h₀,Pi.zero_apply]
    exact push_zero_off_sheet hr (fun q hq => by simp only [Pi.mul_apply,hs _ hq,zero_mul]) hξ
  change ∀ᵐ ξ ∂mu, ξ ∉ K → UnmarkedForm.i (d.Jtheta hr hs v) ξ = 0
  apply (ae_restrict_iff' (KilledRows.isClosed_isolationSheet a r R).isOpen_compl.measurableSet).1
  have h := restrictLp_ae (V := Kᶜ) (UnmarkedForm.i (d.Jtheta hr hs v))
  change (⇑(X v)) =ᵐ[mu.restrict Kᶜ] _ at h
  rw [hZ] at h
  exact h.symm.trans (Lp.coeFn_zero ℝ 2 (mu.restrict Kᶜ))

theorem cap_inverse_plateau {V : Set Conf} (hV : IsOpen V)
    (hVK : V ⊆ KilledRows.isolationSheet a r R)
    (hθ : ∀ ξ ∈ V, d.θ (sheetInverse a hr ξ) = 1) (A : Set Lab) :
    GinForm.ginForm.cap (V ∩ sheetInverse a hr ⁻¹' A) ≤
      ENNReal.ofReal ((‖d.Jtheta hr hs‖+1)^2) * TaggedForm.markedForm.cap A := by
  apply cap_sheet_inverse_of_map hr hV hVK (d.Jtheta hr hs) _ (by positivity) _ A
  · intro v
    filter_upwards [d.Jtheta_value hr hs v] with ξ hξ hm
    rw [hξ,hθ ξ hm,one_mul]
  · intro v
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (((d.Jtheta hr hs).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))) 2

end Gate

end Pushdown

section Parts

open Ginibre.Dirichlet

/-- Each closed sheet admits a larger one on which the cutoff is supported.
The unit plateau includes the boundary of the original sheet. -/
structure SheetCollar (a : ℂ) (r R : ℝ) where
  inner : ℝ
  outer : ℝ
  r_inner : r < inner
  inner_outer : inner < outer
  outer_R : outer < R
  gate : Gate
  support : ∀ q ∉ labSheet a inner outer, gate.θ q = 0
  one : EqOn gate.θ 1 (labSheet a r R)

/-- The ordinary part space with its ambient form norm. -/
abbrev BasePart (a : ℂ) (r R : ℝ) :=
  GinForm.ginForm.supportedSpace (KilledRows.isolationSheet a r R)

/-- The marked part space with its ambient form norm. -/
abbrev LabPart (a : ℂ) (r R : ℝ) :=
  TaggedForm.markedForm.supportedSpace (labSheet a r R)

private theorem small_base_subset_large {a : ℂ} {r R : ℝ} (c : SheetCollar a r R) :
    KilledRows.isolationSheet a r R ⊆ KilledRows.isolationSheet a c.inner c.outer :=
  fun _ h => ⟨h.1.trans (measure_mono (Metric.closedBall_subset_closedBall c.r_inner.le)),
    (measure_mono (Metric.ball_subset_ball c.outer_R.le)).trans h.2⟩

private theorem small_lab_subset_large {a : ℂ} {r R : ℝ} (c : SheetCollar a r R) :
    labSheet a r R ⊆ labSheet a c.inner c.outer :=
  fun _ h => ⟨Metric.closedBall_subset_closedBall c.r_inner.le h.1,
    le_antisymm ((measure_mono (Metric.ball_subset_ball c.outer_R.le)).trans h.2.le) bot_le⟩

private theorem wide_lab_of_small_reinsert {a : ℂ} {r R : ℝ} (c : SheetCollar a r R)
    {q : Lab} (hq : q ∈ labSheet a c.inner c.outer)
    (h : kappa q ∈ KilledRows.isolationSheet a r R) : q ∈ labSheet a r R := by
  have hr := c.r_inner.trans (c.inner_outer.trans c.outer_R)
  have hh := isolatedAtom_spec hr ⟨kappa q,h⟩
  have htag : q.1 ∈ Metric.ball a R :=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hq.1).trans_lt (c.inner_outer.trans c.outer_R))
  have hp : 1 ≤ (kappa q).toMeasure {q.1} := by
    change 1 ≤ (q.2.toMeasure + Measure.dirac q.1) {q.1}
    simp [Measure.add_apply]
  have hAtom := congrArg (fun m : Measure ℂ => m {q.1}) hh.2.2
  rw [Measure.restrict_apply (measurableSet_singleton _),inter_eq_left.2 (singleton_subset_iff.2 htag)] at hAtom
  have he : q.1 = isolatedAtom hr ⟨kappa q,h⟩ := by
    by_contra he
    have hz : (Measure.dirac (isolatedAtom hr ⟨kappa q,h⟩)) {q.1} = 0 := by
      simp [Measure.dirac_apply',Ne.symm he]
    rw [hAtom,hz] at hp
    exact (by norm_num : ¬(1 : ℝ≥0∞) ≤ 0) hp
  have hg : q = ((sheetHomeomorph a hr).symm ⟨kappa q,h⟩).val := by
    change q = atomLab (kappa q) (isolatedAtom hr ⟨kappa q,h⟩)
    rw [← he,atomLab_kappa]
  rw [hg]
  exact ((sheetHomeomorph a hr).symm ⟨kappa q,h⟩).property

private theorem sheetInverse_mem {a : ℂ} {r R : ℝ} (hr : r < R) {ξ : Conf}
    (h : ξ ∈ KilledRows.isolationSheet a r R) : sheetInverse a hr ξ ∈ labSheet a r R := by
  rw [sheetInverse_of_mem hr h]
  exact ((sheetHomeomorph a hr).symm ⟨ξ,h⟩).property

private theorem kappa_sheetInverse {a : ℂ} {r R : ℝ} (hr : r < R) {ξ : Conf}
    (h : ξ ∈ KilledRows.isolationSheet a r R) : kappa (sheetInverse a hr ξ) = ξ := by
  rw [sheetInverse_of_mem hr h]
  exact congrArg Subtype.val ((sheetHomeomorph a hr).apply_symm_apply ⟨ξ,h⟩)

private theorem lp_ext_supported {X : Type*} [MeasurableSpace X] {m : Measure X}
    {K : Set X} (hK : MeasurableSet K) {f g : Lp ℝ 2 m}
    (hf : ∀ᵐ x ∂m, x ∉ K → f x = 0) (hg : ∀ᵐ x ∂m, x ∉ K → g x = 0)
    (he : (⇑f) =ᵐ[m.restrict K] g) : f = g := by
  apply Lp.ext
  filter_upwards [hf,hg,(ae_restrict_iff' hK).1 he] with x h₁ h₂ h₃
  by_cases hx : x ∈ K
  · exact h₃ hx
  · exact (h₁ hx).trans (h₂ hx).symm

private theorem tag_zero_at_one (d : Gate) {q : Lab} (h : d.θ q = 1) : tagGrad d.θ q = 0 := by
  have hm : IsLocalMax (fun t : ℂ => d.θ (q.1+t,q.2)) 0 :=
    Eventually.of_forall fun t => by simpa only [add_zero,Prod.eta,h] using d.le_one (q.1+t,q.2)
  simp [tagGrad,gradient,hm.fderiv_eq_zero]

private theorem other_zero_at_one (d : Gate) {q : Lab} {z : ℂ}
    (hz : 1 ≤ q.2.toMeasure {z}) (h : d.θ q = 1) : otherGrad d.θ (q,z) = 0 := by
  have h0 : GinInst.kin.move (q.2,z) 0 = q.2 := by
    simpa only [GinInst.kin,add_zero] using (show GinInst.addDirac (eraseAt q.2 z) z = q.2 from kappa_atomLab hz)
  have hm : IsLocalMax (fun t : ℂ => d.θ (q.1,GinInst.kin.move (q.2,z) t)) 0 :=
    Eventually.of_forall fun t => by simpa only [h0,Prod.eta,h] using d.le_one (q.1,GinInst.kin.move (q.2,z) t)
  simp [otherGrad,gradient,hm.fderiv_eq_zero]

namespace SheetCollar

variable {a : ℂ} {r R : ℝ} (c : SheetCollar a r R)

private abbrev K := KilledRows.isolationSheet a r R
private abbrev U := labSheet a r R
private abbrev Kw := KilledRows.isolationSheet a c.inner c.outer
private abbrev Uw := labSheet a c.inner c.outer

private abbrev J := c.gate.Jtheta c.inner_outer c.support

private theorem L_supported (u : BasePart a r R) : c.gate.Ltheta u.val ∈ LabPart a r R := by
  have hu : ∀ᵐ ξ ∂mu, ξ ∉ K (a := a) (r := r) (R := R) → UnmarkedForm.i u.val ξ = 0 := u.property
  have hm : MeasurableSet {ξ | ξ ∉ K (a := a) (r := r) (R := R) → UnmarkedForm.i u.val ξ = 0} :=
    (KilledRows.isClosed_isolationSheet a r R).measurableSet.compl.imp
      (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable measurable_const)
  change ∀ᵐ q ∂Γ, q ∉ U (a := a) (r := r) (R := R) → TaggedForm.i (c.gate.Ltheta u.val) q = 0
  filter_upwards [c.gate.Ltheta_value u.val,ae_reinsert hm hu] with q hq hq' hsmall
  rw [hq,pull]
  by_cases hwide : q ∈ c.Uw
  · rw [hq' (fun h => hsmall (wide_lab_of_small_reinsert c hwide h)),mul_zero]
  · rw [c.support _ hwide,zero_mul]

private theorem J_supported (v : LabPart a r R) : c.J v.val ∈ BasePart a r R := by
  have hva : ∀ᵐ q ∂Γ, q ∉ U (a := a) (r := r) (R := R) → TaggedForm.i v.val q = 0 := v.property
  have hQ : MeasurePreserving (sheetInverse a c.inner_outer) (mu.restrict c.Kw) (Γ.restrict c.Uw) :=
    ⟨measurable_sheetInverse a c.inner_outer,map_sheetInverse a c.inner_outer⟩
  have hvb := hQ.quasiMeasurePreserving.ae (ae_restrict_of_ae hva)
  have hin : ∀ᵐ ξ ∂mu.restrict c.Kw, ξ ∉ K (a := a) (r := r) (R := R) →
      UnmarkedForm.i (c.J v.val) ξ = 0 := by
    filter_upwards [c.gate.Jtheta_value c.inner_outer c.support v.val,hvb,
      ae_restrict_mem (KilledRows.isClosed_isolationSheet a c.inner c.outer).measurableSet]
      with ξ hξ hξ' hξw hn
    rw [hξ,hξ' (fun h => hn (kappa_sheetInverse c.inner_outer hξw ▸
      kappa_mem_sheet (c.r_inner.trans (c.inner_outer.trans c.outer_R)) h)),mul_zero]
  have hout : ∀ᵐ ξ ∂mu, ξ ∉ c.Kw → UnmarkedForm.i (c.J v.val) ξ = 0 :=
    c.gate.Jtheta_supported c.inner_outer c.support v.val
  filter_upwards [hout,(ae_restrict_iff'
    (KilledRows.isClosed_isolationSheet a c.inner c.outer).measurableSet).1 hin] with ξ h₁ h₂ hs
  by_cases hξ : ξ ∈ c.Kw
  · exact h₂ hξ hs
  · exact h₁ hξ

/-- The localized full-domain pullback, restricted to the q.e.-supported ordinary part. -/
def pullPart : BasePart a r R →L[ℝ] LabPart a r R :=
  (c.gate.Ltheta.comp (BasePart a r R).subtypeL).codRestrict _ c.L_supported

/-- The localized full-domain pushdown, restricted to the q.e.-supported marked part. -/
def pushPart : LabPart a r R →L[ℝ] BasePart a r R :=
  (c.J.comp (LabPart a r R).subtypeL).codRestrict _ c.J_supported

private theorem pullPart_value (u : BasePart a r R) :
    (⇑(TaggedForm.i (c.pullPart u).val)) =ᵐ[Γ.restrict (U (a := a) (r := r) (R := R))]
      (⇑(UnmarkedForm.i u.val) ∘ kappa) := by
  filter_upwards [ae_restrict_of_ae (c.gate.Ltheta_value u.val),
    ae_restrict_mem (isClosed_labSheet a r R).measurableSet] with q hq hm
  change TaggedForm.i (c.gate.Ltheta u.val) q = UnmarkedForm.i u.val (kappa q)
  rw [hq,pull,show c.gate.θ q = 1 from c.one hm,one_mul]

private theorem pullPart_tag (u : BasePart a r R) :
    (⇑(TaggedForm.tagDer (c.pullPart u).val)) =ᵐ[Γ.restrict (U (a := a) (r := r) (R := R))]
      fun q => UnmarkedForm.grad u.val (kappa q,q.1) := by
  filter_upwards [ae_restrict_of_ae (c.gate.Ltheta_tag u.val),
    ae_restrict_mem (isClosed_labSheet a r R).measurableSet] with q hq hm
  have h : c.gate.θ q = 1 := c.one hm
  change TaggedForm.tagDer (c.gate.Ltheta u.val) q = _
  rw [hq,tag_zero_at_one c.gate h,h,smul_zero,zero_add,one_smul]

private theorem pullPart_other (u : BasePart a r R) :
    (⇑(TaggedForm.otherDer (c.pullPart u).val)) =ᵐ[Γsharp.restrict (Prod.fst ⁻¹' U (a := a) (r := r) (R := R))]
      fun p => UnmarkedForm.grad u.val (kappa p.1,p.2) := by
  filter_upwards [ae_restrict_of_ae (c.gate.Ltheta_other u.val),
    ae_restrict_of_ae MarkedWindowBounds.ae_residual_atom,
    ae_restrict_mem (measurable_fst (isClosed_labSheet a r R).measurableSet)] with p hp hocc hm
  have h : c.gate.θ p.1 = 1 := c.one hm
  change TaggedForm.otherDer (c.gate.Ltheta u.val) p = _
  rw [hp,show otherGrad c.gate.θ p = 0 from other_zero_at_one c.gate hocc h,
    h,smul_zero,zero_add,one_smul]

theorem pullPart_norm_energy (u : BasePart a r R) :
    ‖TaggedForm.i (c.pullPart u).val‖ = ‖UnmarkedForm.i u.val‖ ∧
    TaggedForm.E (c.pullPart u).val (c.pullPart u).val = UnmarkedForm.E u.val u.val ∧
    ‖c.pullPart u‖ = ‖u‖ :=
  sheet_norm_energy_of_supported (hr := c.r_inner.trans (c.inner_outer.trans c.outer_R))
    u.property (c.pullPart u).property (c.pullPart_value u) (c.pullPart_tag u) (c.pullPart_other u)

theorem pushPart_pullPart (u : BasePart a r R) : c.pushPart (c.pullPart u) = u := by
  apply Subtype.ext
  apply UnmarkedForm.i_injective
  have hQ : MeasurePreserving (sheetInverse a c.inner_outer) (mu.restrict c.Kw) (Γ.restrict c.Uw) :=
    ⟨measurable_sheetInverse a c.inner_outer,map_sheetInverse a c.inner_outer⟩
  have hL := hQ.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae (c.gate.Ltheta_value u.val))
  have hu : ∀ᵐ ξ ∂mu, ξ ∉ K (a := a) (r := r) (R := R) → UnmarkedForm.i u.val ξ = 0 := u.property
  have hs : ∀ᵐ ξ ∂mu, ξ ∉ c.Kw → UnmarkedForm.i u.val ξ = 0 :=
    hu.mono fun _ h hx => h fun hh => hx (small_base_subset_large c hh)
  refine lp_ext_supported (KilledRows.isClosed_isolationSheet a c.inner c.outer).measurableSet
    (c.gate.Jtheta_supported c.inner_outer c.support _) hs ?_
  filter_upwards [c.gate.Jtheta_value c.inner_outer c.support (c.gate.Ltheta u.val),hL,
    ae_restrict_of_ae hu,ae_restrict_mem (KilledRows.isClosed_isolationSheet a c.inner c.outer).measurableSet]
    with ξ h₁ h₂ hu hξ
  simp only [Function.comp_apply] at h₂
  change UnmarkedForm.i (c.J (c.gate.Ltheta u.val)) ξ = _
  rw [h₁,h₂,pull,kappa_sheetInverse c.inner_outer hξ]
  by_cases hx : ξ ∈ K (a := a) (r := r) (R := R)
  · have hsmall := wide_lab_of_small_reinsert c (sheetInverse_mem c.inner_outer hξ)
      (show kappa (sheetInverse a c.inner_outer ξ) ∈ _ from (kappa_sheetInverse c.inner_outer hξ).symm ▸ hx)
    rw [show c.gate.θ (sheetInverse a c.inner_outer ξ) = 1 from c.one hsmall,one_mul,one_mul]
  · rw [hu hx,mul_zero,mul_zero]

theorem pullPart_pushPart (v : LabPart a r R) : c.pullPart (c.pushPart v) = v := by
  apply Subtype.ext
  apply TaggedForm.i_injective
  have hQ : MeasurePreserving kappa (Γ.restrict c.Uw) (mu.restrict c.Kw) :=
    ⟨measurable_kappa,map_labSheet a c.inner_outer⟩
  have hJ := hQ.quasiMeasurePreserving.ae_eq_comp (c.gate.Jtheta_value c.inner_outer c.support v.val)
  have hv : ∀ᵐ q ∂Γ, q ∉ U (a := a) (r := r) (R := R) → TaggedForm.i v.val q = 0 := v.property
  have hV := c.gate.Ltheta_value (c.J v.val)
  have hs : ∀ᵐ q ∂Γ, q ∉ c.Uw → TaggedForm.i (c.gate.Ltheta (c.J v.val)) q = 0 :=
    hV.mono fun q h hq => by rw [h,pull,c.support q hq,zero_mul]
  change TaggedForm.i (c.gate.Ltheta (c.J v.val)) = _
  refine lp_ext_supported (isClosed_labSheet a c.inner c.outer).measurableSet hs
    (hv.mono fun _ h hx => h fun hh => hx (small_lab_subset_large c hh)) ?_
  filter_upwards [hJ,ae_restrict_of_ae hV,ae_restrict_of_ae hv,
    ae_restrict_mem (isClosed_labSheet a c.inner c.outer).measurableSet] with q h₁ h₂ hv hq
  simp only [Function.comp_apply] at h₁
  rw [h₂,pull,h₁,sheetInverse_kappa c.inner_outer hq]
  by_cases hsmall : q ∈ U (a := a) (r := r) (R := R)
  · rw [show c.gate.θ q = 1 from c.one hsmall,one_mul,one_mul]
  · rw [hv hsmall,mul_zero,mul_zero]

/-- Onto E₁ isometry on both complete supported part spaces. -/
def partIso : BasePart a r R ≃ₗᵢ[ℝ] LabPart a r R :=
  LinearIsometryEquiv.ofLinearIsometry ⟨c.pullPart.toLinearMap,fun u => (c.pullPart_norm_energy u).2.2⟩
    c.pushPart.toLinearMap
    (by ext1 v; exact c.pullPart_pushPart v)
    (by ext1 u; exact c.pushPart_pullPart u)

end SheetCollar

end Parts

section ConcreteCollar

private def midInner (r R : ℝ) : ℝ := (2*r+R)/3
private def midOuter (r R : ℝ) : ℝ := (r+2*R)/3

private def collarTag (a : ℂ) (r R : ℝ) (h₀ : 0 < r) (hr : r < R) : ContDiffBump a :=
  ⟨(r+midInner r R)/2,midInner r R,by dsimp [midInner]; linarith,
    by dsimp [midInner]; linarith⟩

private def collarCount (a : ℂ) (r R : ℝ) (h₀ : 0 < r) (hr : r < R) : ContDiffBump a :=
  ⟨midOuter r R,(midOuter r R+R)/2,by dsimp [midOuter]; linarith,
    by dsimp [midOuter]; linarith⟩

private theorem measure_ball_le_sqBump_stat {a : ℂ} (b : ContDiffBump a) (ξ : Conf) :
    ξ.toMeasure (Metric.ball a b.rIn) ≤ ENNReal.ofReal (ξ.stat (sqBump b)) := by
  calc
    _ = ∫⁻ x, (Metric.ball a b.rIn).indicator (fun _ => (1:ℝ≥0∞)) x ∂ξ.toMeasure :=
      (lintegral_indicator_one Metric.isOpen_ball.measurableSet).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (sqBump b x) ∂ξ.toMeasure := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ Metric.ball a b.rIn
      · have h : (sqBump b) x = 1 := by
          change b x * b x = 1
          rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx),mul_one]
        simp [hx,h]
      · simp [hx]
    _ = _ := (Ginibre.Limit.BadWeight.ofReal_stat_eq ξ _ (sqBump_nonneg b)).symm

/-- An explicit smooth collar around a closed isolation sheet. -/
def sheetCollar (a : ℂ) (r R : ℝ) (h₀ : 0 < r) (hr : r < R) : SheetCollar a r R := by
  let β := collarTag a r R h₀ hr
  let b := collarCount a r R h₀ hr
  have h₁ : r < midInner r R := by dsimp [midInner]; linarith
  have h₂ : midInner r R < midOuter r R := by dsimp [midInner,midOuter]; linarith
  have h₃ : midOuter r R < R := by dsimp [midOuter]; linarith
  let d := bumpGate β b h₂.le 1 zero_lt_one
  refine ⟨midInner r R,midOuter r R,h₁,h₂,h₃,d,?_,?_⟩
  · intro q hq
    change β q.1 * TaggedCutoff.χ (q.2.stat (sqBump b) / 1) = 0
    by_cases hb : q.1 ∈ Metric.closedBall a (midInner r R)
    · have hn : q.2.toMeasure (Metric.ball a b.rIn) ≠ 0 := fun h => hq ⟨hb,h⟩
      obtain ⟨n,he⟩ := q.2.count_nat (Metric.ball a b.rIn) Metric.isOpen_ball.measurableSet Metric.isBounded_ball
      have hp : 1 ≤ q.2.toMeasure (Metric.ball a b.rIn) := by
        rw [he] at hn ⊢
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hn))
      have hnn : 0 ≤ q.2.stat (sqBump b) := integral_nonneg (sqBump_nonneg b)
      have hstat : 1 ≤ q.2.stat (sqBump b) := (ENNReal.ofReal_le_ofReal_iff hnn).mp
        (by simpa only [ENNReal.ofReal_one] using hp.trans (measure_ball_le_sqBump_stat b q.2))
      rw [div_one,TaggedCutoff.χ_eq_zero hstat,mul_zero]
    · have hz : β q.1 = 0 := Function.notMem_support.mp fun h =>
        hb (Metric.ball_subset_closedBall ((β.support_eq ▸ h) : q.1 ∈ Metric.ball a (midInner r R)))
      rw [hz,zero_mul]
  · intro q hq
    have hx : q.1 ∈ Metric.closedBall a β.rIn :=
      Metric.closedBall_subset_closedBall (by dsimp [β,collarTag]; linarith) hq.1
    have hstat : q.2.stat (sqBump b) = 0 := by
      apply integral_eq_zero_of_ae
      have he : ∀ᵐ z ∂q.2.toMeasure, z ∉ Metric.ball a R :=
        ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hq.2)
      filter_upwards [he] with z hz
      have hbn : z ∉ Metric.ball a b.rOut := fun h =>
        hz (Metric.ball_subset_ball (by dsimp [b,collarCount]; linarith : b.rOut ≤ R) h)
      have hb : b z = 0 := Function.notMem_support.mp fun hy => hbn (b.support_eq ▸ hy)
      change b z * b z = 0
      rw [hb,mul_zero]
    change β q.1 * TaggedCutoff.χ (q.2.stat (sqBump b) / 1) = 1
    rw [β.one_of_mem_closedBall hx,hstat,zero_div,TaggedCutoff.χ_zero,mul_one]

/-- The chart identification on the original closed parts, including their boundaries. -/
def isolationPartIso (a : ℂ) (r R : ℝ) (h₀ : 0 < r) (hr : r < R) :
    BasePart a r R ≃ₗᵢ[ℝ] LabPart a r R :=
  (sheetCollar a r R h₀ hr).partIso

theorem isolationPartIso_energy (a : ℂ) (r R : ℝ) (h₀ : 0 < r) (hr : r < R)
    (u : BasePart a r R) :
    TaggedForm.E (isolationPartIso a r R h₀ hr u).val (isolationPartIso a r R h₀ hr u).val =
      UnmarkedForm.E u.val u.val :=
  ((sheetCollar a r R h₀ hr).pullPart_norm_energy u).2.1

theorem isolationPartIso_value (a : ℂ) (r R : ℝ) (h₀ : 0 < r) (hr : r < R)
    (u : BasePart a r R) :
    (⇑(TaggedForm.i (isolationPartIso a r R h₀ hr u).val)) =ᵐ[Γ.restrict (labSheet a r R)]
      (⇑(UnmarkedForm.i u.val) ∘ kappa) :=
  (sheetCollar a r R h₀ hr).pullPart_value u

/-- The ordinary part energy in the chart identification is the one determined
by the killed rows, with exactly the same quadratic loss bound. -/
theorem isolationPartIso_killedEnergy (a : ℂ) (r R : ℝ) (h₀ : 0 < r) (hr : r < R)
    (u : BasePart a r R) (C : ℝ) :
    KilledRows.KilledEnergyLE (KilledRows.isClosed_isolationSheet a r R).isOpen_compl
      (UnmarkedForm.i u.val) C ↔
    TaggedForm.E (isolationPartIso a r R h₀ hr u).val (isolationPartIso a r R h₀ hr u).val ≤ C := by
  rw [isolationPartIso_energy a r R h₀ hr u]
  change KilledRows.KilledEnergyLE _ (GinForm.ginForm.incl u.val) C ↔ _
  rw [KilledRows.killedEnergyLE_iff _ _ u.property C]
  constructor
  · rintro ⟨v,hv,hE⟩
    exact (UnmarkedForm.i_injective hv) ▸ hE
  · intro h
    exact ⟨u.val,rfl,h⟩

end ConcreteCollar

section Identification

variable {a : ℂ} {r R : ℝ}

/-- On the isolating chart the pushed gradient splits into the two gradients
of the marked product, in their respective Campbell measures. -/
theorem pushdown_gradients (c : SheetCollar a r R) (d : Gate)
    (h : ∀ q ∉ labSheet a r R, d.θ q = 0) (v : Mb) :
    let hr := c.r_inner.trans (c.inner_outer.trans c.outer_R)
    let u := d.Jtheta hr h v
    (∀ᵐ q ∂Γ.restrict (labSheet a r R), UnmarkedForm.grad u (kappa q,q.1) =
      TaggedForm.i v q • tagGrad d.θ q + d.θ q • TaggedForm.tagDer v q) ∧
    (∀ᵐ p ∂Γsharp.restrict (Prod.fst ⁻¹' labSheet a r R),
      UnmarkedForm.grad u (kappa p.1,p.2) =
        TaggedForm.i v p.1 • otherGrad d.θ p + d.θ p.1 • TaggedForm.otherDer v p) := by
  dsimp only
  let hr := c.r_inner.trans (c.inner_outer.trans c.outer_R)
  let K := KilledRows.isolationSheet a r R
  let U := labSheet a r R
  let u : BasePart a r R := ⟨d.Jtheta hr h v, d.Jtheta_supported hr h v⟩
  let w := d.Mtheta v
  have hw : ∀ᵐ q ∂Γ, q ∉ U → TaggedForm.i w q = 0 :=
    (d.Mtheta_value v).mono fun q hq hq' => by
      change TaggedForm.i w q = d.θ q * TaggedForm.i v q at hq
      rw [hq,h q hq',zero_mul]
  have hκ : MeasurePreserving kappa (Γ.restrict U) (mu.restrict K) :=
    ⟨measurable_kappa,map_labSheet a hr⟩
  have he : (c.pullPart u).val = w := by
    apply TaggedForm.i_injective
    refine lp_ext_supported (isClosed_labSheet a r R).measurableSet (c.pullPart u).property hw ?_
    filter_upwards [c.pullPart_value u,
      hκ.quasiMeasurePreserving.ae_eq_comp (d.Jtheta_value hr h v),
      ae_restrict_of_ae (d.Mtheta_value v),
      ae_restrict_mem (isClosed_labSheet a r R).measurableSet] with q h₁ h₂ h₃ hq
    change TaggedForm.i (c.pullPart u).val q = TaggedForm.i w q
    simp only [Function.comp_apply] at h₁ h₂
    change UnmarkedForm.i u.val (kappa q) = _ at h₂
    rw [h₁,h₂,sheetInverse_kappa hr hq,h₃]
  constructor
  · filter_upwards [c.pullPart_tag u,ae_restrict_of_ae (d.Mtheta_tag v)] with q hq hq'
    rw [he] at hq
    exact hq.symm.trans hq'
  · filter_upwards [c.pullPart_other u,ae_restrict_of_ae (d.Mtheta_other v)] with p hp hp'
    rw [he] at hp
    exact hp.symm.trans hp'

/-- Both arguments of the Dirichlet energy transport across the isometry. -/
theorem isolationPartIso_bilinear (a : ℂ) (r R : ℝ) (h₀ : 0 < r) (hr : r < R)
    (u v : BasePart a r R) :
    TaggedForm.E (isolationPartIso a r R h₀ hr u).val (isolationPartIso a r R h₀ hr v).val =
      UnmarkedForm.E u.val v.val := by
  have h := isolationPartIso_energy a r R h₀ hr (u+v)
  have hu := isolationPartIso_energy a r R h₀ hr u
  have hv := isolationPartIso_energy a r R h₀ hr v
  let f := isolationPartIso a r R h₀ hr
  change TaggedForm.E (f (u+v)).val (f (u+v)).val = UnmarkedForm.E (u+v).val (u+v).val at h
  have hs : TaggedForm.E (f v).val (f u).val = TaggedForm.E (f u).val (f v).val := by
    rw [TaggedForm.E_apply, TaggedForm.E_apply,
      real_inner_comm (TaggedForm.tagDer (f v).val) (TaggedForm.tagDer (f u).val),
      real_inner_comm (TaggedForm.otherDer (f v).val) (TaggedForm.otherDer (f u).val)]
  simp only [map_add, Submodule.coe_add, LinearMap.add_apply] at h
  rw [hs, UnmarkedFormAux.E_symm v.val u.val] at h
  change TaggedForm.E (f u).val (f u).val = UnmarkedForm.E u.val u.val at hu
  change TaggedForm.E (f v).val (f v).val = UnmarkedForm.E v.val v.val at hv
  change TaggedForm.E (f u).val (f v).val = UnmarkedForm.E u.val v.val
  linarith

/-- Every element of the literal restricted L² killed domain corresponds to
a marked part vector with the same sharp upper bound on its quadratic energy. -/
theorem sheet_killedDomain_iff_markedPart (a : ℂ) (r R : ℝ) (h₀ : 0 < r) (hr : r < R)
    (v : KilledRows.SheetL2 (KilledRows.isolationSheet a r R)) (C : ℝ) :
    let K := KilledRows.isolationSheet a r R
    let hK : IsClosed K := KilledRows.isClosed_isolationSheet a r R
    let w := KilledRows.zeroExtend hK.measurableSet v
    KilledRows.KilledEnergyLE hK.isOpen_compl w C ↔
      ∃ q : LabPart a r R,
        (⇑(TaggedForm.i q.val)) =ᵐ[Γ.restrict (labSheet a r R)] (⇑w ∘ kappa) ∧
        TaggedForm.E q.val q.val ≤ C := by
  intro K hK w
  have hw := KilledRows.supported_zeroExtend hK.measurableSet v
  rw [KilledRows.killedEnergyLE_iff _ _ hw C]
  constructor
  · rintro ⟨u,hu,hE⟩
    let f : BasePart a r R := ⟨u, by
      change KilledRows.SupportedOff Kᶜ (GinForm.ginForm.incl u)
      rwa [hu]⟩
    refine ⟨isolationPartIso a r R h₀ hr f,?_,?_⟩
    · have h := isolationPartIso_value a r R h₀ hr f
      have hf : UnmarkedForm.i f.val = w := hu
      simpa only [hf] using h
    · rw [isolationPartIso_energy]
      exact hE
  · rintro ⟨q,hq,hE⟩
    let f := (isolationPartIso a r R h₀ hr).symm q
    have hqf : isolationPartIso a r R h₀ hr f = q :=
      (isolationPartIso a r R h₀ hr).apply_symm_apply q
    have hf := isolationPartIso_value a r R h₀ hr f
    rw [hqf] at hf
    have hκ : MeasurePreserving kappa (Γ.restrict (labSheet a r R)) (mu.restrict K) :=
      ⟨measurable_kappa,map_labSheet a hr⟩
    have he : (⇑(UnmarkedForm.i f.val)) =ᵐ[Measure.map kappa (Γ.restrict (labSheet a r R))] ⇑w :=
      (ae_map_iff (p := fun ξ => UnmarkedForm.i f.val ξ = w ξ) hκ.measurable.aemeasurable
        (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable)).2
        (hf.symm.trans hq)
    rw [hκ.map_eq] at he
    refine ⟨f.val,lp_ext_supported hK.measurableSet f.property hw he,?_⟩
    have h := isolationPartIso_energy a r R h₀ hr f
    rw [hqf] at h
    exact h ▸ hE

end Identification

section FormNormConvergence

open private unweight from Ginibre.Dyn.TaggedForm

/-- Realize the compact-chart approximation in the weighted Hilbert norm of
the marked form, with no replacement of the ordinary marked tensor core. -/
theorem exists_tendsto_pull_formNorm {θ : Lab → ℝ} (hθ : θ ∈ LabTensor)
    {u : Conf → ℝ} (hu : u ∈ Csector) (h : GraphFields 0 Γ Γsharp (pull θ u)) :
    ∃ F : ℕ → LabD0, Tendsto (fun n => TaggedForm.coreEmbed (F n)) atTop
      (𝓝 (TaggedForm.ofGraph h.triple (pull_mem_marked_graph_of_fields hθ hu h))) := by
  have hz : h.triple ∈ closure (range graphMap) := pull_mem_marked_graph_of_fields hθ hu h
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hz
  choose F hF using hs
  refine ⟨F,tendsto_subtype_rng.mpr ?_⟩
  change Tendsto (fun n => unweight.symm (graphMap (F n))) atTop (𝓝 (unweight.symm h.triple))
  simpa only [Function.comp_def,hF] using (unweight.symm.continuous.tendsto h.triple).comp hlim

/-- The ordinary part submodule imposes exactly quasi-everywhere vanishing off
the closed sheet. -/
theorem basePart_iff_qe_zero {a : ℂ} {r R : ℝ} {u : Ub} {g : Conf → ℝ}
    (hg : GinForm.ginForm.IsQRep (UnmarkedForm.i u) g) :
    u ∈ BasePart a r R ↔
      GinForm.ginForm.cap {ξ | ξ ∉ KilledRows.isolationSheet a r R ∧ g ξ ≠ 0} = 0 :=
  KilledRows.supportedOff_iff_cap (KilledRows.isClosed_isolationSheet a r R).isOpen_compl hg

/-- The marked part submodule imposes exactly quasi-everywhere vanishing off
the corresponding closed chart. -/
theorem labPart_iff_qe_zero {a : ℂ} {r R : ℝ} {v : Mb} {g : Lab → ℝ}
    (hg : TaggedForm.markedForm.IsQRep (TaggedForm.i v) g) :
    v ∈ LabPart a r R ↔ TaggedForm.markedForm.cap {q | q ∉ labSheet a r R ∧ g q ≠ 0} = 0 :=
  marked_supported_iff_qe_zero (isClosed_labSheet a r R) hg

end FormNormConvergence

section ChartCapacity

open private isOpen_compact_count_lt from Ginibre.Dyn.AtomBranches

private theorem base_subset_interior_wide {a : ℂ} {r R : ℝ} (c : SheetCollar a r R) :
    KilledRows.isolationSheet a r R ⊆ interior (KilledRows.isolationSheet a c.inner c.outer) := by
  let W : Set Conf := {ξ | 0 < ξ.toMeasure (Metric.ball a c.inner)} ∩
    {ξ | ξ.toMeasure (Metric.closedBall a c.outer) < (2 : ℕ)}
  have hW : IsOpen W :=
    ((lowerSemicontinuous_count_open Metric.isOpen_ball).isOpen_preimage 0).inter
      (isOpen_compact_count_lt (isCompact_closedBall a c.outer) 2)
  have hKW : KilledRows.isolationSheet a r R ⊆ W := by
    intro ξ hξ
    constructor
    · exact zero_lt_one.trans_le (hξ.1.trans (measure_mono
        (Metric.closedBall_subset_ball c.r_inner)))
    · change ξ.toMeasure (Metric.closedBall a c.outer) < _
      exact ((measure_mono (Metric.closedBall_subset_ball c.outer_R)).trans hξ.2).trans_lt (by norm_num)
  have hWK : W ⊆ KilledRows.isolationSheet a c.inner c.outer := by
    intro ξ hξ
    obtain ⟨m,hm⟩ := ξ.count_nat (Metric.ball a c.inner) Metric.isOpen_ball.measurableSet Metric.isBounded_ball
    obtain ⟨n,hn⟩ := ξ.count_nat (Metric.closedBall a c.outer)
      Metric.isClosed_closedBall.measurableSet Metric.isBounded_closedBall
    have hm' : 1 ≤ ξ.toMeasure (Metric.ball a c.inner) := by
      have hp : 0 < ξ.toMeasure (Metric.ball a c.inner) := hξ.1
      rw [hm] at hp ⊢
      exact_mod_cast (show 1 ≤ m by exact Nat.succ_le_of_lt (by exact_mod_cast hp))
    have hn' : ξ.toMeasure (Metric.closedBall a c.outer) ≤ 1 := by
      have hp : ξ.toMeasure (Metric.closedBall a c.outer) < ((2 : ℕ) : ℝ≥0∞) := hξ.2
      rw [hn] at hp ⊢
      exact_mod_cast (show n ≤ 1 by exact Nat.le_of_lt_succ (by exact_mod_cast hp))
    exact ⟨hm'.trans (measure_mono Metric.ball_subset_closedBall),
      (measure_mono Metric.ball_subset_closedBall).trans hn'⟩
  exact hKW.trans (interior_maximal hWK hW)

private theorem exists_lab_collar_plateau (a : ℂ) (r R : ℝ) (h₀ : 0 < r) (hr : r < R) :
    ∃ V : Set Lab, IsOpen V ∧ labSheet a r R ⊆ V ∧ EqOn (sheetCollar a r R h₀ hr).gate.θ 1 V := by
  let β := collarTag a r R h₀ hr
  let b := collarCount a r R h₀ hr
  let V : Set Lab := Metric.ball a β.rIn ×ˢ {s | s.stat (sqBump b) < 1/2}
  refine ⟨V,Metric.isOpen_ball.prod (isOpen_Iio.preimage (continuous_stat _)),?_,?_⟩
  · intro q hq
    have hstat : q.2.stat (sqBump b) = 0 := by
      apply integral_eq_zero_of_ae
      have he : ∀ᵐ z ∂q.2.toMeasure, z ∉ Metric.ball a R :=
        ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hq.2)
      filter_upwards [he] with z hz
      have hbn : z ∉ Metric.ball a b.rOut := fun h =>
        hz (Metric.ball_subset_ball (by dsimp [b,collarCount,midOuter]; linarith : b.rOut ≤ R) h)
      have hb : b z = 0 := Function.notMem_support.mp fun hy => hbn (b.support_eq ▸ hy)
      change b z * b z = 0
      rw [hb,mul_zero]
    refine ⟨Metric.closedBall_subset_ball (by dsimp [β,collarTag,midInner]; linarith) hq.1,?_⟩
    change q.2.stat (sqBump b) < 1/2
    rw [hstat]
    norm_num
  · intro q hq
    change β q.1 * TaggedCutoff.χ (q.2.stat (sqBump b) / 1) = 1
    have hn : 0 ≤ q.2.stat (sqBump b) := integral_nonneg (sqBump_nonneg b)
    have hcut : TaggedCutoff.χ (q.2.stat (sqBump b)) = 1 := by
      apply ConfFormNest.nestCutoff.one_of_mem_closedBall
      change dist (q.2.stat (sqBump b)) 0 ≤ (1/2 : ℝ)
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
      exact (show q.2.stat (sqBump b) < 1/2 from hq.2).le
    rw [β.one_of_mem_closedBall (Metric.ball_subset_closedBall hq.1),div_one,hcut,mul_one]

/-- Outer capacity on the closed marked sheet, for every unmarked set. -/
theorem cap_on_labSheet (a : ℂ) (r R : ℝ) (h₀ : 0 < r) (hr : r < R) (A : Set Conf) :
    let c := sheetCollar a r R h₀ hr
    TaggedForm.markedForm.cap (labSheet a r R ∩ kappa ⁻¹' A) ≤
      ENNReal.ofReal ((‖c.gate.Ltheta‖+1)^2) * GinForm.ginForm.cap A := by
  dsimp only
  obtain ⟨V,hV,hUV,hθ⟩ := exists_lab_collar_plateau a r R h₀ hr
  exact (TaggedForm.markedForm.cap_mono (inter_subset_inter_left _ hUV)).trans
    ((sheetCollar a r R h₀ hr).gate.cap_pull_plateau hV hθ A)

/-- The inverse comparison on the closed unmarked sheet allows any marked set. -/
theorem cap_on_isolationSheet (a : ℂ) (r R : ℝ) (h₀ : 0 < r) (hr : r < R) (A : Set Lab) :
    let c := sheetCollar a r R h₀ hr
    GinForm.ginForm.cap (KilledRows.isolationSheet a r R ∩ sheetInverse a hr ⁻¹' A) ≤
      ENNReal.ofReal ((‖c.gate.Jtheta c.inner_outer c.support‖+1)^2) *
        TaggedForm.markedForm.cap A := by
  dsimp only
  let c := sheetCollar a r R h₀ hr
  let W := KilledRows.isolationSheet a c.inner c.outer
  obtain ⟨U,hU,hsub,hθ⟩ := exists_lab_collar_plateau a r R h₀ hr
  let V := interior W ∩ sheetInverse a c.inner_outer ⁻¹' U
  have hV : IsOpen V := ((continuousOn_sheetInverse a c.inner_outer).mono
    (interior_subset : interior W ⊆ W)).isOpen_inter_preimage isOpen_interior hU
  have hK : KilledRows.isolationSheet a r R ⊆ V := by
    intro ξ hξ
    have hi := base_subset_interior_wide c hξ
    exact ⟨hi,hsub (wide_lab_of_small_reinsert c (sheetInverse_mem c.inner_outer (interior_subset hi))
      (by rwa [kappa_sheetInverse c.inner_outer (interior_subset hi)]))⟩
  refine (GinForm.ginForm.cap_mono (b := V ∩ sheetInverse a c.inner_outer ⁻¹' A) ?_).trans
    (c.gate.cap_inverse_plateau c.inner_outer c.support hV
      (inter_subset_left.trans interior_subset) (fun ξ hξ => hθ hξ.2) A)
  rintro ξ ⟨hξ,hξ'⟩
  refine ⟨hK hξ,?_⟩
  have he : sheetInverse a c.inner_outer ξ = sheetInverse a hr ξ := by
    have h := sheetInverse_kappa c.inner_outer (small_lab_subset_large c (sheetInverse_mem hr hξ))
    rwa [kappa_sheetInverse hr hξ] at h
  change sheetInverse a c.inner_outer ξ ∈ A
  rwa [he]

end ChartCapacity

end Ginibre.Dyn.MarkedChartsFull
