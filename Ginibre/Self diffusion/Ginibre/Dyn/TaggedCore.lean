import Ginibre.Dyn.UnmarkedCore
import Ginibre.Dyn.HamzaCarrier
import Ginibre.Dyn.SectorLift
import Mathlib.Topology.Algebra.Module.LinearPMap

/-! The ordinary one-Campbell core in laboratory coordinates. -/

namespace Ginibre.Dyn.TaggedCore

open MeasureTheory ProbabilityTheory Function
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core Ginibre.Static
open Ginibre.Dyn.UnmarkedCore Ginibre.Dyn.HamzaCarrier
open scoped ContDiff ENNReal

noncomputable section

open private hasGradientAt_move measurable_gradient_family measurable_move_at
  from Ginibre.Dyn.UnmarkedCore

abbrev Lab := ℂ × Conf
abbrev PointedLab := Lab × ℂ

def gamma (P : Measure Conf) : Measure Lab :=
  (Gamma P 1).map fun y => (y.1 0, y.2)

def gammaSharp (P : Measure Conf) : Measure PointedLab :=
  gamma P ⊗ₘ (confKernel.comap Prod.snd measurable_snd)

abbrev Γ := GinInst.ginGamma
abbrev Γsharp := gammaSharp mu
abbrev LabH := Lp ℝ 2 Γ
abbrev LabK := Lp ℂ 2 Γ × Lp ℂ 2 Γsharp

theorem gamma_mu : gamma mu = Γ := rfl

def LabTensor : Submodule ℝ (Lab → ℝ) :=
  Submodule.span ℝ {F | ∃ (φ : ℂ → ℝ) (g : Conf → ℝ),
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ g ∈ Csector ∧
    F = fun q => φ q.1 * g q.2}

theorem tensor_mem_LabTensor {φ : ℂ → ℝ} {g : Conf → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (hg : g ∈ Csector) :
    (fun q : Lab => φ q.1 * g q.2) ∈ LabTensor :=
  Submodule.subset_span ⟨φ, g, hφ, hcs, hg, rfl⟩

def tagGrad (F : Lab → ℝ) (q : Lab) : ℂ :=
  gradient (fun h : ℂ => F (q.1 + h, q.2)) 0

def otherGrad (F : Lab → ℝ) (q : PointedLab) : ℂ :=
  gradient (fun h : ℂ => F (q.1.1, GinInst.kin.move (q.1.2, q.2) h)) 0

private theorem tensor_properties {F : Lab → ℝ} (hF : F ∈ LabTensor) :
    Measurable F ∧
    (∀ q : Lab, DifferentiableAt ℝ (fun h : ℂ => F (q.1 + h, q.2)) 0) ∧
    (∀ q : PointedLab, DifferentiableAt ℝ
      (fun h : ℂ => F (q.1.1, GinInst.kin.move (q.1.2, q.2) h)) 0) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨φ, g, hφ, _, hg, rfl⟩ := hF
    refine ⟨(hφ.continuous.measurable.comp measurable_fst).mul
      (hg.1.comp measurable_snd), fun q => ?_, fun q => ?_⟩
    · have hs : DifferentiableAt ℝ (fun h : ℂ => q.1 + h) 0 :=
        (differentiableAt_const q.1).add differentiableAt_id
      exact ((hφ.differentiable (by simp)).differentiableAt.comp (0 : ℂ) hs).mul_const (g q.2)
    · exact ((hasGradientAt_move hg (q.1.2, q.2)).differentiableAt).const_mul (φ q.1.1)
  | zero => exact ⟨measurable_const, fun _ => differentiableAt_const _, fun _ => differentiableAt_const _⟩
  | add F G _ _ hF hG =>
    exact ⟨hF.1.add hG.1, fun q => (hF.2.1 q).add (hG.2.1 q),
      fun q => (hF.2.2 q).add (hG.2.2 q)⟩
  | smul c F _ hF =>
    exact ⟨hF.1.const_smul c, fun q => (hF.2.1 q).const_smul c,
      fun q => (hF.2.2 q).const_smul c⟩

theorem measurable_of_mem_LabTensor {F : Lab → ℝ} (hF : F ∈ LabTensor) : Measurable F :=
  (tensor_properties hF).1

theorem measurable_tagGrad {F : Lab → ℝ} (hF : F ∈ LabTensor) : Measurable (tagGrad F) := by
  apply measurable_gradient_family
  · intro h
    exact (measurable_of_mem_LabTensor hF).comp ((measurable_fst.add_const h).prodMk measurable_snd)
  · intro q
    exact (tensor_properties hF).2.1 q |>.hasFDerivAt.hasGradientAt

theorem measurable_otherGrad {F : Lab → ℝ} (hF : F ∈ LabTensor) : Measurable (otherGrad F) := by
  apply measurable_gradient_family
  · intro h
    exact (measurable_of_mem_LabTensor hF).comp
      (measurable_fst.fst.prodMk ((measurable_move_at h).comp (measurable_fst.snd.prodMk measurable_snd)))
  · intro q
    exact (tensor_properties hF).2.2 q |>.hasFDerivAt.hasGradientAt

@[simp] theorem tagGrad_zero : tagGrad 0 = 0 := by ext q; simp [tagGrad]
@[simp] theorem otherGrad_zero : otherGrad 0 = 0 := by ext q; simp [otherGrad]

theorem tagGrad_add {F G : Lab → ℝ} (hF : F ∈ LabTensor) (hG : G ∈ LabTensor) :
    tagGrad (F + G) = tagGrad F + tagGrad G := by
  funext q
  exact gradient_add_of_differentiableAt ((tensor_properties hF).2.1 q) ((tensor_properties hG).2.1 q)

theorem otherGrad_add {F G : Lab → ℝ} (hF : F ∈ LabTensor) (hG : G ∈ LabTensor) :
    otherGrad (F + G) = otherGrad F + otherGrad G := by
  funext q
  exact gradient_add_of_differentiableAt ((tensor_properties hF).2.2 q) ((tensor_properties hG).2.2 q)

theorem tagGrad_smul (c : ℝ) {F : Lab → ℝ} (hF : F ∈ LabTensor) :
    tagGrad (c • F) = c • tagGrad F := by
  funext q
  exact gradient_smul_of_differentiableAt ((tensor_properties hF).2.1 q) c

theorem otherGrad_smul (c : ℝ) {F : Lab → ℝ} (hF : F ∈ LabTensor) :
    otherGrad (c • F) = c • otherGrad F := by
  funext q
  exact gradient_smul_of_differentiableAt ((tensor_properties hF).2.2 q) c

/-- Finite energy is tested after taking the whole algebraic tensor sum. -/
def LabD0 : Submodule ℝ (Lab → ℝ) where
  carrier := {F | F ∈ LabTensor ∧ MemLp F 2 Γ ∧ MemLp (tagGrad F) 2 Γ ∧
    MemLp (otherGrad F) 2 Γsharp}
  zero_mem' := ⟨LabTensor.zero_mem, MemLp.zero, by simp [MemLp.zero], by simp [MemLp.zero]⟩
  add_mem' := by
    rintro F G ⟨hF, hvF, htF, hoF⟩ ⟨hG, hvG, htG, hoG⟩
    exact ⟨LabTensor.add_mem hF hG, hvF.add hvG,
      tagGrad_add hF hG ▸ htF.add htG, otherGrad_add hF hG ▸ hoF.add hoG⟩
  smul_mem' := by
    rintro c F ⟨hF, hvF, htF, hoF⟩
    exact ⟨LabTensor.smul_mem c hF, hvF.const_smul c,
      tagGrad_smul c hF ▸ htF.const_smul c, otherGrad_smul c hF ▸ hoF.const_smul c⟩

def value (F : LabD0) : LabH := F.2.2.1.toLp F.1
def tagClass (F : LabD0) : Lp ℂ 2 Γ := F.2.2.2.1.toLp (tagGrad F.1)
def otherClass (F : LabD0) : Lp ℂ 2 Γsharp := F.2.2.2.2.toLp (otherGrad F.1)

def graphMap : LabD0 →ₗ[ℝ] LabH × LabK where
  toFun F := (value F, tagClass F, otherClass F)
  map_add' F G := by
    refine Prod.ext (MemLp.toLp_add F.2.2.1 G.2.2.1) (Prod.ext ?_ ?_)
    · change tagClass (F + G) = tagClass F + tagClass G
      unfold tagClass
      rw [← MemLp.toLp_add F.2.2.2.1 G.2.2.2.1]
      apply MemLp.toLp_congr
      exact Filter.EventuallyEq.of_eq (tagGrad_add F.2.1 G.2.1)
    · change otherClass (F + G) = otherClass F + otherClass G
      unfold otherClass
      rw [← MemLp.toLp_add F.2.2.2.2 G.2.2.2.2]
      apply MemLp.toLp_congr
      exact Filter.EventuallyEq.of_eq (otherGrad_add F.2.1 G.2.1)
  map_smul' c F := by
    refine Prod.ext (MemLp.toLp_const_smul c F.2.2.1) (Prod.ext ?_ ?_)
    · change tagClass (c • F) = c • tagClass F
      unfold tagClass
      rw [← MemLp.toLp_const_smul c F.2.2.2.1]
      apply MemLp.toLp_congr
      exact Filter.EventuallyEq.of_eq (tagGrad_smul c F.2.1)
    · change otherClass (c • F) = c • otherClass F
      unfold otherClass
      rw [← MemLp.toLp_const_smul c F.2.2.2.2]
      apply MemLp.toLp_congr
      exact Filter.EventuallyEq.of_eq (otherGrad_smul c F.2.1)

def labGraph : Submodule ℝ (LabH × LabK) := LinearMap.range graphMap

def labEnergy (F G : LabD0) : ℝ :=
  (1 / 2 : ℝ) * (inner ℝ (tagClass F) (tagClass G) + inner ℝ (otherClass F) (otherClass G))

theorem labEnergy_eq_integrals (F G : LabD0) :
    labEnergy F G = (1 / 2 : ℝ) *
      ((∫ q, inner ℝ (tagGrad F.1 q) (tagGrad G.1 q) ∂Γ) +
       (∫ q, inner ℝ (otherGrad F.1 q) (otherGrad G.1 q) ∂Γsharp)) := by
  unfold labEnergy
  rw [L2.inner_def, L2.inner_def]
  congr 2
  · apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp F.2.2.2.1, MemLp.coeFn_toLp G.2.2.2.1] with q hF hG
    exact congrArg₂ (inner ℝ) hF hG
  · apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp F.2.2.2.2, MemLp.coeFn_toLp G.2.2.2.2] with q hF hG
    exact congrArg₂ (inner ℝ) hF hG

/-- Pin the raw graph, its partial operator, and the vertical test on its closure. -/
def TaggedClosablePinned : Prop :=
  labGraph.toLinearPMap.graph = labGraph ∧
  labGraph.toLinearPMap.IsClosable ∧
  ∀ G : LabK, ((0 : LabH), G) ∈ labGraph.topologicalClosure → G = 0

def markSlot {m : ℕ} (y : Conf × (Fin (m + 1) → ℂ)) : Lab :=
  (y.2 0, Dict.addConf y.1 (ofTuple (Fin.tail y.2)))

def pointSlot {m : ℕ} (i : Fin m) (y : Conf × (Fin (m + 1) → ℂ)) : PointedLab :=
  (markSlot y, y.2 i.succ)

theorem measurable_markSlot (m : ℕ) : Measurable (markSlot (m := m)) := by
  refine ((measurable_pi_apply 0).comp measurable_snd).prodMk ?_
  exact Ginibre.Dyn.SectorLift.measurable_addConf.comp
    (measurable_fst.prodMk ((measurable_ofTuple m).comp
      (measurable_pi_iff.2 fun i => (measurable_pi_apply i.succ).comp measurable_snd)))

theorem measurable_pointSlot {m : ℕ} (i : Fin m) : Measurable (pointSlot i) :=
  (measurable_markSlot m).prodMk ((measurable_pi_apply i.succ).comp measurable_snd)

def labChart {m : ℕ} (F : Lab → ℝ) (a : Conf) (p : Fin (m + 1) → ℂ) : ℝ :=
  F (markSlot (a, p))

theorem contDiff_labChart {m : ℕ} {F : Lab → ℝ} (hF : F ∈ LabTensor) (a : Conf) :
    ContDiff ℝ ∞ (labChart (m := m) F a) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨φ, g, hφ, _, hg, rfl⟩ := hF
    exact (hφ.comp (contDiff_apply ℝ ℂ 0)).mul
      ((contDiff_chart hg a).comp (contDiff_pi.2 fun i : Fin m => contDiff_apply ℝ ℂ i.succ))
  | zero => exact contDiff_const
  | add F G _ _ hF hG => exact hF.add hG
  | smul c F _ hF => exact hF.const_smul c

def labSlots {m : ℕ} (F : Lab → ℝ) (y : Conf × (Fin (m + 1) → ℂ)) : TupleL2 (m + 1) :=
  slotGradient (m + 1) (fderiv ℝ (labChart F y.1) y.2)

private theorem gradient_labChart_slot {m : ℕ} {F : Lab → ℝ} (hF : F ∈ LabTensor)
    (y : Conf × (Fin (m + 1) → ℂ)) (i : Fin (m + 1)) :
    gradient (fun h : ℂ => labChart F y.1 (y.2 + Pi.single i h)) 0 = labSlots F y i := by
  unfold gradient labSlots
  rw [slotGradient_fderiv_coordinate ((contDiff_labChart hF y.1).differentiable (by simp) y.2)]
  simp

theorem slotGradient_labChart_zero {m : ℕ} {F : Lab → ℝ} (hF : F ∈ LabTensor)
    (y : Conf × (Fin (m + 1) → ℂ)) : labSlots F y 0 = tagGrad F (markSlot y) := by
  rw [← gradient_labChart_slot hF y 0]
  have h (t : ℂ) : Fin.tail (y.2 + Pi.single 0 t) = Fin.tail y.2 := by
    funext j
    simp [Fin.tail]
  simp only [labChart, tagGrad, markSlot, h, Pi.add_apply, Pi.single_eq_same]

theorem slotGradient_labChart_succ {m : ℕ} {F : Lab → ℝ} (hF : F ∈ LabTensor)
    (y : Conf × (Fin (m + 1) → ℂ)) (j : Fin m) :
    labSlots F y j.succ = otherGrad F (pointSlot j y) := by
  rw [← gradient_labChart_slot hF y j.succ]
  have h (t : ℂ) : Fin.tail (y.2 + Pi.single j.succ t) = Fin.tail y.2 + Pi.single j t := by
    funext i
    by_cases hij : i = j
    · subst i
      simp [Fin.tail]
    · simp [Fin.tail, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (fun h => hij (Fin.succ_injective _ h))]
  unfold otherGrad
  congr 1
  funext t
  have h0 : (y.2 + Pi.single j.succ t : Fin (m + 1) → ℂ) 0 = y.2 0 := by simp
  have hv := move_eq_chart y.1 (Fin.tail y.2) j t
  simp only [labChart, markSlot, pointSlot, h0, h, ← hv, Fin.tail]

end
end Ginibre.Dyn.TaggedCore
