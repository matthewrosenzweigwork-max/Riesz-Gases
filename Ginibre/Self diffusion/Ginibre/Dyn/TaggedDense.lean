import Ginibre.Dyn.RelDense
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-! Density of the finite-energy laboratory tensor core on the actual one-Campbell law.

Integration obligation (C1-A/C1-E): identify the local `gamma`, `gammaSharp`, `LabTensor`,
`tagGrad`, `otherGrad`, `LabD0`, and `labGraph` below with the corresponding
`TaggedCore` definitions. The graph has coordinates value, then (tag gradient, remainder
gradient). The finite-energy filter applies to the whole tensor sum.
-/

namespace Ginibre.Dyn.TaggedDense

open Filter MeasureTheory ProbabilityTheory Set Function Bornology
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core Ginibre.Static GinibreLimit GinibrePalm
open scoped ContDiff ENNReal Topology CompactlySupported RealInnerProductSpace

noncomputable section

abbrev Z := ℂ × Conf
abbrev Zsharp := Z × ℂ

def gamma (P : Measure Conf) : Measure Z :=
  (Gamma P 1).map fun y => (y.1 0, y.2)

def gammaSharp (P : Measure Conf) : Measure Zsharp :=
  gamma P ⊗ₘ (confKernel.comap Prod.snd measurable_snd)

abbrev Γ := gamma (ginInf : Measure Conf)
abbrev Γsharp := gammaSharp (ginInf : Measure Conf)
abbrev LabH := Lp ℝ 2 Γ
abbrev LabK := Lp ℂ 2 Γ × Lp ℂ 2 Γsharp

theorem gamma_eq_ginGamma : Γ = GinInst.ginGamma := rfl

private def tensor (φ : ℂ → ℝ) (g : Conf → ℝ) : Z → ℝ := fun p => φ p.1 * g p.2

def LabTensor : Submodule ℝ (Z → ℝ) :=
  Submodule.span ℝ {F | ∃ φ : ℂ → ℝ, ∃ g : Conf → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ g ∈ Csector ∧ F = tensor φ g}

def tagGrad (F : Z → ℝ) (p : Z) : ℂ :=
  gradient (fun h : ℂ => F (p.1 + h, p.2)) 0

def otherGrad (F : Z → ℝ) (q : Zsharp) : ℂ :=
  gradient (fun h : ℂ => F (q.1.1, GinInst.kin.move (q.1.2, q.2) h)) 0

private theorem germs {F : Z → ℝ} (hF : F ∈ LabTensor) :
    (∀ p : Z, DifferentiableAt ℝ (fun h : ℂ => F (p.1 + h, p.2)) 0) ∧
    (∀ q : Zsharp,
      DifferentiableAt ℝ (fun h : ℂ => F (q.1.1, GinInst.kin.move (q.1.2, q.2) h)) 0) := by
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨φ, g, hφ, -, hg, rfl⟩ := h
    refine ⟨fun p => ?_, fun q => ?_⟩
    · have h : DifferentiableAt ℝ (fun h : ℂ => p.1 + h) 0 :=
        differentiableAt_id.const_add _
      simpa only [tensor, Function.comp_def] using
        ((hφ.differentiable (by simp) _).comp (0 : ℂ) h).mul_const (g p.2)
    · exact (differentiableAt_const (φ q.1.1)).mul ((guard_kin_Csector hg).2 (q.1.2, q.2))
  | zero => exact ⟨fun _ => differentiableAt_const (0 : ℝ), fun _ => differentiableAt_const (0 : ℝ)⟩
  | add F H _ _ hF hH =>
    exact ⟨fun p => (hF.1 p).add (hH.1 p), fun q => (hF.2 q).add (hH.2 q)⟩
  | smul c F _ hF =>
    exact ⟨fun p => (hF.1 p).const_smul c, fun q => (hF.2 q).const_smul c⟩

private theorem tagGrad_add {F H : Z → ℝ} (hF : F ∈ LabTensor) (hH : H ∈ LabTensor) :
    tagGrad (F + H) = tagGrad F + tagGrad H :=
  funext fun p => gradient_add_of_differentiableAt ((germs hF).1 p) ((germs hH).1 p)

private theorem otherGrad_add {F H : Z → ℝ} (hF : F ∈ LabTensor) (hH : H ∈ LabTensor) :
    otherGrad (F + H) = otherGrad F + otherGrad H :=
  funext fun q => gradient_add_of_differentiableAt ((germs hF).2 q) ((germs hH).2 q)

private theorem tagGrad_smul {F : Z → ℝ} (hF : F ∈ LabTensor) (c : ℝ) :
    tagGrad (c • F) = c • tagGrad F :=
  funext fun p => gradient_smul_of_differentiableAt ((germs hF).1 p) c

private theorem otherGrad_smul {F : Z → ℝ} (hF : F ∈ LabTensor) (c : ℝ) :
    otherGrad (c • F) = c • otherGrad F :=
  funext fun q => gradient_smul_of_differentiableAt ((germs hF).2 q) c

def LabD0 : Submodule ℝ (Z → ℝ) where
  carrier := {F | F ∈ LabTensor ∧ MemLp F 2 Γ ∧
    MemLp (tagGrad F) 2 Γ ∧ MemLp (otherGrad F) 2 Γsharp}
  zero_mem' := by
    refine ⟨LabTensor.zero_mem, MemLp.zero, ?_, ?_⟩
    · have : tagGrad (0 : Z → ℝ) = 0 := by
        funext p
        exact gradient_fun_const (0 : ℂ) (0 : ℝ)
      rw [this]
      exact MemLp.zero
    · have : otherGrad (0 : Z → ℝ) = 0 := by
        funext q
        exact gradient_fun_const (0 : ℂ) (0 : ℝ)
      rw [this]
      exact MemLp.zero
  add_mem' := by
    intro F H hF hH
    refine ⟨LabTensor.add_mem hF.1 hH.1, hF.2.1.add hH.2.1, ?_, ?_⟩
    · rw [tagGrad_add hF.1 hH.1]
      exact hF.2.2.1.add hH.2.2.1
    · rw [otherGrad_add hF.1 hH.1]
      exact hF.2.2.2.add hH.2.2.2
  smul_mem' := by
    intro c F hF
    refine ⟨LabTensor.smul_mem c hF.1, hF.2.1.const_smul c, ?_, ?_⟩
    · rw [tagGrad_smul hF.1]
      exact hF.2.2.1.const_smul c
    · rw [otherGrad_smul hF.1]
      exact hF.2.2.2.const_smul c

private def valueLinear : LabD0 →ₗ[ℝ] LabH where
  toFun F := F.2.2.1.toLp F.1
  map_add' F H := MemLp.toLp_add F.2.2.1 H.2.2.1
  map_smul' c F := MemLp.toLp_const_smul c F.2.2.1

private def tagLinear : LabD0 →ₗ[ℝ] Lp ℂ 2 Γ where
  toFun F := F.2.2.2.1.toLp (tagGrad F.1)
  map_add' F H := by
    dsimp
    rw [← MemLp.toLp_add F.2.2.2.1 H.2.2.2.1]
    apply MemLp.toLp_congr
    exact (EventuallyEq.of_eq (tagGrad_add F.2.1 H.2.1))
  map_smul' c F := by
    dsimp
    rw [← MemLp.toLp_const_smul c F.2.2.2.1]
    apply MemLp.toLp_congr
    exact (EventuallyEq.of_eq (tagGrad_smul F.2.1 c))

private def otherLinear : LabD0 →ₗ[ℝ] Lp ℂ 2 Γsharp where
  toFun F := F.2.2.2.2.toLp (otherGrad F.1)
  map_add' F H := by
    dsimp
    rw [← MemLp.toLp_add F.2.2.2.2 H.2.2.2.2]
    apply MemLp.toLp_congr
    exact (EventuallyEq.of_eq (otherGrad_add F.2.1 H.2.1))
  map_smul' c F := by
    dsimp
    rw [← MemLp.toLp_const_smul c F.2.2.2.2]
    apply MemLp.toLp_congr
    exact (EventuallyEq.of_eq (otherGrad_smul F.2.1 c))

def labGraphMap : LabD0 →ₗ[ℝ] (LabH × LabK) :=
  valueLinear.prod (tagLinear.prod otherLinear)

def labGraph : Submodule ℝ (LabH × LabK) := LinearMap.range labGraphMap

private theorem gamma_eq_map :
    Γ = ((ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℂ)).prod palmLaw).map
      (fun p : Z => (p.1, shift p.1 p.2)) := by
  change (Gamma (ginInf : Measure Conf) 1).map (fun y => (y.1 0, y.2)) = _
  rw [Gamma_one_eq_map, Measure.map_map (by fun_prop)
    ((measurable_pi_iff.2 fun _ => measurable_fst).prodMk measurable_shiftPair)]
  rfl

private theorem gamma_tag_mass {A : Set ℂ} (hA : MeasurableSet A) :
    Γ (A ×ˢ univ) = ENNReal.ofReal Real.pi⁻¹ * volume A := by
  rw [gamma_eq_map, Measure.map_apply (measurable_fst.prodMk measurable_shiftPair)
    (hA.prod MeasurableSet.univ)]
  change ((ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℂ)).prod palmLaw) (A ×ˢ univ) = _
  rw [Measure.prod_prod, measure_univ, mul_one, Measure.smul_apply, smul_eq_mul]

private instance gamma_sfinite : SFinite (gamma (ginInf : Measure Conf)) := by
  rw [show gamma (ginInf : Measure Conf) = Γ from rfl, gamma_eq_map]
  infer_instance

private theorem gammaSharp_tag_particle_mass {A K : Set ℂ} (hA : MeasurableSet A)
    (hK : MeasurableSet K) (hbK : IsBounded K) :
    Γsharp ((A ×ˢ univ) ×ˢ K) ≤
      (ENNReal.ofReal Real.pi⁻¹ * volume A) * (ENNReal.ofReal Real.pi⁻¹ * volume K) := by
  let ρ := ENNReal.ofReal Real.pi⁻¹
  let W : Set Z := A ×ˢ univ
  let lab : Z → Z := fun p => (p.1, shift p.1 p.2)
  have hW : MeasurableSet W := hA.prod MeasurableSet.univ
  have hlab : Measurable lab := measurable_fst.prodMk measurable_shiftPair
  have hΓ : Γ.restrict W = (((ρ • volume).restrict A).prod palmLaw).map lab := by
    rw [gamma_eq_map, Measure.restrict_map hlab hW]
    change Measure.map lab (((ρ • volume).prod palmLaw).restrict (A ×ˢ univ)) = _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  change gammaSharp (ginInf : Measure Conf) (W ×ˢ K) ≤ _
  rw [gammaSharp, Measure.compProd_apply_prod hW hK]
  change (∫⁻ p : Z, p.2.toMeasure K ∂Γ.restrict W) ≤ _
  have hcount : Measurable (fun p : Z => p.2.toMeasure K) :=
    (measurable_count hK).comp measurable_snd
  rw [hΓ, lintegral_map hcount hlab]
  have hf : Measurable (fun p : Z => (shift p.1 p.2).toMeasure K) :=
    (measurable_count hK).comp measurable_shiftPair
  rw [lintegral_prod _ hf.aemeasurable]
  calc
    _ ≤ ∫⁻ _ : ℂ, ρ * volume K ∂((ρ • volume).restrict A) := by
      apply lintegral_mono
      intro x
      have h := RelDense.palm_count_first_le ((measurable_add_const x) hK)
        ((IsometryEquiv.addRight x).isometry.antilipschitzWith.isBounded_preimage hbK)
      simpa only [shift_apply _ _ hK, measure_preimage_add_right] using h
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul, mul_comm]

private theorem tagGrad_tensor {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (g : Conf → ℝ) (p : Z) :
    tagGrad (tensor φ g) p = g p.2 • gradient φ p.1 := by
  have hφ' : HasFDerivAt φ (fderiv ℝ φ p.1) (p.1 + 0) := by
    simpa using ((hφ.differentiable (by simp) p.1).hasFDerivAt)
  have h := hφ'.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).const_add p.1)
  have hshift : gradient (fun z : ℂ => φ (p.1 + z)) 0 = gradient φ p.1 := by
    unfold gradient
    congr 1
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h.fderiv
  unfold tagGrad tensor
  simp only [mul_comm (φ _) (g _)]
  have hd : DifferentiableAt ℝ (fun z : ℂ => φ (p.1 + z)) 0 := h.differentiableAt
  rw [gradient_smul_of_differentiableAt hd, hshift]

private theorem otherGrad_tensor (φ : ℂ → ℝ) {g : Conf → ℝ} (hg : g ∈ Csector) (p : Zsharp) :
    otherGrad (tensor φ g) p = φ p.1.1 • GinInst.kin.grad g (p.1.2, p.2) := by
  change gradient (fun h : ℂ => φ p.1.1 * g (GinInst.kin.move (p.1.2, p.2) h)) 0 =
    φ p.1.1 • gradient (fun h : ℂ => g (GinInst.kin.move (p.1.2, p.2) h)) 0
  exact gradient_smul_of_differentiableAt ((guard_kin_Csector hg).2 (p.1.2, p.2)) (φ p.1.1)

private theorem memLp_of_bounded_support {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {s : Set α} {f : α → E} (hs : MeasurableSet s) (hμ : μ s ≠ ⊤)
    (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (hzero : ∀ x ∉ s, f x = 0) : MemLp f 2 μ := by
  refine (memLp_indicator_const 2 hs C (Or.inr hμ)).of_le hf (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    exact (hC x).trans (le_abs_self C)
  · rw [hzero x hx, indicator_of_notMem hx]
    simp

private theorem tensor_mem_LabD0 {φ : ℂ → ℝ} {g : Conf → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hg : g ∈ Csector)
    {M : ℝ} (hM : ∀ η, ‖g η‖ ≤ M) {K : Set ℂ} (hK : IsCompact K)
    {C : ℝ} (hC : ∀ p, ‖GinInst.kin.grad g p‖ ≤ C)
    (hzero : ∀ p : Conf × ℂ, p.2 ∉ K → GinInst.kin.grad g p = 0) :
    tensor φ g ∈ LabD0 := by
  let A := tsupport φ
  have hA : IsCompact A := hφc
  have hAm : MeasurableSet A := hA.isClosed.measurableSet
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hAΓ : Γ (A ×ˢ univ) ≠ ⊤ := by
    rw [gamma_tag_mass hAm]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA.isBounded.measure_lt_top).ne
  have hAKΓ : Γsharp ((A ×ˢ univ) ×ˢ K) ≠ ⊤ :=
    ((gammaSharp_tag_particle_mass hAm hKm hK.isBounded).trans_lt
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA.isBounded.measure_lt_top)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.isBounded.measure_lt_top))).ne
  obtain ⟨Mφ, hMφ⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  obtain ⟨Md, hMd⟩ := (hφc.fderiv ℝ).exists_bound_of_continuous hfd
  have hmgrad : Measurable (gradient φ) :=
    (InnerProductSpace.toDual ℝ ℂ).symm.continuous.measurable.comp hfd.measurable
  have hnormd (x : ℂ) : ‖gradient φ x‖ ≤ Md := by
    unfold gradient
    rw [LinearIsometryEquiv.norm_map]
    exact hMd x
  have hz (x : ℂ) (hx : x ∉ A) : φ x = 0 :=
    notMem_support.1 (fun h => hx (subset_tsupport φ h))
  refine ⟨Submodule.subset_span ⟨φ, g, hφ, hφc, hg, rfl⟩, ?_, ?_, ?_⟩
  · refine memLp_of_bounded_support (hAm.prod MeasurableSet.univ) hAΓ
      (((hφ.continuous.measurable.comp measurable_fst).mul (hg.1.comp measurable_snd)).aestronglyMeasurable)
      (C := Mφ * M) (fun p => ?_) (fun p hp => ?_)
    · exact (norm_mul _ _).le.trans (mul_le_mul (hMφ _) (hM _) (norm_nonneg _) ((norm_nonneg _).trans (hMφ 0)))
    · have hx : p.1 ∉ A := fun hx => hp ⟨hx, mem_univ _⟩
      simp [tensor, hz _ hx]
  · simp only [show tagGrad (tensor φ g) = _ from funext (tagGrad_tensor hφ g)]
    refine memLp_of_bounded_support (hAm.prod MeasurableSet.univ) hAΓ
      (((hg.1.comp measurable_snd).smul (hmgrad.comp measurable_fst)).aestronglyMeasurable)
      (C := M * Md) (fun p => ?_) (fun p hp => ?_)
    · rw [norm_smul]
      exact mul_le_mul (hM _) (hnormd _) (norm_nonneg _) ((norm_nonneg _).trans (hM p.2))
    · have hx : p.1 ∉ A := fun hx => hp ⟨hx, mem_univ _⟩
      have hd : fderiv ℝ φ p.1 = 0 := notMem_support.1 (fun h => hx (support_fderiv_subset ℝ h))
      simp [gradient, hd]
  · simp only [show otherGrad (tensor φ g) = _ from funext (otherGrad_tensor φ hg)]
    refine memLp_of_bounded_support ((hAm.prod MeasurableSet.univ).prod hKm) hAKΓ
      (((hφ.continuous.measurable.comp (measurable_fst.comp measurable_fst)).smul
        ((UnmarkedCore.particleGrad_measurable hg).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).aestronglyMeasurable)
      (C := Mφ * C) (fun p => ?_) (fun p hp => ?_)
    · rw [norm_smul]
      exact mul_le_mul (hMφ _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hMφ 0))
    · by_cases hx : p.1.1 ∈ A
      · rw [hzero _ (fun hw => hp ⟨⟨hx, mem_univ _⟩, hw⟩), smul_zero]
      · rw [hz _ hx, zero_smul]

open private exists_gradWeight_bound norm_grad_cylinder_le from Ginibre.Dyn.RelDense

private theorem tensor_cylinder_mem {ι : Type*} [Fintype ι] {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (ψ : ι → UnmarkedDense.Test) (Φ : (ι → ℝ) → ℝ)
    (hΦ : ContDiff ℝ ∞ Φ) (hv : ∃ M, ∀ v, ‖Φ v‖ ≤ M) (hd : ∃ M, ∀ v, ‖fderiv ℝ Φ v‖ ≤ M) :
    tensor φ (fun η => Φ (RelDense.statVec ψ η)) ∈ LabD0 := by
  obtain ⟨M₀, hM₀⟩ := hv
  obtain ⟨M, hM⟩ := hd
  obtain ⟨B, hB₀, hB⟩ := exists_gradWeight_bound ψ
  have hMpos : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hb (p : Conf × ℂ) :
      ‖GinInst.kin.grad (fun η => Φ (RelDense.statVec ψ η)) p‖ ≤
        M * B * (RelDense.window ψ).indicator 1 p.2 := by
    rw [mul_assoc]
    exact (norm_grad_cylinder_le ψ hΦ hM p).trans (mul_le_mul_of_nonneg_left (hB _) hMpos)
  refine tensor_mem_LabD0 hφ hφc (RelDense.cylinder_mem_Csector ψ hΦ)
    (fun η => hM₀ _) (RelDense.isCompact_window ψ) (C := M * B) (fun p => ?_) (fun p hp => ?_)
  · by_cases hp : p.2 ∈ RelDense.window ψ
    · simpa [hp] using hb p
    · exact (hb p).trans (by simp [hp, mul_nonneg hMpos hB₀])
  · exact norm_le_zero_iff.1 (by simpa [hp] using hb p)

private theorem tensor_one_mem {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    tensor φ (1 : Conf → ℝ) ∈ LabD0 := by
  exact tensor_cylinder_mem hφ hφc (ι := Fin 0) (fun i => i.elim0) (fun _ => 1)
    (contDiff_const) ⟨1, by simp⟩ ⟨0, by simp⟩

private theorem exists_open_approx {A : Set ℂ} (hA : IsOpen A) :
    ∃ B : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ ∞ (B n)) ∧ (∀ n x, ‖B n x‖ ≤ 1) ∧
      ∀ x, (fun n => B n x) =ᶠ[atTop] fun _ => A.indicator 1 x := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let K (n : ℕ) : Set ℂ := (⋃ x ∈ Aᶜ, Metric.ball x (r n))ᶜ
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hclosed (n : ℕ) : IsClosed (K n) :=
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball).isClosed_compl
  have hsub (n : ℕ) : K n ⊆ A := by
    intro x hx
    by_contra h
    exact hx (mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨h, Metric.mem_ball_self (hr n)⟩⟩)
  choose B hB hb hs h1 using fun n =>
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hA (hclosed n) (hsub n)
  refine ⟨B, hB, fun n x => ?_, fun x => ?_⟩
  · have hx := hb n ⟨x, rfl⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  by_cases hx : x ∈ A
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hA x hx
    have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ht.eventually_lt_const hε] with n hn
    have hk : x ∈ K n := by
      intro h
      obtain ⟨y, hy⟩ := mem_iUnion.1 h
      obtain ⟨hyA, hyb⟩ := mem_iUnion.1 hy
      apply hyA (hball _)
      rw [Metric.mem_ball, dist_comm]
      exact (Metric.mem_ball.1 hyb).trans hn
    rw [(h1 n x).1 hk, indicator_of_mem hx]
    rfl
  · exact Eventually.of_forall fun n => by
      rw [indicator_of_notMem hx]
      exact notMem_support.mp (by rwa [hs n])

open private statCylinders isPiSystem_statCylinders measurableSet_statCylinder univ_mem_statCylinders
  generateFrom_statCylinders exists_interval_bumps' prod_bumps_props from Ginibre.Dyn.RelDense

private theorem exists_tensor_approx {ι : Type*} {f : ι → UnmarkedDense.Test}
    {E : Set Conf} (hE : E ∈ statCylinders f)
    {A : Set ℂ} (hA : IsOpen A) {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    ∃ F : ℕ → Z → ℝ, (∀ n, F n ∈ LabD0) ∧ (∀ n p, ‖F n p‖ ≤ ‖w p.1‖) ∧
      ∀ p, (fun n => F n p) =ᶠ[atTop] fun _ => (A ×ˢ E).indicator (w ∘ Prod.fst) p := by
  classical
  obtain ⟨U, hdU, hbU, htU⟩ := exists_open_approx hA
  obtain ⟨s, _, I, hI, rfl⟩ := hE
  have hrepr (i : s) :
      ∃ a b : ℚ, I i = (fun ξ : Conf => ξ.stat (f i).1) ⁻¹' Ioo (a : ℝ) (b : ℝ) := by
    obtain ⟨_, ⟨a, b, _, rfl⟩, he⟩ := hI i i.2
    exact ⟨a, b, he.symm⟩
  choose a b hab using hrepr
  choose B hd hc hb hlim using fun i : s => exists_interval_bumps' (a i) (b i)
  let ψ : s → UnmarkedDense.Test := fun i => f i
  let g (n : ℕ) (ξ : Conf) : ℝ := ∏ i : s, B i n (ξ.stat (f i).1)
  have hg (n : ℕ) (ξ : Conf) : ‖g n ξ‖ ≤ 1 := by
    change ‖∏ i : s, B i n (ξ.stat (f i).1)‖ ≤ 1
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ =>
      abs_le.2 ⟨by linarith [(hb i n (ξ.stat (f i).1)).1], (hb i n (ξ.stat (f i).1)).2⟩
  have hgt (ξ : Conf) : (fun n => g n ξ) =ᶠ[atTop] fun _ => (⋂ i ∈ s, I i).indicator 1 ξ := by
    have he : ∀ᶠ n in atTop, ∀ i ∈ (Finset.univ : Finset s),
        B i n (ξ.stat (f i).1) = (I i).indicator 1 ξ := by
      rw [eventually_all_finset]
      intro i _
      simpa only [hab i, indicator, mem_preimage, Pi.one_apply, EventuallyEq]
        using hlim i (ξ.stat (f i).1)
    filter_upwards [he] with n hn
    change ∏ i, B i n (ξ.stat (f i).1) = _
    rw [Finset.prod_congr rfl hn]
    by_cases h : ξ ∈ ⋂ i ∈ s, I i
    · rw [indicator_of_mem h]
      exact Finset.prod_eq_one fun i _ => indicator_of_mem (mem_iInter.1 (mem_iInter.1 h i) i.2) 1
    · rw [indicator_of_notMem h]
      have hbad : ∃ i : s, ξ ∉ I i := by
        by_contra! hh
        exact h (mem_iInter.2 fun i => mem_iInter.2 fun hi => hh ⟨i, hi⟩)
      obtain ⟨i, hi⟩ := hbad
      exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi 1)
  refine ⟨fun n => tensor (w * U n) (g n), fun n => ?_, fun n p => ?_, fun p => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := prod_bumps_props (fun i => B i n) (fun i => hd i n)
      (fun i => hc i n) (fun i => hb i n)
    exact tensor_cylinder_mem (hw.mul (hdU n)) hwc.mul_right ψ
      (fun v => ∏ i, B i n (v i)) h1 h2 h3
  · change ‖(w p.1 * U n p.1) * g n p.2‖ ≤ ‖w p.1‖
    rw [norm_mul, norm_mul]
    calc
      _ ≤ ‖w p.1‖ * ‖U n p.1‖ :=
        mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hg _ _)
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (hbU _ _)
  · filter_upwards [htU p.1, hgt p.2] with n hn hm
    change (w p.1 * U n p.1) * g n p.2 = _
    rw [hn, hm]
    by_cases hx : p.1 ∈ A <;> by_cases hy : p.2 ∈ ⋂ i ∈ s, I i <;>
      simp [hx, hy, Set.mem_prod]

private theorem tag_multiplier_ae_zero {ι : Type*} [Countable ι] {f : ι → UnmarkedDense.Test}
    (hf : Function.Injective (fun ξ : Conf => fun i => ξ.stat (f i).1))
    (u : LabH) (horth : ∀ F : LabD0, ∫ p, u p * F.1 p ∂Γ = 0)
    {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    (fun p : Z => u p * w p.1) =ᵐ[Γ] 0 := by
  let v : Z → ℝ := fun p => u p * w p.1
  have hwmem : MemLp (fun p : Z => w p.1) 2 Γ := by
    have ht : tensor w (1 : Conf → ℝ) = (fun p : Z => w p.1) := by
      funext p
      exact mul_one _
    rw [← ht]
    exact (tensor_one_mem hw hwc).2.1
  have hi : Integrable v Γ := (Lp.memLp u).integrable_mul hwmem
  let C : Set (Set ℂ) := {A | IsOpen A}
  let D : Set (Set Conf) := statCylinders f
  let P : Set (Set Z) := image2 (· ×ˢ ·) C D
  have hC : (univ : Set ℂ) ∈ C := (isOpen_univ : IsOpen (univ : Set ℂ))
  have hD : (univ : Set Conf) ∈ D := univ_mem_statCylinders f
  have hspanC : IsCountablySpanning C := ⟨fun _ => univ, fun _ => hC, iUnion_const _⟩
  have hspanD : IsCountablySpanning D := ⟨fun _ => univ, fun _ => hD, iUnion_const _⟩
  have hgen : (inferInstance : MeasurableSpace Z) = MeasurableSpace.generateFrom P :=
    (generateFrom_eq_prod (BorelSpace.measurable_eq (α := ℂ)).symm
      (generateFrom_statCylinders f hf).symm hspanC hspanD).symm
  have hz (s : Set Z) (hs : s ∈ P) : Γ.withDensityᵥ v s = (0 : SignedMeasure Z) s := by
    obtain ⟨A, hA, E, hE, rfl⟩ := hs
    have hAo : IsOpen A := hA
    have hmeas : MeasurableSet (A ×ˢ E) := hAo.measurableSet.prod (measurableSet_statCylinder hE)
    obtain ⟨F, hF, hbound, ht⟩ := exists_tensor_approx hE hAo hw hwc
    have hl : Tendsto (fun n => ∫ p, u p * F n p ∂Γ) atTop
        (𝓝 (∫ p, (A ×ˢ E).indicator v p ∂Γ)) := by
      apply tendsto_integral_of_dominated_convergence (fun p => ‖v p‖)
      · intro n
        exact (Lp.aestronglyMeasurable u).mul (hF n).2.1.aestronglyMeasurable
      · exact hi.norm
      · intro n
        exact Eventually.of_forall fun p => by
          change ‖u p * F n p‖ ≤ ‖u p * w p.1‖
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left (hbound n p) (norm_nonneg _)
      · refine Eventually.of_forall fun p => tendsto_const_nhds.congr' ?_
        filter_upwards [ht p] with n hn
        rw [hn]
        by_cases hp : p ∈ A ×ˢ E <;> simp [hp, v]
    have hzero : Tendsto (fun n => ∫ p, u p * F n p ∂Γ) atTop (𝓝 0) := by
      simp_rw [show ∀ n, (∫ p, u p * F n p ∂Γ) = 0 from fun n => horth ⟨F n, hF n⟩]
      exact tendsto_const_nhds
    rw [withDensityᵥ_apply hi hmeas, zero_apply, ← integral_indicator hmeas]
    exact tendsto_nhds_unique hl hzero
  have huniv : (univ : Set Z) ∈ P := ⟨univ, hC, univ, hD, univ_prod_univ⟩
  have he : Γ.withDensityᵥ v = (0 : SignedMeasure Z) :=
    VectorMeasure.ext_of_generateFrom P hz hgen (isPiSystem_isOpen.prod (isPiSystem_statCylinders f))
      (hz univ huniv)
  exact hi.ae_eq_of_withDensityᵥ_eq (integrable_zero Z ℝ Γ) (he.trans withDensityᵥ_zero.symm)

/-- The value projection of the raw laboratory graph is dense in the actual one-Campbell L². -/
theorem tagged_core_dense : Dense (Prod.fst '' (labGraph : Set (LabH × LabK))) := by
  obtain ⟨T, hT, hinj⟩ := UnmarkedDense.exists_countable_smooth_tests
  have : Countable T := hT.to_subtype
  let V : Submodule ℝ LabH := labGraph.map (LinearMap.fst ℝ LabH LabK)
  have hV : (V : Set LabH) = Prod.fst '' (labGraph : Set (LabH × LabK)) := Submodule.map_coe _ _
  have hbot : Vᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro u hu
    have horth (F : LabD0) : ∫ p, u p * F.1 p ∂Γ = 0 := by
      have hm : F.2.2.1.toLp F.1 ∈ V := by
        rw [← SetLike.mem_coe, hV]
        exact ⟨labGraphMap F, ⟨F, rfl⟩, rfl⟩
      have h := (V.mem_orthogonal' u).1 hu _ hm
      rw [L2.inner_def] at h
      refine (integral_congr_ae ?_).trans h
      filter_upwards [MemLp.coeFn_toLp F.2.2.1] with p hp
      rw [Real.inner_apply, hp]
    let b (n : ℕ) : ContDiffBump (0 : ℂ) :=
      ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
    have hb (n : ℕ) : (fun p : Z => u p * b n p.1) =ᵐ[Γ] 0 :=
      tag_multiplier_ae_zero (f := (Subtype.val : T → UnmarkedDense.Test)) hinj u horth
        (b n).contDiff (b n).hasCompactSupport
    apply Lp.ext
    refine (show (fun p => u p) =ᵐ[Γ] 0 from ?_).trans (Lp.coeFn_zero ℝ 2 Γ).symm
    filter_upwards [ae_all_iff.2 hb] with p hp
    obtain ⟨n, hn⟩ := exists_nat_gt ‖p.1‖
    have hball : p.1 ∈ Metric.closedBall (0 : ℂ) (b n).rIn := by
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖p.1‖ ≤ (n : ℝ) + 1
      linarith
    simpa [(b n).one_of_mem_closedBall hball] using hp n
  have htop := V.topologicalClosure_eq_top_iff.2 hbot
  rw [← hV, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, htop]
  rfl

/-- Taking the graph closure preserves density of its value domain. -/
theorem tagged_closed_domain_dense :
    Dense (labGraph.topologicalClosure.toLinearPMap.domain : Set LabH) := by
  rw [Submodule.toLinearPMap_domain, Submodule.map_coe]
  exact tagged_core_dense.mono (Set.image_mono subset_closure)

end

end Ginibre.Dyn.TaggedDense
