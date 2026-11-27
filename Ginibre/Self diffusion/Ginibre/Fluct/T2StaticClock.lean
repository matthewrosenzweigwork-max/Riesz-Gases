import Ginibre.Fluct.T2CorePins
import Ginibre.Fluct.T2PalmPins
import Ginibre.Fluct.T2TiltedMode
import Ginibre.Dyn.RelDense
import Ginibre.Fluct.T2TiltedBranch


















noncomputable section

namespace Ginibre.Fluct.T2

open Ginibre.Fluct.T2.Core
open Ginibre.Fluct.Palm (P5Intrinsic)
open Ginibre.ConfSpace Ginibre.Core
open Ginibre.Static MeasureTheory Filter Set
open scoped ENNReal NNReal ContDiff Topology RealInnerProductSpace ComplexInnerProductSpace

/-! ## Contract definitions (verbatim) -/

def SquarePin (u u₂ : D) : Prop :=
  (∀ᵐ η ∂ν, RF.incl u₂ η = (RF.incl u η) ^ 2) ∧
  (∀ᵐ η ∂ν, common u₂ η = (2 * RF.incl u η) • common u η) ∧
  (∀ᵐ p ∂νs, occ u₂ p = (2 * RF.incl u p.1) • occ u p)

def H2 (u u₂ : D) : Prop :=
  SquarePin u u₂ ∧
  (∀ χ : ℝ → ℝ, Measurable χ → (∀ r, 0 ≤ χ r) → (∃ C : ℝ, ∀ r, χ r ≤ C) →
    (∫ η, χ (RF.incl u η) * gamma u η ∂ν) ≤ ∫ η, χ (RF.incl u η) ∂ν) ∧
  (∀ F : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) F → (∃ L : ℝ≥0, LipschitzWith L F) →
    (∫ η, (F (RF.incl u η) - (∫ ξ, F (RF.incl u ξ) ∂ν)) ^ 2 ∂ν) ≤
      (∫ η, |deriv F (RF.incl u η)| ^ 2 ∂ν) / 2) ∧
  ∀ s : ℝ, 0 ≤ s → s < Real.sqrt 8 → Integrable (fun η => Real.exp (s * |RF.incl u η|)) ν

def H3Static (L : ModeData) (u u₂ h : D) : Prop :=
  h = L.quadratic + (1 / 2 : ℝ) • u₂ ∧ SquarePin u u₂ ∧
  L.K = RF.energy h h ∧
  ∀ j : D, (∃ B : ℝ, ∀ᵐ η ∂ν, |RF.incl j η| ≤ B) →
    2 * RF.energy h j = -(∫ η, (rateDensity 1 u η - d) * RF.incl j η ∂ν)

def DeterminingTests : Prop :=
  ∀ g : Conf → ℝ, Integrable g ν →
    (∀ j : D, (∃ B : ℝ, ∀ᵐ η ∂ν, |RF.incl j η| ≤ B) →
      (∫ η, g η * RF.incl j η ∂ν) = 0) → g =ᵐ[ν] 0

def CoefficientPin (L : ModeData) (u h : D) : Prop :=
  Offset ∧ Poisson 1 u ∧ c = ‖RF.incl u‖^2 ∧ L.K = RF.energy h h

/-! ## DeterminingTests -/

open private statCylinders exists_statCylinder_approx measurableSet_statCylinder
  generateFrom_statCylinders isPiSystem_statCylinders univ_mem_statCylinders
  from Ginibre.Dyn.RelDense

/-- A finite-energy relative core function is the value of an element of the
actual relative form domain. -/
private theorem staticClock_core_value {f : Conf → ℝ} (hf : Ginibre.Dyn.RelDense.RelativeD0 f) :
    ∃ j : D, ⇑(RF.incl j) =ᵐ[ν] f := by
  obtain ⟨x, hx, he⟩ := Ginibre.Dyn.RelDense.value_mem_coreGraph hf
  let j := Ginibre.Dyn.RelativeForm.coreEmbed ⟨x, hx⟩
  have h : RF.incl j = hf.1.2.1.toLp f :=
    (congrArg Prod.fst (Ginibre.Dyn.RelativeForm.triple_coreEmbed ⟨x, hx⟩)).trans he
  exact ⟨j, h ▸ hf.1.2.1.coeFn_toLp⟩

/-- Bounded tests in the actual relative form domain determine all Palm
integrable densities, including densities outside the value Hilbert space. -/
theorem ginInf_determiningTests : DeterminingTests := by
  intro g hg htest
  obtain ⟨T, hT, hinj⟩ := Ginibre.Dyn.UnmarkedDense.exists_countable_smooth_tests
  have : Countable T := hT.to_subtype
  let f : T → Ginibre.Dyn.UnmarkedDense.Test := Subtype.val
  have hzero (E : Set Conf) (hE : E ∈ statCylinders f) :
      ν.withDensityᵥ g E = (0 : SignedMeasure Conf) E := by
    have hEm := measurableSet_statCylinder hE
    rw [withDensityᵥ_apply hg hEm, zero_apply, ← integral_indicator hEm]
    obtain ⟨F, hmem, hB, ht⟩ := exists_statCylinder_approx hE
    have hvanish (n : ℕ) : ∫ ξ, g ξ * F n ξ ∂ν = 0 := by
      obtain ⟨j, hj⟩ := staticClock_core_value (hmem n)
      have hbd : ∀ᵐ η ∂ν, |RF.incl j η| ≤ 1 :=
        hj.mono fun η he => he ▸ hB n η
      refine (integral_congr_ae (hj.mono fun η he => ?_)).symm.trans (htest j ⟨1, hbd⟩)
      exact congrArg (g η * ·) he
    have hlim : Tendsto (fun n => ∫ ξ, g ξ * F n ξ ∂ν) atTop
        (𝓝 (∫ ξ, E.indicator g ξ ∂ν)) := by
      apply tendsto_integral_of_dominated_convergence (fun ξ => ‖g ξ‖)
      · intro n
        exact hg.aestronglyMeasurable.mul (hmem n).1.2.1.aestronglyMeasurable
      · exact hg.norm
      · intro n
        exact .of_forall fun ξ => by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (hB n ξ)
      · refine .of_forall fun ξ => tendsto_const_nhds.congr' ?_
        filter_upwards [ht ξ] with n hn
        rw [hn]
        by_cases h : ξ ∈ E <;> simp [h]
    have hz : Tendsto (fun n => ∫ ξ, g ξ * F n ξ ∂ν) atTop (𝓝 0) := by
      simp_rw [hvanish]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hz
  have h := VectorMeasure.ext_of_generateFrom (statCylinders f) hzero
    (generateFrom_statCylinders f hinj) (isPiSystem_statCylinders f)
    (hzero univ (univ_mem_statCylinders f))
  exact hg.ae_eq_of_withDensityᵥ_eq (integrable_zero Conf ℝ ν) (h.trans withDensityᵥ_zero.symm)

/-! ## CoefficientPin -/

/-- The Offset clause holds for any weak Poisson solution in direction one. -/
theorem ginInf_offset_of_poisson {u : D} (hu : Poisson 1 u) : Offset :=
  offset_iff_finiteInverseRateMoment.2 (finiteInverseRateMoment_of_poisson hu)

/-- Under the permitted Palm target `P5Intrinsic`, the coefficient pin at a
Poisson solution reduces exactly to the quartic energy identity. -/
theorem ginInf_coefficientPin_iff_of_intrinsic (hP5 : P5Intrinsic) {L : ModeData} {u h : D}
    (hu : Poisson 1 u) : CoefficientPin L u h ↔ L.K = RF.energy h h :=
  ⟨fun hc => hc.2.2.2, fun hK =>
    ⟨ginInf_offset_of_poisson hu, hu, mode_c_eq_norm_sq_of_intrinsic hP5 hu, hK⟩⟩

/-- Under `P5Intrinsic` there is a unique centered Poisson corrector, and it
satisfies the first three clauses of `CoefficientPin` for every mode. -/
theorem ginInf_exists_coefficientPin_of_intrinsic (hP5 : P5Intrinsic) :
    ∃! u : D, Poisson 1 u ∧ Offset ∧ c = ‖RF.incl u‖ ^ 2 ∧
      ∀ (L : ModeData) (h : D), L.K = RF.energy h h → CoefficientPin L u h := by
  obtain ⟨u, hu, huniq⟩ := mode_poisson_of_intrinsic hP5 1
  refine ⟨u, ⟨hu, ginInf_offset_of_poisson hu, mode_c_eq_norm_sq_of_intrinsic hP5 hu,
    fun L h hK => (ginInf_coefficientPin_iff_of_intrinsic hP5 hu).2 hK⟩, ?_⟩
  exact fun v hv => huniq v hv.1

/-! ## The square slot and the open static targets -/

/-- The square slot is determined by its value: `RF.incl` is injective. -/
theorem squarePin_unique {u u₂ u₂' : D} (h : SquarePin u u₂) (h' : SquarePin u u₂') :
    u₂ = u₂' :=
  RF.injective (Lp.ext (h.1.mp (h'.1.mono fun _ h₂' h₂ => h₂.trans h₂'.symm)))

/-- OPEN. The closed relative chain rule for the square, the weighted
estimate, the variance inequality for `F(u)` and the exponential moments, at
the centered Poisson corrector, under the permitted Palm target. -/
def StaticH2Target : Prop :=
  P5Intrinsic → ∀ u : D, Poisson 1 u → ∃ u₂ : D, H2 u u₂

/-- OPEN. The static clock identity at the actual Ginibre branch: for every
mode satisfying `F2` (the physical normalized branch with Poisson corrector
`u`), the quartic coefficient is the energy of `h = v + u²/2` and the weak
clock identity holds against bounded tests. -/
def StaticH3Target : Prop :=
  P5Intrinsic → ∀ (L : ModeData) (u : D), F2 L u → ∃ u₂ h : D, H3Static L u u₂ h

/-- Assembly glue: the two open static targets give, at the same mode and
corrector, `H2`, `H3Static` and `CoefficientPin` with one shared square slot. -/
theorem ginInf_staticAudit_of_targets (hP5 : P5Intrinsic) (h2 : StaticH2Target)
    (h3 : StaticH3Target) {L : ModeData} {u : D} (hF2 : F2 L u) :
    ∃ u₂ h : D, H2 u u₂ ∧ H3Static L u u₂ h ∧ CoefficientPin L u h := by
  obtain ⟨u₂, hH2⟩ := h2 hP5 u hF2.1
  obtain ⟨u₂', h, hH3⟩ := h3 hP5 L u hF2
  have he : u₂' = u₂ := squarePin_unique hH3.2.1 hH2.1
  subst he
  exact ⟨u₂', h, hH2, hH3, (ginInf_coefficientPin_iff_of_intrinsic hP5 hF2.1).2 hH3.2.2.1⟩
















/-! ## The closed relative chain rule -/

section ChainRule

open Ginibre.ConfSpace.Campbell GinibreLimit.Simple

private theorem sc_graph_isClosed :
    IsClosed (Ginibre.Dyn.IBPCore.relativeSectorGraph : Set (H3 ν νs)) := by
  unfold Ginibre.Dyn.IBPCore.relativeSectorGraph relaxedGraph
  exact Submodule.isClosed_topologicalClosure _

/-- A graph-norm limit of the three slots of relative-domain elements is again
the triple of a relative-domain element. -/
theorem staticClock_graph_limit {w : ℕ → D} {a : Lp ℝ 2 ν} {b : Lp ℂ 2 ν} {c : Lp ℂ 2 νs}
    (ha : Tendsto (fun n => RF.incl (w n)) atTop (𝓝 a))
    (hb : Tendsto (fun n => common (w n)) atTop (𝓝 b))
    (hc : Tendsto (fun n => occ (w n)) atTop (𝓝 c)) :
    ∃ v : D, RF.incl v = a ∧ common v = b ∧ occ v = c := by
  have hz : ((a, b, c) : H3 ν νs) ∈ Ginibre.Dyn.IBPCore.relativeSectorGraph :=
    sc_graph_isClosed.mem_of_tendsto (ha.prodMk_nhds (hb.prodMk_nhds hc))
      (Eventually.of_forall fun n => Ginibre.Dyn.RelativeForm.triple_mem_graph (w n))
  have h := Ginibre.Dyn.RelativeForm.triple_ofGraph _ hz
  exact ⟨Ginibre.Dyn.RelativeForm.ofGraph _ hz, congrArg Prod.fst h,
    congrArg (fun z => z.2.1) h, congrArg (fun z => z.2.2) h⟩

private theorem sc_ae_lift_fst {P : Conf → Prop} (hP : MeasurableSet {ξ | P ξ})
    (h : ∀ᵐ ξ ∂ν, P ξ) : ∀ᵐ p ∂νs, P p.1 := by
  apply (Measure.ae_compProd_iff (measurable_fst hP)).2
  exact h.mono fun _ hx => Eventually.of_forall fun _ => hx

/-- Palm-null sets lift to null sets of the occurrence measure. -/
theorem staticClock_ae_fst {P : Conf → Prop} (h : ∀ᵐ ξ ∂ν, P ξ) : ∀ᵐ p ∂νs, P p.1 := by
  have ht := measurableSet_toMeasurable ν {ξ | ¬ P ξ}
  have h0 : ν (toMeasurable ν {ξ | ¬ P ξ}) = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.1 h
  have hc : ∀ᵐ ξ ∂ν, ξ ∈ (toMeasurable ν {ξ | ¬ P ξ})ᶜ :=
    measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [sc_ae_lift_fst ht.compl hc] with p hp
  by_contra hn
  exact hp (subset_toMeasurable _ _ hn)

private theorem sc_ae_atom : ∀ᵐ p ∂νs, 1 ≤ p.1.toMeasure {p.2} := by
  apply (Measure.ae_compProd_iff (measurable_swap measurableSet_atomSet)).2
  exact Eventually.of_forall fun ξ => by
    have hs : ∀ᵐ z ∂ξ.toMeasure, 0 < ξ.toMeasure {z} := ae_iff.2 (measure_compl_atoms ξ)
    filter_upwards [hs] with z hz
    obtain ⟨k, hk⟩ := ξ.count_nat {z} (measurableSet_singleton z) Bornology.isBounded_singleton
    change 1 ≤ ξ.toMeasure {z}
    rw [hk] at hz ⊢
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hz : 0 < k)

private theorem sc_ae_πD : ∀ᵐ p ∂νs, πD p = p.1 := by
  filter_upwards [sc_ae_atom, staticClock_ae_fst
    (GinibrePalm.PalmCorollary.ae_palmLaw_simpleNoOrigin.mono fun _ h => h.1)] with p h1 h2
  exact πD_of_atom h2 h1

private theorem sc_comp_memLp {α : Type*} [MeasurableSpace α] {μ' : Measure α} [IsFiniteMeasure μ']
    {f : α → ℝ} (hf : MemLp f 2 μ') {φ : ℝ → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) :
    MemLp (fun x => φ (f x)) 2 μ' := by
  refine ((hf.norm.const_smul (C : ℝ)).add (memLp_const ‖φ 0‖)).of_le
    (hφ.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have h₁ : ‖φ (f x) - φ 0‖ ≤ (C : ℝ) * ‖f x‖ := by
    simpa using hφ.norm_sub_le (f x) 0
  have h₂ := norm_add_le (φ (f x) - φ 0) (φ 0)
  rw [sub_add_cancel] at h₂
  change ‖φ (f x)‖ ≤ ‖(C : ℝ) * ‖f x‖ + ‖φ 0‖‖
  rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg C.coe_nonneg (norm_nonneg _)) (norm_nonneg _))]
  exact h₂.trans (add_le_add h₁ le_rfl)

private theorem sc_smul_memLp {α : Type*} [MeasurableSpace α] {μ' : Measure α}
    {a : α → ℝ} {g : α → ℂ} (ha : AEStronglyMeasurable a μ') (hg : MemLp g 2 μ')
    {C : ℝ} (hC : ∀ᵐ x ∂μ', ‖a x‖ ≤ C) : MemLp (fun x => a x • g x) 2 μ' := by
  apply hg.of_le_mul (c := C) (ha.smul hg.aestronglyMeasurable)
  filter_upwards [hC] with x hx
  change ‖a x • g x‖ ≤ C * ‖g x‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- The core chain rule on a finite-energy sector triple. -/
private theorem sc_core_chain (x : Ginibre.Dyn.RelClosable.rawRelativeSectorGraph) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {C : ℝ≥0} (hbd : ∀ s, ‖deriv φ s‖ ≤ C) :
    ∃ v : D, (⇑(RF.incl v)) =ᵐ[ν]
        (fun η => φ (RF.incl (Ginibre.Dyn.RelativeForm.coreEmbed x) η)) ∧
      (⇑(common v)) =ᵐ[ν] (fun η => deriv φ (RF.incl (Ginibre.Dyn.RelativeForm.coreEmbed x) η) •
        common (Ginibre.Dyn.RelativeForm.coreEmbed x) η) ∧
      (⇑(occ v)) =ᵐ[νs] (fun p => deriv φ (RF.incl (Ginibre.Dyn.RelativeForm.coreEmbed x) p.1) •
        occ (Ginibre.Dyn.RelativeForm.coreEmbed x) p) := by
  set w := Ginibre.Dyn.RelativeForm.coreEmbed x with hw
  have htw := Ginibre.Dyn.RelativeForm.triple_coreEmbed x
  have hx := x.property
  obtain ⟨t, ⟨g, hg, rfl⟩, h1, h2, h3⟩ := hx
  have e1 : (⇑(RF.incl w)) =ᵐ[ν] g := by
    have : RF.incl w = x.val.1 := congrArg Prod.fst htw
    rw [this]; exact h1
  have e2 : (⇑(common w)) =ᵐ[ν] kinD.D g := by
    have : common w = x.val.2.1 := congrArg (fun z => z.2.1) htw
    rw [this]; exact h2
  have e3 : (⇑(occ w)) =ᵐ[νs] kinD.grad g := by
    have : occ w = x.val.2.2 := congrArg (fun z => z.2.2) htw
    rw [this]; exact h3
  have hguard := Ginibre.Core.guard_kinD_Cdist (Csector_subset_Cdist hg)
  have hder : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hlip := lipschitzWith_of_nnnorm_deriv_le (C := C) (hφ.differentiable (by simp)) hbd
  let f : Conf → ℝ := fun η => φ (g η)
  have hf : f ∈ Csector := comp_mem_Csector hφ hg
  have hD (η : Conf) : kinD.D f η = deriv φ (g η) • kinD.D g η := by
    have h := gradient_comp_hasDerivAt (hguard.1 η)
      ((hφ.differentiable (by simp)) (g (kinD.shift 0 η))).hasDerivAt
    rw [kinD_shift_zero] at h
    exact h
  have hG (p : Conf × ℂ) : kinD.grad f p = deriv φ (g (πD p)) • kinD.grad g p :=
    gradient_comp_hasDerivAt (hguard.2 p)
      ((hφ.differentiable (by simp)) (g (kinD.move p 0))).hasDerivAt
  have hgL : MemLp g 2 ν := (Lp.memLp (RF.incl w)).ae_eq e1
  have hDL : MemLp (kinD.D g) 2 ν := (Lp.memLp (common w)).ae_eq e2
  have hGL : MemLp (kinD.grad g) 2 νs := (Lp.memLp (occ w)).ae_eq e3
  have hfL : MemLp f 2 ν := sc_comp_memLp hgL hlip
  have hDfL : MemLp (kinD.D f) 2 ν := by
    have hm : MemLp (fun η => deriv φ (g η) • kinD.D g η) 2 ν :=
      sc_smul_memLp (hder.comp_aestronglyMeasurable hgL.aestronglyMeasurable) hDL
        (Eventually.of_forall fun η => hbd _)
    exact hm.ae_eq (Eventually.of_forall fun η => (hD η).symm)
  have hGfL : MemLp (kinD.grad f) 2 νs := by
    have hm : MemLp (fun p => deriv φ (g (πD p)) • kinD.grad g p) 2 νs :=
      sc_smul_memLp ((hder.measurable.comp (hg.1.comp measurable_πD)).aestronglyMeasurable) hGL
        (Eventually.of_forall fun p => hbd _)
    exact hm.ae_eq (Eventually.of_forall fun p => (hG p).symm)
  let y : H3 ν νs := (hfL.toLp f, hDfL.toLp _, hGfL.toLp _)
  have hy : y ∈ Ginibre.Dyn.RelClosable.rawRelativeSectorGraph :=
    ⟨kinD.trialOf f, ⟨f, hf, rfl⟩, hfL.coeFn_toLp, hDfL.coeFn_toLp, hGfL.coeFn_toLp⟩
  have hty := Ginibre.Dyn.RelativeForm.triple_coreEmbed ⟨y, hy⟩
  refine ⟨Ginibre.Dyn.RelativeForm.coreEmbed ⟨y, hy⟩, ?_, ?_, ?_⟩
  · rw [show RF.incl (Ginibre.Dyn.RelativeForm.coreEmbed ⟨y, hy⟩) = y.1 from
      congrArg Prod.fst hty]
    filter_upwards [hfL.coeFn_toLp, e1] with η h h'
    rw [h, h']
  · rw [show common (Ginibre.Dyn.RelativeForm.coreEmbed ⟨y, hy⟩) = y.2.1 from
      congrArg (fun z => z.2.1) hty]
    filter_upwards [hDfL.coeFn_toLp, e1, e2] with η h h' h''
    rw [h, hD, h', h'']
  · rw [show occ (Ginibre.Dyn.RelativeForm.coreEmbed ⟨y, hy⟩) = y.2.2 from
      congrArg (fun z => z.2.2) hty]
    filter_upwards [hGfL.coeFn_toLp, staticClock_ae_fst e1, e3, sc_ae_πD] with p h h' h'' hπ
    rw [h, hG, hπ, h', h'']

private theorem sc_lp_dist_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ' : Measure α} {a b c d : Lp E 2 μ'} {C : ℝ}
    (h : ∀ᵐ x ∂μ', ‖a x - b x‖ ≤ C * ‖c x - d x‖) :
    dist a b ≤ C * dist c d := by
  rw [dist_eq_norm_sub, dist_eq_norm_sub]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h, Lp.coeFn_sub a b, Lp.coeFn_sub c d] with x hx hab hcd
  rwa [hab, hcd]

private theorem sc_weighted_limit {α : Type*} [MeasurableSpace α] {m : Measure α}
    {G : ℕ → Lp ℂ 2 m} {Glim : Lp ℂ 2 m} (hG : Tendsto G atTop (𝓝 Glim))
    {a : ℕ → α → ℝ} {aL : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ham : ∀ n, AEStronglyMeasurable (a n) m) (haLm : AEStronglyMeasurable aL m)
    (hbd : ∀ n x, ‖a n x‖ ≤ C) (hbdL : ∀ x, ‖aL x‖ ≤ C)
    (hlim : ∀ᵐ x ∂m, Tendsto (fun n => a n x) atTop (𝓝 (aL x)))
    {H : ℕ → Lp ℂ 2 m} (hH : ∀ n, (⇑(H n)) =ᵐ[m] fun x => a n x • G n x) :
    Tendsto H atTop (𝓝 ((sc_smul_memLp haLm (Lp.memLp Glim) (Eventually.of_forall hbdL)).toLp
      (fun x => aL x • Glim x))) := by
  have hm (n : ℕ) := sc_smul_memLp (ham n) (Lp.memLp Glim) (Eventually.of_forall (hbd n))
  have hmL := sc_smul_memLp haLm (Lp.memLp Glim) (Eventually.of_forall hbdL)
  let z (n : ℕ) := (hm n).toLp (fun x => a n x • Glim x)
  have hz : Tendsto z atTop (𝓝 (hmL.toLp _)) := by
    refine tendsto_toLp_of_dominated hm hmL ((Lp.memLp Glim).const_smul (2 * C)) ?_ ?_
    · intro n
      exact Eventually.of_forall fun x => by
        change ‖a n x • Glim x - aL x • Glim x‖ ≤ ‖(2 * C) • Glim x‖
        rw [← sub_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ 2 * C)]
        have h1 := norm_sub_le (a n x) (aL x)
        exact mul_le_mul_of_nonneg_right (h1.trans (by linarith [hbd n x, hbdL x])) (norm_nonneg _)
    · exact hlim.mono fun x hx => hx.smul_const _
  have hsmall : Tendsto (fun n => dist (H n) (z n)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n => C * dist (G n) Glim) (fun _ => dist_nonneg)
      (fun n => ?_) ?_
    · apply sc_lp_dist_le
      filter_upwards [hH n, (hm n).coeFn_toLp] with x h1 h2
      rw [h1, h2, ← smul_sub, norm_smul]
      exact mul_le_mul_of_nonneg_right (hbd n x) (norm_nonneg _)
    · simpa using (tendsto_iff_dist_tendsto_zero.1 hG).const_mul C
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (z n) _) ?_
  simpa using hsmall.add (tendsto_iff_dist_tendsto_zero.1 hz)

/-- **Closed relative chain rule.** A smooth function with bounded derivative
of an element of the actual relative form domain is again in that domain, with
both graph derivatives given by the chain rule. -/
theorem staticClock_chain_rule (u : D) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {C : ℝ≥0}
    (hbd : ∀ s, ‖deriv φ s‖ ≤ C) :
    ∃ v : D, (⇑(RF.incl v)) =ᵐ[ν] (fun η => φ (RF.incl u η)) ∧
      (⇑(common v)) =ᵐ[ν] (fun η => deriv φ (RF.incl u η) • common u η) ∧
      (⇑(occ v)) =ᵐ[νs] (fun p => deriv φ (RF.incl u p.1) • occ u p) := by
  have hder : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hlip := lipschitzWith_of_nnnorm_deriv_le (C := C) (hφ.differentiable (by simp)) hbd
  obtain ⟨s, hs, hlim⟩ :=
    mem_closure_iff_seq_limit.1 (Ginibre.Dyn.RelativeForm.denseRange_coreEmbed u)
  choose x hx using hs
  have hvl : Tendsto (fun n => RF.incl (s n)) atTop (𝓝 (RF.incl u)) :=
    (RF.incl.continuous.tendsto u).comp hlim
  have hcl : Tendsto (fun n => common (s n)) atTop (𝓝 (common u)) :=
    (common.continuous.tendsto u).comp hlim
  have hol : Tendsto (fun n => occ (s n)) atTop (𝓝 (occ u)) :=
    (occ.continuous.tendsto u).comp hlim
  obtain ⟨k, hk, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hvl).exists_seq_tendsto_ae
  choose v hv1 hv2 hv3 using fun n => sc_core_chain (x (k n)) hφ hbd
  simp only [hx] at hv1 hv2 hv3
  have hC0 : (0 : ℝ) ≤ C := C.coe_nonneg
  have hmeas (f : Lp ℝ 2 ν) : Measurable (fun η => deriv φ (f η)) :=
    hder.measurable.comp (Lp.stronglyMeasurable f).measurable
  -- value slot
  let w := (sc_comp_memLp (Lp.memLp (RF.incl u)) hlip).toLp (fun η => φ (RF.incl u η))
  have hw : Tendsto (fun n => RF.incl (v n)) atTop (𝓝 w) := by
    apply tendsto_iff_dist_tendsto_zero.2
    refine squeeze_zero (g := fun n => (C : ℝ) * dist (RF.incl (s (k n))) (RF.incl u))
      (fun _ => dist_nonneg) (fun n => ?_) ?_
    · apply sc_lp_dist_le
      filter_upwards [hv1 n, (sc_comp_memLp (Lp.memLp (RF.incl u)) hlip).coeFn_toLp]
        with η h1 h2
      rw [h1, h2]
      exact hlip.norm_sub_le _ _
    · simpa using (tendsto_iff_dist_tendsto_zero.1 (hvl.comp hk.tendsto_atTop)).const_mul (C : ℝ)
  -- common slot
  have hc := sc_weighted_limit (hcl.comp hk.tendsto_atTop) hC0
    (a := fun n η => deriv φ (RF.incl (s (k n)) η)) (aL := fun η => deriv φ (RF.incl u η))
    (fun n => (hmeas _).aestronglyMeasurable) (hmeas _).aestronglyMeasurable
    (fun n η => hbd _) (fun η => hbd _)
    (hae.mono fun η hη => (hder.tendsto _).comp hη) (H := fun n => common (v n)) hv2
  -- occurrence slot
  have ho := sc_weighted_limit (hol.comp hk.tendsto_atTop) hC0
    (a := fun n p => deriv φ (RF.incl (s (k n)) p.1)) (aL := fun p => deriv φ (RF.incl u p.1))
    (fun n => ((hmeas _).comp measurable_fst).aestronglyMeasurable)
    ((hmeas _).comp measurable_fst).aestronglyMeasurable
    (fun n p => hbd _) (fun p => hbd _)
    ((staticClock_ae_fst hae).mono fun p hp => (hder.tendsto _).comp hp)
    (H := fun n => occ (v n)) hv3
  obtain ⟨v', h1, h2, h3⟩ := staticClock_graph_limit hw hc ho
  refine ⟨v', ?_, ?_, ?_⟩
  · rw [h1]; exact MemLp.coeFn_toLp _
  · rw [h2]; exact MemLp.coeFn_toLp _
  · rw [h3]; exact MemLp.coeFn_toLp _

end ChainRule

/-! ## Occurrence disintegration and the weighted estimate -/

section Weighted

open Ginibre.ConfSpace.Campbell

private theorem sc_measurable_occ_sq (u : D) :
    Measurable fun p : Conf × ℂ => ENNReal.ofReal (‖occ u p‖ ^ 2) :=
  ((Lp.stronglyMeasurable (occ u)).measurable.norm.pow_const 2).ennreal_ofReal

/-- Weighted occurrence energies disintegrate over the Palm law. -/
theorem staticClock_occ_lintegral (u : D) {W : Conf → ℝ≥0∞} (hW : Measurable W) :
    (∫⁻ p, W p.1 * ENNReal.ofReal (‖occ u p‖ ^ 2) ∂νs) = ∫⁻ η, W η * occEnergy u η ∂ν := by
  have ho := sc_measurable_occ_sq u
  change (∫⁻ p, W p.1 * ENNReal.ofReal (‖occ u p‖ ^ 2) ∂(GinibrePalm.palmLaw.compProd confKernel)) = _
  have hm : Measurable fun p : Conf × ℂ => W p.1 * ENNReal.ofReal (‖occ u p‖ ^ 2) :=
    (hW.comp measurable_fst).mul ho
  rw [Measure.lintegral_compProd hm]
  refine lintegral_congr fun η => ?_
  change ∫⁻ b, W η * ENNReal.ofReal (‖occ u (η, b)‖ ^ 2) ∂(confKernel η) = _
  rw [lintegral_const_mul (W η) (f := fun b => ENNReal.ofReal (‖occ u (η, b)‖ ^ 2))
    (ho.comp measurable_prodMk_left)]
  rfl

theorem staticClock_measurable_occEnergy (u : D) : Measurable (occEnergy u) :=
  (sc_measurable_occ_sq u).lintegral_kernel_prod_right' (κ := confKernel)

/-- The extended carré-du-champ density of an element of the relative domain. -/
def staticClockWeight (u : D) (η : Conf) : ℝ≥0∞ :=
  ENNReal.ofReal (‖common u η‖ ^ 2) + occEnergy u η

theorem staticClock_measurable_weight (u : D) : Measurable (staticClockWeight u) :=
  ((Lp.stronglyMeasurable (common u)).measurable.norm.pow_const 2).ennreal_ofReal.add
    (staticClock_measurable_occEnergy u)

private theorem sc_sq_integrable {α : Type*} [MeasurableSpace α] {m : Measure α}
    (f : Lp ℂ 2 m) : Integrable (fun x => ‖f x‖ ^ 2) m :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)

theorem staticClock_lintegral_weight_lt_top (u : D) :
    (∫⁻ η, staticClockWeight u η ∂ν) < ⊤ := by
  unfold staticClockWeight
  rw [lintegral_add_left ((Lp.stronglyMeasurable (common u)).measurable.norm.pow_const 2).ennreal_ofReal]
  have h := staticClock_occ_lintegral u (W := fun _ => 1) measurable_const
  simp only [one_mul] at h
  rw [← h]
  exact ENNReal.add_lt_top.2 ⟨(sc_sq_integrable (common u)).lintegral_lt_top,
    (sc_sq_integrable (occ u)).lintegral_lt_top⟩

private theorem sc_bdd_mul_integrable {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f g : α → ℝ} (hg : Integrable g m) (hf : AEStronglyMeasurable f m) {B : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ B) : Integrable (fun x => f x * g x) m := by
  refine (hg.norm.const_mul B).mono' (hf.mul hg.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

private theorem sc_weighted_smooth {u : D} (hu : Poisson 1 u) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h0 : ∀ r, 0 ≤ χ r) {B : ℝ≥0} (hB : ∀ r, χ r ≤ B) :
    (∫⁻ η, ENNReal.ofReal (χ (RF.incl u η)) * staticClockWeight u η ∂ν) ≤
      ∫⁻ η, ENNReal.ofReal (χ (RF.incl u η)) ∂ν := by
  let G : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..r, χ t
  have hGd (r : ℝ) : HasDerivAt G (χ r) r :=
    intervalIntegral.integral_hasDerivAt_right (hχ.continuous.intervalIntegrable _ _)
      (hχ.continuous.stronglyMeasurableAtFilter _ _) hχ.continuous.continuousAt
  have hderiv : deriv G = χ := funext fun r => (hGd r).deriv
  have hG : ContDiff ℝ ∞ G :=
    contDiff_infty_iff_deriv.2 ⟨fun r => (hGd r).differentiableAt, hderiv ▸ hχ⟩
  have hbd : ∀ s, ‖deriv G s‖ ≤ B := fun s => by
    rw [hderiv, Real.norm_of_nonneg (h0 s)]; exact hB s
  obtain ⟨v, -, hv2, hv3⟩ := staticClock_chain_rule u hG hbd
  simp only [hderiv] at hv2 hv3
  set uf := ⇑(RF.incl u) with huf
  have hum : Measurable uf := (Lp.stronglyMeasurable _).measurable
  have hχm : AEStronglyMeasurable (fun η => χ (uf η)) ν :=
    (hχ.continuous.measurable.comp hum).aestronglyMeasurable
  have hχs : AEStronglyMeasurable (fun p : Conf × ℂ => χ (uf p.1)) νs :=
    (hχ.continuous.measurable.comp (hum.comp measurable_fst)).aestronglyMeasurable
  have hχb : ∀ r, ‖χ r‖ ≤ B := fun r => by rw [Real.norm_of_nonneg (h0 r)]; exact hB r
  -- the four integrals
  set A := ∫ η, χ (uf η) * ‖common u η‖ ^ 2 ∂ν with hA
  set O := ∫ p, χ (uf p.1) * ‖occ u p‖ ^ 2 ∂νs with hO
  set M := ∫ η, χ (uf η) ∂ν with hM
  have hAi : Integrable (fun η => χ (uf η) * ‖common u η‖ ^ 2) ν :=
    sc_bdd_mul_integrable (sc_sq_integrable _) hχm (fun η => hχb _)
  have hOi : Integrable (fun p : Conf × ℂ => χ (uf p.1) * ‖occ u p‖ ^ 2) νs :=
    sc_bdd_mul_integrable (sc_sq_integrable _) hχs (fun p => hχb _)
  have hcu : MemLp (fun η => common u η) 2 ν := Lp.memLp _
  have hIi : Integrable (fun η => χ (uf η) * inner ℝ (1 : ℂ) (common u η)) ν :=
    sc_bdd_mul_integrable ((hcu.integrable (by norm_num)).const_inner (1 : ℂ)) hχm (fun η => hχb _)
  have hMi : Integrable (fun η => χ (uf η)) ν :=
    (integrable_const (B : ℝ)).mono' hχm (Eventually.of_forall fun η => hχb _)
  have hA0 : 0 ≤ A := integral_nonneg fun η => mul_nonneg (h0 _) (sq_nonneg _)
  have hO0 : 0 ≤ O := integral_nonneg fun p => mul_nonneg (h0 _) (sq_nonneg _)
  -- the Poisson identity tested with `G(u)`
  have hcc : inner ℝ (common u) (common v) = A := by
    rw [L2.inner_def]
    refine integral_congr_ae (hv2.mono fun η h => ?_)
    simp only [h, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hoo : inner ℝ (occ u) (occ v) = O := by
    rw [L2.inner_def]
    refine integral_congr_ae (hv3.mono fun p h => ?_)
    simp only [h, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hIc : inner ℝ (Lp.const 2 ν (1 : ℂ)) (common v) =
      ∫ η, χ (uf η) * inner ℝ (1 : ℂ) (common u η) ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ((hv2.and (Lp.coeFn_const (p := 2) (μ := ν) (1 : ℂ))).mono
      fun η h => ?_)
    simp only [h.1, h.2, Function.const_apply, real_inner_smul_right]
  have hpin := Ginibre.Dyn.RelativeForm.relativePin.2 u v
  have hpois := hu.2 v
  have hforce := Ginibre.Dyn.RelativeForm.force_pairing 1 v
  have hId : A + O = ∫ η, χ (uf η) * inner ℝ (1 : ℂ) (common u η) ∂ν := by
    rw [← hIc, ← hcc, ← hoo]
    have e1 : RF.energy u v = Ginibre.Dyn.RelativeForm.relativeForm.energy u v := rfl
    have e2 : inner ℝ (force 1) (RF.incl v) =
      inner ℝ (Ginibre.Dyn.RelativeForm.forceLp 1)
        (Ginibre.Dyn.RelativeForm.relativeForm.incl v) := rfl
    rw [e1, e2, hforce] at hpois
    change 2 * Ginibre.Dyn.RelativeForm.relativeForm.energy u v = _ at hpin
    rw [hpois] at hpin
    linarith
  have hIle : (∫ η, χ (uf η) * inner ℝ (1 : ℂ) (common u η) ∂ν) ≤ A / 2 + M / 2 := by
    have hR : Integrable (fun η => (χ (uf η) * ‖common u η‖ ^ 2) / 2 + χ (uf η) / 2) ν :=
      (hAi.div_const 2).add (hMi.div_const 2)
    calc _ ≤ ∫ η, ((χ (uf η) * ‖common u η‖ ^ 2) / 2 + χ (uf η) / 2) ∂ν := by
          refine integral_mono hIi hR fun η => ?_
          have h1 := real_inner_le_norm (1 : ℂ) (common u η)
          rw [norm_one, one_mul] at h1
          have h2 : ‖common u η‖ ≤ (‖common u η‖ ^ 2 + 1) / 2 := by
            nlinarith [sq_nonneg (‖common u η‖ - 1)]
          have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (h0 (uf η))
          change χ (uf η) * inner ℝ (1 : ℂ) (common u η) ≤ _
          linarith
      _ = A / 2 + M / 2 := by
          rw [integral_add (hAi.div_const 2) (hMi.div_const 2), integral_div, integral_div]
  have hAOM : A + O ≤ M := by linarith
  -- back to lintegrals
  unfold staticClockWeight
  simp_rw [mul_add]
  have hm2 : Measurable fun η =>
      ENNReal.ofReal (χ (uf η)) * ENNReal.ofReal (‖common u η‖ ^ 2) :=
    (hχ.continuous.measurable.comp hum).ennreal_ofReal.mul
      ((Lp.stronglyMeasurable (common u)).measurable.norm.pow_const 2).ennreal_ofReal
  rw [lintegral_add_left hm2]
  rw [← staticClock_occ_lintegral u (W := fun η => ENNReal.ofReal (χ (uf η)))
    (hχ.continuous.measurable.comp hum).ennreal_ofReal]
  have e3 : (∫⁻ η, ENNReal.ofReal (χ (uf η)) * ENNReal.ofReal (‖common u η‖ ^ 2) ∂ν) =
      ENNReal.ofReal A := by
    rw [hA, ofReal_integral_eq_lintegral_ofReal hAi
      (Eventually.of_forall fun η => mul_nonneg (h0 _) (sq_nonneg _))]
    exact lintegral_congr fun η => (ENNReal.ofReal_mul (h0 _)).symm
  have e4 : (∫⁻ p, ENNReal.ofReal (χ (uf p.1)) * ENNReal.ofReal (‖occ u p‖ ^ 2) ∂νs) =
      ENNReal.ofReal O := by
    rw [hO, ofReal_integral_eq_lintegral_ofReal hOi
      (Eventually.of_forall fun p => mul_nonneg (h0 _) (sq_nonneg _))]
    exact lintegral_congr fun p => (ENNReal.ofReal_mul (h0 _)).symm
  have e5 : (∫⁻ η, ENNReal.ofReal (χ (uf η)) ∂ν) = ENNReal.ofReal M := by
    rw [hM, ofReal_integral_eq_lintegral_ofReal hMi (Eventually.of_forall fun η => h0 _)]
  rw [e3, e4, e5, ← ENNReal.ofReal_add hA0 hO0]
  exact ENNReal.ofReal_le_ofReal hAOM

private theorem sc_smooth_open_approx {U : Set ℝ} (hU : IsOpen U) :
    ∃ χ : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (χ n)) ∧ (∀ n r, 0 ≤ χ n r) ∧ (∀ n r, χ n r ≤ 1) ∧
      ∀ r, Tendsto (fun n => χ n r) atTop (𝓝 (U.indicator 1 r)) := by
  obtain ⟨g, hgs, hgc, hgr⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  refine ⟨fun n r => Real.smoothTransition ((n : ℝ) * g r), fun n => ?_,
    fun n r => Real.smoothTransition.nonneg _, fun n r => Real.smoothTransition.le_one _,
    fun r => ?_⟩
  · exact Real.smoothTransition.contDiff.comp (contDiff_const.mul hgc)
  · by_cases hr : r ∈ U
    · have hg0 : 0 < g r := by
        have h1 : g r ≠ 0 := by rw [← Function.mem_support, hgs]; exact hr
        have h2 : 0 ≤ g r := (hgr ⟨r, rfl⟩).1
        exact lt_of_le_of_ne h2 (Ne.symm h1)
      obtain ⟨N, hN⟩ := exists_nat_ge (1 / g r)
      rw [Set.indicator_of_mem hr, Pi.one_apply]
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn =>
        Real.smoothTransition.one_of_one_le ?_
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      calc (1 : ℝ) = (1 / g r) * g r := by field_simp
        _ ≤ n * g r := mul_le_mul_of_nonneg_right (hN.trans this) hg0.le
    · have hg : g r = 0 := by rw [← Function.notMem_support, hgs]; exact hr
      rw [Set.indicator_of_notMem hr]
      simp only [hg, mul_zero, Real.smoothTransition.zero_of_nonpos le_rfl]
      exact tendsto_const_nhds

/-- **Weighted estimate** at a Poisson corrector, for every Borel weight:
`ν[f(u) Γ(u)] ≤ ν[f(u)]`, with the extended carré-du-champ density. -/
theorem staticClock_weighted_lintegral {u : D} (hu : Poisson 1 u) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ η, f (RF.incl u η) * staticClockWeight u η ∂ν) ≤ ∫⁻ η, f (RF.incl u η) ∂ν := by
  set uf := ⇑(RF.incl u) with huf
  have hum : Measurable uf := (Lp.stronglyMeasurable _).measurable
  have hρ := staticClock_measurable_weight u
  have hρf := (staticClock_lintegral_weight_lt_top u).ne
  let μ1 : Measure ℝ := (ν.withDensity (staticClockWeight u)).map uf
  let μ2 : Measure ℝ := ν.map uf
  have hint1 (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
      ∫⁻ x, g x ∂μ1 = ∫⁻ η, g (uf η) * staticClockWeight u η ∂ν := by
    rw [lintegral_map hg hum,
      lintegral_withDensity_eq_lintegral_mul _ hρ (g := fun η => g (uf η)) (hg.comp hum)]
    exact lintegral_congr fun η => mul_comm _ _
  have hint2 (g : ℝ → ℝ≥0∞) (hg : Measurable g) : ∫⁻ x, g x ∂μ2 = ∫⁻ η, g (uf η) ∂ν :=
    lintegral_map hg hum
  have hopen : ∀ U : Set ℝ, IsOpen U → μ1 U ≤ μ2 U := by
    intro U hU
    obtain ⟨χ, hχs, hχ0, hχ1, hχl⟩ := sc_smooth_open_approx hU
    have hmχ (n : ℕ) : Measurable fun η => ENNReal.ofReal (χ n (uf η)) :=
      ((hχs n).continuous.measurable.comp hum).ennreal_ofReal
    have hlimU (η : Conf) : Tendsto (fun n => ENNReal.ofReal (χ n (uf η))) atTop
        (𝓝 (U.indicator 1 (uf η))) := by
      have := (ENNReal.continuous_ofReal.tendsto _).comp (hχl (uf η))
      have e : ENNReal.ofReal (U.indicator (1 : ℝ → ℝ) (uf η)) = U.indicator 1 (uf η) := by
        by_cases h : uf η ∈ U <;> simp [h]
      rw [← e]
      exact this
    have hmI : Measurable (U.indicator (1 : ℝ → ℝ≥0∞)) :=
      measurable_one.indicator hU.measurableSet
    rw [← lintegral_indicator_one hU.measurableSet, ← lintegral_indicator_one hU.measurableSet,
      hint1 _ hmI, hint2 _ hmI]
    have t1 : Tendsto (fun n => ∫⁻ η, ENNReal.ofReal (χ n (uf η)) * staticClockWeight u η ∂ν)
        atTop (𝓝 (∫⁻ η, U.indicator 1 (uf η) * staticClockWeight u η ∂ν)) := by
      refine tendsto_lintegral_of_dominated_convergence (staticClockWeight u)
        (fun n => (hmχ n).mul hρ) (fun n => Eventually.of_forall fun η => ?_) hρf ?_
      · calc ENNReal.ofReal (χ n (uf η)) * staticClockWeight u η
              ≤ 1 * staticClockWeight u η := by
              gcongr; exact ENNReal.ofReal_le_one.2 (hχ1 n _)
          _ = _ := one_mul _
      · filter_upwards [ae_lt_top hρ hρf] with η hη
        exact ENNReal.Tendsto.mul_const (hlimU η) (Or.inr hη.ne)
    have t2 : Tendsto (fun n => ∫⁻ η, ENNReal.ofReal (χ n (uf η)) ∂ν) atTop
        (𝓝 (∫⁻ η, U.indicator 1 (uf η) ∂ν)) :=
      tendsto_lintegral_of_dominated_convergence (fun _ => 1) hmχ
        (fun n => Eventually.of_forall fun η => ENNReal.ofReal_le_one.2 (hχ1 n _))
        (by simp) (Eventually.of_forall hlimU)
    exact le_of_tendsto_of_tendsto' t1 t2 fun n =>
      sc_weighted_smooth hu (hχs n) (hχ0 n) (B := 1) (by simpa using hχ1 n)
  have hle : μ1 ≤ μ2 := by
    refine Measure.le_iff.2 fun A hA => le_of_forall_gt fun r hr => ?_
    obtain ⟨U, hAU, hU, hUr⟩ := Set.exists_isOpen_lt_of_lt A r hr
    exact ((measure_mono hAU).trans (hopen U hU)).trans_lt hUr
  rw [← hint1 f hf, ← hint2 f hf]
  exact lintegral_mono' hle le_rfl

theorem staticClock_measurable_gamma (u : D) : Measurable (gamma u) :=
  ((Lp.stronglyMeasurable (common u)).measurable.norm.pow_const 2).add
    (staticClock_measurable_occEnergy u).ennreal_toReal

/-- The weighted clause of `H2`. -/
theorem staticClock_weighted_estimate {u : D} (hu : Poisson 1 u) (χ : ℝ → ℝ)
    (hχ : Measurable χ) (h0 : ∀ r, 0 ≤ χ r) (hB : ∃ C : ℝ, ∀ r, χ r ≤ C) :
    (∫ η, χ (RF.incl u η) * gamma u η ∂ν) ≤ ∫ η, χ (RF.incl u η) ∂ν := by
  obtain ⟨C, hC⟩ := hB
  set uf := ⇑(RF.incl u) with huf
  have hum : Measurable uf := (Lp.stronglyMeasurable _).measurable
  have hγ0 : ∀ η, 0 ≤ gamma u η := fun η => add_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hfin : (∫⁻ η, ENNReal.ofReal (χ (uf η)) ∂ν) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal C ∂ν) (by simp)
      (lintegral_mono fun η => ENNReal.ofReal_le_ofReal (hC _))
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun η => mul_nonneg (h0 _) (hγ0 η))
      ((hχ.comp hum).mul (staticClock_measurable_gamma u)).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun η => h0 _)
      (hχ.comp hum).aestronglyMeasurable]
  refine ENNReal.toReal_mono hfin ((lintegral_mono fun η => ?_).trans
    (staticClock_weighted_lintegral hu (f := fun r => ENNReal.ofReal (χ r)) hχ.ennreal_ofReal))
  rw [ENNReal.ofReal_mul (h0 _)]
  gcongr
  unfold gamma staticClockWeight
  exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ENNReal.ofReal_toReal_le)

/-- The variance clause of `H2`, from the permitted Palm inequality. -/
theorem staticClock_variance (hP5 : P5Intrinsic) {u : D} (hu : Poisson 1 u) (F : ℝ → ℝ)
    (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) (hL : ∃ L : ℝ≥0, LipschitzWith L F) :
    (∫ η, (F (RF.incl u η) - (∫ ξ, F (RF.incl u ξ) ∂ν)) ^ 2 ∂ν) ≤
      (∫ η, |deriv F (RF.incl u η)| ^ 2 ∂ν) / 2 := by
  obtain ⟨L, hL⟩ := hL
  have hbd : ∀ s, ‖deriv F s‖ ≤ L := fun s => norm_deriv_le_of_lipschitz hL
  obtain ⟨v, hv1, -, hv3⟩ := staticClock_chain_rule u hF hbd
  set uf := ⇑(RF.incl u) with huf
  have hum : Measurable uf := (Lp.stronglyMeasurable _).measurable
  set m := ∫ ξ, F (uf ξ) ∂ν with hm
  have hmean : (∫ η, RF.incl v η ∂ν) = m := integral_congr_ae hv1
  have hP := hP5 v
  have hl : ‖RF.incl v - Lp.const 2 ν m‖ ^ 2 = ∫ η, (F (uf η) - m) ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (((hv1.and (Lp.coeFn_sub (RF.incl v) (Lp.const 2 ν m))).and
      (Lp.coeFn_const (p := 2) (μ := ν) m)).mono fun η h => ?_)
    simp only [h.1.2, Pi.sub_apply, h.2, h.1.1, Function.const_apply,
      real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have ho : ‖occ v‖ ^ 2 = ∫ p, (deriv F (uf p.1)) ^ 2 * ‖occ u p‖ ^ 2 ∂νs := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hv3.mono fun p h => ?_)
    simp only [h, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hderm : Measurable (deriv F) := (hF.continuous_deriv (by simp)).measurable
  have hdm : Measurable fun r => ENNReal.ofReal (deriv F r ^ 2) :=
    (hderm.pow_const 2).ennreal_ofReal
  have hfin : (∫⁻ η, ENNReal.ofReal (|deriv F (uf η)| ^ 2) ∂ν) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal ((L : ℝ) ^ 2) ∂ν) (by simp)
      (lintegral_mono fun η => ENNReal.ofReal_le_ofReal ?_)
    have := hbd (uf η)
    rw [Real.norm_eq_abs] at this
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hoc : (∫ p, (deriv F (uf p.1)) ^ 2 * ‖occ u p‖ ^ 2 ∂νs) ≤
      ∫ η, |deriv F (uf η)| ^ 2 ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae
        (f := fun p : Conf × ℂ => deriv F (uf p.1) ^ 2 * ‖occ u p‖ ^ 2)
        (Eventually.of_forall fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (((hderm.comp (hum.comp measurable_fst)).pow_const 2).mul
          ((Lp.stronglyMeasurable (occ u)).measurable.norm.pow_const 2)).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (f := fun η => |deriv F (uf η)| ^ 2)
        (Eventually.of_forall fun η => sq_nonneg _)
        ((hderm.comp hum).abs.pow_const 2).aestronglyMeasurable]
    refine ENNReal.toReal_mono hfin ?_
    calc (∫⁻ p, ENNReal.ofReal (deriv F (uf p.1) ^ 2 * ‖occ u p‖ ^ 2) ∂νs)
        = ∫⁻ p, ENNReal.ofReal (deriv F (uf p.1) ^ 2) *
            ENNReal.ofReal (‖occ u p‖ ^ 2) ∂νs :=
          lintegral_congr fun p => ENNReal.ofReal_mul (sq_nonneg _)
      _ = ∫⁻ η, ENNReal.ofReal (deriv F (uf η) ^ 2) * occEnergy u η ∂ν :=
          staticClock_occ_lintegral u (W := fun η => ENNReal.ofReal (deriv F (uf η) ^ 2))
            (hdm.comp hum)
      _ ≤ ∫⁻ η, ENNReal.ofReal (deriv F (uf η) ^ 2) * staticClockWeight u η ∂ν :=
          lintegral_mono fun η => by gcongr; exact le_add_self
      _ ≤ ∫⁻ η, ENNReal.ofReal (deriv F (uf η) ^ 2) ∂ν := staticClock_weighted_lintegral hu hdm
      _ = ∫⁻ η, ENNReal.ofReal (|deriv F (uf η)| ^ 2) ∂ν := by simp_rw [sq_abs]
  change ‖RF.incl v - Lp.const 2 ν (∫ η, RF.incl v η ∂ν)‖ ^ 2 ≤ 1 / 2 * ‖occ v‖ ^ 2 at hP
  rw [hmean, hl, ho] at hP
  linarith

end Weighted

/-! ## Exponential moments -/

section Exponential

private theorem sc_herbst {Λ : ℝ → ℝ} (hpos : ∀ s, 0 < Λ s)
    (hstep : ∀ s, Λ s - Λ (s / 2) ^ 2 ≤ s ^ 2 / 8 * Λ s) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ^ 2 < 8)
    {E M : ℝ} (hsmall : ∀ ε, 0 ≤ ε → ε * M ≤ 1 → Λ ε ≤ 1 + ε * E + ε ^ 2 * M ^ 2) :
    Λ t ≤ (1 - t ^ 2 / 8)⁻¹ * Real.exp (t ^ 2 / 4) * Real.exp (t * E) := by
  have hc : 0 < 1 - t ^ 2 / 8 := by linarith
  let a : ℕ → ℝ := fun n => Λ (t / 2 ^ n)
  -- the iterated bound
  have key : ∀ n : ℕ, Λ t ≤ a (n + 1) ^ (2 ^ (n + 1)) *
      ((1 - t ^ 2 / 8)⁻¹ * Real.exp (t ^ 2 / 4 * (1 - 1 / 2 ^ n))) := by
    intro n
    induction n with
    | zero =>
      have h := hstep t
      have h1 : Λ t * (1 - t ^ 2 / 8) ≤ Λ (t / 2) ^ 2 := by linarith
      simp only [a, zero_add, pow_one, pow_zero, div_one, sub_self, mul_zero, Real.exp_zero,
        mul_one]
      rw [le_mul_inv_iff₀ hc]
      exact h1
    | succ n ih =>
      set s := t / 2 ^ (n + 1) with hs
      have hs2 : s / 2 = t / 2 ^ (n + 2) := by rw [hs, div_div, ← pow_succ]
      have hx0 : 0 ≤ s ^ 2 / 8 := by positivity
      have hsq : s ^ 2 ≤ t ^ 2 / 4 := by
        have h2 : (2 : ℝ) ≤ 2 ^ (n + 1) := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [hs, div_pow]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (4 : ℝ) ≤ (2 ^ (n + 1)) ^ 2 := by nlinarith
        nlinarith [sq_nonneg t]
      have hx1 : s ^ 2 / 8 ≤ 1 / 2 := by nlinarith
      have h := hstep s
      have hΛ := hpos s
      have hloc : Λ s ≤ Λ (s / 2) ^ 2 * Real.exp (2 * (s ^ 2 / 8)) := by
        have e1 : 1 ≤ (1 - s ^ 2 / 8) * Real.exp (2 * (s ^ 2 / 8)) := by
          have := Real.add_one_le_exp (2 * (s ^ 2 / 8))
          nlinarith
        calc Λ s ≤ Λ s * ((1 - s ^ 2 / 8) * Real.exp (2 * (s ^ 2 / 8))) :=
              le_mul_of_one_le_right hΛ.le e1
          _ = (Λ s * (1 - s ^ 2 / 8)) * Real.exp (2 * (s ^ 2 / 8)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      have hpow : a (n + 1) ^ (2 ^ (n + 1)) ≤
          a (n + 2) ^ (2 ^ (n + 2)) * Real.exp (t ^ 2 / (8 * 2 ^ n)) := by
        have h1 := pow_le_pow_left₀ (hpos _).le hloc (2 ^ (n + 1))
        change Λ s ^ (2 ^ (n + 1)) ≤ _
        refine h1.trans (le_of_eq ?_)
        rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, hs2]
        change Λ (t / 2 ^ (n + 2)) ^ (2 * 2 ^ (n + 1)) * _ = Λ (t / 2 ^ (n + 2)) ^ (2 ^ (n + 2)) * _
        congr 2
        · ring
        · rw [hs]; push_cast; field_simp; ring
      calc Λ t ≤ a (n + 1) ^ (2 ^ (n + 1)) *
            ((1 - t ^ 2 / 8)⁻¹ * Real.exp (t ^ 2 / 4 * (1 - 1 / 2 ^ n))) := ih
        _ ≤ (a (n + 2) ^ (2 ^ (n + 2)) * Real.exp (t ^ 2 / (8 * 2 ^ n))) *
            ((1 - t ^ 2 / 8)⁻¹ * Real.exp (t ^ 2 / 4 * (1 - 1 / 2 ^ n))) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = a (n + 1 + 1) ^ (2 ^ (n + 1 + 1)) *
            ((1 - t ^ 2 / 8)⁻¹ * Real.exp (t ^ 2 / 4 * (1 - 1 / 2 ^ (n + 1)))) := by
          rw [show n + 1 + 1 = n + 2 by ring]
          have : Real.exp (t ^ 2 / (8 * 2 ^ n)) * Real.exp (t ^ 2 / 4 * (1 - 1 / 2 ^ n)) =
              Real.exp (t ^ 2 / 4 * (1 - 1 / 2 ^ (n + 1))) := by
            rw [← Real.exp_add]; congr 1; field_simp; ring
          rw [← this]; ring
  -- the small-step bound and the limit
  have hε : Tendsto (fun n : ℕ => t / 2 ^ (n + 1)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
    have := h.const_mul t
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    simp [div_eq_mul_inv]
  have hlim : Tendsto (fun n : ℕ => (1 - t ^ 2 / 8)⁻¹ * Real.exp (t ^ 2 / 4) *
      Real.exp (t * E + t * ((t / 2 ^ (n + 1)) * M ^ 2))) atTop
      (𝓝 ((1 - t ^ 2 / 8)⁻¹ * Real.exp (t ^ 2 / 4) * Real.exp (t * E))) := by
    have h1 : Tendsto (fun n : ℕ => t * E + t * ((t / 2 ^ (n + 1)) * M ^ 2)) atTop
        (𝓝 (t * E + t * (0 * M ^ 2))) :=
      tendsto_const_nhds.add ((hε.mul_const _).const_mul t)
    simp only [zero_mul, mul_zero, add_zero] at h1
    exact ((Real.continuous_exp.tendsto _).comp h1).const_mul _
  refine ge_of_tendsto hlim ?_
  have hev : ∀ᶠ n : ℕ in atTop, (t / 2 ^ (n + 1)) * M ≤ 1 := by
    have := (hε.mul_const M)
    simp only [zero_mul] at this
    exact (this.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun n h => h.le
  filter_upwards [hev] with n hn
  set ε := t / 2 ^ (n + 1) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have h1 := hsmall ε hε0 hn
  have h2 : a (n + 1) ≤ Real.exp (ε * E + ε ^ 2 * M ^ 2) := by
    change Λ ε ≤ _
    have := Real.add_one_le_exp (ε * E + ε ^ 2 * M ^ 2)
    linarith
  have h3 : a (n + 1) ^ (2 ^ (n + 1)) ≤ Real.exp (t * E + t * (ε * M ^ 2)) := by
    refine (pow_le_pow_left₀ (hpos _).le h2 _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    rw [hεdef]; push_cast; field_simp
  have h4 : Real.exp (t ^ 2 / 4 * (1 - 1 / 2 ^ n)) ≤ Real.exp (t ^ 2 / 4) := by
    apply Real.exp_le_exp.2
    have : 0 ≤ 1 / (2 : ℝ) ^ n := by positivity
    nlinarith [sq_nonneg t]
  calc Λ t ≤ a (n + 1) ^ (2 ^ (n + 1)) *
        ((1 - t ^ 2 / 8)⁻¹ * Real.exp (t ^ 2 / 4 * (1 - 1 / 2 ^ n))) := key n
    _ ≤ Real.exp (t * E + t * (ε * M ^ 2)) * ((1 - t ^ 2 / 8)⁻¹ * Real.exp (t ^ 2 / 4)) := by
        gcongr
    _ = _ := by ring

private theorem sc_int_bdd {α : Type*} [MeasurableSpace α] {m : Measure α} [IsFiniteMeasure m]
    {g : α → ℝ} (hg : AEStronglyMeasurable g m) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    Integrable g m :=
  (integrable_const C).mono' hg (Eventually.of_forall hC)

private theorem sc_exp_le {s φ M : ℝ} (hM : |φ| ≤ M) : Real.exp (s * φ) ≤ Real.exp (|s| * M) := by
  apply Real.exp_le_exp.2
  calc s * φ ≤ |s * φ| := le_abs_self _
    _ = |s| * |φ| := abs_mul _ _
    _ ≤ |s| * M := mul_le_mul_of_nonneg_left hM (abs_nonneg _)

/-- One Herbst step, from the variance clause applied to `exp(sφ/2)`. -/
private theorem sc_exp_step (hP5 : P5Intrinsic) {u : D} (hu : Poisson 1 u) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {M : ℝ} (hM : ∀ r, |φ r| ≤ M) (hd : ∀ r, |deriv φ r| ≤ 1) (s : ℝ) :
    (∫ η, Real.exp (s * φ (RF.incl u η)) ∂ν) -
        (∫ η, Real.exp (s / 2 * φ (RF.incl u η)) ∂ν) ^ 2 ≤
      s ^ 2 / 8 * ∫ η, Real.exp (s * φ (RF.incl u η)) ∂ν := by
  set uf := ⇑(RF.incl u) with huf
  have hum : Measurable uf := (Lp.stronglyMeasurable _).measurable
  have hφd : ∀ r, HasDerivAt φ (deriv φ r) r := fun r =>
    ((hφ.differentiable (by simp)) r).hasDerivAt
  let F : ℝ → ℝ := fun r => Real.exp (s / 2 * φ r)
  have hFd : ∀ r, HasDerivAt F (Real.exp (s / 2 * φ r) * (s / 2 * deriv φ r)) r :=
    fun r => ((hφd r).const_mul (s / 2)).exp
  have hFdr : ∀ r, deriv F r = Real.exp (s / 2 * φ r) * (s / 2 * deriv φ r) :=
    fun r => (hFd r).deriv
  have hF : ContDiff ℝ ∞ F := Real.contDiff_exp.comp (contDiff_const.mul hφ)
  set K := Real.exp (|s / 2| * M) * |s / 2| with hKdef
  have hK : ∀ r, ‖deriv F r‖ ≤ K := fun r => by
    rw [hFdr, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
    refine mul_le_mul (sc_exp_le (hM r)) ?_ (by positivity) (Real.exp_pos _).le
    calc |s / 2| * |deriv φ r| ≤ |s / 2| * 1 := by gcongr; exact hd r
      _ = |s / 2| := mul_one _
  have hK0 : 0 ≤ K := by positivity
  have hlip : LipschitzWith K.toNNReal F :=
    lipschitzWith_of_nnnorm_deriv_le (fun r => (hFd r).differentiableAt) (fun r => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hK0]; exact hK r)
  have hV := staticClock_variance hP5 hu F hF ⟨_, hlip⟩
  have hφm : Measurable fun η => φ (uf η) := hφ.continuous.measurable.comp hum
  have hI1 : Integrable (fun η => Real.exp (s * φ (uf η))) ν :=
    sc_int_bdd ((Real.measurable_exp.comp (hφm.const_mul s)).aestronglyMeasurable)
      (C := Real.exp (|s| * M)) fun η => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact sc_exp_le (hM _)
  have hI2 : Integrable (fun η => F (uf η)) ν :=
    sc_int_bdd ((Real.measurable_exp.comp (hφm.const_mul (s / 2))).aestronglyMeasurable)
      (C := Real.exp (|s / 2| * M)) fun η => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact sc_exp_le (hM _)
  set m := ∫ η, F (uf η) ∂ν with hm
  have hsq : ∀ r, F r ^ 2 = Real.exp (s * φ r) := fun r => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hsq' : ∀ r, Real.exp (s / 2 * φ r) ^ 2 = Real.exp (s * φ r) := hsq
  have hL : (∫ η, (F (uf η) - m) ^ 2 ∂ν) =
      (∫ η, Real.exp (s * φ (uf η)) ∂ν) - m ^ 2 := by
    have e : (fun η => (F (uf η) - m) ^ 2) =
        fun η => (Real.exp (s * φ (uf η)) - (2 * m) * F (uf η)) + m ^ 2 := by
      funext η; rw [← hsq]; ring
    have i1 : Integrable (fun η => Real.exp (s * φ (uf η)) - (2 * m) * F (uf η)) ν :=
      hI1.sub (hI2.const_mul _)
    rw [e, integral_add (f := fun η => Real.exp (s * φ (uf η)) - (2 * m) * F (uf η))
      (g := fun _ => m ^ 2) i1 (integrable_const _),
      integral_sub (f := fun η => Real.exp (s * φ (uf η)))
        (g := fun η => (2 * m) * F (uf η)) hI1 (hI2.const_mul _),
      integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  have hR : (∫ η, |deriv F (uf η)| ^ 2 ∂ν) ≤ s ^ 2 / 4 * ∫ η, Real.exp (s * φ (uf η)) ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun η => sq_nonneg _)
      (hI1.const_mul _) (Eventually.of_forall fun η => ?_)
    have hx : |deriv F (uf η)| ^ 2 =
        Real.exp (s * φ (uf η)) * ((s / 2) ^ 2 * deriv φ (uf η) ^ 2) := by
      rw [sq_abs, hFdr, mul_pow, mul_pow, hsq']
    have h1 : deriv φ (uf η) ^ 2 ≤ 1 := by
      have := hd (uf η)
      nlinarith [abs_nonneg (deriv φ (uf η)), sq_abs (deriv φ (uf η))]
    have h2 : 0 ≤ Real.exp (s * φ (uf η)) := (Real.exp_pos _).le
    change |deriv F (uf η)| ^ 2 ≤ s ^ 2 / 4 * Real.exp (s * φ (uf η))
    rw [hx]
    calc Real.exp (s * φ (uf η)) * ((s / 2) ^ 2 * deriv φ (uf η) ^ 2)
        ≤ Real.exp (s * φ (uf η)) * ((s / 2) ^ 2 * 1) := by gcongr
      _ = _ := by ring
  rw [hL] at hV
  change (∫ η, Real.exp (s * φ (uf η)) ∂ν) - m ^ 2 ≤ _
  linarith

private theorem sc_exp_bound (hP5 : P5Intrinsic) {u : D} (hu : Poisson 1 u) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {M : ℝ} (hM : ∀ r, |φ r| ≤ M) (hd : ∀ r, |deriv φ r| ≤ 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ^ 2 < 8) :
    (∫ η, Real.exp (t * φ (RF.incl u η)) ∂ν) ≤
      (1 - t ^ 2 / 8)⁻¹ * Real.exp (t ^ 2 / 4) * Real.exp (t * ∫ η, φ (RF.incl u η) ∂ν) := by
  set uf := ⇑(RF.incl u) with huf
  have hum : Measurable uf := (Lp.stronglyMeasurable _).measurable
  have hφm : Measurable fun η => φ (uf η) := hφ.continuous.measurable.comp hum
  have hIs (s : ℝ) : Integrable (fun η => Real.exp (s * φ (uf η))) ν :=
    sc_int_bdd ((Real.measurable_exp.comp (hφm.const_mul s)).aestronglyMeasurable)
      (C := Real.exp (|s| * M)) fun η => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact sc_exp_le (hM _)
  have hIφ : Integrable (fun η => φ (uf η)) ν :=
    sc_int_bdd hφm.aestronglyMeasurable (C := M) fun η => by rw [Real.norm_eq_abs]; exact hM _
  refine sc_herbst (Λ := fun s => ∫ η, Real.exp (s * φ (uf η)) ∂ν) (fun s => ?_)
    (fun s => sc_exp_step hP5 hu hφ hM hd s) ht0 ht (M := M) (fun ε hε0 hεM => ?_)
  · exact integral_exp_pos (hIs s)
  · have hpt : ∀ η, Real.exp (ε * φ (uf η)) ≤ 1 + ε * φ (uf η) + ε ^ 2 * M ^ 2 := fun η => by
      have hy : |ε * φ (uf η)| ≤ ε * M := by
        rw [abs_mul, abs_of_nonneg hε0]; exact mul_le_mul_of_nonneg_left (hM _) hε0
      have h1 := Real.abs_exp_sub_one_sub_id_le (hy.trans hεM)
      have h2 : (ε * φ (uf η)) ^ 2 ≤ ε ^ 2 * M ^ 2 := by
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      have h3 := (abs_le.1 h1).2
      linarith
    have hR : Integrable (fun η => 1 + ε * φ (uf η) + ε ^ 2 * M ^ 2) ν :=
      ((integrable_const _).add (hIφ.const_mul _)).add (integrable_const _)
    refine (integral_mono (hIs ε) hR hpt).trans (le_of_eq ?_)
    rw [integral_add (f := fun η => 1 + ε * φ (uf η)) (g := fun _ => ε ^ 2 * M ^ 2)
        ((integrable_const _).add (hIφ.const_mul _)) (integrable_const _),
      integral_add (f := fun _ => (1 : ℝ)) (g := fun η => ε * φ (uf η))
        (integrable_const _) (hIφ.const_mul _), integral_const_mul,
      integral_const, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]

/-- The exponential-moment clause of `H2`. -/
theorem staticClock_exp_moment (hP5 : P5Intrinsic) {u : D} (hu : Poisson 1 u) (s : ℝ)
    (hs0 : 0 ≤ s) (hs : s < Real.sqrt 8) :
    Integrable (fun η => Real.exp (s * |RF.incl u η|)) ν := by
  have ht : s ^ 2 < 8 := (Real.lt_sqrt hs0).1 hs
  set uf := ⇑(RF.incl u) with huf
  have hum : Measurable uf := (Lp.stronglyMeasurable _).measurable
  have huL1 : Integrable uf ν := (Lp.memLp (RF.incl u)).integrable (by norm_num)
  set K := (1 - s ^ 2 / 8)⁻¹ * Real.exp (s ^ 2 / 4) * Real.exp (s * ∫ η, |uf η| ∂ν) with hK
  have hside : ∀ σ : ℝ, |σ| = 1 → Integrable (fun η => Real.exp (s * (σ * uf η))) ν := by
    intro σ hσ
    let φ : ℕ → ℝ → ℝ := fun N r => tanhClip.χ N (σ * r)
    have hφs (N : ℕ) : ContDiff ℝ ∞ (φ N) :=
      (contDiff_tanhClip N).comp (contDiff_const.mul contDiff_id)
    have hφd (N : ℕ) (r : ℝ) : HasDerivAt (φ N) (tanhClip.χ' N (σ * r) * σ) r := by
      have := (tanhClip.hasDerivAt N (σ * r)).comp r ((hasDerivAt_id' r).const_mul σ)
      rw [mul_one] at this
      exact this
    have hφd1 (N : ℕ) (r : ℝ) : |deriv (φ N) r| ≤ 1 := by
      rw [(hφd N r).deriv, abs_mul, hσ, mul_one,
        abs_of_nonneg (tanhClip.deriv_nonneg N _)]
      exact tanhClip.deriv_le_one N _
    have hφabs (N : ℕ) (r : ℝ) : |φ N r| ≤ |r| := by
      have := tanhClip.abs_le N (σ * r)
      rwa [abs_mul, hσ, one_mul] at this
    have hφm (N : ℕ) : Measurable fun η => φ N (uf η) := (hφs N).continuous.measurable.comp hum
    have hbound (N : ℕ) : (∫ η, Real.exp (s * φ N (uf η)) ∂ν) ≤ K := by
      obtain ⟨M, hM⟩ := tanhClip.bounded N
      have h1 := sc_exp_bound hP5 hu (hφs N) (M := M) (fun r => hM _) (hφd1 N) hs0 ht
      refine h1.trans ?_
      rw [hK]
      have hc : 0 < 1 - s ^ 2 / 8 := by linarith
      have hint : (∫ η, φ N (uf η) ∂ν) ≤ ∫ η, |uf η| ∂ν :=
        integral_mono (sc_int_bdd (hφm N).aestronglyMeasurable (C := M) fun η => by
          rw [Real.norm_eq_abs]; exact hM _) huL1.abs fun η =>
          (le_abs_self _).trans (hφabs N _)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hint hs0))
        (by positivity)
    have hexpN (N : ℕ) : Integrable (fun η => Real.exp (s * φ N (uf η))) ν := by
      obtain ⟨M, hM⟩ := tanhClip.bounded N
      exact sc_int_bdd ((Real.measurable_exp.comp ((hφm N).const_mul s)).aestronglyMeasurable)
        (C := Real.exp (|s| * M)) fun η => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact sc_exp_le (hM _)
    have hlim (η : Conf) : Tendsto (fun N => ENNReal.ofReal (Real.exp (s * φ N (uf η)))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (s * (σ * uf η))))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
        ((tanhClip.tendsto_val (σ * uf η)).const_mul s))
    have hfat := lintegral_liminf_le (μ := ν) (u := atTop)
      (f := fun N η => ENNReal.ofReal (Real.exp (s * φ N (uf η))))
      (fun N => (Real.measurable_exp.comp ((hφm N).const_mul s)).ennreal_ofReal)
    rw [lintegral_congr fun η => (hlim η).liminf_eq] at hfat
    have hb (N : ℕ) : (∫⁻ η, ENNReal.ofReal (Real.exp (s * φ N (uf η))) ∂ν) ≤
        ENNReal.ofReal K := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hexpN N)
        (Eventually.of_forall fun η => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (hbound N)
    have hfin : (∫⁻ η, ENNReal.ofReal (Real.exp (s * (σ * uf η))) ∂ν) < ⊤ :=
      (hfat.trans ((liminf_le_liminf (Eventually.of_forall hb)).trans
        (liminf_const _).le)).trans_lt ENNReal.ofReal_lt_top
    exact ⟨(Real.measurable_exp.comp ((hum.const_mul σ).const_mul s)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun η => (Real.exp_pos _).le)).2 hfin⟩
  have h1 := hside 1 (by simp)
  have h2 := hside (-1) (by simp)
  refine (h1.add h2).mono'
    (Real.measurable_exp.comp (hum.abs.const_mul s)).aestronglyMeasurable
    (Eventually.of_forall fun η => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have e1 := Real.exp_pos (s * (1 * uf η))
  have e2 := Real.exp_pos (s * (-1 * uf η))
  rcases le_total 0 (uf η) with h | h
  · rw [abs_of_nonneg h]
    change Real.exp (s * uf η) ≤ Real.exp (s * (1 * uf η)) + Real.exp (s * (-1 * uf η))
    rw [one_mul]; linarith
  · rw [abs_of_nonpos h]
    change Real.exp (s * -uf η) ≤ Real.exp (s * (1 * uf η)) + Real.exp (s * (-1 * uf η))
    rw [neg_one_mul]; linarith

end Exponential

/-! ## The square slot -/

section Square

private theorem sc_int_of_lintegral {α : Type*} [MeasurableSpace α] {m : Measure α} {g : α → ℝ}
    (hg : AEStronglyMeasurable g m) (h0 : ∀ x, 0 ≤ g x)
    (h : (∫⁻ x, ENNReal.ofReal (g x) ∂m) < ⊤) : Integrable g m :=
  ⟨hg, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)).2 h⟩

private theorem sc_clip_sq_deriv (N : ℕ) (r : ℝ) :
    HasDerivAt (fun x => tanhClip.χ N x ^ 2) (2 * tanhClip.χ N r * tanhClip.χ' N r) r := by
  have := (tanhClip.hasDerivAt N r).pow 2
  convert this using 1
  push_cast
  ring

private theorem sc_clip_sq_deriv_le (N : ℕ) (r : ℝ) :
    |2 * tanhClip.χ N r * tanhClip.χ' N r| ≤ |2 * r| := by
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (tanhClip.deriv_nonneg N r)]
  have h1 := tanhClip.abs_le N r
  have h2 := tanhClip.deriv_le_one N r
  have h3 := tanhClip.deriv_nonneg N r
  calc |2| * |tanhClip.χ N r| * tanhClip.χ' N r ≤ |2| * |r| * 1 := by gcongr
    _ = _ := by ring

private theorem sc_sq_slot_limit {α : Type*} [MeasurableSpace α] {m : Measure α}
    {w : α → ℝ} (hw : Measurable w) {c : α → ℂ} (hc : AEStronglyMeasurable c m)
    (hM : MemLp (fun x => (2 * w x) • c x) 2 m) {G : ℕ → Lp ℂ 2 m}
    (hG : ∀ N, ⇑(G N) =ᵐ[m]
      fun x => (2 * tanhClip.χ N (w x) * tanhClip.χ' N (w x)) • c x) :
    Tendsto G atTop (𝓝 (hM.toLp _)) := by
  have hcd (N : ℕ) : Continuous fun r => 2 * tanhClip.χ N r * tanhClip.χ' N r :=
    ((continuous_const.mul (tanhClip.continuous N)).mul (tanhClip.continuous_deriv N))
  have hF (N : ℕ) : MemLp (fun x => (2 * tanhClip.χ N (w x) * tanhClip.χ' N (w x)) • c x) 2 m :=
    hM.of_le (((hcd N).measurable.comp hw).aestronglyMeasurable.smul hc)
      (Eventually.of_forall fun x => by
        rw [norm_smul, norm_smul]
        exact mul_le_mul_of_nonneg_right (sc_clip_sq_deriv_le N _) (norm_nonneg _))
  have hT := tendsto_toLp_of_dominated hF hM (hM.const_smul (2 : ℝ))
    (fun N => Eventually.of_forall fun x => by
      change ‖(2 * tanhClip.χ N (w x) * tanhClip.χ' N (w x)) • c x - (2 * w x) • c x‖ ≤
        ‖(2 : ℝ) • ((2 * w x) • c x)‖
      rw [← sub_smul, norm_smul, norm_smul, norm_smul]
      have h1 := sc_clip_sq_deriv_le N (w x)
      have h2 := norm_sub_le (2 * tanhClip.χ N (w x) * tanhClip.χ' N (w x)) (2 * w x)
      simp only [Real.norm_eq_abs] at h1 h2 ⊢
      have h3 : |(2 : ℝ)| * (|2 * w x| * ‖c x‖) = (|2 * w x| + |2 * w x|) * ‖c x‖ := by
        rw [abs_two]; ring
      rw [h3]
      exact mul_le_mul_of_nonneg_right (h2.trans (by linarith)) (norm_nonneg _))
    (Eventually.of_forall fun x => by
      have h := ((tanhClip.tendsto_val (w x)).const_mul 2).mul (tanhClip.tendsto_deriv (w x))
      rw [mul_one] at h
      exact h.smul_const _)
  refine hT.congr fun N => ?_
  exact Lp.ext (((hF N).coeFn_toLp).trans (hG N).symm)

/-- The square slot at the Poisson corrector: `u²` lies in the actual relative
form domain, with both graph derivatives given by the chain rule. -/
theorem staticClock_square_slot (hP5 : P5Intrinsic) {u : D} (hu : Poisson 1 u) :
    ∃ u₂ : D, SquarePin u u₂ := by
  set uf := ⇑(RF.incl u) with huf
  have hum : Measurable uf := (Lp.stronglyMeasurable _).measurable
  have hcm : Measurable fun η => common u η := (Lp.stronglyMeasurable _).measurable
  have hom : Measurable fun p : Conf × ℂ => occ u p := (Lp.stronglyMeasurable _).measurable
  have hsqm : Measurable fun η => ENNReal.ofReal (uf η ^ 2) := (hum.pow_const 2).ennreal_ofReal
  have hu2 : (∫⁻ η, ENNReal.ofReal (uf η ^ 2) ∂ν) < ⊤ :=
    (Lp.memLp (RF.incl u)).integrable_sq.lintegral_lt_top
  have hW := staticClock_weighted_lintegral hu (f := fun r => ENNReal.ofReal (r ^ 2))
    (measurable_id.pow_const 2).ennreal_ofReal
  have A1 : Integrable (fun η => uf η ^ 2 * ‖common u η‖ ^ 2) ν := by
    refine sc_int_of_lintegral ((hum.pow_const 2).mul (hcm.norm.pow_const 2)).aestronglyMeasurable
      (fun η => by positivity) ?_
    calc (∫⁻ η, ENNReal.ofReal (uf η ^ 2 * ‖common u η‖ ^ 2) ∂ν)
        = ∫⁻ η, ENNReal.ofReal (uf η ^ 2) * ENNReal.ofReal (‖common u η‖ ^ 2) ∂ν :=
          lintegral_congr fun η => ENNReal.ofReal_mul (sq_nonneg _)
      _ ≤ ∫⁻ η, ENNReal.ofReal (uf η ^ 2) * staticClockWeight u η ∂ν :=
          lintegral_mono fun η => by unfold staticClockWeight; gcongr; exact le_self_add
      _ ≤ _ := hW
      _ < ⊤ := hu2
  have A2 : Integrable (fun p : Conf × ℂ => uf p.1 ^ 2 * ‖occ u p‖ ^ 2) νs := by
    refine sc_int_of_lintegral
      (((hum.comp measurable_fst).pow_const 2).mul (hom.norm.pow_const 2)).aestronglyMeasurable
      (fun p => by positivity) ?_
    calc (∫⁻ p, ENNReal.ofReal (uf p.1 ^ 2 * ‖occ u p‖ ^ 2) ∂νs)
        = ∫⁻ p, ENNReal.ofReal (uf p.1 ^ 2) * ENNReal.ofReal (‖occ u p‖ ^ 2) ∂νs :=
          lintegral_congr fun p => ENNReal.ofReal_mul (sq_nonneg _)
      _ = ∫⁻ η, ENNReal.ofReal (uf η ^ 2) * occEnergy u η ∂ν :=
          staticClock_occ_lintegral u (W := fun η => ENNReal.ofReal (uf η ^ 2)) hsqm
      _ ≤ ∫⁻ η, ENNReal.ofReal (uf η ^ 2) * staticClockWeight u η ∂ν :=
          lintegral_mono fun η => by unfold staticClockWeight; gcongr; exact le_add_self
      _ ≤ _ := hW
      _ < ⊤ := hu2
  have A3 : Integrable (fun η => uf η ^ 4) ν := by
    have hE := staticClock_exp_moment hP5 hu 1 zero_le_one
      (by rw [Real.lt_sqrt zero_le_one]; norm_num)
    refine (hE.const_mul 24).mono' (hum.pow_const 4).aestronglyMeasurable
      (Eventually.of_forall fun η => ?_)
    have h := Real.pow_div_factorial_le_exp _ (abs_nonneg (uf η)) 4
    have e : uf η ^ 4 = |uf η| ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul, e]
    norm_num [Nat.factorial] at h
    linarith
  have M1 : MemLp (fun η => uf η ^ 2) 2 ν :=
    (memLp_two_iff_integrable_sq_norm (hum.pow_const 2).aestronglyMeasurable).2
      (A3.congr (Eventually.of_forall fun η => by
        simp only [Real.norm_eq_abs, sq_abs]; ring))
  have M2 : MemLp (fun η => (2 * uf η) • common u η) 2 ν :=
    (memLp_two_iff_integrable_sq_norm (f := fun η => (2 * uf η) • common u η)
      ((hum.const_mul 2).aestronglyMeasurable.smul hcm.aestronglyMeasurable)).2
      ((A1.const_mul 4).congr (Eventually.of_forall fun η => by
        change 4 * (uf η ^ 2 * ‖common u η‖ ^ 2) = ‖(2 * uf η) • common u η‖ ^ 2
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring))
  have M3 : MemLp (fun p : Conf × ℂ => (2 * uf p.1) • occ u p) 2 νs :=
    (memLp_two_iff_integrable_sq_norm (f := fun p : Conf × ℂ => (2 * uf p.1) • occ u p)
      (((hum.comp measurable_fst).const_mul 2).aestronglyMeasurable.smul
        hom.aestronglyMeasurable)).2
      ((A2.const_mul 4).congr (Eventually.of_forall fun p => by
        change 4 * (uf p.1 ^ 2 * ‖occ u p‖ ^ 2) = ‖(2 * uf p.1) • occ u p‖ ^ 2
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring))
  -- the clipped squares
  have hch : ∀ N : ℕ, ∃ v : D,
      (⇑(RF.incl v)) =ᵐ[ν] (fun η => tanhClip.χ N (uf η) ^ 2) ∧
      (⇑(common v)) =ᵐ[ν] (fun η =>
        (2 * tanhClip.χ N (uf η) * tanhClip.χ' N (uf η)) • common u η) ∧
      (⇑(occ v)) =ᵐ[νs] (fun p =>
        (2 * tanhClip.χ N (uf p.1) * tanhClip.χ' N (uf p.1)) • occ u p) := by
    intro N
    obtain ⟨M, hM⟩ := tanhClip.bounded N
    have hderiv : deriv (fun x => tanhClip.χ N x ^ 2) =
        fun r => 2 * tanhClip.χ N r * tanhClip.χ' N r := funext fun r => (sc_clip_sq_deriv N r).deriv
    have hbd : ∀ r, ‖deriv (fun x => tanhClip.χ N x ^ 2) r‖ ≤ (2 * M).toNNReal := fun r => by
      rw [hderiv, Real.coe_toNNReal _ (by linarith [(abs_nonneg _).trans (hM r)]),
        Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (tanhClip.deriv_nonneg N r)]
      have h2 := tanhClip.deriv_le_one N r
      have h3 := tanhClip.deriv_nonneg N r
      have h4 : 0 ≤ M := (abs_nonneg _).trans (hM r)
      calc |2| * |tanhClip.χ N r| * tanhClip.χ' N r ≤ |2| * M * 1 := by
            gcongr
            · exact hM r
        _ = 2 * M := by rw [abs_two]; ring
    obtain ⟨v, h1, h2, h3⟩ := staticClock_chain_rule u ((contDiff_tanhClip N).pow 2) hbd
    rw [hderiv] at h2 h3
    exact ⟨v, h1, h2, h3⟩
  choose v hv1 hv2 hv3 using hch
  -- value slot
  have hF1 (N : ℕ) : MemLp (fun η => tanhClip.χ N (uf η) ^ 2) 2 ν :=
    M1.of_le (((tanhClip.continuous N).measurable.comp hum).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun η => by
        simp only [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (tanhClip.abs_le N _) 2)
  have hT1 := tendsto_toLp_of_dominated hF1 M1 (M1.const_smul (2 : ℝ))
    (fun N => Eventually.of_forall fun η => by
      have h1 : |tanhClip.χ N (uf η)| ^ 2 ≤ |uf η| ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (tanhClip.abs_le N _) 2
      have h4 := norm_sub_le (tanhClip.χ N (uf η) ^ 2) (uf η ^ 2)
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_two] at h4 ⊢
      linarith)
    (Eventually.of_forall fun η => (tanhClip.tendsto_val (uf η)).pow 2)
  have hT1' : Tendsto (fun N => RF.incl (v N)) atTop (𝓝 (M1.toLp _)) :=
    hT1.congr fun N => Lp.ext (((hF1 N).coeFn_toLp).trans (hv1 N).symm)
  have hT2 := sc_sq_slot_limit hum hcm.aestronglyMeasurable M2 (G := fun N => common (v N)) hv2
  have hT3 := sc_sq_slot_limit (hum.comp measurable_fst) hom.aestronglyMeasurable M3
    (G := fun N => occ (v N)) hv3
  obtain ⟨u₂, e1, e2, e3⟩ := staticClock_graph_limit hT1' hT2 hT3
  refine ⟨u₂, ?_, ?_, ?_⟩
  · rw [e1]; exact M1.coeFn_toLp
  · rw [e2]; exact M2.coeFn_toLp
  · rw [e3]; exact M3.coeFn_toLp

end Square

/-! ## `H2` at the Poisson corrector -/

/-- `H2` holds at every weak Poisson solution in direction one, under the
permitted Palm target `P5Intrinsic` only. -/
theorem ginInf_H2_of_intrinsic (hP5 : P5Intrinsic) {u : D} (hu : Poisson 1 u) :
    ∃ u₂ : D, H2 u u₂ := by
  obtain ⟨u₂, hsq⟩ := staticClock_square_slot hP5 hu
  exact ⟨u₂, hsq, fun χ hχ h0 hB => staticClock_weighted_estimate hu χ hχ h0 hB,
    fun F hF hL => staticClock_variance hP5 hu F hF hL,
    fun s hs0 hs => staticClock_exp_moment hP5 hu s hs0 hs⟩

/-- The open Prop `StaticH2Target` of the previous delivery is now proved. -/
theorem ginInf_staticH2Target : StaticH2Target :=
  fun hP5 _ hu => ginInf_H2_of_intrinsic hP5 hu


/-! ## The quartic coefficient at the actual branch -/

section Quartic

open private inclFieldCLM occFieldCLM shiftedFieldCLM commonFieldCLM
  from Ginibre.Fluct.T2PartialFourierRange
open private fibreTag fibreEnergy_slots shiftedField_coords fibreEnergy_self
  from Ginibre.Fluct.T2FibreOperator
open private fibreEnergy_zero from Ginibre.Fluct.T2FibreLaw
open private modeOne_value modeOne_common modeOne_occ from Ginibre.Fluct.T2TiltedMode
open private inclC_ae from Ginibre.Fluct.T2PartialFourierGraph

/-- Exact eigenvector cancellation in the fibre form. -/
private theorem qc_cancel {k : ℂ} {f : CD} {l : ℝ}
    (hf : ∀ j : CD, fibreEnergy k j f = (l : ℂ) * inner ℂ (inclC j) (inclC f)) (p : CD) :
    (fibreEnergy k (p - f) (p - f)).re - l * ‖inclC (p - f)‖ ^ 2 =
      (fibreEnergy k p p).re - l * ‖inclC p‖ ^ 2 := by
  have e1 : fibreEnergy k (p - f) (p - f) =
      fibreEnergy k p p - fibreEnergy k p f - fibreEnergy k f p + fibreEnergy k f f := by
    simp only [fibreEnergy_slots, map_sub, inner_sub_left, inner_sub_right]; ring
  have e2 : fibreEnergy k f p = (starRingEnd ℂ) (fibreEnergy k p f) := by
    simp only [fibreEnergy_slots, map_mul, map_add, inner_conj_symm]
    congr 1
    simp [Complex.ext_iff]
  have hI : inclC (p - f) = inclC p - inclC f := map_sub inclFieldCLM p f
  have hn := @norm_sub_sq ℂ _ _ _ _ (inclC p) (inclC f)
  have hff := @inner_self_eq_norm_sq ℂ _ _ _ _ (inclC f)
  rw [e1, e2, hf p, hf f, hI, hn]
  simp only [RCLike.re_to_complex] at hff ⊢
  simp only [Complex.add_re, Complex.sub_re, Complex.conj_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hff]
  ring

private theorem qc_tag_real (r : ℝ) (x : CD) :
    fibreTag (r : ℂ) x = r • shiftedFieldCLM 1 x - commonFieldCLM x := by
  have h := shiftedField_coords (r : ℂ)
  simp only [Complex.ofReal_re, Complex.ofReal_im] at h
  change (shiftedFieldCLM (r : ℂ) - commonFieldCLM) x = _
  rw [h]
  simp

/-- Division of a second-order remainder by `r⁴`. -/
private theorem qc_limit {g : ℝ → CD} {H : CD}
    (hg : Tendsto (fun r => ‖g r + (r ^ 2) • H‖ / r ^ 2) (𝓝[≠] 0) (𝓝 0))
    {l : ℝ → ℝ} (hl : Tendsto l (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => ((fibreEnergy (r : ℂ) (g r) (g r)).re -
        l r * ‖inclC (g r)‖ ^ 2) / r ^ 4) (𝓝[≠] 0) (𝓝 (fibreEnergy 0 H H).re) := by
  let w : ℝ → CD := fun r => (r ^ 2)⁻¹ • g r
  have hw : Tendsto w (𝓝[≠] 0) (𝓝 (-H)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hg.congr' (eventually_nhdsWithin_of_forall fun r hr => ?_)
    change _ = ‖w r - -H‖
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    have : w r - -H = (r ^ 2)⁻¹ • (g r + (r ^ 2) • H) := by
      simp only [w, smul_add, smul_smul, inv_mul_cancel₀ hr2, one_smul, sub_neg_eq_add]
    rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg r)), div_eq_inv_mul]
  have hid : Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    (continuous_id.tendsto 0)
  have hT : Tendsto (fun r : ℝ => fibreTag (r : ℂ) (w r)) (𝓝[≠] 0)
      (𝓝 (fibreTag ((0 : ℝ) : ℂ) (-H))) := by
    simp only [qc_tag_real]
    exact (hid.smul ((shiftedFieldCLM 1).continuous.tendsto _ |>.comp hw)).sub
      ((commonFieldCLM.continuous.tendsto _).comp hw)
  have hO : Tendsto (fun r => occFieldCLM (w r)) (𝓝[≠] 0) (𝓝 (occFieldCLM (-H))) :=
    (occFieldCLM.continuous.tendsto _).comp hw
  have hI : Tendsto (fun r => inclC (w r)) (𝓝[≠] 0) (𝓝 (inclC (-H))) :=
    (inclFieldCLM.continuous.tendsto _).comp hw
  have hlim := ((((hT.norm.pow 2).add (hO.norm.pow 2)).const_mul (1 / 2 : ℝ)).sub
    (hl.mul (hI.norm.pow 2)))
  rw [zero_mul, sub_zero] at hlim
  have h0 : (1 / 2 : ℝ) * (‖fibreTag ((0 : ℝ) : ℂ) (-H)‖ ^ 2 + ‖occFieldCLM (-H)‖ ^ 2) =
      (fibreEnergy 0 H H).re := by
    rw [fibreEnergy_self, map_neg, map_neg, norm_neg, norm_neg, Complex.ofReal_zero]
  rw [h0] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun r hr => ?_)
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hg' : g r = (r ^ 2) • w r := by
    simp only [w, smul_smul, mul_inv_cancel₀ hr2, one_smul]
  show _ = ((fibreEnergy (r : ℂ) (g r) (g r)).re - l r * ‖inclC (g r)‖ ^ 2) / r ^ 4
  clear_value w
  have key : (fibreEnergy (r : ℂ) (g r) (g r)).re = (r ^ 2) ^ 2 *
      ((1 / 2 : ℝ) * (‖fibreTag (r : ℂ) (w r)‖ ^ 2 + ‖occFieldCLM (w r)‖ ^ 2)) := by
    rw [fibreEnergy_self, hg', map_smul, map_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg (sq_nonneg r)]
    ring
  have key2 : ‖inclC (g r)‖ ^ 2 = (r ^ 2) ^ 2 * ‖inclC (w r)‖ ^ 2 := by
    change ‖inclFieldCLM (g r)‖ ^ 2 = (r ^ 2) ^ 2 * ‖inclFieldCLM (w r)‖ ^ 2
    rw [hg', map_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg r)]
    ring
  rw [key, key2]
  have h4 : (r ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hr2
  rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, mul_left_comm (l r), ← mul_sub,
    mul_div_cancel_left₀ _ h4]

/-- A crude mean-value bound. -/
private theorem qc_mvt {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) {x C : ℝ}
    (hC : ∀ t, |t| ≤ |x| → |f' t| ≤ C) : |f x - f 0| ≤ C * |x| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
    (s := Set.Icc (-|x|) |x|) (x := 0) (y := x) (C := C)
    (fun t _ => (hf t).hasDerivWithinAt) (fun t ht => by
      rw [Real.norm_eq_abs]; exact hC t (abs_le.2 ht)) (convex_Icc _ _)
    ⟨by linarith [abs_nonneg x], abs_nonneg x⟩ ⟨neg_abs_le x, le_abs_self x⟩
  simpa [Real.norm_eq_abs] using h

private theorem qc_cos_sub_one (x : ℝ) : |Real.cos x - 1| ≤ x ^ 2 := by
  have h := qc_mvt (f := Real.cos) (f' := fun t => -Real.sin t) (x := x) (C := |x|)
    (fun t => Real.hasDerivAt_cos t) (fun t ht => by
      rw [abs_neg]; exact Real.abs_sin_le_abs.trans ht)
  rw [Real.cos_zero] at h
  calc _ ≤ |x| * |x| := h
    _ = x ^ 2 := by rw [← sq, sq_abs]

private theorem qc_sin_sub (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 := by
  have h := qc_mvt (f := fun t => Real.sin t - t) (f' := fun t => Real.cos t - 1) (x := x)
    (C := x ^ 2) (fun t => (Real.hasDerivAt_sin t).sub (hasDerivAt_id' t)) (fun t ht => by
      refine (qc_cos_sub_one t).trans ?_
      rw [← sq_abs t, ← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) ht 2)
  simp only [Real.sin_zero, sub_zero] at h
  calc _ ≤ x ^ 2 * |x| := h
    _ = |x| ^ 3 := by rw [← sq_abs]; ring

private theorem qc_cos_taylor (x : ℝ) : |Real.cos x - 1 + x ^ 2 / 2| ≤ x ^ 4 := by
  have h := qc_mvt (f := fun t => Real.cos t - 1 + t ^ 2 / 2) (f' := fun t => -Real.sin t + t)
    (x := x) (C := |x| ^ 3) (fun t => by
      have := ((Real.hasDerivAt_cos t).sub_const 1).add ((hasDerivAt_pow 2 t).div_const 2)
      convert this using 1
      push_cast; ring) (fun t ht => by
      have := qc_sin_sub t
      rw [show -Real.sin t + t = -(Real.sin t - t) by ring, abs_neg]
      exact this.trans (pow_le_pow_left₀ (abs_nonneg _) ht 3))
  simp only [Real.cos_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, sub_zero] at h
  calc _ ≤ |x| ^ 3 * |x| := h
    _ = x ^ 4 := by
      rw [← pow_succ, show 3 + 1 = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]

private theorem qc_tag_point (r cs sn : ℝ) (hcs : sn ^ 2 + cs ^ 2 = 1) (z : ℂ) :
    ‖freqShift (r : ℂ) ((cs : ℂ) + Complex.I * (sn : ℂ)) -
        packGrad ((-(r * sn)) • z) ((r * cs) • z)‖ ^ 2 = r ^ 2 * ‖1 - z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [freqShift, packGrad, PiLp.sub_apply, ↓reduceIte, Fin.isValue,
    Complex.ofReal_re, Complex.ofReal_im, Complex.real_smul, one_ne_zero,
    Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im]
  linear_combination (r ^ 2 * ((1 - z.re) ^ 2 + z.im ^ 2)) * hcs

private theorem qc_occ_point (r cs sn : ℝ) (hcs : sn ^ 2 + cs ^ 2 = 1) (z : ℂ) :
    ‖packGrad ((-(r * sn)) • z) ((r * cs) • z)‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [packGrad, PiLp.toLp_apply, ↓reduceIte, Fin.isValue, one_ne_zero,
    Complex.real_smul, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (r ^ 2 * (z.re ^ 2 + z.im ^ 2)) * hcs

private theorem qc_value_point (cs sn : ℝ) (hcs : sn ^ 2 + cs ^ 2 = 1) :
    ‖(cs : ℂ) + Complex.I * (sn : ℂ)‖ ^ 2 = 1 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination hcs

private theorem qc_L2_sq {α E : Type*} [MeasurableSpace α] {m : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : Lp E 2 m) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂m := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

/-- The two trigonometric compositions of a relative-domain element. -/
private theorem qc_trig (u : D) (r : ℝ) : ∃ c s : D,
    (⇑(RF.incl c) =ᵐ[ν] fun η => Real.cos (r * RF.incl u η)) ∧
    (⇑(common c) =ᵐ[ν] fun η => (-(r * Real.sin (r * RF.incl u η))) • common u η) ∧
    (⇑(occ c) =ᵐ[νs] fun p => (-(r * Real.sin (r * RF.incl u p.1))) • occ u p) ∧
    (⇑(RF.incl s) =ᵐ[ν] fun η => Real.sin (r * RF.incl u η)) ∧
    (⇑(common s) =ᵐ[ν] fun η => (r * Real.cos (r * RF.incl u η)) • common u η) ∧
    (⇑(occ s) =ᵐ[νs] fun p => (r * Real.cos (r * RF.incl u p.1)) • occ u p) := by
  have hc : ∀ x, HasDerivAt (fun x => Real.cos (r * x)) (-(r * Real.sin (r * x))) x :=
    fun x => by
      have := (Real.hasDerivAt_cos (r * x)).comp x ((hasDerivAt_id' x).const_mul r)
      exact this.congr_deriv (by ring)
  have hs : ∀ x, HasDerivAt (fun x => Real.sin (r * x)) (r * Real.cos (r * x)) x :=
    fun x => by
      have := (Real.hasDerivAt_sin (r * x)).comp x ((hasDerivAt_id' x).const_mul r)
      exact this.congr_deriv (by ring)
  have hcd : deriv (fun x => Real.cos (r * x)) = fun x => -(r * Real.sin (r * x)) :=
    funext fun x => (hc x).deriv
  have hsd : deriv (fun x => Real.sin (r * x)) = fun x => r * Real.cos (r * x) :=
    funext fun x => (hs x).deriv
  have hcb : ∀ x, ‖deriv (fun x => Real.cos (r * x)) x‖ ≤ (‖r‖₊ : ℝ≥0) := fun x => by
    rw [hcd, Real.norm_eq_abs, abs_neg, abs_mul, coe_nnnorm, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_sin_le_one _)
  have hsb : ∀ x, ‖deriv (fun x => Real.sin (r * x)) x‖ ≤ (‖r‖₊ : ℝ≥0) := fun x => by
    rw [hsd, Real.norm_eq_abs, abs_mul, coe_nnnorm, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one _)
  obtain ⟨c, c1, c2, c3⟩ := staticClock_chain_rule u (φ := fun x => Real.cos (r * x))
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)) hcb
  obtain ⟨s, s1, s2, s3⟩ := staticClock_chain_rule u (φ := fun x => Real.sin (r * x))
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)) hsb
  rw [hcd] at c2 c3
  rw [hsd] at s2 s3
  exact ⟨c, s, c1, c2, c3, s1, s2, s3⟩

/-- The phase vector has fibre energy `d r² / 2` and unit value norm. -/
private theorem qc_phase {u : D} (hu : Poisson 1 u) (r : ℝ) {c s : D}
    (c1 : ⇑(RF.incl c) =ᵐ[ν] fun η => Real.cos (r * RF.incl u η))
    (c2 : ⇑(common c) =ᵐ[ν] fun η => (-(r * Real.sin (r * RF.incl u η))) • common u η)
    (c3 : ⇑(occ c) =ᵐ[νs] fun p => (-(r * Real.sin (r * RF.incl u p.1))) • occ u p)
    (s1 : ⇑(RF.incl s) =ᵐ[ν] fun η => Real.sin (r * RF.incl u η))
    (s2 : ⇑(common s) =ᵐ[ν] fun η => (r * Real.cos (r * RF.incl u η)) • common u η)
    (s3 : ⇑(occ s) =ᵐ[νs] fun p => (r * Real.cos (r * RF.incl u p.1)) • occ u p) :
    (fibreEnergy (r : ℂ) (WithLp.toLp 2 (c, s)) (WithLp.toLp 2 (c, s))).re = r ^ 2 * d / 2 ∧
      ‖inclC (WithLp.toLp 2 (c, s))‖ ^ 2 = 1 := by
  set p : CD := WithLp.toLp 2 (c, s) with hp
  have hp1 : p.ofLp.1 = c := rfl
  have hp2 : p.ofLp.2 = s := rfl
  have hcs (x : ℝ) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  -- pointwise identities
  have hT : (fun η => ‖tagC (r : ℂ) p η‖ ^ 2) =ᵐ[ν]
      fun η => r ^ 2 * ‖1 - common u η‖ ^ 2 := by
    filter_upwards [c1, c2, s1, s2] with η h1 h2 h3 h4
    simp only [tagC, valueC, hp1, hp2, h1, h2, h3, h4]
    exact qc_tag_point r _ _ (hcs _) _
  have hO : (fun q => ‖occC p q‖ ^ 2) =ᵐ[νs] fun q => r ^ 2 * ‖occ u q‖ ^ 2 := by
    filter_upwards [c3, s3] with q h1 h2
    simp only [occC, hp1, hp2, h1, h2]
    exact qc_occ_point r _ _ (hcs _) _
  -- the rate identity
  obtain ⟨-, hrate⟩ := rateMean 1 u (by simp) hu
  have hm1 : Integrable (fun η => ‖1 - common u η‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm ((memLp_const (1 : ℂ)).sub
      (Lp.memLp (common u))).aestronglyMeasurable).1 ((memLp_const (1 : ℂ)).sub
      (Lp.memLp (common u)))
  have hocc := staticClock_occ_lintegral u (W := fun _ => 1) measurable_const
  simp only [one_mul] at hocc
  have hof : (∫⁻ η, occEnergy u η ∂ν) < ⊤ := by
    rw [← hocc]; exact (sc_sq_integrable (occ u)).lintegral_lt_top
  have hoi : (∫ η, (occEnergy u η).toReal ∂ν) = ∫ q, ‖occ u q‖ ^ 2 ∂νs := by
    rw [integral_toReal (staticClock_measurable_occEnergy u).aemeasurable
      (ae_lt_top (staticClock_measurable_occEnergy u) hof.ne), ← hocc,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun q => sq_nonneg _)
        (sc_sq_integrable (occ u)).aestronglyMeasurable]
  have hoI : Integrable (fun η => (occEnergy u η).toReal) ν := by
    refine sc_int_of_lintegral
      ((staticClock_measurable_occEnergy u).ennreal_toReal).aestronglyMeasurable
      (fun η => ENNReal.toReal_nonneg) ?_
    exact (lintegral_mono fun η => ENNReal.ofReal_toReal_le).trans_lt hof
  have hsum : (∫ η, ‖1 - common u η‖ ^ 2 ∂ν) + ∫ q, ‖occ u q‖ ^ 2 ∂νs = d := by
    rw [← hoi, ← integral_add hm1 hoI]
    exact hrate
  constructor
  · have e1 : ∀ x : Grad, inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    unfold fibreEnergy
    simp_rw [e1]
    rw [integral_complex_ofReal, integral_complex_ofReal, integral_congr_ae hT,
      integral_congr_ae hO, integral_const_mul, integral_const_mul]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im]
    norm_num
    rw [← mul_add, hsum]
    ring
  · rw [qc_L2_sq]
    have : (fun η => ‖inclC p η‖ ^ 2) =ᵐ[ν] fun _ => (1 : ℝ) := by
      filter_upwards [inclC_ae p, c1, s1] with η h0 h1 h3
      rw [h0]
      simp only [valueC, hp1, hp2, h1, h3]
      exact qc_value_point _ _ (hcs _)
    rw [integral_congr_ae this]
    simp

/-- Weighted moments of every order at the Poisson corrector. -/
private theorem qc_pow_int (hP5 : P5Intrinsic) {u : D} (hu : Poisson 1 u) (n : ℕ) :
    Integrable (fun η => |RF.incl u η| ^ n) ν ∧
    Integrable (fun η => |RF.incl u η| ^ n * ‖common u η‖ ^ 2) ν ∧
    Integrable (fun p : Conf × ℂ => |RF.incl u p.1| ^ n * ‖occ u p‖ ^ 2) νs := by
  set uf := ⇑(RF.incl u) with huf
  have hum : Measurable uf := (Lp.stronglyMeasurable _).measurable
  have hcm : Measurable fun η => common u η := (Lp.stronglyMeasurable _).measurable
  have hom : Measurable fun p : Conf × ℂ => occ u p := (Lp.stronglyMeasurable _).measurable
  have hE := staticClock_exp_moment hP5 hu 1 zero_le_one
    (by rw [Real.lt_sqrt zero_le_one]; norm_num)
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h1 : Integrable (fun η => |uf η| ^ n) ν := by
    refine (hE.const_mul (n.factorial : ℝ)).mono' (hum.abs.pow_const n).aestronglyMeasurable
      (Eventually.of_forall fun η => ?_)
    have h := Real.pow_div_factorial_le_exp _ (abs_nonneg (uf η)) n
    rw [div_le_iff₀ hf] at h
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
    linarith
  have hfin : (∫⁻ η, ENNReal.ofReal (|uf η| ^ n) ∂ν) < ⊤ := h1.lintegral_lt_top
  have hmn : Measurable fun η => ENNReal.ofReal (|uf η| ^ n) :=
    (hum.abs.pow_const n).ennreal_ofReal
  have hW := staticClock_weighted_lintegral hu (f := fun r => ENNReal.ofReal (|r| ^ n))
    (measurable_id.abs.pow_const n).ennreal_ofReal
  refine ⟨h1, ?_, ?_⟩
  · refine sc_int_of_lintegral
      ((hum.abs.pow_const n).mul (hcm.norm.pow_const 2)).aestronglyMeasurable
      (fun η => by positivity) ?_
    calc (∫⁻ η, ENNReal.ofReal (|uf η| ^ n * ‖common u η‖ ^ 2) ∂ν)
        = ∫⁻ η, ENNReal.ofReal (|uf η| ^ n) * ENNReal.ofReal (‖common u η‖ ^ 2) ∂ν :=
          lintegral_congr fun η => ENNReal.ofReal_mul (by positivity)
      _ ≤ ∫⁻ η, ENNReal.ofReal (|uf η| ^ n) * staticClockWeight u η ∂ν :=
          lintegral_mono fun η => by unfold staticClockWeight; gcongr; exact le_self_add
      _ ≤ _ := hW
      _ < ⊤ := hfin
  · refine sc_int_of_lintegral
      (((hum.comp measurable_fst).abs.pow_const n).mul (hom.norm.pow_const 2)).aestronglyMeasurable
      (fun p => by positivity) ?_
    calc (∫⁻ p, ENNReal.ofReal (|uf p.1| ^ n * ‖occ u p‖ ^ 2) ∂νs)
        = ∫⁻ p, ENNReal.ofReal (|uf p.1| ^ n) * ENNReal.ofReal (‖occ u p‖ ^ 2) ∂νs :=
          lintegral_congr fun p => ENNReal.ofReal_mul (by positivity)
      _ = ∫⁻ η, ENNReal.ofReal (|uf η| ^ n) * occEnergy u η ∂ν :=
          staticClock_occ_lintegral u (W := fun η => ENNReal.ofReal (|uf η| ^ n)) hmn
      _ ≤ ∫⁻ η, ENNReal.ofReal (|uf η| ^ n) * staticClockWeight u η ∂ν :=
          lintegral_mono fun η => by unfold staticClockWeight; gcongr; exact le_add_self
      _ ≤ _ := hW
      _ < ⊤ := hfin

/-- The graph norm of the relative domain through its three slots. -/
private theorem qc_D_norm_sq (a : D) :
    ‖a‖ ^ 2 = (∫ η, RF.incl a η ^ 2 ∂ν) +
      ((∫ η, ‖common a η‖ ^ 2 ∂ν) + ∫ p, ‖occ a p‖ ^ 2 ∂νs) / 2 := by
  have h := RF.graph_inner a a
  have hp := Ginibre.Dyn.RelativeForm.relativePin.2 a a
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hp
  have e0 : ‖RF.incl a‖ ^ 2 = ∫ η, RF.incl a η ^ 2 ∂ν := by
    rw [qc_L2_sq]; simp_rw [Real.norm_eq_abs, sq_abs]
  have e1 : ‖common a‖ ^ 2 = ∫ η, ‖common a η‖ ^ 2 ∂ν := qc_L2_sq _
  have e2 : ‖occ a‖ ^ 2 = ∫ p, ‖occ a p‖ ^ 2 ∂νs := qc_L2_sq _
  change ‖a‖ ^ 2 = ‖RF.incl a‖ ^ 2 + RF.energy a a at h
  change 2 * RF.energy a a = ‖common a‖ ^ 2 + ‖occ a‖ ^ 2 at hp
  rw [← e0, ← e1, ← e2, h]
  linarith

private theorem qc_D_norm_le (a : D) {B0 B1 : Conf → ℝ} {B2 : Conf × ℂ → ℝ}
    (i0 : Integrable B0 ν) (i1 : Integrable B1 ν) (i2 : Integrable B2 νs)
    (h0 : ∀ᵐ η ∂ν, RF.incl a η ^ 2 ≤ B0 η) (h1 : ∀ᵐ η ∂ν, ‖common a η‖ ^ 2 ≤ B1 η)
    (h2 : ∀ᵐ p ∂νs, ‖occ a p‖ ^ 2 ≤ B2 p) :
    ‖a‖ ^ 2 ≤ (∫ η, B0 η ∂ν) + ((∫ η, B1 η ∂ν) + ∫ p, B2 p ∂νs) / 2 := by
  rw [qc_D_norm_sq]
  have j0 := integral_mono_ae (Lp.memLp (RF.incl a)).integrable_sq i0 h0
  have j1 := integral_mono_ae (sc_sq_integrable (common a)) i1 h1
  have j2 := integral_mono_ae (sc_sq_integrable (occ a)) i2 h2
  linarith

private theorem qc_coe_comb {α E : Type*} [MeasurableSpace α] {m : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Fm : D →L[ℝ] Lp E 2 m) (x y z : D) (t : ℝ) :
    ⇑(Fm (x - y + t • z)) =ᵐ[m] fun a => Fm x a - Fm y a + t • Fm z a := by
  rw [map_add, map_sub, map_smul]
  filter_upwards [Lp.coeFn_add (Fm x - Fm y) (t • Fm z), Lp.coeFn_sub (Fm x) (Fm y),
    Lp.coeFn_smul t (Fm z)] with a h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  rfl

private theorem qc_coe_sub {α E : Type*} [MeasurableSpace α] {m : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Fm : D →L[ℝ] Lp E 2 m) (x z : D) (t : ℝ) :
    ⇑(Fm (x - t • z)) =ᵐ[m] fun a => Fm x a - t • Fm z a := by
  rw [map_sub, map_smul]
  filter_upwards [Lp.coeFn_sub (Fm x) (t • Fm z), Lp.coeFn_smul t (Fm z)] with a h1 h2
  rw [h1, Pi.sub_apply, h2]
  rfl

private theorem qc_abs_six (r : ℝ) : |r| ^ 6 = r ^ 6 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul]

private theorem qc_pt0 (r x : ℝ) :
    (Real.cos (r * x) - 1 + (r ^ 2 / 2) • x ^ 2) ^ 2 ≤ r ^ 8 * |x| ^ 8 := by
  have h := qc_cos_taylor (r * x)
  rw [smul_eq_mul, show r ^ 2 / 2 * x ^ 2 = (r * x) ^ 2 / 2 by ring]
  calc _ = |Real.cos (r * x) - 1 + (r * x) ^ 2 / 2| ^ 2 := (sq_abs _).symm
    _ ≤ ((r * x) ^ 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = r ^ 8 * |x| ^ 8 := by
      rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul |x|, sq_abs]; ring

private theorem qc_pt1 (r x : ℝ) (z : ℂ) :
    ‖(-(r * Real.sin (r * x))) • z - 0 + (r ^ 2 / 2) • ((2 * x) • z)‖ ^ 2 ≤
      r ^ 8 * (|x| ^ 6 * ‖z‖ ^ 2) := by
  have e : (-(r * Real.sin (r * x))) • z - 0 + (r ^ 2 / 2) • ((2 * x) • z) =
      (r * (r * x - Real.sin (r * x))) • z := by
    rw [sub_zero, smul_smul, ← add_smul]; congr 1; ring
  rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h := qc_sin_sub (r * x)
  have h2 : (r * x - Real.sin (r * x)) ^ 2 ≤ (|r * x| ^ 3) ^ 2 := by
    rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_sub_comm]; exact h
  have h3 : (r * (r * x - Real.sin (r * x))) ^ 2 ≤ r ^ 8 * |x| ^ 6 := by
    rw [mul_pow]
    calc r ^ 2 * (r * x - Real.sin (r * x)) ^ 2 ≤ r ^ 2 * (|r * x| ^ 3) ^ 2 := by gcongr
      _ = r ^ 2 * (|r| ^ 6 * |x| ^ 6) := by rw [abs_mul]; ring
      _ = r ^ 8 * |x| ^ 6 := by rw [qc_abs_six]; ring
  calc _ ≤ r ^ 8 * |x| ^ 6 * ‖z‖ ^ 2 := by gcongr
    _ = _ := by ring

private theorem qc_pt2 (r x : ℝ) : (Real.sin (r * x) - r • x) ^ 2 ≤ r ^ 6 * |x| ^ 6 := by
  have h := qc_sin_sub (r * x)
  rw [smul_eq_mul]
  calc _ = |Real.sin (r * x) - r * x| ^ 2 := (sq_abs _).symm
    _ ≤ (|r * x| ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = |r| ^ 6 * |x| ^ 6 := by rw [abs_mul]; ring
    _ = r ^ 6 * |x| ^ 6 := by rw [qc_abs_six]

private theorem qc_pt3 (r x : ℝ) (z : ℂ) :
    ‖(r * Real.cos (r * x)) • z - r • z‖ ^ 2 ≤ r ^ 6 * (|x| ^ 4 * ‖z‖ ^ 2) := by
  rw [← sub_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h := qc_cos_sub_one (r * x)
  have h3 : (r * Real.cos (r * x) - r) ^ 2 ≤ r ^ 6 * |x| ^ 4 := by
    rw [show r * Real.cos (r * x) - r = r * (Real.cos (r * x) - 1) by ring, mul_pow]
    calc r ^ 2 * (Real.cos (r * x) - 1) ^ 2 ≤ r ^ 2 * ((r * x) ^ 2) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = r ^ 6 * |x| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul |x|, sq_abs]; ring
  calc _ ≤ r ^ 6 * |x| ^ 4 * ‖z‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- The phase remainder is `O(r³)` in the graph norm. -/
private theorem qc_remainder (hP5 : P5Intrinsic) {u : D} (hu : Poisson 1 u) {u₂ one : D}
    (hsq : SquarePin u u₂) (hone : RF.incl one = Lp.const 2 ν (1 : ℝ))
    (hco : common one = 0) (hoo : occ one = 0) :
    ∃ C : ℝ, ∀ r : ℝ, |r| ≤ 1 → ∀ c s : D,
      (⇑(RF.incl c) =ᵐ[ν] fun η => Real.cos (r * RF.incl u η)) →
      (⇑(common c) =ᵐ[ν] fun η => (-(r * Real.sin (r * RF.incl u η))) • common u η) →
      (⇑(occ c) =ᵐ[νs] fun p => (-(r * Real.sin (r * RF.incl u p.1))) • occ u p) →
      (⇑(RF.incl s) =ᵐ[ν] fun η => Real.sin (r * RF.incl u η)) →
      (⇑(common s) =ᵐ[ν] fun η => (r * Real.cos (r * RF.incl u η)) • common u η) →
      (⇑(occ s) =ᵐ[νs] fun p => (r * Real.cos (r * RF.incl u p.1)) • occ u p) →
      ‖(WithLp.toLp 2 (c - one + (r ^ 2 / 2) • u₂, s - r • u) : CD)‖ ^ 2 ≤ C * r ^ 6 := by
  set uf := ⇑(RF.incl u) with huf
  obtain ⟨P8, -, -⟩ := qc_pow_int hP5 hu 8
  obtain ⟨P6, Q6, R6⟩ := qc_pow_int hP5 hu 6
  obtain ⟨-, Q4, R4⟩ := qc_pow_int hP5 hu 4
  set C1 := (∫ η, |uf η| ^ 8 ∂ν) + ((∫ η, |uf η| ^ 6 * ‖common u η‖ ^ 2 ∂ν) +
    ∫ p, |uf p.1| ^ 6 * ‖occ u p‖ ^ 2 ∂νs) / 2 with hC1
  set C2 := (∫ η, |uf η| ^ 6 ∂ν) + ((∫ η, |uf η| ^ 4 * ‖common u η‖ ^ 2 ∂ν) +
    ∫ p, |uf p.1| ^ 4 * ‖occ u p‖ ^ 2 ∂νs) / 2 with hC2
  have hC1n : 0 ≤ C1 := by
    have := integral_nonneg (μ := ν) (f := fun η => |uf η| ^ 8)
      fun η => pow_nonneg (abs_nonneg (uf η)) 8
    have := integral_nonneg (μ := ν) (f := fun η => |uf η| ^ 6 * ‖common u η‖ ^ 2)
      fun η => mul_nonneg (pow_nonneg (abs_nonneg (uf η)) 6) (sq_nonneg ‖common u η‖)
    have := integral_nonneg (μ := νs) (f := fun p : Conf × ℂ => |uf p.1| ^ 6 * ‖occ u p‖ ^ 2)
      fun p => mul_nonneg (pow_nonneg (abs_nonneg (uf p.1)) 6) (sq_nonneg ‖occ u p‖)
    positivity
  refine ⟨C1 + C2, fun r hr c s c1 c2 c3 s1 s2 s3 => ?_⟩
  have hone' : ⇑(RF.incl one) =ᵐ[ν] fun _ => (1 : ℝ) := by
    rw [hone]; exact Lp.coeFn_const (p := 2) (μ := ν) (1 : ℝ)
  have hco' : ⇑(common one) =ᵐ[ν] 0 := by rw [hco]; exact Lp.coeFn_zero _ _ _
  have hoo' : ⇑(occ one) =ᵐ[νs] 0 := by rw [hoo]; exact Lp.coeFn_zero _ _ _
  -- first component
  have ha1 : ‖c - one + (r ^ 2 / 2) • u₂‖ ^ 2 ≤ r ^ 8 * C1 := by
    refine (qc_D_norm_le _ (P8.const_mul (r ^ 8)) (Q6.const_mul (r ^ 8)) (R6.const_mul (r ^ 8))
      ?_ ?_ ?_).trans (le_of_eq ?_)
    · filter_upwards [qc_coe_comb RF.incl c one u₂ (r ^ 2 / 2), c1, hone', hsq.1]
        with η h0 h1 h2 h3
      rw [h0, h1, h2, h3]
      exact qc_pt0 r (uf η)
    · filter_upwards [qc_coe_comb common c one u₂ (r ^ 2 / 2), c2, hco', hsq.2.1]
        with η h0 h1 h2 h3
      rw [h0, h1, h2, h3]
      exact qc_pt1 r (uf η) _
    · filter_upwards [qc_coe_comb occ c one u₂ (r ^ 2 / 2), c3, hoo', hsq.2.2]
        with p h0 h1 h2 h3
      rw [h0, h1, h2, h3]
      exact qc_pt1 r (uf p.1) _
    · rw [integral_const_mul, integral_const_mul, integral_const_mul, hC1]; ring
  have ha2 : ‖s - r • u‖ ^ 2 ≤ r ^ 6 * C2 := by
    refine (qc_D_norm_le _ (P6.const_mul (r ^ 6)) (Q4.const_mul (r ^ 6)) (R4.const_mul (r ^ 6))
      ?_ ?_ ?_).trans (le_of_eq ?_)
    · filter_upwards [qc_coe_sub RF.incl s u r, s1] with η h0 h1
      rw [h0, h1]
      exact qc_pt2 r (uf η)
    · filter_upwards [qc_coe_sub common s u r, s2] with η h0 h1
      rw [h0, h1]
      exact qc_pt3 r (uf η) _
    · filter_upwards [qc_coe_sub occ s u r, s3] with p h0 h1
      rw [h0, h1]
      exact qc_pt3 r (uf p.1) _
    · rw [integral_const_mul, integral_const_mul, integral_const_mul, hC2]; ring
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖c - one + (r ^ 2 / 2) • u₂‖ ^ 2 + ‖s - r • u‖ ^ 2 ≤ _
  have hr8 : r ^ 8 ≤ r ^ 6 := by
    have : r ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg r) hr
    have h6 : 0 ≤ r ^ 6 := by positivity
    calc r ^ 8 = r ^ 6 * r ^ 2 := by ring
      _ ≤ r ^ 6 * 1 := by gcongr
      _ = r ^ 6 := mul_one _
  nlinarith [mul_le_mul_of_nonneg_right hr8 hC1n]

private theorem qc_abs_even (r : ℝ) (k : ℕ) : |r| ^ (2 * k) = r ^ (2 * k) := by
  rw [pow_mul, sq_abs, ← pow_mul]

private theorem qc_eventually (R : ℝ) (hR : 0 < R) :
    ∀ᶠ r in 𝓝[≠] (0 : ℝ), r ≠ 0 ∧ |r| < R ∧ |r| ≤ 1 := by
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), |r| < R := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR] with r hr
    simpa [Real.dist_eq] using hr
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), |r| ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with r hr
    have : |r| < 1 := by simpa [Real.dist_eq] using hr
    exact this.le
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2]
    with r h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- **The quartic coefficient of every `F2` mode is the energy of `h = v + u²/2`.**
Proof: exact eigenvector cancellation against the phase vector `e^{iru}`,
whose fibre energy is `d r²/2` by `rateMean`, and division by `r⁴`. -/
theorem staticClock_quartic (hP5 : P5Intrinsic) {L : ModeData} {u : D} (hF2 : F2 L u)
    {u₂ : D} (hsq : SquarePin u u₂) :
    L.K = RF.energy (L.quadratic + (1 / 2 : ℝ) • u₂) (L.quadratic + (1 / 2 : ℝ) • u₂) := by
  obtain ⟨hu, hR, -, heig, -, ⟨B, -, hT⟩, one, hone, hjet⟩ := hF2
  set q := L.quadratic with hq
  set h := q + (1 / 2 : ℝ) • u₂ with hh
  have hone_eq : one = modeOne := RF.injective (hone.trans modeOne_value.symm)
  have hco : common one = 0 := by rw [hone_eq]; exact modeOne_common
  have hoo : occ one = 0 := by rw [hone_eq]; exact modeOne_occ
  choose c s c1 c2 c3 s1 s2 s3 using qc_trig u
  obtain ⟨C, hC⟩ := qc_remainder hP5 hu hsq hone hco hoo
  let p : ℝ → CD := fun r => WithLp.toLp 2 (c r, s r)
  let H : CD := WithLp.toLp 2 (h, 0)
  let J : ℝ → CD := fun r => WithLp.toLp 2 (one + (r ^ 2 : ℝ) • q, r • u)
  let A : ℝ → CD := fun r => WithLp.toLp 2 (c r - one + (r ^ 2 / 2) • u₂, s r - r • u)
  have hsplit (r : ℝ) : p r - L.vec r + (r ^ 2) • H = A r - (L.vec r - J r) := by
    have key : p r + (r ^ 2) • H = A r + J r := by
      apply WithLp.ofLp_injective
      simp only [p, H, A, J, WithLp.ofLp_add, WithLp.ofLp_smul,
        Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, hh]
      refine Prod.ext ?_ ?_
      · simp only
        module
      · simp only
        abel
    calc p r - L.vec r + (r ^ 2) • H = (p r + (r ^ 2) • H) - L.vec r := by abel
      _ = (A r + J r) - L.vec r := by rw [key]
      _ = A r - (L.vec r - J r) := by abel
  have hC0 : 0 ≤ C := by
    have := hC 1 (by simp) (c 1) (s 1) (c1 1) (c2 1) (c3 1) (s1 1) (s2 1) (s3 1)
    simp only [one_pow, mul_one] at this
    exact (sq_nonneg _).trans this
  have hAr : Tendsto (fun r : ℝ => ‖A r‖ / r ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hlim : Tendsto (fun r : ℝ => Real.sqrt C * |r|) (𝓝[≠] 0) (𝓝 0) := by
      have := ((continuous_abs.tendsto (0 : ℝ)).const_mul (Real.sqrt C)).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_ hlim
    filter_upwards [qc_eventually 1 one_pos] with r hrr
    obtain ⟨hr0, -, hr1⟩ := hrr
    have hb := hC r hr1 (c r) (s r) (c1 r) (c2 r) (c3 r) (s1 r) (s2 r) (s3 r)
    have hr2 : 0 < r ^ 2 := by positivity
    have hn : ‖A r‖ ≤ Real.sqrt C * |r| ^ 3 := by
      rw [← Real.sqrt_sq (norm_nonneg (A r))]
      have e : Real.sqrt C * |r| ^ 3 = Real.sqrt (C * r ^ 6) := by
        rw [Real.sqrt_mul hC0, show r ^ 6 = (|r| ^ 3) ^ 2 by
          rw [← pow_mul]; exact (qc_abs_even r 3).symm,
          Real.sqrt_sq (pow_nonneg (abs_nonneg r) 3)]
      rw [e]
      exact Real.sqrt_le_sqrt hb
    rw [div_le_iff₀ hr2]
    calc ‖A r‖ ≤ Real.sqrt C * |r| ^ 3 := hn
      _ = Real.sqrt C * |r| * r ^ 2 := by rw [← sq_abs r]; ring
  have he : Tendsto (fun r : ℝ => ‖(p r - L.vec r) + (r ^ 2) • H‖ / r ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hsum := hAr.add hjet
    rw [add_zero] at hsum
    refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_ hsum
    filter_upwards [qc_eventually 1 one_pos] with r hrr
    obtain ⟨hr0, -, -⟩ := hrr
    rw [hsplit r, ← add_div]
    exact div_le_div_of_nonneg_right (norm_sub_le _ _) (sq_nonneg r)
  -- the Taylor data of the eigenvalue on the real line
  have hTr : ∀ r : ℝ, |r| < L.frequencyRadius →
      |L.eigenvalue (r : ℂ) - (d * r ^ 2 / 2 - L.K * r ^ 4 + L.l₆ * r ^ 6)| ≤ B * r ^ 8 := by
    intro r hr
    have h0 := (hT (r : ℂ) (by rwa [Complex.norm_real, Real.norm_eq_abs])).1
    simp only [Complex.norm_real, Real.norm_eq_abs] at h0
    rwa [sq_abs, show |r| ^ 4 = r ^ 4 from qc_abs_even r 2,
      show |r| ^ 6 = r ^ 6 from qc_abs_even r 3, show |r| ^ 8 = r ^ 8 from qc_abs_even r 4] at h0
  have hev := qc_eventually L.frequencyRadius hR
  have hl : Tendsto (fun r : ℝ => L.eigenvalue (r : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    have hP : Tendsto (fun r : ℝ => d * r ^ 2 / 2 - L.K * r ^ 4 + L.l₆ * r ^ 6) (𝓝[≠] 0)
        (𝓝 0) := by
      have : Continuous fun r : ℝ => d * r ^ 2 / 2 - L.K * r ^ 4 + L.l₆ * r ^ 6 := by
        fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have hB8 : Tendsto (fun r : ℝ => B * r ^ 8) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun r : ℝ => B * r ^ 8 := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have lo := hP.sub hB8
    have up := hP.add hB8
    rw [sub_zero] at lo
    rw [add_zero] at up
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
    · filter_upwards [hev] with r hrr
      obtain ⟨-, hr, -⟩ := hrr
      have := (abs_le.1 (hTr r hr)).1
      linarith
    · filter_upwards [hev] with r hrr
      obtain ⟨-, hr, -⟩ := hrr
      have := (abs_le.1 (hTr r hr)).2
      linarith
  have hlim1 := qc_limit (g := fun r => p r - L.vec r) (H := H) he hl
  have hH : (fibreEnergy 0 H H).re = RF.energy h h := by
    rw [fibreEnergy_zero]
    simp [H]
  rw [hH] at hlim1
  have hlim2 : Tendsto (fun r : ℝ => (r ^ 2 * d / 2 - L.eigenvalue (r : ℂ)) / r ^ 4)
      (𝓝[≠] 0) (𝓝 L.K) := by
    have hc1 : Continuous fun r : ℝ => L.K - L.l₆ * r ^ 2 - B * r ^ 4 := by fun_prop
    have hc2 : Continuous fun r : ℝ => L.K - L.l₆ * r ^ 2 + B * r ^ 4 := by fun_prop
    have lo : Tendsto (fun r : ℝ => L.K - L.l₆ * r ^ 2 - B * r ^ 4) (𝓝[≠] 0) (𝓝 L.K) := by
      simpa using (hc1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have up : Tendsto (fun r : ℝ => L.K - L.l₆ * r ^ 2 + B * r ^ 4) (𝓝[≠] 0) (𝓝 L.K) := by
      simpa using (hc2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
    · filter_upwards [hev] with r hrr
      obtain ⟨hr0, hr, -⟩ := hrr
      have h4 : 0 < r ^ 4 := by positivity
      have := (abs_le.1 (hTr r hr)).2
      rw [le_div_iff₀ h4]
      nlinarith
    · filter_upwards [hev] with r hrr
      obtain ⟨hr0, hr, -⟩ := hrr
      have h4 : 0 < r ^ 4 := by positivity
      have := (abs_le.1 (hTr r hr)).1
      rw [div_le_iff₀ h4]
      nlinarith
  have hlim1' : Tendsto (fun r : ℝ => (r ^ 2 * d / 2 - L.eigenvalue (r : ℂ)) / r ^ 4)
      (𝓝[≠] 0) (𝓝 (RF.energy h h)) := by
    refine hlim1.congr' ?_
    filter_upwards [hev] with r hrr
    obtain ⟨hr0, hr, -⟩ := hrr
    have hrc : ‖(r : ℂ)‖ < L.frequencyRadius := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have hcan := qc_cancel (heig (r : ℂ) hrc).2 (p r)
    obtain ⟨hp1, hp2⟩ := qc_phase hu r (c1 r) (c2 r) (c3 r) (s1 r) (s2 r) (s3 r)
    change ((fibreEnergy (r : ℂ) (p r - L.vec r) (p r - L.vec r)).re -
      L.eigenvalue (r : ℂ) * ‖inclC (p r - L.vec r)‖ ^ 2) / r ^ 4 = _
    rw [hcan, hp1, hp2, mul_one]
  exact tendsto_nhds_unique hlim2 hlim1'

end Quartic

/-! ## Products of bounded relative-domain elements -/

section Product

private theorem pr_coe_add {α E : Type*} [MeasurableSpace α] {m : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Fm : D →L[ℝ] Lp E 2 m) (x y : D) :
    ⇑(Fm (x + y)) =ᵐ[m] fun a => Fm x a + Fm y a := by
  rw [map_add]; exact Lp.coeFn_add _ _

private theorem pr_coe_sub {α E : Type*} [MeasurableSpace α] {m : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Fm : D →L[ℝ] Lp E 2 m) (x y : D) :
    ⇑(Fm (x - y)) =ᵐ[m] fun a => Fm x a - Fm y a := by
  rw [map_sub]; exact Lp.coeFn_sub _ _

private theorem pr_coe {α E : Type*} [MeasurableSpace α] {m : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Fm : D →L[ℝ] Lp E 2 m) (x y : D) :
    ⇑(Fm ((1 / 4 : ℝ) • (x - y))) =ᵐ[m] fun a => (1 / 4 : ℝ) • (Fm x a - Fm y a) := by
  rw [map_smul, map_sub]
  filter_upwards [Lp.coeFn_smul (1 / 4 : ℝ) (Fm x - Fm y), Lp.coeFn_sub (Fm x) (Fm y)]
    with a h1 h2
  rw [h1, Pi.smul_apply, h2]
  rfl

private theorem pr_cut_smooth (M : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => t * Real.smoothTransition ((M + 1) ^ 2 - t ^ 2)) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_id.pow 2)))

private theorem pr_cut_eq {M t : ℝ} (hM : 0 ≤ M) (ht : |t| ≤ M) :
    t * Real.smoothTransition ((M + 1) ^ 2 - t ^ 2) = t := by
  rw [Real.smoothTransition.one_of_one_le, mul_one]
  have : t ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  nlinarith

private theorem pr_cut_bound (M : ℝ) (hM : 0 ≤ M) (t : ℝ) :
    |t * Real.smoothTransition ((M + 1) ^ 2 - t ^ 2)| ≤ M + 1 := by
  rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  by_cases h : |t| ≤ M + 1
  · calc |t| * Real.smoothTransition ((M + 1) ^ 2 - t ^ 2) ≤ (M + 1) * 1 :=
          mul_le_mul h (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
            (by linarith)
      _ = M + 1 := mul_one _
  · replace h := not_le.1 h
    rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
    · linarith
    · have : (M + 1) ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ (by linarith) h.le 2
      linarith

/-- The square of a bounded relative-domain element. -/
private theorem pr_square {a : D} {M : ℝ} (hM : 0 ≤ M) (ha : ∀ᵐ η ∂ν, |RF.incl a η| ≤ M) :
    ∃ v : D, (⇑(RF.incl v) =ᵐ[ν] fun η => RF.incl a η ^ 2) ∧
      (⇑(common v) =ᵐ[ν] fun η => (2 * RF.incl a η) • common a η) ∧
      (⇑(occ v) =ᵐ[νs] fun p => (2 * RF.incl a p.1) • occ a p) := by
  let ψ : ℝ → ℝ := fun t => t * Real.smoothTransition ((M + 1) ^ 2 - t ^ 2)
  have hψ : ContDiff ℝ ∞ ψ := pr_cut_smooth M
  let φ : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, 2 * ψ t
  have hφd (y : ℝ) : HasDerivAt φ (2 * ψ y) y :=
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_const.mul hψ.continuous).intervalIntegrable _ _)
      ((continuous_const.mul hψ.continuous).stronglyMeasurableAtFilter _ _)
      (continuous_const.mul hψ.continuous).continuousAt
  have hderiv : deriv φ = fun y => 2 * ψ y := funext fun y => (hφd y).deriv
  have hφ : ContDiff ℝ ∞ φ :=
    contDiff_infty_iff_deriv.2 ⟨fun y => (hφd y).differentiableAt,
      hderiv ▸ contDiff_const.mul hψ⟩
  have hbd : ∀ y, ‖deriv φ y‖ ≤ (2 * (M + 1)).toNNReal := fun y => by
    rw [hderiv, Real.coe_toNNReal _ (by linarith), Real.norm_eq_abs, abs_mul, abs_two]
    have := pr_cut_bound M hM y
    linarith
  have hsq (y : ℝ) (hy : |y| ≤ M) : φ y = y ^ 2 := by
    have e : ∫ t in (0 : ℝ)..y, 2 * ψ t = ∫ t in (0 : ℝ)..y, 2 * t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' : |t| ≤ M := by
        rcases Set.mem_uIcc.1 ht with h | h
        · exact abs_le.2 ⟨by linarith [(abs_le.1 hy).1], by linarith [(abs_le.1 hy).2]⟩
        · exact abs_le.2 ⟨by linarith [(abs_le.1 hy).1], by linarith [(abs_le.1 hy).2]⟩
      simp only [ψ, pr_cut_eq hM ht']
    change (∫ t in (0 : ℝ)..y, 2 * ψ t) = _
    rw [e, intervalIntegral.integral_const_mul, integral_id]
    ring
  obtain ⟨v, h1, h2, h3⟩ := staticClock_chain_rule a hφ hbd
  rw [hderiv] at h2 h3
  refine ⟨v, ?_, ?_, ?_⟩
  · filter_upwards [h1, ha] with η e he
    rw [e, hsq _ he]
  · filter_upwards [h2, ha] with η e he
    rw [e]
    simp only [ψ, pr_cut_eq hM he]
  · filter_upwards [h3, staticClock_ae_fst ha] with p e he
    rw [e]
    simp only [ψ, pr_cut_eq hM he]

/-- **Product rule** for bounded elements of the actual relative domain. -/
theorem staticClock_product {a b : D} {A B : ℝ} (ha : ∀ᵐ η ∂ν, |RF.incl a η| ≤ A)
    (hb : ∀ᵐ η ∂ν, |RF.incl b η| ≤ B) :
    ∃ w : D, (⇑(RF.incl w) =ᵐ[ν] fun η => RF.incl a η * RF.incl b η) ∧
      (⇑(common w) =ᵐ[ν] fun η => RF.incl a η • common b η + RF.incl b η • common a η) ∧
      (⇑(occ w) =ᵐ[νs] fun p => RF.incl a p.1 • occ b p + RF.incl b p.1 • occ a p) := by
  have hA : ∀ᵐ η ∂ν, 0 ≤ A := ha.mono fun η h => (abs_nonneg _).trans h
  have hB : ∀ᵐ η ∂ν, 0 ≤ B := hb.mono fun η h => (abs_nonneg _).trans h
  -- the constants are nonnegative as soon as `ν` is nonzero
  obtain ⟨η₀, hA0, hB0⟩ := (hA.and hB).exists
  have hM : 0 ≤ A + B := add_nonneg hA0 hB0
  have hp : ∀ᵐ η ∂ν, |RF.incl (a + b) η| ≤ A + B := by
    filter_upwards [ha, hb, pr_coe_add RF.incl a b] with η h1 h2 h3
    rw [h3]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hm : ∀ᵐ η ∂ν, |RF.incl (a - b) η| ≤ A + B := by
    filter_upwards [ha, hb, pr_coe_sub RF.incl a b] with η h1 h2 h3
    rw [h3]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  obtain ⟨vp, p1, p2, p3⟩ := pr_square hM hp
  obtain ⟨vm, m1, m2, m3⟩ := pr_square hM hm
  have ia := pr_coe_add RF.incl a b
  have is := pr_coe_sub RF.incl a b
  have ca := pr_coe_add common a b
  have cs := pr_coe_sub common a b
  have oa := pr_coe_add occ a b
  have os := pr_coe_sub occ a b
  refine ⟨(1 / 4 : ℝ) • (vp - vm), ?_, ?_, ?_⟩
  · filter_upwards [pr_coe RF.incl vp vm, p1, m1, ia, is] with η e h1 h2 h3 h4
    rw [e, h1, h2, h3, h4, smul_eq_mul]
    ring
  · filter_upwards [pr_coe common vp vm, p2, m2, ia, is, ca, cs] with η e h1 h2 h3 h4 h5 h6
    rw [e, h1, h2, h3, h4, h5, h6]
    module
  · filter_upwards [pr_coe occ vp vm, p3, m3, staticClock_ae_fst ia, staticClock_ae_fst is,
      oa, os] with p e h1 h2 h3 h4 h5 h6
    rw [e, h1, h2, h3, h4, h5, h6]
    module

end Product

/-! ## The weak static clock identity -/

section Clock

open private inclFieldCLM occFieldCLM shiftedFieldCLM commonFieldCLM
  from Ginibre.Fluct.T2PartialFourierRange
open private fibreTag fibreEnergy_slots shiftedField_coords fibreEnergy_self
  from Ginibre.Fluct.T2FibreOperator
open private fibreEnergy_zero from Ginibre.Fluct.T2FibreLaw
open private modeOne_value modeOne_common modeOne_occ from Ginibre.Fluct.T2TiltedMode
open private inclC_ae tagLp tagLp_ae packLp packLp_ae from Ginibre.Fluct.T2PartialFourierGraph

private theorem cl_rinner (z w : ℂ) : inner ℝ z w = z.re * w.re + z.im * w.im := by
  rw [Complex.inner]; simp [Complex.mul_re]; ring

private theorem cl_bil_eigen {k : ℂ} {f : CD} {l : ℝ}
    (hf : ∀ j : CD, fibreEnergy k j f = (l : ℂ) * inner ℂ (inclC j) (inclC f)) (J : CD) :
    (fibreEnergy k f J).re = l * (inner ℂ (inclC f) (inclC J)).re := by
  have e : fibreEnergy k f J = (starRingEnd ℂ) (fibreEnergy k J f) := by
    simp only [fibreEnergy_slots, map_mul, map_add, inner_conj_symm]
    congr 1
    simp [Complex.ext_iff]
  rw [e, hf J, map_mul, Complex.conj_ofReal, inner_conj_symm, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem cl_sub_left (k : ℂ) (a b J : CD) :
    fibreEnergy k (a - b) J = fibreEnergy k a J - fibreEnergy k b J := by
  simp only [fibreEnergy_slots, map_sub, inner_sub_left]; ring

private theorem cl_smul_left (k : ℂ) (c : ℝ) (a J : CD) :
    (fibreEnergy k (c • a) J).re = c * (fibreEnergy k a J).re := by
  simp only [fibreEnergy_slots, map_smul]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c (fibreTag k a),
    RCLike.real_smul_eq_coe_smul (K := ℂ) c (occFieldCLM a), inner_smul_left, inner_smul_left]
  simp only [Complex.mul_re, Complex.add_re,
    Complex.add_im, Complex.mul_im]
  simp
  ring

private theorem cl_incl_smul (c : ℝ) (a J : CD) :
    (inner ℂ (inclC (c • a)) (inclC J)).re = c * (inner ℂ (inclC a) (inclC J)).re := by
  have : inclC (c • a) = (c : ℂ) • inclC a := by
    have h1 : inclC (c • a) = c • inclC a := map_smul inclFieldCLM c a
    rw [h1, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  rw [this, inner_smul_left]
  simp [Complex.mul_re]

/-- First-order division of the eigen-bilinear remainder by `r²`. -/
private theorem cl_limit {g : ℝ → CD} {H J : CD}
    (hg : Tendsto (fun r => ‖g r + (r ^ 2) • H‖ / r ^ 2) (𝓝[≠] 0) (𝓝 0))
    {l : ℝ → ℝ} (hl : Tendsto l (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => ((fibreEnergy (r : ℂ) (g r) J).re -
        l r * (inner ℂ (inclC (g r)) (inclC J)).re) / r ^ 2) (𝓝[≠] 0)
      (𝓝 (-(fibreEnergy 0 H J).re)) := by
  let w : ℝ → CD := fun r => (r ^ 2)⁻¹ • g r
  have hw : Tendsto w (𝓝[≠] 0) (𝓝 (-H)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hg.congr' (eventually_nhdsWithin_of_forall fun r hr => ?_)
    change _ = ‖w r - -H‖
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    have : w r - -H = (r ^ 2)⁻¹ • (g r + (r ^ 2) • H) := by
      simp only [w, smul_add, smul_smul, inv_mul_cancel₀ hr2, one_smul, sub_neg_eq_add]
    rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg r)), div_eq_inv_mul]
  have hid : Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    (continuous_id.tendsto 0)
  have hT : Tendsto (fun r : ℝ => fibreTag (r : ℂ) (w r)) (𝓝[≠] 0)
      (𝓝 (fibreTag ((0 : ℝ) : ℂ) (-H))) := by
    simp only [qc_tag_real]
    exact (hid.smul ((shiftedFieldCLM 1).continuous.tendsto _ |>.comp hw)).sub
      ((commonFieldCLM.continuous.tendsto _).comp hw)
  have hTJ : Tendsto (fun r : ℝ => fibreTag (r : ℂ) J) (𝓝[≠] 0)
      (𝓝 (fibreTag ((0 : ℝ) : ℂ) J)) := by
    simp only [qc_tag_real]
    exact (hid.smul tendsto_const_nhds).sub tendsto_const_nhds
  have hO : Tendsto (fun r => occFieldCLM (w r)) (𝓝[≠] 0) (𝓝 (occFieldCLM (-H))) :=
    (occFieldCLM.continuous.tendsto _).comp hw
  have hI : Tendsto (fun r => inclC (w r)) (𝓝[≠] 0) (𝓝 (inclC (-H))) :=
    (inclFieldCLM.continuous.tendsto _).comp hw
  have hE : Tendsto (fun r : ℝ => (fibreEnergy (r : ℂ) (w r) J).re) (𝓝[≠] 0)
      (𝓝 (fibreEnergy ((0 : ℝ) : ℂ) (-H) J).re) := by
    simp only [fibreEnergy_slots]
    exact (Complex.continuous_re.tendsto _).comp
      (((hT.inner hTJ).add (hO.inner tendsto_const_nhds)).const_mul (1 / 2 : ℂ))
  have hL : Tendsto (fun r : ℝ => l r * (inner ℂ (inclC (w r)) (inclC J)).re) (𝓝[≠] 0)
      (𝓝 (0 * (inner ℂ (inclC (-H)) (inclC J)).re)) :=
    hl.mul ((Complex.continuous_re.tendsto _).comp (hI.inner tendsto_const_nhds))
  have hlim := hE.sub hL
  have h0 : (fibreEnergy ((0 : ℝ) : ℂ) (-H) J).re - 0 * (inner ℂ (inclC (-H)) (inclC J)).re =
      -(fibreEnergy 0 H J).re := by
    rw [zero_mul, sub_zero, show -H = (-1 : ℝ) • H by simp, cl_smul_left,
      Complex.ofReal_zero]
    ring
  rw [h0] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun r hr => ?_)
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hg' : g r = (r ^ 2) • w r := by
    simp only [w, smul_smul, mul_inv_cancel₀ hr2, one_smul]
  show _ = ((fibreEnergy (r : ℂ) (g r) J).re - l r * (inner ℂ (inclC (g r)) (inclC J)).re) / r ^ 2
  clear_value w
  rw [hg', cl_smul_left, cl_incl_smul, mul_left_comm (l r), ← mul_sub,
    mul_div_cancel_left₀ _ hr2]

private theorem cl_tag_point (r cs sn X : ℝ) (z w : ℂ) :
    (inner ℂ (freqShift (r : ℂ) ((cs : ℂ) + Complex.I * (sn : ℂ)) -
        packGrad ((-(r * sn)) • z) ((r * cs) • z))
      (freqShift (r : ℂ) ((X : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) - packGrad w 0)).re =
    r ^ 2 * cs * X * (1 - z.re) + r * sn * (w.re - inner ℝ z w) := by
  rw [cl_rinner, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [freqShift, packGrad, PiLp.sub_apply, ↓reduceIte, Fin.isValue,
    Complex.ofReal_re, Complex.ofReal_im, Complex.real_smul, one_ne_zero, RCLike.inner_apply,
    Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.zero_im]
  ring

private theorem cl_occ_point (r cs sn : ℝ) (z w : ℂ) :
    (inner ℂ (packGrad ((-(r * sn)) • z) ((r * cs) • z)) (packGrad w 0)).re =
    -(r * sn) * inner ℝ z w := by
  rw [cl_rinner, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [packGrad, PiLp.toLp_apply, ↓reduceIte, Fin.isValue, one_ne_zero,
    Complex.real_smul, RCLike.inner_apply, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im]
  ring

private theorem cl_value_point (cs sn X : ℝ) :
    (inner ℂ ((cs : ℂ) + Complex.I * (sn : ℂ)) ((X : ℂ) + Complex.I * ((0 : ℝ) : ℂ))).re =
      cs * X := by
  simp only [RCLike.inner_apply, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem cl_bdd_mul_ae {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f g : α → ℝ} (hg : Integrable g m) (hf : AEStronglyMeasurable f m) {B : ℝ}
    (hb : ∀ᵐ x ∂m, ‖f x‖ ≤ B) : Integrable (fun x => f x * g x) m := by
  refine (hg.norm.const_mul B).mono' (hf.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- The mixed fibre energy of the phase vector and a bounded real test, after
the closed integration by parts given by the Poisson identity tested with the
product `sin(ru)·x`. -/
private theorem cl_fibre_phase_test {u : D} (hu : Poisson 1 u) (r : ℝ) {c s : D}
    (c1 : ⇑(RF.incl c) =ᵐ[ν] fun η => Real.cos (r * RF.incl u η))
    (c2 : ⇑(common c) =ᵐ[ν] fun η => (-(r * Real.sin (r * RF.incl u η))) • common u η)
    (c3 : ⇑(occ c) =ᵐ[νs] fun p => (-(r * Real.sin (r * RF.incl u p.1))) • occ u p)
    (s1 : ⇑(RF.incl s) =ᵐ[ν] fun η => Real.sin (r * RF.incl u η))
    (s2 : ⇑(common s) =ᵐ[ν] fun η => (r * Real.cos (r * RF.incl u η)) • common u η)
    (s3 : ⇑(occ s) =ᵐ[νs] fun p => (r * Real.cos (r * RF.incl u p.1)) • occ u p)
    {x : D} {B : ℝ} (hx : ∀ᵐ η ∂ν, |RF.incl x η| ≤ B) :
    (fibreEnergy (r : ℂ) (WithLp.toLp 2 (c, s)) (WithLp.toLp 2 (x, 0))).re =
      (1 / 2 : ℝ) * r ^ 2 *
        ((∫ η, Real.cos (r * RF.incl u η) * RF.incl x η * ‖1 - common u η‖ ^ 2 ∂ν) +
          ∫ q, Real.cos (r * RF.incl u q.1) * RF.incl x q.1 * ‖occ u q‖ ^ 2 ∂νs) := by
  set uf := ⇑(RF.incl u) with huf
  set xf := ⇑(RF.incl x) with hxf
  have hum : Measurable uf := (Lp.stronglyMeasurable _).measurable
  have hxm : Measurable xf := (Lp.stronglyMeasurable _).measurable
  set p : CD := WithLp.toLp 2 (c, s) with hp
  set J : CD := WithLp.toLp 2 (x, 0) with hJ
  have hp1 : p.ofLp.1 = c := rfl
  have hp2 : p.ofLp.2 = s := rfl
  have hJ1 : J.ofLp.1 = x := rfl
  have hJ2 : J.ofLp.2 = 0 := rfl
  have z1 : ⇑(RF.incl (0 : D)) =ᵐ[ν] 0 := by rw [map_zero]; exact Lp.coeFn_zero _ _ _
  have z2 : ⇑(common (0 : D)) =ᵐ[ν] 0 := by rw [map_zero]; exact Lp.coeFn_zero _ _ _
  have z3 : ⇑(occ (0 : D)) =ᵐ[νs] 0 := by rw [map_zero]; exact Lp.coeFn_zero _ _ _
  -- the product test and the Poisson identity
  have hsb : ∀ᵐ η ∂ν, |RF.incl s η| ≤ 1 := by
    filter_upwards [s1] with η h; rw [h]; exact Real.abs_sin_le_one _
  obtain ⟨w, -, w2, w3⟩ := staticClock_product hsb hx
  have hpois := hu.2 w
  have hforce := Ginibre.Dyn.RelativeForm.force_pairing 1 w
  have hpin := Ginibre.Dyn.RelativeForm.relativePin.2 u w
  have e1 : RF.energy u w = Ginibre.Dyn.RelativeForm.relativeForm.energy u w := rfl
  have e2 : inner ℝ (force 1) (RF.incl w) = inner ℝ (Ginibre.Dyn.RelativeForm.forceLp 1)
      (Ginibre.Dyn.RelativeForm.relativeForm.incl w) := rfl
  rw [e1, e2, hforce] at hpois
  change 2 * Ginibre.Dyn.RelativeForm.relativeForm.energy u w =
    inner ℝ (common u) (common w) + inner ℝ (occ u) (occ w) at hpin
  -- pointwise forms of the three pairings
  obtain ⟨P1, hP1⟩ : ∃ f : Conf → ℝ, f = fun η => Real.sin (r * uf η) *
      inner ℝ (common u η) (common x η) + r * xf η * Real.cos (r * uf η) * ‖common u η‖ ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ f : Conf × ℂ → ℝ, f = fun q => Real.sin (r * uf q.1) *
      inner ℝ (occ u q) (occ x q) + r * xf q.1 * Real.cos (r * uf q.1) * ‖occ u q‖ ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ f : Conf → ℝ, f = fun η => Real.sin (r * uf η) * (common x η).re +
      r * xf η * Real.cos (r * uf η) * (common u η).re := ⟨_, rfl⟩
  have eP1 : (fun η => inner ℝ (common u η) (common w η)) =ᵐ[ν] P1 := by
    filter_upwards [w2, s1, s2] with η h h1 h2
    rw [h, h1, h2, hP1]
    simp only
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have eP2 : (fun q => inner ℝ (occ u q) (occ w q)) =ᵐ[νs] P2 := by
    filter_upwards [w3, staticClock_ae_fst s1, s3] with q h h1 h2
    rw [h, h1, h2, hP2]
    simp only
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have eQ : (fun η => inner ℝ (Lp.const 2 ν (1 : ℂ) η) (common w η)) =ᵐ[ν] Q := by
    filter_upwards [w2, s1, s2, Lp.coeFn_const (p := 2) (μ := ν) (1 : ℂ)] with η h h1 h2 h3
    rw [h, h1, h2, hQ, h3, Function.const_apply]
    simp only [inner_add_right, cl_rinner, Complex.one_re,
      Complex.one_im, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have iP1 : Integrable P1 ν :=
    (L2.integrable_inner (𝕜 := ℝ) (common u) (common w)).congr eP1
  have iP2 : Integrable P2 νs :=
    (L2.integrable_inner (𝕜 := ℝ) (occ u) (occ w)).congr eP2
  have iQ : Integrable Q ν :=
    (L2.integrable_inner (𝕜 := ℝ) (Lp.const 2 ν (1 : ℂ)) (common w)).congr eQ
  have hIP : (∫ η, P1 η ∂ν) + ∫ q, P2 q ∂νs = ∫ η, Q η ∂ν := by
    rw [← integral_congr_ae eP1, ← integral_congr_ae eP2, ← integral_congr_ae eQ,
      ← L2.inner_def, ← L2.inner_def, ← L2.inner_def]
    linarith
  -- the two remainder weights
  obtain ⟨k1, hk1⟩ : ∃ f : Conf → ℝ,
      f = fun η => Real.cos (r * uf η) * xf η * ‖1 - common u η‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ f : Conf × ℂ → ℝ,
      f = fun q => Real.cos (r * uf q.1) * xf q.1 * ‖occ u q‖ ^ 2 := ⟨_, rfl⟩
  have hm1 : Integrable (fun η => ‖1 - common u η‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm ((memLp_const (1 : ℂ)).sub
      (Lp.memLp (common u))).aestronglyMeasurable).1 ((memLp_const (1 : ℂ)).sub
      (Lp.memLp (common u)))
  have ik1 : Integrable k1 ν := by
    rw [hk1]
    refine cl_bdd_mul_ae hm1 ((Real.continuous_cos.measurable.comp
      (hum.const_mul r)).mul hxm).aestronglyMeasurable (B := B) ?_
    filter_upwards [hx] with η h
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |Real.cos (r * uf η)| * |xf η| ≤ 1 * B :=
          mul_le_mul (Real.abs_cos_le_one _) h (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  have ik2 : Integrable k2 νs := by
    rw [hk2]
    refine cl_bdd_mul_ae (sc_sq_integrable (occ u)) ((Real.continuous_cos.measurable.comp
      ((hum.comp measurable_fst).const_mul r)).mul (hxm.comp measurable_fst)).aestronglyMeasurable
      (B := B) ?_
    filter_upwards [staticClock_ae_fst hx] with q h
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |Real.cos (r * uf q.1)| * |xf q.1| ≤ 1 * B :=
          mul_le_mul (Real.abs_cos_le_one _) h (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  -- the fibre energy as two real integrals
  have hTi : Integrable (fun η => inner ℂ (tagC (r : ℂ) p η) (tagC (r : ℂ) J η)) ν :=
    (L2.integrable_inner (𝕜 := ℂ) (tagLp (r : ℂ) p) (tagLp (r : ℂ) J)).congr (by
      filter_upwards [tagLp_ae (r : ℂ) p, tagLp_ae (r : ℂ) J] with η h1 h2
      rw [h1, h2])
  have hOi : Integrable (fun q => inner ℂ (occC p q) (occC J q)) νs :=
    (L2.integrable_inner (𝕜 := ℂ) (packLp νs (occ c, occ s))
      (packLp νs (occ x, occ (0 : D)))).congr (by
      filter_upwards [packLp_ae νs (occ c) (occ s), packLp_ae νs (occ x) (occ (0 : D))]
        with q h1 h2
      rw [h1, h2]
      rfl)
  have eT : (fun η => (inner ℂ (tagC (r : ℂ) p η) (tagC (r : ℂ) J η)).re) =ᵐ[ν]
      fun η => r * Q η - r * P1 η + r ^ 2 * k1 η := by
    filter_upwards [c1, c2, s1, s2, z1, z2] with η h1 h2 h3 h4 h5 h6
    simp only [tagC, valueC, hp1, hp2, hJ1, hJ2, h1, h2, h3, h4, h5, h6, Pi.zero_apply]
    rw [cl_tag_point, hQ, hP1, hk1]
    simp only [Complex.sq_norm, Complex.normSq_apply, cl_rinner, Complex.sub_re,
      Complex.one_re, Complex.sub_im, Complex.one_im]
    ring
  have eO : (fun q => (inner ℂ (occC p q) (occC J q)).re) =ᵐ[νs]
      fun q => -(r * P2 q) + r ^ 2 * k2 q := by
    filter_upwards [c3, s3, z3] with q h1 h2 h3
    simp only [occC, hp1, hp2, hJ1, hJ2, h1, h2, h3, Pi.zero_apply]
    rw [cl_occ_point, hP2, hk2]
    ring
  unfold fibreEnergy
  have hre1 : (∫ η, inner ℂ (tagC (r : ℂ) p η) (tagC (r : ℂ) J η) ∂ν).re =
      ∫ η, (inner ℂ (tagC (r : ℂ) p η) (tagC (r : ℂ) J η)).re ∂ν := by
    simpa using (integral_re hTi).symm
  have hre2 : (∫ q, inner ℂ (occC p q) (occC J q) ∂νs).re =
      ∫ q, (inner ℂ (occC p q) (occC J q)).re ∂νs := by
    simpa using (integral_re hOi).symm
  rw [Complex.mul_re, Complex.add_re, Complex.add_im, hre1, hre2, integral_congr_ae eT,
    integral_congr_ae eO]
  rw [integral_add (f := fun a => r * Q a - r * P1 a) (g := fun a => r ^ 2 * k1 a)
      ((iQ.const_mul r).sub (iP1.const_mul r)) (ik1.const_mul _),
    integral_sub (f := fun a => r * Q a) (g := fun a => r * P1 a)
      (iQ.const_mul r) (iP1.const_mul r),
    integral_add (f := fun a => -(r * P2 a)) (g := fun a => r ^ 2 * k2 a)
      (iP2.const_mul r).neg (ik2.const_mul _),
    integral_neg, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hk1' : (∫ η, Real.cos (r * uf η) * xf η * ‖1 - common u η‖ ^ 2 ∂ν) = ∫ η, k1 η ∂ν := by
    rw [hk1]
  have hk2' : (∫ q, Real.cos (r * uf q.1) * xf q.1 * ‖occ u q‖ ^ 2 ∂νs) = ∫ q, k2 q ∂νs := by
    rw [hk2]
  rw [hk1', hk2']
  have h12 : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  have h12' : ((1 / 2 : ℂ)).im = 0 := by norm_num
  rw [h12, h12', zero_mul, sub_zero]
  linear_combination (-(1 / 2) * r) * hIP


/-- The phase/jet setup shared by the quartic and clock arguments. -/
private theorem cl_setup (hP5 : P5Intrinsic) {L : ModeData} {u : D} (hF2 : F2 L u)
    {u₂ : D} (hsq : SquarePin u u₂) :
    ∃ c s : ℝ → D,
      (∀ r : ℝ, ⇑(RF.incl (c r)) =ᵐ[ν] fun η => Real.cos (r * RF.incl u η)) ∧
      (∀ r : ℝ, ⇑(common (c r)) =ᵐ[ν]
        fun η => (-(r * Real.sin (r * RF.incl u η))) • common u η) ∧
      (∀ r : ℝ, ⇑(occ (c r)) =ᵐ[νs]
        fun p => (-(r * Real.sin (r * RF.incl u p.1))) • occ u p) ∧
      (∀ r : ℝ, ⇑(RF.incl (s r)) =ᵐ[ν] fun η => Real.sin (r * RF.incl u η)) ∧
      (∀ r : ℝ, ⇑(common (s r)) =ᵐ[ν] fun η => (r * Real.cos (r * RF.incl u η)) • common u η) ∧
      (∀ r : ℝ, ⇑(occ (s r)) =ᵐ[νs] fun p => (r * Real.cos (r * RF.incl u p.1)) • occ u p) ∧
      Tendsto (fun r : ℝ => ‖((WithLp.toLp 2 (c r, s r) : CD) - L.vec r) +
        (r ^ 2) • (WithLp.toLp 2 (L.quadratic + (1 / 2 : ℝ) • u₂, (0 : D)) : CD)‖ / r ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨hu, hR, -, heig, -, ⟨B, -, hT⟩, one, hone, hjet⟩ := hF2
  set q := L.quadratic with hq
  set h := q + (1 / 2 : ℝ) • u₂ with hh
  have hone_eq : one = modeOne := RF.injective (hone.trans modeOne_value.symm)
  have hco : common one = 0 := by rw [hone_eq]; exact modeOne_common
  have hoo : occ one = 0 := by rw [hone_eq]; exact modeOne_occ
  choose c s c1 c2 c3 s1 s2 s3 using qc_trig u
  obtain ⟨C, hC⟩ := qc_remainder hP5 hu hsq hone hco hoo
  let p : ℝ → CD := fun r => WithLp.toLp 2 (c r, s r)
  let H : CD := WithLp.toLp 2 (h, 0)
  let J : ℝ → CD := fun r => WithLp.toLp 2 (one + (r ^ 2 : ℝ) • q, r • u)
  let A : ℝ → CD := fun r => WithLp.toLp 2 (c r - one + (r ^ 2 / 2) • u₂, s r - r • u)
  have hsplit (r : ℝ) : p r - L.vec r + (r ^ 2) • H = A r - (L.vec r - J r) := by
    have key : p r + (r ^ 2) • H = A r + J r := by
      apply WithLp.ofLp_injective
      simp only [p, H, A, J, WithLp.ofLp_add, WithLp.ofLp_smul,
        Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, hh]
      refine Prod.ext ?_ ?_
      · simp only
        module
      · simp only
        abel
    calc p r - L.vec r + (r ^ 2) • H = (p r + (r ^ 2) • H) - L.vec r := by abel
      _ = (A r + J r) - L.vec r := by rw [key]
      _ = A r - (L.vec r - J r) := by abel
  have hC0 : 0 ≤ C := by
    have := hC 1 (by simp) (c 1) (s 1) (c1 1) (c2 1) (c3 1) (s1 1) (s2 1) (s3 1)
    simp only [one_pow, mul_one] at this
    exact (sq_nonneg _).trans this
  have hAr : Tendsto (fun r : ℝ => ‖A r‖ / r ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hlim : Tendsto (fun r : ℝ => Real.sqrt C * |r|) (𝓝[≠] 0) (𝓝 0) := by
      have := ((continuous_abs.tendsto (0 : ℝ)).const_mul (Real.sqrt C)).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_ hlim
    filter_upwards [qc_eventually 1 one_pos] with r hrr
    obtain ⟨hr0, -, hr1⟩ := hrr
    have hb := hC r hr1 (c r) (s r) (c1 r) (c2 r) (c3 r) (s1 r) (s2 r) (s3 r)
    have hr2 : 0 < r ^ 2 := by positivity
    have hn : ‖A r‖ ≤ Real.sqrt C * |r| ^ 3 := by
      rw [← Real.sqrt_sq (norm_nonneg (A r))]
      have e : Real.sqrt C * |r| ^ 3 = Real.sqrt (C * r ^ 6) := by
        rw [Real.sqrt_mul hC0, show r ^ 6 = (|r| ^ 3) ^ 2 by
          rw [← pow_mul]; exact (qc_abs_even r 3).symm,
          Real.sqrt_sq (pow_nonneg (abs_nonneg r) 3)]
      rw [e]
      exact Real.sqrt_le_sqrt hb
    rw [div_le_iff₀ hr2]
    calc ‖A r‖ ≤ Real.sqrt C * |r| ^ 3 := hn
      _ = Real.sqrt C * |r| * r ^ 2 := by rw [← sq_abs r]; ring
  have he : Tendsto (fun r : ℝ => ‖(p r - L.vec r) + (r ^ 2) • H‖ / r ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hsum := hAr.add hjet
    rw [add_zero] at hsum
    refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_ hsum
    filter_upwards [qc_eventually 1 one_pos] with r hrr
    obtain ⟨hr0, -, -⟩ := hrr
    rw [hsplit r, ← add_div]
    exact div_le_div_of_nonneg_right (norm_sub_le _ _) (sq_nonneg r)
  exact ⟨c, s, c1, c2, c3, s1, s2, s3, he⟩

/-- The eigenvalue of an `F2` mode vanishes at `0` and has `d/2` as second-order
coefficient on the real line. -/
private theorem cl_eigen_limits {L : ModeData} {u : D} (hF2 : F2 L u) :
    Tendsto (fun r : ℝ => L.eigenvalue (r : ℂ)) (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ => L.eigenvalue (r : ℂ) / r ^ 2) (𝓝[≠] 0) (𝓝 (d / 2)) := by
  obtain ⟨-, hR, -, -, -, ⟨B, -, hT⟩, -⟩ := hF2
  have hTr : ∀ r : ℝ, |r| < L.frequencyRadius →
      |L.eigenvalue (r : ℂ) - (d * r ^ 2 / 2 - L.K * r ^ 4 + L.l₆ * r ^ 6)| ≤ B * r ^ 8 := by
    intro r hr
    have h0 := (hT (r : ℂ) (by rwa [Complex.norm_real, Real.norm_eq_abs])).1
    simp only [Complex.norm_real, Real.norm_eq_abs] at h0
    rwa [sq_abs, show |r| ^ 4 = r ^ 4 from qc_abs_even r 2,
      show |r| ^ 6 = r ^ 6 from qc_abs_even r 3, show |r| ^ 8 = r ^ 8 from qc_abs_even r 4] at h0
  have hev := qc_eventually L.frequencyRadius hR
  constructor
  · have hc1 : Continuous fun r : ℝ => d * r ^ 2 / 2 - L.K * r ^ 4 + L.l₆ * r ^ 6 - B * r ^ 8 := by
      fun_prop
    have hc2 : Continuous fun r : ℝ => d * r ^ 2 / 2 - L.K * r ^ 4 + L.l₆ * r ^ 6 + B * r ^ 8 := by
      fun_prop
    have lo : Tendsto (fun r : ℝ => d * r ^ 2 / 2 - L.K * r ^ 4 + L.l₆ * r ^ 6 - B * r ^ 8)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hc1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have up : Tendsto (fun r : ℝ => d * r ^ 2 / 2 - L.K * r ^ 4 + L.l₆ * r ^ 6 + B * r ^ 8)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hc2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
    · filter_upwards [hev] with r hrr
      have := (abs_le.1 (hTr r hrr.2.1)).1
      linarith
    · filter_upwards [hev] with r hrr
      have := (abs_le.1 (hTr r hrr.2.1)).2
      linarith
  · have hc1 : Continuous fun r : ℝ => d / 2 - L.K * r ^ 2 + L.l₆ * r ^ 4 - B * r ^ 6 := by
      fun_prop
    have hc2 : Continuous fun r : ℝ => d / 2 - L.K * r ^ 2 + L.l₆ * r ^ 4 + B * r ^ 6 := by
      fun_prop
    have lo : Tendsto (fun r : ℝ => d / 2 - L.K * r ^ 2 + L.l₆ * r ^ 4 - B * r ^ 6) (𝓝[≠] 0)
        (𝓝 (d / 2)) := by
      simpa using (hc1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have up : Tendsto (fun r : ℝ => d / 2 - L.K * r ^ 2 + L.l₆ * r ^ 4 + B * r ^ 6) (𝓝[≠] 0)
        (𝓝 (d / 2)) := by
      simpa using (hc2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
    · filter_upwards [hev] with r hrr
      obtain ⟨hr0, hr, -⟩ := hrr
      have h2 : 0 < r ^ 2 := by positivity
      have := (abs_le.1 (hTr r hr)).1
      rw [le_div_iff₀ h2]
      nlinarith
    · filter_upwards [hev] with r hrr
      obtain ⟨hr0, hr, -⟩ := hrr
      have h2 : 0 < r ^ 2 := by positivity
      have := (abs_le.1 (hTr r hr)).2
      rw [div_le_iff₀ h2]
      nlinarith
/-- Signed occurrence disintegration against a bounded weight. -/
private theorem cl_occ_signed (u : D) {x : D} {Bx : ℝ} (hx : ∀ᵐ η ∂ν, |RF.incl x η| ≤ Bx) :
    (∫ q, RF.incl x q.1 * ‖occ u q‖ ^ 2 ∂νs) = ∫ η, RF.incl x η * (occEnergy u η).toReal ∂ν := by
  have hxm : Measurable (⇑(RF.incl x)) := (Lp.stronglyMeasurable _).measurable
  have hom : Measurable fun q : Conf × ℂ => occ u q := (Lp.stronglyMeasurable _).measurable
  have hint : Integrable (fun q : Conf × ℂ => RF.incl x q.1 * ‖occ u q‖ ^ 2) νs :=
    cl_bdd_mul_ae (sc_sq_integrable (occ u)) (hxm.comp measurable_fst).aestronglyMeasurable
      (B := Bx) ((staticClock_ae_fst hx).mono fun q h => by rwa [Real.norm_eq_abs])
  change (∫ q, RF.incl x q.1 * ‖occ u q‖ ^ 2 ∂(GinibrePalm.palmLaw.compProd
    Ginibre.ConfSpace.Campbell.confKernel)) = _
  rw [Measure.integral_compProd hint]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  change ∫ z, RF.incl x η * ‖occ u (η, z)‖ ^ 2 ∂(Ginibre.ConfSpace.Campbell.confKernel η) = _
  rw [integral_const_mul, integral_eq_lintegral_of_nonneg_ae
    (f := fun z => ‖occ u (η, z)‖ ^ 2) (Eventually.of_forall fun z => sq_nonneg _)
    ((hom.comp measurable_prodMk_left).norm.pow_const 2).aestronglyMeasurable]
  rfl


private theorem cl_dct (u x : D) {Bx : ℝ} (hx : ∀ᵐ η ∂ν, |RF.incl x η| ≤ Bx) :
    Tendsto (fun r : ℝ => ∫ η, Real.cos (r * RF.incl u η) * RF.incl x η *
      ‖1 - common u η‖ ^ 2 ∂ν) (𝓝[≠] 0) (𝓝 (∫ η, RF.incl x η * ‖1 - common u η‖ ^ 2 ∂ν)) ∧
    Tendsto (fun r : ℝ => ∫ q, Real.cos (r * RF.incl u q.1) * RF.incl x q.1 *
      ‖occ u q‖ ^ 2 ∂νs) (𝓝[≠] 0) (𝓝 (∫ q, RF.incl x q.1 * ‖occ u q‖ ^ 2 ∂νs)) ∧
    Tendsto (fun r : ℝ => ∫ η, Real.cos (r * RF.incl u η) * RF.incl x η ∂ν)
      (𝓝[≠] 0) (𝓝 (∫ η, RF.incl x η ∂ν)) := by
  have hum : Measurable (⇑(RF.incl u)) := (Lp.stronglyMeasurable _).measurable
  have hxm : Measurable (⇑(RF.incl x)) := (Lp.stronglyMeasurable _).measurable
  have hm1 : Integrable (fun η => ‖1 - common u η‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm ((memLp_const (1 : ℂ)).sub
      (Lp.memLp (common u))).aestronglyMeasurable).1 ((memLp_const (1 : ℂ)).sub
      (Lp.memLp (common u)))
  have hcosT (y : ℝ) : Tendsto (fun r : ℝ => Real.cos (r * y)) (𝓝[≠] 0) (𝓝 1) := by
    have : Continuous fun r : ℝ => Real.cos (r * y) := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  -- the three explicit limits
  have hΦ1 : Tendsto (fun r : ℝ => ∫ η, Real.cos (r * RF.incl u η) * RF.incl x η *
      ‖1 - common u η‖ ^ 2 ∂ν) (𝓝[≠] 0) (𝓝 (∫ η, RF.incl x η * ‖1 - common u η‖ ^ 2 ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun η => Bx * ‖1 - common u η‖ ^ 2) (Eventually.of_forall fun r =>
        ((Real.continuous_cos.measurable.comp (hum.const_mul r)).mul hxm).aestronglyMeasurable.mul
          hm1.aestronglyMeasurable) (Eventually.of_forall fun r => ?_) (hm1.const_mul Bx) ?_
    · filter_upwards [hx] with η h
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖1 - common u η‖)]
      calc |Real.cos (r * RF.incl u η)| * |RF.incl x η| * ‖1 - common u η‖ ^ 2 ≤
          1 * Bx * ‖1 - common u η‖ ^ 2 := by
            gcongr
            exact Real.abs_cos_le_one _
        _ = _ := by ring
    · exact Eventually.of_forall fun η => by
        simpa using ((hcosT (RF.incl u η)).mul_const (RF.incl x η)).mul_const
          (‖1 - common u η‖ ^ 2)
  have hΦ2 : Tendsto (fun r : ℝ => ∫ q, Real.cos (r * RF.incl u q.1) * RF.incl x q.1 *
      ‖occ u q‖ ^ 2 ∂νs) (𝓝[≠] 0) (𝓝 (∫ q, RF.incl x q.1 * ‖occ u q‖ ^ 2 ∂νs)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun q => Bx * ‖occ u q‖ ^ 2) (Eventually.of_forall fun r =>
        ((Real.continuous_cos.measurable.comp ((hum.comp measurable_fst).const_mul r)).mul
          (hxm.comp measurable_fst)).aestronglyMeasurable.mul
          (sc_sq_integrable (occ u)).aestronglyMeasurable)
      (Eventually.of_forall fun r => ?_) ((sc_sq_integrable (occ u)).const_mul Bx) ?_
    · filter_upwards [staticClock_ae_fst hx] with q h
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖occ u q‖)]
      calc |Real.cos (r * RF.incl u q.1)| * |RF.incl x q.1| * ‖occ u q‖ ^ 2 ≤
          1 * Bx * ‖occ u q‖ ^ 2 := by
            gcongr
            exact Real.abs_cos_le_one _
        _ = _ := by ring
    · exact Eventually.of_forall fun q => by
        simpa using ((hcosT (RF.incl u q.1)).mul_const (RF.incl x q.1)).mul_const
          (‖occ u q‖ ^ 2)
  have hIc : Tendsto (fun r : ℝ => ∫ η, Real.cos (r * RF.incl u η) * RF.incl x η ∂ν)
      (𝓝[≠] 0) (𝓝 (∫ η, RF.incl x η ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => Bx)
      (Eventually.of_forall fun r =>
        ((Real.continuous_cos.measurable.comp (hum.const_mul r)).mul hxm).aestronglyMeasurable)
      (Eventually.of_forall fun r => ?_) (integrable_const Bx) ?_
    · filter_upwards [hx] with η h
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |Real.cos (r * RF.incl u η)| * |RF.incl x η| ≤ 1 * Bx :=
            mul_le_mul (Real.abs_cos_le_one _) h (abs_nonneg _) zero_le_one
        _ = Bx := one_mul _
    · exact Eventually.of_forall fun η => by
        simpa using (hcosT (RF.incl u η)).mul_const (RF.incl x η)
  exact ⟨hΦ1, hΦ2, hIc⟩

private theorem cl_identify {u : D} (hu : Poisson 1 u) {L : ModeData}
    (heig : ∀ k : ℂ, ‖k‖ < L.frequencyRadius →
      (∫ η, valueC (L.vec k) η ∂ν) = 1 ∧
      ∀ j : CD, fibreEnergy k j (L.vec k) =
        (L.eigenvalue k : ℂ) * inner ℂ (inclC j) (inclC (L.vec k)))
    (hR : 0 < L.frequencyRadius) {c s : ℝ → D}
    (c1 : ∀ r : ℝ, ⇑(RF.incl (c r)) =ᵐ[ν] fun η => Real.cos (r * RF.incl u η))
    (c2 : ∀ r : ℝ, ⇑(common (c r)) =ᵐ[ν]
      fun η => (-(r * Real.sin (r * RF.incl u η))) • common u η)
    (c3 : ∀ r : ℝ, ⇑(occ (c r)) =ᵐ[νs]
      fun p => (-(r * Real.sin (r * RF.incl u p.1))) • occ u p)
    (s1 : ∀ r : ℝ, ⇑(RF.incl (s r)) =ᵐ[ν] fun η => Real.sin (r * RF.incl u η))
    (s2 : ∀ r : ℝ, ⇑(common (s r)) =ᵐ[ν] fun η => (r * Real.cos (r * RF.incl u η)) • common u η)
    (s3 : ∀ r : ℝ, ⇑(occ (s r)) =ᵐ[νs] fun p => (r * Real.cos (r * RF.incl u p.1)) • occ u p)
    {x : D} {Bx : ℝ} (hx : ∀ᵐ η ∂ν, |RF.incl x η| ≤ Bx) :
    (fun r : ℝ => ((fibreEnergy (r : ℂ) ((WithLp.toLp 2 (c r, s r) : CD) - L.vec r)
        (WithLp.toLp 2 (x, 0))).re - L.eigenvalue (r : ℂ) *
        (inner ℂ (inclC ((WithLp.toLp 2 (c r, s r) : CD) - L.vec r))
          (inclC (WithLp.toLp 2 (x, 0)))).re) / r ^ 2) =ᶠ[𝓝[≠] 0]
    fun r : ℝ => (1 / 2 : ℝ) * ((∫ η, Real.cos (r * RF.incl u η) *
      RF.incl x η * ‖1 - common u η‖ ^ 2 ∂ν) + ∫ q, Real.cos (r * RF.incl u q.1) *
      RF.incl x q.1 * ‖occ u q‖ ^ 2 ∂νs) - L.eigenvalue (r : ℂ) / r ^ 2 *
      ∫ η, Real.cos (r * RF.incl u η) * RF.incl x η ∂ν := by
  have z1 : ⇑(RF.incl (0 : D)) =ᵐ[ν] 0 := by rw [map_zero]; exact Lp.coeFn_zero _ _ _
  let p : ℝ → CD := fun r => WithLp.toLp 2 (c r, s r)
  let Jt : CD := WithLp.toLp 2 (x, 0)
  filter_upwards [qc_eventually L.frequencyRadius hR] with r hrr
  obtain ⟨hr0, hr, -⟩ := hrr
  have hrc : ‖(r : ℂ)‖ < L.frequencyRadius := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hb : (fibreEnergy (r : ℂ) (L.vec (r : ℂ)) Jt).re = L.eigenvalue (r : ℂ) *
      (inner ℂ (inclC (L.vec (r : ℂ))) (inclC Jt)).re := cl_bil_eigen (heig (r : ℂ) hrc).2 Jt
  have hf : (fibreEnergy (r : ℂ) (p r) Jt).re = (1 / 2 : ℝ) * r ^ 2 *
      ((∫ η, Real.cos (r * RF.incl u η) * RF.incl x η * ‖1 - common u η‖ ^ 2 ∂ν) +
        ∫ q, Real.cos (r * RF.incl u q.1) * RF.incl x q.1 * ‖occ u q‖ ^ 2 ∂νs) :=
    cl_fibre_phase_test hu r (c1 r) (c2 r) (c3 r) (s1 r) (s2 r) (s3 r) hx
  have hI : (inner ℂ (inclC (p r)) (inclC Jt)).re =
      ∫ η, Real.cos (r * RF.incl u η) * RF.incl x η ∂ν := by
    rw [L2.inner_def]
    have hre : (∫ η, inner ℂ (inclC (p r) η) (inclC Jt η) ∂ν).re =
        ∫ η, (inner ℂ (inclC (p r) η) (inclC Jt η)).re ∂ν := by
      simpa using (integral_re (L2.integrable_inner (𝕜 := ℂ) (inclC (p r)) (inclC Jt))).symm
    rw [hre]
    refine integral_congr_ae ?_
    filter_upwards [inclC_ae (p r), inclC_ae Jt, c1 r, s1 r, z1] with η h1 h2 h3 h4 h5
    rw [h1, h2]
    simp only [valueC, p, Jt, h3, h4, h5, Pi.zero_apply]
    exact cl_value_point _ _ _
  have hsubI : inclC (p r - L.vec r) = inclC (p r) - inclC (L.vec r) :=
    map_sub inclFieldCLM (p r) (L.vec r)
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have e1 : (fibreEnergy (r : ℂ) (p r - L.vec r) Jt).re =
      (fibreEnergy (r : ℂ) (p r) Jt).re - (fibreEnergy (r : ℂ) (L.vec r) Jt).re := by
    rw [cl_sub_left, Complex.sub_re]
  have e2 : (inner ℂ (inclC (p r - L.vec r)) (inclC Jt)).re =
      (inner ℂ (inclC (p r)) (inclC Jt)).re - (inner ℂ (inclC (L.vec r)) (inclC Jt)).re := by
    rw [hsubI, inner_sub_left, Complex.sub_re]
  have key : (fibreEnergy (r : ℂ) (p r - L.vec r) Jt).re -
      L.eigenvalue (r : ℂ) * (inner ℂ (inclC (p r - L.vec r)) (inclC Jt)).re =
      (1 / 2 : ℝ) * r ^ 2 *
        ((∫ η, Real.cos (r * RF.incl u η) * RF.incl x η * ‖1 - common u η‖ ^ 2 ∂ν) +
          ∫ q, Real.cos (r * RF.incl u q.1) * RF.incl x q.1 * ‖occ u q‖ ^ 2 ∂νs) -
        L.eigenvalue (r : ℂ) * ∫ η, Real.cos (r * RF.incl u η) * RF.incl x η ∂ν := by
    rw [e1, e2, hb, hf, hI]
    ring
  refine (congrArg (· / r ^ 2) key).trans ?_
  field_simp

/-- **The weak static clock identity** at every `F2` mode, against bounded tests:
`2 E(h, j) = -ν[(Γ_rate - d) j]` with `h = v + u²/2`. -/
theorem staticClock_clock (hP5 : P5Intrinsic) {L : ModeData} {u : D} (hF2 : F2 L u)
    {u₂ : D} (hsq : SquarePin u u₂) (x : D) (hxB : ∃ Bx : ℝ, ∀ᵐ η ∂ν, |RF.incl x η| ≤ Bx) :
    2 * RF.energy (L.quadratic + (1 / 2 : ℝ) • u₂) x =
      -(∫ η, (rateDensity 1 u η - d) * RF.incl x η ∂ν) := by
  obtain ⟨Bx, hx⟩ := hxB
  obtain ⟨c, s, c1, c2, c3, s1, s2, s3, he⟩ := cl_setup hP5 hF2 hsq
  obtain ⟨hl, hl2⟩ := cl_eigen_limits hF2
  have hu := hF2.1
  set h := L.quadratic + (1 / 2 : ℝ) • u₂ with hh
  have hum : Measurable (⇑(RF.incl u)) := (Lp.stronglyMeasurable _).measurable
  have hxm : Measurable (⇑(RF.incl x)) := (Lp.stronglyMeasurable _).measurable
  have hA := cl_limit (g := fun r => (WithLp.toLp 2 (c r, s r) : CD) - L.vec r)
    (H := WithLp.toLp 2 (h, 0)) (J := WithLp.toLp 2 (x, 0)) he hl
  have hH : (fibreEnergy 0 (WithLp.toLp 2 (h, 0)) (WithLp.toLp 2 (x, 0))).re = RF.energy h x := by
    rw [fibreEnergy_zero]
    simp
  rw [hH] at hA
  obtain ⟨hΦ1, hΦ2, hIc⟩ := cl_dct u x hx
  have hM := ((hΦ1.add hΦ2).const_mul (1 / 2 : ℝ)).sub (hl2.mul hIc)
  have hA' := hA.congr' (cl_identify hu hF2.2.2.2.1 hF2.2.1 c1 c2 c3 s1 s2 s3 hx)
  have hlim := tendsto_nhds_unique hA' hM
  have hxi : Integrable (⇑(RF.incl x)) ν := (Lp.memLp (RF.incl x)).integrable (by norm_num)
  have hm1 : Integrable (fun η => ‖1 - common u η‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm ((memLp_const (1 : ℂ)).sub
      (Lp.memLp (common u))).aestronglyMeasurable).1 ((memLp_const (1 : ℂ)).sub
      (Lp.memLp (common u)))
  -- back to the rate density
  have hocc := cl_occ_signed u hx
  have hoI : Integrable (fun η => (occEnergy u η).toReal) ν := by
    have hocc1 := staticClock_occ_lintegral u (W := fun _ => 1) measurable_const
    simp only [one_mul] at hocc1
    have hof : (∫⁻ η, occEnergy u η ∂ν) < ⊤ := by
      rw [← hocc1]; exact (sc_sq_integrable (occ u)).lintegral_lt_top
    refine sc_int_of_lintegral
      ((staticClock_measurable_occEnergy u).ennreal_toReal).aestronglyMeasurable
      (fun η => ENNReal.toReal_nonneg) ?_
    exact (lintegral_mono fun η => ENNReal.ofReal_toReal_le).trans_lt hof
  have i1 : Integrable (fun η => RF.incl x η * ‖1 - common u η‖ ^ 2) ν :=
    cl_bdd_mul_ae hm1 hxm.aestronglyMeasurable (hx.mono fun η h => by rwa [Real.norm_eq_abs])
  have i2 : Integrable (fun η => RF.incl x η * (occEnergy u η).toReal) ν :=
    cl_bdd_mul_ae hoI hxm.aestronglyMeasurable (hx.mono fun η h => by rwa [Real.norm_eq_abs])
  have hsplitI : (∫ η, (rateDensity 1 u η - d) * RF.incl x η ∂ν) =
      (∫ η, RF.incl x η * ‖1 - common u η‖ ^ 2 ∂ν) +
        (∫ η, RF.incl x η * (occEnergy u η).toReal ∂ν) - d * ∫ η, RF.incl x η ∂ν := by
    have e : (fun η => (rateDensity 1 u η - d) * RF.incl x η) = fun η =>
        (RF.incl x η * ‖1 - common u η‖ ^ 2 + RF.incl x η * (occEnergy u η).toReal) -
          d * RF.incl x η := by
      funext η
      simp only [rateDensity]
      ring
    rw [e, integral_sub (f := fun η => RF.incl x η * ‖1 - common u η‖ ^ 2 +
        RF.incl x η * (occEnergy u η).toReal) (g := fun η => d * RF.incl x η)
        (i1.add i2) (hxi.const_mul d),
      integral_add (f := fun η => RF.incl x η * ‖1 - common u η‖ ^ 2)
        (g := fun η => RF.incl x η * (occEnergy u η).toReal) i1 i2, integral_const_mul]
  rw [hsplitI, ← hocc]
  linarith



end Clock

/-! ## `CoefficientPin` at the actual branch, and the remaining clock identity -/

/-- At every `F2` mode, with the square slot of the Poisson corrector, the full
`CoefficientPin` holds for `h = v + u²/2`, together with `H2`. -/
theorem ginInf_coefficientPin_of_F2 (hP5 : P5Intrinsic) {L : ModeData} {u : D}
    (hF2 : F2 L u) :
    ∃ u₂ h : D, H2 u u₂ ∧ h = L.quadratic + (1 / 2 : ℝ) • u₂ ∧ L.K = RF.energy h h ∧
      CoefficientPin L u h := by
  obtain ⟨u₂, hH2⟩ := ginInf_H2_of_intrinsic hP5 hF2.1
  have hK := staticClock_quartic hP5 hF2 hH2.1
  exact ⟨u₂, _, hH2, rfl, hK, (ginInf_coefficientPin_iff_of_intrinsic hP5 hF2.1).2 hK⟩

/-- The actual tilted Ginibre branch (`tilted_F2_F3Real`) satisfies `H2` and the
full `CoefficientPin`, under the permitted `P5Intrinsic` only. -/
theorem ginInf_actualBranch_coefficientPin (hP5 : P5Intrinsic) :
    ∃ (L : ModeData) (u : D), F2 L u ∧ F3Real fibreData L ∧
      ∃ u₂ h : D, H2 u u₂ ∧ h = L.quadratic + (1 / 2 : ℝ) • u₂ ∧ L.K = RF.energy h h ∧
        CoefficientPin L u h := by
  obtain ⟨L, u, hF2, hF3⟩ := tilted_F2_F3Real hP5
  exact ⟨L, u, hF2, hF3, ginInf_coefficientPin_of_F2 hP5 hF2⟩

/-- The weak static clock identity against bounded tests, at every `F2` mode
and square slot (proved below as `ginInf_clockIdentity`). -/
def StaticClockIdentity : Prop :=
  P5Intrinsic → ∀ (L : ModeData) (u : D), F2 L u → ∀ u₂ : D, SquarePin u u₂ →
    ∀ j : D, (∃ B : ℝ, ∀ᵐ η ∂ν, |RF.incl j η| ≤ B) →
      2 * RF.energy (L.quadratic + (1 / 2 : ℝ) • u₂) j =
        -(∫ η, (rateDensity 1 u η - d) * RF.incl j η ∂ν)

/-- The clock identity is the only input of `StaticH3Target` beyond `H2` and the
quartic identity. -/
theorem staticH3Target_of_clockIdentity (hclock : StaticClockIdentity) : StaticH3Target := by
  intro hP5 L u hF2
  obtain ⟨u₂, hH2⟩ := ginInf_H2_of_intrinsic hP5 hF2.1
  exact ⟨u₂, _, rfl, hH2.1, staticClock_quartic hP5 hF2 hH2.1,
    hclock hP5 L u hF2 u₂ hH2.1⟩

/-- Assembly at one mode: `H2`, `H3Static` and `CoefficientPin` with one shared
square slot, from the clock identity. -/
theorem ginInf_staticAudit_of_clockIdentity (hP5 : P5Intrinsic)
    (hclock : StaticClockIdentity) {L : ModeData} {u : D} (hF2 : F2 L u) :
    ∃ u₂ h : D, H2 u u₂ ∧ H3Static L u u₂ h ∧ CoefficientPin L u h :=
  ginInf_staticAudit_of_targets hP5 ginInf_staticH2Target
    (staticH3Target_of_clockIdentity hclock) hF2


/-- The weak static clock identity holds (under the permitted `P5Intrinsic`). -/
theorem ginInf_clockIdentity : StaticClockIdentity :=
  fun hP5 _ _ hF2 _ hsq j hj => staticClock_clock hP5 hF2 hsq j hj

/-- The open Prop `StaticH3Target` of the previous delivery is now proved. -/
theorem ginInf_staticH3Target : StaticH3Target :=
  staticH3Target_of_clockIdentity ginInf_clockIdentity

/-- At every `F2` mode: `H2`, `H3Static` and the full `CoefficientPin` with one
shared square slot, under the permitted `P5Intrinsic` only. -/
theorem ginInf_staticAudit_of_F2 (hP5 : P5Intrinsic) {L : ModeData} {u : D} (hF2 : F2 L u) :
    ∃ u₂ h : D, H2 u u₂ ∧ H3Static L u u₂ h ∧ CoefficientPin L u h :=
  ginInf_staticAudit_of_targets hP5 ginInf_staticH2Target ginInf_staticH3Target hF2

/-- The static audit at the actual tilted Ginibre branch (`tilted_F2_F3Real`):
`F2`, `F3Real`, `H2`, `H3Static` and `CoefficientPin` at one mode and corrector,
under the permitted `P5Intrinsic` only. Static `H3Static` does not discharge
FL-T3's pathwise H1/H3. -/
theorem ginInf_actualBranch_staticAudit (hP5 : P5Intrinsic) :
    ∃ (L : ModeData) (u : D), F2 L u ∧ F3Real fibreData L ∧
      ∃ u₂ h : D, H2 u u₂ ∧ H3Static L u u₂ h ∧ CoefficientPin L u h := by
  obtain ⟨L, u, hF2, hF3⟩ := tilted_F2_F3Real hP5
  exact ⟨L, u, hF2, hF3, ginInf_staticAudit_of_F2 hP5 hF2⟩

end Ginibre.Fluct.T2
