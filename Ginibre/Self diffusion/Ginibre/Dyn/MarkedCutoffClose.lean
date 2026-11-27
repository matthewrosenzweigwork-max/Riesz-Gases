import Ginibre.Dyn.MarkedSectorLift
import Ginibre.Dyn.CutoffClose

/-! Sequential closability on the fixed laboratory value space for a single cutoff. -/

namespace Ginibre.Dyn.MarkedCutoffClose

open Filter MeasureTheory ProbabilityTheory Set Topology Function
open Ginibre.ConfSpace Ginibre.Dyn.TaggedCore Ginibre.Dyn.MarkedSectorLift
open Ginibre.Dyn.SectorLift Ginibre.Dyn.HamzaCarrier Ginibre.Dyn.CutoffClose
open scoped ENNReal NNReal ContDiff

noncomputable section

open private ae_memLp_fibre ae_tendsto_fibre_subseq eLpNorm_sq tendsto_sq_integrals
  from Ginibre.Dyn.CutoffClose
open private tendsto_sq_iff from Ginibre.Dyn.MonoClose

def CutoffComparable (P : Measure Conf) [IsFiniteMeasure P] (B : Set ℂ)
    (hB : IsOpen B) (m : ℕ) : Prop :=
  let _ : Fact (MeasurableSet B) := ⟨hB.measurableSet⟩
  let J := windowJoint P B m
  letI : IsFiniteMeasure J := isFiniteMeasure_windowJoint _ _ _
  ∀ᵐ a ∂J.fst, ∃ c : ℝ, 0 < c ∧
    ENNReal.ofReal c⁻¹ • windowReference B m ≤ J.condKernel a ∧
    J.condKernel a ≤ ENNReal.ofReal c • windowReference B m

def windowGradSq (P : Measure Conf) (B : Set ℂ) (A : Lab → ℂ) (C : PointedLab → ℂ) :
    ℝ≥0∞ :=
  (∫⁻ q, ‖A q‖ₑ ^ (2 : ℕ) ∂gammaWindow P B) +
    ∫⁻ q, ‖C q‖ₑ ^ (2 : ℕ) ∂gammaSharpWindow P B

def cutoffEnergy (P : Measure Conf) (B : Set ℂ) (F : LabD0) : ℝ :=
  (1 / 2 : ℝ) * (windowGradSq P B (tagGrad F.1) (otherGrad F.1)).toReal

private theorem measurable_labSlots {m : ℕ} {F : Lab → ℝ} (hF : F ∈ LabTensor) :
    Measurable (labSlots (m := m) F) := by
  have he : labSlots (m := m) F = fun y => WithLp.toLp 2
      (Fin.cases (tagGrad F (markSlot y)) (fun i => otherGrad F (pointSlot i y))) := by
    funext y
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact slotGradient_labChart_zero hF y
    · exact slotGradient_labChart_succ hF y j
  rw [he]
  apply (PiLp.continuous_toLp (2 : ℝ≥0∞) (fun _ : Fin (m + 1) => ℂ)).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (measurable_tagGrad hF).comp (measurable_markSlot m)
  · exact (measurable_otherGrad hF).comp (measurable_pointSlot j)

private theorem labSlots_sub {m : ℕ} (F G : LabD0) :
    labSlots (m := m) (F - G).1 = labSlots F.1 - labSlots G.1 := by
  funext y
  have hF := ((contDiff_labChart F.2.1 y.1).differentiable (by simp) y.2).hasFDerivAt
  have hG := ((contDiff_labChart G.2.1 y.1).differentiable (by simp) y.2).hasFDerivAt
  change slotGradient _ (fderiv ℝ (labChart (F - G).1 y.1) y.2) =
    slotGradient _ (fderiv ℝ (labChart F.1 y.1) y.2) -
    slotGradient _ (fderiv ℝ (labChart G.1 y.1) y.2)
  rw [← map_sub]
  congr 1
  exact (hF.sub hG).fderiv

private theorem labSlots_lintegral {P : Measure Conf} [SFinite P]
    {B : Set ℂ} (hB : MeasurableSet B) {m : ℕ} (hP : P (sectorSet B (m + 1))ᶜ = 0)
    {F : Lab → ℝ} (hF : F ∈ LabTensor) :
    ((m + 1 : ℕ) : ℝ≥0∞) * (∫⁻ y, ‖labSlots F y‖ₑ ^ (2 : ℕ) ∂windowJoint P B (m + 1)) =
      windowGradSq P B (tagGrad F) (otherGrad F) := by
  unfold windowGradSq
  rw [lintegral_gammaWindow_lift hB hP ((measurable_tagGrad hF).enorm.pow_const 2),
    lintegral_gammaSharpWindow_lift hB hP ((measurable_otherGrad hF).enorm.pow_const 2),
    ← mul_add, ← lintegral_finsetSum Finset.univ
      (f := fun i y => ‖otherGrad F (pointSlot i y)‖ₑ ^ (2 : ℕ))
      (fun i _ => (((measurable_otherGrad hF).comp (measurable_pointSlot i)).enorm.pow_const 2)),
    ← lintegral_add_left
      (f := fun y => ‖tagGrad F (markSlot y)‖ₑ ^ (2 : ℕ))
      (((measurable_tagGrad hF).comp (measurable_markSlot m)).enorm.pow_const 2)]
  congr 1
  apply lintegral_congr
  intro y
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  rw [Fin.sum_univ_succ]
  simp only [slotGradient_labChart_zero hF y, slotGradient_labChart_succ hF y]

private theorem windowGradSq_ne_top {P : Measure Conf} [SFinite P]
    (hPQ : P ≤ UnmarkedCore.mu) (B : Set ℂ) (F : LabD0) :
    windowGradSq P B (tagGrad F.1) (otherGrad F.1) ≠ ⊤ := by
  have ht := F.2.2.2.1.mono_measure (gammaWindow_le hPQ B)
  have ho := F.2.2.2.2.mono_measure (gammaSharpWindow_le hPQ B)
  rw [windowGradSq, ← eLpNorm_sq ht.aestronglyMeasurable,
    ← eLpNorm_sq ho.aestronglyMeasurable, ENNReal.add_ne_top]
  exact ⟨by simpa [pow_two] using ENNReal.mul_ne_top ht.eLpNorm_ne_top ht.eLpNorm_ne_top,
    by simpa [pow_two] using ENNReal.mul_ne_top ho.eLpNorm_ne_top ho.eLpNorm_ne_top⟩

private theorem memLp_labSlots {P : Measure Conf} [SFinite P] (hPQ : P ≤ UnmarkedCore.mu)
    {B : Set ℂ} (hB : MeasurableSet B) {m : ℕ} (hP : P (sectorSet B (m + 1))ᶜ = 0)
    (F : LabD0) : MemLp (labSlots F.1) 2 (windowJoint P B (m + 1)) := by
  have hm := (measurable_labSlots (m := m) F.2.1).aestronglyMeasurable
    (μ := windowJoint P B (m + 1))
  apply lt_top_iff_ne_top.mpr
  intro ht
  apply windowGradSq_ne_top hPQ B F
  rw [← labSlots_lintegral hB hP F.2.1, ← eLpNorm_sq hm, ht,
    ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0),
    ENNReal.mul_top (by exact_mod_cast Nat.succ_ne_zero m)]

def liftGradClass {P : Measure Conf} [SFinite P] (hPQ : P ≤ UnmarkedCore.mu)
    {B : Set ℂ} (hB : MeasurableSet B) {m : ℕ} (hP : P (sectorSet B (m + 1))ᶜ = 0)
    (F : LabD0) : Lp (TupleL2 (m + 1)) 2 (windowJoint P B (m + 1)) :=
  (memLp_labSlots hPQ hB hP F).toLp (labSlots F.1)

private theorem liftGradClass_sub {P : Measure Conf} [SFinite P] (hPQ : P ≤ UnmarkedCore.mu)
    {B : Set ℂ} (hB : MeasurableSet B) {m : ℕ} (hP : P (sectorSet B (m + 1))ᶜ = 0)
    (F G : LabD0) :
    liftGradClass hPQ hB hP (F - G) = liftGradClass hPQ hB hP F - liftGradClass hPQ hB hP G := by
  unfold liftGradClass
  rw [← MemLp.toLp_sub]
  apply MemLp.toLp_congr
  exact EventuallyEq.of_eq (labSlots_sub F G)

theorem cutoffEnergy_eq_lift_norm {P : Measure Conf} [SFinite P] (hPQ : P ≤ UnmarkedCore.mu)
    {B : Set ℂ} (hB : MeasurableSet B) {m : ℕ} (hP : P (sectorSet B (m + 1))ᶜ = 0)
    (F : LabD0) :
    cutoffEnergy P B F = ((m + 1 : ℕ) : ℝ) / 2 * ‖liftGradClass hPQ hB hP F‖ ^ 2 := by
  rw [cutoffEnergy, ← labSlots_lintegral hB hP F.2.1, ← eLpNorm_sq
    (memLp_labSlots hPQ hB hP F).aestronglyMeasurable, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, liftGradClass, Lp.norm_toLp]
  ring

/-- The sequence has its values in full one-Campbell L². Only the derivative energy is cut off. -/
theorem tagged_seqClosable_cutoff {P : Measure Conf} [IsFiniteMeasure P]
    (hPQ : P ≤ UnmarkedCore.mu) {B : Set ℂ} (hB : IsOpen B) {m : ℕ}
    (hP : P (sectorSet B (m + 1))ᶜ = 0) (hc : CutoffComparable P B hB (m + 1))
    (f : ℕ → LabD0) (hv : Tendsto (fun n => value (f n)) atTop (𝓝 0))
    (hCauchy : Tendsto (fun p : ℕ × ℕ => cutoffEnergy P B (f p.1 - f p.2)) atTop (𝓝 0)) :
    Tendsto (fun n => cutoffEnergy P B (f n)) atTop (𝓝 0) := by
  let _ : Fact (MeasurableSet B) := ⟨hB.measurableSet⟩
  let J := windowJoint P B (m + 1)
  let lam := J.fst
  let κ := J.condKernel
  have hdis : lam ⊗ₘ κ = J := windowJoint_disintegrate P B (m + 1)
  let D (n : ℕ) := liftGradClass hPQ hB.measurableSet hP (f n)
  have henergy := cutoffEnergy_eq_lift_norm hPQ hB.measurableSet hP
  let c : ℝ := ((m + 1 : ℕ) : ℝ) / 2
  have hcn : c ≠ 0 := by dsimp [c]; positivity
  have hsq : Tendsto (fun p : ℕ × ℕ => dist (D p.1) (D p.2) ^ 2) atTop (𝓝 0) := by
    have h := hCauchy.const_mul c⁻¹
    have he (p : ℕ × ℕ) : c⁻¹ * cutoffEnergy P B (f p.1 - f p.2) =
        dist (D p.1) (D p.2) ^ 2 := by
      rw [henergy, liftGradClass_sub, ← dist_eq_norm_sub]
      change c⁻¹ * (c * dist (D p.1) (D p.2) ^ 2) = _
      rw [← mul_assoc, inv_mul_cancel₀ hcn, one_mul]
    simpa only [he, mul_zero] using h
  have hC : CauchySeq D := cauchySeq_iff_tendsto_dist_atTop_0.2
    ((tendsto_sq_iff (fun _ => dist_nonneg)).1 hsq)
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hC
  let v (n : ℕ) (y : Conf × (Fin (m + 1) → ℂ)) := labChart (f n).1 y.1 y.2
  let d (n : ℕ) := labSlots (m := m) (f n).1
  have hvm (n : ℕ) : Measurable (v n) :=
    (measurable_of_mem_LabTensor (f n).2.1).comp (measurable_markSlot m)
  have hdm (n : ℕ) : Measurable (d n) := measurable_labSlots (f n).2.1
  have hgm : Measurable (G : Conf × (Fin (m + 1) → ℂ) → TupleL2 (m + 1)) :=
    (Lp.stronglyMeasurable G).measurable
  have hmap : J.map markSlot ≤ Γ := by
    calc
      _ = (1 : ℝ≥0∞) • J.map markSlot := (one_smul _ _).symm
      _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) • J.map markSlot := by gcongr; exact_mod_cast Nat.succ_pos m
      _ = gammaWindow P B := (gammaWindow_eq_map hB.measurableSet hP).symm
      _ ≤ Γ := gammaWindow_le hPQ B
  have hvLp (n : ℕ) : MemLp (v n) 2 J :=
    ((f n).2.2.1.mono_measure hmap).comp_of_map (measurable_markSlot m).aemeasurable
  have hdLp (n : ℕ) : MemLp (d n) 2 J := memLp_labSlots hPQ hB.measurableSet hP (f n)
  have hvlim : Tendsto (fun n => eLpNorm (f n).1 2 Γ) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (f n).1)
      (fun n => (f n).2.2.1) 0 (MemLp.zero : MemLp (0 : Lab → ℝ) 2 Γ)).1
      (by simpa only [value, MemLp.toLp_zero] using hv)
    simpa only [sub_zero] using h
  have hvSq : Tendsto (fun n => ∫⁻ y, ‖v n y‖ₑ ^ (2 : ℕ) ∂J) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_sq_integrals (fun n => (f n).2.2.1.aestronglyMeasurable)).1 hvlim)
      (fun _ => bot_le)
    intro n
    dsimp only
    rw [show (∫⁻ y, ‖v n y‖ₑ ^ (2 : ℕ) ∂J) =
        ∫⁻ q, ‖(f n).1 q‖ₑ ^ (2 : ℕ) ∂J.map markSlot from
      (lintegral_map ((measurable_of_mem_LabTensor (f n).2.1).enorm.pow_const 2)
        (measurable_markSlot m)).symm]
    exact lintegral_mono' hmap le_rfl
  have hdlim : Tendsto (fun n => eLpNorm (d n - ⇑G) 2 J) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' d hdLp (⇑G) (Lp.memLp G)).1 (by
      rw [Lp.toLp_coeFn]
      exact hG)
  have hdSq := (tendsto_sq_integrals
    (fun n => ((hdLp n).sub (Lp.memLp G)).aestronglyMeasurable)).1 hdlim
  rw [← hdis] at hvSq hdSq
  obtain ⟨s, hs, hvs⟩ := ae_tendsto_fibre_subseq (fun n => (hvm n).enorm.pow_const 2) hvSq
  obtain ⟨t, ht, hdts⟩ := ae_tendsto_fibre_subseq
    (fun n => ((hdm (s n)).sub hgm).enorm.pow_const 2) (hdSq.comp hs)
  have hvF : ∀ᵐ a ∂lam, ∀ n, MemLp (fun x => v n (a, x)) 2 (κ a) := by
    apply ae_all_iff.2
    intro n
    exact ae_memLp_fibre (hvm n) (by rw [hdis]; exact hvLp n)
  have hdF : ∀ᵐ a ∂lam, ∀ n, MemLp (fun x => d n (a, x)) 2 (κ a) := by
    apply ae_all_iff.2
    intro n
    exact ae_memLp_fibre (hdm n) (by rw [hdis]; exact hdLp n)
  have hGF : ∀ᵐ a ∂lam, MemLp (fun x => G (a, x)) 2 (κ a) :=
    ae_memLp_fibre hgm (by rw [hdis]; exact Lp.memLp G)
  have hz : ∀ᵐ a ∂lam, ∀ᵐ x ∂κ a, G (a, x) = 0 := by
    filter_upwards [hc, hvs, hdts, hvF, hdF, hGF] with a ha has hat hav had hag
    obtain ⟨c₀, hc₀, hlo, hhi⟩ := ha
    exact ae_slotGradient_zero_of_comparison hB hc₀ hlo hhi
      (f := fun n => labChart (f (s (t n))).1 a)
      (fun n => (contDiff_labChart (f (s (t n))).2.1 a).of_le (by simp))
      (fun n => hav (s (t n))) (fun n => had (s (t n))) hag
      ((tendsto_sq_integrals (fun n => (hav (s (t n))).aestronglyMeasurable)).2 (has.comp ht))
      ((tendsto_sq_integrals (fun n => ((had (s (t n))).sub hag).aestronglyMeasurable)).2 hat)
  have hzero : G = 0 := by
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
    change (⇑G) =ᵐ[J] 0
    rw [← hdis]
    exact (Measure.ae_compProd_iff (measurableSet_eq_fun hgm measurable_const)).2 hz
  rw [hzero] at hG
  have h := (continuous_norm.tendsto (0 : Lp (TupleL2 (m + 1)) 2 J)).comp hG
  simpa only [Function.comp_def, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
    henergy, D, c] using (h.pow 2).const_mul c


private theorem tendsto_toLp_mono {X : Type*} [MeasurableSpace X] {μ₀ μ₁ : Measure X}
    (hle : μ₀ ≤ μ₁) {a : ℕ → X → ℂ} {b : X → ℂ}
    (ha : ∀ n, MemLp (a n) 2 μ₁) (hb : MemLp b 2 μ₁)
    (h : Tendsto (fun n => (ha n).toLp (a n)) atTop (𝓝 (hb.toLp b))) :
    Tendsto (fun n => ((ha n).mono_measure hle).toLp (a n)) atTop
      (𝓝 ((hb.mono_measure hle).toLp b)) := by
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' a (fun n => (ha n).mono_measure hle)
    b (hb.mono_measure hle)).2 ?_
  have hh := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' a ha b hb).1 h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => bot_le) (fun n => eLpNorm_mono_measure (a n - b) hle)

private def tagWindowClass {P : Measure Conf} (hle : P ≤ UnmarkedCore.mu)
    (B : Set ℂ) (F : LabD0) : Lp ℂ 2 (gammaWindow P B) :=
  (F.2.2.2.1.mono_measure (gammaWindow_le hle B)).toLp (tagGrad F.1)

private def otherWindowClass {P : Measure Conf} [SFinite P] (hle : P ≤ UnmarkedCore.mu)
    (B : Set ℂ) (F : LabD0) : Lp ℂ 2 (gammaSharpWindow P B) :=
  (F.2.2.2.2.mono_measure (gammaSharpWindow_le hle B)).toLp (otherGrad F.1)

private theorem tagWindowClass_sub {P : Measure Conf} (hle : P ≤ UnmarkedCore.mu)
    (B : Set ℂ) (F G : LabD0) :
    tagWindowClass hle B (F - G) = tagWindowClass hle B F - tagWindowClass hle B G := by
  unfold tagWindowClass
  rw [← MemLp.toLp_sub]
  apply MemLp.toLp_congr
  apply EventuallyEq.of_eq
  change tagGrad (F.1 - G.1) = tagGrad F.1 - tagGrad G.1
  have hneg : tagGrad (-G.1) = -tagGrad G.1 := by simpa using tagGrad_smul (-1) G.2.1
  rw [sub_eq_add_neg, tagGrad_add F.2.1 (LabTensor.neg_mem G.2.1), hneg, ← sub_eq_add_neg]

private theorem otherWindowClass_sub {P : Measure Conf} [SFinite P]
    (hle : P ≤ UnmarkedCore.mu) (B : Set ℂ) (F G : LabD0) :
    otherWindowClass hle B (F - G) = otherWindowClass hle B F - otherWindowClass hle B G := by
  unfold otherWindowClass
  rw [← MemLp.toLp_sub]
  apply MemLp.toLp_congr
  apply EventuallyEq.of_eq
  change otherGrad (F.1 - G.1) = otherGrad F.1 - otherGrad G.1
  have hneg : otherGrad (-G.1) = -otherGrad G.1 := by simpa using otherGrad_smul (-1) G.2.1
  rw [sub_eq_add_neg, otherGrad_add F.2.1 (LabTensor.neg_mem G.2.1), hneg, ← sub_eq_add_neg]

private theorem cutoffEnergy_eq_norms {P : Measure Conf} [SFinite P]
    (hle : P ≤ UnmarkedCore.mu) (B : Set ℂ) (F : LabD0) :
    cutoffEnergy P B F = (1 / 2 : ℝ) *
      (‖tagWindowClass hle B F‖ ^ 2 + ‖otherWindowClass hle B F‖ ^ 2) := by
  have ht := F.2.2.2.1.mono_measure (gammaWindow_le hle B)
  have ho := F.2.2.2.2.mono_measure (gammaSharpWindow_le hle B)
  rw [cutoffEnergy, windowGradSq, ← eLpNorm_sq ht.aestronglyMeasurable,
    ← eLpNorm_sq ho.aestronglyMeasurable,
    ENNReal.toReal_add
      (by simpa [pow_two] using ENNReal.mul_ne_top ht.eLpNorm_ne_top ht.eLpNorm_ne_top)
      (by simpa [pow_two] using ENNReal.mul_ne_top ho.eLpNorm_ne_top ho.eLpNorm_ne_top),
    ENNReal.toReal_pow, ENNReal.toReal_pow, tagWindowClass, otherWindowClass,
    Lp.norm_toLp, Lp.norm_toLp]

/-- Full gradient limits vanish on the two marked cutoff measures. -/
theorem tagged_cutoff_limit_zero {P : Measure Conf} [IsFiniteMeasure P]
    (hPQ : P ≤ UnmarkedCore.mu) {B : Set ℂ} (hB : IsOpen B) {m : ℕ}
    (hP : P (sectorSet B (m + 1))ᶜ = 0) (hc : CutoffComparable P B hB (m + 1))
    (f : ℕ → LabD0) (hv : Tendsto (fun n => value (f n)) atTop (𝓝 0))
    (G : LabK) (hG : Tendsto (fun n => (tagClass (f n), otherClass (f n))) atTop (𝓝 G)) :
    (⇑G.1) =ᵐ[gammaWindow P B] 0 ∧ (⇑G.2) =ᵐ[gammaSharpWindow P B] 0 := by
  have hgt := (Lp.memLp G.1).mono_measure (gammaWindow_le hPQ B)
  have hgo := (Lp.memLp G.2).mono_measure (gammaSharpWindow_le hPQ B)
  have ht : Tendsto (fun n => tagWindowClass hPQ B (f n)) atTop (𝓝 (hgt.toLp G.1)) :=
    tendsto_toLp_mono (gammaWindow_le hPQ B) (fun n => (f n).2.2.2.1) (Lp.memLp G.1)
      (by
        change Tendsto (fun n => tagClass (f n)) atTop (𝓝 ((Lp.memLp G.1).toLp (⇑G.1)))
        rw [Lp.toLp_coeFn]
        exact (continuous_fst.tendsto G).comp hG)
  have ho : Tendsto (fun n => otherWindowClass hPQ B (f n)) atTop (𝓝 (hgo.toLp G.2)) :=
    tendsto_toLp_mono (gammaSharpWindow_le hPQ B) (fun n => (f n).2.2.2.2) (Lp.memLp G.2)
      (by
        change Tendsto (fun n => otherClass (f n)) atTop (𝓝 ((Lp.memLp G.2).toLp (⇑G.2)))
        rw [Lp.toLp_coeFn]
        exact (continuous_snd.tendsto G).comp hG)
  have htd := cauchySeq_iff_tendsto_dist_atTop_0.1 ht.cauchySeq
  have hod := cauchySeq_iff_tendsto_dist_atTop_0.1 ho.cauchySeq
  have hcy : Tendsto (fun p : ℕ × ℕ => cutoffEnergy P B (f p.1 - f p.2)) atTop (𝓝 0) := by
    simpa only [cutoffEnergy_eq_norms hPQ B, tagWindowClass_sub, otherWindowClass_sub,
      dist_eq_norm_sub, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_zero] using
      ((htd.pow 2).add (hod.pow 2)).const_mul (1 / 2 : ℝ)
  have hzero := tagged_seqClosable_cutoff hPQ hB hP hc f hv hcy
  have hlim : Tendsto (fun n => cutoffEnergy P B (f n)) atTop
      (𝓝 ((1 / 2 : ℝ) * (‖hgt.toLp G.1‖ ^ 2 + ‖hgo.toLp G.2‖ ^ 2))) := by
    simpa only [cutoffEnergy_eq_norms hPQ B, Function.comp_def] using
      (((continuous_norm.tendsto _).comp ht).pow 2 |>.add
        (((continuous_norm.tendsto _).comp ho).pow 2)).const_mul (1 / 2 : ℝ)
  have hz := tendsto_nhds_unique hlim hzero
  have htz : hgt.toLp G.1 = 0 := by
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖hgo.toLp G.2‖]
  have hoz : hgo.toLp G.2 = 0 := by
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖hgt.toLp G.1‖]
  constructor
  · exact (MemLp.coeFn_toLp hgt).symm.trans ((congrArg (fun u : Lp ℂ 2 _ => ⇑u) htz) ▸
      Lp.coeFn_zero _ _ _)
  · exact (MemLp.coeFn_toLp hgo).symm.trans ((congrArg (fun u : Lp ℂ 2 _ => ⇑u) hoz) ▸
      Lp.coeFn_zero _ _ _)

end
end Ginibre.Dyn.MarkedCutoffClose
