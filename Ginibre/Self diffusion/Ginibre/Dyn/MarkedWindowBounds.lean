import Ginibre.Dyn.TaggedCore
import Ginibre.Static.GaussL2
import Mathlib.MeasureTheory.Group.LIntegral

/-! Residual moment bounds on the laboratory one-Campbell space. -/

noncomputable section

namespace Ginibre.Dyn.MarkedWindowBounds

open Filter MeasureTheory ProbabilityTheory Set
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell GinibrePalm
open Ginibre.Dyn.TaggedCore
open scoped ENNReal

local notation "ρ" => ENNReal.ofReal Real.pi⁻¹

private def toLab (p : ℂ × Conf) : Lab := (p.1, shift p.1 p.2)

private theorem measurable_toLab : Measurable toLab :=
  measurable_fst.prodMk measurable_shiftPair

private theorem gamma_eq_map :
    Γ = ((ρ • (volume : Measure ℂ)).prod palmLaw).map toLab := by
  change ((Gamma (GinibreLimit.ginInf : Measure Conf) 1).map
    (fun y => (y.1 0, y.2))) = _
  have hread : Measurable (fun y : (Fin 1 → ℂ) × Conf => (y.1 0, y.2)) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
  have hwrite : Measurable (fun p : ℂ × Conf =>
      ((fun _ => p.1 : Fin 1 → ℂ), shift p.1 p.2)) :=
    (measurable_pi_iff.2 fun _ => measurable_fst).prodMk measurable_shiftPair
  rw [Gamma_one_eq_map, Measure.map_map hread hwrite]
  rfl

local instance instSFiniteGamma : SFinite Γ := by
  rw [gamma_eq_map]
  infer_instance

private theorem gammaSharp_eq_compProd :
    Γsharp = Γ ⊗ₘ (confKernel.comap Prod.snd measurable_snd) := rfl

private theorem gamma_restrict_tag_eq_map {A : Set ℂ} (hA : MeasurableSet A) :
    Γ.restrict (A ×ˢ (univ : Set Conf)) =
      (ρ • ((volume : Measure ℂ).restrict A).prod palmLaw).map toLab := by
  rw [gamma_eq_map, Measure.restrict_map measurable_toLab (hA.prod MeasurableSet.univ)]
  change (((ρ • (volume : Measure ℂ)).prod palmLaw).restrict
    (A ×ˢ (univ : Set Conf))).map toLab = _
  rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_smul,
    Measure.prod_smul_left]

private theorem lintegral_tag_window {A : Set ℂ} (hA : MeasurableSet A)
    {F : Lab → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q in A ×ˢ (univ : Set Conf), F q ∂Γ) =
      ρ * (∫⁻ x in A, ∫⁻ η, F (x, shift x η) ∂palmLaw) := by
  rw [gamma_restrict_tag_eq_map hA, lintegral_map hF measurable_toLab,
    lintegral_smul_measure, smul_eq_mul]
  congr 1
  exact lintegral_prod _ (hF.comp measurable_toLab).aemeasurable

private theorem lintegral_shift (x : ℂ) (η : Conf) {f : ℂ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ y, f y ∂(shift x η).toMeasure) = ∫⁻ y, f (y + x) ∂η.toMeasure := by
  rw [shift_toMeasure, lintegral_map hf (measurable_add_const x)]

/-- The tag marginal of the one-Campbell measure has constant intensity. -/
theorem gamma_tag_mass {A : Set ℂ} (hA : MeasurableSet A) :
    Γ (A ×ˢ (univ : Set Conf)) = ρ * volume A := by
  rw [← Measure.restrict_apply_univ, ← lintegral_one,
    lintegral_tag_window hA measurable_const]
  simp

/-- Disintegration of the pointed measure across a restriction on the tag coordinate. -/
theorem lintegral_pointed_tag_window {A : Set ℂ} (hA : MeasurableSet A)
    {H : PointedLab → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ q in (A ×ˢ (univ : Set Conf)) ×ˢ (univ : Set ℂ), H q ∂Γsharp) =
      ∫⁻ q in A ×ˢ (univ : Set Conf), ∫⁻ y, H (q, y) ∂q.2.toMeasure ∂Γ := by
  have htag : MeasurableSet (A ×ˢ (univ : Set Conf)) := hA.prod MeasurableSet.univ
  rw [← lintegral_indicator (htag.prod MeasurableSet.univ), gammaSharp_eq_compProd,
    Measure.lintegral_compProd (hH.indicator (htag.prod MeasurableSet.univ)),
    ← lintegral_indicator htag]
  apply lintegral_congr
  intro q
  rw [Kernel.comap_apply, confKernel_apply]
  by_cases hq : q.1 ∈ A <;> simp [hq]

/-- A residual statistic integrates to the same value under the pointed law
with the tag-window restriction. -/
theorem lintegral_residual_eq_pointed {A : Set ℂ} (hA : MeasurableSet A)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q in A ×ˢ (univ : Set Conf), ∫⁻ y, f y ∂q.2.toMeasure ∂Γ) =
      ∫⁻ q in (A ×ˢ (univ : Set Conf)) ×ˢ (univ : Set ℂ), f q.2 ∂Γsharp :=
  (lintegral_pointed_tag_window hA (hf.comp measurable_snd)).symm

/-- First moment of a nonnegative residual statistic in a tag window. -/
theorem lintegral_residual_le {A : Set ℂ} (hA : MeasurableSet A)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q in A ×ˢ (univ : Set Conf), ∫⁻ y, f y ∂q.2.toMeasure ∂Γ) ≤
      ρ ^ 2 * volume A * ∫⁻ y, f y := by
  have hm : Measurable (fun q : Lab => ∫⁻ y, f y ∂q.2.toMeasure) :=
    (hf.lintegral_kernel (κ := confKernel)).comp measurable_snd
  rw [lintegral_tag_window hA hm]
  calc
    _ ≤ ρ * (∫⁻ _ in A, ρ * ∫⁻ y, f y) := by
      gcongr with x
      simp_rw [lintegral_shift x _ hf]
      simpa only [Function.comp_apply, lintegral_add_right_eq_self] using
        Ginibre.Static.DS0.lintegral_palmLaw_sum_le (hf.comp (measurable_add_const x))
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]; ring

/-- Second moment of a nonnegative residual statistic, with the separate
diagonal and ordered off-diagonal density bounds. -/
theorem lintegral_residual_sq_le {A : Set ℂ} (hA : MeasurableSet A)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q in A ×ˢ (univ : Set Conf), (∫⁻ y, f y ∂q.2.toMeasure) ^ 2 ∂Γ) ≤
      volume A * (ρ ^ 2 * (∫⁻ y, f y ^ 2) + ρ ^ 3 * (∫⁻ y, f y) ^ 2) := by
  have hm : Measurable (fun q : Lab => ∫⁻ y, f y ∂q.2.toMeasure) :=
    (hf.lintegral_kernel (κ := confKernel)).comp measurable_snd
  rw [lintegral_tag_window hA (hm.pow_const 2)]
  calc
    _ ≤ ρ * (∫⁻ _ in A, ρ * (∫⁻ y, f y ^ 2) + ρ ^ 2 * (∫⁻ y, f y) ^ 2) := by
      gcongr with x
      simp_rw [lintegral_shift x _ hf]
      have hs : (∫⁻ y, f (y + x) ^ 2) = ∫⁻ y, f y ^ 2 :=
        lintegral_add_right_eq_self (fun y => f y ^ 2) x
      simpa only [Function.comp_apply, hs, lintegral_add_right_eq_self] using
        Ginibre.Static.DS0.lintegral_palmLaw_sum_sq_le (hf.comp (measurable_add_const x))
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]; ring

/-- The pointed law inherits measurable almost-everywhere statements about its base. -/
theorem ae_lift_lab {P : Lab → Prop} (hP : MeasurableSet {q | P q})
    (h : ∀ᵐ q ∂Γ, P q) : ∀ᵐ q ∂Γsharp, P q.1 := by
  change ∀ᵐ q ∂(Γ ⊗ₘ (confKernel.comap Prod.snd measurable_snd)), P q.1
  apply (Measure.ae_compProd_iff (measurable_fst hP)).2
  exact h.mono fun _ hq => Eventually.of_forall fun _ => hq

/-- The point in a pointed row is an occurrence of the residual configuration. -/
theorem ae_residual_atom : ∀ᵐ q ∂Γsharp, 1 ≤ q.1.2.toMeasure {q.2} := by
  change ∀ᵐ q ∂(Γ ⊗ₘ (confKernel.comap Prod.snd measurable_snd)), 1 ≤ q.1.2.toMeasure {q.2}
  have hm : Measurable (fun q : PointedLab => (q.2, q.1.2)) :=
    measurable_snd.prodMk measurable_fst.snd
  apply (Measure.ae_compProd_iff (hm measurableSet_atomSet)).2
  exact Eventually.of_forall fun p => by
    rw [Kernel.comap_apply, confKernel_apply]
    have ha : ∀ᵐ y ∂p.2.toMeasure, 0 < p.2.toMeasure {y} :=
      ae_iff.2 (measure_compl_atoms p.2)
    filter_upwards [ha] with y hy
    change 1 ≤ p.2.toMeasure {y}
    rw [← mult_cast] at hy ⊢
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hy : 0 < mult p.2 y)

/-- Moving a genuine residual occurrence by zero fixes the configuration. -/
theorem ae_move_zero_lab :
    ∀ᵐ q ∂Γsharp, GinInst.kin.move (q.1.2, q.2) 0 = q.1.2 := by
  filter_upwards [ae_residual_atom] with q hq
  apply Conf.ext
  simpa only [GinInst.kin, add_zero, GinInst.addDirac] using
    (eraseAt_add q.1.2 q.2 hq).symm

/-- Rectangular mass bound with independent tag and residual windows. -/
theorem gammaSharp_window_mass_le {A B : Set ℂ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    Γsharp ((A ×ˢ (univ : Set Conf)) ×ˢ B) ≤ ρ ^ 2 * volume A * volume B := by
  rw [gammaSharp_eq_compProd, Measure.compProd_apply_prod (hA.prod MeasurableSet.univ) hB]
  change (∫⁻ q in A ×ˢ (univ : Set Conf), q.2.toMeasure B ∂Γ) ≤ _
  simpa only [lintegral_indicator_one hB] using
    lintegral_residual_le hA (measurable_one.indicator hB)

theorem gamma_tag_window_finite {A : Set ℂ} (hA : MeasurableSet A)
    (hbounded : Bornology.IsBounded A) :
    IsFiniteMeasure (Γ.restrict (A ×ˢ (univ : Set Conf))) := by
  constructor
  rw [Measure.restrict_apply_univ, gamma_tag_mass hA]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbounded.measure_lt_top

theorem gammaSharp_window_finite {A B : Set ℂ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hboundedA : Bornology.IsBounded A)
    (hboundedB : Bornology.IsBounded B) :
    IsFiniteMeasure (Γsharp.restrict ((A ×ˢ (univ : Set Conf)) ×ˢ B)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (gammaSharp_window_mass_le hA hB).trans_lt
    (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hboundedA.measure_lt_top)
      hboundedB.measure_lt_top)

end Ginibre.Dyn.MarkedWindowBounds
