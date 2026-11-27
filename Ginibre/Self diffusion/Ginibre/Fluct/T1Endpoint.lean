import Ginibre.Fluct.PalmCorrector
import Ginibre.Fluct.PalmCovarianceAverage
import Ginibre.Fluct.PhysicalFDD
import Ginibre.Fluct.T2PalmPins
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The compact-path tracking bundle and the exact planar mean-square displacement
on the counted rooted law. The graduate theorem's arithmetic inputs are explicit. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open Ginibre.Dyn
open Ginibre.Static
open Ginibre.ConfSpace (Conf)
open Ginibre.ConfSpace.Campbell (Occ)
open GinibrePalm (palmLaw)
open Ginibre.Dyn.RelativeForm (RelDom relativeForm commonDer occDer cellAction)
open Ginibre.Dyn.PalmVarianceCoefficient (forceSigma)
open Ginibre.Fluct.RootedMixedBracket (H1)

namespace Ginibre.Fluct.T1End

abbrev H7a := CompactPath

/-- Path-limit tracking unit. The arithmetic and P6 clauses retain separate endpoints. -/
def FLT1 : Prop := H1 ∧ H7 ∧ H7a

theorem ginInf_FLT1 : FLT1 :=
  ⟨PalmCorrector.ginInf_H1, ginInf_H7, FDD.ginInf_H7a⟩

/-- The planar offset from the force spectrum, shared by P6 and R2Offset. -/
def p6Offset (e : ℂ) : ℝ :=
  4 * ∫ r : ℝ, r⁻¹ ^ 2 ∂(PalmVarianceCoefficient.forceSigma e)

/-- The additional exact M.S.D. clause, tracked separately from the path limit. -/
def P6 : Prop :=
  ∀ e : ℂ, ‖e‖ = 1 →
    let σ := PalmVarianceCoefficient.forceSigma e
    σ (Iio (2 : ℝ)) = 0 ∧ Integrable (fun r : ℝ => r⁻¹ ^ 2) σ ∧
    let C := p6Offset e
    let R := fun t : ℝ≥0 => 4 * ∫ r : ℝ, Real.exp (-(t : ℝ)*r) * r⁻¹ ^ 2 ∂σ
    2 * (1-d)^2 ≤ C ∧ C ≤ 1-d ∧
    ∀ t : ℝ≥0, VarianceT3.planarVar t = 2*d*(t : ℝ) + C - R t ∧
      0 ≤ R t ∧ R t ≤ C * Real.exp (-2*(t : ℝ))

private theorem ae_force_rate_ge_two (e : ℂ) (he : ‖e‖ = 1) :
    ∀ᵐ r ∂forceSigma e, 2 ≤ r := by
  apply ae_iff.mpr
  simp only [not_le]
  change forceSigma e (Iio 2) = 0
  exact Palm.p5Targets_holds.2.2.1 e he

private theorem inverse_bounds {r : ℝ} (hr : 2 ≤ r) : 0 ≤ r⁻¹ ∧ r⁻¹ ≤ 1/2 :=
  ⟨inv_nonneg.mpr (by linarith), by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hr⟩

private theorem force_mass (e : ℂ) (he : ‖e‖ = 1) : (forceSigma e).real univ = 1/2 := by
  unfold Measure.real PalmVarianceCoefficient.forceSigma
  rw [Ginibre.Dirichlet.BoundedResolventSpectrum.spectralMeasure_mass,
    ENNReal.toReal_ofReal (sq_nonneg _)]
  change ‖RelativeForm.forceLp e‖ ^ 2 = 1/2
  rw [RelativeForm.forceLp, Force2.bDir_norm_sq, he, one_pow]

private theorem inverse_sq_integrable (e : ℂ) (he : ‖e‖ = 1) :
    Integrable (fun r : ℝ => r⁻¹ ^ 2) (forceSigma e) :=
  (integrable_const (1/4 : ℝ)).mono' (measurable_inv.pow_const 2).aestronglyMeasurable <|
    (ae_force_rate_ge_two e he).mono fun r hr => by
      obtain ⟨h₀, h₁⟩ := inverse_bounds hr
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]

private theorem offset_bounds (e : ℂ) (he : ‖e‖ = 1) :
    2 * (1-d)^2 ≤ p6Offset e ∧ p6Offset e ≤ 1-d := by
  let σ := forceSigma e
  let m : ℝ := ∫ r : ℝ, r⁻¹ ∂σ
  have hm : 1 - d = 2 * m := by
    have hd := PalmVarianceCoefficient.dDir_eq_inverse_spectral e
    rw [PalmVarianceCoefficient.dDir_eq_dCoef e he, he, one_pow] at hd
    change d = 1 - 2 * m at hd
    linarith
  have hi := PalmVarianceCoefficient.forceSigma_inverse_integrable e
  have hsq := inverse_sq_integrable e he
  have hu : (∫ r : ℝ, r⁻¹ ^ 2 ∂σ) ≤ m / 2 := by
    rw [← integral_div]
    apply integral_mono_ae hsq (hi.div_const 2)
    filter_upwards [ae_force_rate_ge_two e he] with r hr
    obtain ⟨h₀, h₁⟩ := inverse_bounds hr
    nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
  have hl : 2 * m^2 ≤ ∫ r : ℝ, r⁻¹ ^ 2 ∂σ := by
    let f : ℝ → ℝ := fun r => r⁻¹ ^ 2
    let g : ℝ → ℝ := fun r => (4*m) * r⁻¹
    let h : ℝ → ℝ := fun _ => 4*m^2
    have hf : Integrable f σ := hsq
    have hg : Integrable g σ := hi.const_mul _
    have hh : Integrable h σ := integrable_const _
    have ha : 0 ≤ ∫ r, (f - g) r + h r ∂σ := by
      apply integral_nonneg
      intro r
      change 0 ≤ r⁻¹ ^ 2 - 4*m*r⁻¹ + 4*m^2
      nlinarith only [sq_nonneg (r⁻¹ - 2*m)]
    rw [integral_add (hf.sub hg) hh] at ha
    simp only [Pi.sub_apply] at ha
    rw [integral_sub hf hg] at ha
    change 0 ≤ (∫ r : ℝ, r⁻¹ ^ 2 ∂σ) -
      (∫ r : ℝ, (4*m)*r⁻¹ ∂σ) + (∫ _ : ℝ, 4*m^2 ∂σ) at ha
    rw [integral_const_mul, integral_const, smul_eq_mul] at ha
    change 0 ≤ (∫ r : ℝ, r⁻¹ ^ 2 ∂σ) - 4*m*m + (forceSigma e).real univ * (4*m^2) at ha
    rw [force_mass e he] at ha
    nlinarith only [ha]
  unfold p6Offset
  change 2 * (1-d)^2 ≤ 4 * (∫ r : ℝ, r⁻¹ ^ 2 ∂σ) ∧
    4 * (∫ r : ℝ, r⁻¹ ^ 2 ∂σ) ≤ 1-d
  rw [hm]
  constructor <;> nlinarith

private theorem exp_inverse_sq_bounds (e : ℂ) (he : ‖e‖ = 1) (t : ℝ≥0) :
    let σ := forceSigma e
    let f := fun r : ℝ => Real.exp (-(t : ℝ)*r) * r⁻¹ ^ 2
    Integrable f σ ∧
    0 ≤ 4 * (∫ r, f r ∂σ) ∧
    4 * (∫ r, f r ∂σ) ≤ p6Offset e * Real.exp (-2*(t : ℝ)) := by
  dsimp only
  let σ := forceSigma e
  let f := fun r : ℝ => Real.exp (-(t : ℝ)*r) * r⁻¹ ^ 2
  have hpos (r : ℝ) : 0 ≤ f r := mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hbound : ∀ᵐ r ∂σ, f r ≤ Real.exp (-2*(t : ℝ)) * r⁻¹ ^ 2 :=
    (ae_force_rate_ge_two e he).mono fun r hr =>
      mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg t.coe_nonneg (sub_nonneg.mpr hr)]))
        (sq_nonneg _)
  have hg := (inverse_sq_integrable e he).const_mul (Real.exp (-2*(t : ℝ)))
  have hf : Integrable f σ := hg.mono'
    (((measurable_const.mul measurable_id).exp).mul (measurable_inv.pow_const 2)).aestronglyMeasurable
    (hbound.mono fun r hr => by rwa [Real.norm_eq_abs, abs_of_nonneg (hpos r)])
  refine ⟨hf, mul_nonneg (by norm_num) (integral_nonneg hpos), ?_⟩
  have hle := integral_mono_ae hf hg hbound
  rw [integral_const_mul] at hle
  unfold p6Offset
  nlinarith [mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 4)]

private theorem truncatedMoment_eq (e : ℂ) (he : ‖e‖ = 1) (t : ℝ≥0) :
    (T2.truncatedInverseRateMoment e t).toReal =
      ∫ r : ℝ, r⁻¹ ^ 2 - Real.exp (-(t : ℝ)*r) * r⁻¹ ^ 2 ∂forceSigma e := by
  let g (r : ℝ) := r⁻¹ ^ 2 - Real.exp (-(t : ℝ)*r) * r⁻¹ ^ 2
  have hi : Integrable g (forceSigma e) :=
    (inverse_sq_integrable e he).sub (exp_inverse_sq_bounds e he t).1
  have hg : ∀ᵐ r ∂forceSigma e, 0 ≤ g r := (ae_force_rate_ge_two e he).mono fun r hr => by
    have h : Real.exp (-(t : ℝ)*r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.coe_nonneg)
        (by linarith))
    change 0 ≤ _ - _ * _
    exact sub_nonneg.mpr (by simpa using mul_le_mul_of_nonneg_right h (sq_nonneg r⁻¹))
  have hres : (forceSigma e).restrict (Ioi 0) = forceSigma e :=
    Measure.restrict_eq_self_of_ae_mem (s := Ioi 0)
      ((ae_force_rate_ge_two e he).mono fun r hr => show 0 < r by linarith)
  have hmeas : Measurable (fun r : ℝ => ENNReal.ofReal ((1 - Real.exp (-(t : ℝ)*r)) * r⁻¹)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.sub (measurable_const.mul measurable_id).exp).mul measurable_inv)
  unfold T2.truncatedInverseRateMoment
  rw [T2.specMeasure_eq_inverse_weight e, restrict_withDensity measurableSet_Ioi, hres,
    lintegral_withDensity_eq_lintegral_mul _ (f := fun r : ℝ => ENNReal.ofReal r⁻¹)
      (ENNReal.measurable_ofReal.comp measurable_inv) hmeas]
  change (∫⁻ r, ENNReal.ofReal r⁻¹ * ENNReal.ofReal
      ((1 - Real.exp (-(t : ℝ)*r)) * r⁻¹) ∂forceSigma e).toReal = ∫ r, g r ∂forceSigma e
  have hl : (∫⁻ r, ENNReal.ofReal r⁻¹ * ENNReal.ofReal
        ((1 - Real.exp (-(t : ℝ)*r)) * r⁻¹) ∂forceSigma e) =
      ∫⁻ r, ENNReal.ofReal (g r) ∂forceSigma e := by
    apply lintegral_congr_ae
    filter_upwards [ae_force_rate_ge_two e he] with r hr
    rw [← ENNReal.ofReal_mul (inverse_bounds hr).1]
    congr 1
    dsimp [g]
    ring
  rw [hl, ← ofReal_integral_eq_lintegral_ofReal hi hg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hg)]

/-- The frozen exact planar MSD, with offset and exponential remainder from the
force spectral measure of every unit direction. -/
theorem ginInf_exactMSD : P6 := by
  intro e he
  dsimp only
  obtain ⟨hlo, hhi⟩ := offset_bounds e he
  refine ⟨Palm.p5Targets_holds.2.2.1 e he, inverse_sq_integrable e he, hlo, hhi, fun t => ?_⟩
  obtain ⟨hInt, hR₀, hR₁⟩ := exp_inverse_sq_bounds e he t
  refine ⟨?_, hR₀, hR₁⟩
  have h := T2.msd_sub_linear t
  rw [T2.msd_eq_planarVar] at h
  have hσ := T2.specMeasure_eq_unit e he
  have ht : T2.truncatedInverseRateMoment e t = T2.truncatedInverseRateMoment 1 t := by
    unfold T2.truncatedInverseRateMoment
    rw [hσ]
  rw [← ht, truncatedMoment_eq e he t, integral_sub (inverse_sq_integrable e he) hInt] at h
  unfold p6Offset
  change _ = 2*d*(t : ℝ) + _ - _
  change VarianceT3.planarVar t - 2*d*(t : ℝ) = _ at h
  linarith

/-! Arithmetic propositions from the accepted contract, on the existing Palm trial carrier. -/

abbrev Trial := List Palm.Leg
abbrev validTrial := Palm.validTrial
abbrev trialTerm := Palm.trialTerm

private abbrev value := relativeForm.incl

def trialKey (l : Trial) : ℕ × List ℕ :=
  (l.length + (l.map (fun i => i.p + i.q + i.num + i.den)).sum,
    l.length :: l.flatMap (fun i => [i.p, i.q, i.num, i.den]))

def trialBefore (a b : Trial) : Prop :=
  (trialKey a).1 < (trialKey b).1 ∨
    (trialKey a).1 = (trialKey b).1 ∧ List.Lex (· < ·) (trialKey a).2 (trialKey b).2

def SourceOrder (l : ℕ → Trial) : Prop :=
  l 0 = [⟨1,0,1,1⟩] ∧ l 1 = [⟨2,1,1,1⟩] ∧
  (∀ l' : Trial, validTrial l' ↔ ∃ n, l (n+2) = l') ∧
  ∀ n m : ℕ, n < m → trialBefore (l (n+2)) (l (m+2))

def gramBlock (A : ℕ → ℕ → ℚ) (I : Finset ℕ) : Matrix I I ℚ :=
  fun i j => A i.val j.val

def gramCol (A : ℕ → ℕ → ℚ) (I : Finset ℕ) (j : ℕ) : I → ℚ := fun i => A i.val j

def pivot (A : ℕ → ℕ → ℚ) (I : Finset ℕ) (j : ℕ) : ℚ :=
  A j j - dotProduct (gramCol A I j) (Matrix.mulVec (gramBlock A I)⁻¹ (gramCol A I j))

def response (A : ℕ → ℕ → ℚ) (m : ℕ → ℚ) (I : Finset ℕ) (j : ℕ) : ℚ :=
  m j - dotProduct (gramCol A I j) (Matrix.mulVec (gramBlock A I)⁻¹ (fun i => m i.val))

/-- The retained indices after each prefix of the source trial enumeration. -/
def ExactPivotTrace (A : ℕ → ℕ → ℚ) (m δ : ℕ → ℚ) (I : ℕ → Finset ℕ) : Prop :=
  I 0 = ∅ ∧
  ∀ j : ℕ, (∀ i ∈ I j, i < j) ∧ (gramBlock A (I j)).det ≠ 0 ∧
    let s := pivot A (I j) j
    0 ≤ s ∧ (s = 0 → response A m (I j) j = 0) ∧
    I (j+1) = (if 0 < s then insert j (I j) else I j) ∧
    δ j = if 0 < s then (response A m (I j) j)^2 / s else 0

def ExactPivots (A : ℕ → ℕ → ℚ) (m δ : ℕ → ℚ) : Prop :=
  ∃ I : ℕ → Finset ℕ, ExactPivotTrace A m δ I

/-- The common ordered trial, gradient Gram and pivot data for both R2 clauses. -/
def R2SeriesData (l : ℕ → Trial) (g : ℕ → RelDom) (A : ℕ → ℕ → ℚ)
    (m δ : ℕ → ℚ) (I : ℕ → Finset ℕ) : Prop :=
  SourceOrder l ∧
  (∀ j, ∀ᵐ η ∂palmLaw, Summable (trialTerm (l j) η) ∧
    value (g j) η = (∑' i, trialTerm (l j) η i).re) ∧
  (∀ i j, (A i j : ℝ) = inner ℝ (commonDer (g i)) (commonDer (g j)) +
    inner ℝ (occDer (g i)) (occDer (g j))) ∧
  (∀ i, (m i : ℝ) = ∫ η, (commonDer (g i) η).re ∂palmLaw) ∧
  ExactPivotTrace A m δ I ∧ (∀ j, 0 ≤ δ j) ∧
  (∀ n : ℕ, 1 - (∑ j ∈ Finset.range n, (δ j : ℝ)) =
    ⨅ c : Fin n → ℝ, cellAction 1 (∑ j : Fin n, c j • g j.val)) ∧
  Summable (fun j => (δ j : ℝ)) ∧ d = 1 - ∑' j, (δ j : ℝ)


def R2Series : Prop :=
  ∃ (l : ℕ → Trial) (g : ℕ → RelDom) (A : ℕ → ℕ → ℚ) (m δ : ℕ → ℚ)
    (I : ℕ → Finset ℕ), R2SeriesData l g A m δ I

def R7LowerD : Prop := ((69739921 / 100000000 : ℚ) : ℝ) < d
def R7UpperD : Prop := d < ((74970781 / 100000000 : ℚ) : ℝ)
def R7LowerPlanar : Prop := ((139479842 / 100000000 : ℚ) : ℝ) < 2 * d
def R7UpperPlanar : Prop := 2 * d < ((149941561 / 100000000 : ℚ) : ℝ)
def R7 : Prop := R7LowerD ∧ R7UpperD ∧ R7LowerPlanar ∧ R7UpperPlanar


def GraduateT1 : Prop := P6 ∧ R2Series ∧ R7 ∧ CompactPath

/-- The exact graduate T1 statement, supplied with its two arithmetic clauses. -/
theorem GraduateT1_of_arith : R2Series → R7 → GraduateT1 :=
  fun hSeries hEnclosure => ⟨ginInf_exactMSD, hSeries, hEnclosure, FDD.ginInf_compactPath⟩

end Ginibre.Fluct.T1End
