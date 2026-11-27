import Ginibre.Fluct.PalmCorrector
import Ginibre.Fluct.T2FourierRemainder
import Ginibre.Fluct.T2StaticClock
import Ginibre.Fluct.T2TiltedCoefficients

/-! Assemble the one-time weak-correction endpoint and pin its quartic
coefficient to the physical tilted branch. -/

noncomputable section

namespace Ginibre.Fluct.T2

open Ginibre.Fluct.T2.Core
open Ginibre.ConfSpace MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace

def GD (x : ℝ) : ℝ := (gaussianReal 0 varianceNN).real (Iic x)
def corrCDF (K : ℝ) (x : ℝ) : ℝ :=
  c * deriv gD x + K * iteratedDeriv 3 gD x
def cdfAt (e : ℂ) (T x : ℝ) : ℝ := (scaledDirLaw e T).real (Iic x)
def kol (e : ℂ) (T : ℝ) : ℝ := sSup (Set.range (fun x => |cdfAt e T x - GD x|))
def lead (K : ℝ) : ℝ := sSup (Set.range (fun x => |corrCDF K x|))

def UniformCDF (K : ℝ) : Prop :=
  ∃ B T₀ : ℝ, 0 ≤ B ∧ 0 < T₀ ∧
    ∀ (e : ℂ), ‖e‖ = 1 → ∀ T : ℝ, T₀ ≤ T → ∀ x : ℝ,
      |cdfAt e T x - GD x - corrCDF K x / T| ≤ B / T ^ 2

def SharpKol (K : ℝ) : Prop :=
  BddAbove (Set.range (fun x => |corrCDF K x|)) ∧ 0 < lead K ∧
  ∃ B T₀ : ℝ, 0 ≤ B ∧ 0 < T₀ ∧
    ∀ (e : ℂ), ‖e‖ = 1 → ∀ T : ℝ, T₀ ≤ T →
      |kol e T - lead K / T| ≤ B / T ^ 2

def PlanarSchwartz (K : ℝ) : Prop :=
  ∀ ψ : SchwartzMap ℂ ℝ, ∃ B T₀ : ℝ, 0 ≤ B ∧ 0 < T₀ ∧
    ∀ T : ℝ, T₀ ≤ T →
      |(∫ z, ψ z ∂scaledLaw T) - ∫ z, ψ z * approx pD K T z| ≤ B / T ^ 2

def E3 (K : ℝ) : Prop := UniformCDF K ∧ SharpKol K ∧ PlanarSchwartz K

/-- Public target. The coefficient audit below pins the witness to the spectral germ. -/
def T2 : Prop := Offset ∧ ∃ K : ℝ, 0 < K ∧ E3 K

def window (R : ℕ+) : Set ℂ := Ginibre.Dyn.qgBall R
def ordered (R : ℕ+) (m : ℕ) : Measure (Conf × (Fin m → ℂ)) :=
  Ginibre.Dyn.SectorLift.windowJoint μ (window R) m
def windowVolume (R : ℕ+) (m : ℕ) : Measure (Fin m → ℂ) :=
  volume.restrict (Ginibre.Dyn.windowLabels (window R) m)
def vdmSq {m : ℕ} (x : Fin m → ℂ) : ℝ :=
  ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j), ‖x i - x j‖^2

/-- H4 is an uncut ordered-sector statement, separate from cutoff hypotheses. -/
def H4 : Prop :=
  ∀ (R : ℕ+) (m : ℕ), 0 < m →
    ∃ w : Conf × (Fin m → ℂ) → ℝ≥0∞, Measurable w ∧
      ordered R m = ((ordered R m).fst.prod (windowVolume R m)).withDensity w ∧
      ∀ᵐ η ∂(ordered R m).fst, ∃ b : ℝ, 0 < b ∧
        ∀ᵐ x ∂windowVolume R m, ENNReal.ofReal (b * vdmSq x) ≤ w (η,x)

def markValue (e : ℂ) (u : D) (x : ℂ) (ξ : Conf) : ℝ :=
  inner ℝ e x + RF.incl u (GinibrePalm.shift (-x) (Campbell.eraseAt ξ x))

def ChartCycles : Prop :=
  ∀ (e : ℂ) (u : D) (s : ℝ), ‖e‖ = 1 → 0 ≤ s → s < 1 →
    DensityPin e u → (∀ᵐ η ∂ν, rateDensity e u η ≤ s^2) →
    ∀ (R : ℕ+) (m : ℕ), ∀ᵐ p ∂ordered R m,
      ∀ (n : ℕ) (chain : Fin (n+1) ↪ Fin m),
        let ξ := Ginibre.Dyn.SectorLift.reinsert p
        let x := p.2 ∘ chain
        |markValue e u (x (Fin.last n)) ξ - markValue e u (x 0) ξ| ≤
          s * Real.sqrt (‖x (Fin.last n) - x 0‖^2 +
            ∑ j : Fin n, ‖x j.succ - x j.castSucc‖^2)

def H5 : Prop :=
  ∀ (e : ℂ) (u : D), ‖e‖ = 1 → DensityPin e u →
    ¬ ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ ∀ᵐ η ∂ν, rateDensity e u η ≤ s^2

def H6 (L : ModeData) : Prop := 0 < L.K

/-- The acceptance audit identifies the core E4 data, the physical fibre and the
coefficient of its normalized mode with the coefficient used in the endpoint. -/
def T2Audit : Prop :=
  E4WitnessPin ∧
  ∃ (A : FibreData) (L : ModeData) (u u₂ h : D),
    FibrePin A ∧ F1EveryFrequency A ∧ F2 L u ∧ F3Real A L ∧
    H3Static L u u₂ h ∧ CoefficientPin L u h ∧ H6 L ∧ E3 L.K


/-- The physical fibre energy and semigroup decay use the proved Palm gap. -/
theorem ginInf_F4 : F4 fibreData :=
  ginInf_f4_of_intrinsic Palm.p5Targets_holds.1

/-- The actual tilted branch with the computed quartic amplitude and sextic rate. -/
theorem ginInf_F2_F3Real :
    ∃ (L : ModeData) (u : D), F2 L u ∧ F3Real fibreData L ∧
      L.a₄ = tiltedSchurA4 Palm.p5Targets_holds.1 ∧
      L.l₆ = tiltedSchurLambda6 Palm.p5Targets_holds.1 :=
  tilted_F2_F3Real_computed Palm.p5Targets_holds.1

/-- The static clock and its coefficient pins at the actual tilted Ginibre branch. -/
theorem ginInf_staticAudit_unconditional :
    ∃ (L : ModeData) (u : D), F2 L u ∧ F3Real fibreData L ∧
      ∃ u₂ h : D, H2 u u₂ ∧ H3Static L u u₂ h ∧ CoefficientPin L u h :=
  ginInf_actualBranch_staticAudit Palm.p5Targets_holds.1

/-- The centered P7 corrector supplies the finite inverse-rate moment in Offset. -/
theorem ginInf_offset : Offset := by
  obtain ⟨u, hu, _⟩ := PalmCorrector.ginInf_P7 1 (by simp)
  obtain ⟨v, hv, henergy⟩ := hu.2.1
  have h : v = u := RF.injective hv
  subst v
  apply ginInf_offset_of_poisson (u := u)
  exact ⟨hu.1, fun j => by simpa only [inner_neg_left, neg_neg] using henergy j⟩

private theorem energy_left_eq_zero {h : D} (hh : RF.energy h h = 0) (j : D) :
    RF.energy h j = 0 := by
  change Ginibre.Dyn.RelativeForm.energy h h = 0 at hh
  change (1 / 2 : ℝ) *
    (inner ℝ (common h) (common h) + inner ℝ (occ h) (occ h)) = 0 at hh
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
  have hc : ‖common h‖ = 0 := by nlinarith [sq_nonneg ‖occ h‖]
  have ho : ‖occ h‖ = 0 := by nlinarith [sq_nonneg ‖common h‖]
  change (1 / 2 : ℝ) *
    (inner ℝ (common h) (common j) + inner ℝ (occ h) (occ j)) = 0
  simp [norm_eq_zero.mp hc, norm_eq_zero.mp ho]

private theorem h6_of_h5 {L : ModeData} {u u₂ h : D}
    (hstatic : H3Static L u u₂ h) (hH5 : H5) : H6 L := by
  unfold H6
  by_contra! hK
  have hh : RF.energy h h = 0 :=
    le_antisymm (hstatic.2.2.1 ▸ hK) (RF.nonneg h)
  have hdensity := densityPinAll 1 u
  have hr : ∀ᵐ η ∂ν, rateDensity 1 u η - d = 0 := by
    apply ginInf_determiningTests (fun η => rateDensity 1 u η - d)
      (hdensity.2.1.sub (integrable_const d))
    intro j hj
    have hz := hstatic.2.2.2 j hj
    rw [energy_left_eq_zero hh j, mul_zero] at hz
    linarith
  have hdle := Ginibre.Static.DS0.staticDS0.2.2.2.1
  have hdp : 0 ≤ d := le_trans Ginibre.Static.DS0.staticDS0.1.le hdle
  have hdl : d < 1 := by
    have hupper := Ginibre.Static.DS0.dCoef_le_41_47_uncond
    change d ≤ 41 / 47 at hupper
    linarith
  apply hH5 1 u (by simp) hdensity
  refine ⟨Real.sqrt d, Real.sqrt_nonneg _, (Real.sqrt_lt' (by norm_num)).2 ?_, ?_⟩
  · norm_num
    exact hdl
  · rw [Real.sq_sqrt hdp]
    exact hr.mono fun η hη => le_of_eq (sub_eq_zero.mp hη)

private theorem audit_of_H4chain (hH4 : H4) (hchart : H4 → ChartCycles)
    (hH5 : ChartCycles → H5) (hweak : E3 (tiltedSchurK Palm.p5Targets_holds.1)) :
    T2Audit := by
  obtain ⟨L, u, hF2, hF3, _, _⟩ := ginInf_F2_F3Real
  obtain ⟨u₂, h, _, hstatic, hcoeff⟩ :=
    ginInf_staticAudit_of_F2 Palm.p5Targets_holds.1 hF2
  have hK := (tilted_F2_coefficient_pin Palm.p5Targets_holds.1 hF2).1
  exact ⟨e4WitnessPin, fibreData, L, u, u₂, h, ginInf_fibrePin, ginInf_f1EveryFrequency,
    hF2, hF3, hstatic, hcoeff, h6_of_h5 hstatic (hH5 (hchart hH4)), hK ▸ hweak⟩

/-- Conditional assembly of the frozen T2 statement. The window route still
requires H4, both geometric implications, and E3 at the pinned coefficient. -/
theorem ginInf_T2_of_H4chain (hH4 : H4) (hchart : H4 → ChartCycles)
    (hH5 : ChartCycles → H5) (hweak : E3 (tiltedSchurK Palm.p5Targets_holds.1)) : T2 := by
  obtain ⟨_, _, L, _, _, _, _, _, _, _, _, _, hK, he3⟩ :=
    audit_of_H4chain hH4 hchart hH5 hweak
  exact ⟨ginInf_offset, L.K, hK, he3⟩

end Ginibre.Fluct.T2
