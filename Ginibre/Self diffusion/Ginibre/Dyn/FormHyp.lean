import Ginibre.Dyn.SectorLift
import Ginibre.Limit.ExpVoid
import Ginibre.Limit.Invariance
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# dA3: form hypotheses for the Ginibre law

The form has the identity diffusion coefficient. Osada (A.0) therefore uses
the constant witnesses `a₀ = 1` and `c₁ = 1`.
The other fields specialize Osada (A.1), (A.3), [Tagged] (M.2), (M.4), and [Van] (A1), (A2).
-/

namespace Ginibre.Dyn

open Filter MeasureTheory Set Topology
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell
open GinibreLimit Ginibre.Finite
open scoped ENNReal

noncomputable section

/-- A pointwise version of a locally bounded correlation density for the ordered
factorial measure. The real codomain and nonnegativity give the source's range. -/
structure IsLocallyBoundedCorrelation (μ : Measure Conf) (k : ℕ)
    (ρ : (Fin k → ℂ) → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ ρ p
  measurable : Measurable ρ
  locallyIntegrable : LocallyIntegrable ρ volume
  symmetric : ∀ (σ : Equiv.Perm (Fin k)) p, ρ (p ∘ σ) = ρ p
  locallyBounded : ∀ p, ∃ C : ℝ, ∀ᶠ q in 𝓝 p, ρ q ≤ C
  factorialIdentity : factorialMarks μ k = volume.withDensity (ENNReal.ofReal ∘ ρ)

/-- The source translation `ϑₐ` moves every atom by `-a`. -/
def formTranslate (a : ℂ) : Conf → Conf :=
  GinibreLimit.Invariance.mapConf (IsometryEquiv.addRight (-a))

/-- Osada's reference free potential `Φ₀`. -/
def ginibrePhi0 (z : ℂ) : EReal := (‖z‖ ^ 2 : ℝ)

/-- Osada's reference pair potential on displacements, with its positive
infinite value at the only singularity. -/
def ginibrePsi0 (z : ℂ) : EReal :=
  if z = 0 then ⊤ else ((-2 : ℝ) * Real.log ‖z‖ : ℝ)

/-- The free potential for the adopted quasi-Gibbs comparison. -/
def ginibrePhi : ℂ → EReal := ginibrePhi0

/-- The actual pair potential as a function of the two positions. -/
def ginibrePsi (z w : ℂ) : EReal := ginibrePsi0 (z - w)

/-- Osada (A.3), specialized to the two proposed reference potentials and the
positive comparison constants `c₄ = c₅ = 1`. -/
structure GinibrePotentialHypotheses : Prop where
  phiUpper : UpperSemicontinuous ginibrePhi0
  psiUpper : UpperSemicontinuous ginibrePsi0
  phiRange : ∀ z, ginibrePhi0 z ≠ ⊥
  psiRange : ∀ z, ginibrePsi0 z ≠ ⊥
  phiLocallyBoundedBelow : ∀ z, ∃ C : ℝ, ∀ᶠ w in 𝓝 z, (C : EReal) ≤ ginibrePhi0 w
  psiLocallyBoundedBelow : ∀ z, ∃ C : ℝ, ∀ᶠ w in 𝓝 z, (C : EReal) ≤ ginibrePsi0 w
  phiComparison : ∀ z, (((1 : ℝ)⁻¹ : ℝ) : EReal) * ginibrePhi0 z ≤ ginibrePhi z ∧
    ginibrePhi z ≤ ((1 : ℝ) : EReal) * ginibrePhi0 z
  psiComparison : ∀ z w,
    (((1 : ℝ)⁻¹ : ℝ) : EReal) * ginibrePsi0 (z - w) ≤ ginibrePsi z w ∧
      ginibrePsi z w ≤ ((1 : ℝ) : EReal) * ginibrePsi0 (z - w)
  psiEven : ∀ z, ginibrePsi0 z = ginibrePsi0 (-z)
  psiSingularSet : {z | ginibrePsi0 z = ⊤} = ({0} : Set ℂ)
  psiSingularCompact : IsCompact {z | ginibrePsi0 z = ⊤}

/-- The frozen dA3 statement on a configuration law. The value `⊤` denotes
infinite total counting mass. The probability-one form of [Van] (A1) is literal. -/
structure GinibreFormHypotheses (μ : Measure Conf) : Prop where
  correlations : ∀ k : ℕ, ∃ ρ, IsLocallyBoundedCorrelation μ k ρ
  translationInvariant : ∀ a : ℂ, μ.map (formTranslate a) = μ
  infiniteMassOne : μ {ξ | ξ.toMeasure univ = ⊤} = 1
  potentials : GinibrePotentialHypotheses

/-- The determinant is real and nonnegative, and its real part is bounded by
the product of the diagonal values `π⁻ᵏ`. -/
def formCorrelation (k : ℕ) (p : Fin k → ℂ) : ℝ :=
  (Matrix.of fun i j => Kinf (p i) (p j)).det.re

private theorem formCorrelation_continuous (k : ℕ) : Continuous (formCorrelation k) :=
  Complex.continuous_re.comp (GinibreLimit.Moments.continuous_det_Kinf k)

/-- The stronger global bound verifying local boundedness in (A.1), (M.2) and (A2). -/
theorem formCorrelation_le (k : ℕ) (p : Fin k → ℂ) :
    formCorrelation k p ≤ (Real.pi⁻¹) ^ k :=
  (det_Kinf_le k p).2

/-- The continuous symmetric Ginibre determinant is the all-order correlation
density of `ginInf` in the ordered Campbell convention. -/
theorem ginInf_locallyBoundedCorrelation (k : ℕ) :
    IsLocallyBoundedCorrelation (ginInf : Measure Conf) k (formCorrelation k) where
  nonneg p := (Complex.le_def.mp (det_Kinf_le k p).1).1
  measurable := (formCorrelation_continuous k).measurable
  locallyIntegrable := (formCorrelation_continuous k).locallyIntegrable
  symmetric σ p := by
    unfold formCorrelation
    exact congrArg Complex.re
      (Matrix.det_submatrix_equiv_self σ (Matrix.of fun i j => Kinf (p i) (p j)))
  locallyBounded p := ⟨(Real.pi⁻¹) ^ k, Eventually.of_forall (formCorrelation_le k)⟩
  factorialIdentity := factorialMarks_ginInf k

/-- Translation invariance with the sign of [Tagged] and [Van]. -/
theorem ginInf_formTranslate (a : ℂ) :
    (ginInf : Measure Conf).map (formTranslate a) = ginInf :=
  congrArg (fun P : ProbabilityMeasure Conf => (P : Measure Conf))
    (GinibreLimit.Invariance.map_ginInf_translate (-a))

private theorem ginibrePsi0_upper : UpperSemicontinuous ginibrePsi0 := by
  rw [upperSemicontinuous_iff]
  intro z
  by_cases hz : z = 0
  · subst z
    rw [upperSemicontinuousAt_iff]
    simp [ginibrePsi0]
  · have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hlog : ContinuousAt (fun w : ℂ => Real.log ‖w‖) z :=
      (Real.continuousAt_log hnorm).comp continuous_norm.continuousAt
    have hcont : ContinuousAt (fun w : ℂ => (((-2 : ℝ) * Real.log ‖w‖ : ℝ) : EReal)) z :=
      continuous_coe_real_ereal.continuousAt.comp (continuousAt_const.mul hlog)
    have he : (fun w : ℂ => (((-2 : ℝ) * Real.log ‖w‖ : ℝ) : EReal)) =ᶠ[𝓝 z] ginibrePsi0 := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [ginibrePsi0, hw]
    exact (hcont.congr he).upperSemicontinuousAt

private theorem ginibrePsi0_locallyBoundedBelow (z : ℂ) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 z, (C : EReal) ≤ ginibrePsi0 w := by
  refine ⟨-2 * Real.log (‖z‖ + 1), ?_⟩
  filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with w hw
  by_cases hw0 : w = 0
  · simp [ginibrePsi0, hw0]
  · have h : ‖w‖ ≤ ‖z‖ + 1 := by
      have htri := dist_triangle w z 0
      rw [dist_zero_right, dist_zero_right] at htri
      linarith [Metric.mem_ball.mp hw]
    have hlog := Real.log_le_log (norm_pos_iff.mpr hw0) h
    simp only [ginibrePsi0, ite_eq_right hw0, EReal.coe_le_coe_iff]
    linarith

/-- All the specified potential clauses, for the same potentials as the Gaussian
Vandermonde reference in `WindowQG`. -/
theorem ginibre_potentialHypotheses : GinibrePotentialHypotheses := by
  have hSing : {z | ginibrePsi0 z = ⊤} = ({0} : Set ℂ) := by
    ext z
    by_cases hz : z = 0
    · simp [ginibrePsi0, hz]
    · simp only [Set.mem_ofPred_eq, ginibrePsi0, ite_eq_right hz, Set.mem_singleton_iff]
      exact iff_of_false (EReal.coe_ne_top _) hz
  refine ⟨(continuous_coe_real_ereal.comp (continuous_norm.pow 2)).upperSemicontinuous,
    ginibrePsi0_upper, ?_, ?_, ?_, ginibrePsi0_locallyBoundedBelow, ?_, ?_, ?_,
    hSing, hSing ▸ isCompact_singleton⟩
  · intro z
    exact EReal.coe_ne_bot _
  · intro z
    by_cases hz : z = 0
    · simp [ginibrePsi0, hz]
    · simpa only [ginibrePsi0, ite_eq_right hz] using EReal.coe_ne_bot
        ((-2 : ℝ) * Real.log ‖z‖)
  · intro z
    refine ⟨0, Eventually.of_forall fun w => ?_⟩
    simpa only [ginibrePhi0, EReal.coe_le_coe_iff] using sq_nonneg ‖w‖
  · intro z
    simp [ginibrePhi]
  · intro z w
    simp [ginibrePsi]
  · intro z
    simp [ginibrePsi0, norm_neg]

private theorem exists_void_exterior_of_finite (ξ : Conf)
    (hfin : ξ.toMeasure univ ≠ ⊤) :
    ∃ n : ℕ, ξ.toMeasure (Metric.ball (0 : ℂ) (n : ℝ))ᶜ = 0 := by
  have henc : (univ : Set (Occ ξ)).encard ≠ ⊤ := by
    intro h
    apply hfin
    rw [SectorLift.toMeasure_eq_encard ξ MeasurableSet.univ]
    simp [h]
  have hF : (univ : Set (Occ ξ)).Finite := Set.encard_ne_top_iff.mp henc
  have hB : Bornology.IsBounded (range fun u : Occ ξ => u.1) := by
    simpa only [image_univ] using (hF.image (fun u : Occ ξ => u.1)).isBounded
  obtain ⟨r, hr⟩ := hB.subset_ball (0 : ℂ)
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have he : {u : Occ ξ | u.1 ∈ (Metric.ball (0 : ℂ) (n : ℝ))ᶜ} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun u hu =>
      hu (Metric.ball_subset_ball hn.le (hr (mem_range_self u)))
  refine ⟨n, ?_⟩
  rw [SectorLift.toMeasure_eq_encard ξ Metric.isOpen_ball.measurableSet.compl, he]
  simp

private theorem ginInf_void_exterior_eq_zero (r : ℕ) :
    (ginInf : Measure Conf) {ξ | ξ.toMeasure (Metric.ball (0 : ℂ) (r : ℝ))ᶜ = 0} = 0 := by
  let c (n : ℕ) : ℂ := ((r : ℝ) + (n : ℝ) : ℝ)
  have hs (n : ℕ) : Metric.ball (c n) (n : ℝ) ⊆ (Metric.ball (0 : ℂ) (r : ℝ))ᶜ := by
    intro z hz hz'
    have htri := dist_triangle (c n) z (0 : ℂ)
    have hc : dist (c n) 0 = (r : ℝ) + (n : ℝ) := by
      rw [dist_zero_right]
      exact Complex.norm_of_nonneg (by positivity : 0 ≤ (r : ℝ) + (n : ℝ))
    rw [hc, dist_comm (c n) z] at htri
    linarith [Metric.mem_ball.mp hz, Metric.mem_ball.mp hz']
  have H (n : ℕ) : (ginInf : Measure Conf)
      {ξ | ξ.toMeasure (Metric.ball (0 : ℂ) (r : ℝ))ᶜ = 0} ≤
      ENNReal.ofReal (Real.exp (-((n : ℝ) ^ 2))) := calc
    _ ≤ (ginInf : Measure Conf) {ξ | ξ.toMeasure (Metric.ball (c n) (n : ℝ)) = 0} :=
      measure_mono fun ξ hξ => le_antisymm ((measure_mono (hs n)).trans_eq hξ) bot_le
    _ ≤ _ := by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hvol : Real.pi⁻¹ * (volume (Metric.ball (c n) (n : ℝ))).toReal = (n : ℝ) ^ 2 := by
        rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal hn]
        simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
        calc
          Real.pi⁻¹ * ((n : ℝ) ^ 2 * Real.pi) = (Real.pi⁻¹ * Real.pi) * (n : ℝ) ^ 2 := by ring
          _ = _ := by rw [inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
      simpa only [hvol] using GinibreLimit.ExpVoid.ginInf_void_le
        (A := Metric.ball (c n) (n : ℝ)) Metric.isOpen_ball.measurableSet Metric.isBounded_ball
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hel := Real.tendsto_exp_neg_atTop_nhds_zero.comp hpow
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-((n : ℝ) ^ 2))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hel
  exact le_antisymm (ge_of_tendsto hlim (Eventually.of_forall H)) bot_le

/-- The infinite Ginibre law has infinitely many particles almost surely. The
proof uses the void bound on arbitrarily large balls outside each fixed ball. -/
theorem ginInf_ae_infinite :
    ∀ᵐ ξ ∂(ginInf : Measure Conf), ξ.toMeasure univ = ⊤ := by
  have h (n : ℕ) :
      ∀ᵐ ξ ∂(ginInf : Measure Conf), ξ.toMeasure (Metric.ball (0 : ℂ) (n : ℝ))ᶜ ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using ginInf_void_exterior_eq_zero n
  filter_upwards [ae_all_iff.mpr h] with ξ hξ
  by_contra hfinite
  obtain ⟨n, hn⟩ := exists_void_exterior_of_finite ξ hfinite
  exact hξ n hn

/-- [Van] (A1) in its probability-one formulation. -/
theorem ginInf_infinite_mass_one :
    (ginInf : Measure Conf) {ξ | ξ.toMeasure univ = ⊤} = 1 := by
  have hmeas : MeasurableSet {ξ : Conf | ξ.toMeasure univ = ⊤} :=
    measurableSet_eq_fun (measurable_count MeasurableSet.univ) measurable_const
  have hnull : (ginInf : Measure Conf) {ξ | ξ.toMeasure univ = ⊤}ᶜ = 0 :=
    mem_ae_iff.mp ginInf_ae_infinite
  simpa only [hnull, add_zero, measure_univ] using
    (measure_add_measure_compl (μ := (ginInf : Measure Conf)) hmeas)

/-- All of dA3 for the concrete infinite Ginibre law. -/
theorem ginInf_formHypotheses : GinibreFormHypotheses (ginInf : Measure Conf) :=
  ⟨fun k => ⟨formCorrelation k, ginInf_locallyBoundedCorrelation k⟩,
    ginInf_formTranslate, ginInf_infinite_mass_one, ginibre_potentialHypotheses⟩

end
end Ginibre.Dyn
