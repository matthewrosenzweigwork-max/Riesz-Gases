import Ginibre.Fluct.T3ContinuousDDS
import Ginibre.Fluct.T2Assembly
import Ginibre.Fluct.PalmCorrector
import Ginibre.Fluct.RootedHistory
import Ginibre.Dirichlet.LpExtensions

/-! The physical clock on the counted rooted path law. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace ComplexInnerProductSpace ContDiff
open Ginibre.Dyn
open GinibrePalm (palmLaw)
open Ginibre.ConfSpace (Conf)
open Ginibre.Dirichlet.GeneratorMartingale (GeneratorPair)
open Ginibre.Dirichlet.FiltrationTransportGeneric (ambient)
open JointCovariance (JointPath)
open RelativeForm (RelDom relativeForm commonDer occDer forceLp cellAction)
open Ginibre.Fluct (root rootCompleted pairPast Y QCPath SquareMartingale PairMartingale
  timeDensity EnvMartsQC)
local notation "value" => relativeForm.incl
open Ginibre.Fluct.RootedMixedBracket (slotPair dSlot)

namespace Ginibre.Fluct.T3

/-- The T2 occurrence lintegral and the T3 Bochner bracket density agree. -/
def RateDensityAE : Prop :=
  ∀ (e : ℂ) (u : RelDom), T2.rateDensity e u =ᵐ[palmLaw] g e u

def ClockMean : Prop :=
  ∀ (e : ℂ) (u : RelDom), ‖e‖ = 1 → T2.Poisson e u →
    (∫ η, g e u η ∂palmLaw) = d

def DirectionalEigen (L : T2.ModeData) (e : ℂ) (u v : RelDom) : Prop :=
  0 < L.frequencyRadius ∧
  (∀ k : ℝ, |k| < L.frequencyRadius →
    let q : ℂ := (k : ℂ) * e
    (∫ η, T2.valueC (L.vec q) η ∂palmLaw) = 1 ∧
    ∀ j : T2.CD, T2.fibreEnergy q j (L.vec q) =
      (L.eigenvalue q : ℂ) * inner ℂ (T2.inclC j) (T2.inclC (L.vec q))) ∧
  (∃ one : RelDom, value one = Lp.const 2 palmLaw (1 : ℝ) ∧
    Tendsto (fun k : ℝ => ‖L.vec ((k : ℂ) * e) -
      WithLp.toLp 2 (one + (k^2 : ℝ) • v, k • u)‖ / k^2) (𝓝[≠] 0) (𝓝 0)) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, |k| < L.frequencyRadius →
    |L.eigenvalue ((k : ℂ) * e) - (d*k^2/2 - L.K*k^4)| ≤ C * |k|^6

def TiltedPathMartingales (L : T2.ModeData) (e : ℂ) : Prop :=
  ∀ k : ℝ, |k| < L.frequencyRadius →
    let F : ℝ≥0 → JointPath → ℂ := fun t w =>
      Complex.exp (((t : ℝ) * L.eigenvalue ((k : ℂ) * e) : ℝ) +
        Complex.I * (k * scalarDisp e t w : ℝ)) *
      T2.valueC (L.vec ((k : ℂ) * e)) (Y t w)
    PairMartingale (fun t w => (F t w).re) ∧ PairMartingale (fun t w => (F t w).im)

def ClockCorrector (L : T2.ModeData) (e : ℂ) (c : ClockData) : Prop :=
  T2.Poisson e c.u ∧ GeneratorPair relativeForm (value c.u) (-forceLp e) ∧
  (∀ j : RelDom, cellAction e j = d + 2 * E (j-c.u) (j-c.u)) ∧
  T2.H2 c.u c.u₂ ∧
  DirectionalEigen L e c.u c.v ∧ TiltedPathMartingales L e ∧
  c.h = c.v + (1/2 : ℝ) • c.u₂ ∧ L.K = K c ∧
  (∀ j : RelDom, (∃ B : ℝ, ∀ᵐ η ∂palmLaw, |value j η| ≤ B) →
    2 * E c.h j = -(∫ η, (g e c.u η - d) * value j η ∂palmLaw))


/-- Both clock densities select the same integrable occurrence density. -/
theorem ginInf_rateDensityAE : RateDensityAE := by
  intro e u
  have hL : Integrable (fun p : Conf × ℂ => ‖occDer u p‖ ^ 2) GinInst.νs :=
    (Lp.memLp (occDer u)).integrable_norm_pow (p := 2) (by decide)
  have hs : ∀ᵐ η ∂palmLaw, Integrable (fun z => ‖occDer u (η,z)‖ ^ 2) η.toMeasure :=
    ((Measure.integrable_compProd_iff hL.aestronglyMeasurable).mp hL).1
  filter_upwards [hs] with η hη
  simp only [T2.rateDensity, T2.occEnergy, g, slotPair, dSlot, real_inner_self_eq_norm_sq]
  rw [← ofReal_integral_eq_lintegral_ofReal hη (ae_of_all _ fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

/-- The mean bracket rate of the centered Poisson corrector. -/
theorem ginInf_clockMean : ClockMean := by
  intro e u he hu
  exact (integral_congr_ae (ginInf_rateDensityAE e u).symm).trans (T2.rateMean e u he hu).2


section Eigenmode

open T2 T2.Core
open private branchOne branchOne_eq branchOne_incl branchOrthogonal_one branchOrthogonal_sub
  branchOrthogonal_norm branchOrthogonal_eigen branch_rotation_exists branch_jet_data BranchJet
  from Ginibre.Fluct.T2TiltedBranch
open private modeOne_value from Ginibre.Fluct.T2TiltedMode

private theorem branch_equivariant_disk (B : TiltedLocalBranch) :
    ∃ R : ℝ, 0 < R ∧ ∀ (U : ℂ ≃ₗᵢ[ℝ] ℂ) (k : ℂ), ‖k‖ < R →
      B.vec (U.symm k) = modeOrthogonal U (B.vec k) := by
  obtain ⟨ε,hε,huni⟩ := Metric.mem_nhds_iff.mp B.local_unique
  have hv : Tendsto B.vec (𝓝 (0 : ℂ)) (𝓝 branchOne) := by
    rw [branchOne_eq, ← B.vec_zero]
    exact B.smooth_vec.continuousAt
  have hr : Tendsto B.rate (𝓝 (0 : ℂ)) (𝓝 (0 : ℝ)) := by
    rw [← B.rate_zero]
    exact B.smooth_rate.continuousAt
  have hv' := hv.eventually (Metric.ball_mem_nhds branchOne hε)
  have hr' := hr.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (B.eigen.and (hv'.and hr'))
  refine ⟨min ε δ, lt_min hε hδ, ?_⟩
  intro U k hk
  obtain ⟨⟨hm,he⟩,hv₀,hr₀⟩ := hball (show k ∈ Metric.ball 0 δ from by
    rw [Metric.mem_ball, dist_zero_right]
    exact hk.trans_le (min_le_right _ _))
  let v := modeOrthogonal U (B.vec k)
  have hvU : dist v branchOne < ε := by
    rw [dist_eq_norm]
    change ‖modeOrthogonal U (B.vec k) - branchOne‖ < ε
    rw [← branchOrthogonal_one U, ← branchOrthogonal_sub, branchOrthogonal_norm]
    simpa only [Metric.mem_ball, dist_eq_norm] using hv₀
  have hx : (U.symm k,(v,B.rate k)) ∈ Metric.ball
      ((0 : ℂ),(WithLp.toLp 2 (modeOne,(0 : D)),(0 : ℝ))) ε := by
    rw [Metric.mem_ball, ← branchOne_eq, Prod.dist_eq, Prod.dist_eq, max_lt_iff,
      max_lt_iff, dist_zero_right, U.symm.norm_map]
    exact ⟨hk.trans_le (min_le_left _ _), hvU, hr₀⟩
  exact (huni hx ⟨(mode_mean_orthogonal U _).trans hm,
    branchOrthogonal_eigen U k _ _ he⟩).1

private theorem rotated_parameter (U : ℂ ≃ₗᵢ[ℝ] ℂ) (k : ℝ) :
    U.symm (k : ℂ) = (k : ℂ) * U.symm 1 := by
  calc
    U.symm (k : ℂ) = U.symm (k • (1 : ℂ)) := by simp [Complex.real_smul]
    _ = k • U.symm 1 := U.symm.map_smul k 1
    _ = _ := Complex.real_smul

private theorem mode_rotated_jet (L : ModeData) (u : RelDom)
    (hF2 : F2 L u)
    (hrot : ∀ (U : ℂ ≃ₗᵢ[ℝ] ℂ) (k : ℂ), ‖k‖ < L.frequencyRadius →
      L.vec (U.symm k) = modeOrthogonal U (L.vec k))
    (U : ℂ ≃ₗᵢ[ℝ] ℂ) :
    DirectionalEigen L (U.symm 1) (Palm.orthogonalPullback U u)
      (Palm.orthogonalPullback U L.quadratic) := by
  obtain ⟨_, hR, _, he, _, ⟨B,hB,hT⟩, one, hone, hj⟩ := hF2
  have hnorm (k : ℝ) : ‖(k : ℂ) * U.symm 1‖ = |k| := by
    rw [← rotated_parameter, U.symm.norm_map, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨hR, fun k hk => he _ (by rwa [hnorm]), ?_,
    B * L.frequencyRadius^2 + |L.l₆|, by positivity, ?_⟩
  · let P := Palm.orthogonalPullback U
    have hs := GinibrePalmRot.measurePreserving_mapConf_palmLaw U.toIsometryEquiv U.map_zero
    have hone' : value (P one) = Lp.const 2 palmLaw (1 : ℝ) := by
      apply Lp.ext
      refine (Palm.orthogonalPullback_value U one).trans ?_
      have h := Lp.coeFn_const 2 palmLaw (1 : ℝ)
      have h₁ : ⇑(value one) =ᵐ[palmLaw] 1 := hone ▸ h
      exact (hs.quasiMeasurePreserving.ae_eq_comp h₁).trans h.symm
    refine ⟨P one, hone', hj.congr' ?_⟩
    have hsmall : ∀ᶠ k : ℝ in 𝓝[≠] 0, ‖(k : ℂ)‖ < L.frequencyRadius := by
      have ht : Tendsto (fun k : ℝ => |k|) (𝓝[≠] 0) (𝓝 0) := by
        simpa only [abs_zero] using (continuous_abs.continuousAt (x := (0 : ℝ))).mono_left
          nhdsWithin_le_nhds
      simpa only [Complex.norm_real, Real.norm_eq_abs] using ht.eventually (gt_mem_nhds hR)
    filter_upwards [hsmall] with k hk
    rw [← rotated_parameter, hrot U (k : ℂ) hk]
    have hp : modeOrthogonal U (WithLp.toLp 2 (one + (k^2 : ℝ) • L.quadratic, k • u)) =
        WithLp.toLp 2 (P one + (k^2 : ℝ) • P L.quadratic, k • P u) := by
      change WithLp.toLp 2 (P (one + (k^2 : ℝ) • L.quadratic), P (k • u)) = _
      rw [map_add, map_smul, map_smul]
    rw [← hp, ← branchOrthogonal_sub, branchOrthogonal_norm]
  · intro k hk
    have h := (hT ((k : ℂ) * U.symm 1) (by rwa [hnorm])).1
    rw [hnorm] at h
    have heven : |k| ^ 2 = k^2 := by rw [← abs_pow, abs_of_nonneg (sq_nonneg _)]
    have heven' : |k| ^ 4 = k^4 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, heven]
    rw [heven, heven'] at h
    calc
      _ ≤ |L.eigenvalue ((k : ℂ) * U.symm 1) -
          (d * k^2 / 2 - L.K * k^4 + L.l₆ * |k|^6)| + |L.l₆ * |k|^6| := by
        convert abs_add_le (L.eigenvalue ((k : ℂ) * U.symm 1) -
          (d * k^2 / 2 - L.K * k^4 + L.l₆ * |k|^6)) (L.l₆ * |k|^6) using 2
        ring
      _ ≤ B * |k|^8 + |L.l₆| * |k|^6 := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg (abs_nonneg k) 6)]
        gcongr
      _ ≤ _ := by
        rw [add_mul, show (8 : ℕ) = 2 + 6 by decide, pow_add, ← mul_assoc]
        gcongr

private theorem exists_equivariant_mode :
    ∃ (L : ModeData) (u : RelDom), F2 L u ∧ F3Real fibreData L ∧
      (∀ (U : ℂ ≃ₗᵢ[ℝ] ℂ) (k : ℂ), ‖k‖ < L.frequencyRadius →
        L.vec (U.symm k) = modeOrthogonal U (L.vec k)) := by
  have hP5 := Palm.p5Targets_holds.1
  obtain ⟨u, hu, _⟩ := mode_poisson_of_intrinsic hP5 1
  obtain ⟨B⟩ := tilted_local_branch hP5
  obtain ⟨q, hjet, hrate, hamp⟩ := branch_jet_data hP5 B hu
  obtain ⟨R₁, hR₁, he, hrad⟩ := tilted_branch_disk B
  obtain ⟨R₂, C, hR₂, hC, hT⟩ := tilted_branch_taylor B
  obtain ⟨R₃, hR₃, hrot⟩ := branch_equivariant_disk B
  let R := min R₁ (min R₂ R₃)
  let L : ModeData := ⟨B.vec, B.rate, R, -tiltedRateCoefficient B 4,
    tiltedAmplitudeCoefficient B 4, tiltedRateCoefficient B 6, q⟩
  have h₁ : R ≤ R₁ := min_le_left _ _
  have h₂ : R ≤ R₂ := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : R ≤ R₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨L, u, ⟨hu, lt_min hR₁ (lt_min hR₂ hR₃), ?_, ?_, ?_, ⟨C, hC, ?_⟩, ?_⟩,
    ⟨?_, 3/4, 1, by norm_num, zero_le_one, ?_⟩,
    fun U k hk => hrot U k (hk.trans_le h₃)⟩
  · change inclC (B.vec 0) = oneC
    rw [B.vec_zero, ← branchOne_eq, branchOne_incl]
  · intro k hk
    have h := he k (hk.trans_le h₁)
    exact ⟨h.1, h.2.1⟩
  · intro k l hk hkl
    obtain ⟨hh, hn⟩ := hrad k l (hk.trans_le h₁) hkl
    exact ⟨hh, by simp [amp, L, hn]⟩
  · intro k hk
    obtain ⟨hh, hn⟩ := hT k (hk.trans_le h₂)
    rw [hrate] at hh
    rw [hamp] at hn
    constructor
    · convert hh using 3
      dsimp [L]
      ring
    · convert hn using 3
      dsimp [amp, L]
      ring
  · refine ⟨modeOne, modeOne_value, ?_⟩
    have h := (show BranchJet _ _ _ _ from hjet).norm_left.tendsto_div_nhds_zero
    refine (h.mono_left nhdsWithin_le_nhds).congr (fun k => ?_)
    have hp : (WithLp.toLp 2 (modeOne, (0 : D)) + k • WithLp.toLp 2 ((0 : D), u) +
        k ^ 2 • WithLp.toLp 2 (q, (0 : D)) : CD) =
        WithLp.toLp 2 (modeOne + (k ^ 2 : ℝ) • q, k • u) := by
      apply WithLp.ofLp_injective
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul]
      ext <;> simp [add_comm]
    change ‖B.vec (k : ℂ) - _‖ / k ^ 2 = _
    rw [hp]
  · intro k t hk
    exact fibre_semigroup_mode_of_energy k _ _ (he k (hk.trans_le h₁)).2.1 t
  · intro k t hk
    have h := he k (hk.trans_le h₁)
    simpa only [L, amp, one_mul] using
      mode_matrix_remainder hP5 k (B.vec k) (B.rate k) h.1 h.2.1 h.2.2 t

/-- A single normalized fibre mode supplies the graph-norm expansion in every
unit direction on one frequency disk. -/
theorem ginInf_directionalEigen :
    ∃ (L : ModeData) (u : RelDom), F2 L u ∧ F3Real fibreData L ∧
      ∀ e : ℂ, ‖e‖ = 1 → ∃ uₑ vₑ : RelDom, DirectionalEigen L e uₑ vₑ := by
  obtain ⟨L,u,hF2,hF3,hrot⟩ := exists_equivariant_mode
  refine ⟨L,u,hF2,hF3,?_⟩
  intro e he
  obtain ⟨U,hU⟩ := branch_rotation_exists 1 e (by simpa only [norm_one] using he.symm)
  exact ⟨_, _, hU ▸ mode_rotated_jet L u hF2 hrot U⟩

end Eigenmode


section Static

open T2 T2.Core Complex GinibrePalmRot
open Palm (rotateRelative)

private theorem rotate_value (a : Circle) (j : RelDom) :
    ⇑(value (rotateRelative a j)) =ᵐ[palmLaw] ⇑(value j) ∘ rotConf a := by
  rw [rotateRelative_incl]
  exact ae_rotateValue a _

private theorem rotate_poisson (a : Circle) {u : RelDom} (hu : Poisson 1 u) :
    Poisson ((rotation a).symm 1) (rotateRelative a u) := by
  constructor
  · unfold meanValue
    rw [integral_congr_ae (rotate_value a u)]
    exact ((measurePreserving_rotConf_palmLaw a).integral_comp' (value u)).trans hu.1
  · intro j
    obtain ⟨j, rfl⟩ := rotateRelative_surjective a j
    rw [rotateRelative_energy, rotateRelative_incl, ← rotateValue_force,
      (rotateValue a).inner_map_map]
    exact hu.2 j

private theorem occEnergy_rotate (a : Circle) (u : RelDom) :
    occEnergy (rotateRelative a u) =ᵐ[palmLaw] occEnergy u ∘ rotConf a := by
  have h := Measure.ae_ae_of_ae_compProd
    (μ := palmLaw) (κ := Ginibre.ConfSpace.Campbell.confKernel)
    (rotateRelative_occ a u)
  filter_upwards [h] with η hη
  unfold occEnergy
  change (∫⁻ z, ENNReal.ofReal (‖occ (rotateRelative a u) (η,z)‖ ^ 2) ∂η.toMeasure) =
    ∫⁻ z, ENNReal.ofReal (‖occ u (rotConf a η,z)‖ ^ 2) ∂(Measure.map (rotation a) η.toMeasure)
  have hm : Measurable (fun z => ENNReal.ofReal (‖occ u (rotConf a η,z)‖ ^ 2)) :=
    (((Lp.stronglyMeasurable (occ u)).measurable.comp
      (measurable_const.prodMk measurable_id)).norm.pow_const 2).ennreal_ofReal
  rw [lintegral_map hm (rotation a).continuous.measurable]
  apply lintegral_congr_ae
  filter_upwards [hη] with z hz
  rw [hz, (rotation a).symm.norm_map]
  rfl

private theorem gamma_rotate (a : Circle) (u : RelDom) :
    gamma (rotateRelative a u) =ᵐ[palmLaw] gamma u ∘ rotConf a := by
  filter_upwards [occEnergy_rotate a u, rotateRelative_common a u] with η h₁ h₂
  simp only [gamma, Function.comp_apply] at h₁ ⊢
  rw [h₁, h₂, (rotation a).symm.norm_map]

private theorem rateDensity_rotate (a : Circle) (e : ℂ) (u : RelDom) :
    rateDensity ((rotation a).symm e) (rotateRelative a u) =ᵐ[palmLaw]
      rateDensity e u ∘ rotConf a := by
  filter_upwards [occEnergy_rotate a u, rotateRelative_common a u] with η h₁ h₂
  simp only [rateDensity, Function.comp_apply] at h₁ ⊢
  rw [h₁, h₂, ← map_sub, (rotation a).symm.norm_map]

private theorem squarePin_rotate (a : Circle) {u u₂ : RelDom} (hs : SquarePin u u₂) :
    SquarePin (rotateRelative a u) (rotateRelative a u₂) := by
  let hν := (measurePreserving_rotConf_palmLaw a).quasiMeasurePreserving
  let hνs := (measurePreserving_markedIsoEquiv_of_marking (rotIso a) (rotIso_zero a)
    GinInst.ginMarkingId).quasiMeasurePreserving
  have hv := rotate_value a u
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hv, rotate_value a u₂, hν.ae_eq_comp hs.1] with η h₁ h₂ h₃
    rw [h₂, h₁]
    exact h₃
  · filter_upwards [hv, rotateRelative_common a u, rotateRelative_common a u₂,
      hν.ae_eq_comp hs.2.1] with η h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, ← map_smul]
    exact congrArg (rotation a).symm h₄
  · filter_upwards [staticClock_ae_fst hv, rotateRelative_occ a u, rotateRelative_occ a u₂,
      hνs.ae_eq_comp hs.2.2] with p h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, ← map_smul]
    exact congrArg (rotation a).symm h₄

private theorem H2_rotate (a : Circle) {u u₂ : RelDom} (hs : H2 u u₂) :
    H2 (rotateRelative a u) (rotateRelative a u₂) := by
  let hν := measurePreserving_rotConf_palmLaw a
  have hv := rotate_value a u
  have hcomp (f : ℝ → ℝ) :
      (fun η => f (value (rotateRelative a u) η)) =ᵐ[palmLaw]
        (fun η => f (value u η)) ∘ rotConf a := hv.fun_comp f
  have hI (f : ℝ → ℝ) :
      (∫ η, f (value (rotateRelative a u) η) ∂palmLaw) =
        ∫ η, f (value u η) ∂palmLaw :=
    (integral_congr_ae (hcomp f)).trans (hν.integral_comp' (fun η => f (value u η)))
  refine ⟨squarePin_rotate a hs.1, ?_, ?_, ?_⟩
  · intro χ hχ hχ₀ hχB
    have h : (fun η => χ (value (rotateRelative a u) η) * gamma (rotateRelative a u) η)
        =ᵐ[palmLaw] (fun η => χ (value u (rotConf a η)) * gamma u (rotConf a η)) :=
      (hcomp χ).mul (gamma_rotate a u)
    rw [integral_congr_ae h, hν.integral_comp' (fun η => χ (value u η) * gamma u η), hI χ]
    exact hs.2.1 χ hχ hχ₀ hχB
  · intro F hF hFL
    change (∫ η, (F (value (rotateRelative a u) η) -
      (∫ ξ, F (value (rotateRelative a u) ξ) ∂palmLaw)) ^ 2 ∂palmLaw) ≤ _
    rw [hI F]
    rw [hI (fun s => (F s - (∫ ξ, F (value u ξ) ∂palmLaw)) ^ 2)]
    change _ ≤ (∫ η, (fun s : ℝ => |deriv F s| ^ 2) (value (rotateRelative a u) η) ∂palmLaw) / 2
    rw [hI (fun s => |deriv F s| ^ 2)]
    exact hs.2.2.1 F hF hFL
  · intro s hs₀ hs₁
    have h := hs.2.2.2 s hs₀ hs₁
    exact ((hν.integrable_comp h.aestronglyMeasurable).2 h).congr
      (hcomp (fun r => Real.exp (s * |r|))).symm

/-- The oriented static clauses of the clock corrector, with the same mode
in every direction and the same coefficient as in its spectral expansion. -/
def DirectionalClockStatic : Prop :=
  ∃ (L : ModeData) (u : RelDom), F2 L u ∧ F3Real fibreData L ∧
    ∀ e : ℂ, ‖e‖ = 1 → ∃ uₑ u₂ v h : RelDom,
      Poisson e uₑ ∧ GeneratorPair relativeForm (value uₑ) (-forceLp e) ∧
      (∀ j : RelDom, cellAction e j = d + 2 * E (j-uₑ) (j-uₑ)) ∧
      H2 uₑ u₂ ∧ DirectionalEigen L e uₑ v ∧
      h = v + (1/2 : ℝ) • u₂ ∧ L.K = E h h ∧
      ∀ j : RelDom, (∃ B : ℝ, ∀ᵐ η ∂palmLaw, |value j η| ≤ B) →
        2 * E h j = -(∫ η, (g e uₑ η - d) * value j η ∂palmLaw)

/-- Transport the weak equation and the square-rule in both derivative slots
from the horizontal solution to each unit direction. -/
theorem ginInf_directionalClockStatic : DirectionalClockStatic := by
  obtain ⟨L,u,hF2,hF3,hrot⟩ := exists_equivariant_mode
  obtain ⟨s,h,hH2,⟨hh,_,hK,hweak⟩,_⟩ :=
    ginInf_staticAudit_of_F2 Palm.p5Targets_holds.1 hF2
  refine ⟨L,u,hF2,hF3,?_⟩
  intro e he
  let a : Circle := ⟨1 / e, by
    change dist (1 / e) 0 = 1
    rw [dist_zero_right, norm_div, he, norm_one, div_one]⟩
  have ha : (rotation a).symm 1 = e := by
    apply (rotation a).injective
    rw [LinearIsometryEquiv.apply_symm_apply, rotation_apply]
    exact (div_mul_cancel₀ 1 (norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero))).symm
  have hp := ha ▸ rotate_poisson a hF2.1
  have hm := ha ▸ mode_rotated_jet L u hF2 hrot (rotation a)
  obtain ⟨j,hj,_⟩ := PalmCorrector.ginInf_P7 e he
  have hjp : Poisson e j := by
    refine ⟨hj.1, ?_⟩
    obtain ⟨v,hv,h⟩ := hj.2.1
    have hEq := relativeForm.injective hv
    subst v
    intro i
    simpa only [inner_neg_left, neg_neg] using h i
  obtain ⟨base,_,huniq⟩ := mode_poisson_of_intrinsic Palm.p5Targets_holds.1 e
  have hjEq : j = rotateRelative a u := (huniq _ hjp).trans (huniq _ hp).symm
  subst j
  refine ⟨rotateRelative a u, rotateRelative a s, rotateRelative a L.quadratic,
    rotateRelative a h, hp, hj.2.1, hj.2.2, H2_rotate a hH2, hm, ?_, ?_, ?_⟩
  · rw [hh, map_add, map_smul]
  · rwa [rotateRelative_energy]
  · intro j hjbd
    obtain ⟨i,rfl⟩ := rotateRelative_surjective a j
    obtain ⟨B,hB⟩ := hjbd
    let hν := measurePreserving_rotConf_palmLaw a
    have hi : ∀ᵐ η ∂palmLaw, |value i (rotConf a η)| ≤ B := by
      filter_upwards [hB, rotate_value a i] with η h₁ h₂
      rwa [h₂] at h₁
    have hi' : ∀ᵐ η ∂palmLaw, |value i η| ≤ B := by
      have hmap := (ae_map_iff hν.measurable.aemeasurable
        (p := fun η => |value i η| ≤ B)
        (measurableSet_le (Lp.stronglyMeasurable (value i)).measurable.abs measurable_const)).mpr hi
      rwa [hν.map_eq] at hmap
    rw [← ha, rotateRelative_energy]
    have hg : g ((rotation a).symm 1) (rotateRelative a u) =ᵐ[palmLaw]
        rateDensity 1 u ∘ rotConf a :=
      (ginInf_rateDensityAE _ _).symm.trans (rateDensity_rotate a 1 u)
    have hmul : (fun η => (g ((rotation a).symm 1) (rotateRelative a u) η - d) *
        value (rotateRelative a i) η) =ᵐ[palmLaw]
        (fun η => (rateDensity 1 u (rotConf a η) - d) * value i (rotConf a η)) :=
      (hg.sub (EventuallyEq.rfl (f := fun _ : Conf => d))).mul (rotate_value a i)
    rw [integral_congr_ae hmul,
      hν.integral_comp' (fun η => (rateDensity 1 u η - d) * value i η)]
    exact hweak i ⟨B,hi'⟩

end Static


section ClockPaths

open RootedMixedBracket (slotPair_measurable slotPair_integrable timeDensity_intervalIntegrable
  timeDensity_continuous_ae)
open Ginibre.Dirichlet.FiltrationTransportGeneric (history_eval)
open Ginibre.Dirichlet.DiffusionUniqueness (ev)
open Ginibre.Fluct.RelativeDynkin (history)

theorem clockDensity_measurable (e : ℂ) (u : RelDom) : Measurable (g e u) :=
  slotPair_measurable e e u u

theorem clockDensity_integrable (e : ℂ) (u : RelDom) : Integrable (g e u) palmLaw :=
  slotPair_integrable e e u u

theorem clockDensity_nonneg (e : ℂ) (u : RelDom) (η : Conf) : 0 ≤ g e u η := by
  simp only [g, slotPair, real_inner_self_eq_norm_sq]
  exact add_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

private theorem clock_eval_measurable {f : Conf → ℝ} (hf : Measurable f) (t : ℝ≥0) :
    Measurable (timeDensity f t) := by
  have h := hf.comp RelativeDynkin.measurable_time_Y
  rw [show timeDensity f t = (fun w => ∫ r in Ioc (0 : ℝ) (t : ℝ), f (Y r.toNNReal w)) from
    funext fun w => intervalIntegral.integral_of_le (f := fun r => f (Y r.toNNReal w)) t.2]
  exact (h.stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ioc 0 (t : ℝ)))).measurable

/-- A Borel continuous clock realizes the occupation integral at every time
on a single full rooted event. -/
theorem exists_clockPath (e : ℂ) (u : RelDom) :
    ∃ p : JointPath → ScalarPath, Measurable p ∧
      ∀ᵐ w ∂root, ∀ t : ℝ≥0, timeDensity (g e u) t w = p w t := by
  classical
  let B := {w : JointPath | ¬ Continuous (fun t => timeDensity (g e u) t w)}
  have hB : root B = 0 := measure_eq_zero_iff_ae_notMem.mpr <|
    (timeDensity_continuous_ae (clockDensity_measurable e u)
      (clockDensity_integrable e u)).mono fun _ h => fun hn => hn h
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null hB
  let p (w : JointPath) : ScalarPath :=
    if hw : w ∈ N then 0 else ⟨fun t => timeDensity (g e u) t w, by
      by_contra hb
      exact hw (hN hb)⟩
  refine ⟨p, ContinuousMap.measurable_iff_eval.mpr fun t => ?_, ?_⟩
  · convert ((clock_eval_measurable (clockDensity_measurable e u) t).indicator hNm.compl) using 1
    funext w
    by_cases hw : w ∈ N <;> simp [p, hw]
  · exact (measure_eq_zero_iff_ae_notMem.mp hN0).mono fun w hw t => by simp [p, hw]

theorem clock_mono_ae (e : ℂ) (c : ClockData) :
    ∀ᵐ w ∂root, Monotone (fun t => A e c t w) ∧ A e c 0 w = 0 := by
  filter_upwards [timeDensity_intervalIntegrable (clockDensity_measurable e c.u)
    (clockDensity_integrable e c.u)] with w hw
  refine ⟨?_, by simp [A, timeDensity]⟩
  intro s t hst
  have hI := intervalIntegral.integral_add_adjacent_intervals (hw s)
    ((hw s).symm.trans (hw t))
  have hp := intervalIntegral.integral_nonneg_of_forall
    (μ := volume) (show (s : ℝ) ≤ (t : ℝ) from hst)
    (fun r : ℝ => clockDensity_nonneg e c.u (Y r.toNNReal w))
  change (∫ r in (0 : ℝ)..(s : ℝ), g e c.u (Y r.toNNReal w)) ≤
    ∫ r in (0 : ℝ)..(t : ℝ), g e c.u (Y r.toNNReal w)
  rw [← hI]
  linarith

private theorem h1_square_of_qcPath {e : ℂ} {u : RelDom} {f : Conf → ℝ}
    {p : JointPath → ScalarPath} (hp : QCPath u f p)
    {m : RealProcess} (hm : SquareMartingale m)
    (heq : ∀ᵐ w ∂root, ∀ t : ℝ≥0, m t w = scalarDisp e t w + p w t - p w 0) :
    SquareMartingale (fun t w => scalarDisp e t w + p w t - p w 0) := by
  let U : RealProcess := fun t w => scalarDisp e t w + p w t - p w 0
  have hU (t : ℝ≥0) : Measurable[pairPast t] (U t) := by
    have hx (s : ℝ≥0) (hs : s ≤ t) : Measurable[pairPast t] (X s) := by
      have h : Measurable[pairPast s] (ev (X := TaggedCore.Lab) s) :=
        (history_eval (ev (X := TaggedCore.Lab)) (s := s) (t := s) le_rfl).mono
          (fun _ h => ⟨_, h, Filter.EventuallyEq.rfl⟩) le_rfl
      exact h.fst.mono (history.mono hs) le_rfl
    have hz : Measurable[pairPast t] (scalarDisp e t) :=
      measurable_const.inner ((hx t le_rfl).sub (hx 0 zero_le))
    exact (hz.add (hp.2.2.2 t)).sub ((hp.2.2.2 0).mono (history.mono (show 0 ≤ t from zero_le)) le_rfl)
  have hEq (t : ℝ≥0) : m t =ᵐ[rootCompleted] U t := heq.mono fun w hw => hw t
  refine ⟨⟨fun t => ⟨hU t, (hm.1.1 t).2.congr (hEq t)⟩, ?_⟩,
    fun t => (hm.2.1 t).ae_eq (hEq t), ?_⟩
  · intro s t hst S hS
    have hSm := history.le s S hS
    rw [setIntegral_congr_ae hSm ((hEq t).mono fun w hw _ => hw.symm),
      setIntegral_congr_ae hSm ((hEq s).mono fun w hw _ => hw.symm)]
    exact hm.1.2 s t hst S hS
  · filter_upwards [heq, hm.2.2] with w hwe hwm
    simpa only [U, ← hwe] using hwm

/-- The assembled path clauses prior to the signed residual identity and
unboundedness. The martingale is the physical harmonic coordinate. -/
def ClockPathBase (e : ℂ) (c : ClockData) : Prop :=
  QCPath c.u c.uState c.uPath ∧ QCPath c.h c.hState c.hPath ∧
  EnvMartsQC c.envMart ∧ Measurable c.martPath ∧ Measurable c.clockPath ∧
  SquareMartingale (M c) ∧
  (∀ᵐ w ∂root, ∀ t : ℝ≥0,
    M c t w = scalarDisp e t w + c.uPath w t - c.uPath w 0 ∧
    A e c t w = c.clockPath w t) ∧
  (∀ᵐ w ∂root, Monotone (fun t => A e c t w) ∧ A e c 0 w = 0) ∧
  (∫ η, g e c.u η ∂palmLaw) = d

/-- The clock denotes the actual occupation integral. Its drift value in the
signed residual is half the centered bracket rate. -/
def ClockResidual (e : ℂ) (c : ClockData) : Prop :=
  ∀ᵐ w ∂root, ∀ t : ℝ≥0,
    A e c t w - d * (t : ℝ) =
      2 * (c.hPath w t - c.hPath w 0 - c.envMart c.h t w)

/-- Extend the static graph witnesses to Borel continuous clock and
harmonic-coordinate paths under the counted Palm law. -/
theorem exists_clockPathBase {e : ℂ} (he : ‖e‖ = 1) {u : RelDom}
    (hu : T2.Poisson e u) (u₂ v h : RelDom) :
    ∃ c : ClockData, c.u = u ∧ c.u₂ = u₂ ∧ c.v = v ∧ c.h = h ∧ ClockPathBase e c := by
  obtain ⟨m,hm,hH1⟩ := PalmCorrector.ginInf_H1
  obtain ⟨j,f,p,U,hj,hgen,-,hp,hU,hEq,-,-,hmean,-⟩ := hH1 e he
  have hpj : T2.Poisson e j := by
    refine ⟨hj, ?_⟩
    obtain ⟨j',hj',h⟩ := hgen
    have heq := relativeForm.injective hj'
    subst j'
    intro i
    simpa only [inner_neg_left, neg_neg] using h i
  obtain ⟨j₀,_,huniq⟩ := T2.mode_poisson_of_intrinsic Palm.p5Targets_holds.1 e
  have hju : j = u := (huniq _ hpj).trans (huniq _ hu).symm
  subst j
  obtain ⟨fₕ,pₕ,hpₕ⟩ := ginInf_H7Version h
  obtain ⟨clock,hclock,hC⟩ := exists_clockPath e u
  let mart (w : JointPath) : ScalarPath :=
    ⟨fun t => scalarDisp e t w + p w t - p w 0, by
      unfold scalarDisp X RootedSDE.X
      fun_prop⟩
  let c : ClockData := ⟨u,u₂,v,h,f,fₕ,p,pₕ,m,mart,clock⟩
  have hM : Measurable mart := ContinuousMap.measurable_iff_eval.mpr fun t => by
    exact (((measurable_const.inner
      ((ContinuousMap.measurable_eval t).fst.sub (ContinuousMap.measurable_eval 0).fst)).add
      ((ContinuousMap.measurable_eval t).comp hp.2.1)).sub
      ((ContinuousMap.measurable_eval 0).comp hp.2.1))
  refine ⟨c,rfl,rfl,rfl,rfl,hp,hpₕ,hm,hM,hclock,?_,?_,clock_mono_ae e c,hmean⟩
  · exact h1_square_of_qcPath hp hU (hEq.mono fun w hw t => (hw t).1)
  · exact hC.mono fun w hw t => ⟨rfl, hw t⟩

end ClockPaths


section WeakGenerator

open Ginibre.Dyn.RelativeForm (V)
open Ginibre.Dirichlet.ClosedForm (lpPair lp2ToLp1 lpTopToLp2 lpPair_apply coeFn_lp2ToLp1 LpRate)
open private lpPair_lp2ToLp1 from Ginibre.Dirichlet.LpExtensions

private abbrev dirichlet := ginInf_relativeMarkovContraction

private def formApprox (a : ℝ) (ha : 0 < a) (h : RelDom) : RelDom :=
  relativeForm.solve a ha (a • value h)

private def approxDrift (a : ℝ) (ha : 0 < a) (h : RelDom) : V :=
  a • (value (formApprox a ha h) - value h)

private theorem approx_generator (a : ℝ) (ha : 0 < a) (h : RelDom) :
    GeneratorPair relativeForm (value (formApprox a ha h)) (approxDrift a ha h) := by
  refine ⟨_,rfl,fun j => ?_⟩
  have hsol := relativeForm.solve_spec a ha (a • value h) j
  change E (formApprox a ha h) j + a * inner ℝ (value (formApprox a ha h)) (value j) = _ at hsol
  simp only [real_inner_smul_left] at hsol
  dsimp [approxDrift]
  rw [real_inner_smul_left, inner_sub_left]
  linarith

private theorem bounded_lpTop (z : Lp ℝ ⊤ palmLaw) :
    ∃ B : ℝ, ∀ᵐ η ∂palmLaw, |z η| ≤ B := by
  refine ⟨lpNorm (⇑z) (⊤ : ℝ≥0∞) palmLaw, ?_⟩
  simpa only [Real.norm_eq_abs] using (ae_le_lpNorm_exponent_top (Lp.memLp z))

private theorem normalized_weak_drift {f : Conf → ℝ} (hf : Integrable f palmLaw)
    (h : RelDom) (hw : ∀ j : RelDom, (∃ B : ℝ, ∀ᵐ η ∂palmLaw, |value j η| ≤ B) →
      E h j = -(∫ η, f η * value j η ∂palmLaw)) (a : ℝ) (ha : 0 < a) :
    lp2ToLp1 palmLaw (approxDrift a ha h) =
      relativeForm.normalizedResolventLp dirichlet .one a ha (hf.toL1 f) := by
  let b := approxDrift a ha h
  let v := formApprox a ha h
  let y := relativeForm.normalizedResolventLp dirichlet .one a ha (hf.toL1 f)
  have hp (z : Lp ℝ ⊤ palmLaw) : lpPair z (lp2ToLp1 palmLaw b) = lpPair z y := by
    let x := lpTopToLp2 z
    let j := relativeForm.solve a ha (a • x)
    let z' := relativeForm.normalizedResolventLp dirichlet .top a ha z
    have hvj : value j = lpTopToLp2 z' := by
      have hj : value j = relativeForm.normalizedResolvent a ha x := by
        simp [j, Ginibre.Dirichlet.ClosedForm.normalizedResolvent,
          Ginibre.Dirichlet.ClosedForm.resolvent]
      rw [hj]
      apply Subtype.ext
      exact (relativeForm.normalizedResolventLp_compatible dirichlet .top a ha z x rfl).symm
    have htest := hw j (by rw [hvj]; exact bounded_lpTop z')
    have hsolve := relativeForm.solve_spec a ha (a • x) (v - h)
    have hbal := relativeForm.solve_spec a ha (a • value h) j
    change E j (v-h) + a * inner ℝ (value j) (value (v-h)) = _ at hsolve
    change E v j + a * inner ℝ (value v) (value j) = _ at hbal
    simp only [map_sub, inner_sub_right, real_inner_smul_left] at hsolve hbal
    rw [relativeForm.energy_symm j v, relativeForm.energy_symm j h] at hsolve
    simp only [real_inner_comm (value j) (value v),
      real_inner_comm (value j) (value h)] at hbal
    simp only [mul_sub] at hsolve
    have hb : inner ℝ b x = -E h j := by
      change inner ℝ (a • (value v - value h)) x = _
      rw [real_inner_smul_left, inner_sub_left]
      simp only [← real_inner_comm (value v) x, ← real_inner_comm (value h) x, mul_sub]
      linarith
    rw [lpPair_lp2ToLp1, hb, htest, neg_neg]
    have ht := relativeForm.normalizedResolventLp_dual dirichlet ha (hf.toL1 f) z
    change lpPair z y = lpPair z' (hf.toL1 f) at ht
    rw [ht, lpPair_apply, hvj]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toL1] with η hη
    rw [hη, Ginibre.Dirichlet.ClosedForm.coeFn_lpTopToLp2]
  apply Lp.ext
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (L1.integrable_coeFn _) (L1.integrable_coeFn _) ?_
  intro S hS _
  let fS : Conf → ℝ := S.indicator 1
  have hfS : MemLp fS ⊤ palmLaw := (memLp_const 1).indicator hS
  have hPair (f : Lp ℝ 1 palmLaw) :
      lpPair (hfS.toLp fS) f = ∫ η in S, f η ∂palmLaw := by
    rw [lpPair_apply, ← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [hfS.coeFn_toLp] with η hη
    rw [hη]
    by_cases hs : η ∈ S <;> simp [fS, hs]
  simpa only [hPair] using hp (hfS.toLp fS)


open private tendsto_lpRate_val tendsto_of_dense_contractions
  from Ginibre.Dirichlet.LpExtensions

private theorem eApprox_le (a : ℝ) (ha : 0 < a) (h : RelDom) :
    E (formApprox a ha h) (formApprox a ha h) ≤ E h h := by
  let v := formApprox a ha h
  have hspec := relativeForm.solve_spec a ha (a • value h) (v-h)
  change E v (v-h) + a * inner ℝ (value v) (value (v-h)) =
    inner ℝ (a • value h) (value (v-h)) at hspec
  rw [real_inner_smul_left, ← sub_eq_zero] at hspec
  have he : E v (v-h) = -a * ‖value (v-h)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x := value (v-h))]
    simp only [map_sub, inner_sub_left] at hspec ⊢
    linarith
  have hnon := relativeForm.nonneg (v-h)
  simp only [map_sub, LinearMap.sub_apply] at hnon
  rw [relativeForm.energy_symm h v] at hnon
  simp only [map_sub] at he
  have hz : 0 ≤ a * ‖value v - value h‖ ^ 2 := by positivity
  change E v v ≤ E h h
  linarith

private def approxOp (a : LpRate) : RelDom →L[ℝ] RelDom :=
  (relativeForm.solve a.val a.property).comp (a.val • relativeForm.incl)

private theorem approxOp_apply (a : LpRate) (h : RelDom) :
    approxOp a h = formApprox a.val a.property h := rfl

private theorem approxOp_contract (a : LpRate) : ‖approxOp a‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul, approxOp_apply]
  have hV : ‖value (formApprox a.val a.property u)‖ ≤ ‖value u‖ := by
    have h := relativeForm.resolvent_bound a.val a.property (value u)
    change a.val * ‖value (relativeForm.solve a.val a.property (value u))‖ ≤ ‖value u‖ at h
    simpa only [formApprox, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos a.property] using h
  have hD (v : RelDom) : ‖v‖^2 = E v v + ‖value v‖^2 := by
    rw [← real_inner_self_eq_norm_sq, relativeForm.graph_inner, real_inner_self_eq_norm_sq, add_comm]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hV 2
  have hE := eApprox_le a.val a.property u
  have hle : ‖formApprox a.val a.property u‖^2 ≤ ‖u‖^2 := by
    rw [hD, hD]
    linarith
  exact le_of_sq_le_sq hle (norm_nonneg u)

private theorem formApprox_tendsto (h : RelDom) :
    Tendsto (fun a : LpRate => formApprox a.val a.property h) atTop (𝓝 h) := by
  let G := {j : RelDom | ∃ b : V, GeneratorPair relativeForm (value j) b}
  refine tendsto_of_dense_contractions approxOp_contract
    (denseRange_subtype_val.mpr RelativeDynkin.generator_form_dense :
      DenseRange ((↑) : G → RelDom)) ?_ h
  intro j
  obtain ⟨b,u,hu,hb⟩ := j.property
  have heq := relativeForm.injective hu
  subst u
  have hdiff (a : LpRate) :
      approxOp a j.val - j.val = relativeForm.solve a.val a.property b := by
    apply relativeForm.solve_unique a.property
    rw [approxOp_apply]
    intro v
    have he := relativeForm.solve_spec a.val a.property (a.val • value j.val) v
    change E (formApprox a.val a.property j.val) v +
      a.val * inner ℝ (value (formApprox a.val a.property j.val)) (value v) = _ at he
    simp only [map_sub, LinearMap.sub_apply, inner_sub_left, real_inner_smul_left] at he ⊢
    linarith [hb v]
  rw [tendsto_iff_dist_tendsto_zero]
  have hsmall : Tendsto (fun a : LpRate => Real.sqrt (a.val⁻¹ * ‖b‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul, Real.sqrt_zero] using
      ((((tendsto_inv_atTop_zero.comp tendsto_lpRate_val).mul_const (‖b‖ ^ 2))).sqrt)
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hsmall
  filter_upwards [eventually_ge_atTop (⟨1,zero_lt_one⟩ : LpRate)] with a ha
  rw [dist_eq_norm, hdiff]
  let v := relativeForm.solve a.val a.property b
  have hs := relativeForm.solve_spec a.val a.property b v
  change E v v + a.val * inner ℝ (value v) (value v) = _ at hs
  rw [real_inner_self_eq_norm_sq] at hs
  have hg := relativeForm.graph_inner v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hg
  have hbound := relativeForm.resolvent_bound a.val a.property b
  change a.val * ‖value v‖ ≤ ‖b‖ at hbound
  have h₂ : ‖value v‖ ≤ a.val⁻¹ * ‖b‖ := by
    rw [← div_eq_inv_mul, le_div_iff₀ a.property, mul_comm]
    exact hbound
  have h₃ := (real_inner_le_norm b (value v)).trans
    (mul_le_mul_of_nonneg_left h₂ (norm_nonneg b))
  have h₄ := mul_le_mul_of_nonneg_right (show 1 ≤ a.val from ha) (sq_nonneg ‖value v‖)
  have hsq : ‖v‖^2 ≤ a.val⁻¹ * ‖b‖ ^ 2 := by nlinarith
  exact (Real.le_sqrt (norm_nonneg _)
    (mul_nonneg (inv_nonneg.mpr a.property.le) (sq_nonneg _))).2 hsq


open RootedMixedBracket (integral_abs_timeDensity_le timeDensity_continuous_ae
  timeDensity_intervalIntegrable timeDensity_integrable)
open RelativeDynkin (measurePreserving_Y_completed qcPath_eval_eq)
open private lp2ToLp1CLM from Ginibre.Dirichlet.LpExtensions

private theorem integral_abs_le_sqrt_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ w, |f w| ∂μ) ≤ √(∫ w, (f w)^2 ∂μ) := by
  have h : lpNorm f 1 μ ≤ lpNorm f 2 μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hf.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  rw [lpNorm_one_eq_integral_norm hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable] at h
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow,
    Real.rpow_two, sq_abs] using h

private theorem martingale_error {m : RelDom → RealProcess} (hm : EnvMartsQC m)
    (j h : RelDom) (t : ℝ≥0) :
    (∫ w, |m j t w - m h t w| ∂rootCompleted) ≤ √(2 * (t : ℝ) * E (j-h) (j-h)) := by
  let : MeasurableSpace JointPath := ambient root
  have hj := (hm.1 j).2.1 t
  have hh := (hm.1 h).2.1 t
  have hI : (∫ w, (m j t w - m h t w)^2 ∂rootCompleted) = 2 * (t : ℝ) * E (j-h) (j-h) := by
    have I₁ : Integrable (fun w => m j t w * m j t w) rootCompleted := hj.integrable_mul hj
    have I₂ : Integrable (fun w => 2 * (m j t w * m h t w)) rootCompleted :=
      (hj.integrable_mul hh).const_mul 2
    have I₃ : Integrable (fun w => m h t w * m h t w) rootCompleted := hh.integrable_mul hh
    have I₁₂ : Integrable (fun w => m j t w * m j t w - 2 * (m j t w * m h t w)) rootCompleted :=
      I₁.sub I₂
    rw [show (fun w => (m j t w - m h t w)^2) =
        (fun w => m j t w * m j t w - 2 * (m j t w * m h t w) + m h t w * m h t w) by
        funext w; ring, integral_add I₁₂ I₃, integral_sub I₁ I₂,
      integral_const_mul, hm.2.2 j j t, hm.2.2 j h t, hm.2.2 h h t]
    simp only [map_sub, LinearMap.sub_apply]
    rw [relativeForm.energy_symm h j]
    ring
  rw [← hI]
  exact integral_abs_le_sqrt_sq (hj.sub hh)

private theorem qcPath_error {j h : RelDom} {f k : Conf → ℝ}
    {p q : JointPath → ScalarPath} (hp : QCPath j f p) (hq : QCPath h k q) (t : ℝ≥0) :
    (∫ w, |p w t - q w t| ∂rootCompleted) = ‖lp2ToLp1 palmLaw (value j - value h)‖ := by
  let : MeasurableSpace JointPath := ambient root
  let f := fun η => |value j η - value h η|
  have hY := measurePreserving_Y_completed t
  calc
    _ = ∫ w, f (Y t w) ∂rootCompleted := by
      apply integral_congr_ae
      filter_upwards [qcPath_eval_eq hp t, qcPath_eval_eq hq t] with w hw hw'
      rw [hw,hw']
    _ = ∫ η, f η ∂palmLaw := by
      have hf : Measurable f :=
        ((Lp.stronglyMeasurable (value j)).measurable.sub
          (Lp.stronglyMeasurable (value h)).measurable).abs
      rw [← hY.map_eq, integral_map hY.measurable.aemeasurable hf.aestronglyMeasurable]
    _ = _ := by
      rw [L1.norm_eq_integral_norm, coeFn_lp2ToLp1]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (value j) (value h)] with η hη
      simp only [hη, Pi.sub_apply, f, Real.norm_eq_abs]

private theorem timeDensity_error (t : ℝ≥0) {f k : Conf → ℝ}
    (hf : Measurable f) (hk : Measurable k) (hi : Integrable f palmLaw) (hj : Integrable k palmLaw) :
    (∫ w, |timeDensity f t w - timeDensity k t w| ∂rootCompleted) ≤
      (t : ℝ) * ‖hi.toL1 f - hj.toL1 k‖ := by
  let : MeasurableSpace JointPath := ambient root
  have he : (fun w => |timeDensity f t w - timeDensity k t w|) =ᵐ[rootCompleted]
      fun w => |timeDensity (f-k) t w| := by
    have hh : ∀ᵐ w ∂root, timeDensity (f-k) t w = timeDensity f t w - timeDensity k t w := by
      filter_upwards [timeDensity_intervalIntegrable hf hi,
        timeDensity_intervalIntegrable hk hj] with w hfw hkw
      exact intervalIntegral.integral_sub (hfw t) (hkw t)
    exact (show ∀ᵐ w ∂rootCompleted, _ from hh).mono fun w hw => congrArg abs hw.symm
  rw [integral_congr_ae he]
  have hnorm : ‖hi.toL1 f - hj.toL1 k‖ = ∫ η, |f η - k η| ∂palmLaw := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (hi.toL1 f) (hj.toL1 k), hi.coeFn_toL1, hj.coeFn_toL1]
      with η h₁ h₂ h₃
    simp only [Real.norm_eq_abs, h₁, Pi.sub_apply, h₂, h₃]
  rw [hnorm]
  exact integral_abs_timeDensity_le (hf.sub hk) (hi.sub hj) t

/-- The weak equation with integrable drift identifies the continuous
environment martingale on a single full rooted event. -/
theorem weak_generator_path {m : RelDom → RealProcess} (hm : EnvMartsQC m)
    {f : Conf → ℝ} (hf : Measurable f) (hi : Integrable f palmLaw)
    {h : RelDom} {v : JointPath → ScalarPath} {j : Conf → ℝ} (hv : QCPath h j v)
    (hw : ∀ k : RelDom, (∃ B : ℝ, ∀ᵐ η ∂palmLaw, |value k η| ≤ B) →
      E h k = -(∫ η, f η * value k η ∂palmLaw)) :
    ∀ᵐ w ∂root, ∀ t : ℝ≥0, m h t w = v w t - v w 0 - timeDensity f t w := by
  let u (a : LpRate) := formApprox a.val a.property h
  let b (a : LpRate) := approxDrift a.val a.property h
  choose f' p hp hpt using fun a : LpRate => hm.2.1 (u a) (b a)
    (approx_generator a.val a.property h)
  have hu : Tendsto u atTop (𝓝 h) := formApprox_tendsto h
  have hb : Tendsto (fun a => lp2ToLp1 palmLaw (b a)) atTop (𝓝 (hi.toL1 f)) := by
    have he (a : LpRate) := normalized_weak_drift hi h hw a.val a.property
    exact (relativeForm.tendsto_normalizedResolventLp_one dirichlet (hi.toL1 f)).congr
      (fun a => (he a).symm)
  have hbmem (a : LpRate) : Integrable (⇑(b a)) palmLaw :=
    (Lp.memLp (b a)).integrable (by norm_num)
  have hb1 (a : LpRate) : (hbmem a).toL1 (b a) = lp2ToLp1 palmLaw (b a) :=
    Lp.ext (hbmem a).coeFn_toL1
  have fixed (t : ℝ≥0) :
      ∀ᵐ w ∂root, m h t w = v w t - v w 0 - timeDensity f t w := by
    let : MeasurableSpace JointPath := ambient root
    let err := fun w => m h t w - (v w t - v w 0 - timeDensity f t w)
    have hvc (r : ℝ≥0) : Integrable (fun w => v w r) rootCompleted :=
      (((measurePreserving_Y_completed r).integrable_comp
        (Lp.aestronglyMeasurable (value h))).mpr ((Lp.memLp _).integrable (by norm_num))).congr
          (qcPath_eval_eq hv r).symm
    have hierr : Integrable err rootCompleted :=
      ((hm.1 h).1.1 t).2.sub (((hvc t).sub (hvc 0)).sub (timeDensity_integrable hf hi t))
    let B (a : LpRate) :=
      √(2*(t:ℝ)*E (u a-h) (u a-h)) + 2*‖lp2ToLp1 palmLaw (value (u a) - value h)‖ +
        (t:ℝ)*‖lp2ToLp1 palmLaw (b a) - hi.toL1 f‖
    have hB : Tendsto B atTop (𝓝 0) := by
      have he : Tendsto (fun a => u a-h) atTop (𝓝 (0 : RelDom)) := by
        simpa only [sub_self] using hu.sub (tendsto_const_nhds (x := h))
      have hE' (x : RelDom) : E x x = inner ℝ x x - inner ℝ (value x) (value x) := by
        linarith [relativeForm.graph_inner x x]
      have hV' := (relativeForm.incl.continuous.tendsto 0).comp he
      have hE : Tendsto (fun a => E (u a-h) (u a-h)) atTop (𝓝 0) := by
        simp only [hE']
        simpa only [Function.comp_apply, map_zero, inner_zero_left, sub_zero] using
          (he.inner (𝕜 := ℝ) he).sub (hV'.inner (𝕜 := ℝ) hV')
      have hV := ((lp2ToLp1CLM.continuous.tendsto (0 : V)).comp
        ((relativeForm.incl.continuous.tendsto 0).comp he)).norm
      have hD := (hb.sub tendsto_const_nhds (b := hi.toL1 f)).norm
      have hV0 : Tendsto (fun a => ‖lp2ToLp1 palmLaw (value (u a) - value h)‖)
          atTop (𝓝 0) := by
        change Tendsto (fun a => ‖lp2ToLp1CLM (value (u a) - value h)‖) atTop (𝓝 0)
        simpa only [Function.comp_apply, map_zero, norm_zero, map_sub] using hV
      simpa only [B, mul_zero, Real.sqrt_zero, add_zero, zero_add, sub_self, norm_zero] using
        ((hE.const_mul (2 * (t:ℝ))).sqrt.add (hV0.const_mul 2)).add (hD.const_mul (t:ℝ))
    have hle (a : LpRate) : (∫ w, |err w| ∂rootCompleted) ≤ B a := by
      have hpc (r : ℝ≥0) : Integrable (fun w => p a w r) rootCompleted :=
        (((measurePreserving_Y_completed r).integrable_comp
          (Lp.aestronglyMeasurable (value (u a)))).mpr
            ((Lp.memLp _).integrable (by norm_num))).congr (qcPath_eval_eq (hp a) r).symm
      have hbM : Measurable (⇑(b a)) := (Lp.stronglyMeasurable _).measurable
      let P := fun w => |m (u a) t w - m h t w|
      let Q := fun w => |p a w t - v w t|
      let R := fun w => |p a w 0 - v w 0|
      let S := fun w => |timeDensity (b a) t w - timeDensity f t w|
      have hP : Integrable P rootCompleted :=
        (((hm.1 (u a)).1.1 t).2.sub ((hm.1 h).1.1 t).2).abs
      have hQ : Integrable Q rootCompleted := ((hpc t).sub (hvc t)).abs
      have hR : Integrable R rootCompleted := ((hpc 0).sub (hvc 0)).abs
      have hS : Integrable S rootCompleted :=
        ((timeDensity_integrable hbM (hbmem a) t).sub (timeDensity_integrable hf hi t)).abs
      calc
        _ ≤ ∫ w, P w + Q w + R w + S w ∂rootCompleted := by
          apply integral_mono_ae hierr.abs (((hP.add hQ).add hR).add hS)
          filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from hpt a] with w heq
          have he : err w = -(m (u a) t w - m h t w) + (p a w t - v w t) -
              (p a w 0 - v w 0) - (timeDensity (b a) t w - timeDensity f t w) := by
            dsimp [err]
            rw [heq t]
            ring
          rw [he]
          dsimp [P, Q, R, S]
          let x := m (u a) t w - m h t w
          let y := p a w t - v w t
          let z := p a w 0 - v w 0
          let a' := timeDensity (b a) t w - timeDensity f t w
          change |-x + y - z - a'| ≤ |x| + |y| + |z| + |a'|
          have h₁ := abs_sub (-x + y - z) a'
          have h₂ := abs_sub (-x + y) z
          have h₃ := abs_add_le (-x) y
          rw [abs_neg] at h₃
          linarith
        _ ≤ _ := by
          have hsum : (∫ w, P w + Q w + R w + S w ∂rootCompleted) =
              (∫ w, P w ∂rootCompleted) + (∫ w, Q w ∂rootCompleted) +
                (∫ w, R w ∂rootCompleted) + ∫ w, S w ∂rootCompleted := by
            calc
              _ = (∫ w, P w + Q w + R w ∂rootCompleted) + ∫ w, S w ∂rootCompleted := by
                simpa only [Pi.add_apply] using integral_add ((hP.add hQ).add hR) hS
              _ = (∫ w, P w + Q w ∂rootCompleted) + (∫ w, R w ∂rootCompleted) +
                  ∫ w, S w ∂rootCompleted := by
                rw [show (∫ w, P w + Q w + R w ∂rootCompleted) =
                  (∫ w, P w + Q w ∂rootCompleted) + ∫ w, R w ∂rootCompleted from
                    integral_add (hP.add hQ) hR]
              _ = _ := by rw [integral_add hP hQ]
          rw [hsum]
          have h₁ := martingale_error hm (u a) h t
          have h₂ := qcPath_error (hp a) hv t
          have h₃ := qcPath_error (hp a) hv 0
          have h₄ := timeDensity_error t hbM hf (hbmem a) hi
          rw [hb1 a] at h₄
          dsimp [B, P, Q, R, S]
          linarith
    have hz : (∫ w, |err w| ∂rootCompleted) = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hB (.of_forall hle)) (integral_nonneg fun w => abs_nonneg _)
    exact ((integral_eq_zero_iff_of_nonneg (fun w => abs_nonneg (err w)) hierr.abs).mp hz).mono
      fun w hw => sub_eq_zero.mp (abs_eq_zero.mp hw)
  let r (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal
  have hdense : DenseRange r :=
    (Function.Surjective.denseRange (f := Real.toNNReal) (fun x => ⟨x, Real.toNNReal_coe⟩)).comp
      Rat.denseRange_cast continuous_real_toNNReal
  filter_upwards [ae_all_iff.mpr (fun q : ℚ => fixed (r q)), (hm.1 h).2.2,
    timeDensity_continuous_ae hf hi] with w hq hM hD
  have hc : IsClosed {t | m h t w = v w t - v w 0 - timeDensity f t w} :=
    isClosed_eq hM.2 (((v w).continuous.sub continuous_const).sub hD)
  have hsub : range r ⊆ {t | m h t w = v w t - v w 0 - timeDensity f t w} := by
    rintro _ ⟨q,rfl⟩
    exact hq q
  have hcl := closure_minimal hsub hc
  rw [hdense.closure_range] at hcl
  exact fun t => hcl (mem_univ t)


/-- The signed residual follows from the bounded-test weak form equation.
The generator drift is `(g - d) / 2`, with the positive generator sign in
the martingale subtraction. -/
theorem clockResidual_of_weak {e : ℂ} {c : ClockData}
    (hm : EnvMartsQC c.envMart) (hh : QCPath c.h c.hState c.hPath)
    (hw : ∀ j : RelDom, (∃ B : ℝ, ∀ᵐ η ∂palmLaw, |value j η| ≤ B) →
      2 * E c.h j = -(∫ η, (g e c.u η - d) * value j η ∂palmLaw)) :
    ClockResidual e c := by
  let f : Conf → ℝ := fun η => (g e c.u η - d) / 2
  have hg := clockDensity_measurable e c.u
  have hi := clockDensity_integrable e c.u
  have hfm : Measurable f := (hg.sub measurable_const).div_const 2
  have hfi : Integrable f palmLaw := (hi.sub (integrable_const d)).div_const 2
  have he (j : RelDom) :
      (∫ η, f η * value j η ∂palmLaw) =
        (∫ η, (g e c.u η - d) * value j η ∂palmLaw) / 2 := by
    simp only [f, div_mul_eq_mul_div, integral_div]
  have hweak (j : RelDom) (hj : ∃ B : ℝ, ∀ᵐ η ∂palmLaw, |value j η| ≤ B) :
      E c.h j = -(∫ η, f η * value j η ∂palmLaw) := by
    rw [he]
    linarith [hw j hj]
  have ht := weak_generator_path hm hfm hfi hh hweak
  filter_upwards [ht, timeDensity_intervalIntegrable hg hi] with w hw hwg
  intro t
  have hD : timeDensity f t w = (A e c t w - (t : ℝ) * d) / 2 := by
    rw [timeDensity, show (fun s : ℝ => f (Y s.toNNReal w)) =
        (fun s : ℝ => (g e c.u (Y s.toNNReal w) - d) / 2) from rfl,
      intervalIntegral.integral_div, intervalIntegral.integral_sub (hwg t) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp [A, timeDensity, smul_eq_mul]
  rw [mul_comm d (t : ℝ)]
  linarith [hw t]

/-- The path clauses of `FormClock` before the later unboundedness proof. -/
theorem ginInf_directionalClockPaths :
    ∃ (L : T2.ModeData) (u : RelDom), T2.F2 L u ∧ T2.F3Real T2.fibreData L ∧
      ∀ e : ℂ, ‖e‖ = 1 → ∃ c : ClockData,
        T2.Poisson e c.u ∧ GeneratorPair relativeForm (value c.u) (-forceLp e) ∧
        (∀ j : RelDom, cellAction e j = d + 2 * E (j-c.u) (j-c.u)) ∧
        T2.H2 c.u c.u₂ ∧ DirectionalEigen L e c.u c.v ∧
        c.h = c.v + (1/2 : ℝ) • c.u₂ ∧ L.K = K c ∧
        (∀ j : RelDom, (∃ B : ℝ, ∀ᵐ η ∂palmLaw, |value j η| ≤ B) →
          2 * E c.h j = -(∫ η, (g e c.u η - d) * value j η ∂palmLaw)) ∧
        ClockPathBase e c ∧ ClockResidual e c := by
  obtain ⟨L,u,hF2,hF3,h⟩ := ginInf_directionalClockStatic
  refine ⟨L,u,hF2,hF3,?_⟩
  intro e he
  obtain ⟨uₑ,u₂,v,h,hp,hG,hcell,hH2,hE,hh,hK,hweak⟩ := h e he
  obtain ⟨c,h₁,h₂,h₃,h₄,hbase⟩ := exists_clockPathBase he hp u₂ v h
  have hcweak (j : RelDom) (hj : ∃ B : ℝ, ∀ᵐ η ∂palmLaw, |value j η| ≤ B) :
      2 * E c.h j = -(∫ η, (g e c.u η - d) * value j η ∂palmLaw) := by
    rw [h₁,h₄]
    exact hweak j hj
  refine ⟨c,?_,?_,?_,?_,?_,?_,?_,hcweak,hbase,
    clockResidual_of_weak hbase.2.2.1 hbase.2.1 hcweak⟩
  · rwa [h₁]
  · rwa [h₁]
  · rwa [h₁]
  · rwa [h₁,h₂]
  · rwa [h₁,h₃]
  · rwa [h₂,h₃,h₄]
  · rwa [K,h₄]

end WeakGenerator


/-- The full clock contract with its later unboundedness clause removed. -/
def FormClockBeforeUnboundedness (e : ℂ) (c : ClockData) : Prop :=
  QCPath c.u c.uState c.uPath ∧ QCPath c.h c.hState c.hPath ∧
  EnvMartsQC c.envMart ∧ Measurable c.martPath ∧ Measurable c.clockPath ∧
  SquareMartingale (M c) ∧
  (∀ᵐ w ∂root, ∀ t : ℝ≥0,
    M c t w = scalarDisp e t w + c.uPath w t - c.uPath w 0 ∧
    A e c t w = c.clockPath w t ∧
    A e c t w - d * (t : ℝ) =
      2 * (c.hPath w t - c.hPath w 0 - c.envMart c.h t w)) ∧
  (∀ᵐ w ∂root, Monotone (fun t => A e c t w) ∧ A e c 0 w = 0) ∧
  (∫ η, g e c.u η ∂palmLaw) = d

theorem formClockBeforeUnboundedness_iff (e : ℂ) (c : ClockData) :
    FormClockBeforeUnboundedness e c ↔ ClockPathBase e c ∧ ClockResidual e c := by
  constructor
  · rintro ⟨hu,hh,he,hm,hc,hs,hP,hmono,hmean⟩
    exact ⟨⟨hu,hh,he,hm,hc,hs,hP.mono fun _ hw t => ⟨(hw t).1,(hw t).2.1⟩,hmono,hmean⟩,
      hP.mono fun _ hw t => (hw t).2.2⟩
  · rintro ⟨⟨hu,hh,he,hm,hc,hs,hP,hmono,hmean⟩,hr⟩
    refine ⟨hu,hh,he,hm,hc,hs,?_,hmono,hmean⟩
    filter_upwards [hP,hr] with w hP hr
    exact fun t => ⟨(hP t).1,(hP t).2,hr t⟩

theorem formClock_iff (e : ℂ) (c : ClockData) :
    FormClock e c ↔ FormClockBeforeUnboundedness e c ∧
      (∀ᵐ w ∂root, Tendsto (fun t => A e c t w) atTop atTop) := by
  constructor
  · rintro ⟨hu,hh,he,hm,hc,hs,hP,hmono,hmean⟩
    exact ⟨⟨hu,hh,he,hm,hc,hs,hP,hmono.mono fun _ hw => ⟨hw.1,hw.2.1⟩,hmean⟩,
      hmono.mono fun _ hw => hw.2.2⟩
  · rintro ⟨⟨hu,hh,he,hm,hc,hs,hP,hmono,hmean⟩,hr⟩
    refine ⟨hu,hh,he,hm,hc,hs,hP,?_,hmean⟩
    filter_upwards [hmono,hr] with w hmono hw
    exact ⟨hmono.1,hmono.2,hw⟩

section TiltedMartingale

open T2 T2.Core Complex
open ProbabilityTheory
open RelativeDynkin (history measurePreserving_Y_completed Y_measurable_history)
open Ginibre.Dirichlet.DiffusionUniqueness (ev shift)
open Ginibre.Dirichlet.FiltrationTransportGeneric (history_eval)
open private inclC_ae from Ginibre.Fluct.T2PartialFourierGraph
open private continuous_phase_right phase_norm tiltedRow tiltedRow_integrand_measurable
  tiltedRow_measurable tiltedRow_bound from Ginibre.Fluct.T2FibreLaw

private theorem X_history {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[pairPast t] (X s) :=
  (history_eval (ev (X := TaggedCore.Lab)) hst).fst.mono
    (fun _ h => ⟨_,h,EventuallyEq.rfl⟩) le_rfl

private theorem twist_measure {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {W : α → ℂ} (hW : Measurable W) (hn : ∀ w, ‖W w‖ = 1)
    {J : α → ℂ} (hJ : Integrable J μ) : Integrable (fun w => W w * J w) μ :=
  hJ.norm.mono' (hW.aestronglyMeasurable.mul hJ.aestronglyMeasurable) <|
    .of_forall fun w => by rw [norm_mul, hn, one_mul]

private theorem realHistory_complex {s : ℝ≥0} {a : JointPath → ℂ}
    (ha : Measurable a) (C : ℝ) (hC : ∀ w, ‖a w‖ ≤ C) :
    ∀ S : Set JointPath, MeasurableSet[pairPast s] S →
      (∫ w in S, a (SegmentLaw.centeredFuture s w) ∂rootCompleted) =
        ∫ w in S, (∫ v, a v ∂rootKernel (Y s w)) ∂rootCompleted := by
  let am : JointPath → ℂ := fun w => ∫ v, a v ∂rootKernel (Y s w)
  have hi (η : Conf) : Integrable a (rootKernel η) :=
    (integrable_const C).mono' ha.aestronglyMeasurable (.of_forall hC)
  have ham : Measurable am :=
    ha.stronglyMeasurable.integral_kernel.measurable.comp (DiscreteCorrector.measurePreserving_Y s).measurable
  have hnorm (w : JointPath) : ‖am w‖ ≤ C := by
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := rootKernel (Y s w)) (.of_forall hC))
  have hRI (η : Conf) :
      (∫ v, (a v).re ∂rootKernel η) = (∫ v, a v ∂rootKernel η).re :=
    reCLM.integral_comp_comm (hi η)
  have hII (η : Conf) :
      (∫ v, (a v).im ∂rootKernel η) = (∫ v, a v ∂rootKernel η).im :=
    imCLM.integral_comp_comm (hi η)
  intro S hS
  have hRe := ginInf_jointHistory s (fun w => (a w).re) (Complex.measurable_re.comp ha)
    ⟨C, fun w => (Complex.abs_re_le_norm _).trans (hC w)⟩ S hS
  have hIm := ginInf_jointHistory s (fun w => (a w).im) (Complex.measurable_im.comp ha)
    ⟨C, fun w => (Complex.abs_im_le_norm _).trans (hC w)⟩ S hS
  let : MeasurableSpace JointPath := ambient root
  have h₁ : Integrable (fun w => a (SegmentLaw.centeredFuture s w)) rootCompleted :=
    (integrable_const C).mono'
      ((ha.comp (SegmentLaw.measurable_centeredFuture s)).mono le_eventuallyMeasurableSpace le_rfl
        |>.aestronglyMeasurable) (.of_forall fun w => hC _)
  have h₂ : Integrable am rootCompleted :=
    (integrable_const C).mono' (ham.mono le_eventuallyMeasurableSpace le_rfl).aestronglyMeasurable
      (.of_forall hnorm)
  apply Complex.ext
  · change reCLM _ = reCLM _
    rw [← reCLM.integral_comp_comm h₁.integrableOn, ← reCLM.integral_comp_comm h₂.integrableOn]
    refine hRe.trans (integral_congr_ae (.of_forall fun w => ?_))
    exact hRI (Y s w)
  · change imCLM _ = imCLM _
    rw [← imCLM.integral_comp_comm h₁.integrableOn, ← imCLM.integral_comp_comm h₂.integrableOn]
    refine hIm.trans (integral_congr_ae (.of_forall fun w => ?_))
    exact hII (Y s w)

private theorem phase_add (q z w : ℂ) : phase q (z+w) = phase q z * phase q w := by
  simp only [phase, inner_add_right, ofReal_add, add_mul, Complex.exp_add]

private theorem future_Y (s h : ℝ≥0) (w : JointPath) :
    Y h (SegmentLaw.centeredFuture s w) = Y (s+h) w := rfl

private theorem future_disp (s h : ℝ≥0) (w : JointPath) :
    disp h (SegmentLaw.centeredFuture s w) = X (s+h) w - X s w := by
  change ((w (s+h)).1 - (w (s+0)).1) - ((w (s+0)).1 - (w (s+0)).1) = _
  simp [X, RootedSDE.X]

private theorem pastTwist {s t : ℝ≥0} (hst : s ≤ t) (q : ℂ) (j : CV)
    (S : Set JointPath) (hS : MeasurableSet[pairPast s] S) :
    (∫ w in S, phase q (disp t w) * j (Y t w) ∂rootCompleted) =
      ∫ w in S, phase q (disp s w) * fibreData.semigroup q (t-s) j (Y s w) ∂rootCompleted := by
  let h := t-s
  have hh : s+h = t := add_tsub_cancel_of_le hst
  let : MeasurableSpace JointPath := ambient root
  have hA (r : ℝ≥0) : Measurable[ambient root] (phase q ∘ disp r) :=
    ((continuous_phase_right q).measurable.comp
      (((ContinuousMap.measurable_eval r).fst.sub (ContinuousMap.measurable_eval 0).fst))).mono
      le_eventuallyMeasurableSpace le_rfl
  have hpast : Measurable[pairPast s] (phase q ∘ disp s) :=
    (continuous_phase_right q).measurable.comp ((X_history (s := s) le_rfl).sub
      (X_history (s := 0) (t := s) zero_le))
  have hY (r : ℝ≥0) := measurePreserving_Y_completed r
  have hSm := history.le s S hS
  let T (r : ℝ≥0) (v : CV) : ℂ :=
    ∫ w in S, phase q (disp r w) * v (Y r w) ∂rootCompleted
  have hT (r : ℝ≥0) : Continuous (T r) := by
    apply LipschitzWith.continuous (K := 1)
    intro v z
    rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul, ENNReal.ofReal_le_ofReal_iff dist_nonneg,
      dist_eq_norm, dist_eq_norm]
    have hint (a : CV) : Integrable (fun w => phase q (disp r w) * a (Y r w)) rootCompleted :=
      twist_measure (hA r) (fun _ => phase_norm _ _)
        (((hY r).integrable_comp (Lp.aestronglyMeasurable a)).2
          ((Lp.memLp a).integrable (by norm_num)))
    dsimp [T]
    rw [← integral_sub (hint v).integrableOn (hint z).integrableOn]
    let f : Conf → ℝ := fun η => ‖v η - z η‖
    have hf : Measurable f := ((Lp.stronglyMeasurable v).measurable.sub
      (Lp.stronglyMeasurable z).measurable).norm
    have hI : Integrable f palmLaw := ((Lp.memLp v).sub (Lp.memLp z)).norm.integrable (by norm_num)
    have hi := ((hY r).integrable_comp hI.aestronglyMeasurable).2 hI
    calc
      _ ≤ ∫ w in S, f (Y r w) ∂rootCompleted :=
        norm_integral_le_of_norm_le hi.integrableOn <| .of_forall fun w => by
          rw [← mul_sub, norm_mul, phase_norm, one_mul]
      _ ≤ ∫ w, f (Y r w) ∂rootCompleted :=
        setIntegral_le_integral hi (Eventually.of_forall fun _ => norm_nonneg _)
      _ = ∫ η, f η ∂palmLaw := by
        rw [← (hY r).map_eq, integral_map (hY r).measurable.aemeasurable hf.aestronglyMeasurable]
      _ ≤ _ := by
        have h₀ : lpNorm (fun η => v η - z η) 1 palmLaw ≤ lpNorm (fun η => v η - z η) 2 palmLaw := by
          rw [← toReal_eLpNorm, ← toReal_eLpNorm]
          exact ENNReal.toReal_mono ((Lp.memLp v).sub (Lp.memLp z)).eLpNorm_ne_top
            (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
        have hM : AEStronglyMeasurable (fun η => v η - z η) palmLaw :=
          ((Lp.memLp v).sub (Lp.memLp z)).aestronglyMeasurable
        rw [lpNorm_one_eq_integral_norm hM] at h₀
        have hn : lpNorm (fun η => v η - z η) 2 palmLaw = ‖v-z‖ := by
          rw [← toReal_eLpNorm, Lp.norm_def]
          exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_sub v z).symm)
        exact h₀.trans_eq hn
  change T t j = T s (fibreData.semigroup q h j)
  apply (Lp.simpleFunc.denseRange (E := ℂ) (μ := palmLaw) (p := 2) (by norm_num)).induction_on
    (p := fun a => T t a = T s (fibreData.semigroup q h a)) j
    (isClosed_eq (hT t) ((hT s).comp (fibreData.semigroup q h).continuous))
  intro v
  let a := Lp.simpleFunc.toSimpleFunc v
  have ha := a.measurable
  have ha₂ := Lp.simpleFunc.memLp v
  have hav : ha₂.toLp a = (v : CV) := Lp.ext <|
    ha₂.coeFn_toLp.trans (Lp.simpleFunc.toSimpleFunc_eq_toFun v)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ η, ‖a η‖ ≤ C := by
    obtain ⟨C, hC⟩ := (a.finite_range.image norm).bddAbove
    exact ⟨C, fun η => hC ⟨a η, ⟨η,rfl⟩,rfl⟩⟩
  let D : JointPath → ℂ := fun w => phase q (disp h w) * a (Y h w)
  have hD : Measurable[ContinuousMap.measurableSpace] D := tiltedRow_integrand_measurable q h ha
  have hDb (w : JointPath) : ‖D w‖ ≤ C := by
    dsimp [D]
    rw [norm_mul, phase_norm, one_mul]
    exact hC _
  let R := fun w => tiltedRow q h a (Y s w)
  let U := D ∘ SegmentLaw.centeredFuture s
  let W := phase q ∘ disp s
  have hU : Integrable U rootCompleted :=
    (integrable_const C).mono'
      ((hD.comp (SegmentLaw.measurable_centeredFuture s)).mono le_eventuallyMeasurableSpace le_rfl
        |>.aestronglyMeasurable) (.of_forall fun w => hDb _)
  have hRh : Measurable[pairPast s] R :=
    (tiltedRow_measurable q h ha).comp (Y_measurable_history le_rfl)
  have hR : Integrable R rootCompleted :=
    (integrable_const C).mono' ((hRh.mono (history.le s) le_rfl).aestronglyMeasurable)
      (.of_forall fun w => tiltedRow_bound q h hC (Y s w))
  have hCE : R =ᵐ[rootCompleted] rootCompleted[U | pairPast s] :=
    ae_eq_condExp_of_forall_setIntegral_eq (history.le s) hU
      (fun _ _ _ => hR.integrableOn) (fun A hA _ => (realHistory_complex hD C hDb A hA).symm)
      hRh.stronglyMeasurable.aestronglyMeasurable
  have hmU := twist_measure (hA s) (fun w => phase_norm q (disp s w)) hU
  have hEq : (∫ w in S, W w * U w ∂rootCompleted) =
      ∫ w in S, W w * R w ∂rootCompleted := by
    rw [← setIntegral_condExp (history.le s) hmU hS]
    have hp := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
      hpast.stronglyMeasurable.aestronglyMeasurable hmU hU
    apply setIntegral_congr_ae hSm
    filter_upwards [hp,hCE] with w hp hc _
    exact (by simpa only [ContinuousLinearMap.mul_apply'] using hp :
      rootCompleted[(fun z => W z * U z) | pairPast s] w = W w * rootCompleted[U | pairPast s] w).trans
        (congrArg (W w * ·) hc.symm)
  have hrow := (hY s).quasiMeasurePreserving.ae_eq_comp
    (ginInf_f1EveryFrequency.2.1 q h a ha₂ ha ⟨C,hC⟩)
  have hvalue := (hY t).quasiMeasurePreserving.ae_eq_comp ha₂.coeFn_toLp
  rw [← hav]
  change (∫ w in S, phase q (disp t w) * ha₂.toLp a (Y t w) ∂rootCompleted) =
    ∫ w in S, W w * fibreData.semigroup q h (ha₂.toLp a) (Y s w) ∂rootCompleted
  calc
    _ = ∫ w in S, W w * U w ∂rootCompleted := by
      apply setIntegral_congr_ae hSm
      filter_upwards [hvalue] with w hw _
      change ha₂.toLp a (Y t w) = a (Y t w) at hw
      rw [hw]
      dsimp [W,U,D]
      rw [future_Y, future_disp, hh, ← mul_assoc, ← phase_add]
      congr 2
      simp only [disp]
      abel
    _ = ∫ w in S, W w * R w ∂rootCompleted := hEq
    _ = _ := by
      apply setIntegral_congr_ae hSm
      filter_upwards [hrow] with w hw _
      exact congrArg (W w * ·) hw.symm


/-- The actual pair history carries both components of the normalized tilted
mode martingale for each signed scalar frequency in the common disk. -/
theorem tiltedPathMartingales_of_f3 {L : ModeData} (hL : F3Real fibreData L)
    {e : ℂ} (he : ‖e‖ = 1) : TiltedPathMartingales L e := by
  intro k hk
  let q : ℂ := (k : ℂ) * e
  let l := L.eigenvalue q
  let v := L.vec q
  let f : ℝ≥0 → JointPath → ℂ := fun t w =>
    Complex.exp (((t : ℝ) * l : ℝ) + Complex.I * (k * scalarDisp e t w : ℝ)) *
      valueC v (Y t w)
  let wphase (t : ℝ≥0) (w : JointPath) := phase q (disp t w)
  have hfac (t : ℝ≥0) (w : JointPath) :
      f t w = (Real.exp ((t : ℝ) * l) : ℂ) * (wphase t w * valueC v (Y t w)) := by
    have hq : q = k • e := by simp [q, Complex.real_smul]
    have hz : inner ℝ q (disp t w) = k * scalarDisp e t w := by
      rw [hq, real_inner_smul_left]
      rfl
    dsimp [f,wphase]
    rw [Complex.exp_add, ← Complex.ofReal_exp, phase, hz, mul_comm Complex.I, mul_assoc]
  have hY (t : ℝ≥0) := measurePreserving_Y_completed t
  have hfM (t : ℝ≥0) : Measurable[pairPast t] (f t) := by
    have hv : Measurable (valueC v) := by
      exact (Complex.continuous_ofReal.measurable.comp
        (Lp.stronglyMeasurable (value v.ofLp.1)).measurable).add
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (Lp.stronglyMeasurable (value v.ofLp.2)).measurable))
    have hphase : Measurable[pairPast t] (wphase t) :=
      (continuous_phase_right q).measurable.comp
        ((X_history le_rfl).sub (X_history (s := 0) (t := t) zero_le))
    have hF : f t = fun w => (Real.exp ((t : ℝ) * l) : ℂ) *
        (wphase t w * valueC v (Y t w)) := funext (hfac t)
    rw [hF]
    exact measurable_const.mul (hphase.mul (hv.comp (Y_measurable_history le_rfl)))
  let : MeasurableSpace JointPath := ambient root
  have hfI (t : ℝ≥0) : Integrable (f t) rootCompleted := by
    have hv : Integrable (valueC v) palmLaw :=
      ((Lp.memLp (inclC v)).integrable (by norm_num)).congr (inclC_ae v)
    have hc := ((hY t).integrable_comp hv.aestronglyMeasurable).mpr hv
    have hRaw : Measurable[ContinuousMap.measurableSpace] (wphase t) :=
      (continuous_phase_right q).measurable.comp
        ((ContinuousMap.measurable_eval t).fst.sub (ContinuousMap.measurable_eval 0).fst)
    have hM : Measurable (wphase t) := hRaw.mono le_eventuallyMeasurableSpace le_rfl
    exact ((twist_measure hM (fun _ => phase_norm _ _) hc).const_mul
      (Real.exp ((t : ℝ) * l) : ℂ)).congr (.of_forall fun w => (hfac t w).symm)
  have hset (s t : ℝ≥0) (hst : s ≤ t) (S : Set JointPath) (hS : MeasurableSet[pairPast s] S) :
      (∫ w in S, f t w ∂rootCompleted) = ∫ w in S, f s w ∂rootCompleted := by
    have hr (r : ℝ≥0) : (∫ w in S, f r w ∂rootCompleted) =
        (Real.exp ((r : ℝ) * l) : ℂ) *
          ∫ w in S, phase q (disp r w) * inclC v (Y r w) ∂rootCompleted := by
      simp_rw [hfac r, wphase, integral_const_mul]
      congr 1
      apply setIntegral_congr_ae (history.le s S hS)
      filter_upwards [(hY r).quasiMeasurePreserving.ae_eq_comp (inclC_ae v)] with w hw _
      exact congrArg (fun z => phase q (disp r w) * z) hw.symm
    have hq : ‖q‖ < L.frequencyRadius := by simpa [q, norm_mul, he, Real.norm_eq_abs] using hk
    have hMode := hL.1 q (t-s) hq
    change fibreData.semigroup q (t-s) (inclC v) =
      (Real.exp (-((t-s : ℝ≥0) : ℝ) * l) : ℂ) • inclC v at hMode
    rw [hr t, hr s, pastTwist hst q (inclC v) S hS, hMode]
    rw [show (∫ w in S, phase q (disp s w) *
        ((Real.exp (-((t-s : ℝ≥0) : ℝ) * l) : ℂ) • inclC v) (Y s w) ∂rootCompleted) =
        (Real.exp (-((t-s : ℝ≥0) : ℝ) * l) : ℂ) *
          ∫ w in S, phase q (disp s w) * inclC v (Y s w) ∂rootCompleted by
      rw [← integral_const_mul]
      apply setIntegral_congr_ae (history.le s S hS)
      filter_upwards [(hY s).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul
        (Real.exp (-((t-s : ℝ≥0) : ℝ) * l) : ℂ) (inclC v))] with w hw _
      change ((Real.exp (-((t-s : ℝ≥0) : ℝ) * l) : ℂ) • inclC v) (Y s w) =
        (Real.exp (-((t-s : ℝ≥0) : ℝ) * l) : ℂ) • inclC v (Y s w) at hw
      rw [hw, smul_eq_mul]
      ring]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    rw [NNReal.coe_sub hst]
    ring
  refine ⟨⟨fun t => ⟨Complex.measurable_re.comp (hfM t), Complex.reCLM.integrable_comp (hfI t)⟩,
    ?_⟩, ⟨fun t => ⟨Complex.measurable_im.comp (hfM t), Complex.imCLM.integrable_comp (hfI t)⟩,
    ?_⟩⟩
  · intro s t hst S hS
    have h := congrArg Complex.reCLM (hset s t hst S hS)
    change (∫ w in S, Complex.reCLM (f t w) ∂rootCompleted) =
      ∫ w in S, Complex.reCLM (f s w) ∂rootCompleted
    rw [Complex.reCLM.integral_comp_comm (hfI t).integrableOn,
      Complex.reCLM.integral_comp_comm (hfI s).integrableOn]
    exact h
  · intro s t hst S hS
    have h := congrArg Complex.imCLM (hset s t hst S hS)
    change (∫ w in S, Complex.imCLM (f t w) ∂rootCompleted) =
      ∫ w in S, Complex.imCLM (f s w) ∂rootCompleted
    rw [Complex.imCLM.integral_comp_comm (hfI t).integrableOn,
      Complex.imCLM.integral_comp_comm (hfI s).integrableOn]
    exact h


/-- One spectral mode and its clock correctors under the counted rooted law,
in all unit directions, including the signed pathwise clock identity. -/
theorem ginInf_clockCorrector :
    ∃ (L : ModeData) (u : RelDom), F2 L u ∧ F3Real fibreData L ∧
      ∀ e : ℂ, ‖e‖ = 1 → ∃ c : ClockData, ClockCorrector L e c ∧
        FormClockBeforeUnboundedness e c := by
  obtain ⟨L,u,h₂,h₃,he⟩ := ginInf_directionalClockPaths
  refine ⟨L,u,h₂,h₃,?_⟩
  intro e heu
  obtain ⟨c,hp,hgen,hcell,hH₂,hE,hh,hK,hw,hb,hr⟩ := he e heu
  exact ⟨c,⟨hp,hgen,hcell,hH₂,hE,tiltedPathMartingales_of_f3 h₃ heu,hh,hK,hw⟩,
    (formClockBeforeUnboundedness_iff e c).2 ⟨hb,hr⟩⟩

end TiltedMartingale

end Ginibre.Fluct.T3
