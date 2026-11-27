import Ginibre.Fluct.PalmFactorialCore
import Ginibre.Fluct.PalmCompactDensity
import Ginibre.Fluct.PalmGaussianMembership
import Ginibre.Fluct.PalmHarmonicDensity
import Ginibre.Fluct.PalmReflectionDensity
import Ginibre.Dyn.PalmVarianceCoefficient
import Ginibre.Dirichlet.ScalarLaplaceUniqueness

/-! Palm spectral contracts on the pinned relative form and its rotation symmetry. -/

namespace Ginibre.Fluct.Palm

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open Ginibre.ConfSpace (Conf)
open GinibrePalm (palmLaw)
open GinibrePalmRot
open Ginibre.Dyn.RelativeForm
open Ginibre.Dyn
open Ginibre.Dirichlet.BoundedResolventSpectrum

noncomputable section

local notation "value" => relativeForm.incl
local notation "S" => Ginibre.Dyn.RelativeForm.semigroup

def FixedSpace : Prop :=
  ∀ f : V, S 1 f = f → ∃ c : ℝ, f = Lp.const 2 palmLaw c

def P5Intrinsic : Prop :=
  ∀ u : RelDom, ‖value u - Lp.const 2 palmLaw (∫ η, value u η ∂palmLaw)‖ ^ 2 ≤
    (1 / 2 : ℝ) * ‖occDer u‖ ^ 2

/-- The second conjunct of T2's P5, using the shared real first harmonic. -/
def P5Dipole : Prop :=
  ∀ u : RelDom, FirstHarmonic u →
    2 * ‖value u‖ ^ 2 + ‖commonDer u - Lp.const 2 palmLaw
      (∫ η, commonDer u η ∂palmLaw)‖ ^ 2 / 2 ≤ relativeForm.energy u u

def P5ForceSupport : Prop :=
  ∀ e : ℂ, ‖e‖ = 1 → PalmVarianceCoefficient.forceSigma e (Iio (2 : ℝ)) = 0

def SecondOrderRotation : Prop :=
  ∀ e : ℂ, ‖e‖ = 1 → PalmVarianceCoefficient.forceSigma e = PalmVarianceCoefficient.forceSigma 1

/-! ## Covariance of the closed form and its spectrum -/

private def rotateValuePart (a : Circle) : V →ₗᵢ[ℝ] V :=
  Lp.compMeasurePreservingₗᵢ ℝ (rotConf a) (measurePreserving_rotConf_palmLaw a)

private theorem rotIso_inv (a : Circle) : (rotIso a).symm = rotIso a⁻¹ := by
  ext z
  change (rotation a).symm z = (a⁻¹ : Circle) * z
  have h := rotation_inv_symm_apply a⁻¹ z
  rwa [inv_inv] at h

private theorem rotateValuePart_right_inv (a : Circle) (f : V) :
    rotateValuePart a (rotateValuePart a⁻¹ f) = f := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ (measurePreserving_rotConf_palmLaw a)).trans ?_
  have h := (measurePreserving_rotConf_palmLaw a).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_rotConf_palmLaw a⁻¹))
  refine h.trans (ae_of_all _ fun η => congrArg f ?_)
  change GinibreLimit.Invariance.mapConf (rotIso a⁻¹)
    (GinibreLimit.Invariance.mapConf (rotIso a) η) = η
  rw [← rotIso_inv, mapConf_symm_mapConf]

/-- The rotation pullback on values, as an onto isometry of the Palm (L^2) space. -/
def rotateValue (a : Circle) : V ≃ₗᵢ[ℝ] V :=
  LinearIsometryEquiv.ofLinearIsometry (rotateValuePart a) (rotateValuePart a⁻¹).toLinearMap
    (LinearMap.ext (rotateValuePart_right_inv a))
    (LinearMap.ext fun f => by
      change rotateValuePart a⁻¹ (rotateValuePart a f) = f
      simpa only [inv_inv] using rotateValuePart_right_inv a⁻¹ f)

private theorem ae_rotateValue (a : Circle) (f : V) :
    rotateValue a f =ᵐ[palmLaw] f ∘ rotConf a :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_rotConf_palmLaw a)

theorem rotateRelative_incl (a : Circle) (u : RelDom) :
    value (rotateRelative a u) = rotateValue a (value u) :=
  Lp.ext ((orthogonalPullback_value (rotation a) u).trans (ae_rotateValue a _).symm)

private theorem rotateRelative_surj (a : Circle) : Surjective (rotateRelative a) := by
  intro u
  refine ⟨rotateRelative a⁻¹ u, incl_injective ?_⟩
  change value (rotateRelative a (rotateRelative a⁻¹ u)) = value u
  rw [rotateRelative_incl, rotateRelative_incl]
  exact rotateValuePart_right_inv a _

theorem rotateRelative_energy (a : Circle) (u v : RelDom) :
    relativeForm.energy (rotateRelative a u) (rotateRelative a v) = relativeForm.energy u v := by
  have hh := relativeForm.graph_inner (rotateRelative a u) (rotateRelative a v)
  rw [rotateRelative_incl, rotateRelative_incl, (rotateValue a).inner_map_map,
    LinearIsometry.inner_map_map (𝕜 := ℝ) (E := RelDom) (E' := RelDom)] at hh
  linarith [relativeForm.graph_inner u v]

theorem rotateValue_resolvent (a : Circle) (r : ℝ) (hr : 0 < r) (f : V) :
    rotateValue a (relativeForm.resolvent r hr f) =
      relativeForm.resolvent r hr (rotateValue a f) := by
  have h : rotateRelative a (relativeForm.solve r hr f) =
      relativeForm.solve r hr (rotateValue a f) := by
    apply relativeForm.solve_unique hr
    intro v
    obtain ⟨v, rfl⟩ := rotateRelative_surj a v
    simpa only [rotateRelative_incl, rotateRelative_energy, (rotateValue a).inner_map_map] using
      relativeForm.solve_spec r hr f v
  change _ = value (relativeForm.solve r hr (rotateValue a f))
  rw [← h, rotateRelative_incl]
  rfl

/-- A force direction transforms contragrediently to the pullback of values. -/
theorem rotateValue_force (a : Circle) (e : ℂ) :
    rotateValue a (forceLp e) = forceLp ((rotation a).symm e) := by
  apply relativeForm.dense.eq_of_inner_left ℝ
  intro u
  obtain ⟨v, rfl⟩ := rotateRelative_surj a u
  rw [rotateRelative_incl, (rotateValue a).inner_map_map]
  rw [← rotateRelative_incl, force_pairing, force_pairing]
  congr 1
  let L := rotation a
  have hd := orthogonalPullback_commonDer L v
  have he :
      inner ℝ (Lp.const 2 palmLaw (L.symm e)) (commonDer (rotateRelative a v)) =
        ∫ η, inner ℝ e (commonDer v (rotConf a η)) ∂palmLaw := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 palmLaw (L.symm e), hd] with η h₁ h₂
    change commonDer (rotateRelative a v) η = L.symm (commonDer v (rotConf a η)) at h₂
    rw [h₁, Function.const_apply, h₂, L.symm.inner_map_map]
  rw [he, (measurePreserving_rotConf_palmLaw a).integral_comp'
    (fun η => inner ℝ e (commonDer v η)), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 palmLaw e] with η hη
  rw [hη, Function.const_apply]

open private measure_eq_of_power_moments from Ginibre.Dirichlet.ScalarLaplaceUniqueness
open private formCfcAlg from Ginibre.Dirichlet.BoundedResolventSpectrum

private theorem rotateValue_resolventOne_pow (a : Circle) (n : ℕ) (f : V) :
    rotateValue a ((resolventOne relativeForm ^ n) f) =
      (resolventOne relativeForm ^ n) (rotateValue a f) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]
    congr 1
    exact rotateValue_resolvent a 1 zero_lt_one f

theorem rotateValue_scalarMeasure (a : Circle) (f : V) :
    scalarMeasure relativeForm (rotateValue a f) = scalarMeasure relativeForm f := by
  apply measure_eq_of_power_moments
  intro n
  change (∫ r, (coord ^ n) r ∂scalarMeasure relativeForm (rotateValue a f)) =
    ∫ r, (coord ^ n) r ∂scalarMeasure relativeForm f
  rw [integral_scalarMeasure, integral_scalarMeasure]
  have hp : formCfc relativeForm (coord ^ n) = resolventOne relativeForm ^ n := by
    change formCfcAlg relativeForm (coord ^ n) = _
    rw [map_pow]
    exact congrArg (fun x : V →L[ℝ] V => x ^ n) (formCfc_coord relativeForm)
  rw [hp, ← rotateValue_resolventOne_pow, (rotateValue a).inner_map_map]

/-- Directional rotations commute with the pinned relative semigroup at all times. -/
theorem rotateValue_semigroup (a : Circle) (t : ℝ≥0) (f : V) :
    rotateValue a (S t f) = S t (rotateValue a f) := by
  let U := rotateValue a
  change U (relativeForm.semigroup t f) = relativeForm.semigroup t (U f)
  have hdiag (v : V) : inner ℝ (U v) (S t (U v)) = inner ℝ v (S t v) := by
    change inner ℝ (rotateValue a v) (relativeForm.semigroup t (rotateValue a v)) =
      inner ℝ v (relativeForm.semigroup t v)
    rw [inner_semigroup_eq_integral, inner_semigroup_eq_integral, spectralMeasure, spectralMeasure,
      rotateValue_scalarMeasure]
  apply ext_inner_left ℝ
  intro x
  obtain ⟨v, rfl⟩ := U.surjective x
  rw [U.inner_map_map]
  have h := hdiag (v + f)
  rw [map_add U] at h
  simp only [map_add, inner_add_left, inner_add_right, hdiag] at h
  have hc (x y : V) : inner ℝ y (S t x) = inner ℝ x (S t y) := by
    rw [← relativeForm.semigroup_symm t y x, real_inner_comm x (S t y)]
  rw [hc (U v) (U f), hc v f] at h
  linarith

/-- Scalar spectral measures of unit directional forces coincide. -/
theorem secondOrderRotation : SecondOrderRotation := by
  intro e he
  let a : Circle := ⟨e, by simpa [Submonoid.unitSphere, Metric.mem_sphere, dist_zero_right] using he⟩
  have h : (rotation a).symm e = 1 := by
    apply (rotation a).injective
    rw [LinearIsometryEquiv.apply_symm_apply, rotation_apply, mul_one]
  have hs := rotateValue_scalarMeasure a (forceLp e)
  rw [rotateValue_force, h] at hs
  exact congrArg (fun μ : Measure UnitInterval => μ.map decay) hs.symm


/-! ## Centering, graph closure and the fixed-space reduction -/

private def realMean : V →L[ℝ] ℝ := innerSL ℝ (Lp.const 2 palmLaw 1)

private theorem realMean_apply (f : V) : realMean f = ∫ η, f η ∂palmLaw := by
  change inner ℝ (Lp.const 2 palmLaw (1 : ℝ)) f = _
  rw [L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all _ fun η => by simp [RCLike.inner_apply]

/-- The intrinsic inequality on the compact factorial span, with the pinned
occurrence slot. Compact factorial density eliminates the domain-extension step. -/
def P5CompactIntrinsic : Prop :=
  ∀ u ∈ (Submodule.span ℝ compactFactorialVectors : Set RelDom),
    ‖value u - Lp.const 2 palmLaw (∫ η, value u η ∂palmLaw)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖occDer u‖ ^ 2

theorem p5Intrinsic_iff_compact : P5Intrinsic ↔ P5CompactIntrinsic := by
  constructor
  · intro h u _
    exact h u
  · intro h
    let good : Set RelDom := {u |
      ‖value u - Lp.const 2 palmLaw (realMean (value u))‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖occDer u‖ ^ 2}
    have hc : IsClosed good := by
      apply isClosed_le
      · exact (relativeForm.incl.continuous.sub (by
          exact (Lp.constL (E := ℝ) 2 palmLaw ℝ).continuous.comp
            (realMean.continuous.comp relativeForm.incl.continuous))).norm.pow 2
      · exact (occDer.continuous.norm.pow 2).const_mul _
    intro u
    have hsub : (Submodule.span ℝ compactFactorialVectors : Set RelDom) ⊆ good := by
      intro v hv
      simpa only [good, Set.mem_ofPred_eq, realMean_apply] using h v hv
    have hu := closure_minimal hsub hc (compactFactorialDensity u)
    simpa only [good, Set.mem_ofPred_eq, realMean_apply] using hu

private theorem formCfc_one_sub (g : C(UnitInterval, ℝ)) :
    formCfc relativeForm (1 - g) = 1 - formCfc relativeForm g := by
  rw [formCfc_sub, formCfc_one]

/-- A fixed vector of the time-one semigroup lies in the rate-one resolvent's
fixed space. This uses the compact spectral coordinate and its null endpoint. -/
theorem resolventOne_eq_self_of_fixed {f : V} (hf : S 1 f = f) :
    resolventOne relativeForm f = f := by
  change relativeForm.semigroup 1 f = f at hf
  rw [semigroup_eq_cfc] at hf
  have hzero : (formCfc relativeForm (1 - heatFunction 1)) f = 0 := by
    rw [formCfc_one_sub, sub_apply, hf, one_apply_eq_self, sub_self]
  have hint := norm_sq_formCfc relativeForm f (1 - heatFunction 1)
  rw [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hint
  have hae := (integral_eq_zero_iff_of_nonneg
    (f := fun r : UnitInterval => ((1 - heatFunction 1) r) ^ 2)
    (fun r => sq_nonneg _) (by
      exact (ContinuousMap.continuous (1 - heatFunction 1) |>.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).mp hint.symm
  have hn : ∀ᵐ r : UnitInterval ∂scalarMeasure relativeForm f, (r : ℝ) ≠ 0 :=
    (ae_iff (p := fun r : UnitInterval => (r : ℝ) ≠ 0)).mpr
      (by simpa only [not_not] using scalarMeasure_zero relativeForm f)
  have hone : ∀ᵐ r : UnitInterval ∂scalarMeasure relativeForm f, (r : ℝ) = 1 := by
    filter_upwards [hae, hn] with r h₁ h₂
    have hp : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 (Ne.symm h₂)
    change ((1 - heatFunction 1) r) ^ 2 = 0 at h₁
    have h : 1 - heatFunction 1 r = 0 := by
      simpa only [ContinuousMap.sub_apply, ContinuousMap.one_apply] using
        (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h₁
    have hE : heatFunction 1 r = 1 := (sub_eq_zero.mp h).symm
    rw [heatFunction_posCoord 1 r hp, NNReal.coe_one, neg_one_mul,
      Real.exp_eq_one_iff, neg_eq_zero] at hE
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hE).resolve_right h₂)).symm
  have hnorm := norm_sq_formCfc relativeForm f (1 - coord)
  have hfin : (∫ r : UnitInterval, ((1 - coord) r) ^ 2 ∂scalarMeasure relativeForm f) = 0 := by
    rw [← integral_zero]
    apply integral_congr_ae
    filter_upwards [hone] with r hr
    change (1 - (r : ℝ)) ^ 2 = 0
    simp [hr]
  rw [hfin, formCfc_one_sub, formCfc_coord, sub_apply, one_apply_eq_self,
    pow_eq_zero_iff (by decide : 2 ≠ 0), norm_eq_zero, sub_eq_zero] at hnorm
  exact hnorm.symm

/-- A semigroup fixed point has a representative in the pinned graph with
both physical derivatives zero. -/
theorem fixed_value_zero_derivatives {f : V} (hf : S 1 f = f) :
    ∃ u : RelDom, value u = f ∧ commonDer u = 0 ∧ occDer u = 0 := by
  let u := relativeForm.solve 1 zero_lt_one f
  have hval : value u = f := resolventOne_eq_self_of_fixed hf
  have he := relativeForm.solve_spec 1 zero_lt_one f u
  rw [show relativeForm.solve 1 zero_lt_one f = u from rfl, hval, one_mul] at he
  have hz : ‖commonDer u‖ ^ 2 + ‖occDer u‖ ^ 2 = 0 := by
    have hzero : relativeForm.energy u u = 0 := by linarith
    change (1 / 2 : ℝ) * (inner ℝ (commonDer u) (commonDer u) + inner ℝ (occDer u) (occDer u)) = 0 at hzero
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hzero
    linarith
  exact ⟨u, hval,
    norm_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by linarith [sq_nonneg ‖occDer u‖, sq_nonneg ‖commonDer u‖] : ‖commonDer u‖ ^ 2 = 0)),
    norm_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by linarith [sq_nonneg ‖occDer u‖, sq_nonneg ‖commonDer u‖] : ‖occDer u‖ ^ 2 = 0))⟩


/-! ## The local orbital tail -/

open Ginibre.Finite (Kfin Kinf Kfin_tendsto Kinf_diag Kfin_diag Kfin_diag_re_le phi)
open Ginibre.Dyn.FiniteOrbit (Korbit Korbit_eq_sub)

/-- The local trace factor for excluding the orbitals strictly above (N).
The orbitals in this integral are normalized in area, equivalently in Gaussian
measure after removal of the common Gaussian factor. -/
def palmOrbitalTailMass (B : Set ℂ) (N : ℕ) : ℝ :=
  ∫ z in B, Real.pi⁻¹ - (Kfin (N + 1) z z).re

private theorem kfin_diag_nonneg (n : ℕ) (z : ℂ) : 0 ≤ (Kfin n z z).re := by
  rw [Ginibre.Finite.Void.Kfin_diag_re_eq]
  positivity

private theorem continuous_kfin_diag_re (n : ℕ) : Continuous (fun z => (Kfin n z z).re) := by
  simp_rw [Kfin_diag, Complex.ofReal_re]
  fun_prop

theorem palmOrbitalTailMass_nonneg (B : Set ℂ) (N : ℕ) :
    0 ≤ palmOrbitalTailMass B N :=
  integral_nonneg fun _z => sub_nonneg.mpr (Kfin_diag_re_le _ _)

theorem tendsto_palmOrbitalTailMass (B : Set ℂ) (hb : Bornology.IsBounded B) :
    Tendsto (palmOrbitalTailMass B) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => ∫ z in B, Real.pi⁻¹ - (Kfin (N + 1) z z).re)
      atTop (𝓝 (∫ _ : ℂ in B, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.pi⁻¹) ?_ ?_ ?_ ?_
    · intro n
      exact (continuous_const.sub (continuous_kfin_diag_re (n + 1))).aestronglyMeasurable
    · exact integrableOn_const hb.measure_lt_top.ne
    · intro n
      exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Kfin_diag_re_le _ _))]
        exact sub_le_self _ (kfin_diag_nonneg _ _)
    · apply ae_of_all
      intro z
      have h := ((Complex.continuous_re.tendsto _).comp (Kfin_tendsto z z)).comp
        (tendsto_add_atTop_nat 1)
      simp only [Function.comp_def, Kinf_diag, Complex.ofReal_re] at h
      simpa only [sub_self] using
        (tendsto_const_nhds (x := Real.pi⁻¹)).sub h
  rw [integral_zero] at h
  exact h


/-- The orbital trace factor is the sum of the local squared norms of the
unoccupied orbitals. The cutoff starts at (N+1). -/
theorem palmOrbitalTailMass_eq_tsum (B : Set ℂ) (hb : Bornology.IsBounded B) (N : ℕ) :
    palmOrbitalTailMass B N =
      ∑' j : ℕ, ∫ z in B, ‖phi (N + 1 + j) z‖ ^ 2 := by
  have hterm (s M : ℕ) (z : ℂ) :
      (Korbit s M z z).re = ∑ j ∈ Finset.range M, ‖phi (s + j) z‖ ^ 2 := by
    unfold Korbit
    simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => ‖phi (s + j) z‖ ^ 2) M
  have hpartial (M : ℕ) :
      ∑ j ∈ Finset.range M, (∫ z in B, ‖phi (N + 1 + j) z‖ ^ 2) =
        ∫ z in B, (Korbit (N + 1) M z z).re := by
    simp_rw [hterm]
    rw [integral_finsetSum]
    intro j _
    have hc : Continuous fun z : ℂ => ‖phi (N + 1 + j) z‖ ^ 2 := by unfold phi; fun_prop
    refine (integrableOn_const (C := Real.pi⁻¹) hb.measure_lt_top.ne).mono'
      hc.aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [hterm, Finset.sum_range_one, Nat.add_zero] using
        Ginibre.Dyn.FiniteOrbit.Korbit_diag_le (N + 1 + j) 1 z
  have hlim : Tendsto (fun M => ∫ z in B, (Korbit (N + 1) M z z).re)
      atTop (𝓝 (palmOrbitalTailMass B N)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.pi⁻¹) ?_ ?_ ?_ ?_
    · intro M
      simpa only [Korbit_eq_sub, Complex.sub_re] using
        (show Continuous (fun z : ℂ => (Kfin (N + 1 + M) z z).re - (Kfin (N + 1) z z).re) from
          (continuous_kfin_diag_re _).sub (continuous_kfin_diag_re _)).aestronglyMeasurable
    · exact integrableOn_const hb.measure_lt_top.ne
    · intro M
      exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by rw [hterm]; positivity)]
        exact Ginibre.Dyn.FiniteOrbit.Korbit_diag_le _ _ _
    · apply ae_of_all
      intro z
      have h := ((Complex.continuous_re.tendsto _).comp (Kfin_tendsto z z)).comp
        (show Tendsto (fun M : ℕ => N + 1 + M) atTop atTop by
          simpa only [Nat.add_comm (N+1)] using tendsto_add_atTop_nat (N + 1))
      simp only [Function.comp_def, Kinf_diag, Complex.ofReal_re] at h
      simpa only [Korbit_eq_sub, Complex.sub_re] using h.sub_const ((Kfin (N + 1) z z).re)
  have hs : HasSum (fun j : ℕ => ∫ z in B, ‖phi (N + 1 + j) z‖ ^ 2) (palmOrbitalTailMass B N) :=
    (hasSum_iff_tendsto_nat_of_nonneg
      (f := fun j => ∫ z in B, ‖phi (N + 1 + j) z‖ ^ 2)
      (fun _ => integral_nonneg (fun _ => sq_nonneg _)) _).mpr
        (by simpa only [hpartial] using hlim)
  exact hs.tsum_eq.symm

/-! ## Low orbital frequencies -/

/-- The degree difference when orbital (m) is omitted from (0,ldots,N). -/
theorem palmLowHole_degree (N : ℕ) (m : Fin (N + 1)) :
    (∑ j : Fin N, ((m.succAbove j).val : ℤ)) - (∑ j : Fin N, (j.succ.val : ℤ)) =
      -(m.val : ℤ) := by
  have h₁ := Fin.sum_univ_succAbove (fun j : Fin (N + 1) => (j.val : ℤ)) m
  have h₂ := Fin.sum_univ_succ (fun j : Fin (N + 1) => (j.val : ℤ))
  change (∑ j : Fin (N + 1), (j.val : ℤ)) = (m.val : ℤ) +
    ∑ j : Fin N, ((m.succAbove j).val : ℤ) at h₁
  change (∑ j : Fin (N + 1), (j.val : ℤ)) = 0 +
    ∑ j : Fin N, (j.succ.val : ℤ) at h₂
  linarith

/-- Area-normalized alternating determinant omitting one orbital in the low block. -/
def palmLowHoleDet {N : ℕ} (m : Fin (N + 1)) (x : Fin N → ℂ) : ℂ :=
  (Matrix.of fun i j : Fin N => phi (m.succAbove j).val (x i)).det

theorem palmLowHoleDet_ground {N : ℕ} (x : Fin N → ℂ) :
    palmLowHoleDet 0 x = (FiniteOrbit.orbitalMatrix 1 N x).det := by
  unfold palmLowHoleDet FiniteOrbit.orbitalMatrix
  congr 1
  ext i j
  simp only [Matrix.of_apply, Fin.zero_succAbove, Fin.val_succ, Nat.add_comm]

private theorem phi_rotation (a : Circle) (j : ℕ) (z : ℂ) :
    phi j (rotIso a z) = (a : ℂ)^j * phi j z := by
  unfold phi
  have hnorm : ‖rotIso a z‖ = ‖z‖ := (rotation a).norm_map z
  rw [hnorm, rotIso_apply, mul_pow]
  ring

private theorem palmLowHoleDet_rot {N : ℕ} (m : Fin (N + 1)) (a : Circle) (x : Fin N → ℂ) :
    palmLowHoleDet m (fun i => rotIso a (x i)) =
      (a : ℂ) ^ (∑ j : Fin N, (m.succAbove j).val) * palmLowHoleDet m x := by
  let c : ℂ := a
  let A : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => phi (m.succAbove j).val (x i)
  have h :
      (Matrix.of fun i j : Fin N => phi (m.succAbove j).val (rotIso a (x i))) =
        Matrix.of fun i j => c ^ (m.succAbove j).val * A i j := by
    ext i j
    exact phi_rotation a _ _
  unfold palmLowHoleDet
  rw [h]
  change _ = c ^ (∑ j : Fin N, (m.succAbove j).val) * A.det
  rw [Matrix.det_mul_row, Finset.prod_pow_eq_pow_sum]

/-- The one-hole to ground ratio transforms with angular character (-m). -/
theorem palmLowHole_ratio_rotation {N : ℕ} (m : Fin (N + 1)) (a : Circle) (x : Fin N → ℂ) :
    (palmLowHoleDet m (fun i => rotIso a (x i))) /
      palmLowHoleDet 0 (fun i => rotIso a (x i)) =
      (a : ℂ) ^ (-(m.val : ℤ)) * (palmLowHoleDet m x / palmLowHoleDet 0 x) := by
  rw [palmLowHoleDet_rot, palmLowHoleDet_rot, mul_div_mul_comm]
  congr 1
  have h : ((∑ j : Fin N, (m.succAbove j).val : ℕ) : ℤ) -
      ((∑ j : Fin N, ((0 : Fin (N + 1)).succAbove j).val : ℕ) : ℤ) = -(m.val : ℤ) := by
    push_cast
    simpa only [Fin.zero_succAbove] using palmLowHole_degree N m
  rw [← h, zpow_sub₀ (Circle.coe_ne_zero a), zpow_natCast, zpow_natCast]


/-! ## Reduction of the dipole estimate to the intrinsic single-hole bound -/

private theorem inner_const_palm (e : ℂ) (g : DSlot) :
    inner ℝ (Lp.const 2 palmLaw e) g = inner ℝ e (∫ η, g η ∂palmLaw) := by
  rw [L2.inner_def, ← integral_inner (𝕜 := ℝ) ((Lp.memLp g).integrable (by norm_num))]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 palmLaw e] with η hη
  rw [hη, Function.const_apply]

/-- Subtracting the Palm mean removes its squared norm from the common slot. -/
theorem commonDer_centered_norm_sq (u : RelDom) :
    ‖commonDer u - Lp.const 2 palmLaw (∫ η, commonDer u η ∂palmLaw)‖ ^ 2 =
      ‖commonDer u‖ ^ 2 - ‖∫ η, commonDer u η ∂palmLaw‖ ^ 2 := by
  let g := commonDer u
  let m := ∫ η, g η ∂palmLaw
  change ‖g - Lp.const 2 palmLaw m‖ ^ 2 = ‖g‖ ^ 2 - ‖m‖ ^ 2
  rw [norm_sub_sq_real, real_inner_comm (Lp.const 2 palmLaw m) g, inner_const_palm,
    real_inner_self_eq_norm_sq, norm_direction_const]
  ring

private theorem force_pairing_mean (e : ℂ) (u : RelDom) :
    inner ℝ (forceLp e) (value u) =
      (1/2 : ℝ) * inner ℝ e (∫ η, commonDer u η ∂palmLaw) := by
  rw [force_pairing, inner_const_palm]

/-- The precise intrinsic bound from the single low hole of rotation frequency minus one. -/
def P5HarmonicHoleBound : Prop :=
  ∀ u : RelDom, FirstHarmonic u →
    2 * ‖value u‖ ^ 2 -
      2 * ((inner ℝ (forceLp 1) (value u)) ^ 2 +
        (inner ℝ (forceLp Complex.I) (value u)) ^ 2) ≤ (1/2 : ℝ) * ‖occDer u‖ ^ 2

theorem p5Dipole_iff_holeBound : P5Dipole ↔ P5HarmonicHoleBound := by
  have h (u : RelDom) (hu : FirstHarmonic u) :
      (2 * ‖value u‖ ^ 2 +
        ‖commonDer u - Lp.const 2 palmLaw (∫ η, commonDer u η ∂palmLaw)‖ ^ 2 / 2 ≤
        relativeForm.energy u u) ↔
      (2 * ‖value u‖ ^ 2 -
        2 * ((inner ℝ (forceLp 1) (value u)) ^ 2 +
          (inner ℝ (forceLp Complex.I) (value u)) ^ 2) ≤ (1/2 : ℝ) * ‖occDer u‖ ^ 2) := by
    let m := ∫ η, commonDer u η ∂palmLaw
    have hm₁ : inner ℝ (1 : ℂ) m = m.re := by
      simp [Complex.inner]
    have hm₂ : inner ℝ Complex.I m = m.im := by
      simp [Complex.inner, Complex.mul_re]
    have hnorm : ‖m‖ ^ 2 = m.re ^ 2 + m.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [commonDer_centered_norm_sq, force_pairing_mean, force_pairing_mean]
    change (2 * ‖value u‖ ^ 2 + (‖commonDer u‖ ^ 2 - ‖m‖ ^ 2) / 2 ≤
      (1/2 : ℝ) * (inner ℝ (commonDer u) (commonDer u) + inner ℝ (occDer u) (occDer u))) ↔
      2 * ‖value u‖ ^ 2 - 2 * (((1/2 : ℝ) * inner ℝ (1 : ℂ) m) ^ 2 +
        ((1/2 : ℝ) * inner ℝ Complex.I m) ^ 2) ≤ (1/2 : ℝ) * ‖occDer u‖ ^ 2
    rw [hm₁, hm₂, hnorm, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    constructor <;> intro h <;> nlinarith
  exact forall_congr' fun u => forall_congr' fun hu => h u hu

/-! ## Force vectors and the first-harmonic value space -/

/-- The first angular harmonic in the ambient Palm value space. -/
def ValueFirstHarmonic (f : V) : Prop :=
  ∀ a : Circle, rotateValue a f + rotateValue a⁻¹ f = (2 * (a : ℂ).re) • f

theorem incl_firstHarmonic_iff (u : RelDom) : ValueFirstHarmonic (value u) ↔ FirstHarmonic u := by
  rw [firstHarmonic_iff_rotateRelative]
  refine forall_congr' fun a => ?_
  constructor
  · intro h
    apply relativeForm.injective
    simpa only [map_add, map_smul, rotateRelative_incl] using h
  · intro h
    simpa only [map_add, map_smul, rotateRelative_incl] using congrArg value h

private def forceLinear : ℂ →ₗ[ℝ] V where
  toFun := forceLp
  map_add' e f := by
    apply Lp.ext
    filter_upwards [(Force2.bDir_memLp (e + f)).coeFn_toLp, (Force2.bDir_memLp e).coeFn_toLp,
      (Force2.bDir_memLp f).coeFn_toLp, Lp.coeFn_add (forceLp e) (forceLp f)] with η h h₁ h₂ h₃
    change forceLp (e + f) η = _ at h
    change forceLp e η = _ at h₁
    change forceLp f η = _ at h₂
    rw [h, h₃]
    change Force2.bDir (e + f) η = forceLp e η + forceLp f η
    rw [h₁, h₂]
    exact inner_add_left _ _ _
  map_smul' c e := by
    apply Lp.ext
    filter_upwards [(Force2.bDir_memLp (c • e)).coeFn_toLp, (Force2.bDir_memLp e).coeFn_toLp,
      Lp.coeFn_smul c (forceLp e)] with η h h₁ h₂
    change forceLp (c • e) η = _ at h
    change forceLp e η = _ at h₁
    rw [h]
    change Force2.bDir (c • e) η = (c • forceLp e) η
    rw [h₂]
    change Force2.bDir (c • e) η = c • forceLp e η
    rw [h₁]
    exact real_inner_smul_left _ _ _

theorem forceLp_firstHarmonic (e : ℂ) : ValueFirstHarmonic (forceLp e) := by
  intro a
  rw [rotateValue_force, rotateValue_force]
  change forceLinear ((rotation a).symm e) + forceLinear ((rotation a⁻¹).symm e) =
    (2 * (a : ℂ).re) • forceLinear e
  rw [← forceLinear.map_add, ← forceLinear.map_smul]
  congr 1
  have ha : (rotation a).symm e = (↑a⁻¹ : ℂ) * e := by
    simpa only [inv_inv] using rotation_inv_symm_apply a⁻¹ e
  rw [ha, rotation_inv_symm_apply, ← add_mul, Circle.coe_inv_eq_conj, Complex.real_smul]
  congr 1
  apply Complex.ext
  · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re]
    ring
  · simp only [Complex.add_im, Complex.conj_im, neg_add_cancel, Complex.ofReal_im]

theorem resolvent_preserves_valueFirstHarmonic {f : V} (hf : ValueFirstHarmonic f)
    (r : ℝ) (hr : 0 < r) : ValueFirstHarmonic (relativeForm.resolvent r hr f) := by
  intro a
  rw [rotateValue_resolvent, rotateValue_resolvent, ← map_add, hf a, map_smul]

theorem solve_preserves_firstHarmonic {f : V} (hf : ValueFirstHarmonic f)
    (r : ℝ) (hr : 0 < r) : FirstHarmonic (relativeForm.solve r hr f) :=
  (incl_firstHarmonic_iff _).mp (resolvent_preserves_valueFirstHarmonic hf r hr)


/-! ## Spectral consequence of the dipole estimate -/

private theorem resolventOne_firstHarmonic_norm (h : P5Dipole) {f : V}
    (hf : ValueFirstHarmonic f) :
    ‖resolventOne relativeForm f‖ ≤ (1 / 3 : ℝ) * ‖f‖ := by
  let u := relativeForm.solve 1 zero_lt_one f
  have h₁ := h u (solve_preserves_firstHarmonic hf 1 zero_lt_one)
  have h₂ := relativeForm.solve_spec 1 zero_lt_one f u
  change relativeForm.energy u u + 1 * inner ℝ (value u) (value u) = _ at h₂
  rw [one_mul, real_inner_self_eq_norm_sq] at h₂
  have h₃ := real_inner_le_norm f (value u)
  have hb : 3 * ‖value u‖ * ‖value u‖ ≤ ‖f‖ * ‖value u‖ := by
    nlinarith [sq_nonneg ‖commonDer u - Lp.const 2 palmLaw (∫ η, commonDer u η ∂palmLaw)‖]
  change ‖value u‖ ≤ (1 / 3 : ℝ) * ‖f‖
  rcases eq_or_lt_of_le (norm_nonneg (value u)) with hzero | hpos
  · rw [← hzero]
    positivity
  · have hk := (mul_le_mul_iff_left₀ hpos).mp hb
    linarith

private theorem resolventOne_firstHarmonic_powers (h : P5Dipole) {f : V}
    (hf : ValueFirstHarmonic f) (n : ℕ) :
    ValueFirstHarmonic ((resolventOne relativeForm ^ n) f) ∧
      ‖(resolventOne relativeForm ^ n) f‖ ≤ (1 / 3 : ℝ) ^ n * ‖f‖ := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ']
    refine ⟨resolvent_preserves_valueFirstHarmonic ih.1 1 zero_lt_one,
      (resolventOne_firstHarmonic_norm h ih.1).trans ?_⟩
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left ih.2 (by norm_num : 0 ≤ (1/3 : ℝ))

private theorem coordinate_moment_bound_of_powers {μ : Measure UnitInterval} [IsFiniteMeasure μ]
    {a M : ℝ} (ha : 0 ≤ a)
    (h : ∀ n : ℕ, (∫ r : UnitInterval, (r : ℝ) ^ (2 * n) ∂μ) ≤ M * a ^ (2 * n)) :
    ∀ᵐ r : UnitInterval ∂μ, (r : ℝ) ≤ a := by
  have hzero (b : ℝ) (hb : a < b) : μ {r : UnitInterval | b ≤ (r : ℝ)} = 0 := by
    let A : Set UnitInterval := {r | b ≤ (r : ℝ)}
    have hm : MeasurableSet A := measurableSet_le measurable_const measurable_subtype_coe
    have hpos : 0 < b := ha.trans_lt hb
    have hle (n : ℕ) : μ.real A ≤ M * ((a / b)^2) ^ n := by
      have hi : Integrable (fun r : UnitInterval => (r : ℝ) ^ (2 * n)) μ :=
        (continuous_subtype_val.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hbound : μ.real A * b ^ (2 * n) ≤ M * a ^ (2 * n) := by
        calc
          _ = ∫ r in A, b ^ (2 * n) ∂μ := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ ∫ r in A, (r : ℝ) ^ (2 * n) ∂μ := by
            apply setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hi.integrableOn hm
            intro r hr
            exact pow_le_pow_left₀ hpos.le hr _
          _ ≤ ∫ r : UnitInterval, (r : ℝ) ^ (2 * n) ∂μ :=
            setIntegral_le_integral hi (ae_of_all _ fun r => pow_nonneg r.2.1 _)
          _ ≤ _ := h n
      have he : ((a / b) ^ 2) ^ n = (a / b) ^ (2 * n) := by rw [pow_mul]
      rw [he, div_pow, ← mul_div_assoc]
      exact (le_div_iff₀ (pow_pos hpos _)).mpr hbound
    have ht : Tendsto (fun n : ℕ => M * ((a / b)^2) ^ n) atTop (𝓝 0) := by
      have hc : a / b < 1 := (div_lt_one hpos).2 hb
      have hc' : 0 ≤ a / b := div_nonneg ha hpos.le
      have hlt : (a / b) ^ 2 < 1 := by nlinarith
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (a / b)) hlt).const_mul M
    have hμ : μ.real A ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds ht hle
    exact (measureReal_eq_zero_iff (measure_ne_top μ A)).mp
      (le_antisymm hμ ENNReal.toReal_nonneg)
  have hall : ∀ᵐ r : UnitInterval ∂μ, ∀ n : ℕ, ¬ a + 1 / ((n : ℝ) + 1) ≤ (r : ℝ) := by
    apply ae_all_iff.mpr
    intro n
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact ae_iff.mpr (by
      simpa only [not_not] using hzero (a + 1 / ((n : ℝ) + 1)) (by linarith))
  filter_upwards [hall] with r hr
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
  exact hr n (by linarith)

private theorem p5ForceSupport_of_dipole (h : P5Dipole) : P5ForceSupport := by
  intro e _
  let f := forceLp e
  have hbound (n : ℕ) :
      (∫ r : UnitInterval, (r : ℝ) ^ (2 * n) ∂scalarMeasure relativeForm f) ≤
        ‖f‖ ^ 2 * (1/3 : ℝ) ^ (2 * n) := by
    have hs := norm_sq_formCfc relativeForm f (coord ^ n)
    have hp : formCfc relativeForm (coord ^ n) = resolventOne relativeForm ^ n := by
      change formCfcAlg relativeForm (coord ^ n) = _
      rw [map_pow]
      exact congrArg (fun x : V →L[ℝ] V => x ^ n) (formCfc_coord relativeForm)
    rw [hp] at hs
    have hEq : (fun r : UnitInterval => (r : ℝ) ^ (2 * n)) =
        fun r => ((coord ^ n) r) ^ 2 := by
      funext r
      change (r : ℝ) ^ (2 * n) = ((r : ℝ) ^ n) ^ 2
      rw [mul_comm 2 n, pow_mul]
    rw [hEq, ← hs]
    have hh := pow_le_pow_left₀ (norm_nonneg _)
      (resolventOne_firstHarmonic_powers h (forceLp_firstHarmonic e) n).2 2
    rw [mul_pow, ← pow_mul, mul_comm n 2, mul_comm] at hh
    exact hh
  have hae := coordinate_moment_bound_of_powers (by norm_num : 0 ≤ (1/3 : ℝ)) hbound
  have hn : ∀ᵐ r : UnitInterval ∂scalarMeasure relativeForm f, (r : ℝ) ≠ 0 :=
    (ae_iff (p := fun r : UnitInterval => (r : ℝ) ≠ 0)).mpr
      (by simpa only [not_not] using scalarMeasure_zero relativeForm f)
  change spectralMeasure relativeForm f (Iio 2) = 0
  rw [spectralMeasure, Measure.map_apply measurable_decay measurableSet_Iio]
  have hex : ∀ᵐ r : UnitInterval ∂scalarMeasure relativeForm f, ¬ decay r < 2 := by
    filter_upwards [hae, hn] with r hr hnr
    rw [not_lt, decay, le_div_iff₀ (lt_of_le_of_ne r.2.1 (Ne.symm hnr))]
    linarith
  simpa only [not_not, preimage, mem_Iio] using ae_iff.mp hex

private theorem fixedSpace_of_intrinsic (h : P5Intrinsic) : FixedSpace := by
  intro f hf
  obtain ⟨u, hval, _, ho⟩ := fixed_value_zero_derivatives hf
  refine ⟨∫ η, value u η ∂palmLaw, ?_⟩
  have hi := h u
  rw [ho, norm_zero] at hi
  have hz : ‖value u - Lp.const 2 palmLaw (∫ η, value u η ∂palmLaw)‖ ^ 2 = 0 := by
    linarith [sq_nonneg ‖value u - Lp.const 2 palmLaw (∫ η, value u η ∂palmLaw)‖]
  exact hval.symm.trans (sub_eq_zero.mp (norm_eq_zero.mp
    ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hz)))

/-- The two intrinsic estimates are exactly the remaining inequalities needed
to finish the Palm gap and its fixed-space and spectral consequences. -/
theorem p5Remaining_iff :
    (P5Intrinsic ∧ P5Dipole ∧ P5ForceSupport ∧ FixedSpace) ↔
      (P5CompactIntrinsic ∧ P5HarmonicHoleBound) := by
  constructor
  · rintro ⟨hi, hd, _, _⟩
    exact ⟨p5Intrinsic_iff_compact.mp hi, p5Dipole_iff_holeBound.mp hd⟩
  · rintro ⟨hi, hd⟩
    have hI := p5Intrinsic_iff_compact.mpr hi
    have hD := p5Dipole_iff_holeBound.mpr hd
    exact ⟨hI, hD, p5ForceSupport_of_dipole hD, fixedSpace_of_intrinsic hI⟩

end
end Ginibre.Fluct.Palm
