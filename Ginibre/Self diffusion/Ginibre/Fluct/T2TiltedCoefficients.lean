import Ginibre.Fluct.T2TiltedBranch

/-! Coefficient identities for the normalized horizontal branch of the pinned fibre. -/

noncomputable section

set_option maxHeartbeats 320000
set_option maxRecDepth 700
set_option synthInstance.maxHeartbeats 100000

namespace Ginibre.Fluct.T2

open Ginibre.Fluct.T2.Core
open MeasureTheory Filter InnerProductSpace
open scoped RealInnerProductSpace ComplexInnerProductSpace Topology ContDiff

private local instance : NormedAddCommGroup CD := WithLp.instProdNormedAddCommGroup 2 D D
private local instance : NormedSpace ℝ CD := WithLp.instProdNormedSpace 2 ℝ D D
private local instance : InnerProductSpace ℝ CD := WithLp.instProdInnerProductSpace

section TaylorCalculus

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

private def coefficient (n : ℕ) (f : ℝ → E) : E :=
  (n.factorial : ℝ)⁻¹ • iteratedDeriv n f 0

@[simp] private theorem coefficient_zero (f : ℝ → E) : coefficient 0 f = f 0 := by
  simp [coefficient]

private theorem coefficient_congr {f g : ℝ → E} (h : f =ᶠ[𝓝 0] g) (n : ℕ) :
    coefficient n f = coefficient n g :=
  congrArg (fun v : E => (n.factorial : ℝ)⁻¹ • v) (h.iteratedDeriv_eq n)

private theorem coefficient_const (n : ℕ) (e : E) :
    coefficient n (fun _ => e) = if n = 0 then e else 0 := by
  cases n <;> simp [coefficient, iteratedDeriv_const]

private theorem coefficient_add (n : ℕ) {f g : ℝ → E} (hf : ContDiffAt ℝ ∞ f 0)
    (hg : ContDiffAt ℝ ∞ g 0) :
    coefficient n (fun r => f r + g r) = coefficient n f + coefficient n g := by
  unfold coefficient
  rw [show (fun r => f r + g r) = f + g from rfl,
    iteratedDeriv_add (hf.of_le (by simp)) (hg.of_le (by simp)), smul_add]

private theorem coefficient_sub (n : ℕ) {f g : ℝ → E} (hf : ContDiffAt ℝ ∞ f 0)
    (hg : ContDiffAt ℝ ∞ g 0) :
    coefficient n (fun r => f r - g r) = coefficient n f - coefficient n g := by
  unfold coefficient
  rw [show (fun r => f r - g r) = f - g from rfl,
    iteratedDeriv_sub (hf.of_le (by simp)) (hg.of_le (by simp)), smul_sub]

private theorem coefficient_clm (A : E →L[ℝ] F) (n : ℕ) {f : ℝ → E}
    (hf : ContDiffAt ℝ ∞ f 0) :
    coefficient n (fun r => A (f r)) = A (coefficient n f) := by
  unfold coefficient
  rw [map_smul]
  congr 1
  change iteratedDeriv n (A ∘ f) 0 = _
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [A.iteratedFDeriv_comp_left hf (by simp)]; rfl

private theorem deriv_bilinear_powerset (A : E →L[ℝ] F →L[ℝ] V) (n : ℕ)
    {f : ℝ → E} {g : ℝ → F} {x : ℝ}
    (hf : ContDiffAt ℝ (n : ℕ∞ω) f x) (hg : ContDiffAt ℝ (n : ℕ∞ω) g x) :
    iteratedDeriv n (fun r => A (f r) (g r)) x =
      ∑ s ∈ (Finset.range n).powerset,
        A (iteratedDeriv s.card f x) (iteratedDeriv (n - s.card) g x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hfn : ContDiffAt ℝ (n : ℕ∞ω) f x := hf.of_le (by simp)
    have hgn : ContDiffAt ℝ (n : ℕ∞ω) g x := hg.of_le (by simp)
    have he : iteratedDeriv n (fun r => A (f r) (g r)) =ᶠ[𝓝 x]
        fun r => ∑ s ∈ (Finset.range n).powerset,
          A (iteratedDeriv s.card f r) (iteratedDeriv (n - s.card) g r) := by
      filter_upwards [hfn.eventually (by simp), hgn.eventually (by simp)] with y hyf hyg
      exact ih hyf hyg
    have hc {s : Finset ℕ} (hs : s ∈ (Finset.range n).powerset) : s.card ≤ n :=
      (Finset.card_le_card (Finset.mem_powerset.mp hs)).trans_eq (Finset.card_range n)
    have ht := fun s (hs : s ∈ (Finset.range n).powerset) => by
      have hs' := hc hs
      have hf' : DifferentiableAt ℝ (iteratedDeriv s.card f) x := by
        have hlt : s.card < n + 1 := by omega
        simpa only [iteratedDerivWithin_univ,
          differentiableWithinAt_univ] using
          hf.differentiableWithinAt_iteratedDerivWithin (m := s.card) (by exact_mod_cast hlt)
            (by simp)
      have hg' : DifferentiableAt ℝ (iteratedDeriv (n - s.card) g) x := by
        have hlt : n - s.card < n + 1 := by omega
        simpa only [iteratedDerivWithin_univ,
          differentiableWithinAt_univ] using
          hg.differentiableWithinAt_iteratedDerivWithin (m := n - s.card) (by exact_mod_cast hlt)
            (by simp)
      have h := ((A.hasFDerivAt.comp_hasDerivAt x hf'.hasDerivAt).clm_apply hg'.hasDerivAt)
      rw [← iteratedDeriv_succ, ← iteratedDeriv_succ] at h
      change HasDerivAt (fun r => A (iteratedDeriv s.card f r) (iteratedDeriv (n-s.card) g r))
        (A (iteratedDeriv (s.card+1) f x) (iteratedDeriv (n-s.card) g x) +
          A (iteratedDeriv s.card f x) (iteratedDeriv (n-s.card+1) g x)) x at h
      exact h
    rw [iteratedDeriv_succ, he.deriv_eq, (HasDerivAt.fun_sum ht).deriv, Finset.sum_add_distrib,
      Finset.range_add_one, Finset.sum_powerset_insert (by simp)]
    nth_rw 1 [add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro s hs
      have := hc hs
      congr 2
      omega
    · apply Finset.sum_congr rfl
      intro s hs
      have hn : n ∉ s := fun h => Finset.notMem_range_self (Finset.mem_powerset.mp hs h)
      rw [Finset.card_insert_of_notMem hn]
      congr 2
      omega

private theorem coefficient_bilinear (A : E →L[ℝ] F →L[ℝ] V) (n : ℕ)
    {f : ℝ → E} {g : ℝ → F} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    coefficient n (fun r => A (f r) (g r)) =
      ∑ i ∈ Finset.range (n + 1), A (coefficient i f) (coefficient (n-i) g) := by
  unfold coefficient
  rw [deriv_bilinear_powerset A n (hf.of_le (by simp)) (hg.of_le (by simp)),
    Finset.sum_powerset_apply_card (fun i =>
      A (iteratedDeriv i f 0) (iteratedDeriv (n-i) g 0)), Finset.card_range, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ n := by simpa using hi
  rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul (A _), map_smul A, smul_apply,
    smul_smul, smul_smul, Nat.cast_choose ℝ h]
  congr 1
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hi' : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hk : ((n-i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

private theorem coefficient_id (n : ℕ) :
    coefficient n (fun r : ℝ => r) = if n = 1 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    cases n <;> simp [coefficient, iteratedDeriv_succ', iteratedDeriv_const, Nat.factorial]

end TaylorCalculus

open private inclFieldCLM occFieldCLM from Ginibre.Fluct.T2PartialFourierRange
open private TagSlot OccSlot fibreTag derivativeWeight derivativeWeight_mul fixedForm fixedForm_apply
  fibreEnergy_slots realSlot_inner realCV_inner complex_inner_re_comm from Ginibre.Fluct.T2FibreOperator
open private branchOne branchOne_eq branchOne_incl branchMean branchMean_apply branchMean_lift
  branchLift branchLift_zero_energy branch_graph_norm branchH branchH_apply branchH_S
  branchH_one_one branch_fixed_one branch_incl_one_inner branch_real_eigen
  branch_jet_data branchJet_of_contDiffAt branchJet_unique
  tilted_branch_amplitude_smooth branchTaylorCoefficient
  from Ginibre.Fluct.T2TiltedBranch

private abbrev meanZeroDomain := branchMean.ker
private abbrev energySlots := WithLp 2 (TagSlot × OccSlot)

private def gradientCoordinates : CD →L[ℝ] energySlots :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ TagSlot OccSlot).symm.toContinuousLinearMap.comp
    ((derivativeWeight • fibreTag 0).prod (derivativeWeight • occFieldCLM))

private theorem gradientCoordinates_inner (u v : CD) :
    inner ℝ (gradientCoordinates u) (gradientCoordinates v) = fixedForm 0 0 u v := by
  change inner ℝ (derivativeWeight • fibreTag 0 u) (derivativeWeight • fibreTag 0 v) +
    inner ℝ (derivativeWeight • occFieldCLM u) (derivativeWeight • occFieldCLM v) = _
  simp only [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, derivativeWeight_mul,
    fixedForm_apply, fibreEnergy_slots, realSlot_inner, Complex.mul_re, Complex.add_re,
    zero_mul, zero_add]
  have h₁ := complex_inner_re_comm (fibreTag 0 u) (fibreTag 0 v)
  have h₂ := complex_inner_re_comm (occFieldCLM u) (occFieldCLM v)
  rw [h₁, h₂]
  norm_num
  ring

private def centeredGradient : meanZeroDomain →L[ℝ] energySlots :=
  gradientCoordinates.comp meanZeroDomain.subtypeL

/-- The energy coordinates are the range of the weighted zero-frequency gradient on
the mean-zero form domain. The inner product is inherited from the two derivative slots. -/
def TiltedSchurSpace : Submodule ℝ energySlots := centeredGradient.range

private def toSchur : meanZeroDomain →L[ℝ] TiltedSchurSpace :=
  centeredGradient.rangeRestrict

private theorem centeredGradient_antilipschitz (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) :
    AntilipschitzWith 2 centeredGradient := by
  refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub centeredGradient]
  generalize x - y = z
  change ‖(z : CD)‖ ≤ (2 : ℝ) * ‖gradientCoordinates z‖
  have hm : branchMean (z : CD) = 0 := z.property
  have hg := mode_centered_fibre_bound hP5 0 (z : CD)
  rw [← branchMean_apply, hm, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hg
  have h := branch_graph_norm (z : CD)
  have hn : ‖gradientCoordinates z‖ ^ 2 = (fibreEnergy 0 z z).re := by
    rw [← real_inner_self_eq_norm_sq, gradientCoordinates_inner, fixedForm_apply]
    simp
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, h, hn]
  nlinarith [sq_nonneg ‖gradientCoordinates (z : CD)‖]

private theorem schurSpace_closed (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) :
    IsClosed (TiltedSchurSpace : Set energySlots) := by
  let : IsClosed (meanZeroDomain : Set CD) := branchMean.isClosed_ker
  change IsClosed (Set.range centeredGradient)
  exact (centeredGradient_antilipschitz hP5).isClosed_range centeredGradient.uniformContinuous

private def schurEquiv (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) :
    meanZeroDomain ≃L[ℝ] TiltedSchurSpace := by
  letI : IsClosed (meanZeroDomain : Set CD) := branchMean.isClosed_ker
  letI : IsClosed (TiltedSchurSpace : Set energySlots) := schurSpace_closed hP5
  refine ContinuousLinearEquiv.ofBijective (𝕜 := ℝ) (𝕜' := ℝ)
    (E := meanZeroDomain) (F := TiltedSchurSpace) toSchur (LinearMap.ker_eq_bot.mpr ?_)
    (LinearMap.range_eq_top.mpr ?_)
  · intro x y h
    exact (centeredGradient_antilipschitz hP5).injective (congrArg Subtype.val h)
  · intro y
    obtain ⟨x, hx⟩ := y.property
    exact ⟨x, Subtype.ext hx⟩

/-- Inverse of the weighted gradient coordinates on the centered closed form domain. -/
def tiltedSchurBack (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) : TiltedSchurSpace →L[ℝ] CD :=
  meanZeroDomain.subtypeL.comp (schurEquiv hP5).symm.toContinuousLinearMap

private theorem schurBack_mean (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) (y : TiltedSchurSpace) :
    branchMean (tiltedSchurBack hP5 y) = 0 := ((schurEquiv hP5).symm y).property

private theorem gradient_schurBack (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) (y : TiltedSchurSpace) :
    gradientCoordinates (tiltedSchurBack hP5 y) = (y : energySlots) :=
  congrArg Subtype.val ((schurEquiv hP5).apply_symm_apply y)

private def centerDomain : CD →L[ℝ] meanZeroDomain :=
  (ContinuousLinearMap.id ℝ CD - branchLift.comp branchMean).codRestrict meanZeroDomain
    (fun x => by change branchMean (x - branchLift (branchMean x)) = 0
                 rw [map_sub, branchMean_lift, sub_self])

/-- Centering followed by the weighted gradient map. -/
def tiltedSchurCoordinates : CD →L[ℝ] TiltedSchurSpace := toSchur.comp centerDomain

private theorem schurBack_coordinates (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) (x : CD) :
    tiltedSchurBack hP5 (tiltedSchurCoordinates x) = x - branchLift (branchMean x) :=
  congrArg Subtype.val ((schurEquiv hP5).symm_apply_apply (centerDomain x))

private theorem horizontal_real_symm (u v : CD) : branchH u v = branchH v u := by
  rw [branchH_S, branchH_S]
  ring

private def horizontalForm : CD →L[ℝ] CD →L[ℝ] ℝ :=
  fixedForm 0 1 - fixedForm 0 0 - (1 / 2 : ℝ) •
    ((innerSL ℝ).bilinearComp inclFieldCLM inclFieldCLM : CD →L[ℝ] CD →L[ℝ] ℝ)

private theorem horizontalForm_apply (u v : CD) :
    horizontalForm u v = branchH v u := by
  unfold horizontalForm branchH
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [real_inner_comm (inclFieldCLM u)]
  rfl

private def schurRiesz (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) :
    StrongDual ℝ (↥TiltedSchurSpace) →L[ℝ] TiltedSchurSpace := by
  letI : IsClosed (TiltedSchurSpace : Set energySlots) := schurSpace_closed hP5
  exact (InnerProductSpace.toDual ℝ (↥TiltedSchurSpace)).symm.toLinearIsometry.toContinuousLinearMap

private theorem schurRiesz_inner (hP5 : Ginibre.Fluct.Palm.P5Intrinsic)
    (f : StrongDual ℝ (↥TiltedSchurSpace)) (x : TiltedSchurSpace) :
    inner ℝ (schurRiesz hP5 f) x = f x := by
  let : IsClosed (TiltedSchurSpace : Set energySlots) := schurSpace_closed hP5
  exact InnerProductSpace.toDual_symm_apply

/-- The horizontal linear-form block of the centered Schur equation. -/
def tiltedSchurJ (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) :
    TiltedSchurSpace →L[ℝ] TiltedSchurSpace :=
  (schurRiesz hP5).comp (horizontalForm.bilinearComp (tiltedSchurBack hP5) (tiltedSchurBack hP5))

private def schurValue (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) : TiltedSchurSpace →L[ℝ] CV :=
  inclFieldCLM.comp (tiltedSchurBack hP5)

/-- The value-norm block of the centered Schur equation. -/
def tiltedSchurG (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) :
    TiltedSchurSpace →L[ℝ] TiltedSchurSpace :=
  (schurRiesz hP5).comp ((innerSL ℝ).bilinearComp (schurValue hP5) (schurValue hP5))

/-- The constant-to-centered coupling represented in the energy coordinates. -/
def tiltedSchurW (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) : TiltedSchurSpace :=
  schurRiesz hP5 ((branchH branchOne).comp (tiltedSchurBack hP5))

private theorem schurJ_inner (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) (u v : TiltedSchurSpace) :
    inner ℝ (tiltedSchurJ hP5 u) v = branchH (tiltedSchurBack hP5 v) (tiltedSchurBack hP5 u) := by
  rw [tiltedSchurJ, ContinuousLinearMap.comp_apply, schurRiesz_inner]
  exact horizontalForm_apply _ _

private theorem schurG_inner (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) (u v : TiltedSchurSpace) :
    inner ℝ (tiltedSchurG hP5 u) v = inner ℝ (inclC (tiltedSchurBack hP5 u))
      (inclC (tiltedSchurBack hP5 v)) := by
  rw [tiltedSchurG, ContinuousLinearMap.comp_apply, schurRiesz_inner]
  rfl

private theorem schurW_inner (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) (v : TiltedSchurSpace) :
    inner ℝ (tiltedSchurW hP5) v = branchH branchOne (tiltedSchurBack hP5 v) :=
  schurRiesz_inner _ _ _

section SchurTaylor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem coefficient_time_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} (hf : ContDiffAt ℝ ∞ f 0) (n : ℕ) :
    coefficient (n+1) (fun r => r • f r) = coefficient n f := by
  change coefficient (n+1) (fun r => (ContinuousLinearMap.lsmul ℝ ℝ) r (f r)) = _
  rw [coefficient_bilinear (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V)
    (n+1) (f := fun r => r) (g := f) (by fun_prop) hf]
  simp only [coefficient_id, ContinuousLinearMap.lsmul_apply]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

private theorem coefficient_even_odd {f : ℝ → ℝ}
    (he : (fun r => f (-r)) =ᶠ[𝓝 0] f) :
    coefficient 1 f = 0 ∧ coefficient 3 f = 0 := by
  have h (n : ℕ) : (-1 : ℝ) ^ n * coefficient n f = coefficient n f := by
    have h := coefficient_congr he n
    unfold coefficient at h ⊢
    rw [iteratedDeriv_comp_neg, neg_zero] at h
    simpa only [smul_eq_mul, mul_left_comm] using h
  have h₁ := h 1
  have h₃ := h 3
  norm_num at h₁ h₃
  exact ⟨by linarith, by linarith⟩

/-- The third and fifth formal Schur vectors expressed in the bounded blocks. -/
private def schurThird (J G : H →L[ℝ] H) (w : H) : H :=
  - J (J w) + inner ℝ w w • G w

private def schurQuartic (J G : H →L[ℝ] H) (w : H) : ℝ :=
  inner ℝ w (J (J w)) - inner ℝ w w * inner ℝ w (G w)

private def schurFifth (J G : H →L[ℝ] H) (w : H) : H :=
  - J (J (J (J w))) +
    inner ℝ w w • (J (J (G w)) + J (G (J w)) + G (J (J w))) -
    (inner ℝ w w)^2 • G (G w) + schurQuartic J G w • G w

private def schurSextic (J G : H →L[ℝ] H) (w : H) : ℝ :=
  (-inner ℝ w (J (J (J (J w)))) +
    inner ℝ w w * inner ℝ w (J (J (G w)) + J (G (J w)) + G (J (J w))) -
    (inner ℝ w w)^2 * inner ℝ w (G (G w)) + schurQuartic J G w * inner ℝ w (G w))

private def schurAmplitudeFour (J G : H →L[ℝ] H) (w : H) : ℝ :=
  (inner ℝ w (G w))^2 - (inner ℝ (J w) (G (J w)) +
    2 * inner ℝ w (G (J (J w)) - inner ℝ w w • G (G w)))

private theorem schur_expanded (J G : H →L[ℝ] H) (w : H) :
    inner ℝ w (schurFifth J G w) = schurSextic J G w ∧
      (inner ℝ w (G w))^2 - (inner ℝ (J w) (G (J w)) +
        2 * inner ℝ (-w) (G (schurThird J G w))) = schurAmplitudeFour J G w := by
  have h := mode_schur_even_coefficients J G w
  exact ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

private theorem actual_schur_coefficients (J G : H →L[ℝ] H) (w : H)
    (y : ℝ → H) (s : ℝ → ℝ) (hy : ContDiffAt ℝ ∞ y 0) (hs : ContDiffAt ℝ ∞ s 0)
    (hy₀ : y 0 = 0) (hs₀ : s 0 = 0) (hEven : (fun r => s (-r)) =ᶠ[𝓝 0] s)
    (he : ∀ᶠ r in 𝓝 (0 : ℝ),
      y r + r • (J (y r) + w) - s r • G (y r) = 0 ∧
      s r = r * inner ℝ w (y r)) :
    coefficient 1 y = -w ∧ coefficient 2 y = J w ∧
    coefficient 3 y = schurThird J G w ∧ coefficient 5 y = schurFifth J G w ∧
    coefficient 4 s = -schurQuartic J G w ∧
    coefficient 6 s = inner ℝ w (schurFifth J G w) := by
  let p := fun n => coefficient n y
  let b := fun n => coefficient n s
  have hp₀ : p 0 = 0 := by simpa [p] using hy₀
  have hb₀ : b 0 = 0 := by simpa [b] using hs₀
  have hbo : b 1 = 0 ∧ b 3 = 0 := coefficient_even_odd hEven
  have hJ : ContDiffAt ℝ ∞ (fun r => J (y r)) 0 := J.contDiff.contDiffAt.comp 0 hy
  have hG : ContDiffAt ℝ ∞ (fun r => G (y r)) 0 := G.contDiff.contDiffAt.comp 0 hy
  have hi : ContDiffAt ℝ ∞ (fun r => inner ℝ w (y r)) 0 :=
    (innerSL ℝ w).contDiff.contDiffAt.comp 0 hy
  have hr : ContDiffAt ℝ ∞ (fun r : ℝ => r) 0 := by fun_prop
  have hscalar (n : ℕ) : b (n+1) = inner ℝ w (p n) := by
    have h := coefficient_congr (he.mono fun _ h => h.2) (n+1)
    change b (n+1) = coefficient (n+1) (fun r => r • inner ℝ w (y r)) at h
    rw [coefficient_time_smul hi] at h
    exact h.trans (coefficient_clm (innerSL ℝ w) n hy)
  have hp (n : ℕ) :
      p (n+1) + (J (p n) + if n = 0 then w else 0) -
        ∑ i ∈ Finset.range (n+2), b i • G (p (n+1-i)) = 0 := by
    have h := coefficient_congr (he.mono fun _ h => h.1) (n+1)
    rw [coefficient_const, ite_eq_right (Nat.succ_ne_zero n)] at h
    have htime : ContDiffAt ℝ ∞ (fun r => r • (J (y r) + w)) 0 :=
      hr.smul (hJ.add contDiffAt_const)
    have hproduct : ContDiffAt ℝ ∞ (fun r => s r • G (y r)) 0 := hs.smul hG
    rw [coefficient_sub _ (hy.add htime) hproduct,
      coefficient_add _ hy htime,
      coefficient_time_smul (hJ.add contDiffAt_const), coefficient_add _ hJ contDiffAt_const,
      coefficient_clm J _ hy, coefficient_const] at h
    change _ - coefficient (n+1) (fun r => (ContinuousLinearMap.lsmul ℝ ℝ) (s r) (G (y r))) = 0 at h
    rw [coefficient_bilinear (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H)
        _ hs hG] at h
    simp only [coefficient_clm G _ hy, ContinuousLinearMap.lsmul_apply] at h
    exact h
  let a := inner ℝ w w
  let c₀ := inner ℝ w (G w)
  let y₁ := -w
  let y₂ := J w
  let y₃ := schurThird J G w
  let K := schurQuartic J G w
  let y₄ := J (J (J w)) - a • (J (G w) + G (J w))
  let y₅ := schurFifth J G w
  have hformal := mode_schur_even_coefficients J G w
  change y₁ + w = 0 ∧ y₂ + J y₁ = 0 ∧ y₃ + J y₂ + a • G y₁ = 0 ∧
    y₄ + J y₃ + a • G y₂ = 0 ∧ y₅ + J y₄ + a • G y₃ + K • G y₁ = 0 ∧
    inner ℝ w y₁ = -a ∧ inner ℝ w y₃ = -K ∧ _ at hformal
  rcases hformal with ⟨h₁,h₂,h₃,h₄,h₅,hb₂,hb₄,-⟩
  have e₁ : p 1 = y₁ := by
    have h := hp 0
    simp [Finset.sum_range_succ, hb₀, hp₀, hbo.1] at h
    exact (eq_neg_iff_add_eq_zero.mpr h : p 1 = -w)
  have e₂ : p 2 = y₂ := by
    have h := hp 1
    simp [Finset.sum_range_succ, hb₀, hp₀, hbo.1, e₁] at h
    have he := eq_neg_iff_add_eq_zero.mpr h
    simpa [y₁, y₂] using he
  have eb₂ : b 2 = -a := by rw [hscalar 1, e₁, hb₂]
  have e₃ : p 3 = y₃ := by
    have h := hp 2
    simp [Finset.sum_range_succ, hb₀, hp₀, hbo.1, eb₂, e₁, e₂] at h
    exact add_right_cancel (show p 3 + (J y₂ + a • G y₁) = y₃ + (J y₂ + a • G y₁) by
      rw [← add_assoc, ← add_assoc, h₃]
      simpa [sub_neg_eq_add] using h)
  have eb₄ : b 4 = -K := by rw [hscalar 3, e₃, hb₄]
  have e₄ : p 4 = y₄ := by
    have h := hp 3
    simp [Finset.sum_range_succ, hb₀, hp₀, hbo.1, hbo.2, eb₂, e₂, e₃] at h
    exact add_right_cancel (show p 4 + (J y₃ + a • G y₂) = y₄ + (J y₃ + a • G y₂) by
      rw [← add_assoc, ← add_assoc, h₄]
      simpa [sub_neg_eq_add] using h)
  have e₅ : p 5 = y₅ := by
    have h := hp 4
    simp [Finset.sum_range_succ, hb₀, hp₀, hbo.1, hbo.2, eb₂, eb₄, e₁, e₃, e₄] at h
    exact add_right_cancel
      (show p 5 + (J y₄ + a • G y₃ + K • G y₁) = y₅ + (J y₄ + a • G y₃ + K • G y₁) by
        rw [← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc, h₅]
        simpa [sub_eq_add_neg, add_assoc, add_comm (K • G y₁)] using h)
  refine ⟨e₁,e₂,e₃,e₅,eb₄,?_⟩
  change b 6 = inner ℝ w y₅
  rw [hscalar 5, e₅]

end SchurTaylor

private def horizontalVec (B : TiltedLocalBranch) (r : ℝ) : CD := B.vec (r : ℂ)

private def horizontalRate (B : TiltedLocalBranch) (r : ℝ) : ℝ := B.rate (r : ℂ)

/-- The factorial-normalized graph-domain derivatives on the horizontal line. -/
def tiltedGraphCoefficient (B : TiltedLocalBranch) (n : ℕ) : CD :=
  coefficient n (horizontalVec B)

private theorem horizontalVec_smooth (B : TiltedLocalBranch) :
    ContDiffAt ℝ ∞ (horizontalVec B) 0 :=
  ContDiffAt.comp (x := (0 : ℝ)) (g := B.vec) (f := fun r : ℝ => (r : ℂ))
    (by simpa using B.smooth_vec) Complex.ofRealCLM.contDiff.contDiffAt

private theorem horizontalRate_smooth (B : TiltedLocalBranch) :
    ContDiffAt ℝ ∞ (horizontalRate B) 0 :=
  ContDiffAt.comp (x := (0 : ℝ)) (g := B.rate) (f := fun r : ℝ => (r : ℂ))
    (by simpa using B.smooth_rate) Complex.ofRealCLM.contDiff.contDiffAt

private theorem horizontalVec_zero (B : TiltedLocalBranch) : horizontalVec B 0 = branchOne := by
  simp [horizontalVec, B.vec_zero, branchOne_eq]

private theorem horizontal_eigen (B : TiltedLocalBranch) :
    ∀ᶠ r in 𝓝 (0 : ℝ), branchMean (horizontalVec B r) = 1 ∧
      ∀ j : CD, fibreEnergy (r : ℂ) j (horizontalVec B r) =
      (horizontalRate B r : ℂ) * inner ℂ (inclC j) (inclC (horizontalVec B r)) := by
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  filter_upwards [ht.eventually B.eigen] with r hr
  exact ⟨(mode_mean_pairing _).trans hr.1, hr.2⟩

private def horizontalSchurVec (B : TiltedLocalBranch) (r : ℝ) : TiltedSchurSpace :=
  tiltedSchurCoordinates (horizontalVec B r)

private def horizontalShift (B : TiltedLocalBranch) (r : ℝ) : ℝ :=
  horizontalRate B r - r^2 / 2

private theorem horizontalShift_smooth (B : TiltedLocalBranch) :
    ContDiffAt ℝ ∞ (horizontalShift B) 0 :=
  (horizontalRate_smooth B).sub (by fun_prop)

private theorem horizontalShift_even (B : TiltedLocalBranch) :
    (fun r => horizontalShift B (-r)) =ᶠ[𝓝 0] horizontalShift B := by
  obtain ⟨R,hR,_,hRAD⟩ := tilted_branch_disk B
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR] with r hr
  have he := hRAD ((-r : ℝ) : ℂ) (r : ℂ)
    (by simpa [Metric.mem_ball, Real.dist_eq] using hr) (by simp)
  simp only [horizontalShift, horizontalRate]
  rw [he.1, neg_sq]

private theorem horizontal_schur_equations (hP5 : Ginibre.Fluct.Palm.P5Intrinsic)
    (B : TiltedLocalBranch) :
    ∀ᶠ r in 𝓝 (0 : ℝ),
      horizontalSchurVec B r +
        r • (tiltedSchurJ hP5 (horizontalSchurVec B r) + tiltedSchurW hP5) -
        horizontalShift B r • tiltedSchurG hP5 (horizontalSchurVec B r) = 0 ∧
      horizontalShift B r = r * inner ℝ (tiltedSchurW hP5) (horizontalSchurVec B r) := by
  filter_upwards [horizontal_eigen B] with r hr
  let y := horizontalSchurVec B r
  let q := tiltedSchurBack hP5 y
  let v := horizontalVec B r
  have hv : v = branchOne + q := by
    change horizontalVec B r = branchOne + tiltedSchurBack hP5
      (tiltedSchurCoordinates (horizontalVec B r))
    rw [schurBack_coordinates, hr.1]
    abel
  have hE (j : CD) : fixedForm 0 0 v j + r * branchH j v -
      horizontalShift B r * inner ℝ (inclC j) (inclC v) = 0 := by
    unfold horizontalShift
    linear_combination branch_real_eigen r v (horizontalRate B r) hr.2 j
  have hy (x : TiltedSchurSpace) :
      inner ℝ y x = fixedForm 0 0 q (tiltedSchurBack hP5 x) := by
    rw [← gradientCoordinates_inner, gradient_schurBack hP5 y, gradient_schurBack]
    rfl
  constructor
  · apply ext_inner_right ℝ
    intro x
    change inner ℝ (y + r • (tiltedSchurJ hP5 y + tiltedSchurW hP5) -
      horizontalShift B r • tiltedSchurG hP5 y) x = _
    have hsm (t : ℝ) (a : TiltedSchurSpace) :
        inner ℝ (t • a) x = t * inner ℝ a x := real_inner_smul_left a x t
    rw [inner_sub_left, inner_add_left, hsm, inner_add_left, hy, schurJ_inner,
      schurW_inner, hsm, schurG_inner, inner_zero_left]
    let j := tiltedSchurBack hP5 x
    have h := hE j
    rw [hv, map_add, add_apply, branchLift_zero_energy, zero_add,
      map_add (branchH j), horizontal_real_symm j branchOne] at h
    have hincl : inclC (branchOne + q) = oneC + inclC q := by
      calc
        _ = inclC branchOne + inclC q := inclFieldCLM.map_add _ _
        _ = _ := by rw [branchOne_incl]
    have hj : inner ℝ (inclC j) oneC = 0 := by
      rw [real_inner_comm, ← branchOne_incl, branch_incl_one_inner]
      exact congrArg Complex.re (schurBack_mean hP5 x)
    rw [hincl, inner_add_right, hj, zero_add] at h
    rw [real_inner_comm (inclC q) (inclC j)] at h
    change fixedForm 0 0 q j + r * (branchH j q + branchH branchOne j) -
      horizontalShift B r * inner ℝ (inclC q) (inclC j) = 0
    rw [add_comm (branchH j q)]
    exact h
  · change horizontalShift B r = r * inner ℝ (tiltedSchurW hP5) y
    rw [schurW_inner]
    have h := hE branchOne
    rw [branch_fixed_one, branch_incl_one_inner, hr.1, Complex.one_re, mul_one,
      hv, map_add, branchH_one_one, zero_add, zero_add] at h
    linarith

private theorem coefficient_square_half (n : ℕ) :
    coefficient n (fun r : ℝ => r^2 / 2) = if n = 2 then 1/2 else 0 := by
  unfold coefficient
  rw [show (fun r : ℝ => r^2 / 2) = fun r : ℝ => (1/2 : ℝ) * r^2 by
    funext r; ring, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  split_ifs with h <;> simp_all [smul_eq_mul, Nat.factorial]

private theorem amplitude_coefficients {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v : ℝ → H} (hv : ContDiffAt ℝ ∞ v 0) (h₀ : v 0 = 0) :
    let a := fun r => (1 + inner ℝ (v r) (v r))⁻¹
    coefficient 2 a = -‖coefficient 1 v‖^2 ∧
      coefficient 4 a = (‖coefficient 1 v‖^2)^2 -
        (‖coefficient 2 v‖^2 + 2 * inner ℝ (coefficient 1 v) (coefficient 3 v)) := by
  let N := fun r => 1 + inner ℝ (v r) (v r)
  let a := fun r => (N r)⁻¹
  let x := fun n => coefficient n v
  have hN : ContDiffAt ℝ ∞ N 0 := contDiffAt_const.add (hv.inner ℝ hv)
  have hN₀ : N 0 = 1 := by simp [N, h₀]
  have ha : ContDiffAt ℝ ∞ a 0 := hN.inv (by simp [hN₀])
  have ha₀ : coefficient 0 a = 1 := by simp [a, hN₀]
  have hx₀ : x 0 = 0 := by simp [x,h₀]
  have hn (n : ℕ) : coefficient n N = (if n = 0 then 1 else 0) +
      ∑ i ∈ Finset.range (n+1), inner ℝ (x i) (x (n-i)) := by
    unfold N
    rw [coefficient_add _ contDiffAt_const (hv.inner ℝ hv), coefficient_const]
    change _ + coefficient n (fun r => (innerSL ℝ) (v r) (v r)) = _
    rw [coefficient_bilinear (innerSL ℝ) n hv hv]
    rfl
  have hn₀ : coefficient 0 N = 1 := by simp [hN₀]
  have hn₁ : coefficient 1 N = 0 := by
    simp [hn, Finset.sum_range_succ, hx₀]
  have hn₂ : coefficient 2 N = ‖x 1‖^2 := by
    simp [hn, Finset.sum_range_succ, hx₀]
  have hn₄ : coefficient 4 N =
      ‖x 2‖^2 + 2 * inner ℝ (x 1) (x 3) := by
    simp [hn, Finset.sum_range_succ, hx₀, real_inner_comm (x 3)]
    ring
  have mulEq : (fun r => N r * a r) =ᶠ[𝓝 0] fun _ => (1 : ℝ) :=
    Eventually.of_forall (fun r => mul_inv_cancel₀ (by
      change 1 + inner ℝ (v r) (v r) ≠ 0
      rw [real_inner_self_eq_norm_sq]
      positivity))
  have conv (n : ℕ) : ∑ i ∈ Finset.range (n+1), coefficient i N * coefficient (n-i) a =
      if n = 0 then 1 else 0 := by
    have h := coefficient_congr mulEq n
    change coefficient n (fun r => (ContinuousLinearMap.mul ℝ ℝ) (N r) (a r)) = _ at h
    rw [coefficient_bilinear (ContinuousLinearMap.mul ℝ ℝ) n hN ha, coefficient_const] at h
    exact h
  have ha₁ : coefficient 1 a = 0 := by
    simpa [Finset.sum_range_succ, hn₀, hn₁] using conv 1
  have ha₂ : coefficient 2 a = -‖x 1‖^2 := by
    have h := conv 2
    simp [Finset.sum_range_succ, hn₀, hn₁, hn₂, ha₀] at h
    linarith
  have h := conv 4
  simp [Finset.sum_range_succ, hn₀, hn₁, hn₂, hn₄, ha₀, ha₁, ha₂] at h
  exact ⟨ha₂, by change coefficient 4 a = _; linarith⟩

private theorem horizontalSchurVec_smooth (B : TiltedLocalBranch) :
    ContDiffAt ℝ ∞ (horizontalSchurVec B) 0 :=
  tiltedSchurCoordinates.contDiff.contDiffAt.comp 0 (horizontalVec_smooth B)

private theorem horizontalSchurVec_zero (B : TiltedLocalBranch) : horizontalSchurVec B 0 = 0 := by
  rw [horizontalSchurVec, horizontalVec_zero]
  change toSchur (centerDomain branchOne) = 0
  have h : centerDomain branchOne = 0 := by
    apply Subtype.ext
    change branchOne - branchLift (branchMean branchOne) = 0
    rw [branchMean_lift, sub_self]
  rw [h, map_zero]

private theorem horizontal_value_decomp (hP5 : Ginibre.Fluct.Palm.P5Intrinsic)
    (B : TiltedLocalBranch) :
    (fun r => inclC (horizontalVec B r)) =ᶠ[𝓝 0]
      fun r => oneC + schurValue hP5 (horizontalSchurVec B r) := by
  filter_upwards [horizontal_eigen B] with r hr
  change inclC (horizontalVec B r) = oneC +
    inclC (tiltedSchurBack hP5 (tiltedSchurCoordinates (horizontalVec B r)))
  rw [schurBack_coordinates, hr.1]
  change inclFieldCLM _ = oneC + inclFieldCLM (_ - branchOne)
  rw [map_sub inclFieldCLM, show inclFieldCLM branchOne = _ from branchOne_incl]
  abel

private theorem horizontal_amp_decomp (hP5 : Ginibre.Fluct.Palm.P5Intrinsic)
    (B : TiltedLocalBranch) :
    (fun r => (‖inclC (horizontalVec B r)‖ ^ 2)⁻¹) =ᶠ[𝓝 0]
      fun r => (1 + inner ℝ (schurValue hP5 (horizontalSchurVec B r))
        (schurValue hP5 (horizontalSchurVec B r)))⁻¹ := by
  filter_upwards [horizontal_value_decomp hP5 B] with r hr
  rw [hr, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_add_right, real_inner_comm (schurValue hP5 (horizontalSchurVec B r)) oneC]
  have h : inner ℝ oneC (schurValue hP5 (horizontalSchurVec B r)) = 0 := by
    rw [← branchOne_incl]
    exact (branch_incl_one_inner _).trans (congrArg Complex.re (schurBack_mean hP5 _))
  have h' := (real_inner_comm oneC (schurValue hP5 (horizontalSchurVec B r))).trans h
  rw [h', add_zero, zero_add, real_inner_self_eq_norm_sq, mode_oneC_norm, one_pow]

private theorem horizontal_value_coefficient (hP5 : Ginibre.Fluct.Palm.P5Intrinsic)
    (B : TiltedLocalBranch) (n : ℕ) (hn : n ≠ 0) :
    inclC (tiltedGraphCoefficient B n) = schurValue hP5 (coefficient n (horizontalSchurVec B)) := by
  have h := coefficient_congr (horizontal_value_decomp hP5 B) n
  have hv : ContDiffAt ℝ ∞ (fun r => schurValue hP5 (horizontalSchurVec B r)) 0 :=
    (schurValue hP5).contDiff.contDiffAt.comp 0 (horizontalSchurVec_smooth B)
  rw [coefficient_add _ contDiffAt_const hv, coefficient_const, ite_eq_right hn, zero_add,
    coefficient_clm _ _ (horizontalSchurVec_smooth B)] at h
  exact (coefficient_clm inclFieldCLM n (horizontalVec_smooth B)).symm.trans h

open private shiftedFieldCLM commonFieldCLM from Ginibre.Fluct.T2PartialFourierRange
open private fibreEnergy_zero from Ginibre.Fluct.T2FibreLaw
open private modeOne_energy_left modeOne_value from Ginibre.Fluct.T2TiltedMode

private def horizontalComplex (j : CD) : CD →L[ℝ] ℂ :=
  (- (1 / 2 : ℂ)) •
    (((innerSL ℂ (shiftedFieldCLM 1 j)).restrictScalars ℝ).comp commonFieldCLM +
      ((innerSL ℂ (commonFieldCLM j)).restrictScalars ℝ).comp (shiftedFieldCLM 1))

private theorem horizontalComplex_apply (j v : CD) :
    horizontalComplex j v = modeHorizontalLinear j v := rfl

private theorem rate_coeff_shift (B : TiltedLocalBranch) (n : ℕ) (hn : n ≠ 2) :
    tiltedRateCoefficient B n = coefficient n (horizontalShift B) := by
  change coefficient n (horizontalRate B) = _
  unfold horizontalShift
  rw [coefficient_sub _ (horizontalRate_smooth B) (by fun_prop), coefficient_square_half,
    ite_eq_right hn, sub_zero]

private theorem horizontal_rate_test (B : TiltedLocalBranch) :
    (fun r => Complex.ofRealCLM (horizontalRate B r)) =ᶠ[𝓝 0] fun r =>
      r • horizontalComplex branchOne (horizontalVec B r) + Complex.ofRealCLM (r^2/2) := by
  filter_upwards [horizontal_eigen B] with r hr
  have h := hr.2 branchOne
  have hmean : inner ℂ (inclC branchOne) (inclC (horizontalVec B r)) = 1 := by
    rw [branchOne_incl, ← branchMean_apply]
    exact hr.1
  have hzero : fibreEnergy 0 branchOne (horizontalVec B r) = 0 := by
    rw [fibreEnergy_zero, branchOne_eq]
    simp [modeOne_energy_left]
  rw [mode_horizontal_energy, hzero, hmean, mul_one, mul_one, zero_add] at h
  calc
    _ = (r : ℂ) * modeHorizontalLinear branchOne (horizontalVec B r) + (r^2/2 : ℝ) := h.symm
    _ = _ := by
      rw [horizontalComplex_apply]
      rw [Complex.real_smul, Complex.ofRealCLM_apply]

/-- The constant test of the literal complex fibre equation gives every
positive-order rate coefficient, with the scalar shift at degree two. -/
theorem tilted_rate_coefficient_eq_form (B : TiltedLocalBranch) (n : ℕ) :
    (tiltedRateCoefficient B (n+1) : ℂ) =
      modeHorizontalLinear (WithLp.toLp 2 (modeOne, (0 : D))) (tiltedGraphCoefficient B n) +
        if n+1 = 2 then (1/2 : ℂ) else 0 := by
  have hvec := horizontalVec_smooth B
  have hlin : ContDiffAt ℝ ∞ (fun r => horizontalComplex branchOne (horizontalVec B r)) 0 :=
    (horizontalComplex branchOne).contDiff.contDiffAt.comp 0 hvec
  have hsq : ContDiffAt ℝ ∞ (fun r : ℝ => r^2 / 2) 0 := by fun_prop
  have hsqC : ContDiffAt ℝ ∞ (fun r : ℝ => ((r^2/2 : ℝ) : ℂ)) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hsq
  have ht : ContDiffAt ℝ ∞ (fun r : ℝ => r) 0 := by fun_prop
  have h := coefficient_congr (horizontal_rate_test B) (n+1)
  have htime : ContDiffAt ℝ ∞ (fun r => r • horizontalComplex branchOne (horizontalVec B r)) 0 :=
    ht.smul hlin
  have hsqCLM : ContDiffAt ℝ ∞ (fun r => Complex.ofRealCLM (r^2/2)) 0 := hsqC
  rw [coefficient_clm Complex.ofRealCLM _ (horizontalRate_smooth B),
    coefficient_add _ htime hsqCLM, coefficient_time_smul hlin,
    coefficient_clm (horizontalComplex branchOne) _ hvec,
    coefficient_clm Complex.ofRealCLM _ hsq, coefficient_square_half,
    horizontalComplex_apply, branchOne_eq] at h
  have hcast : Complex.ofRealCLM (if n+1 = 2 then (1/2 : ℝ) else 0) =
      if n+1 = 2 then (1/2 : ℂ) else 0 := by
    split_ifs <;> norm_num
  rw [hcast] at h
  exact h

/-- The negative quartic rate coefficient in the actual centered Schur blocks. -/
def tiltedSchurK (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) : ℝ :=
  schurQuartic (tiltedSchurJ hP5) (tiltedSchurG hP5) (tiltedSchurW hP5)

/-- The sextic rate coefficient in the actual centered Schur blocks. -/
def tiltedSchurLambda6 (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) : ℝ :=
  schurSextic (tiltedSchurJ hP5) (tiltedSchurG hP5) (tiltedSchurW hP5)

/-- The quartic reciprocal-norm coefficient in the actual centered Schur blocks. -/
def tiltedSchurA4 (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) : ℝ :=
  schurAmplitudeFour (tiltedSchurJ hP5) (tiltedSchurG hP5) (tiltedSchurW hP5)

/-- Identify the Taylor coefficients and the graph jets of the actual branch
with the Schur coefficients. The quartic amplitude also has the fibre-form
expression in terms of the first three graph coefficients. -/
theorem tilted_branch_computed (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) (B : TiltedLocalBranch) :
    tiltedRateCoefficient B 4 = -tiltedSchurK hP5 ∧
    tiltedRateCoefficient B 6 = tiltedSchurLambda6 hP5 ∧
    tiltedAmplitudeCoefficient B 2 = -c ∧
    tiltedAmplitudeCoefficient B 4 = tiltedSchurA4 hP5 ∧
    tiltedAmplitudeCoefficient B 4 = c^2 -
      (‖inclC (tiltedGraphCoefficient B 2)‖^2 +
        2 * (inner ℂ (inclC (tiltedGraphCoefficient B 1))
          (inclC (tiltedGraphCoefficient B 3))).re) := by
  let J := tiltedSchurJ hP5
  let G := tiltedSchurG hP5
  let w := tiltedSchurW hP5
  let y := horizontalSchurVec B
  let s := horizontalShift B
  have hz : s 0 = 0 := by simp [s, horizontalShift, horizontalRate, B.rate_zero]
  obtain ⟨e₁,e₂,e₃,e₅,e₄,e₆⟩ := actual_schur_coefficients J G w y s
    (horizontalSchurVec_smooth B) (horizontalShift_smooth B) (horizontalSchurVec_zero B)
    hz (horizontalShift_even B) (horizontal_schur_equations hP5 B)
  let v := fun r => schurValue hP5 (y r)
  have hv : ContDiffAt ℝ ∞ v 0 :=
    (schurValue hP5).contDiff.contDiffAt.comp 0 (horizontalSchurVec_smooth B)
  have hv₀ : v 0 = 0 := by simp [v, y, horizontalSchurVec_zero]
  obtain ⟨a₂,a₄⟩ := amplitude_coefficients hv hv₀
  let x := fun n => coefficient n v
  have hx (n : ℕ) : x n = schurValue hP5 (coefficient n y) :=
    coefficient_clm _ _ (horizontalSchurVec_smooth B)
  have hax (n : ℕ) :
      tiltedAmplitudeCoefficient B n = coefficient n (fun r => (1 + inner ℝ (v r) (v r))⁻¹) :=
    coefficient_congr (horizontal_amp_decomp hP5 B) n
  have a₁ : ‖x 1‖ ^ 2 = inner ℝ w (G w) := by
    rw [hx, e₁, map_neg, norm_neg, ← real_inner_self_eq_norm_sq]
    exact (schurG_inner hP5 w w).symm.trans (real_inner_comm _ _)
  have a₃ : inner ℝ (x 1) (x 3) = inner ℝ (-w) (G (schurThird J G w)) := by
    rw [hx, hx, e₁, e₃]
    exact (real_inner_comm _ _).trans
      ((schurG_inner hP5 (schurThird J G w) (-w)).symm.trans (real_inner_comm _ _))
  have a₂' : ‖x 2‖ ^ 2 = inner ℝ (J w) (G (J w)) := by
    rw [hx, e₂, ← real_inner_self_eq_norm_sq]
    exact (schurG_inner hP5 (J w) (J w)).symm.trans (real_inner_comm _ _)
  obtain ⟨u, hu, _⟩ := mode_poisson_of_intrinsic hP5 1
  obtain ⟨_, _, _, ha₂⟩ := branch_jet_data hP5 B hu
  have hc : ‖x 1‖^2 = c := by
    have h₂ := (hax 2).symm.trans ha₂
    change coefficient 2 (fun r => (1 + inner ℝ (v r) (v r))⁻¹) = -‖x 1‖^2 at a₂
    linarith [h₂]
  obtain ⟨hSix,hFour⟩ := schur_expanded J G w
  refine ⟨(rate_coeff_shift B 4 (by decide)).trans e₄, ?_, ha₂, ?_, ?_⟩
  · exact (rate_coeff_shift B 6 (by decide)).trans (e₆.trans hSix)
  · refine (hax 4).trans (a₄.trans ?_)
    change (‖x 1‖ ^ 2)^2 - (‖x 2‖ ^ 2 + 2 * inner ℝ (x 1) (x 3)) = _
    rw [a₁, a₂', a₃]
    exact hFour
  · refine (hax 4).trans (a₄.trans ?_)
    change (‖x 1‖ ^ 2)^2 - (‖x 2‖ ^ 2 + 2 * inner ℝ (x 1) (x 3)) = _
    rw [hc, realCV_inner]
    have hv' (n : ℕ) (hn : n ≠ 0) : inclC (tiltedGraphCoefficient B n) = x n :=
      (horizontal_value_coefficient hP5 B n hn).trans (hx n).symm
    rw [hv' 1 (by decide), hv' 2 (by decide), hv' 3 (by decide)]

private theorem positive_time_tendsto : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem complex_time_tendsto :
    Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

private theorem f2_horizontal_agreement {L : ModeData} {u : D} (hF2 : F2 L u)
    (B : TiltedLocalBranch) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, B.vec (r : ℂ) = L.vec (r : ℂ) ∧ B.rate (r : ℂ) = L.eigenvalue (r : ℂ) := by
  obtain ⟨_, hR, _, he, _, ⟨C, _, hp⟩, one, hone, hj⟩ := hF2
  have ho : one = modeOne := RF.injective (hone.trans modeOne_value.symm)
  subst one
  let l := 𝓝[>] (0 : ℝ)
  have hpos : ∀ᶠ r : ℝ in l, 0 < r := self_mem_nhdsWithin
  have hδ : ∀ᶠ r : ℝ in l, ‖(r : ℂ)‖ < L.frequencyRadius := by
    have h := complex_time_tendsto.eventually (Metric.ball_mem_nhds (0 : ℂ) hR)
    simpa only [Metric.mem_ball, dist_zero_right] using h
  let p := fun r : ℝ => WithLp.toLp 2 (modeOne + (r^2 : ℝ) • L.quadratic, r • u)
  have hc : Continuous p := by
    change Continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ D D).symm ∘
      fun r : ℝ => (modeOne + (r^2 : ℝ) • L.quadratic, r • u))
    fun_prop
  have hp₀ : Tendsto p l (𝓝 (WithLp.toLp 2 (modeOne, (0 : D)))) := by
    simpa [p, zero_pow] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun r : ℝ => ‖L.vec (r : ℂ) - p r‖ / r^2) l (𝓝 0) :=
    hj.mono_left (nhdsWithin_mono _ (fun x hx => by
      have h : 0 < x := hx
      simpa using h.ne'))
  have hsq : Tendsto (fun r : ℝ => r^2) l (𝓝 0) := by
    simpa using positive_time_tendsto.pow 2
  have herror : Tendsto (fun r : ℝ => L.vec (r : ℂ) - p r) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (by simpa only [zero_mul] using hq.mul hsq :
      Tendsto (fun r : ℝ => (‖L.vec (r : ℂ) - p r‖ / r^2)*r^2) l (𝓝 0)).congr' ?_
    filter_upwards [hpos] with r hr
    exact div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')
  have hvec : Tendsto (fun r : ℝ => L.vec (r : ℂ)) l
      (𝓝 (WithLp.toLp 2 (modeOne, (0 : D)))) := by
    simpa only [sub_add_cancel, zero_add] using herror.add hp₀
  let ratePoly := fun r : ℝ => d * r^2/2 - L.K*r^4 + L.l₆*r^6
  have hratePoly : Tendsto ratePoly l (𝓝 0) := by
    have h : Continuous ratePoly := by dsimp [ratePoly]; fun_prop
    simpa [ratePoly] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlrate : Tendsto (fun r : ℝ => L.eigenvalue (r : ℂ)) l (𝓝 0) := by
    have hlim : Tendsto (fun r : ℝ => L.eigenvalue (r : ℂ) - ratePoly r) l (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (g := fun r : ℝ => C*r^8) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
      · filter_upwards [hδ, hpos] with r hr hpr
        simpa [ratePoly, Real.norm_eq_abs, abs_of_pos hpr] using (hp _ hr).1
      · simpa using (positive_time_tendsto.pow 8).const_mul C
    simpa only [sub_add_cancel, zero_add] using hlim.add hratePoly
  have h := (complex_time_tendsto.prodMk_nhds (hvec.prodMk_nhds hlrate)).eventually B.local_unique
  filter_upwards [h, hδ] with r hr hrad
  exact hr (he _ hrad)

private theorem two_coefficients_unique (m : ℕ) {a b C : ℝ}
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, |a*r^m + b*r^(m+2)| ≤ C*r^(m+4)) :
    a = 0 ∧ b = 0 := by
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have h₁ : ∀ᶠ r : ℝ in 𝓝[>] 0, |a + b*r^2| ≤ C*r^4 := by
    filter_upwards [h, hpos] with r hr hp
    have hpow : 0 < r^m := pow_pos hp _
    rw [pow_add, pow_add, show a*r^m + b*(r^m*r^2) = (a+b*r^2)*r^m by ring,
      abs_mul, abs_of_pos hpow, show C*(r^m*r^4) = (C*r^4)*r^m by ring] at hr
    exact le_of_mul_le_mul_right hr hpow
  have ha : a = 0 := by
    have hleft : Tendsto (fun r : ℝ => |a+b*r^2|) (𝓝[>] 0) (𝓝 |a|) := by
      have hc : Continuous (fun r : ℝ => |a+b*r^2|) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hright : Tendsto (fun r : ℝ => C*r^4) (𝓝[>] 0) (𝓝 0) := by
      simpa using (positive_time_tendsto.pow 4).const_mul C
    exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto hleft hright h₁)
  have h₂ : ∀ᶠ r : ℝ in 𝓝[>] 0, |b| ≤ C*r^2 := by
    filter_upwards [h₁,hpos] with r hr hp
    rw [ha, zero_add, abs_mul, abs_of_pos (pow_pos hp _),
      show C*r^4 = (C*r^2)*r^2 by ring] at hr
    exact le_of_mul_le_mul_right hr (pow_pos hp _)
  have hright : Tendsto (fun r : ℝ => C*r^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (positive_time_tendsto.pow 2).const_mul C
  exact ⟨ha, abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hright h₂)⟩

private theorem abs_sub_bound {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x-y| ≤ a+b := by
  have h := abs_add_le x (-y)
  rw [← sub_eq_add_neg, abs_neg] at h
  exact h.trans (add_le_add hx hy)

/-- Coefficient identities for every F2 witness, including the witness
returned by the existing joint existence theorem. Only the horizontal germ
is needed for the identification. -/
theorem tilted_F2_coefficient_pin (hP5 : Ginibre.Fluct.Palm.P5Intrinsic)
    {L : ModeData} {u : D} (hF2 : F2 L u) :
    L.K = tiltedSchurK hP5 ∧ L.a₄ = tiltedSchurA4 hP5 ∧ L.l₆ = tiltedSchurLambda6 hP5 := by
  obtain ⟨B⟩ := tilted_local_branch hP5
  have hEq := f2_horizontal_agreement hF2 B
  obtain ⟨h₄,h₆,ha₂,ha₄,_⟩ := tilted_branch_computed hP5 B
  obtain ⟨_, _, hRateTwo, _⟩ := branch_jet_data hP5 B hF2.1
  obtain ⟨R,C,hr,_,ht⟩ := tilted_branch_taylor B
  obtain ⟨_,hR,_,_,_,⟨D₀,_,hp⟩,_⟩ := hF2
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖(r : ℂ)‖ < min R L.frequencyRadius := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      complex_time_tendsto.eventually (Metric.ball_mem_nhds (0 : ℂ) (lt_min hr hR))
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0,
      |(L.K - tiltedSchurK hP5)*r^4 + (tiltedSchurLambda6 hP5 - L.l₆)*r^(4+2)| ≤
        (C+D₀)*r^(4+4) ∧
      |(tiltedSchurA4 hP5 - L.a₄)*r^4 + 0*r^(4+2)| ≤ (C+D₀)*r^(4+4-2) := by
    filter_upwards [hEq,hsmall,hpos] with r he hs hr'
    have hh := ht (r : ℂ) (hs.trans_le (min_le_left _ _))
    have hL := hp (r : ℂ) (hs.trans_le (min_le_right _ _))
    rw [hRateTwo,h₄,h₆,ha₂,ha₄,he.1,he.2] at hh
    have hn : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr']
    rw [hn] at hh hL
    change _ ∧ |(‖inclC (L.vec (r : ℂ))‖^2)⁻¹ - _| ≤ _ at hL
    constructor
    · have htri := abs_sub_bound hL.1 hh.1
      convert htri using 1 <;> first | done | (congr 1; ring)
    · have htri := abs_sub_bound hL.2 hh.2
      convert htri using 1 <;> first | done | (congr 1; ring)
  obtain ⟨hk,hl⟩ := two_coefficients_unique 4 (h.mono fun _ hx => hx.1)
  have ha : tiltedSchurA4 hP5 - L.a₄ = 0 := by
    have ha' : ∀ᶠ r : ℝ in 𝓝[>] 0, |tiltedSchurA4 hP5 - L.a₄| ≤ (C+D₀)*r^2 := by
      filter_upwards [h,hpos] with r hr hpr
      have hh := hr.2
      rw [zero_mul,add_zero,abs_mul,abs_of_pos (pow_pos hpr _),
        show (C+D₀)*r^(4+4-2) = ((C+D₀)*r^2)*r^4 by ring] at hh
      exact le_of_mul_le_mul_right hh (pow_pos hpr _)
    have hlim : Tendsto (fun r : ℝ => (C+D₀)*r^2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (positive_time_tendsto.pow 2).const_mul (C+D₀)
    exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hlim ha')
  exact ⟨sub_eq_zero.mp hk, (sub_eq_zero.mp ha).symm, (sub_eq_zero.mp hl).symm⟩

/-- The existing F2/F3Real witness, with its quartic amplitude and sextic
rate computed using the actual centered fibre blocks. -/
theorem tilted_F2_F3Real_computed (hP5 : Ginibre.Fluct.Palm.P5Intrinsic) :
    ∃ (L : ModeData) (u : D), F2 L u ∧ F3Real fibreData L ∧
      L.a₄ = tiltedSchurA4 hP5 ∧ L.l₆ = tiltedSchurLambda6 hP5 := by
  obtain ⟨L,u,hF2,hF3⟩ := tilted_F2_F3Real hP5
  exact ⟨L,u,hF2,hF3,(tilted_F2_coefficient_pin hP5 hF2).2⟩

end Ginibre.Fluct.T2
