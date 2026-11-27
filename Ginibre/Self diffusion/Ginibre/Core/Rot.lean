import Ginibre.Core.KinD
import Ginibre.Limit.MoveComm






















namespace Ginibre.Core

open MeasureTheory Set Filter Topology
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Static
open GinibrePalm GinibreLimit GinibreLimit.Simple GinibreLimit.Invariance GinibrePalmRot
open GinInst.MoveComm
open scoped ContDiff ENNReal

noncomputable section

/-! ## Simplicity and the rotation of configurations -/

theorem simple_rotConf (u : Circle) (ξ : Conf) : simple (rotConf u ξ) ↔ simple ξ :=
  simple_mapConf _ ξ

@[simp] lemma rotMarked_fst (u : Circle) (p : Conf × ℂ) : (rotMarked u p).1 = rotConf u p.1 := rfl

/-! ## Commutation of the frozen kinematics with `R_u⁻¹` -/

/-- `R_u⁻¹ (shiftD a η) = shiftD (u⁻¹ a) (R_u⁻¹ η)`. -/
theorem rotConf_kinD_shift (u : Circle) (a : ℂ) (η : Conf) :
    rotConf u⁻¹ (kinD.shift a η) = kinD.shift ((u : ℂ)⁻¹ * a) (rotConf u⁻¹ η) := by
  change rotConf u⁻¹ (shiftD a η) = shiftD ((u : ℂ)⁻¹ * a) (rotConf u⁻¹ η)
  by_cases hη : simple η
  · have hη' : simple (rotConf u⁻¹ η) := (simple_rotConf _ _).2 hη
    simp only [shiftD, hη, hη', ↓reduceIte]
    exact rotConf_inv_shift u a η
  · have hη' : ¬ simple (rotConf u⁻¹ η) := fun h => hη ((simple_rotConf _ _).1 h)
    simp only [shiftD, hη, hη', ↓reduceIte]

/-- `R_u⁻¹ (moveD p h) = moveD (R_u⁻¹ p) (u⁻¹ h)`. -/
theorem rotConf_kinD_move (u : Circle) (p : Conf × ℂ) (h : ℂ) :
    rotConf u⁻¹ (kinD.move p h) = kinD.move (rotMarked u⁻¹ p) ((u : ℂ)⁻¹ * h) := by
  change rotConf u⁻¹ (moveD p h) = moveD (rotMarked u⁻¹ p) ((u : ℂ)⁻¹ * h)
  have hk := rotConf_kin_move u p h
  have h1 : simple (rotMarked u⁻¹ p).1 ↔ simple p.1 := simple_rotConf _ _
  have h2 : simple (GinInst.kin.move (rotMarked u⁻¹ p) ((u : ℂ)⁻¹ * h)) ↔
      simple (GinInst.kin.move p h) := by rw [← hk, simple_rotConf]
  unfold moveD
  by_cases hc : simple p.1 ∧ simple (GinInst.kin.move p h)
  · have hc' : simple (rotMarked u⁻¹ p).1 ∧
        simple (GinInst.kin.move (rotMarked u⁻¹ p) ((u : ℂ)⁻¹ * h)) := by rw [h1, h2]; exact hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc'), hk]
  · have hc' : ¬ (simple (rotMarked u⁻¹ p).1 ∧
        simple (GinInst.kin.move (rotMarked u⁻¹ p) ((u : ℂ)⁻¹ * h))) := by rw [h1, h2]; exact hc
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc')]
    rfl

/-! ## The guard is carried along (generic kinematics) -/

section Guard

variable {Ω Ωs : Type*}

/-- If the kinematic maps commute with `ρ` (the clauses of `kin_trialOf_comp_rot`), the guard
passes from `g` to `g ∘ ρ`. -/
theorem kinematicDifferentiable_comp_rot (κ : Kinematics Ω Ωs) (u : Circle) (ρ : Ω → Ω)
    (ρs : Ωs → Ωs)
    (hshift : ∀ a η, ρ (κ.shift a η) = κ.shift ((u : ℂ)⁻¹ * a) (ρ η))
    (hmove : ∀ p h, ρ (κ.move p h) = κ.move (ρs p) ((u : ℂ)⁻¹ * h)) {g : Ω → ℝ}
    (hg : KinematicDifferentiable κ g) : KinematicDifferentiable κ (g ∘ ρ) := by
  have hL : ∀ x : ℂ, DifferentiableAt ℝ (rotation u⁻¹) x := fun x =>
    (rotation u⁻¹).toContinuousLinearEquiv.differentiableAt
  constructor
  · intro η
    have h : (fun a : ℂ => (g ∘ ρ) (κ.shift a η)) =
        (fun b : ℂ => g (κ.shift b (ρ η))) ∘ (rotation u⁻¹) := by
      funext a
      simp only [Function.comp_apply, hshift, rotation_apply, Circle.coe_inv]
    rw [h]
    refine DifferentiableAt.comp (0 : ℂ) ?_ (hL 0)
    rw [map_zero]
    exact hg.1 (ρ η)
  · intro p
    have h : (fun h : ℂ => (g ∘ ρ) (κ.move p h)) =
        (fun b : ℂ => g (κ.move (ρs p) b)) ∘ (rotation u⁻¹) := by
      funext h
      simp only [Function.comp_apply, hmove, rotation_apply, Circle.coe_inv]
    rw [h]
    refine DifferentiableAt.comp (0 : ℂ) ?_ (hL 0)
    rw [map_zero]
    exact hg.2 (ρs p)

end Guard

theorem kinD_kinematicDifferentiable_comp_rotConf (u : Circle) {g : Conf → ℝ}
    (hg : KinematicDifferentiable kinD g) :
    KinematicDifferentiable kinD (g ∘ rotConf u⁻¹) :=
  kinematicDifferentiable_comp_rot kinD u (rotConf u⁻¹) (rotMarked u⁻¹) (rotConf_kinD_shift u)
    (rotConf_kinD_move u) hg

theorem kin_kinematicDifferentiable_comp_rotConf (u : Circle) {g : Conf → ℝ}
    (hg : KinematicDifferentiable GinInst.kin g) :
    KinematicDifferentiable GinInst.kin (g ∘ rotConf u⁻¹) :=
  kinematicDifferentiable_comp_rot GinInst.kin u (rotConf u⁻¹) (rotMarked u⁻¹)
    (rotConf_kin_shift u) (rotConf_kin_move u) hg

/-! ## Core stability `hC` -/

lemma preimage_rotIso_ball (u : Circle) (R : ℝ) :
    (rotIso u) ⁻¹' Metric.ball (0 : ℂ) R = Metric.ball 0 R := by
  ext z
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, rotIso_apply, norm_mul,
    Circle.norm_coe, one_mul]

lemma restrict_rotConf_ball (u : Circle) (R : ℝ) (ξ : Conf) :
    (rotConf u ξ).toMeasure.restrict (Metric.ball 0 R) =
      (ξ.toMeasure.restrict (Metric.ball 0 R)).map (rotIso u) := by
  change (Measure.map (rotIso u) ξ.toMeasure).restrict (Metric.ball 0 R) = _
  rw [Measure.restrict_map (rotIso u).continuous.measurable Metric.isOpen_ball.measurableSet,
    preimage_rotIso_ball]

/-- Locality with the same radius is preserved by a rotation. -/
theorem IsLocal.comp_rotConf {R : ℝ} {g : Conf → ℝ} (hg : IsLocal R g) (u : Circle) :
    IsLocal R (g ∘ rotConf u) := fun ξ ξ' h => by
  simp only [Function.comp_apply]
  exact hg _ _ (by rw [restrict_rotConf_ball, restrict_rotConf_ball, h])

/-- The tuple chart of `g ∘ R_u`. -/
theorem comp_rotConf_ofTuple (u : Circle) (g : Conf → ℝ) {N : ℕ} (x : Fin N → ℂ) :
    (g ∘ rotConf u) (ofTuple x) = g (ofTuple fun i => (u : ℂ) * x i) :=
  congrArg g (mapConf_ofTuple (rotIso u) x)

theorem contDiff_rotTuple (u : Circle) (N : ℕ) :
    ContDiff ℝ ∞ (fun x : Fin N → ℂ => fun i => (u : ℂ) * x i) :=
  contDiff_pi.2 fun i => contDiff_const.mul (contDiff_apply ℝ ℂ i)

theorem injective_rotTuple (u : Circle) {N : ℕ} {x : Fin N → ℂ} (hx : Function.Injective x) :
    Function.Injective (fun i => (u : ℂ) * x i) := fun _ _ hij =>
  hx (mul_left_cancel₀ (Circle.coe_ne_zero u) hij)

theorem DistSmooth.comp_rotConf {g : Conf → ℝ} (hg : DistSmooth g) (u : Circle) :
    DistSmooth (g ∘ rotConf u) := fun N => by
  have e : (fun x : Fin N → ℂ => (g ∘ rotConf u) (ofTuple x)) =
      (fun y : Fin N → ℂ => g (ofTuple y)) ∘ (fun x : Fin N → ℂ => fun i => (u : ℂ) * x i) := by
    funext x; exact comp_rotConf_ofTuple u g x
  rw [e]
  exact (hg N).comp (contDiff_rotTuple u N).contDiffOn fun x hx => injective_rotTuple u hx

theorem FullSmooth.comp_rotConf {g : Conf → ℝ} (hg : FullSmooth g) (u : Circle) :
    FullSmooth (g ∘ rotConf u) := fun N => by
  have e : (fun x : Fin N → ℂ => (g ∘ rotConf u) (ofTuple x)) =
      (fun y : Fin N → ℂ => g (ofTuple y)) ∘ (fun x : Fin N → ℂ => fun i => (u : ℂ) * x i) := by
    funext x; exact comp_rotConf_ofTuple u g x
  rw [e]
  exact (hg N).comp (contDiff_rotTuple u N)

/-- **Core stability of `𝒞_dist`** under every rotation (same locality radius). -/
theorem comp_rotConf_mem_Cdist (u : Circle) {g : Conf → ℝ} (hg : g ∈ Cdist) :
    g ∘ rotConf u ∈ Cdist := by
  obtain ⟨hm, ⟨R, hR⟩, hs⟩ := hg
  exact ⟨hm.comp (rotConf u).measurable, ⟨R, hR.comp_rotConf u⟩, hs.comp_rotConf u⟩

/-- **Core stability of `Csector`** under every rotation (same locality radius). -/
theorem comp_rotConf_mem_Csector (u : Circle) {g : Conf → ℝ} (hg : g ∈ Csector) :
    g ∘ rotConf u ∈ Csector := by
  obtain ⟨hm, ⟨R, hR⟩, hs⟩ := hg
  exact ⟨hm.comp (rotConf u).measurable, ⟨R, hR.comp_rotConf u⟩, hs.comp_rotConf u⟩

/-- The `hC` premise of `kin_rotationCovariant_trials` / `kin_trials_rotate_mem` at `Cdist`. -/
theorem Cdist_rotStable : ∀ u : Circle, ∀ g ∈ Cdist, g ∘ rotConf u⁻¹ ∈ Cdist :=
  fun u _ hg => comp_rotConf_mem_Cdist u⁻¹ hg

/-- The `hC` premise at `Csector`. -/
theorem Csector_rotStable : ∀ u : Circle, ∀ g ∈ Csector, g ∘ rotConf u⁻¹ ∈ Csector :=
  fun u _ hg => comp_rotConf_mem_Csector u⁻¹ hg

/-! ## Rotation covariance of `kinD` trials -/

theorem ginMarking_νs : ∀ f : Conf × ℂ → ℝ≥0∞, Measurable f →
    ∫⁻ p, f p ∂GinInst.νs = ∫⁻ η, ∫⁻ z, f (η, z) ∂η.toMeasure ∂palmLaw :=
  fun f hf => GinInst.ginMarkingId f hf

/-- D covariance for `kinD`: `D(g ∘ R_u⁻¹)(η) = u · Dg(R_u⁻¹ η)`. -/
theorem kinD_D_comp_rotConf (u : Circle) (g : Conf → ℝ) (η : Conf) :
    kinD.D (g ∘ rotConf u⁻¹) η = (u : ℂ) * kinD.D g (rotConf u⁻¹ η) :=
  kin_D_comp_rot kinD u (rotConf u⁻¹) (rotConf_kinD_shift u) g η

/-- Gradient covariance for `kinD`: `∇(g ∘ R_u⁻¹)(p) = u · ∇g(R_u⁻¹ p)`. -/
theorem kinD_grad_comp_rotConf (u : Circle) (g : Conf → ℝ) (p : Conf × ℂ) :
    kinD.grad (g ∘ rotConf u⁻¹) p = (u : ℂ) * kinD.grad g (rotMarked u⁻¹ p) :=
  kin_grad_comp_rot kinD u (rotConf u⁻¹) (rotMarked u⁻¹) (rotConf_kinD_move u) g p

/-- Trial covariance for `kinD`. -/
theorem kinD_trialOf_comp_rotConf (u : Circle) (g : Conf → ℝ) :
    kinD.trialOf (g ∘ rotConf u⁻¹) =
      (kinD.trialOf g).rotate (u : ℂ) (rotConf u⁻¹) (rotMarked u⁻¹) :=
  kin_trialOf_comp_rot kinD u (rotConf u⁻¹) (rotMarked u⁻¹) (rotConf_kinD_shift u)
    (rotConf_kinD_move u) g

/-- Action covariance for `kinD` with `GinInst.νs`: `Q_{u e}(g ∘ R_u⁻¹) = Q_e(g)`. -/
theorem kinD_action_trialOf_comp_rotConf (u : Circle) (g : Conf → ℝ) (e : ℂ) :
    action palmLaw GinInst.νs ((u : ℂ) * e) (kinD.trialOf (g ∘ rotConf u⁻¹)) =
      action palmLaw GinInst.νs e (kinD.trialOf g) := by
  rw [kinD_trialOf_comp_rotConf]
  exact action_rotate (Circle.norm_coe u) (measurePreserving_rotConf_palmLaw _)
    (measurePreserving_rotMarked_of_marking _ ginMarking_νs) e _

/-- A rotation-stable core has a rotation-stable `kinD` trial class. -/
theorem kinD_trials_rotate_mem {C : Set (Conf → ℝ)}
    (hC : ∀ u : Circle, ∀ g ∈ C, g ∘ rotConf u⁻¹ ∈ C) (u : Circle) :
    ∀ t ∈ kinD.trials C, t.rotate (u : ℂ) (rotConf u⁻¹) (rotMarked u⁻¹) ∈ kinD.trials C :=
  kin_trials_rotate_mem kinD u (rotConf u⁻¹) (rotMarked u⁻¹) (rotConf_kinD_shift u)
    (rotConf_kinD_move u) (hC u)

theorem kinD_trials_Cdist_rotate_mem (u : Circle) :
    ∀ t ∈ kinD.trials Cdist, t.rotate (u : ℂ) (rotConf u⁻¹) (rotMarked u⁻¹) ∈ kinD.trials Cdist :=
  kinD_trials_rotate_mem Cdist_rotStable u

theorem kinD_trials_Csector_rotate_mem (u : Circle) :
    ∀ t ∈ kinD.trials Csector,
      t.rotate (u : ℂ) (rotConf u⁻¹) (rotMarked u⁻¹) ∈ kinD.trials Csector :=
  kinD_trials_rotate_mem Csector_rotStable u

/-- `boundedPart` stability: a bounded trial stays bounded (same bound) after rotation. -/
theorem boundedPart_rotate_mem {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {T : Set (Trial Ω Ωs)} {u : ℂ} {ρ : Ω ≃ᵐ Ω} {ρs : Ωs ≃ᵐ Ωs}
    (hT : ∀ t ∈ T, t.rotate u ρ ρs ∈ T) :
    ∀ t ∈ boundedPart T, t.rotate u ρ ρs ∈ boundedPart T := by
  rintro t ⟨ht, M, hM⟩
  exact ⟨hT t ht, M, fun η => hM (ρ η)⟩

theorem kinD_boundedPart_Cdist_rotate_mem (u : Circle) :
    ∀ t ∈ boundedPart (kinD.trials Cdist),
      t.rotate (u : ℂ) (rotConf u⁻¹) (rotMarked u⁻¹) ∈ boundedPart (kinD.trials Cdist) :=
  boundedPart_rotate_mem (kinD_trials_Cdist_rotate_mem u)

/-- Rotation covariance of the `kinD` trial class of a rotation-stable core. -/
theorem kinD_rotationCovariant_trials {C : Set (Conf → ℝ)}
    (hC : ∀ u : Circle, ∀ g ∈ C, g ∘ rotConf u⁻¹ ∈ C) :
    RotationCovariant palmLaw GinInst.νs (kinD.trials C) :=
  rotationCovariant_of_stable fun u hu =>
    ⟨rotConf (toCircle u hu)⁻¹, rotMarked (toCircle u hu)⁻¹,
      measurePreserving_rotConf_palmLaw _, measurePreserving_rotMarked_of_marking _ ginMarking_νs,
      kinD_trials_rotate_mem hC (toCircle u hu)⟩

/-! ## Concrete outputs (no remaining hypotheses) -/

theorem kinD_rotationCovariant_Cdist : RotationCovariant palmLaw GinInst.νs (kinD.trials Cdist) :=
  kinD_rotationCovariant_trials Cdist_rotStable

theorem kinD_rotationCovariant_Csector :
    RotationCovariant palmLaw GinInst.νs (kinD.trials Csector) :=
  kinD_rotationCovariant_trials Csector_rotStable

/-- B3(iv) at the concrete core for the physical kinematics `GinInst.kin`, `Cdist`. -/
theorem kin_rotationCovariant_Cdist :
    RotationCovariant palmLaw GinInst.νs (GinInst.kin.trials Cdist) :=
  kin_rotationCovariant_trials Cdist_rotStable

/-- B3(iv) at the concrete core for the physical kinematics `GinInst.kin`, `Csector`. -/
theorem kin_rotationCovariant_Csector :
    RotationCovariant palmLaw GinInst.νs (GinInst.kin.trials Csector) :=
  kin_rotationCovariant_trials Csector_rotStable

/-- Rotation covariance of the bounded finite-energy `kinD` trials of `Cdist`. -/
theorem kinD_rotationCovariant_l2Part_boundedPart_Cdist :
    RotationCovariant palmLaw GinInst.νs
      (l2Part palmLaw GinInst.νs (boundedPart (kinD.trials Cdist))) :=
  gin_rotationCovariant_l2Part ginMarking_νs kinD_boundedPart_Cdist_rotate_mem

/-- Rotation covariance of the finite-energy `kinD` trials of `Cdist`. -/
theorem kinD_rotationCovariant_l2Part_Cdist :
    RotationCovariant palmLaw GinInst.νs (l2Part palmLaw GinInst.νs (kinD.trials Cdist)) :=
  gin_rotationCovariant_l2Part ginMarking_νs kinD_trials_Cdist_rotate_mem

/-- **The `hb` input (implication).** A lower bound in direction `1` on the bounded
finite-energy `kinD` trials of `Cdist` gives the `hb` binder of
`staticPositiveDiffusionGuarded_of_bounded` at `Tb = boundedPart (kinD.trials Cdist)`. -/
theorem kinD_Cdist_hb_of_e1 {d₀ : ℝ}
    (h1 : ∀ t ∈ l2Part palmLaw GinInst.νs (boundedPart (kinD.trials Cdist)),
      ENNReal.ofReal d₀ ≤ action palmLaw GinInst.νs 1 t) :
    ∀ e : ℂ, ‖e‖ = 1 → ∀ t ∈ l2Part palmLaw GinInst.νs (boundedPart (kinD.trials Cdist)),
      ENNReal.ofReal d₀ ≤ action palmLaw GinInst.νs e t :=
  gin_hb_of_e1 ginMarking_νs kinD_boundedPart_Cdist_rotate_mem h1

end

end Ginibre.Core
