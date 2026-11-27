import Ginibre.Limit.GinInst
import Ginibre.Limit.PalmRot



















namespace GinInst.MoveComm

open MeasureTheory Set
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite
open GinibreLimit GinibreLimit.Invariance GinibrePalm GinibrePalmRot
open Ginibre.Static

noncomputable section

/-! ## `mapConf` of a dirac-augmented configuration -/

/-- An isometry carries `ξ + δ_w` to `Tξ + δ_{Tw}`. -/
theorem mapConf_addDirac (T : ℂ ≃ᵢ ℂ) (ξ : Conf) (w : ℂ) :
    mapConf T (GinInst.addDirac ξ w) = GinInst.addDirac (mapConf T ξ) (T w) := by
  refine Conf.ext ?_
  change Measure.map T (ξ.toMeasure + Measure.dirac w) =
    Measure.map T ξ.toMeasure + Measure.dirac (T w)
  rw [Measure.map_add _ _ T.continuous.measurable, Measure.map_dirac' T.continuous.measurable]

/-! ## Move commutation for an isometry fixing `0` -/

/-- **Move commutation.** For an isometry `T` with `T 0 = 0`, `T` carries the displacement
`η - δ_z + δ_{z+h}` to `Tη - δ_{Tz} + δ_{Tz + Th}`, i.e. the move at `(Tη, Tz)` by `Th`. -/
theorem mapConf_kin_move (T : ℂ ≃ᵢ ℂ) (h0 : T 0 = 0) (p : Conf × ℂ) (h : ℂ) :
    mapConf T (GinInst.kin.move p h) = GinInst.kin.move (markedIsoEquiv T p) (T h) := by
  change mapConf T (GinInst.addDirac (eraseAt p.1 p.2) (p.2 + h)) =
    GinInst.addDirac (eraseAt (mapConf T p.1) (T p.2)) (T p.2 + T h)
  rw [mapConf_addDirac, mapConf_eraseAt, iso_add_of_map_zero T h0]

/-- Translation commutation for an isometry fixing `0`, stated for `GinInst.kin`. -/
theorem kin_shift_comp_iso (T : ℂ ≃ᵢ ℂ) (h0 : T 0 = 0) (a : ℂ) (η : Conf) :
    mapConf T (GinInst.kin.shift a η) = GinInst.kin.shift (T a) (mapConf T η) :=
  mapConf_shift T h0 a η

/-! ## The Ginibre rotation clauses (the exact premises of Lemma 3.2 and Cor 3.3(a)) -/

/-- **Shift commutation for `R_u⁻¹`:** `R_u⁻¹ (T_a η) = T_{u⁻¹a} (R_u⁻¹ η)`, the `hshift`
premise of `kin_D_comp_rot` and `kin_trialOf_comp_rot` (with `ρ = rotConf u⁻¹`). -/
theorem rotConf_kin_shift (u : Circle) (a : ℂ) (η : Conf) :
    rotConf u⁻¹ (GinInst.kin.shift a η) = GinInst.kin.shift ((u : ℂ)⁻¹ * a) (rotConf u⁻¹ η) :=
  rotConf_inv_shift u a η

/-- **Move commutation for `R_u⁻¹`:** `R_u⁻¹ (move p h) = move (R_u⁻¹ p) (u⁻¹ h)`, the `hmove`
premise of `kin_grad_comp_rot`, `kin_trialOf_comp_rot` and `gin_action_trialOf_comp_rot`
(with `ρ = rotConf u⁻¹` and `ρs = rotMarked u⁻¹`). -/
theorem rotConf_kin_move (u : Circle) (p : Conf × ℂ) (h : ℂ) :
    rotConf u⁻¹ (GinInst.kin.move p h) = GinInst.kin.move (rotMarked u⁻¹ p) ((u : ℂ)⁻¹ * h) := by
  have hT : rotIso u⁻¹ h = (u : ℂ)⁻¹ * h := by rw [rotIso_apply, Circle.coe_inv]
  rw [← hT]
  exact mapConf_kin_move (rotIso u⁻¹) (rotIso_zero u⁻¹) p h

/-! ## Instantiated corollaries for `GinInst.kin` (no commutation hypotheses) -/

/-- **D covariance (Lemma 3.2, D clause) for `GinInst.kin`.**
`D(g ∘ R_u⁻¹)(η) = u · Dg(R_u⁻¹ η)`. -/
theorem kin_D_comp_rotConf (u : Circle) (g : Conf → ℝ) (η : Conf) :
    GinInst.kin.D (g ∘ rotConf u⁻¹) η = (u : ℂ) * GinInst.kin.D g (rotConf u⁻¹ η) :=
  kin_D_comp_rot GinInst.kin u (rotConf u⁻¹) (rotConf_kin_shift u) g η

/-- **Gradient covariance (Lemma 3.2, gradient clause) for `GinInst.kin`.**
`∇(g ∘ R_u⁻¹)(p) = u · ∇g(R_u⁻¹ p)`. -/
theorem kin_grad_comp_rotConf (u : Circle) (g : Conf → ℝ) (p : Conf × ℂ) :
    GinInst.kin.grad (g ∘ rotConf u⁻¹) p = (u : ℂ) * GinInst.kin.grad g (rotMarked u⁻¹ p) :=
  kin_grad_comp_rot GinInst.kin u (rotConf u⁻¹) (rotMarked u⁻¹) (rotConf_kin_move u) g p

/-- **Trial covariance (Lemma 3.2) for `GinInst.kin`.** The trial of `g ∘ R_u⁻¹` is the rotated
trial of `g`. -/
theorem kin_trialOf_comp_rotConf (u : Circle) (g : Conf → ℝ) :
    GinInst.kin.trialOf (g ∘ rotConf u⁻¹) =
      (GinInst.kin.trialOf g).rotate (u : ℂ) (rotConf u⁻¹) (rotMarked u⁻¹) :=
  kin_trialOf_comp_rot GinInst.kin u (rotConf u⁻¹) (rotMarked u⁻¹) (rotConf_kin_shift u)
    (rotConf_kin_move u) g

/-- **Action covariance (Cor 3.3(a)) for `GinInst.kin` with `GinInst.νs`.**
`Q_{u e}(g ∘ R_u⁻¹) = Q_e(g)`. The marking identity is `GinInst.ginMarkingId`. -/
theorem kin_action_trialOf_comp_rotConf (u : Circle) (g : Conf → ℝ) (e : ℂ) :
    action palmLaw GinInst.νs ((u : ℂ) * e) (GinInst.kin.trialOf (g ∘ rotConf u⁻¹)) =
      action palmLaw GinInst.νs e (GinInst.kin.trialOf g) :=
  gin_action_trialOf_comp_rot (fun f hf => GinInst.ginMarkingId f hf) GinInst.kin rfl u
    (rotConf_kin_move u) g e

/-- **Rotation covariance of a core trial class (Cor 3.3(b) at the core level) for
`GinInst.kin` with `GinInst.νs`.** The only hypothesis is core stability `hC`, which is a
membership condition on the core, not a commutation clause. -/
theorem kin_rotationCovariant_trials {C : Set (Conf → ℝ)}
    (hC : ∀ u : Circle, ∀ g ∈ C, g ∘ rotConf u⁻¹ ∈ C) :
    RotationCovariant palmLaw GinInst.νs (GinInst.kin.trials C) :=
  gin_rotationCovariant_trials (fun f hf => GinInst.ginMarkingId f hf) GinInst.kin rfl
    (fun u p h => rotConf_kin_move u p h) hC

end

end GinInst.MoveComm
