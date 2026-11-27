import Ginibre.Limit.Palm
import Ginibre.Static.Closure












namespace GinibrePalmRot

open MeasureTheory Set
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite
open GinibreLimit GinibreLimit.Invariance GinibrePalm
open scoped ENNReal NNReal

noncomputable section

/-! ## Functoriality of `mapConf` -/

lemma mapConf_mapConf (S T : ℂ ≃ᵢ ℂ) (ξ : Conf) :
    mapConf T (mapConf S ξ) = mapConf (S.trans T) ξ := by
  refine Conf.ext ?_
  change Measure.map T (Measure.map S ξ.toMeasure) = Measure.map (S.trans T) ξ.toMeasure
  rw [Measure.map_map T.continuous.measurable S.continuous.measurable]
  rfl

lemma mapConf_refl (ξ : Conf) : mapConf (IsometryEquiv.refl ℂ) ξ = ξ := by
  refine Conf.ext ?_
  change Measure.map (fun z => z) ξ.toMeasure = ξ.toMeasure
  exact Measure.map_id

lemma mapConf_symm_mapConf (T : ℂ ≃ᵢ ℂ) (ξ : Conf) : mapConf T.symm (mapConf T ξ) = ξ := by
  rw [mapConf_mapConf]
  have : T.trans T.symm = IsometryEquiv.refl ℂ := by
    ext z; exact T.symm_apply_apply z
  rw [this, mapConf_refl]

lemma mapConf_mapConf_symm (T : ℂ ≃ᵢ ℂ) (ξ : Conf) : mapConf T (mapConf T.symm ξ) = ξ := by
  simpa using mapConf_symm_mapConf T.symm ξ

/-- Erasing one occurrence commutes with an isometry. -/
lemma mapConf_eraseAt (T : ℂ ≃ᵢ ℂ) (ξ : Conf) (z : ℂ) :
    mapConf T (eraseAt ξ z) = eraseAt (mapConf T ξ) (T z) := by
  refine Conf.ext (Measure.ext fun s hs => ?_)
  have hs' : MeasurableSet (T ⁻¹' s) := T.continuous.measurable hs
  have h1 : (mapConf T ξ).toMeasure {T z} = ξ.toMeasure {z} := by
    rw [mapConf_apply _ _ (measurableSet_singleton _)]
    congr 1
    ext w
    simp [T.injective.eq_iff]
  have h2 : (s.indicator (1 : ℂ → ℝ≥0∞)) (T z) = ((T ⁻¹' s).indicator 1) z := by
    simp only [Set.indicator, Set.mem_preimage, Pi.one_apply]
    rfl
  change (mapConf T (eraseAt ξ z)).toMeasure s = (eraseAt (mapConf T ξ) (T z)).toMeasure s
  rw [mapConf_apply _ _ hs, eraseAt_apply _ _ hs', eraseAt_apply _ _ hs, h1, mapConf_apply _ _ hs,
    h2]

lemma iso_add_of_map_zero (T : ℂ ≃ᵢ ℂ) (h0 : T 0 = 0) (w a : ℂ) : T (w + a) = T w + T a := by
  have h := map_add T.toRealLinearIsometryEquiv w a
  simp only [IsometryEquiv.toRealLinearIsometryEquiv_apply, h0, sub_zero] at h
  exact h

lemma iso_neg_of_map_zero (T : ℂ ≃ᵢ ℂ) (h0 : T 0 = 0) (z : ℂ) : T (-z) = -T z := by
  have h := map_neg T.toRealLinearIsometryEquiv z
  simp only [IsometryEquiv.toRealLinearIsometryEquiv_apply, h0, sub_zero] at h
  exact h

/-- Translation commutes with an isometry fixing the origin. -/
lemma mapConf_shift (T : ℂ ≃ᵢ ℂ) (h0 : T 0 = 0) (a : ℂ) (ζ : Conf) :
    mapConf T (shift a ζ) = shift (T a) (mapConf T ζ) := by
  unfold shift
  rw [mapConf_mapConf, mapConf_mapConf]
  congr 1
  ext w
  simp [iso_add_of_map_zero T h0]

/-- Rooted form: `R T_{-z}(ξ - δ_z) = T_{-Rz}(Rξ - δ_{Rz})`. -/
lemma mapConf_recentre_erase (T : ℂ ≃ᵢ ℂ) (h0 : T 0 = 0) (ξ : Conf) (z : ℂ) :
    mapConf T (shift (-z) (eraseAt ξ z)) = shift (-(T z)) (eraseAt (mapConf T ξ) (T z)) := by
  rw [mapConf_shift T h0, mapConf_eraseAt, iso_neg_of_map_zero T h0]

lemma map_ginInf_mapConf (T : ℂ ≃ᵢ ℂ) :
    (ginInf : Measure Conf).map (mapConf T) = (ginInf : Measure Conf) := by
  have h := congrArg (fun P : ProbabilityMeasure Conf => (P : Measure Conf)) (map_ginInf_iso T)
  rw [ProbabilityMeasure.toMeasure_map] at h
  exact h

/-- Atom integral after an isometry of the configuration. -/
lemma atomIntegral_mapConf (T : ℂ ≃ᵢ ℂ) (h0 : T 0 = 0) {F : ℂ × Conf → ℝ≥0∞}
    (hF : Measurable F) (ξ : Conf) :
    ∫⁻ w, F (w, shift (-w) (eraseAt (mapConf T ξ) w)) ∂(mapConf T ξ).toMeasure =
      ∫⁻ z, F (T z, mapConf T (shift (-z) (eraseAt ξ z))) ∂ξ.toMeasure := by
  have hm : Measurable fun w : ℂ => F (w, shift (-w) (eraseAt (mapConf T ξ) w)) :=
    (measurable_atomTerm hF).comp (measurable_id.prodMk measurable_const)
  change ∫⁻ w, _ ∂(Measure.map T ξ.toMeasure) = _
  rw [lintegral_map hm T.continuous.measurable]
  refine lintegral_congr fun z => ?_
  rw [mapConf_recentre_erase T h0]



/-- `∫ g ∘ R dν = ∫ g dν` for every isometry `R` fixing the origin and measurable `g ≥ 0`. -/
theorem lintegral_palmLaw_comp_mapConf (T : ℂ ≃ᵢ ℂ) (h0 : T 0 = 0) {g : Conf → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ η, g (mapConf T η) ∂palmLaw = ∫⁻ η, g η ∂palmLaw := by
  set B : Set ℂ := Metric.ball (0 : ℂ) 1 with hBdef
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hI : Measurable (B.indicator (1 : ℂ → ℝ≥0∞)) := measurable_one.indicator hB
  set F : ℂ × Conf → ℝ≥0∞ := fun p => B.indicator 1 p.1 * g p.2 with hFdef
  have hF : Measurable F := (hI.comp measurable_fst).mul (hg.comp measurable_snd)
  set G : ℂ × Conf → ℝ≥0∞ := fun p => F (T p.1, mapConf T p.2) with hGdef
  have hG : Measurable G :=
    hF.comp ((T.continuous.measurable.comp measurable_fst).prodMk
      ((measurable_mapConf T).comp measurable_snd))
  have hA := lintegral_palm_atoms hF
  have hAG := lintegral_palm_atoms hG
  have hLHS : ∫⁻ ξ, ∫⁻ z, G (z, shift (-z) (eraseAt ξ z)) ∂ξ.toMeasure ∂(ginInf : Measure Conf) =
      ∫⁻ ξ, ∫⁻ z, F (z, shift (-z) (eraseAt ξ z)) ∂ξ.toMeasure ∂(ginInf : Measure Conf) := by
    conv_rhs => rw [← map_ginInf_mapConf T,
      lintegral_map (measurable_atomIntegral hF) (measurable_mapConf T)]
    refine lintegral_congr fun ξ => ?_
    rw [atomIntegral_mapConf T h0 hF]
  rw [hLHS, hA] at hAG
  have hR1 : ∫⁻ x, ∫⁻ η, F (x, η) ∂palmLaw ∂(volume : Measure ℂ) =
      volume B * ∫⁻ η, g η ∂palmLaw := by
    have hx : ∀ x, ∫⁻ η, F (x, η) ∂palmLaw = B.indicator 1 x * ∫⁻ η, g η ∂palmLaw :=
      fun x => lintegral_const_mul (B.indicator 1 x) hg
    rw [lintegral_congr fun x => hx x]
    rw [lintegral_mul_const _ hI, lintegral_indicator_one hB]
  have hR2 : ∫⁻ x, ∫⁻ η, G (x, η) ∂palmLaw ∂(volume : Measure ℂ) =
      volume B * ∫⁻ η, g (mapConf T η) ∂palmLaw := by
    have hx : ∀ x, ∫⁻ η, G (x, η) ∂palmLaw =
        B.indicator 1 (T x) * ∫⁻ η, g (mapConf T η) ∂palmLaw :=
      fun x => lintegral_const_mul (B.indicator 1 (T x)) (hg.comp (measurable_mapConf T))
    rw [lintegral_congr fun x => hx x]
    rw [lintegral_mul_const (f := fun x => B.indicator (1 : ℂ → ℝ≥0∞) (T x)) _
      (hI.comp T.continuous.measurable)]
    rw [(measurePreserving_iso T).lintegral_comp hI, lintegral_indicator_one hB]
  rw [hR1, hR2] at hAG
  have hB0 : volume B ≠ 0 := by rw [hBdef, volume_ball_one]; simp [Real.pi_pos]
  have hBt : volume B ≠ ⊤ := by rw [hBdef, volume_ball_one]; exact ENNReal.ofReal_ne_top
  have hK0 : ENNReal.ofReal Real.pi⁻¹ * volume B ≠ 0 :=
    mul_ne_zero (by simp [Real.pi_pos]) hB0
  have hKt : ENNReal.ofReal Real.pi⁻¹ * volume B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt
  rw [← mul_assoc, ← mul_assoc] at hAG
  exact ((ENNReal.mul_right_inj hK0 hKt).1 hAG).symm

/-- **Rooted isometry invariance of `ν`.** `R_* ν = ν` for every isometry fixing `0`. -/
theorem map_palmLaw_mapConf (T : ℂ ≃ᵢ ℂ) (h0 : T 0 = 0) :
    palmLaw.map (mapConf T) = palmLaw :=
  Measure.ext_of_lintegral _ fun g hg => by
    rw [lintegral_map hg (measurable_mapConf T)]
    exact lintegral_palmLaw_comp_mapConf T h0 hg

theorem measurePreserving_mapConf_palmLaw (T : ℂ ≃ᵢ ℂ) (h0 : T 0 = 0) :
    MeasurePreserving (mapConf T) palmLaw palmLaw :=
  ⟨measurable_mapConf T, map_palmLaw_mapConf T h0⟩

/-! ## Measurable equivalences -/

/-- The configuration map of an isometry, as a measurable equivalence. -/
def confIsoEquiv (T : ℂ ≃ᵢ ℂ) : Conf ≃ᵐ Conf where
  toFun := mapConf T
  invFun := mapConf T.symm
  left_inv ξ := mapConf_symm_mapConf T ξ
  right_inv ξ := mapConf_mapConf_symm T ξ
  measurable_toFun := measurable_mapConf T
  measurable_invFun := measurable_mapConf T.symm

@[simp] lemma confIsoEquiv_apply (T : ℂ ≃ᵢ ℂ) (ξ : Conf) : confIsoEquiv T ξ = mapConf T ξ := rfl

/-- The marked map `(η, z) ↦ (Rη, Rz)` as a measurable equivalence of `Conf × ℂ`. -/
def markedIsoEquiv (T : ℂ ≃ᵢ ℂ) : (Conf × ℂ) ≃ᵐ (Conf × ℂ) :=
  MeasurableEquiv.prodCongr (confIsoEquiv T) T.toHomeomorph.toMeasurableEquiv

@[simp] lemma markedIsoEquiv_apply (T : ℂ ≃ᵢ ℂ) (p : Conf × ℂ) :
    markedIsoEquiv T p = (mapConf T p.1, T p.2) := rfl



/-- `ν♯ := ν ⊗ η(dz)` on `Conf × ℂ`. -/
def palmMarked : Measure (Conf × ℂ) := Measure.compProd palmLaw confKernel

theorem lintegral_palmMarked {f : Conf × ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂palmMarked = ∫⁻ η, ∫⁻ z, f (η, z) ∂η.toMeasure ∂palmLaw := by
  rw [palmMarked, Measure.lintegral_compProd hf]
  rfl

/-- Rooted isometry invariance of any measure with the marking identity
`∫ f dνs = ∫ Σ_{z∈η} f(η,z) dν(η)` (so it applies to whatever concrete `ν♯` an instance uses). -/
theorem measurePreserving_markedIsoEquiv_of_marking (T : ℂ ≃ᵢ ℂ) (h0 : T 0 = 0)
    {νs : Measure (Conf × ℂ)}
    (hνs : ∀ f : Conf × ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂νs = ∫⁻ η, ∫⁻ z, f (η, z) ∂η.toMeasure ∂palmLaw) :
    MeasurePreserving (markedIsoEquiv T) νs νs := by
  refine ⟨(markedIsoEquiv T).measurable, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have hfT : Measurable (f ∘ markedIsoEquiv T) := hf.comp (markedIsoEquiv T).measurable
  rw [lintegral_map hf (markedIsoEquiv T).measurable, hνs (fun p => f (markedIsoEquiv T p)) hfT, hνs _ hf]
  have hH : Measurable fun η : Conf => ∫⁻ w, f (η, w) ∂η.toMeasure :=
    Measurable.lintegral_kernel_prod_right (κ := confKernel) (f := fun η w => f (η, w)) hf
  rw [← lintegral_palmLaw_comp_mapConf T h0 hH]
  refine lintegral_congr fun η => ?_
  change ∫⁻ z, f (mapConf T η, T z) ∂η.toMeasure = ∫⁻ w, f (mapConf T η, w) ∂(Measure.map T η.toMeasure)
  rw [lintegral_map (f := fun w => f (mapConf T η, w)) (hf.comp (measurable_const.prodMk measurable_id)) T.continuous.measurable]

theorem measurePreserving_markedIsoEquiv_palmMarked (T : ℂ ≃ᵢ ℂ) (h0 : T 0 = 0) :
    MeasurePreserving (markedIsoEquiv T) palmMarked palmMarked :=
  measurePreserving_markedIsoEquiv_of_marking T h0 fun _ hf => lintegral_palmMarked hf

/-! ## Rotations about the origin -/

/-- The rotation `z ↦ u z` of the plane, as an isometry. -/
def rotIso (u : Circle) : ℂ ≃ᵢ ℂ := (rotation u).toIsometryEquiv

@[simp] lemma rotIso_apply (u : Circle) (z : ℂ) : rotIso u z = u * z := rfl

lemma rotIso_zero (u : Circle) : rotIso u 0 = 0 := by simp

/-- `R_u` on configurations. -/
def rotConf (u : Circle) : Conf ≃ᵐ Conf := confIsoEquiv (rotIso u)

/-- `R_u × R_u` on marked configurations. -/
def rotMarked (u : Circle) : (Conf × ℂ) ≃ᵐ (Conf × ℂ) := markedIsoEquiv (rotIso u)


theorem measurePreserving_rotConf_palmLaw (u : Circle) :
    MeasurePreserving (rotConf u) palmLaw palmLaw :=
  measurePreserving_mapConf_palmLaw (rotIso u) (rotIso_zero u)


theorem measurePreserving_rotMarked_palmMarked (u : Circle) :
    MeasurePreserving (rotMarked u) palmMarked palmMarked :=
  measurePreserving_markedIsoEquiv_palmMarked (rotIso u) (rotIso_zero u)


theorem measurePreserving_rotMarked_of_marking (u : Circle) {νs : Measure (Conf × ℂ)}
    (hνs : ∀ f : Conf × ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂νs = ∫⁻ η, ∫⁻ z, f (η, z) ∂η.toMeasure ∂palmLaw) :
    MeasurePreserving (rotMarked u) νs νs :=
  measurePreserving_markedIsoEquiv_of_marking (rotIso u) (rotIso_zero u) hνs

/-- Translation covariance of the configuration rotation: `R_u T_a = T_{u a} R_u`. -/
lemma rotConf_shift (u : Circle) (a : ℂ) (η : Conf) :
    rotConf u (shift a η) = shift (u * a) (rotConf u η) :=
  mapConf_shift (rotIso u) (rotIso_zero u) a η

/-! ## Gradients under a linear isometry of the plane -/

lemma gradient_comp_linearIsometryEquiv (L : ℂ ≃ₗᵢ[ℝ] ℂ) (f : ℂ → ℝ) (x : ℂ) :
    gradient (f ∘ L) x = L.symm (gradient f (L x)) := by
  apply (InnerProductSpace.toDual ℝ ℂ).injective
  refine ContinuousLinearMap.ext fun v => ?_
  rw [toDual_gradient, InnerProductSpace.toDual_apply_apply,
    ← L.inner_map_map, L.apply_symm_apply, ← InnerProductSpace.toDual_apply_apply,
    toDual_gradient]
  have h := L.toContinuousLinearEquiv.comp_right_fderiv (𝕜 := ℝ) (f := f) (x := x)
  exact congrArg (fun φ : ℂ →L[ℝ] ℝ => φ v) h

/-- Rotation `z ↦ u⁻¹ z` as a real linear isometry (the inverse rotation). -/
lemma rotation_inv_symm_apply (u : Circle) (z : ℂ) : (rotation u⁻¹).symm z = u * z := by
  rw [LinearIsometryEquiv.symm_apply_eq, rotation_apply, ← mul_assoc, Circle.coe_inv,
    inv_mul_cancel₀ (Circle.coe_ne_zero u), one_mul]








section Kin

open Ginibre.Static

variable {Ω Ωs : Type*}

theorem kin_D_comp_rot (κ : Kinematics Ω Ωs) (u : Circle) (ρ : Ω → Ω)
    (hshift : ∀ a η, ρ (κ.shift a η) = κ.shift ((u : ℂ)⁻¹ * a) (ρ η)) (g : Ω → ℝ) (η : Ω) :
    κ.D (g ∘ ρ) η = u * κ.D g (ρ η) := by
  unfold Kinematics.D
  have h : (fun a : ℂ => (g ∘ ρ) (κ.shift a η)) =
      (fun b : ℂ => g (κ.shift b (ρ η))) ∘ (rotation u⁻¹) := by
    funext a
    simp only [Function.comp_apply, hshift, rotation_apply, Circle.coe_inv]
  rw [h, gradient_comp_linearIsometryEquiv, rotation_inv_symm_apply, map_zero]

theorem kin_grad_comp_rot (κ : Kinematics Ω Ωs) (u : Circle) (ρ : Ω → Ω) (ρs : Ωs → Ωs)
    (hmove : ∀ p h, ρ (κ.move p h) = κ.move (ρs p) ((u : ℂ)⁻¹ * h)) (g : Ω → ℝ) (p : Ωs) :
    κ.grad (g ∘ ρ) p = u * κ.grad g (ρs p) := by
  unfold Kinematics.grad
  have h : (fun h : ℂ => (g ∘ ρ) (κ.move p h)) =
      (fun b : ℂ => g (κ.move (ρs p) b)) ∘ (rotation u⁻¹) := by
    funext h
    simp only [Function.comp_apply, hmove, rotation_apply, Circle.coe_inv]
  rw [h, gradient_comp_linearIsometryEquiv, rotation_inv_symm_apply, map_zero]

/-- The trial of `g ∘ ρ` is the rotated trial of `g`. -/
theorem kin_trialOf_comp_rot (κ : Kinematics Ω Ωs) [MeasurableSpace Ω] [MeasurableSpace Ωs]
    (u : Circle) (ρ : Ω ≃ᵐ Ω) (ρs : Ωs ≃ᵐ Ωs)
    (hshift : ∀ a η, ρ (κ.shift a η) = κ.shift ((u : ℂ)⁻¹ * a) (ρ η))
    (hmove : ∀ p h, ρ (κ.move p h) = κ.move (ρs p) ((u : ℂ)⁻¹ * h)) (g : Ω → ℝ) :
    κ.trialOf (g ∘ ρ) = (κ.trialOf g).rotate u ρ ρs := by
  unfold Kinematics.trialOf Trial.rotate
  congr 1
  · funext η; exact kin_D_comp_rot κ u ρ hshift g η
  · funext p; exact kin_grad_comp_rot κ u ρ ρs hmove g p

/-- A core stable under `g ↦ g ∘ ρ_u` has a rotation-stable trial class. -/
theorem kin_trials_rotate_mem (κ : Kinematics Ω Ωs) [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {C : Set (Ω → ℝ)} (u : Circle) (ρ : Ω ≃ᵐ Ω) (ρs : Ωs ≃ᵐ Ωs)
    (hshift : ∀ a η, ρ (κ.shift a η) = κ.shift ((u : ℂ)⁻¹ * a) (ρ η))
    (hmove : ∀ p h, ρ (κ.move p h) = κ.move (ρs p) ((u : ℂ)⁻¹ * h))
    (hC : ∀ g ∈ C, g ∘ ρ ∈ C) :
    ∀ t ∈ κ.trials C, t.rotate u ρ ρs ∈ κ.trials C := by
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g ∘ ρ, hC g hg, kin_trialOf_comp_rot κ u ρ ρs hshift hmove g⟩

end Kin

/-! ## Ginibre translation clause: `R_u⁻¹ T_a = T_{u⁻¹ a} R_u⁻¹` -/

lemma rotConf_inv_shift (u : Circle) (a : ℂ) (η : Conf) :
    rotConf u⁻¹ (shift a η) = shift ((u : ℂ)⁻¹ * a) (rotConf u⁻¹ η) := by
  rw [rotConf_shift, Circle.coe_inv]



theorem gin_D_comp_rotConf {Ωs : Type*} (κ : Ginibre.Static.Kinematics Conf Ωs)
    (hκ : κ.shift = shift) (u : Circle) (g : Conf → ℝ) (η : Conf) :
    κ.D (g ∘ rotConf u⁻¹) η = u * κ.D g (rotConf u⁻¹ η) :=
  kin_D_comp_rot κ u (rotConf u⁻¹) (fun a η => by rw [hκ]; exact rotConf_inv_shift u a η) g η

/-! ## RotAll: from the direction `e₁ = 1` to every unit direction (abstract) -/

section RotAll

open Ginibre.Static

variable {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
  {ν : Measure Ω} {νs : Measure Ωs}

/-- The `L²` property is preserved by a measure-preserving rotation of a trial. -/
theorem isL2_rotate {ρ : Ω ≃ᵐ Ω} {ρs : Ωs ≃ᵐ Ωs} (hρ : MeasurePreserving ρ ν ν)
    (hρs : MeasurePreserving ρs νs νs) (u : ℂ) {t : Trial Ω Ωs} (ht : IsL2 ν νs t) :
    IsL2 ν νs (t.rotate u ρ ρs) :=
  ⟨ht.1.comp_measurePreserving hρ, (ht.2.1.comp_measurePreserving hρ).const_mul u,
    (ht.2.2.comp_measurePreserving hρs).const_mul u⟩

/-- Rotation covariance of the `L²` part of a rotation-stable class. -/
theorem rotationCovariant_l2Part_of_stable {T : Set (Trial Ω Ωs)}
    (h : ∀ u : ℂ, ‖u‖ = 1 → ∃ (ρ : Ω ≃ᵐ Ω) (ρs : Ωs ≃ᵐ Ωs), MeasurePreserving ρ ν ν ∧
      MeasurePreserving ρs νs νs ∧ ∀ t ∈ T, t.rotate u ρ ρs ∈ T) :
    RotationCovariant ν νs (l2Part ν νs T) := by
  refine rotationCovariant_of_stable fun u hu => ?_
  obtain ⟨ρ, ρs, hρ, hρs, hT⟩ := h u hu
  exact ⟨ρ, ρs, hρ, hρs, fun t ht => ⟨hT t ht.1, isL2_rotate hρ hρs u ht.2⟩⟩

/-- **RotAll.** A lower bound in the direction `1` on a rotation-covariant class holds in every
unit direction. -/
theorem action_ge_of_rotationCovariant {K : Set (Trial Ω Ωs)} (h : RotationCovariant ν νs K)
    {c : ℝ≥0∞} (h1 : ∀ t ∈ K, c ≤ action ν νs 1 t) :
    ∀ e : ℂ, ‖e‖ = 1 → ∀ t ∈ K, c ≤ action ν νs e t := by
  intro e he t ht
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hinv : ‖e⁻¹‖ = 1 := by rw [norm_inv, he, inv_one]
  obtain ⟨t', ht', hle⟩ := h e⁻¹ hinv e t ht
  rw [inv_mul_cancel₀ he0] at hle
  exact (h1 t' ht').trans hle

end RotAll

/-! ## Ginibre assembly of P-ROT -/

section GinAssembly

open Ginibre.Static

/-- Unit complex numbers as `Circle` elements. -/
def toCircle (u : ℂ) (hu : ‖u‖ = 1) : Circle := ⟨u, mem_sphere_zero_iff_norm.2 hu⟩

@[simp] lemma coe_toCircle (u : ℂ) (hu : ‖u‖ = 1) : ((toCircle u hu : Circle) : ℂ) = u := rfl

/-- Rotation covariance at the Ginibre objects for any class stable under the Ginibre rotations
`(R_u⁻¹, R_u⁻¹ × R_u⁻¹)`, with `ν = palmLaw` and any `νs` satisfying the marking identity. -/
theorem gin_rotationCovariant_l2Part {νs : Measure (Conf × ℂ)}
    (hνs : ∀ f : Conf × ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂νs = ∫⁻ η, ∫⁻ z, f (η, z) ∂η.toMeasure ∂palmLaw)
    {T : Set (Trial Conf (Conf × ℂ))}
    (hT : ∀ u : Circle, ∀ t ∈ T, t.rotate u (rotConf u⁻¹) (rotMarked u⁻¹) ∈ T) :
    RotationCovariant palmLaw νs (l2Part palmLaw νs T) :=
  rotationCovariant_l2Part_of_stable fun u hu =>
    ⟨rotConf (toCircle u hu)⁻¹, rotMarked (toCircle u hu)⁻¹,
      measurePreserving_rotConf_palmLaw _, measurePreserving_rotMarked_of_marking _ hνs,
      hT (toCircle u hu)⟩

/-- **P-ROT output (the `hb` hypothesis of `staticPositiveDiffusionGuarded_of_bounded`).** A lower
bound in direction `e₁ = 1` on the `L²` part of a Ginibre-rotation-stable class gives the same bound
in every unit direction. -/
theorem gin_hb_of_e1 {νs : Measure (Conf × ℂ)}
    (hνs : ∀ f : Conf × ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂νs = ∫⁻ η, ∫⁻ z, f (η, z) ∂η.toMeasure ∂palmLaw)
    {Tb : Set (Trial Conf (Conf × ℂ))}
    (hT : ∀ u : Circle, ∀ t ∈ Tb, t.rotate u (rotConf u⁻¹) (rotMarked u⁻¹) ∈ Tb)
    {d₀ : ℝ} (h1 : ∀ t ∈ l2Part palmLaw νs Tb, ENNReal.ofReal d₀ ≤ action palmLaw νs 1 t) :
    ∀ e : ℂ, ‖e‖ = 1 → ∀ t ∈ l2Part palmLaw νs Tb, ENNReal.ofReal d₀ ≤ action palmLaw νs e t :=
  action_ge_of_rotationCovariant (gin_rotationCovariant_l2Part hνs hT) h1



theorem gin_action_trialOf_comp_rot {νs : Measure (Conf × ℂ)}
    (hνs : ∀ f : Conf × ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂νs = ∫⁻ η, ∫⁻ z, f (η, z) ∂η.toMeasure ∂palmLaw)
    (κ : Kinematics Conf (Conf × ℂ)) (hκ : κ.shift = shift) (u : Circle)
    (hmove : ∀ p h, rotConf u⁻¹ (κ.move p h) = κ.move (rotMarked u⁻¹ p) ((u : ℂ)⁻¹ * h))
    (g : Conf → ℝ) (e : ℂ) :
    action palmLaw νs (u * e) (κ.trialOf (g ∘ rotConf u⁻¹)) = action palmLaw νs e (κ.trialOf g) := by
  rw [kin_trialOf_comp_rot κ u (rotConf u⁻¹) (rotMarked u⁻¹)
    (fun a η => by rw [hκ]; exact rotConf_inv_shift u a η) hmove g]
  exact action_rotate (Circle.norm_coe u) (measurePreserving_rotConf_palmLaw _)
    (measurePreserving_rotMarked_of_marking _ hνs) e _



theorem gin_rotationCovariant_trials {νs : Measure (Conf × ℂ)}
    (hνs : ∀ f : Conf × ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂νs = ∫⁻ η, ∫⁻ z, f (η, z) ∂η.toMeasure ∂palmLaw)
    (κ : Kinematics Conf (Conf × ℂ)) (hκ : κ.shift = shift)
    (hmove : ∀ u : Circle, ∀ p h,
      rotConf u⁻¹ (κ.move p h) = κ.move (rotMarked u⁻¹ p) ((u : ℂ)⁻¹ * h))
    {C : Set (Conf → ℝ)} (hC : ∀ u : Circle, ∀ g ∈ C, g ∘ rotConf u⁻¹ ∈ C) :
    RotationCovariant palmLaw νs (κ.trials C) :=
  rotationCovariant_of_stable fun u hu =>
    ⟨rotConf (toCircle u hu)⁻¹, rotMarked (toCircle u hu)⁻¹,
      measurePreserving_rotConf_palmLaw _, measurePreserving_rotMarked_of_marking _ hνs,
      kin_trials_rotate_mem κ (toCircle u hu) _ _
        (fun a η => by rw [hκ]; exact rotConf_inv_shift _ a η) (hmove _) (hC _)⟩

end GinAssembly

end
end GinibrePalmRot
