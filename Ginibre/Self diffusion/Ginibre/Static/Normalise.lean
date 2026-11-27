import Ginibre.Static.Guard



















namespace Ginibre.Static

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

variable {Ω Ωs : Type*}

/-- Laboratory kinematics hypotheses (all explicit; nothing here is derived for Ginibre).
`shift a` is the action `T_a`; `shiftS a` the induced shift of marked points
`(η, z) ↦ (T_a η, z + a)`; `psum f ζ = Σ_{z ∈ ζ} f(ζ, z)` the sum over the particles of `ζ` of a
function of marked points.
* `shift_add`: `T_a T_b = T_{a+b}`;
* `move_equiv`: translation commutes with displacing one particle, `T_a (move p h) = move (shiftS a p) h`;
* `psum_equiv`: `Σ_{w∈ζ} f(shiftS a (ζ,w)) = Σ_{w'∈T_aζ} f(T_aζ,w')`. -/
structure LabHyp (κ : Kinematics Ω Ωs) (psum : (Ωs → ℝ≥0∞) → Ω → ℝ≥0∞) where
  shiftS : ℂ → Ωs → Ωs
  shift_add : ∀ a b (η : Ω), κ.shift a (κ.shift b η) = κ.shift (a + b) η
  move_equiv : ∀ a (p : Ωs) (h : ℂ), κ.shift a (κ.move p h) = κ.move (shiftS a p) h
  psum_equiv : ∀ a (f : Ωs → ℝ≥0∞) (ζ : Ω), psum (fun p => f (shiftS a p)) ζ = psum f (κ.shift a ζ)

/-- The corrected coordinate `F(x, ζ) = e·x + g(T_{-x} ζ)` (`ζ` = laboratory configuration of the
other particles, `x` = tag position). -/
def labF (κ : Kinematics Ω Ωs) (e : ℂ) (g : Ω → ℝ) (q : ℂ × Ω) : ℝ :=
  inner ℝ e q.1 + g (κ.shift (-q.1) q.2)

/-- Laboratory gradient energy: the tag derivative (tag moved by `h`, other particles fixed in
the laboratory) plus the sum over the other particles `w ∈ ζ` of the squared derivatives
`‖∇_h F(x, ζ with w ↦ w + h)‖²`. -/
def labGradEnergy (κ : Kinematics Ω Ωs) (psum : (Ωs → ℝ≥0∞) → Ω → ℝ≥0∞) (F : ℂ × Ω → ℝ)
    (x : ℂ) (ζ : Ω) : ℝ≥0∞ :=
  ‖gradient (fun h : ℂ => F (x + h, ζ)) 0‖ₑ ^ 2 +
    psum (fun p => ‖gradient (fun h : ℂ => F (x, κ.move p h)) 0‖ₑ ^ 2) ζ

section Pointwise

variable {κ : Kinematics Ω Ωs} {psum : (Ωs → ℝ≥0∞) → Ω → ℝ≥0∞}

/-- The tag part of the guard gives the genuine laboratory tag gradient `e - Dg(T_{-x}ζ)`. -/
theorem hasGradientAt_labTag (H : LabHyp κ psum) {g : Ω → ℝ} (hg : KinematicDifferentiable κ g)
    (e x : ℂ) (ζ : Ω) :
    HasGradientAt (fun h : ℂ => labF κ e g (x + h, ζ)) (e - κ.D g (κ.shift (-x) ζ)) 0 := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun h : ℂ => inner ℝ e (x + h)) (InnerProductSpace.toDual ℝ ℂ e) 0 := by
    have := (InnerProductSpace.toDual ℝ ℂ e).hasFDerivAt (x := (0 : ℂ))
    have h2 : HasFDerivAt (fun h : ℂ => inner ℝ e (x + h)) (InnerProductSpace.toDual ℝ ℂ e) 0 := by
      have e2 : (fun h : ℂ => inner ℝ e (x + h)) = fun h => inner ℝ e x + inner ℝ e h := by
        funext h; exact inner_add_right _ _ _
      rw [e2]
      exact (this.const_add _)
    exact h2
  have h3 : HasFDerivAt (fun h : ℂ => g (κ.shift (-h) (κ.shift (-x) ζ)))
      (InnerProductSpace.toDual ℝ ℂ (-κ.D g (κ.shift (-x) ζ))) 0 := by
    have hD := Kinematics.hasFDerivAt_D hg (κ.shift (-x) ζ)
    have hneg : HasFDerivAt (fun h : ℂ => -h) (-(ContinuousLinearMap.id ℝ ℂ)) (0 : ℂ) :=
      (hasFDerivAt_id (0 : ℂ)).neg
    have := HasFDerivAt.comp (0 : ℂ) (by simpa using hD) hneg
    refine HasFDerivAt.congr_fderiv this ?_
    ext v
    simp
  have h4 : (fun h : ℂ => labF κ e g (x + h, ζ)) =
      fun h => inner ℝ e (x + h) + g (κ.shift (-h) (κ.shift (-x) ζ)) := by
    funext h
    simp only [labF, H.shift_add]
    congr 3
    ring
  rw [h4]
  convert h1.add h3 using 1
  rw [← map_add, sub_eq_add_neg]

/-- The particle part: displacing the other particle `p`, with the laboratory frame fixed. -/
theorem hasGradientAt_labOther (H : LabHyp κ psum) {g : Ω → ℝ} (hg : KinematicDifferentiable κ g)
    (e x : ℂ) (p : Ωs) :
    HasGradientAt (fun h : ℂ => labF κ e g (x, κ.move p h)) (κ.grad g (H.shiftS (-x) p)) 0 := by
  have h1 := Kinematics.hasGradientAt_grad hg (H.shiftS (-x) p)
  have h2 : (fun h : ℂ => labF κ e g (x, κ.move p h)) =
      fun h => inner ℝ e x + g (κ.move (H.shiftS (-x) p) h) := by
    funext h
    simp only [labF, H.move_equiv]
  rw [h2]
  exact h1.const_add _

/-- **Pointwise identity** (B15, first half): for a guarded `g`, with `η = T_{-x} ζ`,
`G_F(x, ζ) = ‖e - Dg(η)‖² + Σ_{z∈η} ‖∇g(η,z)‖²`. -/
theorem labGradEnergy_eq (H : LabHyp κ psum) {g : Ω → ℝ} (hg : KinematicDifferentiable κ g)
    (e x : ℂ) (ζ : Ω) :
    labGradEnergy κ psum (labF κ e g) x ζ =
      ‖e - κ.D g (κ.shift (-x) ζ)‖ₑ ^ 2 +
        psum (fun p => ‖κ.grad g p‖ₑ ^ 2) (κ.shift (-x) ζ) := by
  unfold labGradEnergy
  rw [(hasGradientAt_labTag H hg e x ζ).gradient]
  congr 1
  have : (fun p => ‖gradient (fun h : ℂ => labF κ e g (x, κ.move p h)) 0‖ₑ ^ 2) =
      fun p => (fun q => ‖κ.grad g q‖ₑ ^ 2) (H.shiftS (-x) p) := by
    funext p
    simp only [(hasGradientAt_labOther H hg e x p).gradient]
  rw [this]
  exact H.psum_equiv (-x) (fun q => ‖κ.grad g q‖ₑ ^ 2) ζ

end Pointwise


section Integral

variable [MeasurableSpace Ω] [MeasurableSpace Ωs]

/-- The shift map `(x, ζ) ↦ (x, T_{-x} ζ)` from laboratory to relative coordinates. -/
def shiftMap (κ : Kinematics Ω Ωs) (q : ℂ × Ω) : ℂ × Ω := (q.1, κ.shift (-q.1) q.2)



def ProductFormula (κ : Kinematics Ω Ωs) (Γ : Measure (ℂ × Ω)) (ρ : ℝ≥0∞) (ν : Measure Ω) : Prop :=
  Measure.map (shiftMap κ) Γ = (ρ • (volume : Measure ℂ)).prod ν

/-- **Marking hypothesis** (`ν♯(dη, dz) = ν(dη) η(dz)`): `∫ f dν♯ = ∫ Σ_{z∈η} f(η,z) ν(dη)` for
measurable `f ≥ 0`. Explicit hypothesis. -/
def MarkingId (ν : Measure Ω) (νs : Measure Ωs) (psum : (Ωs → ℝ≥0∞) → Ω → ℝ≥0∞) : Prop :=
  ∀ f : Ωs → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂νs = ∫⁻ η, psum f η ∂ν

variable {κ : Kinematics Ω Ωs} {psum : (Ωs → ℝ≥0∞) → Ω → ℝ≥0∞}



theorem normalisation_identity {ν : Measure Ω} {νs : Measure Ωs} [SFinite ν]
    (H : LabHyp κ psum) {g : Ω → ℝ} (hg : KinematicDifferentiable κ g)
    {Γ : Measure (ℂ × Ω)} {ρ : ℝ≥0∞} (hmap : Measurable (shiftMap κ))
    (hprod : ProductFormula κ Γ ρ ν) (hmark : MarkingId ν νs psum)
    (hmD : Measurable (κ.D g)) (hmg : Measurable fun p => ‖κ.grad g p‖ₑ ^ 2)
    (hmP : Measurable (psum fun p => ‖κ.grad g p‖ₑ ^ 2)) (e a : ℂ) (r : ℝ) :
    ∫⁻ q in Metric.ball a r ×ˢ (Set.univ : Set Ω), labGradEnergy κ psum (labF κ e g) q.1 q.2 ∂Γ =
      ρ * volume (Metric.ball a r) * action ν νs e (κ.trialOf g) := by
  set S : Set (ℂ × Ω) := Metric.ball a r ×ˢ (Set.univ : Set Ω) with hS
  have hSm : MeasurableSet S := Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ
  set Ĝ : Ω → ℝ≥0∞ := fun η => ‖e - κ.D g η‖ₑ ^ 2 + psum (fun p => ‖κ.grad g p‖ₑ ^ 2) η with hĜ
  have hĜm : Measurable Ĝ :=
    ((measurable_const.sub hmD).enorm.pow_const 2).add hmP
  have hpt : ∀ q : ℂ × Ω, labGradEnergy κ psum (labF κ e g) q.1 q.2 = Ĝ (shiftMap κ q).2 := by
    intro q; exact labGradEnergy_eq H hg e q.1 q.2
  have hmem : ∀ q : ℂ × Ω, q ∈ S ↔ shiftMap κ q ∈ S := by
    intro q; simp [hS, shiftMap]
  have h1 : ∫⁻ q in S, labGradEnergy κ psum (labF κ e g) q.1 q.2 ∂Γ =
      ∫⁻ q, S.indicator (fun p : ℂ × Ω => Ĝ p.2) (shiftMap κ q) ∂Γ := by
    rw [← lintegral_indicator hSm]
    congr 1
    funext q
    by_cases hq : q ∈ S
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem ((hmem q).1 hq), hpt]
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (fun h => hq ((hmem q).2 h))]
  have hfm : Measurable (S.indicator fun p : ℂ × Ω => Ĝ p.2) :=
    (hĜm.comp measurable_snd).indicator hSm
  have h2 : ∫⁻ q, S.indicator (fun p : ℂ × Ω => Ĝ p.2) (shiftMap κ q) ∂Γ =
      ∫⁻ p, S.indicator (fun p : ℂ × Ω => Ĝ p.2) p ∂((ρ • (volume : Measure ℂ)).prod ν) := by
    rw [← hprod, lintegral_map hfm hmap]
  have h3 : ∫⁻ p, S.indicator (fun p : ℂ × Ω => Ĝ p.2) p ∂((ρ • (volume : Measure ℂ)).prod ν) =
      (∫⁻ η, Ĝ η ∂ν) * ((ρ • (volume : Measure ℂ)) (Metric.ball a r)) := by
    rw [lintegral_prod _ hfm.aemeasurable]
    have : ∀ x : ℂ, ∫⁻ η, S.indicator (fun p : ℂ × Ω => Ĝ p.2) (x, η) ∂ν =
        (Metric.ball a r).indicator (fun _ => ∫⁻ η, Ĝ η ∂ν) x := by
      intro x
      by_cases hx : x ∈ Metric.ball a r
      · have : ∀ η : Ω, S.indicator (fun p : ℂ × Ω => Ĝ p.2) (x, η) = Ĝ η := fun η =>
          Set.indicator_of_mem (show (x, η) ∈ S from ⟨hx, Set.mem_univ _⟩) _
        simp only [this, Set.indicator_of_mem hx]
      · have : ∀ η : Ω, S.indicator (fun p : ℂ × Ω => Ĝ p.2) (x, η) = 0 := fun η =>
          Set.indicator_of_notMem (fun h => hx h.1) _
        simp [this, Set.indicator_of_notMem hx]
    simp_rw [this]
    rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet]
  have h4 : ∫⁻ η, Ĝ η ∂ν = action ν νs e (κ.trialOf g) := by
    simp only [hĜ]
    have hm1 : Measurable (fun η => ‖e - κ.D g η‖ₑ ^ 2) :=
      (measurable_const.sub hmD).enorm.pow_const 2
    rw [lintegral_add_left hm1, ← hmark _ hmg]
    rfl
  rw [h1, h2, h3, h4, Measure.smul_apply, smul_eq_mul]
  ring

/-- **Normalisation with `ρ = 1/π` and radius `4L`**: `∫_{B(a,4L)} G_F dΓ = 16 L² · Q_e(g)`. -/
theorem normalisation_sixteen {ν : Measure Ω} {νs : Measure Ωs} [SFinite ν]
    (H : LabHyp κ psum) {g : Ω → ℝ} (hg : KinematicDifferentiable κ g)
    {Γ : Measure (ℂ × Ω)} (hmap : Measurable (shiftMap κ))
    (hprod : ProductFormula κ Γ (ENNReal.ofReal (1 / Real.pi)) ν) (hmark : MarkingId ν νs psum)
    (hmD : Measurable (κ.D g)) (hmg : Measurable fun p => ‖κ.grad g p‖ₑ ^ 2)
    (hmP : Measurable (psum fun p => ‖κ.grad g p‖ₑ ^ 2)) (e a : ℂ) (L : ℝ) (hL : 0 ≤ L) :
    ∫⁻ q in Metric.ball a (4 * L) ×ˢ (Set.univ : Set Ω),
        labGradEnergy κ psum (labF κ e g) q.1 q.2 ∂Γ =
      ENNReal.ofReal (16 * L ^ 2) * action ν νs e (κ.trialOf g) := by
  rw [normalisation_identity H hg hmap hprod hmark hmD hmg hmP e a (4 * L), Complex.volume_ball]
  have hc : ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal (4 * L) ^ 2 * (NNReal.pi : ℝ≥0∞)) =
      ENNReal.ofReal (16 * L ^ 2) := by
    have hpi : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [hpi, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  rw [hc]

end Integral

end

end Ginibre.Static
