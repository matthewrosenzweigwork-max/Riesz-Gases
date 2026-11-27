import Ginibre.Static.Closure























namespace Ginibre.Static

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

variable {Ω Ωs : Type*}

/-! ## 1. The guard -/

/-- **The guard.** `g` is real-differentiable along translations at `0` from every base point,
and along every single-particle move at `0` from every marked point. -/
def KinematicDifferentiable (κ : Kinematics Ω Ωs) (g : Ω → ℝ) : Prop :=
  (∀ η : Ω, DifferentiableAt ℝ (fun a : ℂ => g (κ.shift a η)) 0) ∧
  (∀ p : Ωs, DifferentiableAt ℝ (fun h : ℂ => g (κ.move p h)) 0)

/-- Stronger form: differentiability at every displacement, not only at `0`. -/
def KinematicDifferentiableEverywhere (κ : Kinematics Ω Ωs) (g : Ω → ℝ) : Prop :=
  (∀ η : Ω, Differentiable ℝ (fun a : ℂ => g (κ.shift a η))) ∧
  (∀ p : Ωs, Differentiable ℝ (fun h : ℂ => g (κ.move p h)))

lemma KinematicDifferentiableEverywhere.guard {κ : Kinematics Ω Ωs} {g : Ω → ℝ}
    (h : KinematicDifferentiableEverywhere κ g) : KinematicDifferentiable κ g :=
  ⟨fun η => h.1 η 0, fun p => h.2 p 0⟩

/-! ## 2. Certificates: the stored data are the true gradients -/

namespace Kinematics

variable (κ : Kinematics Ω Ωs)

/-- The fallback, made explicit: without differentiability, the translation datum is `0`. -/
lemma D_eq_zero_of_not_differentiableAt {g : Ω → ℝ} {η : Ω}
    (h : ¬ DifferentiableAt ℝ (fun a : ℂ => g (κ.shift a η)) 0) : κ.D g η = 0 :=
  gradient_eq_zero_of_not_differentiableAt h

/-- The fallback, made explicit: without differentiability, the particle datum is `0`. -/
lemma grad_eq_zero_of_not_differentiableAt {g : Ω → ℝ} {p : Ωs}
    (h : ¬ DifferentiableAt ℝ (fun h : ℂ => g (κ.move p h)) 0) : κ.grad g p = 0 :=
  gradient_eq_zero_of_not_differentiableAt h

variable {κ}

lemma hasGradientAt_D {g : Ω → ℝ} (hg : KinematicDifferentiable κ g) (η : Ω) :
    HasGradientAt (fun a : ℂ => g (κ.shift a η)) (κ.D g η) 0 :=
  (hg.1 η).hasGradientAt

lemma hasGradientAt_grad {g : Ω → ℝ} (hg : KinematicDifferentiable κ g) (p : Ωs) :
    HasGradientAt (fun h : ℂ => g (κ.move p h)) (κ.grad g p) 0 :=
  (hg.2 p).hasGradientAt

/-- `HasFDerivAt` form of the translation certificate. -/
lemma hasFDerivAt_D {g : Ω → ℝ} (hg : KinematicDifferentiable κ g) (η : Ω) :
    HasFDerivAt (fun a : ℂ => g (κ.shift a η)) (InnerProductSpace.toDual ℝ ℂ (κ.D g η)) 0 :=
  hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_D hg η)

/-- `HasFDerivAt` form of the particle certificate. -/
lemma hasFDerivAt_grad {g : Ω → ℝ} (hg : KinematicDifferentiable κ g) (p : Ωs) :
    HasFDerivAt (fun h : ℂ => g (κ.move p h)) (InnerProductSpace.toDual ℝ ℂ (κ.grad g p)) 0 :=
  hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_grad hg p)

/-- Uniqueness: any genuine gradient of the translation map equals the stored datum. -/
lemma D_eq_of_hasGradientAt {g : Ω → ℝ} {η : Ω} {G : ℂ}
    (h : HasGradientAt (fun a : ℂ => g (κ.shift a η)) G 0) : κ.D g η = G :=
  h.gradient

/-- Uniqueness: any genuine gradient of the move map equals the stored datum. -/
lemma grad_eq_of_hasGradientAt {g : Ω → ℝ} {p : Ωs} {H : ℂ}
    (h : HasGradientAt (fun h : ℂ => g (κ.move p h)) H 0) : κ.grad g p = H :=
  h.gradient

end Kinematics

/-- **The guarded class**: trials of the differentiable members of `C`. -/
def guardedTrials (κ : Kinematics Ω Ωs) (C : Set (Ω → ℝ)) : Set (Trial Ω Ωs) :=
  κ.trials {g | g ∈ C ∧ KinematicDifferentiable κ g}

lemma guardedTrials_subset (κ : Kinematics Ω Ωs) (C : Set (Ω → ℝ)) :
    guardedTrials κ C ⊆ κ.trials C :=
  Set.image_mono fun _ h => h.1

/-- Under the guard on all of `C`, the guarded class is the whole trial class. -/
lemma guardedTrials_eq_of_guard {κ : Kinematics Ω Ωs} {C : Set (Ω → ℝ)}
    (h : ∀ g ∈ C, KinematicDifferentiable κ g) : guardedTrials κ C = κ.trials C := by
  unfold guardedTrials
  congr 1
  ext g
  exact ⟨fun hg => hg.1, fun hg => ⟨hg, h g hg⟩⟩

/-- **No fallback on the guarded class.** Every guarded trial is `(g, Dg, ∇g)` for a guarded
`g ∈ C`, and its `D` and `grad` data are genuine gradients of the translation and move maps. -/
theorem guardedTrials_certified {κ : Kinematics Ω Ωs} {C : Set (Ω → ℝ)} {t : Trial Ω Ωs}
    (ht : t ∈ guardedTrials κ C) :
    ∃ g ∈ C, t = κ.trialOf g ∧
      (∀ η, HasGradientAt (fun a : ℂ => g (κ.shift a η)) (t.D η) 0) ∧
      (∀ p, HasGradientAt (fun h : ℂ => g (κ.move p h)) (t.grad p) 0) := by
  obtain ⟨g, ⟨hgC, hg⟩, rfl⟩ := ht
  exact ⟨g, hgC, rfl, Kinematics.hasGradientAt_D hg, Kinematics.hasGradientAt_grad hg⟩

/-! ## 3. Linearity and the closure results for the guarded class -/

lemma kinematicDifferentiable_zero (κ : Kinematics Ω Ωs) : KinematicDifferentiable κ 0 :=
  ⟨fun _ => differentiableAt_const _, fun _ => differentiableAt_const _⟩

lemma KinematicDifferentiable.add {κ : Kinematics Ω Ωs} {g h : Ω → ℝ}
    (hg : KinematicDifferentiable κ g) (hh : KinematicDifferentiable κ h) :
    KinematicDifferentiable κ (g + h) :=
  ⟨fun η => (hg.1 η).add (hh.1 η), fun p => (hg.2 p).add (hh.2 p)⟩

lemma KinematicDifferentiable.const_smul {κ : Kinematics Ω Ωs} {g : Ω → ℝ}
    (hg : KinematicDifferentiable κ g) (c : ℝ) : KinematicDifferentiable κ (c • g) :=
  ⟨fun η => (hg.1 η).const_smul c, fun p => (hg.2 p).const_smul c⟩

/-- **Linearity of the guarded class** of a linear core (no differentiability premise needed:
the guard supplies it). -/
theorem isLinearClass_guardedTrials (κ : Kinematics Ω Ωs) {C : Set (Ω → ℝ)}
    (h0 : (0 : Ω → ℝ) ∈ C) (hadd : ∀ g ∈ C, ∀ h ∈ C, g + h ∈ C)
    (hsmul : ∀ c : ℝ, ∀ g ∈ C, c • g ∈ C) : IsLinearClass (guardedTrials κ C) :=
  isLinearClass_trials κ ⟨h0, kinematicDifferentiable_zero κ⟩
    (fun g hg h hh => ⟨hadd g hg.1 h hh.1, hg.2.add hh.2⟩)
    (fun c g hg => ⟨hsmul c g hg.1, hg.2.const_smul c⟩)
    (fun _ hg η => hg.2.1 η) (fun _ hg p => hg.2.2 p)

section Measured

variable [MeasurableSpace Ω] [MeasurableSpace Ωs] {ν : Measure Ω} {νs : Measure Ωs}

theorem graphSpanClosed_guardedTrials (κ : Kinematics Ω Ωs) {C : Set (Ω → ℝ)}
    (h0 : (0 : Ω → ℝ) ∈ C) (hadd : ∀ g ∈ C, ∀ h ∈ C, g + h ∈ C)
    (hsmul : ∀ c : ℝ, ∀ g ∈ C, c • g ∈ C) : GraphSpanClosed ν νs (guardedTrials κ C) :=
  graphSpanClosed_of_isLinearClass (isLinearClass_guardedTrials κ h0 hadd hsmul)

/-- **B4a for the guarded class.** -/
theorem coeff_graphTrials_guarded_eq [IsFiniteMeasure ν] (κ : Kinematics Ω Ωs)
    {C : Set (Ω → ℝ)} (h0 : (0 : Ω → ℝ) ∈ C) (hadd : ∀ g ∈ C, ∀ h ∈ C, g + h ∈ C)
    (hsmul : ∀ c : ℝ, ∀ g ∈ C, c • g ∈ C) (a : ℂ) :
    coeff ν νs (graphTrials ν νs (guardedTrials κ C)) a =
      coeff ν νs (l2Part ν νs (guardedTrials κ C)) a :=
  coeff_graphTrials_eq (graphSpanClosed_guardedTrials κ h0 hadd hsmul) a

/-! ## 5. The guarded statement contract -/

/-- **StaticPositiveDiffusionGuarded** (statement contract; never asserted).  The guard on every
member of the core is a REQUIRED conjunct: the contract cannot hold for a core containing a
function on which the zero fallback is active.  The positivity conjunct is the L7 contract on the
relaxed graph of the core's trials. -/
def StaticPositiveDiffusionGuarded (ν : Measure Ω) (νs : Measure Ωs) (κ : Kinematics Ω Ωs)
    (C : Set (Ω → ℝ)) : Prop :=
  (∀ g ∈ C, KinematicDifferentiable κ g) ∧
    StaticPositiveDiffusion ν νs (graphTrials ν νs (κ.trials C))

lemma StaticPositiveDiffusionGuarded.guard {κ : Kinematics Ω Ωs} {C : Set (Ω → ℝ)}
    (h : StaticPositiveDiffusionGuarded ν νs κ C) : ∀ g ∈ C, KinematicDifferentiable κ g :=
  h.1

/-- The guarded contract is positivity on the relaxed graph of the *guarded* class. -/
lemma StaticPositiveDiffusionGuarded.onGuarded {κ : Kinematics Ω Ωs} {C : Set (Ω → ℝ)}
    (h : StaticPositiveDiffusionGuarded ν νs κ C) :
    StaticPositiveDiffusion ν νs (graphTrials ν νs (guardedTrials κ C)) := by
  rw [guardedTrials_eq_of_guard h.1]; exact h.2

/-- T2a for the guarded contract. -/
theorem not_Z1_of_staticPositiveDiffusionGuarded {κ : Kinematics Ω Ωs} {C : Set (Ω → ℝ)}
    (h : StaticPositiveDiffusionGuarded ν νs κ C) :
    ¬ Z1 ν νs (graphTrials ν νs (κ.trials C)) :=
  not_Z1_of_staticPositiveDiffusion h.2

/-- **Conditional route to the guarded contract** (truncation reduction of L11).  All of the
guard, linearity of the core, truncation data and the bounded lower bound are hypotheses;
nothing here proves any of them for Ginibre. -/
theorem staticPositiveDiffusionGuarded_of_bounded [IsFiniteMeasure ν] {κ : Kinematics Ω Ωs}
    {C : Set (Ω → ℝ)} {Tb : Set (Trial Ω Ωs)} (hguard : ∀ g ∈ C, KinematicDifferentiable κ g)
    (h0 : (0 : Ω → ℝ) ∈ C) (hadd : ∀ g ∈ C, ∀ h ∈ C, g + h ∈ C)
    (hsmul : ∀ c : ℝ, ∀ g ∈ C, c • g ∈ C) (tr : Truncation ν νs (κ.trials C) Tb)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hb : ∀ e : ℂ, ‖e‖ = 1 → ∀ t ∈ l2Part ν νs Tb, ENNReal.ofReal d₀ ≤ action ν νs e t) :
    StaticPositiveDiffusionGuarded ν νs κ C := by
  refine ⟨hguard, staticPositiveDiffusion_graph_of_bounded ?_ tr hd₀ hb⟩
  rw [← guardedTrials_eq_of_guard hguard]
  exact graphSpanClosed_guardedTrials κ h0 hadd hsmul

end Measured

/-! ## 4. R-L7's counterexample: the fallback makes the action zero

A coordinate model of R-L7's two-particle chart: `Ω = ℂ × ℂ` holds the displacements `(x, y)`
of the two particles from their disk centres; translation adds `a` to both; the marked points are
`(i, η)` with `i : Fin 2` the label of the moved particle.  `ν = δ_{(0,0)}` and
`νs = δ_{(0,(0,0))} + δ_{(1,(0,0))}` (mass one at each of the two marks).
`g_e(x, y) = ½⟪e, x + y⟫ + ‖x − y‖`: the common shift gives `D g_e = e`; each single-particle
move gives `h ↦ ½⟪e, h⟫ + ‖h‖`, not differentiable at `0`, so `∇ g_e = 0` by the fallback, and
`Q_e(g_e) = ‖e − e‖² + 0 = 0`. -/

namespace GuardCounterexample

/-- Two labelled particle displacements. -/
abbrev Ω2 : Type := ℂ × ℂ

/-- Marked points: (label of the moved particle, configuration). -/
abbrev Ωm : Type := Fin 2 × (ℂ × ℂ)

/-- Common translation and single-particle moves. -/
def κ : Kinematics Ω2 Ωm where
  shift a η := (η.1 + a, η.2 + a)
  move p h := if p.1 = 0 then (p.2.1 + h, p.2.2) else (p.2.1, p.2.2 + h)

/-- `ν = δ_{(0,0)}`. -/
def ν : Measure Ω2 := Measure.dirac (0, 0)

/-- `νs` = unit mass at each of the two marks. -/
def νs : Measure Ωm := Measure.dirac (0, (0, 0)) + Measure.dirac (1, (0, 0))

instance : IsProbabilityMeasure ν := by unfold ν; infer_instance

/-- `g_e(x, y) = ½⟪e, x + y⟫ + ‖x − y‖`. -/
def g (e : ℂ) : Ω2 → ℝ := fun η => (1 / 2) * inner ℝ e (η.1 + η.2) + ‖η.1 - η.2‖

lemma hasGradientAt_inner (e : ℂ) : HasGradientAt (fun a : ℂ => inner ℝ e a) e 0 := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (InnerProductSpace.toDual ℝ ℂ e).hasFDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall fun a => by simp [InnerProductSpace.toDual_apply_apply])

/-- The single-particle profile `h ↦ ½⟪e, h⟫ + ‖h‖` is not differentiable at `0`. -/
lemma not_differentiableAt_profile (e : ℂ) :
    ¬ DifferentiableAt ℝ (fun h : ℂ => (1 / 2) * inner ℝ e h + ‖h‖) 0 := by
  intro hd
  have hlin : DifferentiableAt ℝ (fun h : ℂ => (1 / 2) * inner ℝ e h) 0 :=
    (hasGradientAt_inner e).differentiableAt.const_mul _
  have hn : DifferentiableAt ℝ (fun h : ℂ => ‖h‖) 0 :=
    (hd.sub hlin).congr_of_eventuallyEq (Eventually.of_forall fun h => by simp only [Pi.sub_apply]; ring)
  exact not_differentiableAt_norm_zero ℂ hn

/-- The translation datum at the support point is the genuine gradient `e`. -/
lemma D_g (e : ℂ) : κ.D (g e) (0, 0) = e := by
  apply Kinematics.D_eq_of_hasGradientAt
  refine (hasGradientAt_inner e).congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
  simp only [g, κ, zero_add, sub_self, norm_zero, add_zero, inner_add_right]
  ring

/-- The move maps at the two marks are the non-differentiable profile. -/
lemma move_profile (e : ℂ) (i : Fin 2) :
    (fun h : ℂ => g e (κ.move (i, (0, 0)) h)) = fun h : ℂ => (1 / 2) * inner ℝ e h + ‖h‖ := by
  funext h
  fin_cases i <;> simp [g, κ]

/-- The fallback: the particle datum is `0` at both marks. -/
lemma grad_g (e : ℂ) (i : Fin 2) : κ.grad (g e) (i, (0, 0)) = 0 := by
  apply Kinematics.grad_eq_zero_of_not_differentiableAt
  rw [move_profile]
  exact not_differentiableAt_profile e

/-- **The hazard.** `Q_e(g_e) = 0`. -/
theorem action_g (e : ℂ) : action ν νs e (κ.trialOf (g e)) = 0 := by
  simp only [action, Kinematics.trialOf, ν, νs, lintegral_add_measure, lintegral_dirac]
  rw [D_g, grad_g, grad_g]
  simp

/-- `g_e` is non-constant for `e ≠ 0`. -/
theorem g_nonconstant {e : ℂ} (he : e ≠ 0) : g e (e, 0) ≠ g e (0, 0) := by
  have h1 : g e (e, 0) = (1 / 2) * ‖e‖ ^ 2 + ‖e‖ := by
    simp [g]
  have h2 : g e (0, 0) = 0 := by simp [g]
  rw [h1, h2]
  have := norm_pos_iff.2 he
  exact ne_of_gt (by nlinarith [sq_nonneg ‖e‖])

/-- `g_e` fails the guard. -/
theorem not_guard (e : ℂ) : ¬ KinematicDifferentiable κ (g e) := by
  intro h
  have := h.2 (0, (0, 0))
  rw [move_profile] at this
  exact not_differentiableAt_profile e this

/-- The unguarded core `{g_1, g_i, 0}`. -/
def C : Set (Ω2 → ℝ) := {g 1, g Complex.I, 0}

/-- **R-L7: the unguarded class satisfies `Z1` through the fallback alone.** -/
theorem Z1_unguarded : Z1 ν νs (κ.trials C) := by
  intro p δ hδ
  refine ⟨κ.trialOf (g (coordDir p)), ⟨g (coordDir p), ?_, rfl⟩, ?_⟩
  · fin_cases p <;> simp [C, coordDir]
  · rw [action_g]; exact ENNReal.ofReal_pos.2 hδ

/-- The guarded class of the same core keeps only the zero function. -/
lemma guardedTrials_C : guardedTrials κ C ⊆ {0} := by
  rintro _ ⟨f, ⟨hfC, hf⟩, rfl⟩
  rcases hfC with rfl | rfl | rfl
  · exact absurd hf (not_guard 1)
  · exact absurd hf (not_guard Complex.I)
  · exact κ.trialOf_zero

/-- **With the guard the hazard disappears:** the guarded class does not satisfy `Z1`. -/
theorem not_Z1_guarded : ¬ Z1 ν νs (guardedTrials κ C) := by
  intro h
  obtain ⟨t, ht, hlt⟩ := h 0 1 one_pos
  rw [guardedTrials_C ht, coordDir_zero, action_zero] at hlt
  simp at hlt

/-- The guarded contract fails for this core (its guard conjunct is false). -/
theorem not_staticPositiveDiffusionGuarded : ¬ StaticPositiveDiffusionGuarded ν νs κ C :=
  fun h => not_guard 1 (h.1 _ (by simp [C]))

end GuardCounterexample




example : ∃ (κ : Kinematics GuardCounterexample.Ω2 GuardCounterexample.Ωm)
    (ν : Measure GuardCounterexample.Ω2) (νs : Measure GuardCounterexample.Ωm)
    (C : Set (GuardCounterexample.Ω2 → ℝ)) (f : GuardCounterexample.Ω2 → ℝ),
    IsProbabilityMeasure ν ∧ νs ≠ 0 ∧ f ∈ C ∧ (∃ x y, f x ≠ f y) ∧
      action ν νs 1 (κ.trialOf f) = 0 ∧ ¬ KinematicDifferentiable κ f ∧
      Z1 ν νs (κ.trials C) ∧ ¬ Z1 ν νs (guardedTrials κ C) := by
  refine ⟨GuardCounterexample.κ, GuardCounterexample.ν, GuardCounterexample.νs,
    GuardCounterexample.C, GuardCounterexample.g 1, inferInstance, ?_, by simp [GuardCounterexample.C],
    ⟨_, _, GuardCounterexample.g_nonconstant one_ne_zero⟩, GuardCounterexample.action_g 1,
    GuardCounterexample.not_guard 1, GuardCounterexample.Z1_unguarded,
    GuardCounterexample.not_Z1_guarded⟩
  intro h
  have := congrArg (fun m : Measure GuardCounterexample.Ωm => m Set.univ) h
  simp [GuardCounterexample.νs] at this

end

end Ginibre.Static
