import Mathlib




















namespace Ginibre.Static

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {Ω Ωs : Type*}

/-! ## Trials -/

/-- A trial triple: a value `val` (playing `g`), a translation-derivative datum `D`
(playing `Dg`), and a particle-gradient datum `grad` on the marked space (playing `∇g`).
A *trial class* is a `Set (Trial Ω Ωs)`. -/
structure Trial (Ω Ωs : Type*) where
  /-- the value `g` (or `u` for a graph-closure triple) -/
  val : Ω → ℝ
  /-- the translation-derivative datum `Dg` (or `G`) -/
  D : Ω → ℂ
  /-- the particle-gradient datum `∇g` (or `H`) on the marked space -/
  grad : Ωs → ℂ

namespace Trial

instance : Zero (Trial Ω Ωs) := ⟨⟨0, 0, 0⟩⟩

@[simp] lemma zero_val : (0 : Trial Ω Ωs).val = 0 := rfl
@[simp] lemma zero_D : (0 : Trial Ω Ωs).D = 0 := rfl
@[simp] lemma zero_grad : (0 : Trial Ω Ωs).grad = 0 := rfl

end Trial











/-- Abstract translation and single-particle displacement maps. -/
structure Kinematics (Ω Ωs : Type*) where
  /-- translation `T_a` (adds `a`) -/
  shift : ℂ → Ω → Ω
  /-- displacement of the marked particle by `h` -/
  move : Ωs → ℂ → Ω

namespace Kinematics

variable (κ : Kinematics Ω Ωs)

/-- Translation derivative `Dg(η) = ∇_a g(T_a η)|_{a=0}`. -/
def D (g : Ω → ℝ) (η : Ω) : ℂ := gradient (fun a : ℂ => g (κ.shift a η)) 0

/-- Particle gradient `∇g(η,z) = ∇_h g(η − δ_z + δ_{z+h})|_{h=0}`. -/
def grad (g : Ω → ℝ) (p : Ωs) : ℂ := gradient (fun h : ℂ => g (κ.move p h)) 0

/-- The trial of a function: `(g, Dg, ∇g)`. -/
def trialOf (g : Ω → ℝ) : Trial Ω Ωs := ⟨g, κ.D g, κ.grad g⟩

/-- The trial class of a core `C` of functions. -/
def trials (C : Set (Ω → ℝ)) : Set (Trial Ω Ωs) := κ.trialOf '' C

@[simp] lemma D_zero : κ.D 0 = 0 := by
  funext η
  exact gradient_const (𝕜 := ℝ) (0 : ℂ) (0 : ℝ)

@[simp] lemma grad_zero : κ.grad 0 = 0 := by
  funext p
  exact gradient_const (𝕜 := ℝ) (0 : ℂ) (0 : ℝ)

@[simp] lemma trialOf_zero : κ.trialOf 0 = 0 := by
  simp [trialOf]; rfl

/-- **Zero admissibility for a core.** If the zero function is in the core, the zero trial is
in its trial class. -/
lemma zero_mem_trials {C : Set (Ω → ℝ)} (h0 : (0 : Ω → ℝ) ∈ C) : (0 : Trial Ω Ωs) ∈ κ.trials C :=
  ⟨0, h0, κ.trialOf_zero⟩

end Kinematics

section Measured

variable [MeasurableSpace Ω] [MeasurableSpace Ωs]

/-! ## The action `Q_a` and the coefficient `d(a) = inf Q_a` -/



def action (ν : Measure Ω) (νs : Measure Ωs) (a : ℂ) (t : Trial Ω Ωs) : ℝ≥0∞ :=
  (∫⁻ η, ‖a - t.D η‖ₑ ^ 2 ∂ν) + ∫⁻ p, ‖t.grad p‖ₑ ^ 2 ∂νs


def coeff (ν : Measure Ω) (νs : Measure Ωs) (K : Set (Trial Ω Ωs)) (a : ℂ) : ℝ≥0∞ :=
  ⨅ t ∈ K, action ν νs a t

/-- The real coefficient `(d a).toReal`.  It is only meaningful when `d a ≠ ⊤`; see
`ofReal_coeffReal` (Logic file), which needs the zero trial to be admissible. -/
def coeffReal (ν : Measure Ω) (νs : Measure Ωs) (K : Set (Trial Ω Ωs)) (a : ℂ) : ℝ :=
  (coeff ν νs K a).toReal

lemma coeff_le_action {ν : Measure Ω} {νs : Measure Ωs} {K : Set (Trial Ω Ωs)} {t : Trial Ω Ωs}
    (ht : t ∈ K) (a : ℂ) : coeff ν νs K a ≤ action ν νs a t :=
  iInf₂_le t ht

lemma le_coeff_iff {ν : Measure Ω} {νs : Measure Ωs} {K : Set (Trial Ω Ωs)} {a : ℂ}
    {c : ℝ≥0∞} : c ≤ coeff ν νs K a ↔ ∀ t ∈ K, c ≤ action ν νs a t := by
  unfold coeff
  simp only [le_iInf_iff]

lemma coeff_mono {ν : Measure Ω} {νs : Measure Ωs} {K K' : Set (Trial Ω Ωs)} (h : K ⊆ K')
    (a : ℂ) : coeff ν νs K' a ≤ coeff ν νs K a :=
  biInf_mono h

/-- The action congruence: only the a.e. classes of `D` and `grad` matter. -/
lemma action_congr_ae {ν : Measure Ω} {νs : Measure Ωs} {t t' : Trial Ω Ωs}
    (hD : t.D =ᵐ[ν] t'.D) (hg : t.grad =ᵐ[νs] t'.grad) (a : ℂ) :
    action ν νs a t = action ν νs a t' := by
  unfold action
  congr 1
  · exact lintegral_congr_ae (hD.mono fun η h => by simp [h])
  · exact lintegral_congr_ae (hg.mono fun p h => by simp [h])

/-- Value of the action at the zero trial: `Q_a(0) = ‖a‖² ν(univ)`. -/
lemma action_zero' (ν : Measure Ω) (νs : Measure Ωs) (a : ℂ) :
    action ν νs a 0 = ‖a‖ₑ ^ 2 * ν Set.univ := by
  simp [action]

/-- **Non-vacuity of the action.** For a probability measure `ν`, `Q_a(0) = ‖a‖²`. -/
lemma action_zero (ν : Measure Ω) [IsProbabilityMeasure ν] (νs : Measure Ωs) (a : ℂ) :
    action ν νs a 0 = ENNReal.ofReal (‖a‖ ^ 2) := by
  rw [action_zero', measure_univ, mul_one, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-! ## Finiteness -/

lemma lintegral_enorm_sq_lt_top {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ⊤ := by
  have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num) (by norm_num)
    hf.eLpNorm_lt_top
  simpa using this

/-- **Finiteness lemma.** If `D ∈ L²(ν)`, `grad ∈ L²(νs)` and `ν` is finite, then
`Q_a(t) < ⊤` for every direction `a`. -/
lemma action_lt_top {ν : Measure Ω} [IsFiniteMeasure ν] {νs : Measure Ωs} {t : Trial Ω Ωs}
    (hD : MemLp t.D 2 ν) (hg : MemLp t.grad 2 νs) (a : ℂ) : action ν νs a t < ⊤ := by
  have h1 : MemLp (fun η => a - t.D η) 2 ν := (memLp_const a).sub hD
  exact ENNReal.add_lt_top.2 ⟨lintegral_enorm_sq_lt_top h1, lintegral_enorm_sq_lt_top hg⟩

/-! ## Rotation of trials

`u` a unit complex number (a rotation of the plane), `ρ`, `ρs` measurable equivalences of
`Ω`, `Ωs` (for Ginibre: the induced rotation `R_u⁻¹` of configurations and of marked
configurations).  The rotated trial is `(g ∘ ρ, u · (Dg ∘ ρ), u · (∇g ∘ ρs))`. -/

/-- The rotated trial. -/
def Trial.rotate (u : ℂ) (ρ : Ω ≃ᵐ Ω) (ρs : Ωs ≃ᵐ Ωs) (t : Trial Ω Ωs) : Trial Ω Ωs :=
  ⟨fun η => t.val (ρ η), fun η => u * t.D (ρ η), fun p => u * t.grad (ρs p)⟩



lemma action_rotate {ν : Measure Ω} {νs : Measure Ωs} {u : ℂ} (hu : ‖u‖ = 1)
    {ρ : Ω ≃ᵐ Ω} {ρs : Ωs ≃ᵐ Ωs} (hρ : MeasurePreserving ρ ν ν)
    (hρs : MeasurePreserving ρs νs νs) (a : ℂ) (t : Trial Ω Ωs) :
    action ν νs (u * a) (t.rotate u ρ ρs) = action ν νs a t := by
  have hu' : ‖u‖ₑ = 1 := by rw [← ofReal_norm, hu, ENNReal.ofReal_one]
  unfold action Trial.rotate
  dsimp only
  have e1 : ∀ η, ‖u * a - u * t.D (ρ η)‖ₑ ^ 2 = ‖a - t.D (ρ η)‖ₑ ^ 2 := by
    intro η; rw [← mul_sub, enorm_mul, hu', one_mul]
  have e2 : ∀ p, ‖u * t.grad (ρs p)‖ₑ ^ 2 = ‖t.grad (ρs p)‖ₑ ^ 2 := by
    intro p; rw [enorm_mul, hu', one_mul]
  simp_rw [e1, e2]
  rw [hρ.lintegral_comp_emb ρ.measurableEmbedding (fun η => ‖a - t.D η‖ₑ ^ 2),
    hρs.lintegral_comp_emb ρs.measurableEmbedding (fun p => ‖t.grad p‖ₑ ^ 2)]





/-- The Hilbert triple space `H3`. -/
abbrev H3 (ν : Measure Ω) (νs : Measure Ωs) : Type _ :=
  Lp ℝ 2 ν × Lp ℂ 2 ν × Lp ℂ 2 νs

/-- A representative trial of an element of `H3` (through `Lp` coercions). -/
def H3.toTrial {ν : Measure Ω} {νs : Measure Ωs} (x : H3 ν νs) : Trial Ω Ωs :=
  ⟨x.1, x.2.1, x.2.2⟩

/-- The graph of a trial class in `H3`: classes `x` whose components are a.e. equal to
`(t.val, t.D, t.grad)` for some `t ∈ T`.  (No `MemLp` proof needs to be supplied: membership
of `x` in `H3` already carries it; trials of `T` that are not in `L²` contribute nothing.) -/
def trialGraph (ν : Measure Ω) (νs : Measure Ωs) (T : Set (Trial Ω Ωs)) : Set (H3 ν νs) :=
  {x | ∃ t ∈ T, (x.1 : Ω → ℝ) =ᵐ[ν] t.val ∧ (x.2.1 : Ω → ℂ) =ᵐ[ν] t.D ∧
    (x.2.2 : Ωs → ℂ) =ᵐ[νs] t.grad}

/-- The core triples `{(g, Dg, ∇g) : g ∈ C}` in `H3`, for the kinematic derivatives. -/
abbrev coreGraph (ν : Measure Ω) (νs : Measure Ωs) (κ : Kinematics Ω Ωs) (C : Set (Ω → ℝ)) :
    Set (H3 ν νs) :=
  trialGraph ν νs (κ.trials C)



def relaxedGraph (ν : Measure Ω) (νs : Measure Ωs) (S : Set (H3 ν νs)) : Submodule ℝ (H3 ν νs) :=
  (Submodule.span ℝ S).topologicalClosure

/-- The trial class of the relaxed graph of a trial class `T` (for the source core:
`T = κ.trials C`, or the core's own `(g, Dg, ∇g)` data). -/
def graphTrials (ν : Measure Ω) (νs : Measure Ωs) (T : Set (Trial Ω Ωs)) : Set (Trial Ω Ωs) :=
  H3.toTrial '' (relaxedGraph ν νs (trialGraph ν νs T) : Set (H3 ν νs))

/-- Every `H3` element has finite action (`ν` finite). -/
lemma action_toTrial_lt_top {ν : Measure Ω} [IsFiniteMeasure ν] {νs : Measure Ωs}
    (x : H3 ν νs) (a : ℂ) : action ν νs a x.toTrial < ⊤ :=
  action_lt_top (Lp.memLp x.2.1) (Lp.memLp x.2.2) a

/-- An `L²` trial of `T` has an `H3` partner in the relaxed graph with the same action. -/
lemma exists_mem_graphTrials {ν : Measure Ω} {νs : Measure Ωs} {T : Set (Trial Ω Ωs)}
    {t : Trial Ω Ωs} (ht : t ∈ T) (hv : MemLp t.val 2 ν) (hD : MemLp t.D 2 ν)
    (hg : MemLp t.grad 2 νs) :
    ∃ s ∈ graphTrials ν νs T, ∀ a : ℂ, action ν νs a s = action ν νs a t := by
  let x : H3 ν νs := (hv.toLp t.val, hD.toLp t.D, hg.toLp t.grad)
  have hx : x ∈ trialGraph ν νs T :=
    ⟨t, ht, MemLp.coeFn_toLp hv, MemLp.coeFn_toLp hD, MemLp.coeFn_toLp hg⟩
  refine ⟨x.toTrial, ⟨x, ?_, rfl⟩, fun a => action_congr_ae (MemLp.coeFn_toLp hD)
    (MemLp.coeFn_toLp hg) a⟩
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span hx)


lemma coeff_graphTrials_le {ν : Measure Ω} {νs : Measure Ωs} {T : Set (Trial Ω Ωs)}
    {t : Trial Ω Ωs} (ht : t ∈ T) (hv : MemLp t.val 2 ν) (hD : MemLp t.D 2 ν)
    (hg : MemLp t.grad 2 νs) (a : ℂ) :
    coeff ν νs (graphTrials ν νs T) a ≤ action ν νs a t := by
  obtain ⟨s, hs, hact⟩ := exists_mem_graphTrials ht hv hD hg
  exact (coeff_le_action hs a).trans (hact a).le

/-- The zero element of `H3` gives an admissible trial of the relaxed graph (automatic:
`Γ` is a submodule). -/
lemma toTrial_zero_mem_graphTrials (ν : Measure Ω) (νs : Measure Ωs) (T : Set (Trial Ω Ωs)) :
    (0 : H3 ν νs).toTrial ∈ graphTrials ν νs T :=
  ⟨0, (relaxedGraph ν νs (trialGraph ν νs T)).zero_mem, rfl⟩

/-- The representative of `0 : H3` has a.e.-zero data. -/
lemma toTrial_zero_ae (ν : Measure Ω) (νs : Measure Ωs) :
    (0 : H3 ν νs).toTrial.D =ᵐ[ν] 0 ∧ (0 : H3 ν νs).toTrial.grad =ᵐ[νs] 0 :=
  ⟨Lp.coeFn_zero ℂ 2 ν, Lp.coeFn_zero ℂ 2 νs⟩

end Measured

end

end Ginibre.Static
