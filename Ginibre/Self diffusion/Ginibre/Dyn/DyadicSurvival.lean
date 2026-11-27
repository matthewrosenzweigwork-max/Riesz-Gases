import Ginibre.Dyn.UnmarkedDiffusion
import Ginibre.Dirichlet.LocalHuntContinuity
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Deterministic-grid survival for the unmarked Ginibre diffusion. -/

noncomputable section

namespace Ginibre.Dyn.DyadicSurvival

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal RealInnerProductSpace
open Ginibre.Dirichlet
open Ginibre.Dirichlet.DiffusionUniqueness (Path ev pt past shift)
open Ginibre.ConfSpace (Conf)
open Ginibre.Dyn.UnmarkedCore (mu)
open Ginibre.Dyn.UnmarkedForm (FormSpace V)
open Ginibre.Dyn.GinForm (ginForm)
open Ginibre.Dyn.GinConfKernel (P P_markov P_normal P_mass)

section Power

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem symmetric_pow (A : H →L[ℝ] H)
    (hA : A.toLinearMap.IsSymmetric) (n : ℕ) (x y : H) :
    ⟪(A ^ n) x, y⟫ = ⟪x, (A ^ n) y⟫ := by
  change ∀ x y : H, ⟪A x, y⟫ = ⟪x, A y⟫ at hA
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, hA, ← mul_apply_eq_comp,
      ← pow_succ', pow_succ]

private theorem inner_pow_nonneg (A : H →L[ℝ] H) (hA : A.toLinearMap.IsSymmetric)
    (hpos : ∀ v : H, 0 ≤ ⟪v, A v⟫) (n : ℕ) (v : H) :
    0 ≤ ⟪v, (A ^ n) v⟫ := by
  change ∀ x y : H, ⟪A x, y⟫ = ⟪x, A y⟫ at hA
  induction n using Nat.twoStepInduction generalizing v with
  | zero => simp
  | one => simpa using hpos v
  | more n ih _ =>
    rw [pow_succ', pow_succ, mul_apply_eq_comp,
      mul_apply_eq_comp, ← hA]
    exact ih (A v)

/-- The loss under a positive symmetric operator power is bounded by the sum
of the one-step losses. -/
theorem power_loss_le (A : H →L[ℝ] H) (hA : A.toLinearMap.IsSymmetric)
    (hpos : ∀ v : H, 0 ≤ ⟪v, A v⟫) (v : H) (n : ℕ) :
    ⟪v, v - (A ^ n) v⟫ ≤ (n : ℝ) * ⟪v, v - A v⟫ := by
  have hs (x y : H) : ⟪A x, y⟫ = ⟪x, A y⟫ := hA x y
  let d (k : ℕ) := ⟪v, (A ^ k) v⟫ - ⟪v, (A ^ (k+1)) v⟫
  have hd : Antitone d := by
    apply antitone_nat_of_succ_le
    intro k
    have h := inner_pow_nonneg A hA hpos k (v - A v)
    have h₁ : ⟪A v, (A ^ k) v⟫ = ⟪v, (A ^ (k+1)) v⟫ := by
      rw [hs, pow_succ', mul_apply_eq_comp]
    have h₂ : ⟪A v, (A ^ k) (A v)⟫ = ⟪v, (A ^ (k+2)) v⟫ := by
      rw [hs, pow_succ', pow_succ, mul_apply_eq_comp,
        mul_apply_eq_comp]
    simp only [map_sub, inner_sub_left, inner_sub_right, h₁, h₂] at h
    rw [show ⟪v, (A ^ k) (A v)⟫ = ⟪v, (A ^ (k+1)) v⟫ by
      rw [pow_succ, mul_apply_eq_comp]] at h
    dsimp only [d]
    linarith
  have hzero : d 0 = ⟪v, v - A v⟫ := by simp [d, inner_sub_right]
  induction n with
  | zero => simp
  | succ n ih =>
    have hdn := hd (Nat.zero_le n)
    rw [hzero] at hdn
    simp only [inner_sub_right] at ih hdn ⊢
    rw [Nat.cast_succ]
    dsimp only [d] at hdn
    linarith

end Power

section Secant

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  (G : ClosedForm H D)

private theorem semigroup_inner_nonneg (t : ℝ≥0) (v : H) :
    0 ≤ ⟪v, G.semigroup t v⟫ := by
  rw [show t = t / 2 + t / 2 by ring, G.semigroup_add,
    mul_apply_eq_comp, ← G.semigroup_symm]
  exact real_inner_self_nonneg

private theorem semigroup_pow (t : ℝ≥0) (n : ℕ) :
    G.semigroup ((n : ℝ≥0) * t) = (G.semigroup t) ^ n := by
  induction n with
  | zero => simp [G.semigroup_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, G.semigroup_add, ih, pow_succ]

/-- Finite-time secant estimate from the infinitesimal form identity and exact subdivision. -/
theorem semigroup_loss_le (s : ℝ≥0) (u : D) :
    ⟪G.incl u, G.incl u - G.semigroup s (G.incl u)⟫ ≤ (s : ℝ) * G.energy u u := by
  by_cases hs : s = 0
  · simp [hs, G.semigroup_zero]
  let d (n : ℕ) : ℝ≥0 := s / (n+1)
  have hdpos (n : ℕ) : 0 < d n := by
    dsimp [d]
    positivity
  have ht : Tendsto (fun n : ℕ => (d n : ℝ)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => hdpos n⟩
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (s : ℝ)
    simpa only [mul_zero, d, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one, mul_one_div] using h
  have hsec := ((LocalHuntContinuity.bilinear_secant G u u).comp ht).const_mul (s : ℝ)
  apply ge_of_tendsto hsec
  refine Eventually.of_forall fun n => ?_
  have he : (n+1 : ℝ≥0) * d n = s := by
    dsimp [d]
    field_simp
  have hp := power_loss_le (G.semigroup (d n))
    (G.semigroup_symm (d n)) (semigroup_inner_nonneg G (d n)) (G.incl u) (n + 1)
  rw [← semigroup_pow, Nat.cast_add, Nat.cast_one, he] at hp
  have hreal : (s : ℝ) * (d n : ℝ)⁻¹ = (n : ℝ) + 1 := by
    have hh : ((n : ℝ) + 1) * (d n : ℝ) = (s : ℝ) := by exact_mod_cast he
    have hdne : (d n : ℝ) ≠ 0 := by exact_mod_cast (hdpos n).ne'
    rw [← hh, mul_assoc, mul_inv_cancel₀ hdne, mul_one]
  simpa only [Function.comp_apply, Real.toNNReal_coe, ← mul_assoc, hreal,
    Nat.cast_add, Nat.cast_one, real_inner_comm (G.incl u)] using hp

end Secant

/-- Avoidance at every grid point, including the two endpoints. -/
def gridAvoid (O : Set Conf) (h : ℝ≥0) (n : ℕ) : Set (Path Conf) :=
  {w | ∀ j : ℕ, j ≤ n → w ((j : ℝ≥0) * h) ∉ O}

theorem measurableSet_gridAvoid {O : Set Conf} (hO : MeasurableSet O) (h : ℝ≥0) (n : ℕ) :
    MeasurableSet (gridAvoid O h n) := by
  have he : gridAvoid O h n =
      ⋂ (j : ℕ) (_ : j ≤ n), {w : Path Conf | w ((j : ℝ≥0) * h) ∉ O} := by
    ext w
    simp [gridAvoid]
  rw [he]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (ContinuousMap.measurable_eval _ : Measurable fun w : Path Conf => w _ ) hO.compl

private theorem gridAvoid_zero (O : Set Conf) (h : ℝ≥0) :
    gridAvoid O h 0 = ev 0 ⁻¹' Oᶜ := by
  ext w
  simp [gridAvoid, ev]

private theorem gridAvoid_succ (O : Set Conf) (h : ℝ≥0) (n : ℕ) :
    gridAvoid O h (n+1) = ev 0 ⁻¹' Oᶜ ∩ shift h ⁻¹' gridAvoid O h n := by
  ext w
  constructor
  · intro hw
    refine ⟨by simpa [ev] using hw 0 (Nat.zero_le _), fun j hj => ?_⟩
    have hstep : h + (j : ℝ≥0) * h = ((j+1 : ℕ) : ℝ≥0) * h := by push_cast; ring
    change w (h + (j : ℝ≥0) * h) ∉ O
    rw [hstep]
    exact hw (j+1) (Nat.succ_le_succ hj)
  · rintro ⟨h0, hs⟩ j hj
    cases j with
    | zero => simpa [ev] using h0
    | succ j =>
      have hh := hs j (Nat.le_of_succ_le_succ hj)
      change w (h + (j : ℝ≥0) * h) ∉ O at hh
      have he : ((j.succ : ℕ) : ℝ≥0) * h = h + (j : ℝ≥0) * h := by push_cast; ring
      rwa [he]

/-- Avoidance over the whole closed time interval. -/
def avoid (O : Set Conf) (t : ℝ≥0) : Set (Path Conf) :=
  {w | ∀ s : ℝ≥0, s ≤ t → w s ∉ O}

/-- The nth dyadic refinement of the grid on the closed time interval. -/
def dyadicAvoid (O : Set Conf) (t : ℝ≥0) (n : ℕ) : Set (Path Conf) :=
  gridAvoid O (t / ((2 ^ n : ℕ) : ℝ≥0)) (2 ^ n)

theorem dyadicAvoid_antitone (O : Set Conf) (t : ℝ≥0) : Antitone (dyadicAvoid O t) := by
  apply antitone_nat_of_succ_le
  intro n w hw j hj
  have hb : 2 * j ≤ 2 ^ (n+1) := by rw [pow_succ']; omega
  have he : ((2*j : ℕ) : ℝ≥0) * (t / ((2 ^ (n+1) : ℕ) : ℝ≥0)) =
      (j : ℝ≥0) * (t / ((2 ^ n : ℕ) : ℝ≥0)) := by
    push_cast
    rw [pow_succ']
    field_simp
  rw [← he]
  exact hw _ hb


private theorem grid_end (t : ℝ≥0) {n : ℕ} (hn : 0 < n) :
    (n : ℝ≥0) * (t / (n : ℝ≥0)) = t := by
  rw [mul_comm, div_mul_cancel₀ _ (by positivity)]

/-- Continuity makes dyadic sampling detect every visit to an open set,
including a visit at the terminal time. -/
theorem iInter_dyadicAvoid {O : Set Conf} (hO : IsOpen O) (t : ℝ≥0) :
    (⋂ n, dyadicAvoid O t n) = avoid O t := by
  ext w
  constructor
  · intro hw s hs
    have hg := mem_iInter.mp hw
    rcases eq_or_lt_of_le hs with rfl | hst
    · have h := hg 0 1 (by norm_num)
      simpa [dyadicAvoid, gridAvoid] using h
    have ht : 0 < t := (zero_le : 0 ≤ s).trans_lt hst
    let u (n : ℕ) := AugmentedFiltration.upperDyadic n (s / t) * t
    have hu : Tendsto u atTop (𝓝 s) := by
      simpa [u, div_mul_cancel₀ _ ht.ne'] using
        (AugmentedFiltration.upperDyadic_tendsto (s / t)).mul_const t
    have hcut : ∀ᶠ n in atTop, u n < t := (tendsto_order.mp hu).2 t hst
    have havoids : ∀ᶠ n in atTop, w (u n) ∈ Oᶜ := by
      filter_upwards [hcut] with n hc
      let j := ⌊(2 : ℝ≥0)^n * (s / t)⌋₊ + 1
      have he : u n = (j : ℝ≥0) * (t / ((2 ^ n : ℕ) : ℝ≥0)) := by
        change ((j : ℝ≥0) / (2 : ℝ≥0)^n) * t = _
        push_cast
        ring
      have hcheck : j ≤ 2^n := by
        rw [he] at hc
        have hb := hc.trans_eq (grid_end t (n := 2^n) (by positivity)).symm
        exact Nat.cast_le.mp ((mul_lt_mul_iff_left₀ (by positivity :
          0 < t / ((2 ^ n : ℕ) : ℝ≥0))).mp hb).le
      rw [he]
      exact hg n j hcheck
    exact hO.isClosed_compl.mem_of_tendsto ((w.continuous.tendsto s).comp hu) havoids
  · intro hw
    apply mem_iInter.mpr
    intro n j hj
    apply hw
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity :
      0 ≤ t / ((2 ^ n : ℕ) : ℝ≥0))).trans_eq (grid_end t (by positivity))

private theorem eventually_dyadic_mem_iff {O : Set Conf} (hO : IsOpen O) (t : ℝ≥0)
    (w : Path Conf) : ∀ᶠ n in atTop, w ∈ dyadicAvoid O t n ↔ w ∈ avoid O t := by
  by_cases hw : w ∈ avoid O t
  · rw [← iInter_dyadicAvoid hO] at hw
    apply Eventually.of_forall
    intro n
    exact iff_of_true (mem_iInter.mp hw n) (iInter_dyadicAvoid hO t ▸ hw)
  · have hn : ∃ n, w ∉ dyadicAvoid O t n := by
      by_contra! hn
      apply hw
      rw [← iInter_dyadicAvoid hO]
      exact mem_iInter.mpr hn
    obtain ⟨n, hn⟩ := hn
    filter_upwards [eventually_ge_atTop n] with k hk
    exact iff_of_false (fun hm => hn (dyadicAvoid_antitone O t hk hm)) hw

theorem measurableSet_avoid {O : Set Conf} (hO : IsOpen O) (t : ℝ≥0) :
    MeasurableSet (avoid O t) := by
  rw [← iInter_dyadicAvoid hO]
  exact MeasurableSet.iInter fun n => measurableSet_gridAvoid hO.measurableSet _ _

section Mask

variable {X : Type*} [MeasurableSpace X] {m : Measure X}

private def maskLp (A : Set X) (hA : MeasurableSet A) (v : Lp ℝ 2 m) : Lp ℝ 2 m :=
  ((Lp.memLp v).indicator hA).toLp (A.indicator v)

private theorem maskLp_ae (A : Set X) (hA : MeasurableSet A) (v : Lp ℝ 2 m) :
    (maskLp A hA v : X → ℝ) =ᵐ[m] A.indicator v :=
  MemLp.coeFn_toLp _

/-- Multiplication by the indicator of a measurable set on real L². -/
def mask (A : Set X) (hA : MeasurableSet A) : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m :=
  LinearMap.mkContinuous
    { toFun := maskLp A hA
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [maskLp_ae A hA (u + v), maskLp_ae A hA u, maskLp_ae A hA v,
          Lp.coeFn_add u v, Lp.coeFn_add (maskLp A hA u) (maskLp A hA v)] with x h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₅]
        change A.indicator (⇑(u + v)) x = maskLp A hA u x + maskLp A hA v x
        rw [h₂, h₃]
        by_cases hx : x ∈ A
        · simpa only [indicator_of_mem hx, Pi.add_apply] using h₄
        · simp [hx]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [maskLp_ae A hA (c • u), maskLp_ae A hA u,
          Lp.coeFn_smul c u, Lp.coeFn_smul c (maskLp A hA u)] with x h₁ h₂ h₃ h₄
        by_cases hx : x ∈ A <;> simp [h₁, h₂, h₃, h₄, hx] }
    1 fun u => by
      rw [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [maskLp_ae A hA u] with x hx
      change ‖maskLp A hA u x‖ ≤ ‖u x‖
      rw [hx]
      by_cases h : x ∈ A <;> simp [h]

theorem mask_ae (A : Set X) (hA : MeasurableSet A) (v : Lp ℝ 2 m) :
    (mask A hA v : X → ℝ) =ᵐ[m] A.indicator v := maskLp_ae A hA v

private theorem mask_tendsto {A : ℕ → Set X} {S : Set X}
    (hA : ∀ n, MeasurableSet (A n)) (hS : MeasurableSet S) (f : Lp ℝ 2 m)
    (hlast : ∀ x, ∀ᶠ n in atTop, x ∈ A n ↔ x ∈ S) :
    Tendsto (fun n => mask (A n) (hA n) f) atTop (𝓝 (mask S hS f)) := by
  change Tendsto (fun n => maskLp (A n) (hA n) f) atTop (𝓝 (maskLp S hS f))
  unfold maskLp
  refine Ginibre.Static.tendsto_toLp_of_dominated (μ := m)
    (F := fun n => (A n).indicator (⇑f)) (f := S.indicator (⇑f)) (h := ⇑f)
    (fun n => (Lp.memLp f).indicator (hA n)) ((Lp.memLp f).indicator hS)
    (Lp.memLp f) ?_ ?_
  · intro n
    apply Eventually.of_forall
    intro x
    by_cases hs : x ∈ S <;> by_cases hn : x ∈ A n <;> simp [hs, hn]
  · apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [hlast x] with n hn
    by_cases hs : x ∈ S
    · rw [indicator_of_mem hs, indicator_of_mem (hn.mpr hs)]
    · rw [indicator_of_notMem hs, indicator_of_notMem (fun hm => hs (hn.mp hm))]

private theorem mask_bound (A : Set X) (hA : MeasurableSet A) (v : Lp ℝ 2 m) :
    ‖mask A hA v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [mask_ae A hA v] with x hx
  rw [hx]
  by_cases hm : x ∈ A <;> simp [hm]

private theorem mask_symm (A : Set X) (hA : MeasurableSet A) (u v : Lp ℝ 2 m) :
    ⟪mask A hA u, v⟫ = ⟪u, mask A hA v⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mask_ae A hA u, mask_ae A hA v] with x hu hv
  by_cases hx : x ∈ A <;> simp [hu, hv, hx]

private theorem mask_idem (A : Set X) (hA : MeasurableSet A) :
    (mask A hA : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m) * mask A hA = mask A hA := by
  ext1 u
  apply Lp.ext
  filter_upwards [mask_ae A hA (mask A hA u), mask_ae A hA u] with x hu hv
  change mask A hA (mask A hA u) x = _
  by_cases hx : x ∈ A <;> simp [hu, hv, hx]

end Mask

/-- The equilibrium mixture of the frozen dB3 path kernel. -/
abbrev equilibrium : Measure (Path Conf) := mu.bind P

private abbrev jointLaw : Measure (Conf × Path Conf) := mu ⊗ₘ P

private theorem measurable_ev (t : ℝ≥0) : Measurable (ev (X := Conf) t) :=
  ContinuousMap.measurable_eval t

/-- Detailed balance and unit row mass give stationarity of each evaluation. -/
theorem equilibrium_eval (t : ℝ≥0) : MeasurePreserving (ev (X := Conf) t) equilibrium mu := by
  have : IsMarkovKernel (pt P t) := Kernel.IsMarkovKernel.map P (measurable_ev t)
  have hs : pt P t ∘ₘ mu = mu := by
    simpa only [Measure.fst_map_swap, Measure.snd_compProd, Measure.fst_compProd] using
      congrArg Measure.fst (GinConfAssociation.P_swap_symmetric t)
  refine ⟨measurable_ev t, ?_⟩
  rw [← hs]
  ext B hB
  rw [Measure.map_apply (measurable_ev t) hB, Measure.bind_apply ((measurable_ev t) hB) P.aemeasurable,
    Measure.bind_apply hB (pt P t).aemeasurable]
  apply lintegral_congr
  intro x
  rw [pt, Kernel.map_apply _ (measurable_ev t), Measure.map_apply (measurable_ev t) hB]

private theorem joint_start : MeasurePreserving (Prod.fst : Conf × Path Conf → Conf) jointLaw mu :=
  ⟨measurable_fst, Measure.fst_compProd _ _⟩

private theorem joint_eval (t : ℝ≥0) :
    MeasurePreserving (fun z : Conf × Path Conf => ev t z.2) jointLaw mu :=
  (equilibrium_eval t).comp ⟨measurable_snd, Measure.snd_compProd _ _⟩

private abbrev JointV := Lp ℝ 2 jointLaw

private def pullStart : V →L[ℝ] JointV :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst joint_start).toContinuousLinearMap

private def pullEval (t : ℝ≥0) : V →L[ℝ] JointV :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun z : Conf × Path Conf => ev t z.2)
    (joint_eval t)).toContinuousLinearMap

private theorem pullStart_ae (u : V) :
    (pullStart u : Conf × Path Conf → ℝ) =ᵐ[jointLaw] (fun z => u z.1) :=
  Lp.coeFn_compMeasurePreserving u joint_start

private theorem pullEval_ae (t : ℝ≥0) (v : V) :
    (pullEval t v : Conf × Path Conf → ℝ) =ᵐ[jointLaw] (fun z => v (z.2 t)) :=
  Lp.coeFn_compMeasurePreserving v (joint_eval t)

/-- The bounded operator of a path event, with terminal evaluation at t. -/
def eventOp (A : Set (Path Conf)) (hA : MeasurableSet A) (t : ℝ≥0) : V →L[ℝ] V :=
  pullStart.adjoint.comp ((mask (Prod.snd ⁻¹' A) (measurable_snd hA)).comp (pullEval t))

theorem inner_eventOp (A : Set (Path Conf)) (hA : MeasurableSet A) (t : ℝ≥0) (u v : V) :
    ⟪u, eventOp A hA t v⟫ =
      ∫ z : Conf × Path Conf, u z.1 * A.indicator (fun w : Path Conf => v (w t)) z.2
        ∂jointLaw := by
  change ⟪u, pullStart.adjoint (mask (Prod.snd ⁻¹' A) (measurable_snd hA) (pullEval t v))⟫ = _
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pullStart_ae u, pullEval_ae t v,
    mask_ae (Prod.snd ⁻¹' A) (measurable_snd hA) (pullEval t v)] with z hu hv hm
  by_cases hz : z.2 ∈ A <;> simp [hu, hv, hm, hz, RCLike.inner_apply, mul_comm]


/-- The event operator agrees a.e. with the actual initial-state row integral. -/
theorem eventOp_row_test (A : Set (Path Conf)) (hA : MeasurableSet A) (t : ℝ≥0)
    {f : Conf → ℝ} (hLp : MemLp f 2 mu) :
    (eventOp A hA t (hLp.toLp f) : Conf → ℝ) =ᵐ[mu]
      fun x => ∫ w in A, f (w t) ∂P x := by
  let v := hLp.toLp f
  let F : Path Conf → ℝ := A.indicator (f ∘ ev t)
  have hFi : Integrable F equilibrium :=
    ((hLp.comp_measurePreserving (equilibrium_eval t)).integrable (by norm_num)).indicator hA
  have hJ : Integrable (fun z : Conf × Path Conf => F z.2) jointLaw :=
    (Measure.integrable_compProd_snd_iff hFi.1).mpr hFi
  have hRow : Integrable (fun x => ∫ w, F w ∂P x) mu := by
    have h := hFi
    change Integrable F (P ∘ₘ mu) at h
    rw [Measure.comp_eq_comp_const_apply] at h
    simpa using h.integral_comp
  have hrowEq : (fun x => ∫ w, F w ∂P x) =
      fun x => ∫ w in A, f (w t) ∂P x :=
    funext fun x => integral_indicator hA
  change (eventOp A hA t v : Conf → ℝ) =ᵐ[mu] _
  rw [← hrowEq]
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp (eventOp A hA t v)).integrable (by norm_num)) hRow
  intro B hB hBfin
  let u : V := indicatorConstLp 2 hB hBfin.ne (1 : ℝ)
  have hu : (u : Conf → ℝ) =ᵐ[mu] B.indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn
  calc
    _ = ⟪u, eventOp A hA t v⟫ := by
      rw [L2.inner_def, ← integral_indicator hB]
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      by_cases hm : x ∈ B <;> simp [hm, hx]
    _ = ∫ z in B ×ˢ (univ : Set (Path Conf)), F z.2 ∂jointLaw := by
      rw [inner_eventOp, ← integral_indicator (hB.prod MeasurableSet.univ)]
      apply integral_congr_ae
      filter_upwards [joint_start.quasiMeasurePreserving.ae hu,
        (joint_eval t).quasiMeasurePreserving.ae hLp.coeFn_toLp] with z hz hv
      change u z.1 = B.indicator (fun _ => (1 : ℝ)) z.1 at hz
      change v (z.2 t) = f (z.2 t) at hv
      by_cases hb : z.1 ∈ B <;> by_cases ha : z.2 ∈ A <;> simp [F, ev, hb, ha, hz, hv]
    _ = _ := by
      rw [Measure.setIntegral_compProd hB MeasurableSet.univ hJ.integrableOn]
      simp

theorem eventOp_row (A : Set (Path Conf)) (hA : MeasurableSet A) (t : ℝ≥0) (v : V) :
    (eventOp A hA t v : Conf → ℝ) =ᵐ[mu] fun x => ∫ w in A, v (w t) ∂P x := by
  simpa only [Lp.toLp_coeFn] using
    eventOp_row_test A hA t (Lp.memLp v)

private theorem pt_preserves_mu (t : ℝ≥0) : pt P t ∘ₘ mu = mu := by
  have : IsMarkovKernel (pt P t) := Kernel.IsMarkovKernel.map P (measurable_ev t)
  simpa only [Measure.fst_map_swap, Measure.snd_compProd, Measure.fst_compProd] using
    congrArg Measure.fst (GinConfAssociation.P_swap_symmetric t)

private theorem eventOp_univ (t : ℝ≥0) (ht : 0 < t) :
    eventOp univ MeasurableSet.univ t = ginForm.semigroup t := by
  ext1 v
  let b (n : ℕ) (x : Conf) := max (-(n : ℝ)) (min n (v x))
  have hb (n : ℕ) : Measurable (b n) :=
    measurable_const.max (measurable_const.min (Lp.stronglyMeasurable v).measurable)
  have hbd (n : ℕ) (x : Conf) : |b n x| ≤ n := by
    apply abs_le.mpr
    exact ⟨le_max_left .., max_le ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)) (min_le_left ..)⟩
  have hLp (n : ℕ) : MemLp (b n) 2 mu :=
    MemLp.of_bound (hb n).aestronglyMeasurable n
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hbd n x)
  have hconv : Tendsto (fun n => (hLp n).toLp (b n)) atTop (𝓝 v) := by
    have hl := Ginibre.Static.tendsto_toLp_of_dominated hLp (Lp.memLp v) (Lp.memLp v)
    rw [Lp.toLp_coeFn] at hl
    apply hl
    · intro n
      apply Eventually.of_forall
      intro x
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      dsimp only [b]
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_total (v x) (-(n : ℝ)) with hl|hl
      · rw [min_eq_right (by linarith), max_eq_left hl, abs_of_nonneg (by linarith),
          abs_of_nonpos (by linarith)]
        linarith
      · rcases le_total (v x) (n : ℝ) with hr|hr
        · simp [min_eq_right hr, max_eq_right hl]
        · rw [min_eq_left hr, max_eq_right (by linarith), abs_of_nonpos (by linarith),
            abs_of_nonneg (by linarith)]
          linarith
    · apply Eventually.of_forall
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ⌈|v x|⌉₊] with n hn
      have hge : |v x| ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hn)
      dsimp only [b]
      rw [min_eq_right ((le_abs_self _).trans hge),
        max_eq_right (by linarith [neg_abs_le (v x)])]
  have he (n : ℕ) :
      eventOp univ MeasurableSet.univ t ((hLp n).toLp (b n)) =
        ginForm.semigroup t ((hLp n).toLp (b n)) := by
    apply Lp.ext
    have hr := (GinConfAssociation.P_representsQC t ht (b n) (hb n) ⟨n,hbd n⟩ (hLp n)).2.2
    have hrow (x : Conf) : (∫ w, b n (w t) ∂P x) =
        ClosedForm.act (pt P t) (b n) x := by
      rw [ClosedForm.act, pt, Kernel.map_apply _ (measurable_ev t),
        integral_map (measurable_ev t).aemeasurable (hb n).aestronglyMeasurable]
      rfl
    filter_upwards [eventOp_row_test univ MeasurableSet.univ t (hLp n), hr] with x h₁ h₂
    simp only [h₁, h₂, Measure.restrict_univ, hrow]
  exact tendsto_nhds_unique ((eventOp univ MeasurableSet.univ t).continuous.continuousAt.tendsto.comp hconv)
    (((ginForm.semigroup t).continuous.continuousAt.tendsto.comp hconv).congr
      (fun n => (he n).symm))

private theorem semigroup_row (t : ℝ≥0) (ht : 0 < t) (v : V) :
    (ginForm.semigroup t v : Conf → ℝ) =ᵐ[mu] fun x => ∫ y, v y ∂pt P t x := by
  rw [← eventOp_univ t ht]
  filter_upwards [eventOp_row univ MeasurableSet.univ t v] with x hx
  rw [hx, Measure.restrict_univ, pt, Kernel.map_apply _ (measurable_ev t),
    integral_map (measurable_ev t).aemeasurable (Lp.stronglyMeasurable v).aestronglyMeasurable]
  rfl


private theorem measurable_shift (h : ℝ≥0) : Measurable (shift (X := Conf) h) :=
  (ContinuousMap.continuous_precomp
    (⟨fun s => h+s, continuous_const.add continuous_id⟩ : C(ℝ≥0,ℝ≥0))).measurable

private theorem shifted_law (h : ℝ≥0) (x : Conf) :
    (P x).map (shift h) = (P ∘ₖ pt P h) x := by
  ext B hB
  rw [Measure.map_apply (measurable_shift h) hB, Kernel.comp_apply' _ _ _ hB,
    pt, Kernel.map_apply _ (measurable_ev h),
    lintegral_map (P.measurable_coe hB) (measurable_ev h)]
  simpa only [univ_inter, Measure.restrict_univ] using
    (P_markov x h (@MeasurableSet.univ _ (past h)) hB)

private abbrev keep (O : Set Conf) (hO : MeasurableSet O) : V →L[ℝ] V := mask Oᶜ hO.compl

/-- One semigroup time step with survival required at each of its endpoints. -/
def gridStep (O : Set Conf) (hO : MeasurableSet O) (h : ℝ≥0) : V →L[ℝ] V :=
  keep O hO * ginForm.semigroup h * keep O hO

private theorem gridStep_symm (O : Set Conf) (hO : MeasurableSet O) (h : ℝ≥0) :
    (gridStep O hO h).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪keep O hO (ginForm.semigroup h (keep O hO u)), v⟫ =
    ⟪u, keep O hO (ginForm.semigroup h (keep O hO v))⟫
  rw [mask_symm, ginForm.semigroup_symm, mask_symm]

private theorem gridStep_nonneg (O : Set Conf) (hO : MeasurableSet O) (h : ℝ≥0) (v : V) :
    0 ≤ ⟪v, gridStep O hO h v⟫ := by
  change 0 ≤ ⟪v, keep O hO (ginForm.semigroup h (keep O hO v))⟫
  rw [← mask_symm]
  exact semigroup_inner_nonneg ginForm h _

/-- Compression by the indicator cannot increase the operator norm. -/
theorem gridStep_norm_le (O : Set Conf) (hO : MeasurableSet O) (h : ℝ≥0) :
    ‖gridStep O hO h‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  change ‖keep O hO (ginForm.semigroup h (keep O hO v))‖ ≤ ‖v‖
  exact (mask_bound _ _ _).trans ((ginForm.semigroup_bound _ _).trans (mask_bound _ _ _))

private theorem gridStep_right_keep (O : Set Conf) (hO : MeasurableSet O) (h : ℝ≥0) :
    gridStep O hO h * keep O hO = gridStep O hO h := by
  rw [gridStep, mul_assoc, mask_idem]

private theorem keep_left_pow (O : Set Conf) (hO : MeasurableSet O) (h : ℝ≥0) (n : ℕ) :
    keep O hO * (gridStep O hO h ^ n * keep O hO) = gridStep O hO h ^ n * keep O hO := by
  cases n with
  | zero => simp [mask_idem]
  | succ n =>
    rw [pow_succ', ← mul_assoc, ← mul_assoc]
    have he : keep O hO * gridStep O hO h = gridStep O hO h := by
      rw [gridStep, ← mul_assoc, ← mul_assoc, mask_idem]
    rw [he, mul_assoc]

private theorem eventOp_grid_zero {O : Set Conf} (hO : MeasurableSet O) (h : ℝ≥0) :
    eventOp (gridAvoid O h 0) (measurableSet_gridAvoid hO h 0) 0 = keep O hO := by
  ext1 v
  apply Lp.ext
  filter_upwards [eventOp_row (gridAvoid O h 0) (measurableSet_gridAvoid hO h 0) 0 v,
    mask_ae Oᶜ hO.compl v] with x hx hm
  rw [hx, hm, gridAvoid_zero, ← integral_indicator (measurable_ev 0 hO.compl)]
  have he : (ev 0 ⁻¹' Oᶜ).indicator (fun w : Path Conf => v (w 0)) =ᵐ[P x]
      fun _ => Oᶜ.indicator v x := by
    filter_upwards [P_normal x] with w hw
    change w 0 = x at hw
    by_cases hmem : x ∈ O <;> simp [ev, hw, hmem]
  rw [integral_congr_ae he, integral_const]
  simp [Measure.real]

private theorem eventOp_grid_succ {O : Set Conf} (hO : MeasurableSet O) (h : ℝ≥0)
    (hh : 0 < h) (n : ℕ) :
    eventOp (gridAvoid O h (n+1)) (measurableSet_gridAvoid hO h (n+1))
      (((n+1 : ℕ) : ℝ≥0)*h) =
      keep O hO * ginForm.semigroup h *
        eventOp (gridAvoid O h n) (measurableSet_gridAvoid hO h n) ((n : ℝ≥0)*h) := by
  ext1 v
  apply Lp.ext
  let A := gridAvoid O h n
  let hA := measurableSet_gridAvoid hO h n
  let t : ℝ≥0 := (n : ℝ≥0)*h
  let u := eventOp A hA t v
  let F : Path Conf → ℝ := A.indicator (fun w : Path Conf => v (w t))
  have hFM : Measurable F :=
    ((Lp.stronglyMeasurable v).measurable.comp (measurable_ev t)).indicator hA
  have hFi : Integrable F ((P ∘ₖ pt P h) ∘ₘ mu) := by
    rw [← Measure.comp_assoc, pt_preserves_mu]
    exact (((Lp.memLp v).comp_measurePreserving (equilibrium_eval t)).integrable
      (by norm_num)).indicator hA
  have hTail : ∀ᵐ x ∂mu, ∀ᵐ y ∂pt P h x, u y = ∫ w, F w ∂P y := by
    apply Measure.ae_ae_of_ae_comp
    rw [pt_preserves_mu]
    filter_upwards [eventOp_row A hA t v] with y hy
    rw [hy, integral_indicator hA]
  change ⇑(eventOp _ _ _ v) =ᵐ[mu] ⇑(keep O hO (ginForm.semigroup h u))
  filter_upwards [eventOp_row (gridAvoid O h (n+1)) (measurableSet_gridAvoid hO h (n+1))
    (((n+1 : ℕ) : ℝ≥0)*h) v, mask_ae Oᶜ hO.compl (ginForm.semigroup h u),
    semigroup_row h hh u, hTail, Measure.ae_integrable_of_integrable_comp hFi]
    with x hx hm hu hTailx hFix
  rw [hx, hm, ← integral_indicator (measurableSet_gridAvoid hO h (n+1))]
  have hEval : ((n+1 : ℕ) : ℝ≥0) * h = h + t := by
    dsimp [t]
    push_cast
    ring
  by_cases hxo : x ∈ O
  · rw [indicator_of_notMem (show x ∉ Oᶜ from by simpa using hxo)]
    apply integral_eq_zero_of_ae
    filter_upwards [P_normal x] with w hw
    change w 0 = x at hw
    simp [gridAvoid_succ, ev, hw, hxo]
  · rw [indicator_of_mem (show x ∈ Oᶜ from hxo), hu, integral_congr_ae hTailx]
    rw [← Kernel.integral_comp hFix, ← shifted_law,
      integral_map (measurable_shift h).aemeasurable hFM.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [P_normal x] with w hw
    change w 0 = x at hw
    rw [gridAvoid_succ]
    have hmem : w ∈ ev 0 ⁻¹' Oᶜ := by change w 0 ∉ O; rwa [hw]
    have heval : (shift h w) t = w (((n+1 : ℕ) : ℝ≥0)*h) := congrArg w hEval.symm
    change (ev 0 ⁻¹' Oᶜ ∩ shift h ⁻¹' A).indicator
      (fun w : Path Conf => v (w (((n+1 : ℕ) : ℝ≥0)*h))) w =
      A.indicator (fun w : Path Conf => v (w t)) (shift h w)
    by_cases hs : shift h w ∈ A
    · rw [indicator_of_mem (show w ∈ ev 0 ⁻¹' Oᶜ ∩ shift h ⁻¹' A from ⟨hmem,hs⟩), indicator_of_mem hs, heval]
    · rw [indicator_of_notMem (fun hz => hs hz.2), indicator_of_notMem hs]

private theorem eventOp_grid_pow_keep {O : Set Conf} (hO : MeasurableSet O) (h : ℝ≥0)
    (hh : 0 < h) (n : ℕ) :
    eventOp (gridAvoid O h n) (measurableSet_gridAvoid hO h n) ((n : ℝ≥0)*h) =
      gridStep O hO h ^ n * keep O hO := by
  induction n with
  | zero => simpa using eventOp_grid_zero hO h
  | succ n ih =>
    rw [eventOp_grid_succ hO h hh, ih, pow_succ', mul_assoc]
    nth_rw 1 [← keep_left_pow O hO h n]
    rw [← mul_assoc]
    rfl

/-- At every grid with a positive step and at least one interval, the path
survival operator is the exact power of the two-sided compression. -/
theorem eventOp_grid {O : Set Conf} (hO : MeasurableSet O) {h : ℝ≥0}
    (hh : 0 < h) {n : ℕ} (hn : 0 < n) :
    eventOp (gridAvoid O h n) (measurableSet_gridAvoid hO h n) ((n : ℝ≥0)*h) =
      gridStep O hO h ^ n := by
  rw [eventOp_grid_pow_keep hO h hh]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ, mul_assoc, gridStep_right_keep]

/-- A.e. identification with the killed path functional on the same kernel,
including tests that are only in L². -/
theorem grid_power_row {O : Set Conf} (hO : MeasurableSet O) {h : ℝ≥0}
    (hh : 0 < h) {n : ℕ} (hn : 0 < n) (v : V) :
    (⇑((gridStep O hO h ^ n) v) : Conf → ℝ) =ᵐ[mu]
      fun x => ∫ w in gridAvoid O h n, v (w ((n : ℝ≥0)*h)) ∂P x := by
  rw [← eventOp_grid hO hh hn]
  exact eventOp_row _ _ _ _


/-- The killed operator for visits to an open set on the closed time interval. -/
def killedOp (O : Set Conf) (hO : IsOpen O) (t : ℝ≥0) : V →L[ℝ] V :=
  eventOp (avoid O t) (measurableSet_avoid hO t) t

theorem killedOp_row {O : Set Conf} (hO : IsOpen O) (t : ℝ≥0) (v : V) :
    (killedOp O hO t v : Conf → ℝ) =ᵐ[mu] fun x => ∫ w in avoid O t, v (w t) ∂P x :=
  eventOp_row _ _ _ _

private theorem event_dyadic_tendsto {O : Set Conf} (hO : IsOpen O) (t : ℝ≥0) (v : V) :
    Tendsto (fun n => eventOp (dyadicAvoid O t n)
      (measurableSet_gridAvoid hO.measurableSet _ _) t v) atTop (𝓝 (killedOp O hO t v)) := by
  let U (n : ℕ) : Set (Conf × Path Conf) := Prod.snd ⁻¹' dyadicAvoid O t n
  let W : Set (Conf × Path Conf) := Prod.snd ⁻¹' avoid O t
  have hU (n : ℕ) : MeasurableSet (U n) :=
    measurable_snd (measurableSet_gridAvoid hO.measurableSet _ _)
  have hW : MeasurableSet W := measurable_snd (measurableSet_avoid hO t)
  change Tendsto (fun n => pullStart.adjoint (mask (U n) (hU n) (pullEval t v))) atTop
    (𝓝 (pullStart.adjoint (mask W hW (pullEval t v))))
  exact pullStart.adjoint.continuous.continuousAt.tendsto.comp
    (mask_tendsto hU hW (pullEval t v) (fun z => eventually_dyadic_mem_iff hO t z.2))

abbrev dyadicPower (O : Set Conf) (hO : IsOpen O) (t : ℝ≥0) (n : ℕ) : V →L[ℝ] V :=
  gridStep O hO.measurableSet (t / ((2 ^ n : ℕ) : ℝ≥0)) ^ (2 ^ n)

private theorem dyadicPower_eq {O : Set Conf} (hO : IsOpen O) {t : ℝ≥0} (ht : 0 < t) (n : ℕ) :
    dyadicPower O hO t n = eventOp (dyadicAvoid O t n)
      (measurableSet_gridAvoid hO.measurableSet _ _) t := by
  have he := (eventOp_grid hO.measurableSet (h := t / ((2 ^ n : ℕ) : ℝ≥0))
    (by positivity) (n := 2 ^ n) (by positivity)).symm
  rw [grid_end t (by positivity)] at he
  exact he

/-- The compressed semigroup powers converge strongly to the path-defined killed operator. -/
theorem dyadic_power_tendsto {O : Set Conf} (hO : IsOpen O) {t : ℝ≥0} (ht : 0 < t) (v : V) :
    Tendsto (fun n => dyadicPower O hO t n v) atTop (𝓝 (killedOp O hO t v)) := by
  simpa only [dyadicPower_eq hO ht] using event_dyadic_tendsto hO t v

private theorem setIntegral_dyadic_tendsto {O : Set Conf} (hO : IsOpen O) (t : ℝ≥0)
    {m : Measure (Path Conf)} {f : Path Conf → ℝ} (hf : Measurable f) (hi : Integrable f m) :
    Tendsto (fun n => ∫ w in dyadicAvoid O t n, f w ∂m) atTop
      (𝓝 (∫ w in avoid O t, f w ∂m)) := by
  have hA (n : ℕ) : MeasurableSet (dyadicAvoid O t n) :=
    measurableSet_gridAvoid hO.measurableSet _ _
  simp_rw [← integral_indicator (hA _)]
  rw [← integral_indicator (measurableSet_avoid hO t)]
  refine tendsto_integral_of_dominated_convergence (fun w => ‖f w‖)
    (fun n => (hf.indicator (hA n)).aestronglyMeasurable) hi.norm ?_ ?_
  · intro n
    apply Eventually.of_forall
    intro w
    by_cases hw : w ∈ dyadicAvoid O t n <;> simp [hw]
  · apply Eventually.of_forall
    intro w
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_dyadic_mem_iff hO t w] with n hn
    by_cases hw : w ∈ avoid O t
    · rw [indicator_of_mem hw, indicator_of_mem (hn.mpr hw)]
    · rw [indicator_of_notMem hw, indicator_of_notMem (fun hm => hw (hn.mp hm))]

private theorem antitone_setIntegral_dyadic {O : Set Conf} (t : ℝ≥0)
    {m : Measure (Path Conf)} {f : Path Conf → ℝ} (hi : Integrable f m)
    (hp : ∀ᵐ w ∂m, 0 ≤ f w) :
    Antitone (fun n => ∫ w in dyadicAvoid O t n, f w ∂m) := by
  intro n k hnk
  apply setIntegral_mono_set hi.integrableOn
    (hp.filter_mono (ae_mono Measure.restrict_le_self))
  exact Eventually.of_forall (dyadicAvoid_antitone O t hnk)

private theorem ae_dyadic_grid_rows {O : Set Conf} (hO : IsOpen O) {t : ℝ≥0} (ht : 0 < t)
    (v : V) : ∀ᵐ x ∂mu, ∀ n,
      dyadicPower O hO t n v x = ∫ w in dyadicAvoid O t n, v (w t) ∂P x := by
  apply ae_all_iff.mpr
  intro n
  rw [dyadicPower_eq hO ht]
  exact eventOp_row _ _ _ _

private theorem row_limit_aux {O : Set Conf} (hO : IsOpen O) (t : ℝ≥0)
    {f : Path Conf → ℝ} (hf : Measurable f) (hi : Integrable f equilibrium)
    (hp : ∀ᵐ w ∂equilibrium, 0 ≤ f w)
    {rows : Conf → ℕ → ℝ} {row : Conf → ℝ}
    (hgrid : ∀ᵐ x ∂mu, ∀ n, rows x n = ∫ w in dyadicAvoid O t n, f w ∂P x)
    (hkill : ∀ᵐ x ∂mu, row x = ∫ w in avoid O t, f w ∂P x) :
    ∀ᵐ x ∂mu, Antitone (rows x) ∧ Tendsto (rows x) atTop (𝓝 (row x)) := by
  have hI : ∀ᵐ x ∂mu, Integrable f (P x) := Measure.ae_integrable_of_integrable_comp hi
  have hP : ∀ᵐ x ∂mu, ∀ᵐ w ∂P x, 0 ≤ f w := Measure.ae_ae_of_ae_comp hp
  filter_upwards [hI, hP, hgrid, hkill] with x hxInt hxPos hxGrid hxKill
  constructor
  · have ha := antitone_setIntegral_dyadic (O := O) t hxInt hxPos
    intro n k hnk
    rw [hxGrid n, hxGrid k]
    exact ha hnk
  · rw [hxKill]
    exact (setIntegral_dyadic_tendsto hO t hf hxInt).congr (fun n => (hxGrid n).symm)

/-- For a nonnegative test, the grid-survival rows decrease to the killed
row at almost every starting configuration. -/
theorem ae_dyadic_row_limit {O : Set Conf} (hO : IsOpen O) {t : ℝ≥0} (ht : 0 < t) (v : V)
    (hpos : ∀ᵐ x ∂mu, 0 ≤ v x) :
    ∀ᵐ x ∂mu, Antitone (fun n => dyadicPower O hO t n v x) ∧
      Tendsto (fun n => dyadicPower O hO t n v x) atTop (𝓝 (killedOp O hO t v x)) := by
  let f : Path Conf → ℝ := ⇑v ∘ ev t
  let rows : Conf → ℕ → ℝ := fun x n => dyadicPower O hO t n v x
  let row : Conf → ℝ := ⇑(killedOp O hO t v)
  have hm : Measurable f := (Lp.stronglyMeasurable v).measurable.comp (measurable_ev t)
  have hLp : MemLp f 2 equilibrium := (Lp.memLp v).comp_measurePreserving (equilibrium_eval t)
  have hi : Integrable f equilibrium := hLp.integrable (by norm_num)
  have hp : ∀ᵐ w ∂equilibrium, 0 ≤ f w :=
    (equilibrium_eval t).quasiMeasurePreserving.ae (p := fun x : Conf => 0 ≤ v x) hpos
  have hg : ∀ᵐ x ∂mu, ∀ n, rows x n = ∫ w in dyadicAvoid O t n, f w ∂P x :=
    ae_dyadic_grid_rows hO ht v
  have hk : ∀ᵐ x ∂mu, row x = ∫ w in avoid O t, f w ∂P x := killedOp_row hO t v
  exact row_limit_aux hO t (f := f) hm hi hp (rows := rows) (row := row) hg hk

/-- Symmetry passes from the compressed powers to the killed limit. -/
theorem killedOp_symm {O : Set Conf} (hO : IsOpen O) {t : ℝ≥0} (ht : 0 < t) :
    (killedOp O hO t).toLinearMap.IsSymmetric := by
  intro u v
  have hu : Tendsto (fun n => ⟪dyadicPower O hO t n u, v⟫) atTop
      (𝓝 ⟪killedOp O hO t u, v⟫) :=
    (dyadic_power_tendsto hO ht u).inner tendsto_const_nhds
  have hv : Tendsto (fun n => ⟪u, dyadicPower O hO t n v⟫) atTop
      (𝓝 ⟪u, killedOp O hO t v⟫) :=
    tendsto_const_nhds.inner (dyadic_power_tendsto hO ht v)
  exact tendsto_nhds_unique hu (hv.congr fun n =>
    (symmetric_pow _ (gridStep_symm O hO.measurableSet _) (2 ^ n) u v).symm)

private theorem keep_eq_of_zero {O : Set Conf} (hO : MeasurableSet O) {u : V}
    (hu : ∀ᵐ x ∂mu, x ∈ O → u x = 0) : keep O hO u = u := by
  apply Lp.ext
  filter_upwards [mask_ae Oᶜ hO.compl u, hu] with x hm hx
  by_cases ho : x ∈ O <;> simp [hm, ho, hx]

private theorem dyadic_loss_le {O : Set Conf} (hO : IsOpen O) (t : ℝ≥0) (u : FormSpace)
    (hu : ∀ᵐ x ∂mu, x ∈ O → ginForm.incl u x = 0) (n : ℕ) :
    ⟪ginForm.incl u, ginForm.incl u - dyadicPower O hO t n (ginForm.incl u)⟫ ≤
      (t : ℝ) * ginForm.energy u u := by
  let h : ℝ≥0 := t / ((2 ^ n : ℕ) : ℝ≥0)
  let v := ginForm.incl u
  have hv : keep O hO.measurableSet v = v := keep_eq_of_zero hO.measurableSet hu
  have he : ⟪v, v - gridStep O hO.measurableSet h v⟫ =
      ⟪v, v - ginForm.semigroup h v⟫ := by
    simp only [gridStep, mul_apply_eq_comp, inner_sub_right, ← mask_symm, hv]
  calc
    _ ≤ ((2 ^ n : ℕ) : ℝ) * ⟪v, v - gridStep O hO.measurableSet h v⟫ :=
      power_loss_le _ (gridStep_symm O hO.measurableSet h)
        (gridStep_nonneg O hO.measurableSet h) v _
    _ = ((2 ^ n : ℕ) : ℝ) * ⟪v, v - ginForm.semigroup h v⟫ := by rw [he]
    _ ≤ ((2 ^ n : ℕ) : ℝ) * ((h : ℝ) * ginForm.energy u u) :=
      mul_le_mul_of_nonneg_left (semigroup_loss_le ginForm h u) (by positivity)
    _ = _ := by rw [← mul_assoc, ← NNReal.coe_natCast, ← NNReal.coe_mul, grid_end t (by positivity)]

/-- Finite-time upper bound for the killed quadratic loss on the form domain. -/
theorem killed_loss_le {O : Set Conf} (hO : IsOpen O) {t : ℝ≥0} (ht : 0 < t)
    (u : FormSpace) (hu : ∀ᵐ x ∂mu, x ∈ O → ginForm.incl u x = 0) :
    ⟪ginForm.incl u, ginForm.incl u - killedOp O hO t (ginForm.incl u)⟫ ≤
      (t : ℝ) * ginForm.energy u u := by
  have hl := dyadic_power_tendsto hO ht (ginForm.incl u)
  exact le_of_tendsto' (tendsto_const_nhds.inner (tendsto_const_nhds.sub hl))
    (fun n => dyadic_loss_le hO t u hu n)

private theorem inner_killed_le {O : Set Conf} (hO : IsOpen O) {t : ℝ≥0} (ht : 0 < t)
    (u v : V) (hu : ∀ᵐ x ∂mu, 0 ≤ u x) (hv : ∀ᵐ x ∂mu, 0 ≤ v x) :
    ⟪u, killedOp O hO t v⟫ ≤ ⟪u, ginForm.semigroup t v⟫ := by
  have hu' := (Lp.memLp u).comp_measurePreserving joint_start
  have hv' := (Lp.memLp v).comp_measurePreserving (joint_eval t)
  rw [← eventOp_univ t ht, killedOp, inner_eventOp, inner_eventOp]
  simp only [indicator_univ]
  apply integral_mono_ae (hu'.integrable_mul (hv'.indicator (measurable_snd (measurableSet_avoid hO t))))
    (hu'.integrable_mul hv')
  filter_upwards [joint_start.quasiMeasurePreserving.ae hu,
    (joint_eval t).quasiMeasurePreserving.ae hv] with z hzu hzv
  change 0 ≤ u z.1 at hzu
  change 0 ≤ v (z.2 t) at hzv
  by_cases hz : z.2 ∈ avoid O t
  · simp [hz]
  · simpa [hz, ev] using mul_nonneg hzu hzv

/-- The small-time killed quadratic loss is the original energy on nonnegative
form vectors vanishing a.e. on the open killing set. -/
theorem killed_quadratic_secant {O : Set Conf} (hO : IsOpen O) (u : FormSpace)
    (hpos : ∀ᵐ x ∂mu, 0 ≤ ginForm.incl u x)
    (hzero : ∀ᵐ x ∂mu, x ∈ O → ginForm.incl u x = 0) :
    Tendsto (fun t : ℝ => t⁻¹ *
      ⟪ginForm.incl u, ginForm.incl u - killedOp O hO t.toNNReal (ginForm.incl u)⟫)
      (𝓝[>] 0) (𝓝 (ginForm.energy u u)) := by
  let v := ginForm.incl u
  have hlo : Tendsto (fun t : ℝ => t⁻¹ * ⟪v, v - ginForm.semigroup t.toNNReal v⟫)
      (𝓝[>] 0) (𝓝 (ginForm.energy u u)) := by
    apply (LocalHuntContinuity.bilinear_secant ginForm u u).congr
    intro t
    change t⁻¹ * ⟪v - ginForm.semigroup t.toNNReal v, v⟫ = _
    rw [real_inner_comm]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ht.le)
    simp only [inner_sub_right]
    exact sub_le_sub_left (inner_killed_le hO ht' v v hpos hpos) _
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    have hb := mul_le_mul_of_nonneg_left (killed_loss_le hO ht' u hzero) (inv_nonneg.mpr ht.le)
    have hp : 0 < t := ht
    simpa only [Real.coe_toNNReal t hp.le, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul] using hb


/-- Polarization on pairs of nonnegative form vectors with zero value on O. -/
theorem killed_bilinear_secant {O : Set Conf} (hO : IsOpen O) (u v : FormSpace)
    (hu : ∀ᵐ x ∂mu, 0 ≤ ginForm.incl u x)
    (hv : ∀ᵐ x ∂mu, 0 ≤ ginForm.incl v x)
    (huz : ∀ᵐ x ∂mu, x ∈ O → ginForm.incl u x = 0)
    (hvz : ∀ᵐ x ∂mu, x ∈ O → ginForm.incl v x = 0) :
    Tendsto (fun t : ℝ => t⁻¹ *
      ⟪ginForm.incl u, ginForm.incl v - killedOp O hO t.toNNReal (ginForm.incl v)⟫)
      (𝓝[>] 0) (𝓝 (ginForm.energy u v)) := by
  have hadd : ⇑(ginForm.incl (u + v)) =ᵐ[mu]
      fun x => ginForm.incl u x + ginForm.incl v x := by
    rw [map_add]
    exact Lp.coeFn_add _ _
  have hpos : ∀ᵐ x ∂mu, 0 ≤ ginForm.incl (u+v) x := by
    filter_upwards [hadd,hu,hv] with x hx h₁ h₂ using hx ▸ add_nonneg h₁ h₂
  have hzero : ∀ᵐ x ∂mu, x ∈ O → ginForm.incl (u+v) x = 0 := by
    filter_upwards [hadd,huz,hvz] with x hx h₁ h₂
    intro ho
    rw [hx, h₁ ho, h₂ ho, add_zero]
  have hsum := killed_quadratic_secant hO (u+v) hpos hzero
  have h1 := killed_quadratic_secant hO u hu huz
  have h2 := killed_quadratic_secant hO v hv hvz
  have hE : (1/2 : ℝ) *
      (ginForm.energy (u+v) (u+v) - ginForm.energy u u - ginForm.energy v v) =
        ginForm.energy u v := by
    simp only [map_add, LinearMap.add_apply, ginForm.energy_symm v u]
    ring
  have hlim := ((hsum.sub h1).sub h2).const_mul (1/2 : ℝ)
  rw [hE] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hs : ⟪ginForm.incl v, killedOp O hO t.toNNReal (ginForm.incl u)⟫ =
      ⟪ginForm.incl u, killedOp O hO t.toNNReal (ginForm.incl v)⟫ :=
    ((killedOp_symm hO ht') (ginForm.incl v) (ginForm.incl u)).symm.trans
      (real_inner_comm _ _)
  simp only [map_add, inner_add_left, inner_add_right,
    inner_sub_right, hs, real_inner_comm (ginForm.incl v) (ginForm.incl u)]
  ring

/-- Equilibrium mass of paths visiting O, weighted by the initial value. -/
def weightedVisit (O : Set Conf) (t : ℝ≥0) (v : V) : ℝ :=
  ∫ w in (avoid O t)ᶜ, v (w 0) ∂equilibrium

private theorem joint_normal : ∀ᵐ z ∂jointLaw, z.2 0 = z.1 := by
  have hm : MeasurableSet {z : Conf × Path Conf | z.2 0 = z.1} :=
    measurableSet_eq_fun ((measurable_ev 0).comp measurable_snd) measurable_fst
  exact (Measure.ae_compProd_iff hm).mpr (Eventually.of_forall P_normal)

theorem weightedVisit_pair {O : Set Conf} (hO : IsOpen O) (t : ℝ≥0) (v : V) :
    weightedVisit O t v =
      ∫ z : Conf × Path Conf, (Prod.snd ⁻¹' (avoid O t)ᶜ).indicator (fun z => v z.1) z
        ∂(mu ⊗ₘ P) := by
  let A := (avoid O t)ᶜ
  have hA : MeasurableSet A := (measurableSet_avoid hO t).compl
  unfold weightedVisit
  rw [← integral_indicator hA]
  change (∫ w, A.indicator (fun w => v (w 0)) w ∂(P ∘ₘ mu)) = _
  have hF : Measurable (fun w : Path Conf => v (w 0)) :=
    (Lp.stronglyMeasurable v).measurable.comp (measurable_ev 0)
  rw [← Measure.snd_compProd, Measure.snd,
    integral_map measurable_snd.aemeasurable (hF.indicator hA).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [joint_normal] with z hz
  change A.indicator (fun w : Path Conf => v (w 0)) z.2 =
    (Prod.snd ⁻¹' A).indicator (fun z : Conf × Path Conf => v z.1) z
  by_cases hm : z.2 ∈ A
  · rw [indicator_of_mem hm, indicator_of_mem (show z ∈ Prod.snd ⁻¹' A from hm), hz]
  · rw [indicator_of_notMem hm, indicator_of_notMem (show z ∉ Prod.snd ⁻¹' A from hm)]

private theorem weightedVisit_upper {O : Set Conf} (hO : IsOpen O) (t : ℝ≥0) (f k : V)
    (hf : ∀ᵐ x ∂mu, 0 ≤ f x) (hk : ∀ᵐ x ∂mu, k x ≤ 1)
    (hplateau : ∀ᵐ x ∂mu, f x * k x = f x) :
    weightedVisit O t f ≤ ⟪f, k - killedOp O hO t k⟫ := by
  have hfJ := (Lp.memLp f).comp_measurePreserving joint_start
  have hkJ := (Lp.memLp k).comp_measurePreserving (joint_eval t)
  have hAi : MeasurableSet ((Prod.snd : Conf × Path Conf → Path Conf) ⁻¹' avoid O t) :=
    measurable_snd (measurableSet_avoid hO t)
  have hfk : ⟪f, k⟫ = ∫ z : Conf × Path Conf, f z.1 ∂jointLaw := by
    rw [L2.inner_def]
    calc
      _ = ∫ x, f x ∂mu := integral_congr_ae (hplateau.mono fun x hx => by
        simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hx)
      _ = _ := by
        have hmap := congrArg (fun m : Measure Conf => ∫ x, f x ∂m) joint_start.map_eq
        exact hmap.symm.trans
          (integral_map measurable_fst.aemeasurable (Lp.stronglyMeasurable f).aestronglyMeasurable)
  have hfi : Integrable (fun z : Conf × Path Conf => f z.1) jointLaw :=
    hfJ.integrable (by norm_num)
  have hki : Integrable (fun z : Conf × Path Conf =>
      f z.1 * (avoid O t).indicator (fun w : Path Conf => k (w t)) z.2) jointLaw :=
    hfJ.integrable_mul (hkJ.indicator hAi)
  rw [weightedVisit_pair hO, inner_sub_right, hfk, killedOp, inner_eventOp,
    ← integral_sub hfi hki]
  apply integral_mono_ae (hfi.indicator hAi.compl) (hfi.sub hki)
  filter_upwards [joint_start.quasiMeasurePreserving.ae hf,
    (joint_eval t).quasiMeasurePreserving.ae hk] with z hzf hzk
  change 0 ≤ f z.1 at hzf
  change k (z.2 t) ≤ 1 at hzk
  change ((Prod.snd ⁻¹' avoid O t)ᶜ).indicator (fun z : Conf × Path Conf => f z.1) z ≤
    f z.1 - f z.1 * (avoid O t).indicator (fun w : Path Conf => k (w t)) z.2
  by_cases hz : z.2 ∈ avoid O t
  · rw [indicator_of_notMem (show z ∉ (Prod.snd ⁻¹' avoid O t)ᶜ from fun h => h hz),
      indicator_of_mem hz]
    linarith [mul_le_mul_of_nonneg_left hzk hzf]
  · rw [indicator_of_mem (show z ∈ (Prod.snd ⁻¹' avoid O t)ᶜ from hz),
      indicator_of_notMem hz, mul_zero, sub_zero]

/-- The weighted probability of visiting O is little-o of time under the
plateau and zero cross-energy conditions. -/
theorem weighted_visit_open_isLittleO {O : Set Conf} (hO : IsOpen O)
    (F κ : FormSpace) (hF : ∀ᵐ x ∂mu, 0 ≤ ginForm.incl F x)
    (hκ : ∀ᵐ x ∂mu, ginForm.incl κ x ∈ Icc (0 : ℝ) 1)
    (hFzero : ∀ᵐ x ∂mu, x ∈ O → ginForm.incl F x = 0)
    (hκzero : ∀ᵐ x ∂mu, x ∈ O → ginForm.incl κ x = 0)
    (hplateau : ∀ᵐ x ∂mu, ginForm.incl F x * ginForm.incl κ x = ginForm.incl F x)
    (henergy : ginForm.energy F κ = 0) :
    Asymptotics.IsLittleO (𝓝[>] (0 : ℝ))
      (fun t : ℝ => weightedVisit O t.toNNReal (ginForm.incl F)) id := by
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).2
  swap
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun he => ((ne_of_gt (show 0 < t from ht)) he).elim
  have hm := killed_bilinear_secant hO F κ hF (hκ.mono fun _ hx => hx.1) hFzero hκzero
  rw [henergy] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    apply div_nonneg _ (le_of_lt (show 0 < t from ht))
    apply integral_nonneg_of_ae
    exact ((equilibrium_eval 0).quasiMeasurePreserving.ae hF).filter_mono (ae_mono Measure.restrict_le_self)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [id_eq, div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left
        (weightedVisit_upper hO t.toNNReal (ginForm.incl F) (ginForm.incl κ)
          hF (hκ.mono fun _ hx => hx.2) hplateau)
        (inv_nonneg.mpr (le_of_lt (show 0 < t from ht)))

/-- A unit plateau on the essential support of F discharges the cross-energy
condition by the existing locality theorem. -/
theorem plateau_energy_eq_zero (F κ : FormSpace)
    (hplateau : ∀ᵐ x ∂mu, ginForm.incl F x ≠ 0 → ginForm.incl κ x = 1) :
    ginForm.energy F κ = 0 := by
  rw [ginForm.energy_symm]
  apply FormCalculus.energy_eq_zero_of_ae_level_or_zero κ F 1
  filter_upwards [hplateau] with x hx
  by_cases he : ginForm.incl F x = 0
  · exact Or.inr he
  · exact Or.inl (hx he)

/-- DB4 C5's plateau on a continuous cutoff, with the core cross-energy
cancellation supplied explicitly. -/
theorem weighted_visit_open_isLittleO_of_plateau
    (u : Conf → ℝ) (hu : Continuous u) (F κ : FormSpace)
    (hF : ∀ᵐ x ∂mu, 0 ≤ ginForm.incl F x)
    (hκ : ∀ᵐ x ∂mu, ginForm.incl κ x ∈ Icc (0 : ℝ) 1)
    (hFsupport : ∀ᵐ x ∂mu, ginForm.incl F x ≠ 0 → u x = 1)
    (hκplateau : ∀ᵐ x ∂mu, u x = 1 → ginForm.incl κ x = 1)
    (hκzero : ∀ᵐ x ∂mu, u x < 1/2 → ginForm.incl κ x = 0)
    (henergy : ginForm.energy F κ = 0) :
    Asymptotics.IsLittleO (𝓝[>] (0 : ℝ))
      (fun t : ℝ => weightedVisit {x | u x < 1/2} t.toNNReal (ginForm.incl F)) id := by
  have hO : IsOpen {x | u x < 1/2} := isOpen_lt hu continuous_const
  apply weighted_visit_open_isLittleO hO F κ hF hκ ?_ hκzero ?_ henergy
  · filter_upwards [hFsupport] with x hx
    intro ho
    by_contra! hz
    have he := hx hz
    change u x < (1:ℝ)/2 at ho
    linarith
  · filter_upwards [hFsupport, hκplateau] with x hx hy
    by_cases hz : ginForm.incl F x = 0
    · simp [hz]
    · simp [hy (hx hz)]

end Ginibre.Dyn.DyadicSurvival
