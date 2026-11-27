import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! # Resolvents and semigroups of closed symmetric forms

The parameter `D` carries the Hilbert norm of the form. Its image under the
continuous injection is the ordinary domain in the value space.

Positive resolvents come from Lax–Milgram. Exponentials of commuting bounded
Yosida generators converge strongly to the semigroup. A comparison of forward
and backward orbits on the resolvent range gives uniqueness. For Dirichlet
forms, clipped competitors in the resolvent problem and convex combinations
of normalized resolvent powers give the sub-Markov bound.
-/

noncomputable section

namespace Ginibre.Dirichlet

open Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace NNReal

variable (V D : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]

/-- Hilbert realization of a densely defined closed nonnegative symmetric form.
The identity for the graph inner product pins both the energy and its normalization. -/
structure ClosedForm (V D : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] where
  incl : D →L[ℝ] V
  injective : Function.Injective incl
  dense : DenseRange incl
  energy : D →ₗ[ℝ] D →ₗ[ℝ] ℝ
  nonneg : ∀ u, 0 ≤ energy u u
  graph_inner : ∀ u v, ⟪u, v⟫ = ⟪incl u, incl v⟫ + energy u v

namespace ClosedForm

variable {V D} (F : ClosedForm V D)

/-- The value-domain submodule inside the ambient Hilbert space. -/
def domain : Submodule ℝ V := LinearMap.range F.incl.toLinearMap

theorem graph_norm_sq (u : D) : ‖u‖ ^ 2 = ‖F.incl u‖ ^ 2 + F.energy u u := by
  simpa only [real_inner_self_eq_norm_sq] using F.graph_inner u u

theorem energy_symm (u v : D) : F.energy u v = F.energy v u := by
  have h := F.graph_inner u v
  rw [real_inner_comm v u, F.graph_inner v u, real_inner_comm (F.incl u) (F.incl v)] at h
  linarith

private def shiftForm (a : ℝ) : D →L[ℝ] D →L[ℝ] ℝ :=
  innerSL ℝ + (a - 1) • ((innerSL ℝ).bilinearComp F.incl F.incl)

private theorem shiftForm_apply (a : ℝ) (u v : D) :
    F.shiftForm a u v = F.energy u v + a * ⟪F.incl u, F.incl v⟫ := by
  change ⟪u, v⟫ + (a - 1) * ⟪F.incl u, F.incl v⟫ = _
  rw [F.graph_inner]
  ring

private theorem coercive {a : ℝ} (ha : 0 < a) : IsCoercive (F.shiftForm a) := by
  refine ⟨min 1 a, lt_min zero_lt_one ha, fun u => ?_⟩
  rw [F.shiftForm_apply, mul_assoc, ← sq, ← real_inner_self_eq_norm_sq, F.graph_inner]
  rw [mul_add]
  have h := mul_le_mul_of_nonneg_right (min_le_right 1 a) (real_inner_self_nonneg (x := F.incl u))
  have k := mul_le_mul_of_nonneg_right (min_le_left 1 a) (F.nonneg u)
  linarith

/-- The variational solution, with its stronger form-space topology. -/
def solve (a : ℝ) (ha : 0 < a) : V →L[ℝ] D :=
  (F.coercive ha).continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp F.incl.adjoint

theorem solve_spec (a : ℝ) (ha : 0 < a) (f : V) (v : D) :
    F.energy (F.solve a ha f) v + a * ⟪F.incl (F.solve a ha f), F.incl v⟫ =
      ⟪f, F.incl v⟫ := by
  rw [← F.shiftForm_apply, ← (F.coercive ha).continuousLinearEquivOfBilin_apply]
  simp [solve, ContinuousLinearMap.adjoint_inner_left]

theorem solve_unique {a : ℝ} (ha : 0 < a) {f : V} {u : D}
    (h : ∀ v, F.energy u v + a * ⟪F.incl u, F.incl v⟫ = ⟪f, F.incl v⟫) :
    u = F.solve a ha f := by
  apply (F.coercive ha).continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro v
  simpa only [IsCoercive.continuousLinearEquivOfBilin_apply, F.shiftForm_apply] using
    (h v).trans (F.solve_spec a ha f v).symm

/-- The value-space resolvent. -/
def resolvent (a : ℝ) (ha : 0 < a) : V →L[ℝ] V := F.incl.comp (F.solve a ha)

theorem resolvent_symm (a : ℝ) (ha : 0 < a) (f g : V) :
    ⟪F.resolvent a ha f, g⟫ = ⟪f, F.resolvent a ha g⟫ := by
  rw [real_inner_comm g (F.resolvent a ha f)]
  change ⟪g, F.incl (F.solve a ha f)⟫ = ⟪f, F.incl (F.solve a ha g)⟫
  rw [← F.solve_spec a ha g, ← F.solve_spec a ha f, F.energy_symm,
    real_inner_comm (F.incl (F.solve a ha f)) (F.incl (F.solve a ha g))]

theorem resolvent_bound (a : ℝ) (ha : 0 < a) (f : V) :
    a * ‖F.resolvent a ha f‖ ≤ ‖f‖ := by
  have h := F.solve_spec a ha f (F.solve a ha f)
  change _ + a * ⟪F.resolvent a ha f, F.resolvent a ha f⟫ = ⟪f, F.resolvent a ha f⟫ at h
  rw [real_inner_self_eq_norm_sq] at h
  by_cases hz : ‖F.resolvent a ha f‖ = 0
  · simp [hz]
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  nlinarith [F.nonneg (F.solve a ha f), real_inner_le_norm f (F.resolvent a ha f)]

theorem resolvent_injective {a : ℝ} (ha : 0 < a) : Function.Injective (F.resolvent a ha) := by
  apply (F.resolvent a ha).ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have hz : F.solve a ha x = 0 := F.injective (by simpa [resolvent] using hx)
  have he : ∀ y, ⟪x, F.incl y⟫ = 0 := fun y => by
    simpa [hz] using (F.solve_spec a ha x y).symm
  have hc : ∀ y : V, ⟪x, y⟫ = 0 :=
    fun y => F.dense.induction_on y (isClosed_eq (continuous_const.inner continuous_id) continuous_const) he
  exact inner_self_eq_zero.mp (hc x)

theorem resolvent_denseRange {a : ℝ} (ha : 0 < a) : DenseRange (F.resolvent a ha) := by
  have hs : (F.resolvent a ha).toLinearMap.IsSymmetric := F.resolvent_symm a ha
  have hker := LinearMap.ker_eq_bot.mpr (F.resolvent_injective ha)
  have hbot := hs.orthogonal_range.trans hker
  have htop := congrArg (fun K : Submodule ℝ V => Kᗮ) hbot
  rw [Submodule.orthogonal_orthogonal_eq_closure, Submodule.bot_orthogonal_eq_top] at htop
  change Dense (Set.range (F.resolvent a ha))
  rw [dense_iff_closure_eq]
  exact congrArg SetLike.coe htop

/-- Changing the spectral parameter in the variational identity. -/
theorem resolvent_shift {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : V) :
    F.resolvent a ha (x + (a-b) • F.resolvent b hb x) = F.resolvent b hb x := by
  change F.incl (F.solve a ha _) = F.incl (F.solve b hb x)
  apply congrArg F.incl
  symm
  apply F.solve_unique ha
  intro v
  rw [inner_add_left, real_inner_smul_left, ← F.solve_spec b hb x v]
  change _ = _ + (a-b) * ⟪F.incl (F.solve b hb x), F.incl v⟫
  ring

theorem resolvent_commute {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Commute (F.resolvent a ha) (F.resolvent b hb) := by
  by_cases he : a = b
  · subst b; exact Commute.refl _
  ext x
  change F.resolvent a ha (F.resolvent b hb x) = F.resolvent b hb (F.resolvent a ha x)
  apply smul_right_injective V (sub_ne_zero.mpr he)
  have h := F.resolvent_shift ha hb x
  have k := F.resolvent_shift hb ha x
  simp only [map_add, map_smul] at h k
  rw [← neg_sub a b, neg_smul] at k
  linear_combination (norm := abel) h + k

/-- Harmonic domain vectors are fixed by every normalized resolvent. -/
theorem resolvent_harmonic {u : D} (h : ∀ v, F.energy u v = 0) {a : ℝ} (ha : 0 < a) :
    a • F.resolvent a ha (F.incl u) = F.incl u := by
  have hu : u = F.solve a ha (a • F.incl u) := by
    apply F.solve_unique ha
    intro v
    simp [h, real_inner_smul_left]
  exact (by simpa [resolvent] using congrArg F.incl hu.symm)

private abbrev rate (n : ℕ) : ℝ := (n : ℝ) + 1
private theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

/-- Normalized resolvent at the increasing parameters n+1. -/
def J (n : ℕ) : V →L[ℝ] V := rate n • F.resolvent (rate n) (rate_pos n)

theorem J_bound (n : ℕ) (x : V) : ‖F.J n x‖ ≤ ‖x‖ := by
  simpa [J, norm_smul, Real.norm_of_nonneg (rate_pos n).le] using F.resolvent_bound _ (rate_pos n) x

/-- Bounded Yosida generator, with the nonpositive semigroup sign. -/
def generator (n : ℕ) : V →L[ℝ] V := rate n • (F.J n - 1)

private theorem generator_resolvent (n : ℕ) {a : ℝ} (ha : 0 < a) (x : V) :
    F.generator n (F.resolvent a ha x) = F.J n (a • F.resolvent a ha x - x) := by
  have he := F.resolvent_shift (rate_pos n) ha x
  simp only [map_add, map_smul] at he
  rw [sub_smul] at he
  unfold generator J
  simp only [smul_apply, sub_apply, one_apply_eq_self, map_sub, map_smul]
  rw [smul_comm a (rate n), ← smul_sub]
  apply congrArg (fun v : V => rate n • v)
  linear_combination (norm := abel) he

omit [CompleteSpace V] in
private theorem dist_lipschitz {T : V →L[ℝ] V} (h : ∀ x, ‖T x‖ ≤ ‖x‖) (x y : V) :
    dist (T x) (T y) ≤ dist x y := by simpa only [dist_eq_norm, ← map_sub] using h (x-y)

theorem tendsto_J (x : V) : Tendsto (fun n => F.J n x) atTop (𝓝 x) := by
  have onRange (y : V) : Tendsto (fun n => F.J n (F.resolvent 1 zero_lt_one y))
      atTop (𝓝 (F.resolvent 1 zero_lt_one y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n => ‖F.resolvent 1 zero_lt_one y - y‖ / rate n) (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · have hh := F.generator_resolvent n zero_lt_one y
      simp only [generator, smul_apply, sub_apply,
        one_apply_eq_self, one_smul] at hh
      apply (le_div_iff₀ (rate_pos n)).2
      rw [mul_comm, ← Real.norm_of_nonneg (rate_pos n).le, ← norm_smul, hh]
      exact F.J_bound _ _
    · simpa [rate, div_eq_mul_inv] using
        (tendsto_const_nhds (x := ‖F.resolvent 1 zero_lt_one y - y‖)).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy⟩ := (F.resolvent_denseRange zero_lt_one).exists_dist_lt x (ε := ε/3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (onRange y) (ε/3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h := dist_triangle4 (F.J n x) (F.J n (F.resolvent 1 zero_lt_one y)) (F.resolvent 1 zero_lt_one y) x
  have k := dist_lipschitz (F.J_bound n) x (F.resolvent 1 zero_lt_one y)
  linarith [hN n hn, dist_comm x (F.resolvent 1 zero_lt_one y)]

private theorem generator_dissipative (n : ℕ) (x : V) : ⟪F.generator n x, x⟫ ≤ 0 := by
  change ⟪rate n • (F.J n x - x), x⟫ ≤ 0
  rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
  apply mul_nonpos_of_nonneg_of_nonpos (rate_pos n).le
  nlinarith [real_inner_le_norm (F.J n x) x, mul_le_mul_of_nonneg_right (F.J_bound n x) (norm_nonneg x)]

/-- Uniformly continuous approximating semigroup. -/
def approx (n : ℕ) (t : ℝ) : V →L[ℝ] V := NormedSpace.exp (t • F.generator n)

private theorem approx_deriv (n : ℕ) (t : ℝ) (x : V) :
    HasDerivAt (fun s => F.approx n s x) (F.generator n (F.approx n t x)) t := by
  simpa [approx] using (hasDerivAt_exp_smul_const' (F.generator n) t).clm_apply (hasDerivAt_const t x)

private theorem approx_bound (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : V) :
    ‖F.approx n t x‖ ≤ ‖x‖ := by
  have h s := (F.approx_deriv n s x).norm_sq
  have hm : Antitone (fun s => ‖F.approx n s x‖ ^ 2) :=
    antitone_of_deriv_nonpos (fun s => (h s).differentiableAt) (fun s => by
      rw [(h s).deriv]
      have := F.generator_dissipative n (F.approx n s x)
      simpa [real_inner_comm] using (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2) this))
  have he := hm ht
  change ‖F.approx n t x‖ ^ 2 ≤ ‖F.approx n 0 x‖ ^ 2 at he
  rw [show F.approx n 0 = 1 by simp [approx]] at he
  change ‖F.approx n t x‖ ^ 2 ≤ ‖x‖ ^ 2 at he
  nlinarith [norm_nonneg (F.approx n t x), norm_nonneg x]

private theorem generator_commute (n m : ℕ) : Commute (F.generator n) (F.generator m) := by
  unfold generator J
  exact (((((F.resolvent_commute _ _).smul_left _).smul_right _).sub_right (Commute.one_right _)).sub_left
    (Commute.one_left _)).smul_left _ |>.smul_right _

private theorem approx_symm (n : ℕ) (t : ℝ) :
    (F.approx n t).toLinearMap.IsSymmetric := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (F.resolvent_symm _ (rate_pos n))
  change IsSelfAdjoint (NormedSpace.exp (t • (rate n • (rate n • _ - 1))))
  apply IsSelfAdjoint.exp
  simp only [IsSelfAdjoint, star_smul, star_trivial, star_sub, star_one, hs.star_eq]

private theorem approx_add (n : ℕ) (t s : ℝ) :
    F.approx n (t+s) = F.approx n t * F.approx n s := by
  let : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
  exact (congrArg NormedSpace.exp (add_smul t s (F.generator n))).trans
    (NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left t).smul_right s))

/-- Differentiate the mixed orbit on the interval between zero and t. -/
private theorem approx_diff_bound (n m : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : V) :
    ‖F.approx m t x - F.approx n t x‖ ≤ t * ‖F.generator m x - F.generator n x‖ := by
  let path := fun s : ℝ => F.approx n (t-s) (F.approx m s x)
  let vel := fun s : ℝ => F.approx n (t-s) (F.approx m s (F.generator m x - F.generator n x))
  have hd s : HasDerivAt path (vel s) s := by
    have h₁ := (hasDerivAt_exp_smul_const (F.generator n) (t-s)).scomp s
      ((hasDerivAt_const s t).sub (hasDerivAt_id s))
    have h₂ := (hasDerivAt_exp_smul_const (F.generator m) s).clm_apply (hasDerivAt_const s x)
    have hc : F.generator n (F.approx m s x) = F.approx m s (F.generator n x) :=
      DFunLike.congr_fun (((F.generator_commute n m).smul_right s).exp_right.eq) x
    convert (h₁.clm_apply h₂) using 1 <;> try rfl
    change F.approx n (t-s) (F.approx m s (_ - _)) = _
    simp only [zero_sub, neg_smul, one_smul, neg_apply,
      mul_apply_eq_comp, map_zero, add_zero, map_sub]
    unfold approx at hc ⊢
    rw [hc]
    simp only [Function.comp_apply]
    abel
  have hbound s (hs : s ∈ Icc 0 t) : ‖vel s‖ ≤ ‖F.generator m x - F.generator n x‖ :=
    (F.approx_bound n (sub_nonneg.mpr hs.2) _).trans (F.approx_bound m hs.1 _)
  have h := (convex_Icc (𝕜 := ℝ) (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hbound (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simpa [path, approx, abs_of_nonneg ht, mul_comm] using h

private theorem cauchy_approx {t : ℝ} (ht : 0 ≤ t) (x : V) :
    CauchySeq (fun n => F.approx n t x) := by
  have onRange (y : V) : CauchySeq (fun n => F.approx n t (F.resolvent 1 zero_lt_one y)) := by
    let z := F.resolvent 1 zero_lt_one y
    have hgen : Tendsto (fun n => F.generator n z) atTop (𝓝 (z-y)) := by
      simpa [z, F.generator_resolvent] using F.tendsto_J (z-y)
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hgen.cauchySeq (ε/(t+1)) (by positivity)
    refine ⟨N, fun n hn m hm => ?_⟩
    have h := F.approx_diff_bound m n ht z
    have k := (lt_div_iff₀ (by positivity : 0 < t+1)).mp (hN n hn m hm)
    rw [dist_eq_norm] at k ⊢
    dsimp [z] at *
    nlinarith [norm_nonneg (F.generator n (F.resolvent 1 zero_lt_one y) - F.generator m (F.resolvent 1 zero_lt_one y))]
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨y,hy⟩ := (F.resolvent_denseRange zero_lt_one).exists_dist_lt x (ε := ε/3) (by positivity)
  let z := F.resolvent 1 zero_lt_one y
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (onRange y) (ε/3) (by positivity)
  refine ⟨N, fun n hn m hm => ?_⟩
  have h := dist_triangle4 (F.approx n t x) (F.approx n t z) (F.approx m t z) (F.approx m t x)
  have h₁ := dist_lipschitz (F.approx_bound n ht) x z
  have h₂ := dist_lipschitz (F.approx_bound m ht) z x
  change dist x z < ε/3 at hy
  have hmid : dist (F.approx n t z) (F.approx m t z) < ε/3 := hN n hn m hm
  linarith [dist_comm x z]

private def orbit (t : ℝ≥0) (x : V) : V :=
  (cauchySeq_tendsto_of_complete (F.cauchy_approx t.2 x)).choose

private theorem approx_tendsto (t : ℝ≥0) (x : V) :
    Tendsto (fun n => F.approx n t x) atTop (𝓝 (F.orbit t x)) :=
  (cauchySeq_tendsto_of_complete (F.cauchy_approx t.2 x)).choose_spec

/-- Strong limit of the bounded Yosida semigroups. -/
def semigroup (t : ℝ≥0) : V →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := F.orbit t
      map_add' := fun x y => tendsto_nhds_unique (F.approx_tendsto t (x+y))
        (by simpa only [map_add] using (F.approx_tendsto t x).add (F.approx_tendsto t y))
      map_smul' := fun c x => tendsto_nhds_unique (F.approx_tendsto t (c • x))
        (by simpa only [map_smul, RingHom.id_apply] using (F.approx_tendsto t x).const_smul c) }
    1 (fun x => by simpa using le_of_tendsto' (F.approx_tendsto t x).norm (fun n => F.approx_bound n t.2 x))

theorem tendsto_approx (t : ℝ≥0) (x : V) :
    Tendsto (fun n => F.approx n t x) atTop (𝓝 (F.semigroup t x)) := F.approx_tendsto t x

theorem semigroup_bound (t : ℝ≥0) (x : V) : ‖F.semigroup t x‖ ≤ ‖x‖ :=
  le_of_tendsto' (F.tendsto_approx t x).norm fun n => F.approx_bound n t.2 x

theorem semigroup_symm (t : ℝ≥0) (x y : V) :
    ⟪F.semigroup t x,y⟫ = ⟪x,F.semigroup t y⟫ := by
  apply tendsto_nhds_unique ((F.tendsto_approx t x).inner tendsto_const_nhds)
  exact ((tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) (F.tendsto_approx t y)).congr (fun n => (F.approx_symm n t x y).symm)

theorem semigroup_zero : F.semigroup 0 = 1 := by
  ext x
  exact tendsto_nhds_unique (F.tendsto_approx 0 x) (by simp [approx])

private theorem approx_tendsto_apply {u : ℕ → V} {x : V} (h : Tendsto u atTop (𝓝 x)) (t : ℝ≥0) :
    Tendsto (fun n => F.approx n t (u n)) atTop (𝓝 (F.semigroup t x)) := by
  apply Filter.Tendsto.congr_dist (F.tendsto_approx t x)
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => dist_lipschitz (F.approx_bound n t.2) _ _)
  simpa using (tendsto_const_nhds (x := x)).dist h

theorem semigroup_add (t s : ℝ≥0) : F.semigroup (t+s) = F.semigroup t * F.semigroup s := by
  ext x
  apply tendsto_nhds_unique (F.tendsto_approx (t+s) x)
  simpa only [NNReal.coe_add, F.approx_add, mul_apply_eq_comp] using
    F.approx_tendsto_apply (F.tendsto_approx s x) t

private theorem approx_time_dist (n : ℕ) (t s : ℝ≥0) (x : V) :
    dist (F.approx n t x) (F.approx n s x) ≤ ‖F.generator n x‖ * dist t s := by
  have hd r := (hasDerivAt_exp_smul_const (F.generator n) r).clm_apply (hasDerivAt_const r x)
  have hder r : HasDerivAt (fun r : ℝ => F.approx n r x) (F.approx n r (F.generator n x)) r := by
    simpa [approx] using hd r
  change dist _ _ ≤ _ * dist (t:ℝ) (s:ℝ)
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_Ici (𝕜 := ℝ) (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hder r).hasDerivWithinAt) (fun r hr => F.approx_bound n hr _) s.2 t.2

theorem semigroup_continuous (x : V) : Continuous (fun t => F.semigroup t x) := by
  have hcore (s t : ℝ≥0) (y : V) :
      dist (F.semigroup s (F.resolvent 1 zero_lt_one y)) (F.semigroup t (F.resolvent 1 zero_lt_one y)) ≤
        ‖F.resolvent 1 zero_lt_one y - y‖ * dist s t := by
    apply le_of_tendsto' ((F.tendsto_approx s _).dist (F.tendsto_approx t _))
    intro n
    apply (F.approx_time_dist n s t _).trans
    rw [F.generator_resolvent n zero_lt_one, one_smul]
    exact mul_le_mul_of_nonneg_right (F.J_bound n _) dist_nonneg
  rw [Metric.continuous_iff]
  intro s ε hε
  obtain ⟨y,hy⟩ := (F.resolvent_denseRange zero_lt_one).exists_dist_lt x (ε := ε/3) (by positivity)
  let z := F.resolvent 1 zero_lt_one y
  have hp : 0 < ‖z-y‖+1 := by positivity
  refine ⟨(ε/3)/(‖z-y‖+1), by positivity, fun t ht => ?_⟩
  have h := dist_triangle4 (F.semigroup t x) (F.semigroup t z) (F.semigroup s z) (F.semigroup s x)
  have h₁ := dist_lipschitz (F.semigroup_bound t) x z
  have h₂ := dist_lipschitz (F.semigroup_bound s) z x
  have h₃ := hcore t s y
  change dist x z < ε/3 at hy
  change dist (F.semigroup t z) (F.semigroup s z) ≤ ‖z-y‖ * dist t s at h₃
  nlinarith [(lt_div_iff₀ hp).mp ht, dist_comm x z, dist_nonneg (x := t) (y := s)]

private theorem weighted_deriv (n : ℕ) (a t : ℝ) (u : V) :
    HasDerivAt (fun s => Real.exp (-a*s) • F.approx n s u)
      (Real.exp (-a*t) • F.approx n t (F.generator n u - a • u)) t := by
  have hf := (((hasDerivAt_id t).const_mul (-a)).exp).smul
    ((hasDerivAt_exp_smul_const (F.generator n) t).clm_apply (hasDerivAt_const t u))
  convert hf using 1 <;> try rfl
  simp only [approx, map_sub, map_smul, map_zero, add_zero, mul_apply_eq_comp,
    id_eq, mul_one]
  module

private theorem laplace_approx (n : ℕ) {a : ℝ} (ha : 0 < a) (u : V) :
    ∫ t in Ioi (0:ℝ), Real.exp (-a*t) • F.approx n t (F.generator n u - a • u) = -u := by
  let z := F.generator n u - a • u
  have hb (x : V) t (ht : 0 ≤ t) :
      ‖Real.exp (-a*t) • F.approx n t x‖ ≤ Real.exp (-a*t) * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (F.approx_bound n ht x) (Real.exp_pos _).le
  have hi : IntegrableOn (fun t => Real.exp (-a*t) • F.approx n t z) (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).mul_const ‖z‖).mono'
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        (continuous_iff_continuousAt.mpr fun t => (F.approx_deriv n t z).continuousAt)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
      exact hb z t ht.le
  have hlim : Tendsto (fun t => Real.exp (-a*t) • F.approx n t u) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun t => Real.exp (-a*t) * ‖u‖) (.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using hb u t ht
    · simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))).mul_const ‖u‖
  simpa [approx] using integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ))
    (fun t _ => F.weighted_deriv n a t u) hi hlim

/-- The Bochner Laplace integral of the semigroup equals the variational resolvent. -/
theorem laplace_semigroup {a : ℝ} (ha : 0 < a) (x : V) :
    ∫ t in Ioi (0:ℝ), Real.exp (-a*t) • F.semigroup t.toNNReal x = F.resolvent a ha x := by
  let u := F.resolvent a ha x
  let z := fun n => a • u - F.generator n u
  have hz : Tendsto z atTop (𝓝 x) := by
    have he : a • u - (a • u - x) = x := by abel
    rw [← he]
    simpa only [z, u, F.generator_resolvent] using
      (tendsto_const_nhds (x := a • u)).sub (F.tendsto_J (a • u - x))
  let C := ‖a • u‖ + ‖a • u - x‖
  have hbound n : ‖z n‖ ≤ C := by
    have h : ‖F.generator n u‖ ≤ ‖a • u - x‖ := by simpa only [u, F.generator_resolvent] using F.J_bound n (a • u - x)
    exact (norm_sub_le _ _).trans (add_le_add le_rfl h)
  have hlim := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun n t => Real.exp (-a*t) • F.approx n t (z n))
    (f := fun t => Real.exp (-a*t) • F.semigroup t.toNNReal x)
    (fun t => Real.exp (-a*t) * C)
    (fun n => ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (continuous_iff_continuousAt.mpr fun t => (F.approx_deriv n t (z n)).continuousAt)).aestronglyMeasurable)
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).mul_const C)
    (fun n => by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left ((F.approx_bound n ht.le _).trans (hbound n)) (Real.exp_pos _).le)
    (by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
      simpa [Real.coe_toNNReal _ ht.le] using (F.approx_tendsto_apply hz t.toNNReal).const_smul (Real.exp (-a*t)))
  apply tendsto_nhds_unique hlim
  have he n : ∫ t in Ioi (0:ℝ), Real.exp (-a*t) • F.approx n t (z n) = u := by
    simp only [z, ← neg_sub (F.generator n u) (a • u), map_neg, smul_neg, integral_neg,
      F.laplace_approx n ha u, neg_neg]
  simpa only [he] using (tendsto_const_nhds (x := u) (f := atTop (α := ℕ)))

theorem laplace_variational {a : ℝ} (ha : 0 < a) (x : V) :
    ∃! u : D, (F.incl u = ∫ t in Ioi (0:ℝ), Real.exp (-a*t) • F.semigroup t.toNNReal x) ∧
      ∀ v, F.energy u v + a * ⟪F.incl u, F.incl v⟫ = ⟪x, F.incl v⟫ := by
  exact ⟨F.solve a ha x, ⟨(F.laplace_semigroup ha x).symm, F.solve_spec a ha x⟩,
    fun _ h => F.solve_unique ha h.2⟩

/-- Every form-harmonic vector is fixed by the semigroup. -/
theorem semigroup_harmonic {u : D} (h : ∀ v, F.energy u v = 0) (t : ℝ≥0) :
    F.semigroup t (F.incl u) = F.incl u := by
  have he n : F.approx n t (F.incl u) = F.incl u := by
    have hj : F.J n (F.incl u) = F.incl u := F.resolvent_harmonic h (rate_pos n)
    have hg : F.generator n (F.incl u) = 0 := by simp [generator, hj]
    have hd := F.approx_time_dist n t 0 (F.incl u)
    rw [hg, norm_zero, zero_mul] at hd
    simpa [approx] using dist_le_zero.mp hd
  exact tendsto_nhds_unique (F.tendsto_approx t _) (tendsto_const_nhds.congr fun n => (he n).symm)

section Order
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A closed interval of equivalence classes, also for an infinite reference measure. -/
def unitBox (μ : Measure Ω) : Set (Lp ℝ 2 μ) := {f | ∀ᵐ x ∂μ, f x ∈ Icc (0:ℝ) 1}

theorem isClosed_unitBox : IsClosed (unitBox μ) := by
  apply IsSeqClosed.isClosed
  intro f g hf hg
  obtain ⟨s, -, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hmem : ∀ᵐ x ∂μ, ∀ n, f n x ∈ Icc (0:ℝ) 1 := ae_all_iff.mpr hf
  filter_upwards [hs, hmem] with x h hx
  exact isClosed_Icc.mem_of_tendsto h (.of_forall fun n => hx (s n))

theorem convex_unitBox : Convex ℝ (unitBox μ) := by
  intro f hf g hg a b ha hb hab
  filter_upwards [hf, hg, Lp.coeFn_smul a f, Lp.coeFn_smul b g,
    Lp.coeFn_add (a • f) (b • g)] with x hfx hgx haf hbg hadd
  rw [hadd, Pi.add_apply, haf, hbg, Pi.smul_apply, Pi.smul_apply]
  exact (convex_Icc (𝕜 := ℝ) (0:ℝ) 1) hfx hgx ha hb hab

variable (G : ClosedForm (Lp ℝ 2 μ) D)

/-- The unit contraction operates on the form domain and decreases the energy. -/
def IsDirichlet : Prop := ∀ u : D, ∃ v : D,
  (∀ᵐ x ∂μ, G.incl v x = max 0 (min 1 (G.incl u x))) ∧ G.energy v v ≤ G.energy u u

/-- The full normal-contraction hypothesis supplies the particular unit clip used by P5. -/
theorem isDirichlet_of_normalContractions
    (h : ∀ (u : D) (c : ℝ → ℝ), LipschitzWith 1 c → c 0 = 0 →
      ∃ v : D, (∀ᵐ x ∂μ, G.incl v x = c (G.incl u x)) ∧ G.energy v v ≤ G.energy u u) :
    G.IsDirichlet := by
  intro u
  refine h u (fun x => max 0 (min 1 x)) ?_ (by norm_num)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  grind [abs_le, le_abs_self, neg_le_abs]

theorem normalized_resolvent_subMarkov (hG : G.IsDirichlet) {a : ℝ} (ha : 0 < a)
    {f : Lp ℝ 2 μ} (hf : f ∈ unitBox μ) : a • G.resolvent a ha f ∈ unitBox μ := by
  let u := G.solve a ha (a • f)
  obtain ⟨v,hclip,hE⟩ := hG u
  have hdist : ‖G.incl v - f‖ ≤ ‖G.incl u - f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hclip,hf,Lp.coeFn_sub (G.incl v) f,Lp.coeFn_sub (G.incl u) f] with x hx hfx hv hu
    simp only [hv,hu, Pi.sub_apply,hx,Real.norm_eq_abs]
    rcases hfx with ⟨hx0,hx1⟩
    grind [abs_le, le_abs_self, neg_le_abs]
  have hid : G.energy (v-u) (v-u) + a * ‖G.incl (v-u)‖^2 =
      (G.energy v v + a * ‖G.incl v - f‖^2) -
      (G.energy u u + a * ‖G.incl u - f‖^2) := by
    have he := G.solve_spec a ha (a • f) (v-u)
    change G.energy u (v-u) + a * ⟪G.incl u,G.incl (v-u)⟫ = _ at he
    simp only [map_sub, inner_sub_right, real_inner_smul_left] at he
    simp only [map_sub, LinearMap.sub_apply, norm_sub_sq_real]
    rw [G.energy_symm v u]
    simp only [real_inner_self_eq_norm_sq] at he
    simp only [real_inner_comm (G.incl v) (G.incl u), real_inner_comm (G.incl v) f,
      real_inner_comm (G.incl u) f] at he
    linear_combination -2 * he
  have hz : G.incl (v-u) = 0 := by
    apply norm_eq_zero.mp
    by_contra! hn
    have hp := mul_pos ha (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)))
    nlinarith [G.nonneg (v-u),
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (G.incl v - f)]) hdist) ha.le]
  have hvu : v = u := sub_eq_zero.mp (G.injective (by simpa using hz : G.incl (v-u) = G.incl 0))
  have hval : a • G.resolvent a ha f = G.incl v := by simp [hvu,u,resolvent]
  rw [hval]
  filter_upwards [hclip] with x h
  rw [h]
  exact ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

/-- On a finite measure space the semigroup fixes the L² class of one whenever
one has a harmonic representative in the form domain. -/
theorem semigroup_one [IsFiniteMeasure μ] (oneD : D)
    (hone : ∀ᵐ x ∂μ, G.incl oneD x = 1) (hE : ∀ v, G.energy oneD v = 0) (t : ℝ≥0) :
    G.semigroup t ((memLp_const (μ := μ) (p := 2) (1:ℝ)).toLp _) =
      (memLp_const (μ := μ) (p := 2) (1:ℝ)).toLp _ := by
  have hm := memLp_const (μ := μ) (p := 2) (1:ℝ)
  have h : G.incl oneD = hm.toLp _ := Lp.ext (by filter_upwards [hone, hm.coeFn_toLp] with x hx hy using hx.trans hy.symm)
  exact h ▸ G.semigroup_harmonic hE t

end Order

/-- Invariance of closed convex sets under the bounded Yosida exponential. -/
private theorem approx_mem {K : Set V} (hcl : IsClosed K) (hcv : Convex ℝ K)
    (n : ℕ) (hJ : MapsTo (F.J n) K K) {x : V} (hx : x ∈ K) (t : ℝ≥0) :
    F.approx n t x ∈ K := by
  let c : ℝ := t * rate n
  have hc : 0 ≤ c := mul_nonneg t.2 (rate_pos n).le
  let w := fun k : ℕ => (k.factorial : ℝ)⁻¹ * c^k
  let S := fun m : ℕ => ∑ k ∈ Finset.range (m+1), w k
  have hw (k : ℕ) : 0 ≤ w k := by dsimp [w]; positivity
  have hS m : 0 < S m := by
    have h := Finset.single_le_sum (f := w) (fun i _ => hw i) (Finset.mem_range_succ_iff.mpr (Nat.zero_le m))
    exact lt_of_lt_of_le (by simp [w]) h
  have hp k : (F.J n ^ k) x ∈ K := by
    induction k with
    | zero => simpa using hx
    | succ k ih => simpa [pow_succ'] using hJ ih
  have hmem m : (S m)⁻¹ • (∑ k ∈ Finset.range (m+1), w k • (F.J n ^ k) x) ∈ K := by
    rw [Finset.smul_sum]
    simp only [smul_smul]
    apply hcv.sum_mem (fun k _ => mul_nonneg (inv_nonneg.mpr (hS m).le) (hw k)) _ (fun k _ => hp k)
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ (hS m).ne'
  have hlimS : Tendsto S atTop (𝓝 (Real.exp c)) := by
    simpa only [Function.comp_def,S,w,Real.exp_eq_exp_ℝ,smul_eq_mul] using
      ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have hlimA : Tendsto (fun m : ℕ => ∑ k ∈ Finset.range (m+1), w k • (F.J n ^ k) x) atTop
      (𝓝 (NormedSpace.exp (c • F.J n) x)) := by
    have he := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (c • F.J n)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def,w,smul_pow,smul_smul] using (((ContinuousLinearMap.apply ℝ V x).continuous.tendsto _).comp he)
  have h := hcl.mem_of_tendsto (hlimS.inv₀ (Real.exp_pos c).ne' |>.smul hlimA) (.of_forall hmem)
  have hs : NormedSpace.exp ((-c) • (1 : V →L[ℝ] V)) = Real.exp (-c) • 1 := by
    simpa only [Algebra.algebraMap_eq_smul_one,Real.exp_eq_exp_ℝ] using
      (NormedSpace.algebraMap_exp_comm (𝔸 := V →L[ℝ] V) (-c)).symm
  let : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
  have he : (t:ℝ) • F.generator n = (-c) • (1 : V →L[ℝ] V) + c • F.J n := by
    dsimp [generator,c]
    module
  rw [approx, he, NormedSpace.exp_add_of_commute (((Commute.one_left (F.J n)).smul_left (-c)).smul_right c), hs]
  simpa [Real.exp_neg] using h

theorem semigroup_subMarkov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (G : ClosedForm (Lp ℝ 2 μ) D) (hG : G.IsDirichlet)
    {f : Lp ℝ 2 μ} (hf : f ∈ unitBox μ) (t : ℝ≥0) : G.semigroup t f ∈ unitBox μ := by
  apply isClosed_unitBox.mem_of_tendsto (G.tendsto_approx t f)
  exact .of_forall fun n => G.approx_mem isClosed_unitBox convex_unitBox n
    (fun _ hx => G.normalized_resolvent_subMarkov hG (rate_pos n) hx) hf t

/-- Analytic association. All positive Laplace parameters refer to the same form. -/
structure IsAssociated (T : ℝ≥0 → V →L[ℝ] V) : Prop where
  zero : T 0 = 1
  add : ∀ t s, T (t+s) = T t * T s
  bound : ∀ t x, ‖T t x‖ ≤ ‖x‖
  symm : ∀ t x y, ⟪T t x, y⟫ = ⟪x, T t y⟫
  strong : ∀ x, Continuous (fun t => T t x)
  laplace : ∀ a (ha : 0 < a) x, ∫ t in Ioi (0:ℝ), Real.exp (-a*t) • T t.toNNReal x =
    F.resolvent a ha x

theorem isAssociated : F.IsAssociated F.semigroup :=
  ⟨F.semigroup_zero, F.semigroup_add, F.semigroup_bound, F.semigroup_symm,
    F.semigroup_continuous, fun _ ha => F.laplace_semigroup ha⟩

section Compare
variable {F} {T : ℝ≥0 → V →L[ℝ] V} (h : F.IsAssociated T)
private def kernelOne (T : ℝ≥0 → V →L[ℝ] V) (x : V) (s : ℝ) := Real.exp (-s) • T s.toNNReal x

include h

private theorem kernel_cont (x : V) : Continuous (kernelOne T x) :=
  (Real.continuous_exp.comp continuous_neg).smul ((h.strong x).comp continuous_real_toNNReal)

private theorem kernel_int (x : V) : IntegrableOn (kernelOne T x) (Ioi 0) := by
  apply ((integrableOn_exp_neg_Ioi (0:ℝ)).mul_const ‖x‖).mono' (kernel_cont h x).aestronglyMeasurable
  exact .of_forall fun s => by
    simp only [kernelOne,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (h.bound _ _) (Real.exp_pos _).le

private theorem kernel_integral (x : V) : ∫ s in Ioi (0:ℝ), kernelOne T x s =
    F.resolvent 1 zero_lt_one x := by simpa only [kernelOne,neg_one_mul] using h.laplace 1 zero_lt_one x

private theorem comm_one (x : V) (t : ℝ≥0) : T t (F.resolvent 1 zero_lt_one x) =
    F.resolvent 1 zero_lt_one (T t x) := by
  rw [← kernel_integral h x, ← (T t).integral_comp_comm (kernel_int h x), ← kernel_integral h (T t x)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [kernelOne,map_smul]
  have hcomm := (h.add t s.toNNReal).symm.trans ((congrArg T (add_comm ..)).trans (h.add s.toNNReal t))
  exact congrArg (fun A : V →L[ℝ] V => Real.exp (-s) • A x) hcomm

private theorem shifted_one (x : V) (s : ℝ) (hs : 0 ≤ s) :
    Real.exp (-s) • T s.toNNReal (F.resolvent 1 zero_lt_one x) =
      F.resolvent 1 zero_lt_one x - ∫ r in (0:ℝ)..s, kernelOne T x r := by
  have hm := (measurePreserving_add_right (volume : Measure ℝ) s).setIntegral_preimage_emb
    (MeasurableEquiv.addRight s).measurableEmbedding (kernelOne T x) (Ioi s)
  have hpre : (fun u : ℝ => u+s) ⁻¹' Ioi s = Ioi 0 := by ext r; simp
  change (∫ u in (fun r : ℝ => r+s) ⁻¹' Ioi s, kernelOne T x (u+s)) = _ at hm
  rw [hpre] at hm
  have hi := intervalIntegral.integral_interval_add_Ioi (kernel_int h x)
    ((kernel_int h x).mono_set (Ioi_subset_Ioi hs))
  rw [← kernel_integral h x, ← (T s.toNNReal).integral_comp_comm (kernel_int h x), ← integral_smul,
    ← hi, add_sub_cancel_left, ← hm]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  simp only [kernelOne,neg_add, Real.exp_add,map_smul,smul_smul,Real.toNNReal_add hr.le hs]
  rw [add_comm r.toNNReal, h.add]
  simp [mul_comm]

private theorem deriv_one {s : ℝ} (hs : 0 < s) (x : V) :
    HasDerivAt (fun r : ℝ => T r.toNNReal (F.resolvent 1 zero_lt_one x))
      (T s.toNNReal (F.resolvent 1 zero_lt_one x - x)) s := by
  let I := fun r : ℝ => ∫ v in (0:ℝ)..r, kernelOne T x v
  have hI : HasDerivAt I (kernelOne T x s) s :=
    intervalIntegral.integral_hasDerivAt_right ((kernel_cont h x).intervalIntegrable _ _)
      (kernel_cont h x).aestronglyMeasurable.stronglyMeasurableAtFilter (kernel_cont h x).continuousAt
  have heq (r : ℝ) (hr : 0 ≤ r) : Real.exp r • (F.resolvent 1 zero_lt_one x - I r) =
      T r.toNNReal (F.resolvent 1 zero_lt_one x) := by
    rw [← shifted_one h x r hr, smul_smul, ← Real.exp_add, add_neg_cancel,Real.exp_zero,one_smul]
  have hd := (Real.hasDerivAt_exp s).smul ((hasDerivAt_const s (F.resolvent 1 zero_lt_one x)).sub hI)
  apply (hd.congr_of_eventuallyEq ((eventually_gt_nhds hs).mono fun r hr => (heq r hr.le).symm)).congr_deriv
  simp only [Pi.sub_apply,zero_sub,smul_neg,heq s hs.le,kernelOne,smul_smul,← Real.exp_add,
    add_neg_cancel,Real.exp_zero,one_smul,map_sub]
  abel
end Compare

/-- The resolvent at one determines an associated symmetric semigroup on its
dense range. Pair a forward orbit with a backward orbit and differentiate. -/
theorem associated_unique {T U : ℝ≥0 → V →L[ℝ] V} (h : F.IsAssociated T) (k : F.IsAssociated U) :
    T = U := by
  let R := F.resolvent 1 zero_lt_one
  have compare (t : ℝ≥0) (x y : V) : ⟪T t (R x), R y⟫ = ⟪U t (R x), R y⟫ := by
    rcases eq_or_lt_of_le t.2 with he|ht
    · have h0 : t = 0 := NNReal.eq (by simpa using he.symm)
      rw [h0,h.zero,k.zero]
    let p := fun r : ℝ => ⟪T r.toNNReal (R x), U ((t:ℝ)-r).toNNReal (R y)⟫
    have pc : Continuous p := ((h.strong _).comp continuous_real_toNNReal).inner
      ((k.strong _).comp (continuous_real_toNNReal.comp (continuous_const.sub continuous_id)))
    have pd (r : ℝ) (hr : r ∈ Ioo 0 (t:ℝ)) : HasDerivAt p 0 r := by
      have ha := deriv_one h hr.1 x
      have hb := (deriv_one k (sub_pos.mpr hr.2) y).scomp r
        ((hasDerivAt_const r (t:ℝ)).sub (hasDerivAt_id r))
      apply (ha.inner ℝ hb).congr_deriv
      change ⟪T r.toNNReal (R x), (0-1:ℝ) • U ((t:ℝ)-r).toNNReal (R y - y)⟫ +
        ⟪T r.toNNReal (R x - x), U ((t:ℝ)-r).toNNReal (R y)⟫ = 0
      have hh : ⟪T r.toNNReal (R x), U ((t:ℝ)-r).toNNReal y⟫ =
          ⟪T r.toNNReal x, U ((t:ℝ)-r).toNNReal (R y)⟫ := by
        rw [comm_one h x, comm_one k y]
        exact F.resolvent_symm ..
      simp only [map_sub,zero_sub,neg_smul,one_smul,inner_neg_right,inner_sub_left,inner_sub_right]
      linarith
    obtain ⟨c,hc,hd⟩ := exists_deriv_eq_slope p ht pc.continuousOn
      (fun r hr => (pd r hr).differentiableAt.differentiableWithinAt)
    rw [(pd c hc).deriv,sub_zero,eq_div_iff ht.ne',zero_mul] at hd
    have hp : p t = p 0 := sub_eq_zero.mp hd.symm
    rw [k.symm]
    simpa [p,h.zero,k.zero] using hp
  funext t
  ext z
  refine (F.resolvent_denseRange zero_lt_one).induction_on z
    (isClosed_eq (T t).continuous (U t).continuous) (fun x => ?_)
  apply ext_inner_right ℝ
  intro y
  exact (F.resolvent_denseRange zero_lt_one).induction_on y
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))
    (compare t x)

theorem existsUnique_associated : ∃! T, F.IsAssociated T :=
  ⟨F.semigroup, F.isAssociated, fun _ h => F.associated_unique h F.isAssociated⟩

theorem semigroup_opNorm_le (t : ℝ≥0) : ‖F.semigroup t‖ ≤ 1 :=
  (F.semigroup t).opNorm_le_bound zero_le_one fun x => by simpa using F.semigroup_bound t x

theorem semigroup_selfAdjoint (t : ℝ≥0) : IsSelfAdjoint (F.semigroup t) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (F.semigroup_symm t)

theorem integrableOn_laplace_semigroup {a : ℝ} (ha : 0 < a) (x : V) :
    IntegrableOn (fun t : ℝ => Real.exp (-a*t) • F.semigroup t.toNNReal x) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).mul_const ‖x‖).mono'
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      ((F.semigroup_continuous x).comp continuous_real_toNNReal)).aestronglyMeasurable
  · exact .of_forall fun t => by
      rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (F.semigroup_bound _ _) (Real.exp_pos _).le

/-- The closed Dirichlet form determines exactly one associated sub-Markov semigroup. -/
theorem existsUnique_subMarkov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (G : ClosedForm (Lp ℝ 2 μ) D) (hG : G.IsDirichlet) :
    ∃! T : ℝ≥0 → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      G.IsAssociated T ∧ ∀ t, MapsTo (T t) (unitBox μ) (unitBox μ) :=
  ⟨G.semigroup, ⟨G.isAssociated, fun t _ hf => G.semigroup_subMarkov hG hf t⟩,
    fun _ h => G.associated_unique h.1 G.isAssociated⟩

end ClosedForm
end Ginibre.Dirichlet
