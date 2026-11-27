import Ginibre.Dirichlet.FormSemigroup
import Mathlib.Analysis.Normed.Operator.Extend

/-! # The semigroup in the form norm

The unit-rate variational solution has dense range in the Hilbert form domain.
Its Laplace pairing makes the value semigroup contractive in the form norm on
this range. Extending gives the form-domain semigroup and both strong limits
of Fukushima–Oshima–Takeda, Lemma 1.3.3(iii), at time zero.
-/

noncomputable section

namespace Ginibre.Dirichlet.ClosedForm

open Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace NNReal

variable {V D : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] (F : ClosedForm V D)

private theorem solve_one_inner (x : V) (u : D) :
    ⟪F.solve 1 zero_lt_one x, u⟫ = ⟪x, F.incl u⟫ := by
  rw [F.graph_inner]
  linarith [F.solve_spec 1 zero_lt_one x u]

private theorem solve_one_dense : DenseRange (F.solve 1 zero_lt_one) := by
  have ha : F.solve 1 zero_lt_one = F.incl.adjoint := by
    ext x
    apply ext_inner_right ℝ
    intro u
    rw [F.solve_one_inner, ContinuousLinearMap.adjoint_inner_left]
  have hbot : (F.solve 1 zero_lt_one).rangeᗮ = ⊥ := by
    rw [ContinuousLinearMap.orthogonal_range, ha, ContinuousLinearMap.adjoint_adjoint]
    exact LinearMap.ker_eq_bot.mpr F.injective
  have htop := congrArg (fun K : Submodule ℝ D => Kᗮ) hbot
  rw [Submodule.orthogonal_orthogonal_eq_closure, Submodule.bot_orthogonal_eq_top] at htop
  change Dense (range (F.solve 1 zero_lt_one))
  rw [dense_iff_closure_eq]
  exact congrArg SetLike.coe htop

private theorem act_comm (s t : ℝ≥0) (x : V) :
    F.semigroup s (F.semigroup t x) = F.semigroup t (F.semigroup s x) := by
  change (F.semigroup s * F.semigroup t) x = (F.semigroup t * F.semigroup s) x
  rw [← F.semigroup_add, add_comm, F.semigroup_add]

private theorem half_pairing (s : ℝ≥0) (x : V) :
    ⟪x, F.semigroup s x⟫ = ‖F.semigroup (s/2) x‖ ^ 2 := by
  have hs : s / 2 + s / 2 = s := add_halves s
  calc
    _ = ⟪x, F.semigroup (s/2) (F.semigroup (s/2) x)⟫ := by
      rw [← hs, F.semigroup_add]
      simp [hs]
    _ = _ := by rw [← F.semigroup_symm, real_inner_self_eq_norm_sq]

private abbrev discounted (x : V) (s : ℝ) := Real.exp (-s) • F.semigroup s.toNNReal x

private theorem discounted_int (x : V) : IntegrableOn (F.discounted x) (Ioi 0) := by
  simpa only [discounted, neg_one_mul] using F.integrableOn_laplace_semigroup zero_lt_one x

private theorem discounted_integral (x : V) :
    ∫ s in Ioi (0:ℝ), F.discounted x s = F.resolvent 1 zero_lt_one x := by
  simpa only [discounted, neg_one_mul] using F.laplace_semigroup zero_lt_one x

private theorem solve_norm_integral (x : V) :
    ‖F.solve 1 zero_lt_one x‖ ^ 2 = ∫ s in Ioi (0:ℝ), ⟪x, F.discounted x s⟫ := by
  rw [integral_inner (F.discounted_int x), F.discounted_integral,
    ← real_inner_self_eq_norm_sq, F.solve_one_inner]
  rfl

private theorem solve_semigroup_bound (t : ℝ≥0) (x : V) :
    ‖F.solve 1 zero_lt_one (F.semigroup t x)‖ ≤ ‖F.solve 1 zero_lt_one x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [F.solve_norm_integral, F.solve_norm_integral]
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun s => by
      simp only [discounted, real_inner_smul_right, F.half_pairing]
      positivity
  · exact (F.discounted_int x).const_inner x
  · exact ae_of_all _ fun s => by
      simp only [discounted, real_inner_smul_right, F.half_pairing]
      rw [F.act_comm (s.toNNReal/2) t]
      gcongr
      exact F.semigroup_bound t _

/-- The value semigroup extended in the Hilbert norm of the form domain. -/
def domainSemigroup (t : ℝ≥0) : D →L[ℝ] D :=
  ((F.solve 1 zero_lt_one).comp (F.semigroup t)).toLinearMap.extendOfNorm
    (F.solve 1 zero_lt_one).toLinearMap

theorem domainSemigroup_solve (t : ℝ≥0) (x : V) :
    F.domainSemigroup t (F.solve 1 zero_lt_one x) = F.solve 1 zero_lt_one (F.semigroup t x) :=
  LinearMap.extendOfNorm_eq F.solve_one_dense
    ⟨(1 : ℝ), fun y => by
      change ‖F.solve 1 zero_lt_one (F.semigroup t y)‖ ≤ 1 * ‖F.solve 1 zero_lt_one y‖
      simpa only [one_mul] using F.solve_semigroup_bound t y⟩ x

theorem domainSemigroup_bound (t : ℝ≥0) (u : D) : ‖F.domainSemigroup t u‖ ≤ ‖u‖ := by
  refine F.solve_one_dense.induction_on (p := fun v => ‖F.domainSemigroup t v‖ ≤ ‖v‖) u
    (isClosed_le (by fun_prop) continuous_norm) ?_
  intro x
  rw [F.domainSemigroup_solve]
  exact F.solve_semigroup_bound t x

private theorem commute_unit_resolvent (t : ℝ≥0) (x : V) :
    F.semigroup t (F.resolvent 1 zero_lt_one x) = F.resolvent 1 zero_lt_one (F.semigroup t x) := by
  rw [← F.discounted_integral, ← (F.semigroup t).integral_comp_comm (F.discounted_int x),
    ← F.discounted_integral]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [discounted, map_smul, F.act_comm t s.toNNReal]

theorem incl_domainSemigroup (t : ℝ≥0) (u : D) :
    F.incl (F.domainSemigroup t u) = F.semigroup t (F.incl u) := by
  refine F.solve_one_dense.induction_on
    (p := fun v => F.incl (F.domainSemigroup t v) = F.semigroup t (F.incl v)) u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  rw [F.domainSemigroup_solve]
  exact (F.commute_unit_resolvent t x).symm

theorem incl_comp_domainSemigroup (t : ℝ≥0) :
    F.incl.comp (F.domainSemigroup t) = (F.semigroup t).comp F.incl :=
  ContinuousLinearMap.ext (F.incl_domainSemigroup t)

theorem domainSemigroup_zero : F.domainSemigroup 0 = 1 := by
  ext u
  apply F.injective
  simp [F.incl_domainSemigroup, F.semigroup_zero]

theorem domainSemigroup_add (s t : ℝ≥0) :
    F.domainSemigroup (s+t) = F.domainSemigroup s * F.domainSemigroup t := by
  ext u
  apply F.injective
  change F.incl (F.domainSemigroup (s+t) u) = F.incl (F.domainSemigroup s (F.domainSemigroup t u))
  simp only [F.incl_domainSemigroup, F.semigroup_add, mul_apply_eq_comp]

theorem domainSemigroup_continuous (u : D) : Continuous (fun t => F.domainSemigroup t u) := by
  have hdist (t : ℝ≥0) (v w : D) : dist (F.domainSemigroup t v) (F.domainSemigroup t w) ≤ dist v w := by
    simpa only [dist_eq_norm, ← map_sub] using F.domainSemigroup_bound t (v-w)
  rw [Metric.continuous_iff]
  intro s ε hε
  obtain ⟨x,hx⟩ := F.solve_one_dense.exists_dist_lt u (ε := ε/3) (by positivity)
  let z := F.solve 1 zero_lt_one x
  have hc : Continuous (fun t => F.domainSemigroup t z) := by
    simpa only [z, F.domainSemigroup_solve, Function.comp_def] using
      (F.solve 1 zero_lt_one).continuous.comp (F.semigroup_continuous x)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuous_iff.mp hc s (ε/3) (by positivity)
  refine ⟨δ,hδ,fun t ht => ?_⟩
  have h := dist_triangle4 (F.domainSemigroup t u) (F.domainSemigroup t z)
    (F.domainSemigroup s z) (F.domainSemigroup s u)
  change dist u z < ε/3 at hx
  linarith [hd t ht, hdist t u z, hdist s z u, dist_comm u z]

theorem domainSemigroup_tendsto_zero (u : D) :
    Tendsto (fun t : ℝ => F.domainSemigroup t.toNNReal u) (𝓝[>] 0) (𝓝 u) := by
  simpa [Function.comp_def, F.domainSemigroup_zero] using
    ((F.domainSemigroup_continuous u).comp continuous_real_toNNReal).continuousAt
      (x := (0:ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds

/-- Splitting the unit-rate Laplace transform at a nonnegative time. -/
theorem resolvent_one_sub_discounted (x : V) {t : ℝ} (ht : 0 ≤ t) :
    F.resolvent 1 zero_lt_one x -
      Real.exp (-t) • F.resolvent 1 zero_lt_one (F.semigroup t.toNNReal x) =
    ∫ s in (0:ℝ)..t, Real.exp (-s) • F.semigroup s.toNNReal x := by
  have htail := (measurePreserving_add_right (volume : Measure ℝ) t).setIntegral_preimage_emb
    (MeasurableEquiv.addRight t).measurableEmbedding (F.discounted x) (Ioi t)
  have hpre : (fun s : ℝ => s+t) ⁻¹' Ioi t = Ioi 0 := by ext s; simp
  change (∫ s in (fun r : ℝ => r+t) ⁻¹' Ioi t, F.discounted x (s+t)) = _ at htail
  rw [hpre] at htail
  have hshift : Real.exp (-t) • F.resolvent 1 zero_lt_one (F.semigroup t.toNNReal x) =
      ∫ s in Ioi t, F.discounted x s := by
    rw [← F.discounted_integral, ← integral_smul, ← htail]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    simp only [discounted, neg_add, Real.exp_add, smul_smul, Real.toNNReal_add hs.le ht,
      F.semigroup_add, mul_apply_eq_comp]
    rw [mul_comm]
  have hsplit := intervalIntegral.integral_interval_add_Ioi (F.discounted_int x)
    ((F.discounted_int x).mono_set (Ioi_subset_Ioi ht))
  rw [hshift, ← F.discounted_integral, ← hsplit, add_sub_cancel_right]

private theorem continuous_discounted_domain (u : D) :
    Continuous (fun s : ℝ => Real.exp (-s) • F.domainSemigroup s.toNNReal u) :=
  (Real.continuous_exp.comp continuous_neg).smul
    ((F.domainSemigroup_continuous u).comp continuous_real_toNNReal)

/-- The discounted resolvent secant is a Bochner average in the form domain. -/
theorem form_secant_eq_average (u : D) {t : ℝ} (ht : 0 < t) :
    t⁻¹ • (F.solve 1 zero_lt_one (F.incl u) -
      Real.exp (-t) • F.solve 1 zero_lt_one (F.semigroup t.toNNReal (F.incl u))) =
    t⁻¹ • ∫ s in (0:ℝ)..t, Real.exp (-s) • F.domainSemigroup s.toNNReal u := by
  congr 1
  apply F.injective
  rw [map_sub, map_smul, ← F.incl.intervalIntegral_comp_comm
    ((F.continuous_discounted_domain u).intervalIntegrable _ _)]
  simpa only [map_smul, F.incl_domainSemigroup, resolvent, ContinuousLinearMap.comp_apply] using
    F.resolvent_one_sub_discounted (F.incl u) ht.le

/-- The common-time secant tends to its input in the form norm from the right. -/
theorem form_secant_tendsto (u : D) :
    Tendsto (fun t : ℝ => t⁻¹ • (F.solve 1 zero_lt_one (F.incl u) -
      Real.exp (-t) • F.solve 1 zero_lt_one (F.semigroup t.toNNReal (F.incl u))))
      (𝓝[>] 0) (𝓝 u) := by
  let f := fun s : ℝ => Real.exp (-s) • F.domainSemigroup s.toNNReal u
  have hc : Continuous f := F.continuous_discounted_domain u
  have hd : HasDerivAt (fun t : ℝ => ∫ s in (0:ℝ)..t, f s) (f 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hav : Tendsto (fun t : ℝ => t⁻¹ • ∫ s in (0:ℝ)..t, f s) (𝓝[>] 0) (𝓝 u) := by
    simpa [f, F.domainSemigroup_zero] using hd.tendsto_slope_zero_right
  apply hav.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (F.form_secant_eq_average u ht).symm

end Ginibre.Dirichlet.ClosedForm
