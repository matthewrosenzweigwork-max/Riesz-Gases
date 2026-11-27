import Ginibre.Dyn.GinMarkovProcess

/-! One-sided limits of rational transition tests on realized paths, on one
measurable event of full probability for every start. -/

noncomputable section

namespace Ginibre.Dirichlet.RealizedContinuity

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
open ClosedForm
open CadlagExtension (Paths)
open OrdinaryMarkov (eval constPath measurable_eval)
open Ginibre.Dyn.GinMarkovProcess (Realization)

variable {Z D : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure Z} {G : ClosedForm (Lp ℝ 2 m) D} {J : G.AnalyticKernels}
  {N : Set Z} {reg : KernelRegularity.Data G J N} {S : RationalSkeleton.Skeleton G J reg}
  (R : Realization G J reg S)

/-- The realized good paths starting in the refined set, together with the trap
paths specified by countably many coordinate equalities. -/
def continuityEvent : Set (Paths Z) :=
  (R.goodPaths ∩ eval 0 ⁻¹' R.Y) ∪
    ((eval 0 ⁻¹' R.Y)ᶜ ∩ ⋂ q : ℚ≥0, {w | eval (q : ℝ≥0) w = eval 0 w})

theorem measurableSet_continuityEvent [MeasurableEq Z] :
    MeasurableSet (continuityEvent R) := by
  let : Countable ℚ≥0 := Subtype.val_injective.countable
  have hY := measurable_eval 0 R.borel
  exact (R.goodPaths_borel.inter hY).union (hY.compl.inter
    (MeasurableSet.iInter fun q => measurableSet_eq_fun (measurable_eval (q : ℝ≥0))
      (measurable_eval 0)))

/-- The single continuity event has full probability from every state. -/
theorem ae_mem_continuityEvent [MeasurableEq Z] (x : Z) :
    ∀ᵐ w ∂(R.law x), w ∈ continuityEvent R := by
  let := R.prob
  by_cases hx : x ∈ R.Y
  · have hgood : ∀ᵐ w ∂(R.law x), w ∈ R.goodPaths :=
      ae_iff.mpr ((prob_compl_eq_zero_iff R.goodPaths_borel).mpr (R.goodPaths_mass hx))
    filter_upwards [hgood, R.normal x] with w hw hstart
    exact Or.inl ⟨hw, show eval 0 w ∈ R.Y from hstart.symm ▸ hx⟩
  · rw [R.trap x hx]
    apply (ae_dirac_iff (measurableSet_continuityEvent R)).mpr
    exact Or.inr ⟨hx, mem_iInter.mpr fun _ => rfl⟩

/-- The same event is full under every initial mixture. -/
theorem ae_mem_continuityEvent_bind [MeasurableEq Z] (μ : Measure Z) :
    ∀ᵐ w ∂μ.bind (fun x => R.law x), w ∈ continuityEvent R := by
  apply ae_iff.mpr
  change (μ.bind R.law) (continuityEvent R)ᶜ = 0
  rw [Measure.bind_apply (measurableSet_continuityEvent R).compl R.law.measurable.aemeasurable]
  simp only [show ∀ x, R.law x (continuityEvent R)ᶜ = 0 from
    fun x => ae_iff.mp (ae_mem_continuityEvent R x), lintegral_zero]

omit [MeasurableSpace Z] in
private theorem tendsto_eval_rational (w : Paths Z) (t : ℝ≥0) :
    Tendsto (fun q : ℚ≥0 => eval (q : ℝ≥0) w) (RationalUpcrossings.right t) (𝓝 (eval t w)) :=
  (w.property.isRightContinuous t).tendsto.comp tendsto_comap

/-- Every bounded horizon of a realized good path stays in a single closed
continuity block. The rational containment bound is used at the next integer. -/
theorem goodPaths_contained [T2Space Z] {w : Paths Z} (hw : w ∈ R.goodPaths) (n : ℕ) :
    ∃ k, ∀ t : ℝ≥0, t ≤ n → eval t w ∈ reg.Fk k := by
  obtain ⟨k, hk⟩ := R.contained _ hw (n + 1)
  refine ⟨k, fun t ht => ?_⟩
  let := RationalUpcrossings.right_neBot t
  have hlt : t < ((n + 1 : ℕ) : ℝ≥0) := ht.trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  have hq : ∀ᶠ q : ℚ≥0 in RationalUpcrossings.right t, (q : ℝ≥0) < ↑(n + 1 : ℕ) := by
    exact tendsto_comap (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt))
  exact (reg.compact k).isClosed.mem_of_tendsto (tendsto_eval_rational w t)
    (hq.mono fun q h => hk q (by exact_mod_cast h.le))

private theorem goodPaths_eval_left [T2Space Z] {w : Paths Z} (hw : w ∈ R.goodPaths)
    {t : ℝ≥0} (ht : 0 < t) :
    ∃ z ∈ R.Y, Tendsto (fun s => eval s w) (𝓝[<] t) (𝓝 z) := by
  let trace : CadlagExtension.Raw Z := fun q => eval (q : ℝ≥0) w
  have heq : (fun s => eval s w) = (R.regularize trace).val := by
    funext s
    let := RationalUpcrossings.right_neBot s
    exact tendsto_nhds_unique (tendsto_eval_rational w s) (R.rational_right trace hw s)
  rw [heq]
  exact R.leftIn trace hw t ht

omit [MeasurableSpace Z] in
private theorem eval_eq_initial_of_rational_eq [T2Space Z] {w : Paths Z}
    (hw : ∀ q : ℚ≥0, eval (q : ℝ≥0) w = eval 0 w) (t : ℝ≥0) :
    eval t w = eval 0 w := by
  let := RationalUpcrossings.right_neBot t
  have hconst : (fun q : ℚ≥0 => eval (q : ℝ≥0) w) = fun _ => eval 0 w := funext hw
  exact tendsto_nhds_unique (tendsto_eval_rational w t) (hconst ▸ tendsto_const_nhds)

section Limits

variable [T2Space Z] [BorelSpace Z]

private theorem tendsto_good_act {w : Paths Z} (hw : w ∈ R.goodPaths)
    {t : ℝ≥0} {l : Filter ℝ≥0} [l.NeBot] (hl : l ≤ 𝓝 t) {z : Z} (hz : z ∈ R.Y)
    (h : Tendsto (fun s => eval s w) l (𝓝 z)) (q : ℚ≥0) (b : C(Z, ℝ)) :
    Tendsto (fun s => act (R.transition (q : ℝ≥0)) b (eval s w)) l
      (𝓝 (act (R.transition (q : ℝ≥0)) b z)) := by
  by_cases hq : q = 0
  · subst q
    simp only [NNRat.cast_zero, R.transition_zero, act, Kernel.id_apply,
      integral_dirac' _ _ b.continuous.measurable.stronglyMeasurable]
    exact (b.continuous.tendsto z).comp h
  · obtain ⟨n, hn⟩ := exists_nat_gt t
    obtain ⟨k, hk⟩ := goodPaths_contained R hw n
    have he : ∀ᶠ s in l, eval s w ∈ reg.Fk k :=
      (show ∀ᶠ s in l, s < (n : ℝ≥0) from hl (Iio_mem_nhds hn)).mono fun s hs => hk s hs.le
    have hzK := (reg.compact k).isClosed.mem_of_tendsto h he
    let a : PositiveRat := ⟨q.val, NNRat.coe_pos.mpr (pos_of_ne_zero hq)⟩
    have hc : ContinuousOn (act (J.p (q : ℝ≥0)) b) (reg.Fk k) :=
      ((reg.preCont k b).2 a).mono (reg.refines k)
    have hrow {y : Z} (hy : y ∈ R.Y) :
        act (R.transition (q : ℝ≥0)) b y = act (J.p (q : ℝ≥0)) b y := by
      rw [act, R.transition_apply, R.rational_row y hy q]
      rfl
    rw [hrow hz]
    exact ((hc z hzK).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h, he⟩)).congr'
      (.of_forall fun s => (hrow (R.goodPaths_stays hw s)).symm)

/-- At every real time the scalar observable at a fixed rational lag is
right-continuous on the common event. -/
theorem transition_act_right {w : Paths Z} (hw : w ∈ continuityEvent R)
    (t : ℝ≥0) (q : ℚ≥0) (b : C(Z, ℝ)) :
    Tendsto (fun s => act (R.transition (q : ℝ≥0)) b (eval s w)) (𝓝[>] t)
      (𝓝 (act (R.transition (q : ℝ≥0)) b (eval t w))) := by
  rcases hw with hg | hc
  · exact tendsto_good_act R hg.1 nhdsWithin_le_nhds (R.goodPaths_stays hg.1 t)
      (w.property.isRightContinuous t) q b
  · have he := eval_eq_initial_of_rational_eq (fun q => mem_iInter.mp hc.2 q)
    simp only [he]
    exact tendsto_const_nhds

/-- At positive real times one state gives the left limit of the trajectory
and the left limit of every rational-lag continuous test. At a live start the
state is in the refined good set, and on a trap path it is the initial state. -/
theorem transition_act_left {w : Paths Z} (hw : w ∈ continuityEvent R)
    (t : ℝ≥0) (ht : 0 < t) :
    ∃ z, Tendsto (fun s => eval s w) (𝓝[<] t) (𝓝 z) ∧
      (eval 0 w ∈ R.Y → z ∈ R.Y) ∧ (eval 0 w ∉ R.Y → z = eval 0 w) ∧
      ∀ q : ℚ≥0, ∀ b : C(Z, ℝ),
        Tendsto (fun s => act (R.transition (q : ℝ≥0)) b (eval s w)) (𝓝[<] t)
          (𝓝 (act (R.transition (q : ℝ≥0)) b z)) := by
  rcases hw with hg | hc
  · obtain ⟨z, hz, hlim⟩ := goodPaths_eval_left R hg.1 ht
    let := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    exact ⟨z, hlim, fun _ => hz, fun h => (h hg.2).elim,
      fun q b => tendsto_good_act R hg.1 nhdsWithin_le_nhds hz hlim q b⟩
  · have he := eval_eq_initial_of_rational_eq (fun q => mem_iInter.mp hc.2 q)
    refine ⟨eval 0 w, ?_, id, fun _ => rfl, fun q b => ?_⟩
    all_goals
      simp only [he]
      exact tendsto_const_nhds

end Limits

/-- For each start, continuous test integrals of the derived transition rows
are right-continuous in the real lag. -/
theorem transition_act_lag_right [CompactSpace Z] [BorelSpace Z]
    (y : Z) (t : ℝ≥0) (b : C(Z, ℝ)) :
    Tendsto (fun s => act (R.transition s) b y) (𝓝[>] t)
      (𝓝 (act (R.transition t) b y)) := by
  let := R.prob
  have he (s : ℝ≥0) : act (R.transition s) b y = ∫ w, b (eval s w) ∂(R.law y) := by
    rw [act, R.transition_apply, integral_map (measurable_eval _).aemeasurable
      b.continuous.measurable.aestronglyMeasurable]
  simp only [he]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => ‖b‖)
    (.of_forall fun s => (b.continuous.measurable.comp (measurable_eval s)).aestronglyMeasurable)
    (.of_forall fun _ => .of_forall fun _ => b.norm_coe_le_norm _)
    (integrable_const _)
    (.of_forall fun w => (b.continuous.tendsto _).comp (w.property.isRightContinuous t))

end Ginibre.Dirichlet.RealizedContinuity
