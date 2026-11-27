import Ginibre.Dyn.GinMarkovProcess
import Ginibre.Dirichlet.SemigroupSmoothing
import Ginibre.Dirichlet.FormDomainSemigroup

/-! Proper association on the retained compact realization. -/

noncomputable section

namespace Ginibre.Dirichlet.ProperAssociation

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal NNReal MeasureTheory
open ClosedForm RationalUpcrossings
open CadlagExtension (Paths)
open OrdinaryMarkov (eval measurable_eval)
open Ginibre.Dyn.GinMarkovProcess (Realization)

-- Use the fixed-operator monotone class argument for the already specified kernel.
open private Ginibre.Dirichlet.ClosedForm.isQRep_of_pointwise_limit
  Ginibre.Dirichlet.ClosedForm.representsTest_of_bounded_tendsto
  Ginibre.Dirichlet.ClosedForm.representsTest_oneOn
  Ginibre.Dirichlet.ClosedForm.representsTest_simple
  from Ginibre.Dirichlet.QCOperatorKernel

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
  {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {m : Measure Z} {G : ClosedForm (Lp ℝ 2 m) D} {J : G.AnalyticKernels} {N : Set Z}
  {reg : KernelRegularity.Data G J N} {S : RationalSkeleton.Skeleton G J reg}
  (R : Realization G J reg S)

private theorem rational_representsQC [OpensMeasurableSpace Z] (hD : G.IsDirichlet)
    {q : ℚ≥0} (hq : 0 < q) :
    G.RepresentsQC (G.semigroup (q : ℝ≥0)) (R.transition (q : ℝ≥0)) := by
  intro f hf hb hLp
  have rep := J.p_rep (q : ℝ≥0) (NNRat.cast_pos.mpr hq) f hf hb hLp
  apply IsQRep.congr_of_cap_eq_zero G hD R.fullCap rep (measurable_act _ hf)
  intro x hx
  have hrow := (R.transition_apply x (q : ℝ≥0)).trans (R.rational_row x (by simpa using hx) q)
  rw [act, act, hrow]

private theorem exists_rational_approach (t : ℝ≥0) :
    ∃ q : ℕ → ℚ≥0, Tendsto q atTop (right t) ∧ ∀ n, t < (q n : ℝ≥0) := by
  have := right_neBot t
  have : (right t).IsCountablyGenerated := by unfold right; infer_instance
  obtain ⟨r, hr⟩ := (right t).exists_seq_tendsto
  have hev : ∀ᶠ p : ℚ≥0 in right t, (p : ℝ≥0) ∈ Ioo t (t + 1) :=
    ((nhdsGT_basis t).comap (fun p : ℚ≥0 => (p : ℝ≥0))).mem_of_mem (lt_add_one t)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hr.eventually hev)
  exact ⟨fun n => r (n + k), hr.comp (tendsto_add_atTop_nat k), fun n => (hk _ (by omega)).1⟩

private theorem tendsto_transition_act [CompactSpace Z] [OpensMeasurableSpace Z]
    {t : ℝ≥0} {q : ℕ → ℚ≥0} (hq : Tendsto q atTop (right t)) (b : C(Z, ℝ)) (x : Z) :
    Tendsto (fun n => act (R.transition (q n : ℝ≥0)) b x) atTop
      (𝓝 (act (R.transition t) b x)) := by
  let _ := R.prob
  have he (s : ℝ≥0) : act (R.transition s) b x = ∫ w, b (eval s w) ∂(R.law x) := by
    rw [act, R.transition_apply, integral_map (measurable_eval _).aemeasurable
      b.continuous.measurable.aestronglyMeasurable]
  simp only [he]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖b‖)
    (fun _ => (b.continuous.measurable.comp (measurable_eval _)).aestronglyMeasurable)
    (integrable_const _)
  · exact fun _ => .of_forall fun _ => b.norm_coe_le_norm _
  · apply Eventually.of_forall
    intro w
    have htime : Tendsto (fun n => (q n : ℝ≥0)) atTop (𝓝[>] t) := tendsto_comap.comp hq
    exact b.continuous.continuousAt.tendsto.comp
      ((w.property.isRightContinuous t).tendsto.comp htime)

private theorem continuous_rep [CompactSpace Z] [BorelSpace Z] [IsFiniteMeasure m]
    (hD : G.IsDirichlet) (hreg : G.RegularOnCompact) {t : ℝ≥0} (ht : 0 < t)
    (U : Lp ℝ 2 m →L[ℝ] D) (hU : G.incl.comp U = G.semigroup t) (b : C(Z, ℝ)) :
    G.IsQRep (G.incl (U (ContinuousMap.toLp 2 m ℝ b))) (act (R.transition t) b) := by
  obtain ⟨q, hq, htq⟩ := exists_rational_approach t
  let v := ContinuousMap.toLp 2 m ℝ b
  let u := U v
  let uSeq (n : ℕ) := G.domainSemigroup ((q n : ℝ≥0) - t) u
  have huIn : G.incl u = G.semigroup t v :=
    congrArg (fun L : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m => L v) hU
  have hcast : Tendsto (fun n => (q n : ℝ≥0)) atTop (𝓝[>] t) := tendsto_comap.comp hq
  have hd : Tendsto (fun n => (q n : ℝ≥0) - t) atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    have hreal : Tendsto (fun n => ((q n : ℝ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) :=
      NNReal.continuous_coe.continuousAt.tendsto.comp (hcast.mono_right nhdsWithin_le_nhds)
    have hs : Tendsto (fun n => ((q n : ℝ≥0) : ℝ) - (t : ℝ)) atTop (𝓝 0) := by
      simpa only [sub_self] using hreal.sub (tendsto_const_nhds (x := (t : ℝ)))
    exact hs.congr fun n => (NNReal.coe_sub (htq n).le).symm
  have hu : Tendsto uSeq atTop (𝓝 u) := by
    simpa only [uSeq, Function.comp_def, G.domainSemigroup_zero, one_apply_eq_self] using
      (G.domainSemigroup_continuous u).continuousAt.tendsto.comp hd
  have hrep (n : ℕ) :
      G.IsQRep (G.incl (uSeq n)) (act (R.transition (q n : ℝ≥0)) b) := by
    have he : G.incl (uSeq n) = G.semigroup (q n : ℝ≥0) v := by
      change G.incl (G.domainSemigroup ((q n : ℝ≥0) - t) u) = _
      rw [G.incl_domainSemigroup, huIn, ← mul_apply_eq_comp, ← G.semigroup_add,
        tsub_add_cancel_of_le (htq n).le]
    have hpos : 0 < q n := NNRat.cast_pos.mp (ht.trans (htq n))
    have hm : Measurable b := b.continuous.measurable
    have hLp : MemLp (b : Z → ℝ) 2 m :=
      MemLp.of_bound hm.aestronglyMeasurable ‖b‖ (.of_forall b.norm_coe_le_norm)
    have hv : hLp.toLp b = v :=
      Lp.ext (hLp.coeFn_toLp.trans (ContinuousMap.coeFn_toLp (p := 2) m (𝕜 := ℝ) b).symm)
    rw [he, ← hv]
    exact rational_representsQC R hD hpos b hm ⟨‖b‖, b.norm_coe_le_norm⟩ hLp
  exact G.isQRep_of_pointwise_limit hD hreg hu hrep
    (measurable_act _ b.continuous.measurable) (tendsto_transition_act R hq b)

/-- At every positive time the actual evaluation kernel of the retained realization
gives a Borel quasi-continuous representative on every bounded Borel test. -/
theorem transition_representsQC [CompactSpace Z] [BorelSpace Z] [MetrizableSpace Z]
    [IsFiniteMeasure m] (hD : G.IsDirichlet) (hreg : G.RegularOnCompact)
    (t : ℝ≥0) (ht : 0 < t) : G.RepresentsQC (G.semigroup t) (R.transition t) := by
  obtain ⟨U, hU, _⟩ := G.semigroup_smoothing t ht
  have hc := continuous_rep R hD hreg ht U hU
  intro f hf ⟨C, hC⟩
  let s : Set ℝ := range f ∪ {0}
  have h0 : (0 : ℝ) ∈ s := Or.inr rfl
  let fSeq (n : ℕ) := SimpleFunc.approxOn f hf s 0 h0 n
  rw [← hU]
  exact G.representsTest_of_bounded_tendsto hD hreg (U := U) (K := R.transition t)
    (f := fun n => fSeq n) (fun n => (fSeq n).measurable) hf (C + C)
    (fun n x => (SimpleFunc.norm_approxOn_zero_le hf h0 x n).trans (add_le_add (hC x) (hC x)))
    (fun x => SimpleFunc.tendsto_approxOn hf h0 (subset_closure (Or.inl (mem_range_self x))))
    (fun n => G.representsTest_simple hD
      (fun _ hs => G.representsTest_oneOn hD hreg hc hs) (fSeq n))

/-- Symmetry of the actual evaluation kernels at every nonnegative real time. -/
theorem transition_symmetric [IsFiniteMeasure m] (hJ : J.StrictLaws G N) (t : ℝ≥0) :
    (m ⊗ₘ R.transition t).map Prod.swap = m ⊗ₘ R.transition t := by
  have he : m ⊗ₘ R.transition t = m ⊗ₘ J.p t :=
    Measure.compProd_congr ((R.fixed_real t).mono fun x hx => (R.transition_apply x t).trans hx)
  rw [he, hJ.symmetric_p t]

/-- At each fixed positive time, all Borel tests share one polar exception for row equality. -/
theorem transition_eq_analytic_qe [CompactSpace Z] [BorelSpace Z] [MetrizableSpace Z]
    [SecondCountableTopology Z] [IsFiniteMeasure m] (hD : G.IsDirichlet)
    (hreg : G.RegularOnCompact) (t : ℝ≥0) (ht : 0 < t) :
    ∃ A : Set Z, MeasurableSet A ∧ G.cap A = 0 ∧ ∀ x ∉ A, R.transition t x = J.p t x :=
  G.representsQC_unique hD (transition_representsQC R hD hreg t ht) (J.p_rep t ht)

end Ginibre.Dirichlet.ProperAssociation
