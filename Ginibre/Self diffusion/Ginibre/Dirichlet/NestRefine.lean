import Ginibre.Dirichlet.CommonNest
import Mathlib.MeasureTheory.Measure.Support

/-! Regular compact refinements and continuity of kernel integrals on a
preliminary nest. -/

namespace Ginibre.Dirichlet.ClosedForm

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  {μ : Measure X} (F : ClosedForm (Lp ℝ 2 μ) D)

/-- The support of the restricted measure is contained in the closed level.
Replacing the level by this support preserves its restricted measure and
the capacity of its open complement. -/
theorem support_restrict_closed [SecondCountableTopology X] [OpensMeasurableSpace X]
    {K : Set X} (hK : IsClosed K) :
    let L := (μ.restrict K).support
    L ⊆ K ∧ μ.restrict L = μ.restrict K ∧ F.cap Lᶜ = F.cap Kᶜ := by
  let L := (μ.restrict K).support
  change L ⊆ K ∧ μ.restrict L = μ.restrict K ∧ F.cap Lᶜ = F.cap Kᶜ
  have hL : IsClosed L := Measure.isClosed_support
  have hsub : L ⊆ K := Measure.support_subset_of_isClosed hK (ae_restrict_mem hK.measurableSet)
  have hnull : μ (K \ L) = 0 := by
    rw [sdiff_eq, inter_comm, ← Measure.restrict_apply hL.isOpen_compl.measurableSet]
    exact Measure.measure_compl_support (μ := μ.restrict K)
  have heq : L =ᵐ[μ] K := by
    have hKdiff : ∀ᵐ x ∂μ, x ∉ K \ L :=
      ae_iff.mpr (show μ (K \ L)ᶜᶜ = 0 by simpa only [compl_compl] using hnull)
    filter_upwards [hKdiff] with x hx
    apply propext
    refine ⟨fun hl => hsub hl, fun hk => ?_⟩
    by_contra hnot
    exact hx ⟨hk, hnot⟩
  refine ⟨hsub, Measure.restrict_congr_set heq, ?_⟩
  rw [F.cap_eq_capOpen hL.isOpen_compl, F.cap_eq_capOpen hK.isOpen_compl]
  exact F.capOpen_congr (heq.mono fun _ hx => congrArg Not hx)

/-- Regularizing each level by the support of its restricted measure preserves
the capacity nest and produces measure-regular levels. -/
theorem isCapNest_support_restrict [SecondCountableTopology X] [OpensMeasurableSpace X]
    {K : ℕ → Set X} (hK : F.IsCapNest K) :
    let H (n : ℕ) := (μ.restrict (K n)).support
    F.IsCapNest H ∧ ∀ n, H n ⊆ K n ∧ (μ.restrict (H n)).support = H n := by
  let H (n : ℕ) := (μ.restrict (K n)).support
  have hlevel (n : ℕ) := F.support_restrict_closed (hK.2.1 n)
  refine ⟨⟨?_, fun _ => Measure.isClosed_support, ?_⟩, fun n => ?_⟩
  · exact fun _ _ hnm => Measure.support_mono (Measure.restrict_mono_set μ (hK.1 hnm))
  · exact hK.2.2.congr fun n => (hlevel n).2.2.symm
  · exact ⟨(hlevel n).1, congrArg Measure.support (hlevel n).2.1⟩

/-- Refine the given nest level by level and avoid a polar set, keeping the
specified quasi-continuous versions continuous on every regular compact level. -/
theorem exists_regular_capNest_refinement [CompactSpace X] [SecondCountableTopology X]
    [OpensMeasurableSpace X] (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    {K : ℕ → Set X} (hK : F.IsCapNest K) {A : Set X} (hA : F.cap A = 0)
    {S : Set (X → ℝ)} (hS : S.Countable) (hqc : ∀ f ∈ S, F.QuasiContinuous f) :
    ∃ H : ℕ → Set X, F.IsCapNest H ∧ F.IsENest H ∧
      (∀ n, IsCompact (H n) ∧ (μ.restrict (H n)).support = H n ∧ H n ⊆ K n) ∧
      (⋃ n, H n) ⊆ Aᶜ ∧ ∀ n f, f ∈ S → ContinuousOn f (H n) := by
  let _ : Countable S := hS.to_subtype
  obtain ⟨C, hC, hcont⟩ := F.exists_common_capNest hD (fun f : S => f.val)
    (fun f => hqc f.val f.property)
  obtain ⟨L, hL, hdisj⟩ := F.exists_capNest_of_null hA
  let T (n : ℕ) := (C n ∩ K n) ∩ L n
  have hT : F.IsCapNest T := F.capNest_inter hD (F.capNest_inter hD hC hK) hL
  let H (n : ℕ) := (μ.restrict (T n)).support
  obtain ⟨hH, hlevel⟩ := F.isCapNest_support_restrict hT
  refine ⟨H, hH, F.eNest_of_capNest_of_regularOnCompact hD hreg hH,
    fun n => ⟨(hH.2.1 n).isCompact, (hlevel n).2, fun _ hx => ((hlevel n).1 hx).1.2⟩, ?_, ?_⟩
  · intro x hx ha
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact Set.disjoint_left.mp hdisj ha (mem_iUnion.mpr ⟨n, ((hlevel n).1 hn).2⟩)
  · intro n f hf
    exact (hcont n ⟨f,hf⟩).mono fun _ hx => ((hlevel n).1 hx).1.1

/-- A uniform row bound controls differences of integrals in the sup norm. -/
theorem dist_act_le [CompactSpace X] [OpensMeasurableSpace X]
    (L : Kernel X X) [IsFiniteKernel L] (b c : C(X, ℝ)) (x : X) :
    dist (act L b x) (act L c x) ≤ dist b c * L.bound.toReal := by
  have hinteg (f : C(X, ℝ)) : Integrable f (L x) :=
    (integrable_const ‖f‖).mono' f.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ f.norm_coe_le_norm)
  rw [Real.dist_eq]
  change |(∫ y, b y ∂L x) - ∫ y, c y ∂L x| ≤ _
  rw [← integral_sub (hinteg b) (hinteg c), ← Real.norm_eq_abs]
  have hbound : ∀ᵐ y ∂L x, ‖b y - c y‖ ≤ dist b c := ae_of_all _ fun y => by
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist y
  exact (norm_integral_le_of_norm_le_const hbound).trans
    (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono L.bound_ne_top (L.measure_le_bound x univ)) dist_nonneg)

/-- A finite kernel with continuous integrals on a dense family of continuous
tests has continuous integrals on the same set for every continuous test. -/
theorem continuousOn_act_of_dense [CompactSpace X] [OpensMeasurableSpace X]
    (L : Kernel X X) [IsFiniteKernel L] {B : Set C(X, ℝ)} (hB : Dense B)
    {K : Set X} (hcont : ∀ b ∈ B, ContinuousOn (act L b) K) (b : C(X, ℝ)) :
    ContinuousOn (act L b) K := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hB b)
  have hdist : Tendsto (fun n => dist b (u n) * L.bound.toReal) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := b)).dist hlim).mul_const L.bound.toReal
  have hunif : TendstoUniformlyOn (fun n => act L (u n)) (act L b) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hdist.eventually (gt_mem_nhds hε)] with n hn x hx
    exact (dist_act_le L b (u n) x).trans_lt hn
  exact hunif.continuousOn (Eventually.of_forall (fun n => hcont (u n) (hu n))).frequently

/-- The preliminary levels are regular for their restricted measure, and all
continuous tests have continuous positive-rational transition and rate-one
resolvent integrals on each level. -/
theorem AnalyticKernels.exists_preliminary_nest [CompactSpace X] [SecondCountableTopology X]
    [OpensMeasurableSpace X] [IsFiniteMeasure μ]
    (J : F.AnalyticKernels) (hD : F.IsDirichlet) (hreg : F.RegularOnCompact)
    {B : Set C(X, ℝ)} (hB : B.Countable) (hdense : Dense B) :
    ∃ H : ℕ → Set X, F.IsCapNest H ∧ F.IsENest H ∧
      (∀ n, IsCompact (H n) ∧ (μ.restrict (H n)).support = H n) ∧
      ∀ n (b : C(X, ℝ)),
        ContinuousOn (act (J.r (⟨1, one_pos⟩ : PositiveRate)) b) (H n) ∧
        ∀ q : PositiveRat, ContinuousOn (act (J.p (ratTime q)) b) (H n) := by
  let _ : Countable B := hB.to_subtype
  obtain ⟨C, hC, _, _, hcont⟩ := J.exists_common_compact_eNest F hD hreg
    (fun b : B => (b.val : X → ℝ)) (fun b => b.val.continuous.measurable)
    (fun b => ⟨‖b.val‖, fun x => by simpa [Real.norm_eq_abs] using b.val.norm_coe_le_norm x⟩)
  let H (n : ℕ) := (μ.restrict (C n)).support
  obtain ⟨hH, hlevel⟩ := F.isCapNest_support_restrict hC
  refine ⟨H, hH, F.eNest_of_capNest_of_regularOnCompact hD hreg hH,
    fun n => ⟨(hH.2.1 n).isCompact, (hlevel n).2⟩, fun n b => ⟨?_, ?_⟩⟩
  · apply continuousOn_act_of_dense _ hdense _ b
    intro g hg
    have hr : ratRate ⟨1, one_pos⟩ = (⟨1, one_pos⟩ : PositiveRate) := by simp [ratRate]
    rw [← hr]
    exact ((hcont n ⟨1, one_pos⟩ ⟨g,hg⟩).2).mono (hlevel n).1
  · intro q
    exact continuousOn_act_of_dense _ hdense
      (fun g hg => ((hcont n q ⟨g,hg⟩).1).mono (hlevel n).1) b

end Ginibre.Dirichlet.ClosedForm
