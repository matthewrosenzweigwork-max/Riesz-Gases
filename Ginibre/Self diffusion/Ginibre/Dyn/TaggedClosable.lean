import Ginibre.Dyn.MarkedCutoffClose
import Ginibre.Dyn.TaggedDense
import Ginibre.Dyn.VanSup

/-! The ordinary one-mark laboratory graph is closable at the Ginibre law. -/

namespace Ginibre.Dyn.TaggedClosable

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open Ginibre.ConfSpace Ginibre.Dyn.TaggedCore Ginibre.Dyn.MarkedSectorLift
open Ginibre.Dyn.MarkedCutoffClose Ginibre.Dyn.SectorLift Ginibre.Dyn.UnmarkedCore
open scoped ENNReal

noncomputable section

def OrderedCutoffs : Prop :=
  ∀ (R : ℕ+) (n : ℕ), ∃ P : ℕ → FiniteMeasure Conf,
    Monotone (fun k => (P k : Measure Conf)) ∧
    Tendsto P atTop (𝓝 (VanQG.sectorLaw mu R (n + 1))) ∧
    (∀ k, (P k : Measure Conf) ≤ mu.restrict (sectorSet (qgBall R) (n + 1)) ∧
      CutoffComparable (P k : Measure Conf) (qgBall R) Metric.isOpen_ball (n + 1)) ∧
    ∀ A, MeasurableSet A →
      (VanQG.sectorLaw mu R (n + 1) : Measure Conf) A = ⨆ k, (P k : Measure Conf) A

theorem orderedCutoffs_ginInf : OrderedCutoffs := by
  intro R n
  let m := n + 1
  obtain ⟨P, hmono, hlim, hP, hsup⟩ := VanQG.ginInf_orderedCutoffsAt_sup R m
  refine ⟨P, hmono, hlim, fun k => ⟨(hP k).1, ?_⟩, hsup⟩
  obtain ⟨hlo, hhi⟩ := (hP k).2
  have hl := VanQG.lowerConstant_pos R m k
  obtain ⟨hlz, huz⟩ := VanQG.orderedConstant_mass_bounds R m k
  let l := QGAssemble.lowerConstant R m k
  let u := QGAssemble.upperConstant R m k
  let J := windowJoint (P k : Measure Conf) (qgBall R) m
  let _ : Fact (MeasurableSet (qgBall R)) := ⟨Metric.isOpen_ball.measurableSet⟩
  let _ : IsFiniteMeasure J := isFiniteMeasure_windowJoint _ _ _
  let W := windowReference (qgBall R) m
  let _ : IsFiniteMeasure W := (QGAssemble.reference R m).2
  have hW : W univ ≠ 0 := by
    intro h0
    have hz : (1 : ℝ≥0∞) ≤ ENNReal.ofReal u * W univ := huz
    rw [h0, mul_zero] at hz
    exact absurd hz (by simp)
  have hlu : l ≤ u :=
    (ENNReal.ofReal_le_ofReal_iff (VanQG.upperConstant_pos R m k).le).1
      ((ENNReal.mul_le_mul_iff_right hW (measure_ne_top W univ)).1
        (by simpa only [mul_comm (W univ)] using hlz.trans huz))
  have hF := QGAssemble.ae_condKernel_comparable J W (ENNReal.ofReal_le_ofReal hlu)
    ENNReal.ofReal_ne_top hlo hhi
  show ∀ᵐ a ∂J.fst, _
  filter_upwards [hF] with a ha
  let c := max l⁻¹ u
  have hc : 0 < c := (inv_pos.mpr hl).trans_le (le_max_left _ _)
  refine ⟨c, hc, ?_, ?_⟩
  · have hinv : c⁻¹ ≤ l := by
      simpa using inv_anti₀ (inv_pos.mpr hl) (le_max_left l⁻¹ u)
    exact (by gcongr : ENNReal.ofReal c⁻¹ • W ≤ ENNReal.ofReal l • W).trans ha.1
  · exact ha.2.trans (by gcongr; exact le_max_right l⁻¹ u)

/-- First identity (M): passage through the ordered cutoffs within a fixed sector. -/
theorem windowIntegral_sector_eq_iSup_cutoff {P : ℕ → FiniteMeasure Conf} {R : ℕ+} {m : ℕ}
    (hmono : Monotone (fun k => (P k : Measure Conf)))
    (hsup : ∀ A, MeasurableSet A →
      (VanQG.sectorLaw mu R m : Measure Conf) A = ⨆ k, (P k : Measure Conf) A)
    {H₀ : Lab → ℝ≥0∞} {H₁ : PointedLab → ℝ≥0∞} (h₀ : Measurable H₀) (h₁ : Measurable H₁) :
    windowIntegral (mu.restrict (sectorSet (qgBall R) m)) (qgBall R) H₀ H₁ =
      ⨆ k, windowIntegral (P k : Measure Conf) (qgBall R) H₀ H₁ := by
  have hB : MeasurableSet (qgBall R) := Metric.isOpen_ball.measurableSet
  simp only [windowIntegral_eq_lintegral _ hB h₀ h₁]
  exact MonoClose.lintegral_eq_iSup_of_monotone_measure hmono hsup
    ((measurable_gammaWindowIntegrand hB h₀).add (measurable_gammaSharpWindowIntegrand hB h₁))

/-- Second identity (M): sum over the positive-count sectors of a bounded window. -/
theorem windowIntegral_eq_tsum_sectors {P : Measure Conf} [SFinite P] {B : Set ℂ}
    (hB : MeasurableSet B) (hbounded : Bornology.IsBounded B)
    {H₀ : Lab → ℝ≥0∞} {H₁ : PointedLab → ℝ≥0∞} (h₀ : Measurable H₀) (h₁ : Measurable H₁) :
    windowIntegral P B H₀ H₁ =
      ∑' n : ℕ, windowIntegral (P.restrict (sectorSet B (n + 1))) B H₀ H₁ := by
  let A (m : ℕ) := sectorSet B m
  have hA (m : ℕ) : MeasurableSet (A m) := measurableSet_sectorSet hB m
  have hcover : (⋃ m, A m) = univ := by
    ext ξ
    rw [Set.mem_iUnion]
    simp only [Set.mem_univ, iff_true]
    obtain ⟨m, hm⟩ := ξ.count_nat B hB hbounded
    exact ⟨m, hm⟩
  have hsep : Pairwise (Disjoint on A) := by
    intro m n hne
    refine Set.disjoint_left.2 fun ξ hm hn => hne ?_
    exact_mod_cast (hm.symm.trans hn : (m : ℝ≥0∞) = n)
  have hall : windowIntegral P B H₀ H₁ =
      ∑' m : ℕ, windowIntegral (P.restrict (A m)) B H₀ H₁ := by
    simp only [windowIntegral_eq_lintegral _ hB h₀ h₁]
    conv_lhs => rw [← Measure.restrict_univ (μ := P), ← hcover, lintegral_iUnion hA hsep]
  have hsupport : (P.restrict (A 0)) (A 0)ᶜ = 0 := by
    rw [Measure.restrict_apply (hA 0).compl, compl_inter_self, measure_empty]
  have hz : windowIntegral (P.restrict (A 0)) B H₀ H₁ = 0 := by
    rw [windowIntegral, gammaWindow_zero_sector hB hsupport,
      gammaSharpWindow_zero_sector hB hsupport, lintegral_zero_measure, lintegral_zero_measure,
      zero_add]
  rw [hall, tsum_eq_zero_add' ENNReal.summable, hz, zero_add]

private def windowRadius (b : ℕ) : ℕ+ := ⟨b + 1, Nat.succ_pos b⟩

/-- Third identity (M): the tag and the differentiated remainder point exhaust their windows. -/
theorem markedIntegral_eq_iSup_windows {P : Measure Conf}
    (H₀ : Lab → ℝ≥0∞) (H₁ : PointedLab → ℝ≥0∞) :
    (∫⁻ q, H₀ q ∂gamma P) + (∫⁻ q, H₁ q ∂gammaSharp P) =
      ⨆ b : ℕ, windowIntegral P (qgBall ⟨b + 1, Nat.succ_pos b⟩) H₀ H₁ := by
  let B (b : ℕ) := qgBall (windowRadius b)
  have hBmono : Monotone B := by
    intro b c h
    apply Metric.ball_subset_ball
    change ((b + 1 : ℕ) : ℝ) ≤ ((c + 1 : ℕ) : ℝ)
    exact_mod_cast Nat.succ_le_succ h
  have hBcover (x : ℂ) : ∃ b, x ∈ B b := by
    obtain ⟨b, hb⟩ := exists_nat_gt (dist x (0 : ℂ))
    refine ⟨b, hb.trans_le ?_⟩
    exact_mod_cast Nat.le_succ b
  have htag : Monotone (fun b => tagWindow (B b)) :=
    fun _ _ h _ hq => hBmono h hq
  have hpoint : Monotone (fun b => pointWindow (B b)) :=
    fun _ _ h _ hq => ⟨hBmono h hq.1, hBmono h hq.2⟩
  have htagCover : (⋃ b, tagWindow (B b)) = univ := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact hBcover q.1
  have hpointCover : (⋃ b, pointWindow (B b)) = univ := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨b, hb⟩ := hBcover q.1.1
    obtain ⟨c, hc⟩ := hBcover q.2
    exact ⟨max b c, hBmono (le_max_left b c) hb, hBmono (le_max_right b c) hc⟩
  have ht : (∫⁻ q, H₀ q ∂gamma P) = ⨆ b, ∫⁻ q, H₀ q ∂gammaWindow P (B b) := by
    conv_lhs => rw [← Measure.restrict_univ (μ := gamma P), ← htagCover,
      setLIntegral_iUnion_of_directed H₀ htag.directed_le]
    rfl
  have hp : (∫⁻ q, H₁ q ∂gammaSharp P) = ⨆ b, ∫⁻ q, H₁ q ∂gammaSharpWindow P (B b) := by
    conv_lhs => rw [← Measure.restrict_univ (μ := gammaSharp P), ← hpointCover,
      setLIntegral_iUnion_of_directed H₁ hpoint.directed_le]
    rfl
  rw [ht, hp]
  exact ENNReal.iSup_add_iSup_of_monotone
    (fun _ _ h => lintegral_mono' (Measure.restrict_mono (htag h) le_rfl) le_rfl)
    (fun _ _ h => lintegral_mono' (Measure.restrict_mono (hpoint h) le_rfl) le_rfl)

private theorem labGradient_limit_eq_zero (ordered : OrderedCutoffs) (f : ℕ → LabD0)
    (hv : Tendsto (fun n => value (f n)) atTop (𝓝 0)) (G : LabK)
    (hG : Tendsto (fun n => (tagClass (f n), otherClass (f n))) atTop (𝓝 G)) : G = 0 := by
  let H₀ (q : Lab) : ℝ≥0∞ := ‖G.1 q‖ₑ ^ (2 : ℕ)
  let H₁ (q : PointedLab) : ℝ≥0∞ := ‖G.2 q‖ₑ ^ (2 : ℕ)
  have h₀ : Measurable H₀ := (Lp.stronglyMeasurable G.1).measurable.enorm.pow_const 2
  have h₁ : Measurable H₁ := (Lp.stronglyMeasurable G.2).measurable.enorm.pow_const 2
  have hsector (R : ℕ+) (n : ℕ) :
      windowIntegral (mu.restrict (sectorSet (qgBall R) (n + 1))) (qgBall R) H₀ H₁ = 0 := by
    obtain ⟨P, hmono, _, hk, hsup⟩ := ordered R n
    rw [windowIntegral_sector_eq_iSup_cutoff hmono hsup h₀ h₁]
    apply le_antisymm (iSup_le fun k => ?_) bot_le
    have hS : MeasurableSet (sectorSet (qgBall R) (n + 1)) :=
      measurableSet_sectorSet Metric.isOpen_ball.measurableSet _
    have hs : (P k : Measure Conf) (sectorSet (qgBall R) (n + 1))ᶜ = 0 := by
      apply le_antisymm ((hk k).1 _ |>.trans_eq _) bot_le
      rw [Measure.restrict_apply hS.compl, compl_inter_self, measure_empty]
      rfl
    obtain ⟨ht, ho⟩ := tagged_cutoff_limit_zero ((hk k).1.trans Measure.restrict_le_self)
      Metric.isOpen_ball hs (hk k).2 f hv G hG
    have ht₀ : (∫⁻ q, H₀ q ∂gammaWindow (P k : Measure Conf) (qgBall R)) = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ht] with q hq
      simp [H₀, hq]
    have ht₁ : (∫⁻ q, H₁ q ∂gammaSharpWindow (P k : Measure Conf) (qgBall R)) = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ho] with q hq
      simp [H₁, hq]
    simp [windowIntegral, ht₀, ht₁]
  have hwindow (R : ℕ+) : windowIntegral mu (qgBall R) H₀ H₁ = 0 := by
    rw [windowIntegral_eq_tsum_sectors (B := qgBall R) Metric.isOpen_ball.measurableSet
      Metric.isBounded_ball h₀ h₁]
    simp [hsector]
  have hfull : (∫⁻ q, H₀ q ∂Γ) + (∫⁻ q, H₁ q ∂Γsharp) = 0 := by
    rw [← gamma_mu, markedIntegral_eq_iSup_windows]
    exact le_antisymm (iSup_le fun b => (hwindow ⟨b + 1, Nat.succ_pos b⟩).le) bot_le
  obtain ⟨ht, ho⟩ := add_eq_zero.mp hfull
  refine Prod.ext (Lp.eq_zero_iff_ae_eq_zero.2 ?_) (Lp.eq_zero_iff_ae_eq_zero.2 ?_)
  · filter_upwards [(lintegral_eq_zero_iff h₀).1 ht] with q hq
    simpa [H₀] using hq
  · filter_upwards [(lintegral_eq_zero_iff h₁).1 ho] with q hq
    simpa [H₁] using hq

private theorem vertical_eq_zero (ordered : OrderedCutoffs) {G : LabK}
    (hG : ((0 : LabH), G) ∈ labGraph.topologicalClosure) : G = 0 := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.1 hG
  have hex (n : ℕ) : ∃ v : LabD0, graphMap v = u n := LinearMap.mem_range.1 (hu n)
  choose f hf using hex
  have he : graphMap ∘ f = u := funext hf
  rw [← he] at ht
  exact labGradient_limit_eq_zero ordered f ((continuous_fst.tendsto _).comp ht) G
    ((continuous_snd.tendsto _).comp ht)

private theorem graph_pins (ordered : OrderedCutoffs) :
    labGraph.toLinearPMap.graph = labGraph ∧
      labGraph.topologicalClosure.toLinearPMap.graph = labGraph.topologicalClosure := by
  have hV (x : LabH × LabK) (hx : x ∈ labGraph.topologicalClosure)
      (h0 : x.1 = 0) : x.2 = 0 :=
    vertical_eq_zero ordered (by simpa only [← h0, Prod.eta] using hx)
  exact ⟨Submodule.toLinearPMap_graph_eq _ (fun x hx =>
    hV x (Submodule.le_topologicalClosure _ hx)), Submodule.toLinearPMap_graph_eq _ hV⟩

theorem tagged_closable_pinned_of_orderedCutoffs (ordered : OrderedCutoffs) :
    TaggedClosablePinned := by
  obtain ⟨hraw, hclosed⟩ := graph_pins ordered
  refine ⟨hraw, ⟨labGraph.topologicalClosure.toLinearPMap, ?_⟩, fun _ hG =>
    vertical_eq_zero ordered hG⟩
  rw [hraw, hclosed]

theorem ginInf_tagged_closable_pinned : TaggedClosablePinned :=
  tagged_closable_pinned_of_orderedCutoffs orderedCutoffs_ginInf

theorem ginInf_tagged_closure_graph :
    labGraph.topologicalClosure.toLinearPMap.graph = labGraph.topologicalClosure ∧
      labGraph.toLinearPMap.closure.graph = labGraph.topologicalClosure := by
  obtain ⟨hraw, hclosable, _⟩ := ginInf_tagged_closable_pinned
  have h := hclosable.graph_closure_eq_closure_graph
  rw [hraw] at h
  exact ⟨(graph_pins orderedCutoffs_ginInf).2, h.symm⟩

theorem labGraph_eq : TaggedDense.labGraph = TaggedCore.labGraph := rfl

theorem tagged_core_dense : Dense (Prod.fst '' (labGraph : Set (LabH × LabK))) :=
  labGraph_eq ▸ TaggedDense.tagged_core_dense

theorem tagged_closed_domain_dense :
    Dense (labGraph.topologicalClosure.toLinearPMap.domain : Set LabH) :=
  labGraph_eq ▸ TaggedDense.tagged_closed_domain_dense

end

end Ginibre.Dyn.TaggedClosable
