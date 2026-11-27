import Ginibre.Limit.EdgeInf
import Ginibre.Core.Dict

/-!
# The local smooth source graph

The charts follow Osada–Tanemura, p. 1146 before (2.2): a compact locality set
has a relatively compact open neighbourhood, with smooth symmetric representatives
on every finite Cartesian power of that neighbourhood. Measurability is included in
the source core. Osada–Tanemura additionally takes the bounded part, while the
environment preform of Osada (2010), (2.27), takes the finite-energy (L^2) part.
-/

namespace Ginibre.Core.OsadaSource

open Filter MeasureTheory Set Topology
open Ginibre.ConfSpace Ginibre.Finite Ginibre.Static GinibrePalm
open scoped ContDiff ENNReal

noncomputable section

/-- Compact locality and symmetric, smooth charts on a relatively compact open neighbourhood. -/
def osadaLocalSmooth : Set (Conf → ℝ) :=
  {f | ∃ K : Set ℂ, IsCompact K ∧
    (∀ ξ η : Conf, ξ.toMeasure.restrict K = η.toMeasure.restrict K → f ξ = f η) ∧
    ∃ O : Set ℂ, IsOpen O ∧ IsCompact (closure O) ∧ K ⊆ O ∧
      ∀ n : ℕ, ∃ F : (Fin n → ℂ) → ℝ,
        ContDiffOn ℝ ∞ F (Set.pi univ (fun _ => O)) ∧
        (∀ x, (∀ j, x j ∈ O) → F x = f (ofTuple x)) ∧
        (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ), (∀ j, x j ∈ O) →
          F (x ∘ σ) = F x)}

/-- The local smooth core with the count sigma-field measurability condition. -/
def osadaSourceCore : Set (Conf → ℝ) :=
  osadaLocalSmooth ∩ {f | Measurable f}

/-- The bounded local smooth class used in Osada–Tanemura. -/
def osadaBoundedCore : Set (Conf → ℝ) :=
  osadaSourceCore ∩ {f | ∃ M : ℝ, ∀ ξ, |f ξ| ≤ M}

private theorem measurable_restrictConf (K : Set ℂ) (hK : MeasurableSet K) :
    Measurable (fun ξ : Conf => CompactCaps.restrict ξ K hK) := by
  apply measurable_iff_toMeasure.2
  apply Measure.measurable_of_measurable_coe
  intro B hB
  change Measurable (fun ξ : Conf => (ξ.toMeasure.restrict K) B)
  simp only [Measure.restrict_apply hB]
  exact measurable_count (hB.inter hK)

/-- On observables depending only on the restriction, ordinary count measurability gives
    the restricted sigma-field measurability in the source definition. -/
private theorem measurable_comap_restrict {K : Set ℂ} (hK : MeasurableSet K) {f : Conf → ℝ}
    (hlocal : ∀ ξ η : Conf, ξ.toMeasure.restrict K = η.toMeasure.restrict K → f ξ = f η)
    (hf : Measurable f) :
    @Measurable Conf ℝ (MeasurableSpace.comap (fun ξ => CompactCaps.restrict ξ K hK) inferInstance)
      inferInstance f := by
  have heq : f = f ∘ fun ξ => CompactCaps.restrict ξ K hK := by
    funext ξ
    apply hlocal
    change ξ.toMeasure.restrict K = (ξ.toMeasure.restrict K).restrict K
    rw [Measure.restrict_restrict hK, inter_self]
  rw [heq]
  exact hf.comp (comap_measurable _)

/-- The source's restriction sigma-field condition is exactly count measurability together
    with constancy on configurations having the same restriction. -/
theorem measurable_comap_restrict_iff {K : Set ℂ} (hK : MeasurableSet K) {f : Conf → ℝ} :
    @Measurable Conf ℝ (MeasurableSpace.comap (fun ξ => CompactCaps.restrict ξ K hK)
      inferInstance) inferInstance f ↔
      Measurable f ∧
        ∀ ξ η : Conf, ξ.toMeasure.restrict K = η.toMeasure.restrict K → f ξ = f η := by
  constructor
  · intro hf
    refine ⟨hf.mono (measurable_restrictConf K hK).comap_le le_rfl, ?_⟩
    intro ξ η hξη
    have hrest : CompactCaps.restrict ξ K hK = CompactCaps.restrict η K hK := Conf.ext hξη
    obtain ⟨B, _, hB⟩ := MeasurableSpace.measurableSet_comap.1
      (hf (measurableSet_singleton (f η)))
    have he : η ∈ (fun ξ => CompactCaps.restrict ξ K hK) ⁻¹' B := by
      rw [hB]
      simp
    have hx : ξ ∈ (fun ξ => CompactCaps.restrict ξ K hK) ⁻¹' B := by
      change CompactCaps.restrict ξ K hK ∈ B
      rw [hrest]
      exact he
    rw [hB] at hx
    exact hx
  · exact fun ⟨hf, hlocal⟩ => measurable_comap_restrict hK hlocal hf

private theorem restrict_selected {n m : ℕ} {x y : Fin n → ℂ} {K O : Set ℂ}
    (hK : MeasurableSet K) (hstay : ∀ j, x j ∉ O → y j ∉ K)
    (e : Fin m ≃ {j : Fin n // x j ∈ O}) :
    (ofTuple y).toMeasure.restrict K =
      (ofTuple (fun j => y (e j).val)).toMeasure.restrict K := by
  classical
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
  simp only [ofTuple_toMeasure, Ginibre.Finite.conf, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply' _ (hB.inter hK)]
  let a : Fin n → ℝ≥0∞ := fun j => (B ∩ K).indicator 1 (y j)
  change (∑ j : Fin n, a j) = ∑ j, a (e j).val
  rw [Fintype.sum_equiv e (fun j => a (e j).val) (fun j => a j.val) (fun _ => rfl)]
  rw [← Finset.subtype_univ (fun j : Fin n => x j ∈ O), Finset.sum_subtype_eq_sum_filter]
  symm
  apply Finset.sum_filter_of_ne
  intro j _ hne
  by_contra hj
  exact hne (Set.indicator_of_notMem (fun h => hstay j hj h.2) _)

/-- Compact buffered charts give global sector smoothness, including at coincident positions. -/
theorem osadaLocalSmooth_mem_Csector {f : Conf → ℝ}
    (hf : f ∈ osadaLocalSmooth) (hm : Measurable f) : f ∈ Csector := by
  obtain ⟨K, hK, hlocal, O, hO, _, hKO, hchart⟩ := hf
  refine ⟨hm, ?_, ?_⟩
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
    refine ⟨R, fun ξ η heq => hlocal ξ η ?_⟩
    have hr := congrArg (fun μ : Measure ℂ => μ.restrict K) heq
    simpa only [Measure.restrict_restrict hK.isClosed.measurableSet, inter_eq_left.2 hR] using hr
  · intro n
    rw [contDiff_iff_contDiffAt]
    intro x
    classical
    let J := {j : Fin n // x j ∈ O}
    let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
    let select : (Fin n → ℂ) → (Fin (Fintype.card J) → ℂ) := fun y j => y (e j).val
    obtain ⟨F, hF, hvalue, _⟩ := hchart (Fintype.card J)
    have hopen : IsOpen (Set.pi univ (fun _ : Fin (Fintype.card J) => O)) :=
      isOpen_set_pi finite_univ (fun _ _ => hO)
    have hx : select x ∈ Set.pi univ (fun _ => O) := fun j _ => (e j).property
    have hsmooth : ContDiff ℝ ∞ select := contDiff_pi.2 fun j => contDiff_apply ℝ ℂ (e j).val
    have hstay : ∀ᶠ y in 𝓝 x, ∀ j, if x j ∈ O then y j ∈ O else y j ∉ K := by
      rw [Filter.eventually_all]
      intro j
      by_cases hj : x j ∈ O
      · simp only [ite_eq_left hj]
        exact (continuous_apply j).continuousAt.preimage_mem_nhds (hO.mem_nhds hj)
      · simp only [ite_eq_right hj]
        have hk : x j ∈ Kᶜ := fun h => hj (hKO h)
        exact (continuous_apply j).continuousAt.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hk)
    apply ((hF.contDiffAt (hopen.mem_nhds hx)).comp x hsmooth.contDiffAt).congr_of_eventuallyEq
    filter_upwards [hstay] with y hy
    have hsel : ∀ j, select y j ∈ O := fun j => by
      simpa only [ite_eq_left (e j).property] using hy (e j).val
    have hout : ∀ j, x j ∉ O → y j ∉ K := fun j hj => by simpa only [ite_eq_right hj] using hy j
    exact (hlocal _ _ (restrict_selected hK.isClosed.measurableSet hout e)).trans (hvalue _ hsel).symm

/-- Every sector chart supplies a source chart on a compact locality set enlarged to an
    open ball. Reindexing a finite tuple leaves its counting measure unchanged. -/
theorem Csector_subset_osadaSourceCore : Csector ⊆ osadaSourceCore := by
  rintro f ⟨hm, ⟨R, hR⟩, hFsmooth⟩
  refine ⟨?_, hm⟩
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_,
    Metric.ball 0 (R + 1), Metric.isOpen_ball, ?_,
    Metric.closedBall_subset_ball (by linarith), ?_⟩
  · intro ξ η heq
    apply hR
    have hr := congrArg (fun μ : Measure ℂ => μ.restrict (Metric.ball 0 R)) heq
    simpa only [Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.2 Metric.ball_subset_closedBall] using hr
  · exact (isCompact_closedBall (0 : ℂ) (R + 1)).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  · intro n
    refine ⟨fun x => f (ofTuple x), (hFsmooth n).contDiffOn, fun _ _ => rfl, ?_⟩
    intro σ x _
    apply congrArg f
    apply Conf.ext
    simp only [ofTuple_toMeasure, Ginibre.Finite.conf]
    exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

/-- The measurable local smooth source class and the full-sector class have the same
    ambient generators. -/
theorem osadaSourceCore_eq_Csector : osadaSourceCore = Csector :=
  Set.Subset.antisymm (fun _ hf => osadaLocalSmooth_mem_Csector hf.1 hf.2)
    Csector_subset_osadaSourceCore

/-- The raw source triples embed with the same value and physical derivatives. -/
theorem trialGraph_osadaSourceCore_subset :
    trialGraph palmLaw GinInst.νs (GinInst.kin.trials osadaSourceCore) ⊆
      trialGraph palmLaw GinInst.νs (GinInst.kin.trials Csector) := by
  rw [osadaSourceCore_eq_Csector]

/-- The source finite-energy graph embeds in the sector finite-energy graph. -/
theorem trialGraph_l2Part_osadaSourceCore_subset :
    trialGraph palmLaw GinInst.νs (l2Part palmLaw GinInst.νs (GinInst.kin.trials osadaSourceCore)) ⊆
      trialGraph palmLaw GinInst.νs (l2Part palmLaw GinInst.νs (GinInst.kin.trials Csector)) := by
  simpa only [trialGraph_l2Part] using trialGraph_osadaSourceCore_subset

/-- The closed span of the finite-energy source triples is their ordinary graph closure. -/
theorem relaxedGraph_l2Part_osadaSourceCore_eq_closure :
    let T := l2Part palmLaw GinInst.νs (GinInst.kin.trials osadaSourceCore)
    (relaxedGraph palmLaw GinInst.νs (trialGraph palmLaw GinInst.νs T) :
      Set (H3 palmLaw GinInst.νs)) = closure (trialGraph palmLaw GinInst.νs T) := by
  dsimp only
  rw [trialGraph_l2Part, osadaSourceCore_eq_Csector]
  apply relaxedGraph_eq_closure
  apply graphSpanClosed_of_isLinearClass
  exact isLinearClass_trials GinInst.kin zero_mem_Csector
    (fun _ hg _ hh => add_mem_Csector hg hh) (fun c _ hg => smul_mem_Csector c hg)
    (fun _ hg => (guard_kin_Csector hg).1) (fun _ hg => (guard_kin_Csector hg).2)

/-- The same witness from B17 bounds the action on the closed source graph. -/
theorem posAt_osadaSourceCore :
    PosAt palmLaw GinInst.νs (graphTrials palmLaw GinInst.νs (GinInst.kin.trials osadaSourceCore))
      T1a.witness :=
  posAt_of_trialGraph_subset trialGraph_osadaSourceCore_subset
    Ginibre.Limit.EdgeInf.t1a_ginibre.2.2.1

/-- Writing the finite-energy restriction explicitly gives the same closed-graph bound. -/
theorem posAt_l2Part_osadaSourceCore :
    PosAt palmLaw GinInst.νs
      (graphTrials palmLaw GinInst.νs (l2Part palmLaw GinInst.νs (GinInst.kin.trials osadaSourceCore)))
      T1a.witness := by
  unfold graphTrials
  rw [trialGraph_l2Part]
  exact posAt_osadaSourceCore

/-- The witness also bounds the graph of the bounded source class with finite energy. -/
theorem posAt_l2Part_osadaBoundedCore :
    PosAt palmLaw GinInst.νs
      (graphTrials palmLaw GinInst.νs (l2Part palmLaw GinInst.νs (GinInst.kin.trials osadaBoundedCore)))
      T1a.witness := by
  apply posAt_of_trialGraph_subset _ posAt_l2Part_osadaSourceCore
  rintro x ⟨_, ⟨⟨f, hf, rfl⟩, hL2⟩, hcoords⟩
  exact ⟨_, ⟨⟨f, hf.1, rfl⟩, hL2⟩, hcoords⟩

end

end Ginibre.Core.OsadaSource
