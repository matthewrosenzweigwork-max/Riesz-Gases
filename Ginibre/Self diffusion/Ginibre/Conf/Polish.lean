import Ginibre.Conf.CompactCaps
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Order.LiminfLimsup

/-! # Polishness of the vague configuration space

The countable statistics embed `Conf` in a countable product of real lines. Convergence in
that product gives a bound on each local count via the bump coordinates. The resulting compact
cap set supplies a configuration realizing the limit.
-/

namespace Ginibre.ConfSpace

open Filter MeasureTheory Set Topology
open scoped ENNReal

private lemma capBall_toReal_le_statCount (ξ : Conf) (j : ℕ) :
    (ξ.toMeasure (CompactCaps.capBall j)).toReal ≤ statCount ξ (Sum.inl (j + 1)) := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) ((j + 1 : ℕ) : ℝ)) :=
    isCompact_closedBall _ _
  have hsubset : CompactCaps.capBall j ⊆ Metric.closedBall (0 : ℂ) ((j + 1 : ℕ) : ℝ) := by
    simpa [CompactCaps.capBall, Nat.cast_add, Nat.cast_one] using
      (Metric.ball_subset_closedBall : Metric.ball (0 : ℂ) ((j : ℝ) + 1) ⊆
        Metric.closedBall (0 : ℂ) ((j : ℝ) + 1))
  exact (ENNReal.toReal_mono hK.measure_lt_top.ne (measure_mono hsubset)).trans
    (measure_le_stat ξ hK (bump_spec (j + 1)).2.2 (bump_spec (j + 1)).1)

/-- A sequence whose countable statistics converge satisfies one common sequence of count caps. -/
theorem exists_capped_of_tendsto_statCount {u : ℕ → Conf} {a : TestIdx → ℝ}
    (h : Tendsto (statCount ∘ u) atTop (𝓝 a)) :
    ∃ cap : ℕ → ℕ, ∀ n, u n ∈ CompactCaps.capped cap := by
  have hcap : ∀ j : ℕ, ∃ k : ℕ, ∀ n : ℕ,
      (u n).toMeasure (CompactCaps.capBall j) ≤ (k : ℝ≥0∞) := by
    intro j
    have hj : Tendsto (fun n => statCount (u n) (Sum.inl (j + 1))) atTop
        (𝓝 (a (Sum.inl (j + 1)))) := tendsto_pi_nhds.1 h _
    obtain ⟨b, hb⟩ := hj.bddAbove_range
    obtain ⟨k, hk⟩ := exists_nat_ge b
    refine ⟨k, fun n => ?_⟩
    have hm := (capBall_toReal_le_statCount (u n) j).trans
      ((hb (mem_range_self n)).trans hk)
    have hfin : (u n).toMeasure (CompactCaps.capBall j) ≠ ⊤ :=
      ((u n).lt_top_of_bounded Metric.isBounded_ball).ne
    have h' := ENNReal.ofReal_le_ofReal hm
    rwa [ENNReal.ofReal_toReal hfin, ENNReal.ofReal_natCast] at h'
  choose cap hcap using hcap
  exact ⟨cap, fun n j => hcap j n⟩

/-- The countable statistics have closed range in the product topology. -/
theorem isClosed_range_statCount : IsClosed (range statCount) := by
  refine isSeqClosed_iff_isClosed.1 ?_
  intro a x ha hx
  choose u hu using ha
  have he : statCount ∘ u = a := funext hu
  have ht : Tendsto (statCount ∘ u) atTop (𝓝 x) := he.symm ▸ hx
  obtain ⟨cap, hcap⟩ := exists_capped_of_tendsto_statCount ht
  have hcompact : IsCompact (statCount '' CompactCaps.capped cap) :=
    (CompactCaps.isCompact_capped cap).image isInducing_statCount.continuous
  obtain ⟨ξ, _, hξ⟩ := hcompact.isClosed.mem_of_tendsto hx
    (Eventually.of_forall fun n => ⟨u n, hcap n, hu n⟩)
  exact ⟨ξ, hξ⟩

/-- The countable statistics give a closed embedding for the existing vague topology. -/
theorem isClosedEmbedding_statCount : IsClosedEmbedding statCount :=
  ⟨isInducing_statCount.isEmbedding, isClosed_range_statCount⟩

/-- The vague topology on locally finite integer-valued configurations is Polish. -/
instance instPolishSpaceConf : PolishSpace Conf := isClosedEmbedding_statCount.polishSpace

end Ginibre.ConfSpace
