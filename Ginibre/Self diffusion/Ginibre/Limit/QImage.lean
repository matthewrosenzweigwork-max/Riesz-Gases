import Ginibre.Limit.JointWeight

/-! # The `Q`-pushforward identity for the bounded-mark Campbell measure -/

namespace GinibreLimit.QImage

open MeasureTheory Set
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite
open GinibreLimit.BoundedMark GinibreLimit.JointWeight
open scoped ENNReal

noncomputable section

/-- For every `ξ`, the restricted Campbell kernel pushed by `Q` is the falling factorial times
`ξ` on the event side. -/
theorem campbellKernel_marksIn_inter_Q (ξ : Conf) {D : Set ℂ} (hD : MeasurableSet D)
    {A : Set Conf} (hA : MeasurableSet A) :
    campbellKernel 3 ξ (marksIn 3 D ∩ Q ⁻¹' A) = A.indicator (Moments.facCount 3 D) ξ := by
  have hm : MeasurableSet (marksIn 3 D ∩ Q ⁻¹' A) :=
    (measurableSet_marksIn 3 hD).inter (measurable_Q hA)
  rw [← lintegral_indicator_one hm, lintegral_campbellKernel 3 ξ (measurable_one.indicator hm)]
  have hfac : Moments.facCount 3 D ξ = campbellKernel 3 ξ (marksIn 3 D) := by
    rw [campbellKernel_marksIn 3 ξ hD, Moments.facCount]
  by_cases hξ : ξ ∈ A
  · rw [Set.indicator_of_mem hξ, hfac, ← lintegral_indicator_one (measurableSet_marksIn 3 hD),
      lintegral_campbellKernel 3 ξ (measurable_one.indicator (measurableSet_marksIn 3 hD))]
    refine tsum_congr fun ι => ?_
    have : ((tuple ξ ι, erase ξ ι) ∈ Q ⁻¹' A) := by
      simpa [Q_tuple_erase] using hξ
    by_cases h : (tuple ξ ι, erase ξ ι) ∈ marksIn 3 D <;> simp [Set.indicator, h, this]
  · rw [Set.indicator_of_notMem hξ]
    refine (ENNReal.tsum_eq_zero.2 fun ι => ?_)
    simp [Set.indicator, Q_tuple_erase, hξ]




theorem map_Q_beta (κ : Option ℕ) (a : ℂ) (r : ℝ) :
    Measure.map Q (beta κ a r : Measure MarkedThree) =
      (law κ : Measure Conf).withDensity (Moments.facCount 3 (Metric.ball a r)) := by
  ext A hA
  rw [Measure.map_apply measurable_Q hA, beta_coe,
    Measure.restrict_apply (measurable_Q hA)]
  have hm : MeasurableSet ({y : MarkedThree | ∀ j, y.1 j ∈ Metric.ball a r}) :=
    measurableSet_marksIn 3 measurableSet_ball
  rw [withDensity_apply _ hA, Gamma,
    Measure.bind_apply ((measurable_Q hA).inter hm) (campbellKernel 3).measurable.aemeasurable]
  rw [← lintegral_indicator hA]
  refine lintegral_congr fun ξ => ?_
  rw [Set.inter_comm]
  exact campbellKernel_marksIn_inter_Q ξ measurableSet_ball hA

/-- Null-set transfer: a measurable law-null event has `Q`-preimage null for `β κ a r`
(equivalently, is null for `Q_# β`). -/
theorem beta_preimage_null_of_law_null (κ : Option ℕ) (a : ℂ) (r : ℝ) {S : Set Conf}
    (hS : MeasurableSet S) (h : (law κ : Measure Conf) S = 0) :
    (beta κ a r : Measure MarkedThree) (Q ⁻¹' S) = 0 := by
  rw [← Measure.map_apply measurable_Q hS, map_Q_beta]
  exact withDensity_absolutelyContinuous _ _ h

/-- The pushforward is absolutely continuous with respect to `law κ`. -/
theorem map_Q_beta_absolutelyContinuous (κ : Option ℕ) (a : ℂ) (r : ℝ) :
    Measure.map Q (beta κ a r : Measure MarkedThree) ≪ (law κ : Measure Conf) := by
  rw [map_Q_beta]; exact withDensity_absolutelyContinuous _ _

end

end GinibreLimit.QImage
