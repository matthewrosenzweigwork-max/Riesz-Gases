import Ginibre.Dyn.CutoffClose

/-! # Pinned unmarked closability endpoint (dB2 / M.1.0)

The unmarked gradient operator is `(coreGraph Q).toLinearPMap`. Mathlib's
`Submodule.toLinearPMap` is total: when the submodule is not single-valued (some graph
point has first coordinate `0` and nonzero second coordinate) it returns the zero map, so
`IsClosable` on its own says nothing about the submodule. The endpoints below therefore
conclude `IsClosable` together with the pin `graph = coreGraph Q`, which makes the closability
statement about the actual gradient graph.

Dependency form: every statement here is conditional on `GinibreWindowQG` (dB1) only. Nothing
in this file adds a hypothesis beyond dB1, and nothing is assumed about density of the value
domain.
-/

namespace Ginibre.Dyn.UnmarkedClosable

open Filter MeasureTheory ProbabilityTheory Set Topology Function
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core
open Ginibre.Dyn.UnmarkedCore Ginibre.Dyn.SectorLift Ginibre.Dyn.HamzaCarrier
open Ginibre.Dyn.CutoffClose
open scoped ENNReal NNReal ContDiff

/-- Unmarked closability endpoint (dB2 / M.1.0, dependency form on dB1), pinned form.

The operator `(coreGraph Q).toLinearPMap` has graph exactly `coreGraph Q` (so the
`IsClosable` conjunct is not the vacuous zero-map statement), it is closable, and the only
vertical element of the closure of the gradient graph is the zero vector. -/
theorem unmarked_closable_pinned {Q : Measure Conf} [IsProbabilityMeasure Q]
    (hQG : GinibreWindowQG Q) :
    (coreGraph Q).toLinearPMap.graph = coreGraph Q ∧
      (coreGraph Q).toLinearPMap.IsClosable ∧
      ∀ G : Lp ℂ 2 (particleMeasure Q),
        ((0 : Lp ℝ 2 Q), G) ∈ (coreGraph Q).topologicalClosure → G = 0 :=
  ⟨(unmarked_partialOperator_graphs hQG).1, unmarked_isClosable hQG,
    fun _ hG => coreGraph_closure_vertical_eq_zero hQG hG⟩

/-- Closure-graph pin (dB2 / M.1.0, dependency form on dB1). The graph of the closure of the
unmarked operator is the topological closure of `coreGraph Q`, and the closure's own
`LinearPMap` has that same graph. Both equalities are pinned, so neither side is a junk
zero map. -/
theorem unmarked_closure_graph_pinned {Q : Measure Conf} [IsProbabilityMeasure Q]
    (hQG : GinibreWindowQG Q) :
    (coreGraph Q).topologicalClosure.toLinearPMap.graph = (coreGraph Q).topologicalClosure ∧
      (coreGraph Q).toLinearPMap.closure.graph = (coreGraph Q).topologicalClosure := by
  have hc := (unmarked_partialOperator_graphs hQG).2
  have hcl := (unmarked_isClosable hQG).graph_closure_eq_closure_graph
  rw [(unmarked_partialOperator_graphs hQG).1] at hcl
  exact ⟨hc, hcl.symm⟩

/-- The Ginibre M.1.0 endpoint, pinned form, at the infinite-volume Ginibre limit.
Hypothesis: dB1 (`GinibreWindowQG`) for `GinibreLimit.ginInf` only. -/
theorem ginInf_unmarked_closable_pinned
    (hQG : GinibreWindowQG (GinibreLimit.ginInf : Measure Conf)) :
    (coreGraph (GinibreLimit.ginInf : Measure Conf)).toLinearPMap.graph
        = coreGraph (GinibreLimit.ginInf : Measure Conf) ∧
      (coreGraph (GinibreLimit.ginInf : Measure Conf)).toLinearPMap.IsClosable ∧
      ∀ G : Lp ℂ 2 (particleMeasure (GinibreLimit.ginInf : Measure Conf)),
        ((0 : Lp ℝ 2 (GinibreLimit.ginInf : Measure Conf)), G) ∈
          (coreGraph (GinibreLimit.ginInf : Measure Conf)).topologicalClosure → G = 0 :=
  unmarked_closable_pinned hQG

end Ginibre.Dyn.UnmarkedClosable
