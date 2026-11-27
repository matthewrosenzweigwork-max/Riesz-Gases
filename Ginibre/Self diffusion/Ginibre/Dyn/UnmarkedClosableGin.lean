import Ginibre.Dyn.UnmarkedClosable
import Ginibre.Dyn.QGDischarge










namespace Ginibre.Dyn.UnmarkedClosableGin

open MeasureTheory
open Ginibre.ConfSpace

/-- Unmarked closability endpoint at the Ginibre limit (dB2 / M.1.0), hypothesis-free.
The gradient operator `(coreGraph ginInf).toLinearPMap` has graph exactly `coreGraph ginInf`
(so `IsClosable` is not the vacuous zero-map statement), it is closable, and the only vertical
element of the closure of its graph is the zero vector. The dB1 input is discharged by
`Ginibre.Dyn.QGDischarge.ginInf_ginibreWindowQG`. -/
theorem ginInf_unmarked_closable :
    (Ginibre.Dyn.UnmarkedCore.coreGraph (GinibreLimit.ginInf : Measure Conf)).toLinearPMap.graph
        = Ginibre.Dyn.UnmarkedCore.coreGraph (GinibreLimit.ginInf : Measure Conf) ∧
      (Ginibre.Dyn.UnmarkedCore.coreGraph (GinibreLimit.ginInf : Measure Conf)).toLinearPMap.IsClosable ∧
      ∀ G : Lp ℂ 2 (Ginibre.Dyn.UnmarkedCore.particleMeasure (GinibreLimit.ginInf : Measure Conf)),
        ((0 : Lp ℝ 2 (GinibreLimit.ginInf : Measure Conf)), G) ∈
          (Ginibre.Dyn.UnmarkedCore.coreGraph (GinibreLimit.ginInf : Measure Conf)).topologicalClosure → G = 0 :=
  Ginibre.Dyn.UnmarkedClosable.ginInf_unmarked_closable_pinned
    Ginibre.Dyn.QGDischarge.ginInf_ginibreWindowQG

/-- Closure-graph pin at the Ginibre limit (dB2 / M.1.0), hypothesis-free. The graph of the
closure of the unmarked gradient operator at `ginInf` is the topological closure of its
core graph, and the closure's own `LinearPMap` has that same graph. The dB1 input is
discharged by `Ginibre.Dyn.QGDischarge.ginInf_ginibreWindowQG`. -/
theorem ginInf_unmarked_closure_graph :
    (Ginibre.Dyn.UnmarkedCore.coreGraph (GinibreLimit.ginInf : Measure Conf)).topologicalClosure.toLinearPMap.graph
        = (Ginibre.Dyn.UnmarkedCore.coreGraph (GinibreLimit.ginInf : Measure Conf)).topologicalClosure ∧
      (Ginibre.Dyn.UnmarkedCore.coreGraph (GinibreLimit.ginInf : Measure Conf)).toLinearPMap.closure.graph
        = (Ginibre.Dyn.UnmarkedCore.coreGraph (GinibreLimit.ginInf : Measure Conf)).topologicalClosure :=
  Ginibre.Dyn.UnmarkedClosable.unmarked_closure_graph_pinned
    Ginibre.Dyn.QGDischarge.ginInf_ginibreWindowQG

end Ginibre.Dyn.UnmarkedClosableGin
