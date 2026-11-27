import Ginibre.Dyn.RelVertical
import Ginibre.Dyn.RelDense

/-! The pinned closability and density of the ordinary relative Ginibre form. -/

namespace Ginibre.Dyn.RelClosable

open MeasureTheory
open Ginibre.Core Ginibre.Static GinibrePalm
open Ginibre.Dyn.IBPCore Ginibre.Dyn.RelDense Ginibre.Dyn.RelVertical

/-- The finite-energy relative sector triples, equipped with their existing submodule structure. -/
noncomputable abbrev rawRelativeSectorGraph : Submodule ℝ (H3 palmLaw GinInst.νs) :=
  graphSubmodule (ν := palmLaw) (νs := GinInst.νs) DS0.isLinearClass_kinD_Csector

private theorem raw_topologicalClosure_eq :
    rawRelativeSectorGraph.topologicalClosure = relativeSectorGraph := by
  change rawRelativeSectorGraph.topologicalClosure =
    (Submodule.span ℝ (rawRelativeSectorGraph : Set (H3 palmLaw GinInst.νs))).topologicalClosure
  rw [Submodule.span_eq]

/-- The closed relative partial operator realizes the prescribed graph and has dense domain. -/
def RelativeRealization : Prop :=
  relativeSectorGraph.toLinearPMap.graph = relativeSectorGraph ∧
    relativeSectorGraph.toLinearPMap.IsClosed ∧
    Dense (relativeSectorGraph.toLinearPMap.domain : Set (Lp ℝ 2 palmLaw))

/-- The two frozen A6′ clauses together with the pinned closed realization. -/
def GinibreRelativeClosability : Prop :=
  RelativeVertical ∧ RelativeCoreDense ∧ RelativeRealization

private theorem relativeRealization_of_vertical_dense
    (hV : RelativeVertical) (hD : RelativeCoreDense) : RelativeRealization := by
  have hgraph := relativeSectorGraph.toLinearPMap_graph_eq hV
  refine ⟨hgraph, ?_, ?_⟩
  · rw [LinearPMap.IsClosed, hgraph, ← raw_topologicalClosure_eq]
    exact rawRelativeSectorGraph.isClosed_topologicalClosure
  · rw [Submodule.toLinearPMap_domain, Submodule.map_coe]
    exact hD.mono (Set.image_mono fun _ hx =>
      raw_topologicalClosure_eq ▸ rawRelativeSectorGraph.le_topologicalClosure hx)

/-- The graph of the raw operator is the finite-energy core graph, and its closure has
exactly the graph used by the closed-domain IBP theorem. -/
theorem GinibreRelativeClosability.raw_closure_pinned (h : GinibreRelativeClosability) :
    rawRelativeSectorGraph.toLinearPMap.graph = rawRelativeSectorGraph ∧
      rawRelativeSectorGraph.toLinearPMap.IsClosable ∧
      rawRelativeSectorGraph.toLinearPMap.closure.graph = relativeSectorGraph := by
  have hraw : rawRelativeSectorGraph.toLinearPMap.graph = rawRelativeSectorGraph :=
    rawRelativeSectorGraph.toLinearPMap_graph_eq fun x hx h0 =>
      h.1 x (raw_topologicalClosure_eq ▸ rawRelativeSectorGraph.le_topologicalClosure hx) h0
  have hclosable : rawRelativeSectorGraph.toLinearPMap.IsClosable := by
    refine ⟨relativeSectorGraph.toLinearPMap, ?_⟩
    rw [hraw, raw_topologicalClosure_eq, h.2.2.1]
  have hclosure := hclosable.graph_closure_eq_closure_graph
  rw [hraw, raw_topologicalClosure_eq] at hclosure
  exact ⟨hraw, hclosable, hclosure.symm⟩

/-- The assembled relative Ginibre A6′(i)–(ii) endpoint. -/
theorem ginInf_relative_closable_pinned : GinibreRelativeClosability :=
  ⟨ginInf_relative_vertical, relative_core_dense,
    relativeRealization_of_vertical_dense ginInf_relative_vertical relative_core_dense⟩

end Ginibre.Dyn.RelClosable
