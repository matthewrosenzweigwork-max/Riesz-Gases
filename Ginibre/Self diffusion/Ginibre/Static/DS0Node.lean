import Ginibre.Static.GaussL2
import Ginibre.Static.GaussMem
import Ginibre.Static.GaussSecond

/-! The six static dS0 conjuncts on the closed graph of the physical sector core. -/

namespace Ginibre.Static.DS0

open Ginibre.Finite Ginibre.Graph

/-- All Gaussian trial facts at the concrete Ginibre objects. -/
theorem gaussTrialFacts : GaussTrialFacts :=
  GaussSecond.gaussTrialFacts_of gaussTrial_val_memLp gaussTrial_D_memLp
    (GaussMem.gaussTrial_mem_relaxedGraph gaussTrial_val_memLp gaussTrial_D_memLp)

/-- The Gaussian trial gives the upper bound for the static coefficient. -/
theorem dCoef_le_41_47_uncond : dCoef ≤ 41 / 47 :=
  dCoef_le_41_47 gaussTrialFacts

/-- The static node at the fixed B17 witness. -/
theorem staticDS0 : StaticDS0 T1a.witness :=
  staticDS0_of_gaussTrialFacts gaussTrialFacts

/-- The static node together with the value of its witness at the frozen B14 parameters. -/
theorem dS0_node :
    StaticDS0 T1a.witness ∧
      T1a.witness = 1 / (8192 * Cedge (Place.parL q0) (Place.parD q0) (Place.parM q0)) :=
  ⟨staticDS0, T1a.witness.eq_def⟩

end Ginibre.Static.DS0
