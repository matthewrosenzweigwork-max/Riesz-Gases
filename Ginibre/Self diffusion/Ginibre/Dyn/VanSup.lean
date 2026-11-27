import Ginibre.Dyn.VanWitness

/-! Setwise convergence of the ordered cutoff family used for the marked form. -/

namespace Ginibre.Dyn.VanQG

open Filter MeasureTheory Topology
open Ginibre.ConfSpace Ginibre.Dyn.SectorLift Ginibre.Dyn.QGAssemble GinibreLimit

/-- The same ordered cutoff witness has a setwise supremum on all measurable sets. -/
theorem ginInf_orderedCutoffsAt_sup (R : ℕ+) (m : ℕ) :
    ∃ P : ℕ → FiniteMeasure Conf,
      Monotone (fun k => (P k : Measure Conf)) ∧
      Tendsto P atTop (𝓝 (sectorLaw (ginInf : Measure Conf) R m)) ∧
      (∀ k,
        (P k : Measure Conf) ≤
          (ginInf : Measure Conf).restrict (sectorSet (qgBall R) m) ∧
        (let J := windowJoint (P k : Measure Conf) (qgBall R) m
         let G := windowReference (qgBall R) m
         ENNReal.ofReal (lowerConstant R m k) • J.fst.prod G ≤ J ∧
           J ≤ ENNReal.ofReal (upperConstant R m k) • J.fst.prod G)) ∧
      ∀ A, MeasurableSet A →
        (sectorLaw (ginInf : Measure Conf) R m : Measure Conf) A =
          ⨆ k, (P k : Measure Conf) A := by
  obtain ⟨P, hmono, hweak, hbounds⟩ := ginInf_orderedCutoffsAt R m
  refine ⟨P, hmono, hweak, hbounds, ?_⟩
  let ν := sectorLaw (ginInf : Measure Conf) R m
  let μ (k : ℕ) : Measure Conf := P k
  let diff (k : ℕ) := μ (k + 1) - μ k
  let σ := μ 0 + Measure.sum diff
  let (k : ℕ) : IsFiniteMeasure (μ k) :=
    inferInstanceAs (IsFiniteMeasure (P k : Measure Conf))
  have htel (k : ℕ) : μ 0 + ∑ j ∈ Finset.range k, diff j = μ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, add_comm (μ k)]
      exact Measure.sub_add_cancel_of_le (hmono (Nat.le_succ k))
  have hσ (A : Set Conf) (hA : MeasurableSet A) : σ A = ⨆ k, μ k A := by
    simp only [σ, Measure.add_apply, Measure.sum_apply _ hA, ENNReal.tsum_eq_iSup_nat,
      ENNReal.add_iSup]
    apply iSup_congr
    intro k
    simpa only [Measure.add_apply, Measure.finsetSum_apply, hA] using
      congrArg (fun M : Measure Conf => M A) (htel k)
  have hσ_le : σ ≤ (ν : Measure Conf) := Measure.le_iff.mpr fun A hA =>
    (hσ A hA).trans_le (iSup_le fun k => (hbounds k).1 A)
  let S : FiniteMeasure Conf := ⟨σ, ⟨(hσ_le Set.univ).trans_lt (measure_lt_top _ _)⟩⟩
  have hν_le : (ν : Measure Conf) ≤ σ := by
    have h := le_smul_of_tendsto (R := 1) (νs := fun _ => S) ENNReal.one_ne_top
      hweak tendsto_const_nhds (fun k => by
        rw [one_smul]
        change μ k ≤ σ
        exact Measure.le_iff.mpr fun A hA =>
          (le_iSup (fun j => μ j A) k).trans_eq (hσ A hA).symm)
    rw [one_smul] at h
    exact h
  intro A hA
  rw [show (ν : Measure Conf) = σ from le_antisymm hν_le hσ_le]
  exact hσ A hA

end Ginibre.Dyn.VanQG
