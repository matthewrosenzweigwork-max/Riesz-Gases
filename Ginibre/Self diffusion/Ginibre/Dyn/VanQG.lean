import Ginibre.Dyn.VanWitness
import Ginibre.Dyn.VanReference

/-! The pair-only cutoff quasi-Gibbs property of Ginibre, in the form of [Van] Definition 1.1. -/

namespace Ginibre.Dyn.VanQG

open Filter MeasureTheory Set Topology ProbabilityTheory
open Ginibre.ConfSpace Ginibre.Dyn.SectorLift
open Ginibre.Dyn.QGAssemble Ginibre.Dyn.QGDischarge
open scoped ENNReal

noncomputable section

theorem reinsert_window_support {R : ℕ+} {m : ℕ} {y : Conf × (Fin m → ℂ)}
    (hy : (∀ i, y.2 i ∈ qgBall R) ∧ y.1.toMeasure (qgBall R) = 0) :
    (E R (reinsert y), I R (reinsert y)) = (y.1, ofTuple y.2) := by
  have hB : MeasurableSet (qgBall R) := Metric.isOpen_ball.measurableSet
  have hx : (ofTuple y.2).toMeasure (qgBall R)ᶜ = 0 := by
    classical
    rw [ofTuple_toMeasure, conf_apply_eq_card _ hB.compl]
    simp [hy.1]
  ext1
  · apply Conf.ext
    change (reinsert y).toMeasure.restrict (qgBall R)ᶜ = y.1.toMeasure
    rw [reinsert, Ginibre.Core.Dict.addConf_toMeasure, Measure.restrict_add,
      Measure.restrict_eq_zero.mpr hx, add_zero]
    apply Measure.restrict_eq_self_of_ae_mem
    apply mem_ae_iff.mpr
    change y.1.toMeasure (qgBall R)ᶜᶜ = 0
    rw [compl_compl]
    exact hy.2
  · apply Conf.ext
    change (reinsert y).toMeasure.restrict (qgBall R) = (ofTuple y.2).toMeasure
    rw [reinsert, Ginibre.Core.Dict.addConf_toMeasure, Measure.restrict_add,
      Measure.restrict_eq_zero.mpr hy.2, zero_add]
    exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hx)

theorem ae_reinsert_window_support (P : Measure Conf) (R : ℕ+) (m : ℕ) :
    ∀ᵐ y ∂windowJoint P (qgBall R) m,
      (E R (reinsert y), I R (reinsert y)) = (y.1, ofTuple y.2) :=
  (ae_windowJoint P Metric.isOpen_ball.measurableSet m).mono fun _ hy =>
    reinsert_window_support hy

private theorem map_compProd_ofTuple {m : ℕ}
    (μ₀ : Measure Conf) [IsFiniteMeasure μ₀] (κ : Kernel Conf (Fin m → ℂ)) [IsMarkovKernel κ] :
    (μ₀ ⊗ₘ κ).map (fun p : Conf × (Fin m → ℂ) => (p.1, ofTuple p.2)) =
      μ₀ ⊗ₘ (κ.map (ofTuple (N := m))) := by
  have hp : Measurable (fun p : Conf × (Fin m → ℂ) => (p.1, ofTuple p.2)) :=
    measurable_fst.prodMk ((measurable_ofTuple m).comp measurable_snd)
  let : IsMarkovKernel (κ.map (ofTuple (N := m))) := Kernel.IsMarkovKernel.map κ (measurable_ofTuple m)
  ext S hS
  rw [Measure.map_apply hp hS, Measure.compProd_apply (hp hS), Measure.compProd_apply hS]
  refine lintegral_congr fun ζ => ?_
  rw [Kernel.map_apply' _ (measurable_ofTuple m) ζ (measurable_prodMk_left hS)]
  rfl

theorem vanVersion_of_orderedBounds (R : ℕ+) (m k : ℕ) (P : FiniteMeasure Conf)
    (hP : (P : Measure Conf) (sectorSet (qgBall R) m)ᶜ = 0)
    (hJ : let J := windowJoint (P : Measure Conf) (qgBall R) m
          let G := windowReference (qgBall R) m
          ENNReal.ofReal (QGAssemble.lowerConstant R m k) • J.fst.prod G ≤ J ∧
            J ≤ ENNReal.ofReal (QGAssemble.upperConstant R m k) • J.fst.prod G) :
    ∃ (K : Kernel Conf Conf) (d : ℝ),
      IsMarkovKernel K ∧ 0 < d ∧
      M R (P : Measure Conf) = ((P : Measure Conf).map (E R)) ⊗ₘ K ∧
      ∀ ζ, ENNReal.ofReal d⁻¹ • vanReference R m ≤ K ζ ∧
        K ζ ≤ ENNReal.ofReal d • vanReference R m := by
  let J := windowJoint (P : Measure Conf) (qgBall R) m
  let G := windowReference (qgBall R) m
  let U := pairWindowReference R m
  let l := QGAssemble.lowerConstant R m k
  let u := QGAssemble.upperConstant R m k
  let a := Real.exp (-(m : ℝ) * radiusReal R ^ 2)
  let b := q R m
  have hl : 0 < l := lowerConstant_pos R m k
  have hu : 0 < u := upperConstant_pos R m k
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := q_pos R m
  have hB : MeasurableSet (qgBall R) := Metric.isOpen_ball.measurableSet
  let : Fact (MeasurableSet (qgBall R)) := ⟨hB⟩
  let : IsFiniteMeasure J := isFiniteMeasure_windowJoint _ _ _
  let : IsFiniteMeasure G := (reference R m).2
  have hG : G univ ≠ 0 := by
    have hp := referencePositiveContract R m
    intro hz
    change 0 < (G univ).toReal at hp
    rw [hz, ENNReal.toReal_zero] at hp
    exact (lt_irrefl _ hp)
  obtain ⟨hlm, hum⟩ := orderedConstant_mass_bounds R m k
  obtain ⟨κ, hκ, hdis, hbounds⟩ := compProd_comparable_markov_version J G hG
    ENNReal.ofReal_ne_top hlm hum hJ.1 hJ.2
  let : IsMarkovKernel κ := hκ
  let K := κ.map (ofTuple (N := m))
  let : IsMarkovKernel K := Kernel.IsMarkovKernel.map κ (measurable_ofTuple m)
  let d := max 1 (max (b / (l * a)) (u / b))
  have hd : 0 < d := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K, d, inferInstance, hd, ?_, fun ζ => ?_⟩
  · have hEI : Measurable (fun ξ => (E R ξ, I R ξ)) :=
      (measurable_E R).prodMk (measurable_I R)
    have hJ₁ : J.fst = (P : Measure Conf).map (E R) :=
      windowJoint_fst_of_supported hB hP
    have hJ₂ : J.map reinsert = (P : Measure Conf) :=
      windowJoint_map_reinsert_of_supported hB hP
    calc
      M R (P : Measure Conf) = (J.map reinsert).map (fun ξ => (E R ξ, I R ξ)) :=
        congrArg (fun Q : Measure Conf => M R Q) hJ₂.symm
      _ = J.map (fun y : Conf × (Fin m → ℂ) => (y.1, ofTuple y.2)) := by
        rw [Measure.map_map hEI (measurable_reinsert m)]
        exact Measure.map_congr (ae_reinsert_window_support _ R m)
      _ = _ := by
        rw [hdis, map_compProd_ofTuple, hJ₁]
  · have hm := measurable_ofTuple m
    have hlo : (ENNReal.ofReal (l * a)) • U.map ofTuple ≤ K ζ := by
      have hh : (ENNReal.ofReal (l * a)) • U ≤ κ ζ := by
        rw [ENNReal.ofReal_mul hl.le, ← smul_smul]
        have hga : ENNReal.ofReal a • U ≤ G := (windowReference_gaussian_bounds R m).1
        exact (by gcongr : ENNReal.ofReal l • (ENNReal.ofReal a • U) ≤
          ENNReal.ofReal l • G).trans (hbounds ζ).1
      have hmap := Measure.map_mono hh hm
      rw [Measure.map_smul _ hm.aemeasurable] at hmap
      change _ ≤ (κ.map ofTuple) ζ
      rwa [Kernel.map_apply _ hm]
    have hhi : K ζ ≤ ENNReal.ofReal u • U.map ofTuple := by
      have hh := (hbounds ζ).2.trans (by
        have hga : G ≤ U := (windowReference_gaussian_bounds R m).2
        gcongr : ENNReal.ofReal u • G ≤ ENNReal.ofReal u • U)
      have hmap := Measure.map_mono hh hm
      rw [Measure.map_smul _ hm.aemeasurable] at hmap
      change (κ.map ofTuple) ζ ≤ _
      rwa [Kernel.map_apply _ hm]
    have hdlo : d⁻¹ * b ≤ l * a := by
      have h := (le_max_left (b / (l * a)) (u / b)).trans (le_max_right 1 _)
      have hh : b ≤ d * (l * a) := (div_le_iff₀ (mul_pos hl ha)).mp h
      have hh' := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hd.le)
      rwa [inv_mul_cancel_left₀ hd.ne'] at hh'
    have hdhi : u ≤ d * b :=
      (div_le_iff₀ hb).mp ((le_max_right (b / (l * a)) (u / b)).trans (le_max_right 1 _))
    change ENNReal.ofReal d⁻¹ • (ENNReal.ofReal b • U.map ofTuple) ≤ K ζ ∧
      K ζ ≤ ENNReal.ofReal d • (ENNReal.ofReal b • U.map ofTuple)
    rw [smul_smul, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le),
      ← ENNReal.ofReal_mul hd.le]
    exact ⟨(by gcongr : ENNReal.ofReal (d⁻¹ * b) • U.map ofTuple ≤
      ENNReal.ofReal (l * a) • U.map ofTuple).trans hlo,
      hhi.trans (by gcongr)⟩

/-- The source cutoff property on all positive open windows. The reference is the pair-weighted
interior Poisson sector. Zero-count sectors are included. -/
def VanCutoffQG (μ : Measure Conf) [IsProbabilityMeasure μ] : Prop :=
  ∀ (R : ℕ+) (m : ℕ),
    ∃ (P : ℕ → FiniteMeasure Conf) (K : ℕ → Kernel Conf Conf),
      Monotone (fun k => (P k : Measure Conf)) ∧
      Tendsto P atTop (𝓝 (sectorLaw μ R m)) ∧
      ∀ k,
        IsMarkovKernel (K k) ∧
        M R (P k : Measure Conf) = ((P k : Measure Conf).map (E R)) ⊗ₘ K k ∧
        ∀ᵐ s ∂μ, ∃ d : ℝ, 0 < d ∧
          ENNReal.ofReal d⁻¹ •
            ((windowPoisson R).restrict (sectorSet (qgBall R) m)).withDensity
              (pairBoltzmann R m) ≤ K k (E R s) ∧
          K k (E R s) ≤ ENNReal.ofReal d •
            ((windowPoisson R).restrict (sectorSet (qgBall R) m)).withDensity
              (pairBoltzmann R m)

theorem ginInf_vanQuasiGibbs : VanCutoffQG (GinibreLimit.ginInf : Measure Conf) := by
  intro R m
  obtain ⟨P, hmono, hlim, hb⟩ := ginInf_orderedCutoffsAt R m
  have hV (k : ℕ) := vanVersion_of_orderedBounds R m k (P k) (by
    have h := (hb k).1 (sectorSet (qgBall R) m)ᶜ
    have hS : MeasurableSet (sectorSet (qgBall R) m) :=
      measurableSet_sectorSet Metric.isOpen_ball.measurableSet m
    rw [Measure.restrict_apply hS.compl, compl_inter_self, measure_empty] at h
    exact le_antisymm h bot_le) (hb k).2
  choose K d hK hpos hj hineq using hV
  refine ⟨P, K, hmono, hlim, fun k => ⟨hK k, hj k, ?_⟩⟩
  filter_upwards [] with s
  refine ⟨d k, hpos k, ?_⟩
  rw [← vanReference_eq_weighted_poisson]
  exact hineq k (E R s)

end

end Ginibre.Dyn.VanQG

