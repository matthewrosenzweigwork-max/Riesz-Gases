import Ginibre.Dyn.QGAssemble
import Ginibre.Dyn.QGFinite
import Ginibre.Dyn.QGInherit
import Ginibre.Dyn.QGLimit

/-! Discharge the ambient finite-window contracts for the unmarked Ginibre limit. -/

namespace Ginibre.Dyn.QGDischarge

open Filter MeasureTheory Set Topology
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Dyn.SectorLift
open Ginibre.Dyn.QGAssemble GinibreLimit
open scoped ENNReal

noncomputable section

theorem qgBall_eq (R : ℕ+) : qgBall R = Metric.ball (0 : ℂ) (radiusReal R) := rfl

private theorem radiusReal_pos (R : ℕ+) : 0 < radiusReal R := by
  exact_mod_cast R.pos

/-- Cutting by the reinserted configuration's sector and exterior agrees with leaving the
sector selection to the lift and cutting on its exterior coordinate. -/
theorem windowJoint_restrict_exterior (P : Measure Conf) {B : Set ℂ} (hB : MeasurableSet B)
    (m : ℕ) {G : Set Conf} (hG : MeasurableSet G) :
    windowJoint (P.restrict (sectorSet B m ∩ exterior B hB ⁻¹' G)) B m =
      (windowJoint P B m).restrict (Prod.fst ⁻¹' G) := by
  let A := sectorSet B m ∩ exterior B hB ⁻¹' G
  let T : Set (Conf × (Fin m → ℂ)) := Prod.fst ⁻¹' G
  have hA : MeasurableSet A :=
    (measurableSet_sectorSet hB m).inter ((measurable_exterior hB) hG)
  have hT : MeasurableSet T := measurable_fst hG
  ext U hU
  change windowJoint (P.restrict A) B m U = ((windowJoint P B m).restrict T) U
  let F : Conf × (Fin m → ℂ) → ℝ≥0∞ := U.indicator 1
  have hF : Measurable F := measurable_one.indicator hU
  rw [← lintegral_indicator_one hU, ← lintegral_indicator_one (μ := (windowJoint P B m).restrict T) hU]
  change (∫⁻ y, F y ∂windowJoint (P.restrict A) B m) = ∫⁻ y in T, F y ∂windowJoint P B m
  rw [← lintegral_indicator hT, lintegral_windowJoint _ hB m hF,
    lintegral_windowJoint _ hB m (hF.indicator hT), ← lintegral_indicator hA]
  congr 1
  refine lintegral_congr fun ξ => ?_
  by_cases hξ : ξ ∈ A
  · rw [indicator_of_mem hξ]
    refine tsum_congr fun ι => ?_
    by_cases hp : (tuple ξ ι, erase ξ ι) ∈ windowSet B m
    · have ht : (erase ξ ι, tuple ξ ι) ∈ T := by
        change erase ξ ι ∈ G
        rw [erase_eq_exterior_of_mem_windowSet ξ ι hB hp]
        exact hξ.2
      rw [indicator_of_mem hp, indicator_of_mem hp]
      exact (indicator_of_mem ht F).symm
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]
  · rw [indicator_of_notMem hξ]
    symm
    apply ENNReal.tsum_eq_zero.mpr
    intro ι
    by_cases hp : (tuple ξ ι, erase ξ ι) ∈ windowSet B m
    · rw [indicator_of_mem hp]
      apply indicator_of_notMem
      intro ht
      apply hξ
      refine ⟨toMeasure_eq_of_mem_windowSet ξ ι hB hp, ?_⟩
      change erase ξ ι ∈ G at ht
      rw [erase_eq_exterior_of_mem_windowSet ξ ι hB hp] at ht
      exact ht
    · exact indicator_of_notMem hp _

private theorem windowJoint_restrict_sector (P : Measure Conf) {B : Set ℂ}
    (hB : MeasurableSet B) (m : ℕ) :
    windowJoint (P.restrict (sectorSet B m)) B m = windowJoint P B m := by
  simpa only [preimage_univ, inter_univ, Measure.restrict_univ] using
    windowJoint_restrict_exterior P hB m (G := univ) MeasurableSet.univ

/-- Both finite-measure lift conventions give the same uncut joint. -/
theorem joint_eq_uncutWindowJoint (P : FiniteMeasure Conf) (R : ℕ+) (m : ℕ) :
    QGAssemble.joint P R m = QGLift.uncutWindowJoint (P : Measure Conf) (radiusReal R) m := by
  apply FiniteMeasure.toMeasure_injective
  exact (windowJoint_restrict_sector _ measurableSet_ball m).symm

theorem finiteJoint_eq_uncutWindowJoint (R : ℕ+) (m N : ℕ) :
    finiteJoint R m N = QGLift.uncutWindowJoint (gin N : Measure Conf) (radiusReal R) m :=
  joint_eq_uncutWindowJoint (gin N).toFiniteMeasure R m

theorem infiniteJoint_eq_uncutWindowJoint (R : ℕ+) (m : ℕ) :
    infiniteJoint R m = QGLift.uncutWindowJoint (ginInf : Measure Conf) (radiusReal R) m :=
  joint_eq_uncutWindowJoint ginInf.toFiniteMeasure R m

/-- The assembly index k uses cutoff k + 1 in the concrete retained law. -/
theorem retainedJoint_eq_cutWindowJoint (R : ℕ+) (m N k : ℕ) :
    retainedJoint R m N k = QGInherit.cutWindowJoint N (radiusReal R) m (k + 1) := by
  apply FiniteMeasure.toMeasure_injective
  exact (windowJoint_restrict_exterior (gin N : Measure Conf) measurableSet_ball m
    (QGStats.measurableSet_good (radiusReal R) (k + 1))).symm

theorem retainedJoint_toMeasure_eq (R : ℕ+) (m N k : ℕ) :
    (retainedJoint R m N k : Measure (WindowSpace m)) =
      QGFinite.joint (radiusReal R) (k + 1) m N := by
  rw [retainedJoint_eq_cutWindowJoint]
  rfl

theorem massDefect_eq (R : ℕ+) (k : ℕ) :
    massDefect R k = QGInherit.cutoffDefect (radiusReal R) (k + 1) := rfl

theorem reference_toMeasure_eq (R : ℕ+) (m : ℕ) :
    (reference R m : Measure (Fin m → ℂ)) = QGFinite.W (radiusReal R) m := by
  change windowReference (qgBall R) m = QGFinite.W (radiusReal R) m
  have h : windowLabels (qgBall R) m = QGFinite.inside (radiusReal R) m := by
    ext x
    simp [windowLabels, QGFinite.inside, qgBall_eq]
  unfold windowReference QGFinite.W
  rw [h]

theorem referenceProduct_toMeasure_eq (R : ℕ+) {m : ℕ} (J : FiniteMeasure (WindowSpace m)) :
    (referenceProduct R J : Measure (WindowSpace m)) =
      (J : Measure (WindowSpace m)).fst.prod (QGFinite.W (radiusReal R) m) := by
  rw [referenceProduct, FiniteMeasure.toMeasure_prod, GinibreQGLimit.toMeasure_map_fst,
    reference_toMeasure_eq]

/-- The real assembly constants and the ENNReal finite comparison coefficients agree. -/
theorem comparison_constants_eq (R : ℕ+) (m k : ℕ) :
    ENNReal.ofReal (lowerConstant R m k) = QGFinite.c (radiusReal R) (k + 1) m ∧
    ENNReal.ofReal (upperConstant R m k) = QGFinite.C (radiusReal R) (k + 1) m := by
  let a := QGFinite.lower (radiusReal R) (k + 1) m
  let b := QGFinite.upper (radiusReal R) (k + 1) m
  let z := QGFinite.W (radiusReal R) m univ
  have hR := radiusReal_pos R
  have ha : 0 < a := by unfold a QGFinite.lower QGFinite.delta; positivity
  have hb : 0 < b := by unfold b QGFinite.upper; positivity
  have hzfin : z ≠ ⊤ := (QGFinite.W_univ_lt_top _ _).ne
  have hz : 0 < z.toReal :=
    ENNReal.toReal_pos (QGFinite.W_univ_pos hR m).ne' hzfin
  have hW : windowReference (qgBall R) m = QGFinite.W (radiusReal R) m :=
    reference_toMeasure_eq R m
  refine ⟨?_, ?_⟩
  · change ENNReal.ofReal (a / (b * (windowReference (qgBall R) m univ).toReal)) = _
    rw [hW]
    change ENNReal.ofReal (a / (b * z.toReal)) =
      ENNReal.ofReal a / (ENNReal.ofReal b * z)
    rw [ENNReal.ofReal_div_of_pos (mul_pos hb hz), ENNReal.ofReal_mul hb.le,
      ENNReal.ofReal_toReal hzfin]
  · change ENNReal.ofReal (b / (a * (windowReference (qgBall R) m univ).toReal)) = _
    rw [hW]
    change ENNReal.ofReal (b / (a * z.toReal)) =
      ENNReal.ofReal b / (ENNReal.ofReal a * z)
    rw [ENNReal.ofReal_div_of_pos (mul_pos ha hz), ENNReal.ofReal_mul ha.le,
      ENNReal.ofReal_toReal hzfin]

theorem finiteComparison_contract_holds : FiniteComparisonContract := by
  intro R m N k hmN
  obtain ⟨hc, hC⟩ := comparison_constants_eq R m k
  rw [referenceProduct_toMeasure_eq, retainedJoint_toMeasure_eq, hc, hC]
  exact QGFinite.finite_windowJoint_measure_comparison (radiusReal_pos R) (Nat.succ_pos k) hmN

theorem uncutConvergence_contract_holds : UncutConvergenceContract := by
  intro R m
  have h : finiteJoint R m = fun N =>
      QGLift.uncutWindowJoint (gin N : Measure Conf) (radiusReal R) m :=
    funext (finiteJoint_eq_uncutWindowJoint R m)
  rw [h, infiniteJoint_eq_uncutWindowJoint]
  exact QGLift.tendsto_windowJoint_uncut (radiusReal_pos R) m

private theorem finiteJoint_mass_le_one (R : ℕ+) (m N : ℕ) :
    (finiteJoint R m N).mass ≤ 1 := by
  apply ENNReal.coe_le_coe.mp
  rw [FiniteMeasure.ennreal_mass]
  change windowJoint (gin N : Measure Conf) (qgBall R) m univ ≤ 1
  have hB : MeasurableSet (qgBall R) := Metric.isOpen_ball.measurableSet
  rw [windowJoint_univ _ hB m]
  exact (measure_mono (subset_univ _)).trans (measure_univ.le)

theorem diagonalExtraction_contract_holds : DiagonalExtractionContract := by
  intro R m
  obtain ⟨s, hs, L, hL⟩ := GinibreQGLimit.exists_diag_tendsto_of_le
    (retainedJoint R m) (finiteJoint R m) (C := 1)
    (fun N k => by
      rw [retainedJoint_eq_cutWindowJoint, finiteJoint_eq_uncutWindowJoint]
      exact QGInherit.cutWindowJoint_le_uncut N (radiusReal R) m (k + 1))
    (finiteJoint_mass_le_one R m)
    (GinibreQGLimit.isTightMeasureSet_range_of_tendsto (uncutConvergence_contract_holds R m))
  exact ⟨s, L, hs, hL⟩

theorem productMarginalConvergence_contract_holds : ProductMarginalConvergenceContract := by
  intro R m k s L _ hL
  have hm := GinibreQGLimit.tendsto_map_fst_of_tendsto hL
  exact ⟨hm, GinibreQGLimit.tendsto_prod_fixed (reference R m) hm⟩

theorem permute_eq_slotPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    permute σ = QGLift.slotPerm σ := rfl

theorem finiteLiftSymmetry_contract_holds : FiniteLiftSymmetryContract := by
  intro R m N σ
  rw [finiteJoint_eq_uncutWindowJoint, permute_eq_slotPerm]
  exact QGInherit.uncutWindowJoint_slotSymmetric (gin N : Measure Conf) (radiusReal R) m σ

theorem symmetricLift_contract_holds : SymmetricLiftContract := by
  intro R m J hJ hsymm
  rw [FiniteMeasure.toMeasure_map]
  refine QGLift.windowJoint_of_symmetric Metric.isOpen_ball.measurableSet _ ?_ hJ
  intro σ
  rw [← permute_eq_slotPerm]
  exact hsymm σ

/-- The unconditional dB1 statement on the existing ambient Ginibre window carrier. -/
theorem ginInf_ginibreWindowQG : GinibreWindowQG (GinibreLimit.ginInf : Measure Conf) :=
  QGAssemble.ginInf_ginibreWindowQG_of_limits
    finiteComparison_contract_holds uncutConvergence_contract_holds
    diagonalExtraction_contract_holds productMarginalConvergence_contract_holds
    finiteLiftSymmetry_contract_holds symmetricLift_contract_holds

end

end Ginibre.Dyn.QGDischarge

