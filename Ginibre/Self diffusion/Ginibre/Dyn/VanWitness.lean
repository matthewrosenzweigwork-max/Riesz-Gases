import Ginibre.Dyn.QGDischarge

/-! All-radius cutoff witnesses from the constructive dB1 proof. -/

namespace Ginibre.Dyn.VanQG

open Filter MeasureTheory Set Topology
open Ginibre.ConfSpace Ginibre.Dyn.SectorLift
open Ginibre.Dyn.QGAssemble Ginibre.Dyn.QGDischarge GinibreLimit
open scoped ENNReal

noncomputable section

/-- The restriction of the original law to a single open-window count sector. -/
def sectorLaw (μ : Measure Conf) [IsFiniteMeasure μ] (R : ℕ+) (m : ℕ) :
    FiniteMeasure Conf :=
  ⟨μ.restrict (sectorSet (qgBall R) m), inferInstance⟩

theorem ginInf_orderedCutoffsAt (R : ℕ+) (m : ℕ) :
    ∃ P : ℕ → FiniteMeasure Conf,
      Monotone (fun k => (P k : Measure Conf)) ∧
      Tendsto P atTop (𝓝 (sectorLaw (ginInf : Measure Conf) R m)) ∧
      ∀ k,
        (P k : Measure Conf) ≤
          (ginInf : Measure Conf).restrict (sectorSet (qgBall R) m) ∧
        (let J := windowJoint (P k : Measure Conf) (qgBall R) m
         let G := windowReference (qgBall R) m
         ENNReal.ofReal (lowerConstant R m k) • J.fst.prod G ≤ J ∧
           J ≤ ENNReal.ofReal (upperConstant R m k) • J.fst.prod G) := by
  obtain ⟨s, L, hs, hL⟩ := diagonalExtraction_contract_holds R m
  have hOrder := limitOrderContract uncutConvergence_contract_holds
    finiteComparison_contract_holds productMarginalConvergence_contract_holds
  have hDefect := limitMassDefectContract uncutConvergence_contract_holds hOrder
    finiteMassDefectContract
  let P (k : ℕ) : FiniteMeasure Conf := (L k).map reinsert
  have hB : MeasurableSet (qgBall R) := Metric.isOpen_ball.measurableSet
  have hmap : (infiniteJoint R m : Measure (WindowSpace m)).map reinsert =
      (ginInf : Measure Conf).restrict (sectorSet (qgBall R) m) :=
    windowJoint_map_reinsert _ hB m
  have hPmono : Monotone (fun k => (P k : Measure Conf)) := by
    apply monotone_nat_of_le_succ
    intro k
    exact Measure.map_mono (hOrder R m s L hs hL k).2.2.1 (measurable_reinsert m)
  have hbound (k : ℕ) : (L k : Measure (WindowSpace m)) ≤ infiniteJoint R m :=
    (hOrder R m s L hs hL k).2.2.1.trans (hOrder R m s L hs hL k).2.2.2
  refine ⟨P, hPmono, ?_, fun k => ?_⟩
  · have hsup (A : Set Conf) (hA : MeasurableSet A) :
        (sectorLaw (ginInf : Measure Conf) R m : Measure Conf) A =
          ⨆ k, (P k : Measure Conf) A := by
      change ((ginInf : Measure Conf).restrict (sectorSet (qgBall R) m)) A = _
      rw [← hmap, Measure.map_apply (measurable_reinsert m) hA]
      simp only [P, FiniteMeasure.toMeasure_map, Measure.map_apply (measurable_reinsert m) hA]
      exact limit_apply_eq_iSup hOrder hDefect R m s L hs hL (measurable_reinsert m hA)
    apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
    intro f
    exact MonoClose.tendsto_lintegral_of_monotone_measure hPmono hsup
      f.continuous.measurable.coe_nnreal_ennreal
  · refine ⟨?_, ?_⟩
    · rw [← hmap]
      exact Measure.map_mono (hbound k) (measurable_reinsert m)
    · have hsupport := (hbound k).absolutelyContinuous.ae_le
        (ae_windowJoint (ginInf : Measure Conf) hB m)
      have hsymm := QGInherit.slotSymmetric_of_tendsto (hL k) (fun j => by
        rw [retainedJoint_eq_cutWindowJoint]
        exact QGInherit.cutWindowJoint_slotSymmetric (s j) (radiusReal R) m (k + 1))
      have hJ : windowJoint (P k : Measure Conf) (qgBall R) m = (L k : Measure (WindowSpace m)) :=
        symmetricLift_contract_holds R m (L k) hsupport (fun σ => by
          rw [permute_eq_slotPerm]; exact hsymm σ)
      dsimp only
      rw [hJ]
      have he : (referenceProduct R (L k) : Measure (WindowSpace m)) =
          (L k : Measure (WindowSpace m)).fst.prod (windowReference (qgBall R) m) := by
        rw [referenceProduct_toMeasure_eq]
        exact congrArg ((L k : Measure (WindowSpace m)).fst.prod) (reference_toMeasure_eq R m).symm
      rw [← he]
      exact ⟨(hOrder R m s L hs hL k).1, (hOrder R m s L hs hL k).2.1⟩

private theorem positive_radius (R : ℕ+) : 0 < radiusReal R := by
  exact_mod_cast R.pos

private theorem reference_eq (R : ℕ+) (m : ℕ) :
    windowReference (qgBall R) m = QGFinite.W (radiusReal R) m :=
  reference_toMeasure_eq R m

theorem lowerConstant_pos (R : ℕ+) (m k : ℕ) : 0 < QGAssemble.lowerConstant R m k :=
  ENNReal.ofReal_pos.mp ((comparison_constants_eq R m k).1 ▸
    (QGFinite.comparison_constants (positive_radius R) (k + 1) m).1)

theorem upperConstant_pos (R : ℕ+) (m k : ℕ) : 0 < QGAssemble.upperConstant R m k :=
  ENNReal.ofReal_pos.mp ((comparison_constants_eq R m k).2 ▸
    (QGFinite.comparison_constants (positive_radius R) (k + 1) m).2.2.1)

theorem orderedConstant_mass_bounds (R : ℕ+) (m k : ℕ) :
    let z := windowReference (qgBall R) m Set.univ
    ENNReal.ofReal (QGAssemble.lowerConstant R m k) * z ≤ 1 ∧
      1 ≤ ENNReal.ofReal (QGAssemble.upperConstant R m k) * z := by
  dsimp only
  have hR := positive_radius R
  let r := radiusReal R
  let v := QGFinite.W r m univ
  let a := QGFinite.lower r (k + 1) m
  let b := QGFinite.upper r (k + 1) m
  have hv : v ≠ 0 := (QGFinite.W_univ_pos hR m).ne'
  have hvt : v ≠ ⊤ := (QGFinite.W_univ_lt_top r m).ne
  have ha : 0 < a := by unfold a QGFinite.lower QGFinite.delta; positivity
  have hb : 0 < b := by unfold b QGFinite.upper; positivity
  have hLog : 0 ≤ QGFinite.LRadius r := by unfold QGFinite.LRadius; positivity
  have ha₁ : a ≤ 1 := by
    unfold a QGFinite.lower
    refine (mul_le_of_le_one_right (Real.exp_nonneg _) ?_).trans
      (Real.exp_le_one_iff.mpr (by
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hLog)
          (Nat.cast_nonneg _)))
    apply pow_le_one₀ (by unfold QGFinite.delta; positivity)
    unfold QGFinite.delta
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hb₁ : 1 ≤ b := by
    unfold b QGFinite.upper
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by positivity))
      (one_le_pow₀ (by norm_num))
  have hab : ENNReal.ofReal a ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal (ha₁.trans hb₁)
  rw [(comparison_constants_eq R m k).1, (comparison_constants_eq R m k).2, reference_eq]
  change ENNReal.ofReal a / (ENNReal.ofReal b * v) * v ≤ 1 ∧
    1 ≤ ENNReal.ofReal b / (ENNReal.ofReal a * v) * v
  have cancel (x y : ℝ≥0∞) :
      x / (y * v) * v = x / y := by
    calc x / (y * v) * v = (x * v) / (y * v) := by
          simp only [div_eq_mul_inv]
          ac_rfl
      _ = x / y := ENNReal.mul_div_mul_right x y hv hvt
  have ha₀ := (ENNReal.ofReal_pos.mpr ha).ne'
  have hb₀ := (ENNReal.ofReal_pos.mpr hb).ne'
  rw [cancel, cancel]
  exact ⟨(ENNReal.div_le_iff_le_mul (Or.inl hb₀) (Or.inl ENNReal.ofReal_ne_top)).2
    (by simpa using hab),
    (ENNReal.le_div_iff_mul_le (Or.inl ha₀) (Or.inl ENNReal.ofReal_ne_top)).2
      (by simpa using hab)⟩

end

end Ginibre.Dyn.VanQG

