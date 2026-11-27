import Ginibre.Conf.Polish
import Ginibre.Finite.FactExp
import Ginibre.Finite.Gaudin
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Tightness of the finite Ginibre laws on the vague configuration space -/

namespace GinibreLimit

open Filter MeasureTheory Set Topology
open Ginibre.ConfSpace Ginibre.Finite
open scoped ENNReal

noncomputable section

/-- The finite Ginibre law on configurations, obtained by forgetting the tuple labels. -/
def gin (N : ℕ) : ProbabilityMeasure Conf :=
  ProbabilityMeasure.map ⟨finLaw N, inferInstance⟩ (ofTuple (N := N))

@[simp] theorem gin_toMeasure (N : ℕ) :
    (gin N : Measure Conf) = Measure.map (ofTuple (N := N)) (finLaw N) := rfl

/-- The expected count in a Borel set is the integral of the finite one-point density. -/
theorem lintegral_count_gin (N : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    ∫⁻ ξ, ξ.toMeasure B ∂(gin N : Measure Conf) =
      ∫⁻ z in B, ENNReal.ofReal (Kfin N z z).re := by
  classical
  rw [gin_toMeasure, lintegral_map (measurable_count hB) (measurable_ofTuple N)]
  cases N with
  | zero => simp [conf, Kfin]
  | succ n =>
    let h : ℂ → ℝ≥0∞ := B.indicator 1
    have hm : Measurable h := measurable_const.indicator hB
    have hsum (x : Fin (n + 1) → ℂ) :
        (ofTuple x).toMeasure B = orderedSum (prodF h 1) x := by
      simp only [ofTuple_toMeasure, conf, Measure.coe_finsetSum, Finset.sum_apply,
        Measure.dirac_apply' _ hB, h, orderedSum, prodF, Fin.prod_univ_one, Function.comp_apply]
      exact (Fintype.sum_equiv Equiv.uniqueEmbeddingEquivResult
        (fun i : Fin 1 ↪ Fin (n + 1) => B.indicator 1 (x (i 0)))
        (fun i : Fin (n + 1) => B.indicator 1 (x i)) (fun _ => rfl)).symm
    let density : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (Kfin (n + 1) z z).re
    calc
      ∫⁻ x, (ofTuple x).toMeasure B ∂finLaw (n + 1) =
          ∫⁻ x, orderedSum (prodF h 1) x ∂finLaw (n + 1) := lintegral_congr hsum
      _ = ∫⁻ p : Fin 1 → ℂ, rhoK 1 (n + 1 - 1) p * ∏ i, h (p i) :=
          orderedSum_prodF_eq (Nat.succ_pos n) hm
      _ = ∫⁻ p : Fin 1 → ℂ,
          (fun z => density z * h z) (MeasurableEquiv.funUnique (Fin 1) ℂ p) := by
        apply lintegral_congr
        intro p
        simp [density, Gaudin.rhoK_one, Matrix.det_unique, Nat.add_comm]
      _ = ∫⁻ z, density z * h z :=
        (volume_preserving_funUnique (Fin 1) ℂ).lintegral_comp_emb
          (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding (fun z => density z * h z)
      _ = ∫⁻ z in B, ENNReal.ofReal (Kfin (n + 1) z z).re := by
        rw [← lintegral_indicator hB]
        apply lintegral_congr
        intro z
        by_cases hz : z ∈ B <;> simp [density, h, hz]

private theorem integral_count_gin_eq_toReal (N : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    ∫ ξ, (ξ.toMeasure B).toReal ∂(gin N : Measure Conf) =
      (∫⁻ ξ, ξ.toMeasure B ∂(gin N : Measure Conf)).toReal := by
  have hm := measurable_count hB
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    hm.ennreal_toReal.aestronglyMeasurable]
  congr 1
  rw [gin_toMeasure, lintegral_map hm.ennreal_toReal.ennreal_ofReal (measurable_ofTuple N),
    lintegral_map hm (measurable_ofTuple N)]
  apply lintegral_congr
  intro x
  rw [ofTuple_toMeasure, conf_apply_eq_card x hB, ENNReal.ofReal_toReal (ENNReal.natCast_ne_top _)]

/-- The first-moment identity in real-valued integral form. -/
theorem integral_count_gin (N : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    ∫ ξ, (ξ.toMeasure B).toReal ∂(gin N : Measure Conf) =
      ∫ z in B, (Kfin N z z).re := by
  rw [integral_count_gin_eq_toReal N hB, lintegral_count_gin N hB]
  symm
  have hnonneg (z : ℂ) : 0 ≤ (Kfin N z z).re := by
    rw [Kfin_diag, Complex.ofReal_re]
    positivity
  have hm : Measurable fun z : ℂ => (Kfin N z z).re := by
    simp_rw [Kfin_diag, Complex.ofReal_re]
    fun_prop
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg) hm.aestronglyMeasurable

/-- Uniform first moment of the count in an open ball of nonnegative radius. -/
theorem lintegral_count_ball_gin_le (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ ξ, ξ.toMeasure (Metric.ball (0 : ℂ) r) ∂(gin N : Measure Conf) ≤
      ENNReal.ofReal (r ^ 2) := by
  rw [lintegral_count_gin N Metric.isOpen_ball.measurableSet]
  calc
    ∫⁻ z in Metric.ball (0 : ℂ) r, ENNReal.ofReal (Kfin N z z).re ≤
        ∫⁻ _ in Metric.ball (0 : ℂ) r, ENNReal.ofReal Real.pi⁻¹ :=
          lintegral_mono fun z => ENNReal.ofReal_le_ofReal (Kfin_diag_re_le N z)
    _ = ENNReal.ofReal (r ^ 2) := by
      rw [setLIntegral_const, Complex.volume_ball, ← ENNReal.ofReal_pow hr, mul_left_comm,
        ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
        inv_mul_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one, mul_one]

/-- The same uniform ball count bound for the real-valued expectation. -/
theorem integral_count_ball_gin_le (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ ξ, (ξ.toMeasure (Metric.ball (0 : ℂ) r)).toReal ∂(gin N : Measure Conf) ≤ r ^ 2 := by
  rw [integral_count_gin_eq_toReal N Metric.isOpen_ball.measurableSet]
  simpa only [ENNReal.toReal_ofReal (sq_nonneg r)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_count_ball_gin_le N hr)

/-- The finite Ginibre laws are uniformly tight in the vague topology. -/
theorem isTightMeasureSet_gin : IsTightMeasureSet (range fun N => (gin N : Measure Conf)) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2
  intro ε hε
  by_cases hεtop : ε = ⊤
  · exact ⟨∅, isCompact_empty, fun _ _ => hεtop ▸ le_top⟩
  let budget (j : ℕ) : ℝ≥0∞ := (ε * (2 : ℝ≥0∞)⁻¹) * (2⁻¹ : ℝ≥0∞) ^ j
  have hbudget0 (j : ℕ) : budget j ≠ 0 := by
    have hhalf : (2 : ℝ≥0∞)⁻¹ ≠ 0 := by norm_num
    exact (ENNReal.mul_pos (ENNReal.mul_pos hε.ne' hhalf).ne'
      (ENNReal.pow_pos hhalf.bot_lt j).ne').ne'
  have hbudgetTop (j : ℕ) : budget j ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hεtop (by norm_num))
      (ENNReal.pow_ne_top (by norm_num))
  have hsum : ∑' j, budget j = ε := by
    simp only [budget, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_assoc]
    rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  let bound (j : ℕ) := ENNReal.ofReal (((j : ℝ) + 1) ^ 2)
  have hchoice (j : ℕ) : ∃ k : ℕ, (k : ℝ≥0∞) ≠ 0 ∧ bound j ≤ (k : ℝ≥0∞) * budget j := by
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top
      (x := bound j) ENNReal.ofReal_ne_top (hbudget0 j))
    exact ⟨k, (zero_le.trans_lt hk).ne',
      (ENNReal.div_le_iff_le_mul (Or.inl (hbudget0 j)) (Or.inl (hbudgetTop j))).1 hk.le⟩
  choose cap hcap0 hcap using hchoice
  refine ⟨CompactCaps.capped cap, CompactCaps.isCompact_capped cap, ?_⟩
  rintro _ ⟨N, rfl⟩
  let exceed (j : ℕ) : Set Conf :=
    {ξ | (cap j : ℝ≥0∞) < ξ.toMeasure (CompactCaps.capBall j)}
  have hcompl : (CompactCaps.capped cap)ᶜ = ⋃ j, exceed j := by
    ext ξ
    simp [CompactCaps.capped, exceed, not_le]
  have htail (j : ℕ) : (gin N : Measure Conf) (exceed j) ≤ budget j := by
    refine (ENNReal.mul_le_mul_iff_right (hcap0 j) (ENNReal.natCast_ne_top _)).1 ?_
    calc
      _ ≤ (cap j : ℝ≥0∞) *
          (gin N : Measure Conf) {ξ | (cap j : ℝ≥0∞) ≤ ξ.toMeasure (CompactCaps.capBall j)} := by
        gcongr
        intro ξ h
        change (cap j : ℝ≥0∞) ≤ ξ.toMeasure (CompactCaps.capBall j)
        exact le_of_lt (show (cap j : ℝ≥0∞) < ξ.toMeasure (CompactCaps.capBall j) from h)
      _ ≤ ∫⁻ ξ, ξ.toMeasure (CompactCaps.capBall j) ∂(gin N : Measure Conf) :=
        mul_meas_ge_le_lintegral (measurable_count Metric.isOpen_ball.measurableSet) _
      _ ≤ bound j := lintegral_count_ball_gin_le N (by positivity)
      _ ≤ _ := hcap j
  rw [hcompl]
  exact (measure_iUnion_le exceed).trans ((ENNReal.tsum_le_tsum htail).trans_eq hsum)

/-- The finite Ginibre laws have compact closure in the weak topology. -/
theorem isCompact_closure_range_gin : IsCompact (closure (range gin)) := by
  apply isCompact_closure_of_isTightMeasureSet
  convert isTightMeasureSet_gin using 1
  ext μ
  simp only [mem_ofPred_eq, mem_range]
  constructor
  · rintro ⟨ν, ⟨N, rfl⟩, rfl⟩
    exact ⟨N, rfl⟩
  · rintro ⟨N, rfl⟩
    exact ⟨gin N, ⟨N, rfl⟩, rfl⟩

/-- Every sequence drawn from the finite Ginibre family has a weakly convergent subsequence. -/
theorem exists_tendsto_subseq_gin (s : ℕ → ℕ) :
    ∃ μ : ProbabilityMeasure Conf, μ ∈ closure (range gin) ∧
      ∃ t : ℕ → ℕ, StrictMono t ∧ Tendsto (gin ∘ s ∘ t) atTop (𝓝 μ) :=
  isCompact_closure_range_gin.isSeqCompact (fun n => subset_closure (mem_range_self (s n)))

end

end GinibreLimit
