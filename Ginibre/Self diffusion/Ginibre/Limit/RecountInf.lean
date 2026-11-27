import Ginibre.Limit.Palm
import Ginibre.Finite.Edge
















namespace Ginibre.Limit.RecountInf

open MeasureTheory Ginibre.ConfSpace Ginibre.ConfSpace.Campbell GinibrePalm GinibreLimit
open scoped ENNReal

noncomputable section

open Classical in
/-- `ξ + δ_v + δ_w` as a configuration. -/
def addTwo (ξ : Conf) (v w : ℂ) : Conf where
  toMeasure := ξ.toMeasure + Measure.dirac v + Measure.dirac w
  count_nat s hs hb := by
    obtain ⟨n, hn⟩ := ξ.count_nat s hs hb
    refine ⟨n + (if v ∈ s then 1 else 0) + (if w ∈ s then 1 else 0), ?_⟩
    simp only [Measure.add_apply, hn, Measure.dirac_apply' _ hs, Set.indicator, Pi.one_apply]
    split_ifs <;> simp

lemma addTwo_toMeasure (ξ : Conf) (v w : ℂ) :
    (addTwo ξ v w).toMeasure = ξ.toMeasure + Measure.dirac v + Measure.dirac w := rfl

/-- Conf analogue of `Ginibre.Finite.markView`: tag at the first mark, the other two marks
returned to the configuration. -/
def markViewC (z : (Fin 3 → ℂ) × Conf) : ℂ × Conf :=
  (z.1 0, addTwo z.2 (z.1 1) (z.1 2))

lemma measurable_markViewC : Measurable markViewC := by
  refine ((measurable_pi_apply 0).comp measurable_fst).prodMk ?_
  rw [measurable_iff_toMeasure]
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simp only [addTwo_toMeasure, Measure.add_apply, Measure.dirac_apply' _ hS]
  refine (((Measure.measurable_coe hS).comp (measurable_toMeasure.comp measurable_snd)).add ?_).add
    ?_
  · exact (measurable_const.indicator hS).comp ((measurable_pi_apply 1).comp measurable_fst)
  · exact (measurable_const.indicator hS).comp ((measurable_pi_apply 2).comp measurable_fst)

/-- The retained test on `(marks, remainder)` at the Conf level (Conf analogue of
`Ginibre.Finite.T3`): marks in `B(a,4L)`, remainder count in `B(a,4L)` at most `K₀`, times the
energy at the tag. -/
def T3c (L M : ℝ) (a : ℂ) (G : ℂ × Conf → ℝ≥0∞) (z : (Fin 3 → ℂ) × Conf) : ℝ≥0∞ :=
  if (∀ j, ‖z.1 j - a‖ < 4 * L) ∧ z.2.toMeasure (Metric.ball a (4 * L)) ≤ (Ginibre.Finite.K0 M : ℝ≥0∞)
  then G (markViewC z) else 0

/-- The first-Campbell integrand `1_{B(a,4L)}(x) G(x, ξ − δ_x)` (Conf analogue of the right side of
`Ginibre.Finite.gamma1_eq_orderedSum`). -/
def T1c (L : ℝ) (a : ℂ) (G : ℂ × Conf → ℝ≥0∞) (z : (Fin 1 → ℂ) × Conf) : ℝ≥0∞ :=
  if ‖z.1 0 - a‖ < 4 * L then G (z.1 0, z.2) else 0

lemma measurable_T3c {L M : ℝ} {a : ℂ} {G : ℂ × Conf → ℝ≥0∞} (hG : Measurable G) :
    Measurable (T3c L M a G) := by
  refine Measurable.ite ?_ (hG.comp measurable_markViewC) measurable_const
  refine measurableSet_setOfPred.2 (Measurable.and ?_ ?_)
  · exact Measurable.forall fun j => Ginibre.Finite.measurable_lt_prop
      (by fun_prop : Measurable fun z : (Fin 3 → ℂ) × Conf => ‖z.1 j - a‖) measurable_const
  · exact measurableSet_setOfPred.1
      (measurableSet_le ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
        (measurable_toMeasure.comp measurable_snd)) measurable_const)

lemma measurable_T1c {L : ℝ} {a : ℂ} {G : ℂ × Conf → ℝ≥0∞} (hG : Measurable G) :
    Measurable (T1c L a G) := by
  refine Measurable.ite ?_ (hG.comp ?_) measurable_const
  · exact measurableSet_lt (by fun_prop) measurable_const
  · exact (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)

/-! ## Per-configuration occurrence bound -/

/-- Total mass of `ξ` on a Borel `B` is the occurrence count. -/
lemma tsum_occ_ball (ξ : Conf) {B : Set ℂ} (hB : MeasurableSet B) :
    ∑' u : Occ ξ, B.indicator (1 : ℂ → ℝ≥0∞) u.1 = ξ.toMeasure B := by
  rw [← lintegral_eq_tsum_occ ξ (B.indicator (1 : ℂ → ℝ≥0∞)), lintegral_indicator_one hB]

lemma conf_tuple_ball {k : ℕ} (x : Fin k → ℂ) {B : Set ℂ} (hB : MeasurableSet B)
    (h : ∀ j, x j ∈ B) : Ginibre.Finite.conf x B = k := by
  simp [Ginibre.Finite.conf, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply' _ hB, h]

lemma addTwo_erase (ξ : Conf) (ι : Fin 3 ↪ Occ ξ) :
    addTwo (erase ξ ι) (ι 1).1 (ι 2).1 = eraseAt ξ (ι 0).1 := by
  have h1 : ξ.toMeasure = (eraseAt ξ (ι 0).1).toMeasure + Measure.dirac (ι 0).1 :=
    eraseAt_add ξ _ (one_le_of_occ ξ (ι 0))
  have h2 := erase_add_conf ξ ι
  refine eq_of_add_conf (k := 1) (ξ := ξ) (fun _ => (ι 0).1) ?_ ?_
  · rw [h2, addTwo_toMeasure]
    simp only [Ginibre.Finite.conf, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_const,
      Finset.card_singleton, one_smul, tuple]
    abel
  · rw [h1]; simp [Ginibre.Finite.conf]

open Classical in
/-- **Per-configuration recount.**  `Σ_ι T3c ≤ m² Σ_u 1_{B(a,4L)}(u) G(u, ξ − δ_u)` with
`m = K₀ + 3`, the sums running over ordered occurrence triples / single occurrences. -/
theorem recount_occSum (L M : ℝ) (a : ℂ) (G : ℂ × Conf → ℝ≥0∞) (ξ : Conf) :
    ∑' ι : Fin 3 ↪ Occ ξ, T3c L M a G (tuple ξ ι, erase ξ ι) ≤
      ((Ginibre.Finite.K0 M + 3) ^ 2 : ℕ) *
        ∑' u : Occ ξ, (if ‖u.1 - a‖ < 4 * L then G (u.1, eraseAt ξ u.1) else 0) := by
  set B : Set ℂ := Metric.ball a (4 * L) with hBdef
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hmem : ∀ x : ℂ, x ∈ B ↔ ‖x - a‖ < 4 * L := fun x => by
    simp [hBdef, dist_eq_norm]
  set m : ℕ := Ginibre.Finite.K0 M + 3 with hm
  let S : Occ ξ → ℝ≥0∞ := fun v => B.indicator (1 : ℂ → ℝ≥0∞) v.1
  let A : Occ ξ → ℝ≥0∞ := fun u =>
    if u.1 ∈ B ∧ ξ.toMeasure B ≤ (m : ℝ≥0∞) then G (u.1, eraseAt ξ u.1) else 0
  have hS : ∑' v, S v = ξ.toMeasure B := tsum_occ_ball ξ hB
  have hpt : ∀ ι : Fin 3 ↪ Occ ξ,
      T3c L M a G (tuple ξ ι, erase ξ ι) ≤ A (ι 0) * (S (ι 1) * S (ι 2)) := by
    intro ι
    unfold T3c
    split_ifs with h
    · obtain ⟨hp, hc⟩ := h
      have hpB : ∀ j, (ι j).1 ∈ B := fun j => (hmem _).2 (hp j)
      have hξ := erase_add_conf ξ ι
      have hball : ξ.toMeasure B = (erase ξ ι).toMeasure B + 3 := by
        have := congrArg (fun μ : Measure ℂ => μ B) hξ
        simp only [Measure.add_apply] at this
        rw [this, conf_tuple_ball (tuple ξ ι) hB hpB]
        norm_num
      have hle : ξ.toMeasure B ≤ (m : ℝ≥0∞) := by
        rw [hball, hm]
        push_cast
        exact add_le_add_left hc 3
      have hA : A (ι 0) = G ((ι 0).1, eraseAt ξ (ι 0).1) := by
        simp only [A, hpB 0, hle, and_self, ite_true]
      have hS1 : S (ι 1) = 1 := by simp [S, hpB 1]
      have hS2 : S (ι 2) = 1 := by simp [S, hpB 2]
      rw [hA, hS1, hS2, mul_one, mul_one]
      have := addTwo_erase ξ ι
      simp only [markViewC, tuple, this]
      exact le_rfl
    · exact bot_le
  have hinj : Function.Injective fun ι : Fin 3 ↪ Occ ξ => (ι 0, (ι 1, ι 2)) := by
    intro ι κ h
    simp only [Prod.mk.injEq] at h
    refine Function.Embedding.ext fun j => ?_
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  calc ∑' ι : Fin 3 ↪ Occ ξ, T3c L M a G (tuple ξ ι, erase ξ ι)
      ≤ ∑' ι : Fin 3 ↪ Occ ξ, A (ι 0) * (S (ι 1) * S (ι 2)) := ENNReal.tsum_le_tsum hpt
    _ ≤ ∑' p : Occ ξ × (Occ ξ × Occ ξ), A p.1 * (S p.2.1 * S p.2.2) :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj
          (fun p : Occ ξ × (Occ ξ × Occ ξ) => A p.1 * (S p.2.1 * S p.2.2))
    _ = ∑' u : Occ ξ, A u * (ξ.toMeasure B * ξ.toMeasure B) := by
        rw [ENNReal.tsum_prod']
        refine tsum_congr fun u => ?_
        show ∑' b : Occ ξ × Occ ξ, A u * (S b.1 * S b.2) = _
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod', ← hS]
        congr 1
        simp_rw [ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_mul_right]
    _ ≤ ∑' u : Occ ξ, (m ^ 2 : ℕ) *
          (if ‖u.1 - a‖ < 4 * L then G (u.1, eraseAt ξ u.1) else 0) := by
        refine ENNReal.tsum_le_tsum fun u => ?_
        by_cases h : u.1 ∈ B ∧ ξ.toMeasure B ≤ (m : ℝ≥0∞)
        · have hu : ‖u.1 - a‖ < 4 * L := (hmem _).1 h.1
          simp only [A, h, and_self, ite_true, hu]
          calc G (u.1, eraseAt ξ u.1) * (ξ.toMeasure B * ξ.toMeasure B)
              ≤ G (u.1, eraseAt ξ u.1) * ((m : ℝ≥0∞) * (m : ℝ≥0∞)) := by
                gcongr <;> exact h.2
            _ = _ := by push_cast; ring
        · simp only [A, h, ite_false, zero_mul]
          exact bot_le
    _ = _ := ENNReal.tsum_mul_left

/-! ## Integrated form against `Gamma` -/

/-- **Conf-level recount** (`Gamma P 3` against `Gamma P 1`), for every measure `P` on `Conf`. -/
theorem recount_Gamma (P : Measure Conf) (L M : ℝ) (a : ℂ) {G : ℂ × Conf → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ y, T3c L M a G y ∂Gamma P 3 ≤ ((Ginibre.Finite.K0 M + 3) ^ 2 : ℕ) *
      ∫⁻ y, T1c L a G y ∂Gamma P 1 := by
  rw [lintegral_Gamma P 3 _ (measurable_T3c hG), lintegral_Gamma_one P (measurable_T1c hG),
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_mono fun ξ => ?_
  refine (recount_occSum L M a G ξ).trans ?_
  rw [lintegral_eq_tsum_occ ξ (fun z => T1c L a G (fun _ => z, eraseAt ξ z))]
  exact le_rfl

/-- The `ginInf` instance. -/
theorem recount_ginInf (L M : ℝ) (a : ℂ) {G : ℂ × Conf → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, T3c L M a G y ∂Gamma (ginInf : Measure Conf) 3 ≤
      ((Ginibre.Finite.K0 M + 3) ^ 2 : ℕ) *
        ∫⁻ y, T1c L a G y ∂Gamma (ginInf : Measure Conf) 1 :=
  recount_Gamma _ L M a hG

end

end Ginibre.Limit.RecountInf
