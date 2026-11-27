import Ginibre.Limit.TheoremD

/-! # Uniform count moments for the finite and infinite Ginibre laws

The factorial bound passes to the weak limit on open windows by lower semicontinuity of
their integer counts. Outer regularity then gives the bound on bounded Borel windows.
-/

namespace GinibreLimit

open Filter MeasureTheory Set Topology
open Ginibre.ConfSpace Ginibre.Finite Moments
open scoped ENNReal

noncomputable section

/-- The finite laws indexed by `some N`, with the infinite law at `none`. -/
def law : Option ℕ → ProbabilityMeasure Conf
  | some N => gin N
  | none => ginInf

private lemma facCount_le_of_count_le (k : ℕ) {A B : Set ℂ} {ξ η : Conf}
    (h : ξ.toMeasure A ≤ η.toMeasure B) : facCount k A ξ ≤ facCount k B η :=
  Finset.prod_le_prod fun _ _ => tsub_le_tsub_right h _

private lemma count_eventually_ge (ξ : Conf) {U : Set ℂ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) : ∀ᶠ η in 𝓝 ξ, ξ.toMeasure U ≤ η.toMeasure U := by
  obtain ⟨n, hn⟩ := ξ.count_nat U hU.measurableSet hb
  cases n with
  | zero => simp [hn]
  | succ n =>
    have hlt : (n : ℝ≥0∞) < ξ.toMeasure U := by
      rw [hn]
      exact_mod_cast Nat.lt_succ_self n
    filter_upwards [lowerSemicontinuous_count_open hU ξ _ hlt] with η hη
    obtain ⟨m, hm⟩ := η.count_nat U hU.measurableSet hb
    rw [hn, hm]
    change (n : ℝ≥0∞) < η.toMeasure U at hη
    rw [hm] at hη
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hη : n < m)

private theorem lintegral_facCount_open_ginInf_le (k : ℕ) {U : Set ℂ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) :
    ∫⁻ ξ, facCount k U ξ ∂(ginInf : Measure Conf) ≤
      (ENNReal.ofReal Real.pi⁻¹ * volume U) ^ k := by
  let f (ξ : Conf) := (facCount k U ξ).toReal
  have hf : Measurable f := (measurable_facCount k hU.measurableSet).ennreal_toReal
  have hopen (r : ℝ) : IsOpen {ξ | r < f ξ} := by
    refine isOpen_iff_mem_nhds.2 fun ξ hξ => ?_
    filter_upwards [count_eventually_ge ξ hU hb] with η hη
    exact lt_of_lt_of_le hξ (ENNReal.toReal_mono
      (facCount_lt_top k hU.measurableSet hb η).ne (facCount_le_of_count_le k hη))
  have hlayer (P : Measure Conf) :
      ∫⁻ ξ, facCount k U ξ ∂P = ∫⁻ r in Ioi 0, P {ξ | r < f ξ} := by
    calc
      _ = ∫⁻ ξ, ENNReal.ofReal (f ξ) ∂P :=
        lintegral_congr fun ξ => (ENNReal.ofReal_toReal (facCount_lt_top k hU.measurableSet hb ξ).ne).symm
      _ = _ := lintegral_eq_lintegral_meas_lt P
        (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hf.aemeasurable
  calc
    _ = ∫⁻ r in Ioi 0, (ginInf : Measure Conf) {ξ | r < f ξ} := hlayer _
    _ ≤ ∫⁻ r in Ioi 0, liminf (fun N => (gin N : Measure Conf) {ξ | r < f ξ}) atTop :=
      lintegral_mono fun r => ProbabilityMeasure.le_liminf_measure_open_of_tendsto
        unmarked_tendsto (hopen r)
    _ ≤ liminf (fun N => ∫⁻ r in Ioi 0, (gin N : Measure Conf) {ξ | r < f ξ}) atTop :=
      lintegral_liminf_le fun N => Antitone.measurable fun a b hab =>
        measure_mono fun ξ (hξ : b < f ξ) => (lt_of_le_of_lt hab hξ : a < f ξ)
    _ = liminf (fun N => ∫⁻ ξ, facCount k U ξ ∂(gin N : Measure Conf)) atTop := by
      simp_rw [hlayer (gin _ : Measure Conf)]
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun N =>
      lintegral_facCount_gin_le N k hU.measurableSet)

/-- The infinite law's factorial moment bound on every bounded window. -/
theorem lintegral_facCount_ginInf_le (k : ℕ) {D : Set ℂ} (hb : Bornology.IsBounded D) :
    ∫⁻ ξ, facCount k D ξ ∂(ginInf : Measure Conf) ≤
      (ENNReal.ofReal Real.pi⁻¹ * volume D) ^ k := by
  let A : Measure ℂ := ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℂ)
  let : A.OuterRegular := Measure.OuterRegular.smul _ ENNReal.ofReal_ne_top
  have hA (S : Set ℂ) : A S = ENNReal.ofReal Real.pi⁻¹ * volume S := by
    change (ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℂ)) S = _
    rw [Measure.smul_apply, smul_eq_mul]
  have hd : A D ≠ ⊤ := by
    rw [hA]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.measure_lt_top.ne
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : ℂ)
  have hε (ε : ℝ≥0∞) (hε0 : 0 < ε) :
      ∫⁻ ξ, facCount k D ξ ∂(ginInf : Measure Conf) ≤ (A D + ε) ^ k := by
    obtain ⟨V, hDV, hVo, hV⟩ := D.exists_isOpen_lt_add hd hε0.ne'
    let U := V ∩ Metric.ball 0 R
    have hUo : IsOpen U := hVo.inter Metric.isOpen_ball
    have hUb : Bornology.IsBounded U := Metric.isBounded_ball.subset inter_subset_right
    calc
      _ ≤ ∫⁻ ξ, facCount k U ξ ∂(ginInf : Measure Conf) :=
        lintegral_mono fun ξ => facCount_le_of_count_le k (measure_mono (subset_inter hDV hR))
      _ ≤ (A U) ^ k := by
        rw [hA]
        exact lintegral_facCount_open_ginInf_le k hUo hUb
      _ ≤ _ := by
        gcongr
        exact (measure_mono (s := U) (t := V) inter_subset_left).trans hV.le
  have hAdd : Tendsto (fun ε : ℝ≥0∞ => A D + ε) (𝓝[>] 0) (𝓝 (A D)) := by
    have hId : Tendsto (fun ε : ℝ≥0∞ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero] using tendsto_const_nhds.add hId
  rw [← hA]
  exact ge_of_tendsto (ENNReal.Tendsto.pow (n := k) hAdd)
    (eventually_nhdsWithin_of_forall fun ε hε0 => hε ε hε0)

/-- A common falling-factorial moment bound for the whole family. -/
theorem lintegral_facCount_law_le (κ : Option ℕ) (k : ℕ) {D : Set ℂ} (hD : MeasurableSet D)
    (hb : Bornology.IsBounded D) :
    ∫⁻ ξ, facCount k D ξ ∂(law κ : Measure Conf) ≤
      (ENNReal.ofReal Real.pi⁻¹ * volume D) ^ k := by
  cases κ with
  | none => exact lintegral_facCount_ginInf_le k hb
  | some N => exact lintegral_facCount_gin_le N k hD

private lemma exp_count_series (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ENNReal.ofReal (Real.exp (t * (n : ℝ))) =
      ∑' k : ℕ, ((k.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp t - 1) ^ k) *
        (n.descFactorial k : ℝ≥0∞) := by
  let u := ENNReal.ofReal (Real.exp t - 1)
  have hu : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
  have hbase : ENNReal.ofReal (Real.exp t) = u + 1 := by
    change _ = ENNReal.ofReal (Real.exp t - 1) + 1
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hu zero_le_one, sub_add_cancel]
  rw [mul_comm t, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le, hbase]
  change (u + 1) ^ n = ∑' k : ℕ,
    ((k.factorial : ℝ≥0∞)⁻¹ * u ^ k) * (n.descFactorial k : ℝ≥0∞)
  rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun k hk => by
    have hnk : n < k := by simp only [Finset.mem_range] at hk; omega
    simp [Nat.descFactorial_of_lt hnk]), add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  calc
    _ = u ^ k * ((k.factorial : ℝ≥0∞)⁻¹ * ((k.factorial : ℝ≥0∞) * n.choose k)) := by
      rw [ENNReal.inv_mul_cancel_left (by exact_mod_cast k.factorial_ne_zero)
        (ENNReal.natCast_ne_top _)]
    _ = _ := by ac_rfl

/-- The exponential count moment at nonnegative parameter, uniformly over the finite and infinite laws. -/
theorem lintegral_exp_count_law_le (κ : Option ℕ) {D : Set ℂ} (hD : MeasurableSet D)
    (hb : Bornology.IsBounded D) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * (ξ.toMeasure D).toReal)) ∂(law κ : Measure Conf) ≤
      ENNReal.ofReal (Real.exp (Real.pi⁻¹ * (volume D).toReal * (Real.exp t - 1))) := by
  let u := ENNReal.ofReal (Real.exp t - 1)
  let b := ENNReal.ofReal Real.pi⁻¹ * volume D
  let a := Real.pi⁻¹ * (volume D).toReal * (Real.exp t - 1)
  have hpt (ξ : Conf) :
      ENNReal.ofReal (Real.exp (t * (ξ.toMeasure D).toReal)) =
        ∑' k : ℕ, ((k.factorial : ℝ≥0∞)⁻¹ * u ^ k) * facCount k D ξ := by
    obtain ⟨n, hn⟩ := ξ.count_nat D hD hb
    simp_rw [hn, ENNReal.toReal_natCast, facCount_eq (k := _) hn]
    exact exp_count_series t ht n
  have hm (k : ℕ) : Measurable (fun ξ => ((k.factorial : ℝ≥0∞)⁻¹ * u ^ k) * facCount k D ξ) :=
    measurable_const.mul (measurable_facCount k hD)
  have ha : 0 ≤ a := mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp ht))
  have hab : u * b = ENNReal.ofReal a := by
    have hvol : volume D = ENNReal.ofReal (volume D).toReal :=
      (ENNReal.ofReal_toReal hb.measure_lt_top.ne).symm
    change ENNReal.ofReal (Real.exp t - 1) * (ENNReal.ofReal Real.pi⁻¹ * volume D) = _
    rw [hvol, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
      ← ENNReal.ofReal_mul (sub_nonneg.mpr (Real.one_le_exp ht))]
    congr 1
    exact mul_comm _ _
  calc
    _ = ∑' k : ℕ, ((k.factorial : ℝ≥0∞)⁻¹ * u ^ k) *
        ∫⁻ ξ, facCount k D ξ ∂(law κ : Measure Conf) := by
      rw [lintegral_congr hpt, lintegral_tsum (fun k => (hm k).aemeasurable)]
      simp_rw [lintegral_const_mul _ (measurable_facCount _ hD)]
    _ ≤ ∑' k : ℕ, ((k.factorial : ℝ≥0∞)⁻¹ * u ^ k) * b ^ k := by
      refine ENNReal.tsum_le_tsum fun k => ?_
      gcongr
      exact lintegral_facCount_law_le κ k hD hb
    _ = ∑' k : ℕ, ENNReal.ofReal (a ^ k / (k.factorial : ℝ)) := by
      refine tsum_congr fun k => ?_
      rw [mul_assoc, ← mul_pow, hab, factorial_inv_eq, ← ENNReal.ofReal_pow ha,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ = ENNReal.ofReal (Real.exp a) := by
      have hs : HasSum (fun k : ℕ => a ^ k / (k.factorial : ℝ)) (Real.exp a) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp a
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable, hs.tsum_eq]

/-- All natural count powers have a common finite upper bound. -/
theorem lintegral_count_pow_law_le (κ : Option ℕ) (p : ℕ) {D : Set ℂ} (hD : MeasurableSet D)
    (hb : Bornology.IsBounded D) :
    ∫⁻ ξ, ξ.toMeasure D ^ p ∂(law κ : Measure Conf) ≤
      (p.factorial : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (Real.pi⁻¹ * (volume D).toReal * (Real.exp 1 - 1))) := by
  have hpt (ξ : Conf) : ξ.toMeasure D ^ p ≤ (p.factorial : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (1 * (ξ.toMeasure D).toReal)) := by
    let x := (ξ.toMeasure D).toReal
    calc
      _ = ENNReal.ofReal (x ^ p) := by
        rw [ENNReal.ofReal_pow (show 0 ≤ x from ENNReal.toReal_nonneg),
          ENNReal.ofReal_toReal (ξ.lt_top_of_bounded hb).ne]
      _ ≤ _ := by
        rw [one_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ Real.exp x * (p.factorial : ℝ) :=
            (div_le_iff₀ (by positivity)).1 (Real.pow_div_factorial_le_exp x ENNReal.toReal_nonneg p)
          _ = _ := mul_comm _ _
  have hm : Measurable fun ξ : Conf =>
      ENNReal.ofReal (Real.exp (1 * (ξ.toMeasure D).toReal)) :=
    (Real.measurable_exp.comp
      (measurable_const.mul (measurable_count hD).ennreal_toReal)).ennreal_ofReal
  calc
    _ ≤ ∫⁻ ξ, (p.factorial : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (1 * (ξ.toMeasure D).toReal)) ∂(law κ : Measure Conf) :=
      lintegral_mono hpt
    _ ≤ _ := by
      rw [lintegral_const_mul _ hm]
      gcongr
      exact lintegral_exp_count_law_le κ hD hb zero_le_one

/-- The explicit sixth-moment bound for cubic count tests in bounded marked windows. -/
theorem lintegral_count_six_law_le (κ : Option ℕ) {D : Set ℂ} (hD : MeasurableSet D)
    (hb : Bornology.IsBounded D) :
    ∫⁻ ξ, ξ.toMeasure D ^ 6 ∂(law κ : Measure Conf) ≤
      720 * ENNReal.ofReal (Real.exp (Real.pi⁻¹ * (volume D).toReal * (Real.exp 1 - 1))) := by
  simpa [Nat.factorial] using lintegral_count_pow_law_le κ 6 hD hb

/-- Each count power is integrable as a real function. -/
theorem integrable_count_pow_law (κ : Option ℕ) (p : ℕ) {D : Set ℂ} (hD : MeasurableSet D)
    (hb : Bornology.IsBounded D) :
    Integrable (fun ξ : Conf => (ξ.toMeasure D).toReal ^ p) (law κ : Measure Conf) := by
  have hfin : (∫⁻ ξ, ξ.toMeasure D ^ p ∂(law κ : Measure Conf)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
      (lintegral_count_pow_law_le κ p hD hb)
  simpa only [ENNReal.toReal_pow] using
    integrable_toReal_of_lintegral_ne_top ((measurable_count hD).pow_const p).aemeasurable hfin

end
end GinibreLimit
