import Ginibre.Witness.Basic



























open MeasureTheory Filter Topology Finset

namespace GinibreWindow

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A pointwise tsum of measurable real functions, summable at every point, is measurable. -/
lemma measurable_tsum_of_summable {f : ℕ → Ω → ℝ} (hf : ∀ i, Measurable (f i))
    (hs : ∀ ω, Summable fun i => f i ω) : Measurable fun ω => ∑' i, f i ω := by
  refine measurable_of_tendsto_metrizable (f := fun n ω => ∑ i ∈ range n, f i ω)
    (fun n => Finset.measurable_sum _ fun i _ => hf i) ?_
  exact tendsto_pi_nhds.2 fun ω => (hs ω).hasSum.tendsto_sum_nat

section Window

variable {P : Measure Ω} {w : ℕ → Ω → ℝ} {NB : Ω → ℝ}

omit [MeasurableSpace Ω] in
lemma window_nonneg (hw01 : ∀ i ω, w i ω = 0 ∨ w i ω = 1) (i : ℕ) (ω : Ω) : 0 ≤ w i ω := by
  rcases hw01 i ω with h | h
  · rw [h]
  · rw [h]; norm_num

omit [MeasurableSpace Ω] in
lemma window_summable (hw01 : ∀ i ω, w i ω = 0 ∨ w i ω = 1)
    (hsum : ∀ ω n, ∑ i ∈ range n, w i ω ≤ NB ω) (ω : Ω) : Summable fun i => w i ω :=
  summable_of_sum_range_le (fun i => window_nonneg hw01 i ω) (hsum ω)

omit [MeasurableSpace Ω] in
lemma window_le (hw01 : ∀ i ω, w i ω = 0 ∨ w i ω = 1)
    (hsum : ∀ ω n, ∑ i ∈ range n, w i ω ≤ NB ω) (i : ℕ) (ω : Ω) : w i ω ≤ NB ω := by
  have h := hsum ω (i + 1)
  have hle : w i ω ≤ ∑ j ∈ range (i + 1), w j ω :=
    single_le_sum (f := fun j => w j ω) (fun j _ => window_nonneg hw01 j ω)
      (mem_range.2 (Nat.lt_succ_self i))
  linarith

/-- The tail window count `∑_{i ≥ m} w_i` has integral tending to zero. -/
lemma tendsto_integral_tail (hw01 : ∀ i ω, w i ω = 0 ∨ w i ω = 1)
    (hwm : ∀ i, Measurable (w i)) (hsum : ∀ ω n, ∑ i ∈ range n, w i ω ≤ NB ω)
    (hNB : Integrable NB P) :
    Tendsto (fun m => ∫ ω, ∑' i, w (i + m) ω ∂P) atTop (𝓝 0) := by
  have hs := window_summable hw01 hsum
  have h0 : (∫ ω, (0 : ℝ) ∂P) = 0 := integral_zero _ _
  rw [← h0]
  refine tendsto_integral_of_dominated_convergence NB (fun m => ?_) hNB (fun m => ?_) ?_
  · exact (measurable_tsum_of_summable (fun i => hwm (i + m))
      (fun ω => (summable_nat_add_iff m).2 (hs ω))).aestronglyMeasurable
  · refine Eventually.of_forall fun ω => ?_
    have hnn : 0 ≤ ∑' i, w (i + m) ω := tsum_nonneg fun i => window_nonneg hw01 _ ω
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hsplit := (hs ω).sum_add_tsum_nat_add m
    have hpart : 0 ≤ ∑ i ∈ range m, w i ω := sum_nonneg fun i _ => window_nonneg hw01 i ω
    have htot : ∑' i, w i ω ≤ NB ω :=
      Real.tsum_le_of_sum_range_le (fun i => window_nonneg hw01 i ω) (hsum ω)
    linarith
  · exact Eventually.of_forall fun ω => tendsto_sum_nat_add fun i => w i ω

end Window

/-- **Window transfer (label truncation), abstract.**
Windows `w i` (0/1-valued, measurable) with `∑_{i<n} w i ≤ N_B` for all `n` and `N_B`
integrable; bounded measurable `Y i T` with `|Y i T| ≤ C`. If for every fixed label
`E[w_i Y_{i,T}] → 0` as `T → ∞`, then `E[∑_i w_i Y_{i,T}] → 0`. -/
theorem tendsto_window_sum {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Ω → ℝ} {NB : Ω → ℝ} {Y : ℕ → ℝ → Ω → ℝ} {C : ℝ}
    (hw01 : ∀ i ω, w i ω = 0 ∨ w i ω = 1) (hwm : ∀ i, Measurable (w i))
    (hsum : ∀ ω n, ∑ i ∈ range n, w i ω ≤ NB ω) (hNB : Integrable NB P)
    (hYm : ∀ i T, Measurable (Y i T)) (hYb : ∀ i T ω, |Y i T ω| ≤ C)
    (hcol : ∀ i, Tendsto (fun T => ∫ ω, w i ω * Y i T ω ∂P) atTop (𝓝 0)) :
    Tendsto (fun T => ∫ ω, ∑' i, w i ω * Y i T ω ∂P) atTop (𝓝 0) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hYb 0 0 ω₀)
  have hw0 := window_nonneg hw01
  have hws := window_summable hw01 hsum
  -- pointwise bounds and summability
  have hfb : ∀ i T ω, ‖w i ω * Y i T ω‖ ≤ C * w i ω := fun i T ω => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 i ω), mul_comm]
    exact mul_le_mul_of_nonneg_right (hYb i T ω) (hw0 i ω)
  have hfs : ∀ T ω, Summable fun i => w i ω * Y i T ω := fun T ω =>
    Summable.of_norm_bounded ((hws ω).mul_left C) (fun i => hfb i T ω)
  have hfm : ∀ i T, Measurable fun ω => w i ω * Y i T ω := fun i T => (hwm i).mul (hYm i T)
  have hfi : ∀ i T, Integrable (fun ω => w i ω * Y i T ω) P := fun i T =>
    Integrable.mono' (hNB.const_mul C) (hfm i T).aestronglyMeasurable
      (Eventually.of_forall fun ω => (hfb i T ω).trans
        (mul_le_mul_of_nonneg_left (window_le hw01 hsum i ω) hC))
  -- tail functions
  set W : ℕ → Ω → ℝ := fun m ω => ∑' i, w (i + m) ω with hW
  have hWm : ∀ m, Measurable (W m) := fun m =>
    measurable_tsum_of_summable (fun i => hwm (i + m)) (fun ω => (summable_nat_add_iff m).2 (hws ω))
  have hW0 : ∀ m ω, 0 ≤ W m ω := fun m ω => tsum_nonneg fun i => hw0 _ ω
  have hWle : ∀ m ω, W m ω ≤ NB ω := fun m ω => by
    have hsplit := (hws ω).sum_add_tsum_nat_add m
    have hpart : 0 ≤ ∑ i ∈ range m, w i ω := sum_nonneg fun i _ => hw0 i ω
    have htot : ∑' i, w i ω ≤ NB ω := Real.tsum_le_of_sum_range_le (fun i => hw0 i ω) (hsum ω)
    simp only [hW]; linarith
  have hWi : ∀ m, Integrable (W m) P := fun m =>
    Integrable.mono' hNB (hWm m).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hW0 m ω)]; exact hWle m ω)
  have hWlim : Tendsto (fun m => ∫ ω, W m ω ∂P) atTop (𝓝 0) :=
    tendsto_integral_tail hw01 hwm hsum hNB
  -- the key estimate: |∫ S_T - ∑_{i<m} ∫ f_i| ≤ C ∫ W_m
  have hkey : ∀ m T, |(∫ ω, ∑' i, w i ω * Y i T ω ∂P)
      - ∑ i ∈ range m, ∫ ω, w i ω * Y i T ω ∂P| ≤ C * ∫ ω, W m ω ∂P := by
    intro m T
    set g : Ω → ℝ := fun ω => ∑' i, w (i + m) ω * Y (i + m) T ω with hg
    have hgm : Measurable g := measurable_tsum_of_summable (fun i => hfm (i + m) T)
      (fun ω => (summable_nat_add_iff m).2 (hfs T ω))
    have hgb : ∀ ω, ‖g ω‖ ≤ C * W m ω := fun ω => by
      have hsn : Summable fun i => ‖w (i + m) ω * Y (i + m) T ω‖ :=
        Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => hfb (i + m) T ω)
          (((summable_nat_add_iff m).2 (hws ω)).mul_left C)
      calc ‖g ω‖ ≤ ∑' i, ‖w (i + m) ω * Y (i + m) T ω‖ := norm_tsum_le_tsum_norm hsn
        _ ≤ ∑' i, C * w (i + m) ω :=
          Summable.tsum_le_tsum (fun i => hfb (i + m) T ω) hsn
            (((summable_nat_add_iff m).2 (hws ω)).mul_left C)
        _ = C * W m ω := by rw [tsum_mul_left]
    have hgi : Integrable g P := Integrable.mono' ((hWi m).const_mul C) hgm.aestronglyMeasurable
      (Eventually.of_forall hgb)
    have hsplit : (fun ω => ∑' i, w i ω * Y i T ω)
        = fun ω => ∑ i ∈ range m, w i ω * Y i T ω + g ω := by
      funext ω; exact ((hfs T ω).sum_add_tsum_nat_add m).symm
    have hint : (∫ ω, ∑' i, w i ω * Y i T ω ∂P)
        = ∑ i ∈ range m, (∫ ω, w i ω * Y i T ω ∂P) + ∫ ω, g ω ∂P := by
      rw [hsplit, integral_add (integrable_finsetSum _ fun i _ => hfi i T) hgi,
        integral_finsetSum _ fun i _ => hfi i T]
    rw [hint, add_sub_cancel_left]
    calc |∫ ω, g ω ∂P| = ‖∫ ω, g ω ∂P‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω, C * W m ω ∂P := norm_integral_le_of_norm_le ((hWi m).const_mul C)
          (Eventually.of_forall hgb)
      _ = C * ∫ ω, W m ω ∂P := integral_const_mul _ _
  -- ε-argument
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hCW : Tendsto (fun m => C * ∫ ω, W m ω ∂P) atTop (𝓝 0) := by
    simpa using hWlim.const_mul C
  obtain ⟨m, hm⟩ := ((Metric.tendsto_nhds.1 hCW) (ε / 2) (by linarith)).exists
  have hfin : Tendsto (fun T => ∑ i ∈ range m, ∫ ω, w i ω * Y i T ω ∂P) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range m) fun i _ => hcol i
  filter_upwards [(Metric.tendsto_nhds.1 hfin) (ε / 2) (by linarith)] with T hT
  rw [Real.dist_eq, sub_zero] at hT ⊢
  rw [Real.dist_eq, sub_zero] at hm
  have hk := hkey m T
  have hCWnn : 0 ≤ C * ∫ ω, W m ω ∂P :=
    mul_nonneg hC (integral_nonneg fun ω => hW0 m ω)
  rw [abs_of_nonneg hCWnn] at hm
  calc |∫ ω, ∑' i, w i ω * Y i T ω ∂P|
      ≤ |(∫ ω, ∑' i, w i ω * Y i T ω ∂P) - ∑ i ∈ range m, ∫ ω, w i ω * Y i T ω ∂P|
        + |∑ i ∈ range m, ∫ ω, w i ω * Y i T ω ∂P| := by
          have := abs_add_le ((∫ ω, ∑' i, w i ω * Y i T ω ∂P)
            - ∑ i ∈ range m, ∫ ω, w i ω * Y i T ω ∂P) (∑ i ∈ range m, ∫ ω, w i ω * Y i T ω ∂P)
          simpa using this
    _ < ε := by linarith


/-- **Contradiction, abstract form.** If the window identity
`R T = c⁻¹ · E[∑_i w_i Y_{i,T}]` holds for all large `T` (in the application `c = ρ|B|`; no sign condition on `c`
is needed), every fixed
label collapses (`E[w_i Y_{i,T}] → 0`), and a witness lower bound `δ ≤ R T` with `δ > 0`
holds for all large `T`, then `False`. -/
theorem false_of_window_identity_of_witness {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Ω → ℝ} {NB : Ω → ℝ} {Y : ℕ → ℝ → Ω → ℝ} {C : ℝ}
    (hw01 : ∀ i ω, w i ω = 0 ∨ w i ω = 1) (hwm : ∀ i, Measurable (w i))
    (hsum : ∀ ω n, ∑ i ∈ range n, w i ω ≤ NB ω) (hNB : Integrable NB P)
    (hYm : ∀ i T, Measurable (Y i T)) (hYb : ∀ i T ω, |Y i T ω| ≤ C)
    (hcol : ∀ i, Tendsto (fun T => ∫ ω, w i ω * Y i T ω ∂P) atTop (𝓝 0))
    {R : ℝ → ℝ} {c : ℝ}
    (hwin : ∀ᶠ T in atTop, R T = c⁻¹ * ∫ ω, ∑' i, w i ω * Y i T ω ∂P)
    {δ : ℝ} (hδ : 0 < δ) (hwit : ∀ᶠ T in atTop, δ ≤ R T) : False := by
  have hS := tendsto_window_sum hw01 hwm hsum hNB hYm hYb hcol
  have hR : Tendsto R atTop (𝓝 0) := by
    have h := hS.const_mul c⁻¹
    rw [mul_zero] at h
    exact h.congr' (hwin.mono fun T hT => hT.symm)
  have hsmall : ∀ᶠ T in atTop, R T < δ := hR.eventually (gt_mem_nhds hδ)
  obtain ⟨T, h1, h2⟩ := (hsmall.and hwit).exists
  linarith

/-- **Contradiction, with the bounded witness of `GinibreWitness`.**
Root data: a probability space `(Ω', Q)` and root displacements `D T : Ω' → E`.
For all large `T`, `Z_T = ‖D T‖²/T` satisfies the moment hypotheses
`2 d₀ ≤ E Z_T ≤ 2`, `E Z_T² ≤ 12` (`d₀ > 0`), and the window identity
`E_Q φ(D_T/√T) = c⁻¹ · E_P[∑_i w_i Y_{i,T}]` holds (in the application `c = ρ|B|`). Together with
fixed-label collapse `E[w_i Y_{i,T}] → 0` for every label, this is contradictory. -/
theorem false_of_window_identity_of_moments
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Ω → ℝ} {NB : Ω → ℝ} {Y : ℕ → ℝ → Ω → ℝ} {C : ℝ}
    (hw01 : ∀ i ω, w i ω = 0 ∨ w i ω = 1) (hwm : ∀ i, Measurable (w i))
    (hsum : ∀ ω n, ∑ i ∈ range n, w i ω ≤ NB ω) (hNB : Integrable NB P)
    (hYm : ∀ i T, Measurable (Y i T)) (hYb : ∀ i T ω, |Y i T ω| ≤ C)
    (hcol : ∀ i, Tendsto (fun T => ∫ ω, w i ω * Y i T ω ∂P) atTop (𝓝 0))
    {D : ℝ → Ω' → E} {d₀ c : ℝ} (hd₀ : 0 < d₀)
    (hmom : ∀ᶠ T in atTop, Measurable (D T)
      ∧ Integrable (fun ω' => ‖D T ω'‖ ^ 2 / T) Q
      ∧ Integrable (fun ω' => (‖D T ω'‖ ^ 2 / T) ^ 2) Q
      ∧ 2 * d₀ ≤ ∫ ω', ‖D T ω'‖ ^ 2 / T ∂Q
      ∧ ∫ ω', ‖D T ω'‖ ^ 2 / T ∂Q ≤ 2
      ∧ ∫ ω', (‖D T ω'‖ ^ 2 / T) ^ 2 ∂Q ≤ 12)
    (hwin : ∀ᶠ T in atTop, ∫ ω', GinibreWitness.phi ((Real.sqrt T)⁻¹ • D T ω') ∂Q
      = c⁻¹ * ∫ ω, ∑' i, w i ω * Y i T ω ∂P) : False := by
  have hwit : ∀ᶠ T in atTop,
      2 * d₀ ^ 2 / 7 ≤ ∫ ω', GinibreWitness.phi ((Real.sqrt T)⁻¹ • D T ω') ∂Q := by
    filter_upwards [hmom, eventually_gt_atTop 0] with T hT hTpos
    obtain ⟨hDm, hZi, hZ2, hlow, hup, hK⟩ := hT
    have hZm : Measurable fun ω' => ‖D T ω'‖ ^ 2 / T := (hDm.norm.pow_const 2).div_const T
    have hZ0 : ∀ ω', 0 ≤ ‖D T ω'‖ ^ 2 / T := fun ω' => by positivity
    have h := GinibreWitness.witness_two_d0_sq_div_seven hZm hZ0 hZi hZ2 hd₀ hlow hup hK
    have e : (fun ω' => GinibreWitness.phi ((Real.sqrt T)⁻¹ • D T ω'))
        = fun ω' => (‖D T ω'‖ ^ 2 / T) / (1 + ‖D T ω'‖ ^ 2 / T) := by
      funext ω'; exact GinibreWitness.phi_smul_inv_sqrt T hTpos (D T ω')
    rw [e]; exact h
  exact false_of_window_identity_of_witness hw01 hwm hsum hNB hYm hYb hcol hwin
    (by positivity) hwit

/-- **Fixed-label collapse from convergence in probability.** For a 0/1 measurable
window `v` and bounded measurable `Y T` (`|Y T| ≤ C`), if `Y T → 0` in `P`-probability
(`P{κ < |Y T|} → 0` for every `κ > 0`), then `E[v · Y T] → 0`. This is the form of
[Van] Rem. 1.1 with a test `F` vanishing at the zero path. -/
theorem tendsto_integral_mul_of_tendsto_prob {P : Measure Ω} [IsProbabilityMeasure P]
    {v : Ω → ℝ} {Y : ℝ → Ω → ℝ} {C : ℝ}
    (hv01 : ∀ ω, v ω = 0 ∨ v ω = 1) (hvm : Measurable v)
    (hYm : ∀ T, Measurable (Y T)) (hYb : ∀ T ω, |Y T ω| ≤ C)
    (hprob : ∀ κ > 0, Tendsto (fun T => P.real {ω | κ < |Y T ω|}) atTop (𝓝 0)) :
    Tendsto (fun T => ∫ ω, v ω * Y T ω ∂P) atTop (𝓝 0) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hYb 0 ω₀)
  have hv : ∀ ω, 0 ≤ v ω ∧ v ω ≤ 1 := fun ω => by
    rcases hv01 ω with h | h <;> simp [h]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hκ : (0 : ℝ) < ε / 2 := by linarith
  have hp := (Metric.tendsto_nhds.1 (hprob (ε / 2) hκ)) (ε / (2 * (C + 1))) (by positivity)
  filter_upwards [hp] with T hT
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hT
  rw [Real.dist_eq, sub_zero]
  set A : Set Ω := {ω | ε / 2 < |Y T ω|} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const (hYm T).abs
  have hbound : ∀ ω, |v ω * Y T ω| ≤ ε / 2 + C * A.indicator 1 ω := fun ω => by
    rw [abs_mul, abs_of_nonneg (hv ω).1]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      nlinarith [(hv ω).1, (hv ω).2, hYb T ω, abs_nonneg (Y T ω)]
    · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
      have : |Y T ω| ≤ ε / 2 := not_lt.1 hω
      nlinarith [(hv ω).1, (hv ω).2, abs_nonneg (Y T ω)]
  have hint : Integrable (fun ω => ε / 2 + C * A.indicator 1 ω) P :=
    (integrable_const _).add ((integrable_const (1 : ℝ)).indicator hAm |>.const_mul C)
  have hvy : Integrable (fun ω => v ω * Y T ω) P :=
    Integrable.mono' hint (hvm.mul (hYm T)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hbound ω)
  calc |∫ ω, v ω * Y T ω ∂P| = ‖∫ ω, v ω * Y T ω ∂P‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, (ε / 2 + C * A.indicator 1 ω) ∂P :=
        norm_integral_le_of_norm_le hint (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact hbound ω)
    _ = ε / 2 + C * P.real A := by
        have hI1 : Integrable (fun ω : Ω => C * A.indicator 1 ω) P :=
          ((integrable_const (1:ℝ)).indicator hAm).const_mul C
        rw [integral_add (integrable_const _) hI1, integral_const, integral_const_mul,
          integral_indicator_one hAm]
        simp
    _ < ε := by
        have h1 : C * P.real A ≤ C * (ε / (2 * (C + 1))) :=
          mul_le_mul_of_nonneg_left hT.le hC
        have h2 : C * (ε / (2 * (C + 1))) < ε / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith
end GinibreWindow
