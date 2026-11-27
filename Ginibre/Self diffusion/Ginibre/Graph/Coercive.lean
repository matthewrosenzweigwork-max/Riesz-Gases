import Ginibre.Graph.CrossSum
import Ginibre.Graph.BadComb
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability



















open MeasureTheory Filter Topology

namespace Ginibre.Graph

section Coercive

variable {Ω : Type*}

/-- The crossing event: at least `⌊n/4⌋` vertex-disjoint left-right crossings of the good sites. -/
def CrossEv {n : ℕ} (Good : Ω → Finset (Box n)) : Set Ω :=
  {ω | Nonempty (DisjointPaths ((grid4 n).induce (↑(Good ω) : Set (Box n)))
    (colL (Good ω)) (colR (Good ω)) (n / 4)) }

open Classical in
/-- Sum of squared increments over the east/north edges with good base (random variable `S_n`). -/
noncomputable def energySum {n : ℕ} (F : Ω → Box n → ℝ) (GB : Ω → Box n × Box n → Prop) (ω : Ω) : ℝ :=
  ∑ e ∈ EN n, if GB ω e then (F ω e.2 - F ω e.1) ^ 2 else 0

/-- Pointwise lower bound `S_n ≥ (n² L²/256) · 1_{A_n}` (on `A_n` the inequality of
`energy_bound_grid`). The endpoint bound is the hypothesis `hend`. -/
theorem pointwise_energy {n : ℕ} (hn : 8 ≤ n) (L : ℝ) (hL : 0 ≤ L) (Good : Ω → Finset (Box n))
    (F : Ω → Box n → ℝ) (GB : Ω → Box n × Box n → Prop)
    (hGB : ∀ ω, ∀ e ∈ EN n, e.1 ∈ Good ω → e.2 ∈ Good ω → GB ω e)
    (hend : ∀ ω (P : DisjointPaths ((grid4 n).induce (↑(Good ω) : Set (Box n)))
      (colL (Good ω)) (colR (Good ω)) (n / 4)), ∀ i,
      (n : ℝ) * L / 2 ≤ |F ω (P.t i).1 - F ω (P.s i).1|)
    (ω : Ω) (hω : ω ∈ CrossEv Good) :
    (n : ℝ) ^ 2 * L ^ 2 / 256 ≤ energySum F GB ω := by
  classical
  obtain ⟨P⟩ := hω
  have h := (energy_bound_grid hn L hL (Good ω) P (F ω) (hend ω P) (GB ω) (hGB ω)).1
  unfold energySum
  rw [← Finset.sum_filter]
  exact h

theorem energySum_nonneg {n : ℕ} (F : Ω → Box n → ℝ) (GB : Ω → Box n × Box n → Prop) (ω : Ω) :
    0 ≤ energySum F GB ω := by
  unfold energySum
  apply Finset.sum_nonneg
  intro e _
  split_ifs <;> positivity

open Classical in
/-- Integrated form for a fixed `n`: `(n²L²/256) · P(A_n) ≤ 2 n² · C_edge · W` in `[0,∞]`,
where the edge hypothesis `hedge` bounds `E[1_{base good}(ΔF_e)²] ≤ C_edge W` for every oriented edge. -/
theorem crossing_energy_integral {n : ℕ} (hn : 8 ≤ n) (L : ℝ) (hL : 0 ≤ L) [MeasurableSpace Ω]
    (P : Measure Ω) (Good : Ω → Finset (Box n))
    (F : Ω → Box n → ℝ) (GB : Ω → Box n × Box n → Prop)
    (hGB : ∀ ω, ∀ e ∈ EN n, e.1 ∈ Good ω → e.2 ∈ Good ω → GB ω e)
    (hend : ∀ ω (Q : DisjointPaths ((grid4 n).induce (↑(Good ω) : Set (Box n)))
      (colL (Good ω)) (colR (Good ω)) (n / 4)), ∀ i,
      (n : ℝ) * L / 2 ≤ |F ω (Q.t i).1 - F ω (Q.s i).1|)
    (C W : ℝ) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hA : MeasurableSet (CrossEv Good))
    (hmeas : ∀ e ∈ EN n, Measurable fun ω => ENNReal.ofReal
      (if GB ω e then (F ω e.2 - F ω e.1) ^ 2 else 0))
    (hedge : ∀ e ∈ EN n, ∫⁻ ω, ENNReal.ofReal
      (if GB ω e then (F ω e.2 - F ω e.1) ^ 2 else 0) ∂P ≤ ENNReal.ofReal (C * W)) :
    ENNReal.ofReal ((n : ℝ) ^ 2 * L ^ 2 / 256) * P (CrossEv Good) ≤
      ENNReal.ofReal (2 * (n : ℝ) ^ 2 * (C * W)) := by
  classical
  set c : ℝ := (n : ℝ) ^ 2 * L ^ 2 / 256 with hc
  calc ENNReal.ofReal c * P (CrossEv Good)
      = ∫⁻ ω, (CrossEv Good).indicator (fun _ => ENNReal.ofReal c) ω ∂P :=
        (lintegral_indicator_const hA _).symm
    _ ≤ ∫⁻ ω, ∑ e ∈ EN n, ENNReal.ofReal
          (if GB ω e then (F ω e.2 - F ω e.1) ^ 2 else 0) ∂P := by
        apply lintegral_mono
        intro ω
        beta_reduce
        by_cases hω : ω ∈ CrossEv Good
        · rw [Set.indicator_of_mem hω, ← ENNReal.ofReal_sum_of_nonneg]
          · apply ENNReal.ofReal_le_ofReal
            exact pointwise_energy hn L hL Good F GB hGB hend ω hω
          · intro e _; split_ifs <;> positivity
        · rw [Set.indicator_of_notMem hω]; exact zero_le
    _ = ∑ e ∈ EN n, ∫⁻ ω, ENNReal.ofReal
          (if GB ω e then (F ω e.2 - F ω e.1) ^ 2 else 0) ∂P := lintegral_finsetSum _ hmeas
    _ ≤ ∑ _e ∈ EN n, ENNReal.ofReal (C * W) := Finset.sum_le_sum hedge
    _ = ENNReal.ofReal ((EN n).card * (C * W)) := sum_const_ofReal _ _
    _ ≤ ENNReal.ofReal (2 * (n : ℝ) ^ 2 * (C * W)) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : ((EN n).card : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by exact_mod_cast card_EN_le n
        exact mul_le_mul_of_nonneg_right h1 (mul_nonneg hC hW)


open Classical in
/-- One scale: if `P(A_n) ≥ p ≥ 0` then `p L² ≤ 512 · C_edge · W`. -/
theorem coercive_step {n : ℕ} (hn : 8 ≤ n) (L : ℝ) (hL : 0 < L) [MeasurableSpace Ω]
    (P : Measure Ω) (Good : Ω → Finset (Box n))
    (F : Ω → Box n → ℝ) (GB : Ω → Box n × Box n → Prop)
    (hGB : ∀ ω, ∀ e ∈ EN n, e.1 ∈ Good ω → e.2 ∈ Good ω → GB ω e)
    (hend : ∀ ω (Q : DisjointPaths ((grid4 n).induce (↑(Good ω) : Set (Box n)))
      (colL (Good ω)) (colR (Good ω)) (n / 4)), ∀ i,
      (n : ℝ) * L / 2 ≤ |F ω (Q.t i).1 - F ω (Q.s i).1|)
    (C W : ℝ) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hA : MeasurableSet (CrossEv Good))
    (hmeas : ∀ e ∈ EN n, Measurable fun ω => ENNReal.ofReal
      (if GB ω e then (F ω e.2 - F ω e.1) ^ 2 else 0))
    (hedge : ∀ e ∈ EN n, ∫⁻ ω, ENNReal.ofReal
      (if GB ω e then (F ω e.2 - F ω e.1) ^ 2 else 0) ∂P ≤ ENNReal.ofReal (C * W))
    (p : ℝ) (hpP : ENNReal.ofReal p ≤ P (CrossEv Good)) :
    p * L ^ 2 ≤ 512 * C * W := by
  have h := crossing_energy_integral hn L hL.le P Good F GB hGB hend C W hC hW hA hmeas hedge
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc : 0 ≤ (n : ℝ) ^ 2 * L ^ 2 / 256 := by positivity
  have h1 : ENNReal.ofReal ((n : ℝ) ^ 2 * L ^ 2 / 256) * ENNReal.ofReal p ≤
      ENNReal.ofReal (2 * (n : ℝ) ^ 2 * (C * W)) :=
    (mul_le_mul_right hpP _).trans h
  rw [← ENNReal.ofReal_mul hc, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 : (n : ℝ) ^ 2 * (p * L ^ 2) ≤ (n : ℝ) ^ 2 * (512 * C * W) := by nlinarith
  exact le_of_mul_le_mul_left h2 (by positivity)

end Coercive

section CoerciveLimit

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

open Classical in






theorem coercive_assembly (P : ∀ n, Measure (Ω n)) (Good : ∀ n, Ω n → Finset (Box n))
    (F : ∀ n, Ω n → Box n → ℝ) (GB : ∀ n, Ω n → Box n × Box n → Prop)
    (L C W : ℝ) (hL : 0 < L) (hC : 0 ≤ C) (hW : 0 ≤ W) (n0 : ℕ) (hn0 : 8 ≤ n0)
    (hGB : ∀ n, n0 ≤ n → ∀ ω, ∀ e ∈ EN n, e.1 ∈ Good n ω → e.2 ∈ Good n ω → GB n ω e)
    (hend : ∀ n, n0 ≤ n → ∀ ω (Q : DisjointPaths ((grid4 n).induce (↑(Good n ω) : Set (Box n)))
      (colL (Good n ω)) (colR (Good n ω)) (n / 4)), ∀ i,
      (n : ℝ) * L / 2 ≤ |F n ω (Q.t i).1 - F n ω (Q.s i).1|)
    (hA : ∀ n, n0 ≤ n → MeasurableSet (CrossEv (Good n)))
    (hmeas : ∀ n, n0 ≤ n → ∀ e ∈ EN n, Measurable fun ω => ENNReal.ofReal
      (if GB n ω e then (F n ω e.2 - F n ω e.1) ^ 2 else 0))
    (hedge : ∀ n, n0 ≤ n → ∀ e ∈ EN n, ∫⁻ ω, ENNReal.ofReal
      (if GB n ω e then (F n ω e.2 - F n ω e.1) ^ 2 else 0) ∂(P n) ≤ ENNReal.ofReal (C * W))
    (p : ℕ → ℝ) (hp0 : ∀ n, 0 ≤ p n)
    (hpP : ∀ n, n0 ≤ n → ENNReal.ofReal (p n) ≤ P n (CrossEv (Good n))) :
    L ^ 2 * liminf p atTop ≤ 512 * C * W := by
  have hstep : ∀ n, n0 ≤ n → p n * L ^ 2 ≤ 512 * C * W := fun n hn =>
    coercive_step (by omega) L hL (P n) (Good n) (F n) (GB n) (hGB n hn) (hend n hn) C W hC hW
      (hA n hn) (hmeas n hn) (hedge n hn) (p n) (hpP n hn)
  have hK : ∀ n, n0 ≤ n → p n ≤ 512 * C * W / L ^ 2 := fun n hn => by
    rw [le_div_iff₀ (by positivity)]; exact hstep n hn
  have hfreq : ∃ᶠ n in atTop, p n ≤ 512 * C * W / L ^ 2 :=
    (eventually_atTop.2 ⟨n0, hK⟩).frequently
  have hbdd : IsBoundedUnder (· ≥ ·) atTop p := isBoundedUnder_of ⟨0, hp0⟩
  have := liminf_le_of_frequently_le hfreq hbdd
  rw [le_div_iff₀ (by positivity)] at this
  linarith

open Classical in
/-- Same, with `p_n → 1` (H-p): `L² ≤ 512 · C_edge · W`. -/
theorem coercive_assembly_tendsto (P : ∀ n, Measure (Ω n)) (Good : ∀ n, Ω n → Finset (Box n))
    (F : ∀ n, Ω n → Box n → ℝ) (GB : ∀ n, Ω n → Box n × Box n → Prop)
    (L C W : ℝ) (hL : 0 < L) (hC : 0 ≤ C) (hW : 0 ≤ W) (n0 : ℕ) (hn0 : 8 ≤ n0)
    (hGB : ∀ n, n0 ≤ n → ∀ ω, ∀ e ∈ EN n, e.1 ∈ Good n ω → e.2 ∈ Good n ω → GB n ω e)
    (hend : ∀ n, n0 ≤ n → ∀ ω (Q : DisjointPaths ((grid4 n).induce (↑(Good n ω) : Set (Box n)))
      (colL (Good n ω)) (colR (Good n ω)) (n / 4)), ∀ i,
      (n : ℝ) * L / 2 ≤ |F n ω (Q.t i).1 - F n ω (Q.s i).1|)
    (hA : ∀ n, n0 ≤ n → MeasurableSet (CrossEv (Good n)))
    (hmeas : ∀ n, n0 ≤ n → ∀ e ∈ EN n, Measurable fun ω => ENNReal.ofReal
      (if GB n ω e then (F n ω e.2 - F n ω e.1) ^ 2 else 0))
    (hedge : ∀ n, n0 ≤ n → ∀ e ∈ EN n, ∫⁻ ω, ENNReal.ofReal
      (if GB n ω e then (F n ω e.2 - F n ω e.1) ^ 2 else 0) ∂(P n) ≤ ENNReal.ofReal (C * W))
    (p : ℕ → ℝ) (hp0 : ∀ n, 0 ≤ p n)
    (hpP : ∀ n, n0 ≤ n → ENNReal.ofReal (p n) ≤ P n (CrossEv (Good n)))
    (hp : Tendsto p atTop (𝓝 1)) :
    L ^ 2 ≤ 512 * C * W := by
  have := coercive_assembly P Good F GB L C W hL hC hW n0 hn0 hGB hend hA hmeas hedge p hp0 hpP
  rwa [hp.liminf_eq, mul_one] at this





theorem coercive_blueprint (L C Q : ℝ) (hL : 0 < L) (W : ℝ) (hWQ : W = 16 * L ^ 2 * Q)
    (h : L ^ 2 ≤ 512 * C * W) : 1 ≤ 8192 * C * Q := by
  rw [hWQ] at h
  have h2 : L ^ 2 * 1 ≤ L ^ 2 * (8192 * C * Q) := by nlinarith
  exact le_of_mul_le_mul_left h2 (by positivity)


end CoerciveLimit

section FromHBad

/-- The crossing event of the good set `GoodAt Bad` is the complement of `Fail (n/4) Bad`. -/
theorem crossEv_goodAt {Ω : Type*} {n : ℕ} (Bad : Box n → Set Ω) :
    CrossEv (GoodAt Bad) = (Fail (n / 4) Bad)ᶜ := by
  ext ω
  simp [CrossEv, Fail]

/-- (H-cross), derived from `HBad` via `paths_union_bound`: with
`b_n = n (16 q^{3/4})^n / (1 - 16 q)`, `P(A_n) ≥ max 0 (1 - b_n)`. -/
theorem crossing_prob_ge {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (Bad : Box n → Set Ω) (q : ℝ) (hq0 : 0 ≤ q) (hq : 16 * q < 1)
    (hB : HBad P Bad q) (hF : MeasurableSet (Fail (n / 4) Bad)) :
    ENNReal.ofReal (max 0 (1 - n * (16 * q ^ ((3 : ℝ) / 4)) ^ n / (1 - 16 * q))) ≤
      P (CrossEv (GoodAt Bad)) := by
  rw [crossEv_goodAt, prob_compl_eq_one_sub hF]
  have h := paths_union_bound n Bad P q hq0 hq hB
  set b : ℝ := n * (16 * q ^ ((3 : ℝ) / 4)) ^ n / (1 - 16 * q) with hb
  have hb0 : 0 ≤ b := by
    have : 0 < 1 - 16 * q := by linarith
    rw [hb]; positivity
  rcases le_total 1 b with h1 | h1
  · rw [show max 0 (1 - b) = 0 by simp; linarith]
    simp
  · rw [max_eq_right (by linarith), ENNReal.ofReal_sub _ hb0, ENNReal.ofReal_one]
    exact tsub_le_tsub_left h 1

/-- **Coercivity assembly with the crossing probability derived from `HBad` at `q = 2⁻¹⁶`.**
The good set is `GoodAt (Bad n)`; `p_n = max 0 (1 - b_n) → 1` by `bound_tendsto_zero`.
Remaining hypotheses (explicit): `hFail` (measurability of the failure events), `hend`, `hGB`,
`hmeas`, `hedge`. Conclusion `L² ≤ 512 · C_edge · W`. -/
theorem coercive_from_hbad {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (Bad : ∀ n, Box n → Set (Ω n))
    (hB : ∀ n, HBad (P n) (Bad n) q0) (hFail : ∀ n, MeasurableSet (Fail (n / 4) (Bad n)))
    (F : ∀ n, Ω n → Box n → ℝ) (GB : ∀ n, Ω n → Box n × Box n → Prop)
    (L C W : ℝ) (hL : 0 < L) (hC : 0 ≤ C) (hW : 0 ≤ W) (n0 : ℕ) (hn0 : 8 ≤ n0)
    (hGB : ∀ n, n0 ≤ n → ∀ ω, ∀ e ∈ EN n, e.1 ∈ GoodAt (Bad n) ω → e.2 ∈ GoodAt (Bad n) ω →
      GB n ω e)
    (hend : ∀ n, n0 ≤ n → ∀ ω (Q : DisjointPaths
      ((grid4 n).induce (↑(GoodAt (Bad n) ω) : Set (Box n)))
      (colL (GoodAt (Bad n) ω)) (colR (GoodAt (Bad n) ω)) (n / 4)), ∀ i,
      (n : ℝ) * L / 2 ≤ |F n ω (Q.t i).1 - F n ω (Q.s i).1|)
    (hmeas : ∀ n, n0 ≤ n → ∀ e ∈ EN n, Measurable fun ω => ENNReal.ofReal
      (by classical exact if GB n ω e then (F n ω e.2 - F n ω e.1) ^ 2 else 0))
    (hedge : ∀ n, n0 ≤ n → ∀ e ∈ EN n, ∫⁻ ω, ENNReal.ofReal
      (by classical exact if GB n ω e then (F n ω e.2 - F n ω e.1) ^ 2 else 0) ∂(P n)
        ≤ ENNReal.ofReal (C * W)) :
    L ^ 2 ≤ 512 * C * W := by
  classical
  refine coercive_assembly_tendsto P (fun n => GoodAt (Bad n)) F GB L C W hL hC hW n0 hn0 hGB hend
    (fun n _ => by rw [crossEv_goodAt]; exact (hFail n).compl) hmeas hedge
    (fun n => max 0 (1 - n * (16 * q0 ^ ((3 : ℝ) / 4)) ^ n / (1 - 16 * q0))) (fun n => le_max_left _ _)
    (fun n _ => crossing_prob_ge (P n) (Bad n) q0 (by unfold q0; positivity) sixteen_q0_lt (hB n)
      (hFail n)) ?_
  have h1 : Tendsto (fun n : ℕ => 1 - (n : ℝ) * (16 * q0 ^ ((3 : ℝ) / 4)) ^ n / (1 - 16 * q0))
      atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub bound_tendsto_zero
  have h2 := h1.max (tendsto_const_nhds (x := (0 : ℝ)))
  simpa using h2.congr (fun n => max_comm _ _)

end FromHBad

end Ginibre.Graph
