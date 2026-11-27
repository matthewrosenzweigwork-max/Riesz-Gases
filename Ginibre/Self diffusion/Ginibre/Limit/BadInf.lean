import Ginibre.Limit.BadRates
import Ginibre.Finite.Place
import Ginibre.Graph.Coercive




















namespace Ginibre.Limit.BadInf

open MeasureTheory Set Filter Topology Ginibre.ConfSpace Ginibre.Finite Ginibre.Graph
open GinibreLimit Ginibre.Limit.BadEvents Ginibre.Limit.BadRates
open scoped ENNReal

noncomputable section

/-! ## Generic measurability of the failure event -/

section FailMeas

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Each fibre of the good-set map is measurable when every site event is. -/
theorem measurableSet_goodAt_eq {n : ℕ} (B : Box n → Set Ω) (hB : ∀ v, MeasurableSet (B v))
    (S : Finset (Box n)) : MeasurableSet {ω | GoodAt B ω = S} := by
  classical
  have h : {ω | GoodAt B ω = S} = ⋂ v : Box n, (if v ∈ S then (B v)ᶜ else B v) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, Finset.ext_iff, GoodAt, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine forall_congr' fun v => ?_
    by_cases hv : v ∈ S <;> simp [hv]
  rw [h]
  refine MeasurableSet.iInter fun v => ?_
  split_ifs
  · exact (hB v).compl
  · exact hB v

/-- Any event determined by the good set is measurable. -/
theorem measurableSet_setOf_goodAt {n : ℕ} (B : Box n → Set Ω) (hB : ∀ v, MeasurableSet (B v))
    (p : Finset (Box n) → Prop) : MeasurableSet {ω | p (GoodAt B ω)} := by
  have h : {ω | p (GoodAt B ω)} = ⋃ S ∈ {S : Finset (Box n) | p S}, {ω | GoodAt B ω = S} := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) fun S _ => measurableSet_goodAt_eq B hB S

/-- **Deliverable (3).** Measurability of `Fail k B` from measurability of every site event. -/
theorem measurableSet_fail {n : ℕ} (k : ℕ) (B : Box n → Set Ω)
    (hB : ∀ v, MeasurableSet (B v)) : MeasurableSet (Fail k B) :=
  measurableSet_setOf_goodAt B hB fun S =>
    ¬ Nonempty (DisjointPaths ((grid4 n).induce (↑S : Set (Box n))) (colL S) (colR S) k)

end FailMeas

/-! ## Parameter facts -/

theorem epsilon_nonneg (q : ℝ) : 0 ≤ BadAll.epsilon q := by
  unfold BadAll.epsilon
  have h2 : (0 : ℝ) ≤ q ^ 676 := (even_two_mul 338).pow_nonneg q
  exact pow_nonneg (div_nonneg h2 (by norm_num)) 3

theorem epsilon_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : BadAll.epsilon q < 1 := by
  unfold BadAll.epsilon
  have h1 : q ^ 676 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have h0 : 0 ≤ q ^ 676 / 3 := div_nonneg (pow_nonneg hq0.le _) (by norm_num)
  have h2 : q ^ 676 / 3 < 1 := by linarith
  exact pow_lt_one₀ h0 h2 (by decide)

/-- The chosen weight level is nonnegative (indeed `> e^17 L²`). -/
theorem parM_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 ≤ Place.parM q := by
  obtain ⟨hL, -, -, -, hW, -⟩ := Place.par_spec hq0 hq1
  have he := (hW.trans_lt (epsilon_lt_one hq0 hq1))
  have hneg : Real.exp 17 * Place.parL q ^ 2 - Place.parM q < 0 := by
    by_contra hc
    push Not at hc
    have := Real.one_le_exp hc
    linarith
  have : 0 ≤ Real.exp 17 * Place.parL q ^ 2 := by positivity
  linarith

/-- Each of the three per-type rates at the chosen parameters is in `[0, ε(q)]`. -/
theorem rate_mem {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (t : Fin 3) :
    0 ≤ rate (Place.parL q) (Place.parM q) (Place.parD q) t ∧
      rate (Place.parL q) (Place.parM q) (Place.parD q) t ≤ BadAll.epsilon q := by
  obtain ⟨hL, hd0, -, hO, hW, hC⟩ := Place.par_spec hq0 hq1
  have hL0 : 0 ≤ Place.parL q := by linarith
  fin_cases t
  · exact ⟨show 0 ≤ 3 * Real.exp (-(Place.parL q ^ 2 / 50)) by positivity, hO⟩
  · exact ⟨show 0 ≤ Real.exp (Real.exp 17 * Place.parL q ^ 2 - Place.parM q) by positivity, hW⟩
  · exact ⟨show 0 ≤ 19806 * Place.parL q ^ 7 * Place.parD q by positivity, hC⟩

/-- The per-type hypothesis of `bad_comb` at the chosen parameters, base `ε(q)`. -/
theorem F_le_epsilon {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (t : Fin 3) (A : Finset (ℤ × ℤ))
    (hA : SepGrid A) :
    (ginInf : Measure Conf) (⋂ i ∈ A, F (Place.parL q) (Place.parM q) (Place.parD q) t i) ≤
      ENNReal.ofReal (BadAll.epsilon q ^ A.card) := by
  obtain ⟨hL, hd0, hd1, -, -, -⟩ := Place.par_spec hq0 hq1
  refine (ratesSpec_holds _ _ _ hL (parM_nonneg hq0 hq1) hd0 hd1 t A (fun _ => hA)).trans ?_
  obtain ⟨h0, h1⟩ := rate_mem hq0 hq1 t
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0 h1 _)

/-- The `CombHyp` package for `bad`, `F`, `SepGrid` and `ε(q)` under `ginInf`. -/
theorem combHyp_bad {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    CombHyp (ginInf : Measure Conf) (bad (Place.parL q) (Place.parM q) (Place.parD q))
      (F (Place.parL q) (Place.parM q) (Place.parD q)) SepGrid (BadAll.epsilon q) :=
  ⟨fun i => (bad_eq_iUnion_F _ _ _ i).le, sameRes_sepGrid,
    fun t A hA => F_le_epsilon hq0 hq1 t A hA⟩

/-! ## The two exports -/

/-- **Export 1** (N 320–325, E 111–114). For `0 < q < 1` and every finite `I ⊆ ℤ²`,
`ginInf (⋂ i ∈ I, bad L M d i) ≤ ofReal (q ^ |I|)` with `L, M, d = parL q, parM q, parD q`. -/
theorem measure_biInter_bad_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (I : Finset (ℤ × ℤ)) :
    (ginInf : Measure Conf) (⋂ i ∈ I, bad (Place.parL q) (Place.parM q) (Place.parD q) i) ≤
      ENNReal.ofReal (q ^ I.card) := by
  have hH := combHyp_bad hq0 hq1
  exact bad_comb _ _ _ SepGrid (BadAll.epsilon q) q hH.1 hH.2.1 hH.2.2 (epsilon_nonneg q)
    hq0.le hq1.le (BadEvents.three_mul_epsilon_cubeRoot q).le I

/-- **Export 2.** For every injective placement `ι : Box n → ℤ²` of the `n × n` square,
the induced infinite-volume bad family satisfies `HBad` at `q`. -/
theorem hbad_bad {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (ι : Box n → ℤ × ℤ)
    (hι : Function.Injective ι) :
    HBad (ginInf : Measure Conf)
      (fun v => bad (Place.parL q) (Place.parM q) (Place.parD q) (ι v)) q :=
  hbad_of_comb ι hι _ _ _ SepGrid (BadAll.epsilon q) q (combHyp_bad hq0 hq1) (epsilon_nonneg q)
    hq0.le hq1.le (BadEvents.three_mul_epsilon_cubeRoot q).le

/-- Measurability of the `Fail` event for any placed bad family (any parameters). -/
theorem measurableSet_fail_bad (L M d : ℝ) {n : ℕ} (k : ℕ) (ι : Box n → ℤ × ℤ) :
    MeasurableSet (Fail k (fun v : Box n => bad L M d (ι v))) :=
  measurableSet_fail k _ fun v => measurableSet_bad L M d (ι v)

/-! ## Centred `q0` specialisation for `coercive_from_hbad` -/

theorem q0_pos : 0 < q0 := by unfold q0; positivity

theorem q0_lt_one : q0 < 1 := by unfold q0; norm_num

/-- The centred physical bad family on the `n × n` square at `q0 = 2⁻¹⁶`. -/
def badQ0 (n : ℕ) (v : Box n) : Set Conf :=
  bad (Place.parL q0) (Place.parM q0) (Place.parD q0) (Place.ιc n v)

/-- **`hB` of `coercive_from_hbad`** with `Ω n := Conf`, `P n := ginInf`, `Bad := badQ0`. -/
theorem hB_q0 : ∀ n, HBad (ginInf : Measure Conf) (badQ0 n) q0 :=
  fun n => hbad_bad q0_pos q0_lt_one n (Place.ιc n) (Place.ιc_injective n)

/-- **`hFail` of `coercive_from_hbad`** for the same family. -/
theorem hFail_q0 : ∀ n, MeasurableSet (Fail (n / 4) (badQ0 n)) :=
  fun n => measurableSet_fail_bad _ _ _ (n / 4) (Place.ιc n)

/-- Type check only: `coercive_from_hbad` accepts `hB_q0` and `hFail_q0` with the same law,
family and parameters for every `n`; what remains are exactly its hypotheses after `hFail`
(`F GB L C W hL hC hW n0 hn0 hGB hend hmeas hedge`). No conclusion is asserted. -/
example := @coercive_from_hbad (fun _ => Conf) (fun _ => inferInstance)
  (fun _ => (ginInf : Measure Conf)) (fun _ => inferInstance) badQ0 hB_q0 hFail_q0

end

end Ginibre.Limit.BadInf
