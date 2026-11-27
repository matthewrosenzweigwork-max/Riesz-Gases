import Ginibre.Limit.BadEvents
import Ginibre.Limit.TheoremD


















namespace Ginibre.Limit.BadRates

open MeasureTheory Set Filter Topology Ginibre.ConfSpace Ginibre.Finite Ginibre.Graph
open GinibreLimit Ginibre.Limit.BadEvents
open scoped ENNReal

noncomputable section

/-! ## Generic open-set transfer -/

/-- **Open-set portmanteau.** For open `U`, `ginInf U ≤ liminf_N gin N U`. -/
theorem ginInf_le_liminf_of_isOpen {U : Set Conf} (hU : IsOpen U) :
    (ginInf : Measure Conf) U ≤ liminf (fun N => (gin N : Measure Conf) U) atTop :=
  ProbabilityMeasure.le_liminf_measure_open_of_tendsto unmarked_tendsto hU

/-- An eventual bound on the finite laws of an open set transfers to `ginInf`. -/
theorem ginInf_le_of_isOpen {U : Set Conf} (hU : IsOpen U) {b : ℝ≥0∞}
    (hN : ∀ᶠ N in atTop, (gin N : Measure Conf) U ≤ b) :
    (ginInf : Measure Conf) U ≤ b :=
  (ginInf_le_liminf_of_isOpen hU).trans (liminf_le_of_frequently_le' hN.frequently)

/-- The finite law of an open set is the `finLaw` of its `ofTuple` pullback. -/
theorem gin_apply_isOpen (N : ℕ) {U : Set Conf} (hU : IsOpen U) :
    (gin N : Measure Conf) U = finLaw N (ofTuple (N := N) ⁻¹' U) := by
  rw [gin_toMeasure, Measure.map_apply (measurable_ofTuple N) hU.measurableSet]

/-! ## The bulk inclusion for a fixed finite set of sites -/

/-- For a fixed finite `A`, all representative disks eventually lie in the open finite bulk. -/
theorem eventually_disk_subset_bulk {L : ℝ} (hL : 0 < L) (A : Finset (ℤ × ℤ)) :
    ∀ᶠ N : ℕ in atTop, ∀ i ∈ A, ∀ t : Fin 3,
      BadFin.disk L i t ⊆ Metric.ball 0 (Real.sqrt (N : ℝ) / 2) := by
  set R : ℝ := ∑ i ∈ A, (‖BadFin.siteC L i‖ + 12 * L) with hRdef
  have hterm : ∀ i ∈ A, ‖BadFin.siteC L i‖ + 12 * L ≤ R := fun i hi =>
    Finset.single_le_sum (f := fun i => ‖BadFin.siteC L i‖ + 12 * L)
      (fun j _ => by positivity) hi
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun j _ => by positivity
  filter_upwards [eventually_ge_atTop ⌈(2 * R) ^ 2⌉₊] with N hN i hi t
  have hsq : 2 * R ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * R)]
    exact Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by exact_mod_cast hN))
  intro z hz
  have h1 := BadFin.disk_subset_site_ball L hL i t hz
  rw [Metric.mem_ball] at h1 ⊢
  have htri := dist_triangle z (BadFin.siteC L i) 0
  simp only [dist_zero_right] at htri
  rw [dist_zero_right]
  linarith [hterm i hi]

/-! ## F1: empty disks -/

/-- **F1 rate.** For separated sites, `ginInf (⋂ occBad) ≤ ofReal ((3 exp(-L²/50))^|A|)`. -/
theorem occ_rate {L : ℝ} (hL : 0 < L) (A : Finset (ℤ × ℤ)) (hA : SepGrid A) :
    (ginInf : Measure Conf) (⋂ i ∈ A, occBad L i) ≤
      ENNReal.ofReal ((3 * Real.exp (-(L ^ 2 / 50))) ^ A.card) := by
  rw [measure_biInter_occBad_eq]
  refine ginInf_le_of_isOpen (isOpen_biInter_occBadOpen L A) ?_
  have he : (2 * Real.pi)⁻¹ * (Real.pi * L ^ 2 / 25) = L ^ 2 / 50 := by
    field_simp [Real.pi_ne_zero]
    norm_num
  have hdisj : Set.Pairwise (↑A : Set (ℤ × ℤ))
      (Function.onFun Disjoint fun i => Metric.ball (BadFin.siteC L i) (12 * L)) :=
    fun i hi j hj hij => BadAll.disjoint_site_balls hL A hA i hi j hj hij
  filter_upwards [eventually_disk_subset_bulk hL A, eventually_ge_atTop 1] with N hN hN1
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [gin_apply_isOpen _ (isOpen_biInter_occBadOpen L A)]
  have hsub : ofTuple (N := n + 1) ⁻¹' (⋂ i ∈ A, occBadOpen L i) ⊆
      {x | ∀ i ∈ A, ∃ t, ∀ j, x j ∉ BadFin.disk L i t} := by
    intro x hx i hi
    have hx' : x ∈ ofTuple (N := n + 1) ⁻¹' occBadOpen L i := by
      simp only [mem_preimage, mem_iInter] at hx
      exact hx i hi
    exact ofTuple_preimage_occBadOpen_subset L i hx'
  refine (measure_mono hsub).trans ?_
  have h := BadFin.occupancy_bulk n L hL A hdisj (fun i hi t => by exact_mod_cast hN i hi t)
  rwa [he] at h

/-! ## F2: the weight -/

/-- **F2 rate.** For arbitrary finite `A`, with the strict open superlevel event. -/
theorem weight_rate {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (A : Finset (ℤ × ℤ)) :
    (ginInf : Measure Conf)
        (⋂ i ∈ A, {ξ | ENNReal.ofReal M < BadWeight.wt L (BadFin.siteC L i) ξ}) ≤
      ENNReal.ofReal (Real.exp (Real.exp 17 * L ^ 2 - M) ^ A.card) := by
  have hU : IsOpen (⋂ i ∈ A, {ξ : Conf | ENNReal.ofReal M < BadWeight.wt L (BadFin.siteC L i) ξ}) :=
    isOpen_biInter_finset fun i _ => BadWeight.isOpen_lt_wt hL _ M
  refine ginInf_le_of_isOpen hU (Eventually.of_forall fun N => ?_)
  rw [gin_apply_isOpen N hU]
  refine (measure_mono ?_).trans (BadFin.weight_failure N L hL A M)
  intro x hx i hi
  have hx' : x ∈ ofTuple (N := N) ⁻¹'
      {ξ | ENNReal.ofReal M < BadWeight.wt L (BadFin.siteC L i) ξ} := by
    simp only [mem_preimage, mem_iInter] at hx
    exact hx i hi
  rw [ofTuple_preimage_weight hL hM] at hx'
  exact hx'

/-! ## F3: near collisions at the inclusive threshold -/

/-- The strict surrogate at any radius `r ∈ (0,1)` obeys the finite rate at `r`. -/
theorem nearLT_rate {L r : ℝ} (hL : 1 ≤ L) (hr0 : 0 < r) (hr1 : r < 1)
    (A : Finset (ℤ × ℤ)) (hA : SepGrid A) :
    (ginInf : Measure Conf) (⋂ i ∈ A, nearLT L r (BadFin.siteC L i)) ≤
      ENNReal.ofReal ((19806 * L ^ 7 * r) ^ A.card) := by
  have hU : IsOpen (⋂ i ∈ A, nearLT L r (BadFin.siteC L i)) :=
    isOpen_biInter_finset fun i _ => isOpen_nearLT L r _
  refine ginInf_le_of_isOpen hU (Eventually.of_forall fun N => ?_)
  rw [gin_apply_isOpen N hU]
  refine (measure_mono ?_).trans (BadAll.nearCollision_bound N hL hr0 hr1 A hA)
  intro x hx
  simp only [mem_preimage, mem_iInter] at hx ⊢
  exact fun i hi => ofTuple_preimage_nearLT_subset L r _ (hx i hi)

/-- **F3 rate** at the inclusive threshold `d`, constant 19806, for separated sites. -/
theorem near_rate {L d : ℝ} (hL : 1 ≤ L) (hd0 : 0 < d) (hd1 : d < 1)
    (A : Finset (ℤ × ℤ)) (hA : SepGrid A) :
    (ginInf : Measure Conf) (⋂ i ∈ A, nearLE L d (BadFin.siteC L i)) ≤
      ENNReal.ofReal ((19806 * L ^ 7 * d) ^ A.card) := by
  have h : ∀ r, d < r → r < 1 → (ginInf : Measure Conf) (⋂ i ∈ A, nearLE L d (BadFin.siteC L i))
      ≤ ENNReal.ofReal ((19806 * L ^ 7 * r) ^ A.card) := by
    intro r hr hr1
    refine (measure_mono ?_).trans (nearLT_rate hL (hd0.trans hr) hr1 A hA)
    exact biInter_mono subset_rfl fun i _ => nearLE_subset_nearLT L hr _
  have hc : Continuous (fun r : ℝ => ENNReal.ofReal ((19806 * L ^ 7 * r) ^ A.card)) :=
    ENNReal.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).pow _ :
        Continuous (fun r : ℝ => ((19806 * L ^ 7) * r) ^ A.card))
  apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] d ≤ 𝓝 d))
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hd1).filter_mono nhdsWithin_le_nhds] with r hr h1
  exact h r hr h1

/-! ## The per-type contract `ratesSpec` -/

/-- The three per-type rates, in `BadComb` order. -/
def rate (L M d : ℝ) : Fin 3 → ℝ :=
  ![3 * Real.exp (-(L ^ 2 / 50)), Real.exp (Real.exp 17 * L ^ 2 - M), 19806 * L ^ 7 * d]

/-- Spec (b): the per-type probability bounds under `ginInf`. -/
def ratesSpec : Prop :=
  ∀ (L M d : ℝ), 1 ≤ L → 0 ≤ M → 0 < d → d < 1 →
    ∀ (t : Fin 3) (A : Finset (ℤ × ℤ)), (t ≠ 1 → SepGrid A) →
      (ginInf : Measure Conf) (⋂ i ∈ A, F L M d t i)
        ≤ ENNReal.ofReal ((rate L M d t) ^ A.card)


theorem ratesSpec_holds : ratesSpec := by
  intro L M d hL hM hd0 hd1 t A hA
  have hL0 : 0 < L := by linarith
  fin_cases t
  · exact occ_rate hL0 A (hA (by decide))
  · exact weight_rate hL0 hM A
  · exact near_rate hL hd0 hd1 A (hA (by decide))

end

end Ginibre.Limit.BadRates
