import Ginibre.Finite.Campbell





















namespace Ginibre.ConfSpace

open MeasureTheory Topology Filter Set
open scoped CompactlySupported

noncomputable section

/-! ## The space -/

/-- Locally finite counting measures on `ℂ`. -/
structure Conf where
  /-- the underlying measure -/
  toMeasure : Measure ℂ
  /-- natural-number mass on bounded Borel sets -/
  count_nat : ∀ s : Set ℂ, MeasurableSet s → Bornology.IsBounded s → ∃ n : ℕ, toMeasure s = n

namespace Conf

lemma toMeasure_injective : Function.Injective Conf.toMeasure := by
  rintro ⟨μ, h⟩ ⟨ν, h'⟩ (rfl : μ = ν); rfl

@[ext] lemma ext {ξ η : Conf} (h : ξ.toMeasure = η.toMeasure) : ξ = η := toMeasure_injective h

lemma lt_top_of_bounded (ξ : Conf) {s : Set ℂ} (hb : Bornology.IsBounded s) :
    ξ.toMeasure s < ⊤ := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  obtain ⟨n, hn⟩ := ξ.count_nat _ Metric.isClosed_closedBall.measurableSet
    Metric.isBounded_closedBall
  exact (measure_mono hR).trans_lt (hn ▸ ENNReal.natCast_lt_top n)

instance (ξ : Conf) : IsFiniteMeasureOnCompacts ξ.toMeasure :=
  ⟨fun _ hK => ξ.lt_top_of_bounded hK.isBounded⟩

/-- `∫ f dξ`. -/
def stat (ξ : Conf) (f : C_c(ℂ, ℝ)) : ℝ := ∫ x, f x ∂ξ.toMeasure

lemma integrable (ξ : Conf) (f : C_c(ℂ, ℝ)) : Integrable f ξ.toMeasure :=
  f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

end Conf

/-- All test integrals at once. -/
def statAll (ξ : Conf) : C_c(ℂ, ℝ) → ℝ := fun f => ξ.stat f

/-- The vague topology: induced by all `ξ ↦ ∫ f dξ`, `f ∈ C_c(ℂ, ℝ)`. -/
instance : TopologicalSpace Conf := TopologicalSpace.induced statAll inferInstance

lemma continuous_statAll : Continuous statAll := continuous_induced_dom

lemma continuous_stat (f : C_c(ℂ, ℝ)) : Continuous fun ξ : Conf => ξ.stat f :=
  (continuous_apply f).comp continuous_statAll

lemma continuous_iff_stat {X : Type*} [TopologicalSpace X] {g : X → Conf} :
    Continuous g ↔ ∀ f : C_c(ℂ, ℝ), Continuous fun x => (g x).stat f := by
  rw [continuous_induced_rng, continuous_pi_iff]; rfl

/-! ## Urysohn test functions and integral bounds -/

/-- A compactly supported continuous `[0,1]`-valued function equal to one on a compact `K` and
vanishing off an open `U ⊇ K`. -/
lemma exists_cc_between {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : C_c(ℂ, ℝ), EqOn f 1 K ∧ EqOn f 0 Uᶜ ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨f, h1, h0, hc, hI⟩ := exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hKU)
  exact ⟨⟨f, hc⟩, h1, h0, hI⟩

lemma stat_le_measure (ξ : Conf) {f : C_c(ℂ, ℝ)} {U : Set ℂ} (hU : MeasurableSet U)
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (h0 : EqOn f 0 Uᶜ) (hfin : ξ.toMeasure U ≠ ⊤) :
    ξ.stat f ≤ (ξ.toMeasure U).toReal := by
  have hle : (f : ℂ → ℝ) ≤ U.indicator 1 := fun x => by
    by_cases hx : x ∈ U
    · simp [hx, (hf x).2]
    · simp [hx, h0 hx]
  have hint : Integrable (U.indicator (1 : ℂ → ℝ)) ξ.toMeasure :=
    (integrable_indicator_iff hU).2 (integrableOn_const (by simpa [lt_top_iff_ne_top] using hfin))
  calc ξ.stat f ≤ ∫ x, U.indicator 1 x ∂ξ.toMeasure := integral_mono (ξ.integrable f) hint hle
    _ = (ξ.toMeasure U).toReal := by rw [integral_indicator_one hU]; rfl

lemma measure_le_stat (ξ : Conf) {f : C_c(ℂ, ℝ)} {K : Set ℂ} (hK : IsCompact K)
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (h1 : EqOn f 1 K) :
    (ξ.toMeasure K).toReal ≤ ξ.stat f := by
  have hle : K.indicator (1 : ℂ → ℝ) ≤ f := fun x => by
    by_cases hx : x ∈ K
    · simp [hx, h1 hx]
    · simp [hx, (hf x).1]
  have hint : Integrable (K.indicator (1 : ℂ → ℝ)) ξ.toMeasure :=
    (integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const (by simpa [lt_top_iff_ne_top] using hK.measure_lt_top.ne))
  calc (ξ.toMeasure K).toReal = ∫ x, K.indicator 1 x ∂ξ.toMeasure := by
        rw [integral_indicator_one hK.measurableSet]; rfl
    _ ≤ ξ.stat f := integral_mono hint (ξ.integrable f) hle

/-! ## Counts at balls: local constancy when the boundary is not charged -/

lemma nat_eq_of_near {n k : ℕ} (h1 : (n : ℝ) < k + 1 / 2) (h2 : (k : ℝ) - 1 / 2 < n) : n = k := by
  have a : n < k + 1 := by exact_mod_cast (show (n : ℝ) < (k : ℝ) + 1 by linarith)
  have b : k < n + 1 := by exact_mod_cast (show (k : ℝ) < (n : ℝ) + 1 by linarith)
  omega

lemma count_closedBall (ξ : Conf) (c : ℂ) (r : ℝ) :
    ∃ n : ℕ, ξ.toMeasure (Metric.closedBall c r) = n :=
  ξ.count_nat _ Metric.isClosed_closedBall.measurableSet Metric.isBounded_closedBall

/-- Outer approximation: a slightly larger closed ball carries no more mass. -/
lemma exists_outer (ξ : Conf) (c : ℂ) (r : ℝ) :
    ∃ a > r, ξ.toMeasure (Metric.closedBall c a) ≤ ξ.toMeasure (Metric.closedBall c r) := by
  obtain ⟨k, hk⟩ := count_closedBall ξ c r
  set B : ℕ → Set ℂ := fun m => Metric.closedBall c (r + 1 / ((m : ℝ) + 1)) with hB
  have hanti : Antitone B := fun i j hij => Metric.closedBall_subset_closedBall (by
    have : (i : ℝ) + 1 ≤ j + 1 := by exact_mod_cast Nat.succ_le_succ hij
    gcongr)
  have hinter : ⋂ m, B m = Metric.closedBall c r := by
    ext x
    simp only [B, Set.mem_iInter, Metric.mem_closedBall]
    constructor
    · intro h
      by_contra hx
      replace hx := not_le.1 hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      have := h m
      linarith
    · intro h m
      have : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  have ht := tendsto_measure_iInter_atTop (μ := ξ.toMeasure)
    (fun m => Metric.isClosed_closedBall.measurableSet.nullMeasurableSet) hanti
    ⟨0, (ξ.lt_top_of_bounded Metric.isBounded_closedBall).ne⟩
  rw [hinter, hk] at ht
  have hlt : ((k : ℕ) : ENNReal) < (k + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self k
  obtain ⟨m, hm⟩ := ((tendsto_order.1 ht).2 _ hlt).exists
  obtain ⟨n, hn⟩ := count_closedBall ξ c (r + 1 / ((m : ℝ) + 1))
  refine ⟨r + 1 / ((m : ℝ) + 1), by have : 0 < 1 / ((m : ℝ) + 1) := by positivity
                                    linarith, ?_⟩
  rw [hk, hn]
  have : n < k + 1 := by
    have h' : (n : ENNReal) < (k + 1 : ℕ) := by rw [← hn]; exact hm
    exact_mod_cast h'
  exact_mod_cast Nat.lt_succ_iff.1 this

/-- Inner approximation: a slightly smaller closed ball carries the mass of the open ball. -/
lemma exists_inner (ξ : Conf) (c : ℂ) (r : ℝ) :
    ∃ b < r, ξ.toMeasure (Metric.ball c r) ≤ ξ.toMeasure (Metric.closedBall c b) := by
  obtain ⟨k, hk⟩ := ξ.count_nat (Metric.ball c r) Metric.isOpen_ball.measurableSet
    Metric.isBounded_ball
  set C : ℕ → Set ℂ := fun m => Metric.closedBall c (r - 1 / ((m : ℝ) + 1)) with hC
  have hmono : Monotone C := fun i j hij => Metric.closedBall_subset_closedBall (by
    have : (i : ℝ) + 1 ≤ j + 1 := by exact_mod_cast Nat.succ_le_succ hij
    have : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by gcongr
    linarith)
  have hunion : ⋃ m, C m = Metric.ball c r := by
    ext x
    simp only [C, Set.mem_iUnion, Metric.mem_closedBall, Metric.mem_ball]
    constructor
    · rintro ⟨m, hm⟩
      have : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    · intro h
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h)
      exact ⟨m, by linarith⟩
  have hb : ∀ m : ℕ, r - 1 / ((m : ℝ) + 1) < r := fun m => by
    have : 0 < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · exact ⟨_, hb 0, by rw [hk, h0]; simp⟩
  have ht := tendsto_measure_iUnion_atTop (μ := ξ.toMeasure) hmono
  rw [hunion, hk] at ht
  have hlt : ((k - 1 : ℕ) : ENNReal) < (k : ℕ) := by exact_mod_cast Nat.sub_lt hpos one_pos
  obtain ⟨m, hm⟩ := ((tendsto_order.1 ht).1 _ hlt).exists
  obtain ⟨n, hn⟩ := count_closedBall ξ c (r - 1 / ((m : ℝ) + 1))
  refine ⟨_, hb m, ?_⟩
  rw [hk, hn]
  have : k - 1 < n := by
    have h' : ((k - 1 : ℕ) : ENNReal) < n := by rw [← hn]; exact hm
    exact_mod_cast h'
  exact_mod_cast (show k ≤ n by omega)

/-- **Local constancy of counts.**  If `ball c r ⊆ B ⊆ closedBall c r` and the sphere is not
charged by `ξ`, then `η(B) = ξ(B)` for all `η` near `ξ`. -/
theorem eventually_count_eq (ξ : Conf) {c : ℂ} {r : ℝ} {B : Set ℂ}
    (hB1 : Metric.ball c r ⊆ B) (hB2 : B ⊆ Metric.closedBall c r) (hBm : MeasurableSet B)
    (hS : ξ.toMeasure (Metric.sphere c r) = 0) :
    ∀ᶠ η in 𝓝 ξ, η.toMeasure B = ξ.toMeasure B := by
  have hfinB : ∀ η : Conf, η.toMeasure B ≠ ⊤ := fun η =>
    (η.lt_top_of_bounded (Metric.isBounded_closedBall.subset hB2)).ne
  have hfinCl : ∀ η : Conf, η.toMeasure (Metric.closedBall c r) ≠ ⊤ := fun η =>
    (η.lt_top_of_bounded Metric.isBounded_closedBall).ne
  have hfinBall : ∀ (η : Conf) (t : ℝ), η.toMeasure (Metric.ball c t) ≠ ⊤ := fun η t =>
    (η.lt_top_of_bounded Metric.isBounded_ball).ne
  -- the masses of `ball`, `B`, `closedBall` coincide for `ξ`
  have hcl : ξ.toMeasure (Metric.closedBall c r) = ξ.toMeasure (Metric.ball c r) := by
    refine le_antisymm ?_ (measure_mono Metric.ball_subset_closedBall)
    calc ξ.toMeasure (Metric.closedBall c r)
        = ξ.toMeasure (Metric.ball c r ∪ Metric.sphere c r) := by rw [Metric.ball_union_sphere]
      _ ≤ ξ.toMeasure (Metric.ball c r) + ξ.toMeasure (Metric.sphere c r) := measure_union_le _ _
      _ = ξ.toMeasure (Metric.ball c r) := by rw [hS, add_zero]
  obtain ⟨k, hk⟩ := count_closedBall ξ c r
  have hBk : ξ.toMeasure B = k := le_antisymm (hk ▸ measure_mono hB2)
    (hk ▸ hcl ▸ measure_mono hB1)
  obtain ⟨a, ha, houter⟩ := exists_outer ξ c r
  obtain ⟨b, hb, hinner⟩ := exists_inner ξ c r
  obtain ⟨fo, fo1, fo0, foI⟩ := exists_cc_between (isCompact_closedBall c r) Metric.isOpen_ball
    (Metric.closedBall_subset_ball ha)
  obtain ⟨fi, fi1, fi0, fiI⟩ := exists_cc_between (isCompact_closedBall c b) Metric.isOpen_ball
    (Metric.closedBall_subset_ball hb)
  have hξo : ξ.stat fo < k + 1 / 2 := by
    have h1 := stat_le_measure ξ Metric.isOpen_ball.measurableSet foI fo0 (hfinBall ξ a)
    have h2 : (ξ.toMeasure (Metric.ball c a)).toReal ≤ k := by
      have : ξ.toMeasure (Metric.ball c a) ≤ k :=
        (measure_mono Metric.ball_subset_closedBall).trans (houter.trans hk.le)
      simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top k) this
    linarith
  have hξi : (k : ℝ) - 1 / 2 < ξ.stat fi := by
    have h1 := measure_le_stat ξ (isCompact_closedBall c b) fiI fi1
    have h2 : (k : ℝ) ≤ (ξ.toMeasure (Metric.closedBall c b)).toReal := by
      have : (k : ENNReal) ≤ ξ.toMeasure (Metric.closedBall c b) := hk ▸ hcl ▸ hinner
      simpa using ENNReal.toReal_mono (ξ.lt_top_of_bounded Metric.isBounded_closedBall).ne this
    linarith
  have ho := (continuous_stat fo).continuousAt.eventually (gt_mem_nhds hξo)
  have hi := (continuous_stat fi).continuousAt.eventually (lt_mem_nhds hξi)
  filter_upwards [ho, hi] with η hηo hηi
  obtain ⟨n, hn⟩ := η.count_nat B hBm (Metric.isBounded_closedBall.subset hB2)
  have hup : (n : ℝ) < k + 1 / 2 := by
    have h1 : (n : ℝ) ≤ (η.toMeasure (Metric.closedBall c r)).toReal := by
      have := ENNReal.toReal_mono (hfinCl η) (measure_mono hB2 (μ := η.toMeasure))
      rwa [hn, ENNReal.toReal_natCast] at this
    have h2 := measure_le_stat η (isCompact_closedBall c r) foI fo1
    linarith
  have hlow : (k : ℝ) - 1 / 2 < n := by
    have h1 := stat_le_measure η Metric.isOpen_ball.measurableSet fiI fi0 (hfinBall η r)
    have h2 : (η.toMeasure (Metric.ball c r)).toReal ≤ n := by
      have := ENNReal.toReal_mono (hfinB η) (measure_mono hB1 (μ := η.toMeasure))
      rwa [hn, ENNReal.toReal_natCast] at this
    linarith
  rw [hn, hBk, nat_eq_of_near hup hlow]

/-- **Deliverable 3 (open ball).**  `ξ ↦ ξ(B(c,r))` is continuous at `ξ` if `ξ(∂B) = 0`. -/
theorem continuousAt_count_ball (ξ : Conf) (c : ℂ) {r : ℝ} (hr : r ≠ 0)
    (hS : ξ.toMeasure (frontier (Metric.ball c r)) = 0) :
    ContinuousAt (fun η : Conf => η.toMeasure (Metric.ball c r)) ξ := by
  rw [frontier_ball c hr] at hS
  exact tendsto_const_nhds.congr' ((eventually_count_eq ξ subset_rfl Metric.ball_subset_closedBall
    Metric.isOpen_ball.measurableSet hS).mono fun η h => h.symm)

/-- **Deliverable 3 (closed ball).**  `ξ ↦ ξ(B̄(c,r))` is continuous at `ξ` if `ξ(∂B̄) = 0`. -/
theorem continuousAt_count_closedBall (ξ : Conf) (c : ℂ) {r : ℝ} (hr : r ≠ 0)
    (hS : ξ.toMeasure (frontier (Metric.closedBall c r)) = 0) :
    ContinuousAt (fun η : Conf => η.toMeasure (Metric.closedBall c r)) ξ := by
  rw [frontier_closedBall c hr] at hS
  exact tendsto_const_nhds.congr' ((eventually_count_eq ξ Metric.ball_subset_closedBall subset_rfl
    Metric.isClosed_closedBall.measurableSet hS).mono fun η h => h.symm)


/-! ## The count σ-field -/

/-- The count σ-field: generated by `ξ ↦ ξ(B)` for Borel `B` (comap of mathlib's evaluation
σ-field on `Measure ℂ`). -/
instance : MeasurableSpace Conf := MeasurableSpace.comap Conf.toMeasure inferInstance

lemma measurable_toMeasure : Measurable Conf.toMeasure := comap_measurable _

/-- **Deliverable 2 (count maps).**  `ξ ↦ ξ(B)` is measurable for every Borel `B` (in particular
every bounded Borel `B`). -/
theorem measurable_count {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable fun ξ : Conf => ξ.toMeasure B :=
  (Measure.measurable_coe hB).comp measurable_toMeasure

lemma measurable_iff_toMeasure {X : Type*} [MeasurableSpace X] {g : X → Conf} :
    Measurable g ↔ Measurable fun x => (g x).toMeasure := by
  constructor
  · exact fun h => measurable_toMeasure.comp h
  · intro h
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap g (MeasurableSpace.comap Conf.toMeasure _) ≤ _
    rw [MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.1 h

/-! ## The finite carrier -/

open Classical in
lemma conf_apply_eq_card {N : ℕ} (x : Fin N → ℂ) {s : Set ℂ} (hs : MeasurableSet s) :
    Ginibre.Finite.conf x s = ((Finset.univ.filter fun j => x j ∈ s).card : ENNReal) := by
  simp only [Ginibre.Finite.conf, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply' _ hs, Set.indicator, Pi.one_apply]
  rw [Finset.card_filter]
  push_cast
  rfl

open Classical in
/-- The configuration `Σ_j δ_{x_j}` of a labelled tuple (Campbell's `conf`). -/
def ofTuple {N : ℕ} (x : Fin N → ℂ) : Conf :=
  ⟨Ginibre.Finite.conf x, fun _ hs _ => ⟨_, conf_apply_eq_card x hs⟩⟩

@[simp] lemma ofTuple_toMeasure {N : ℕ} (x : Fin N → ℂ) :
    (ofTuple x).toMeasure = Ginibre.Finite.conf x := rfl

lemma stat_ofTuple {N : ℕ} (x : Fin N → ℂ) (f : C_c(ℂ, ℝ)) :
    (ofTuple x).stat f = ∑ j, f (x j) := by
  simp only [Conf.stat, ofTuple_toMeasure, Ginibre.Finite.conf]
  rw [integral_finsetSum_measure (f := fun z => f z) fun j _ =>
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport]
  simp [integral_dirac]

/-- **Deliverable 5 (continuity).** -/
theorem continuous_ofTuple (N : ℕ) : Continuous (ofTuple (N := N)) := by
  rw [continuous_iff_stat]
  intro f
  simp only [stat_ofTuple]
  exact continuous_finsetSum _ fun j _ => f.continuous.comp (continuous_apply j)

/-- **Deliverable 5 (measurability).** -/
theorem measurable_ofTuple (N : ℕ) : Measurable (ofTuple (N := N)) :=
  measurable_iff_toMeasure.2 (Ginibre.Finite.measurable_conf N)

/-! ## A countable determining family of tests; first countability and pseudo-metrizability -/

/-- `bump n`: equal to one on `B̄(0,n)`, zero off `B(0,n+1)`, values in `[0,1]`. -/
def bump (n : ℕ) : C_c(ℂ, ℝ) :=
  Classical.choose (exists_cc_between (isCompact_closedBall (0 : ℂ) n) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (lt_add_one (n : ℝ))))

lemma bump_spec (n : ℕ) :
    EqOn (bump n) 1 (Metric.closedBall 0 n) ∧ EqOn (bump n) 0 (Metric.ball (0 : ℂ) (n + 1))ᶜ ∧
      ∀ x, bump n x ∈ Icc (0 : ℝ) 1 :=
  Classical.choose_spec (exists_cc_between (isCompact_closedBall (0 : ℂ) n) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (lt_add_one (n : ℝ))))

/-- A countable dense sequence in `C(ℂ, ℝ)` (compact-open topology; mathlib's separability). -/
def denseCM (i : ℕ) : C(ℂ, ℝ) := TopologicalSpace.denseSeq C(ℂ, ℝ) i

/-- The index type of the countable test family. -/
abbrev TestIdx : Type := ℕ ⊕ ℕ × ℕ

/-- **The countable test family**: the bumps, and the products `bump n · denseCM i`. -/
def testFn : TestIdx → C_c(ℂ, ℝ)
  | Sum.inl n => bump n
  | Sum.inr (n, i) => ⟨(bump n : C(ℂ, ℝ)) * denseCM i, (bump n).hasCompactSupport.mul_right⟩

/-- The countable statistics. -/
def statCount (ξ : Conf) : TestIdx → ℝ := fun k => ξ.stat (testFn k)

/-- Every test function vanishes outside some `B̄(0, n)`. -/
lemma exists_radius (f : C_c(ℂ, ℝ)) : ∃ n : ℕ, ∀ x, (n : ℝ) < ‖x‖ → f x = 0 := by
  obtain ⟨R, hR⟩ := (f.hasCompactSupport.isCompact.isBounded).subset_closedBall (0 : ℂ)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  refine ⟨n, fun x hx => ?_⟩
  by_contra h
  have := hR (subset_tsupport _ h)
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

/-- **Uniform-on-compacts approximation by the test family.** -/
lemma exists_test_approx (f : C_c(ℂ, ℝ)) {n : ℕ} (hsupp : ∀ x, (n : ℝ) < ‖x‖ → f x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ i : ℕ, ∀ x, |f x - testFn (Sum.inr (n, i)) x| ≤ ε * testFn (Sum.inl (n + 1)) x := by
  set K : Set ℂ := Metric.closedBall 0 ((n : ℝ) + 1)
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hopen : IsOpen {g : C(ℂ, ℝ) | dist (g.restrict K) ((f : C(ℂ, ℝ)).restrict K) < ε} :=
    isOpen_lt ((ContinuousMap.continuous_restrict K).dist continuous_const) continuous_const
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq C(ℂ, ℝ)).exists_mem_open hopen
    ⟨f, by simp [hε]⟩
  have hclose : ∀ x ∈ K, |denseCM i x - f x| < ε := fun x hx => by
    have := ContinuousMap.dist_apply_le_dist (f := (denseCM i).restrict K)
      (g := (f : C(ℂ, ℝ)).restrict K) ⟨x, hx⟩
    rw [Real.dist_eq] at this
    exact lt_of_le_of_lt this hi
  refine ⟨i, fun x => ?_⟩
  obtain ⟨b1, b0, bI⟩ := bump_spec n
  obtain ⟨c1, -, cI⟩ := bump_spec (n + 1)
  simp only [testFn, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.mul_apply]
  by_cases hx : ‖x‖ ≤ n
  · have hxK : x ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hb : bump n x = 1 := b1 (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx)
    have hc : bump (n + 1) x = 1 := c1 (by
      rw [Metric.mem_closedBall, dist_zero_right]; push_cast; linarith)
    rw [show ((bump n : C(ℂ, ℝ)) x) = bump n x from rfl, hb, hc, one_mul, mul_one, abs_sub_comm]
    exact (hclose x hxK).le
  · have hf0 : f x = 0 := hsupp x (lt_of_not_ge hx)
    by_cases hxK : x ∈ K
    · have hc : bump (n + 1) x = 1 := c1 (by
        rw [Metric.mem_closedBall, dist_zero_right] at hxK ⊢; push_cast; exact hxK)
      rw [hf0, hc, mul_one, zero_sub, abs_neg, abs_mul,
        show ((bump n : C(ℂ, ℝ)) x) = bump n x from rfl]
      have h1 : |bump n x| ≤ 1 := by rw [abs_of_nonneg (bI x).1]; exact (bI x).2
      have h2 : |denseCM i x| < ε := by simpa [hf0] using hclose x hxK
      calc |bump n x| * |denseCM i x| ≤ 1 * |denseCM i x| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ ε := by rw [one_mul]; exact h2.le
    · have hb : bump n x = 0 := b0 (by
        intro hm
        apply hxK
        rw [Metric.mem_ball, dist_zero_right] at hm
        rw [Metric.mem_closedBall, dist_zero_right]; exact hm.le)
      rw [hf0, show ((bump n : C(ℂ, ℝ)) x) = bump n x from rfl, hb, zero_mul, sub_zero, abs_zero]
      exact mul_nonneg hε.le (cI x).1

/-- The integral form of the approximation. -/
lemma stat_approx (ξ η : Conf) (f : C_c(ℂ, ℝ)) {ε : ℝ} {n i : ℕ}
    (h : ∀ x, |f x - testFn (Sum.inr (n, i)) x| ≤ ε * testFn (Sum.inl (n + 1)) x) :
    |η.stat f - ξ.stat f| ≤ |η.stat (testFn (Sum.inr (n, i))) - ξ.stat (testFn (Sum.inr (n, i)))| +
      ε * (η.stat (testFn (Sum.inl (n + 1))) + ξ.stat (testFn (Sum.inl (n + 1)))) := by
  set g := testFn (Sum.inr (n, i))
  set h' := testFn (Sum.inl (n + 1))
  have key : ∀ ζ : Conf, |ζ.stat f - ζ.stat g| ≤ ε * ζ.stat h' := fun ζ => by
    have hfg : ζ.stat f - ζ.stat g = ∫ x, (f x - g x) ∂ζ.toMeasure :=
      (integral_sub (ζ.integrable f) (ζ.integrable g)).symm
    rw [hfg]
    calc |∫ x, (f x - g x) ∂ζ.toMeasure| ≤ ∫ x, |f x - g x| ∂ζ.toMeasure :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, ε * h' x ∂ζ.toMeasure :=
          integral_mono ((ζ.integrable f).sub (ζ.integrable g)).abs
            ((ζ.integrable h').const_mul ε) h
      _ = ε * ζ.stat h' := integral_const_mul _ _
  have k1 := key η
  have k2 := key ξ
  have e : η.stat f - ξ.stat f =
      (η.stat f - η.stat g) + (η.stat g - ξ.stat g) - (ξ.stat f - ξ.stat g) := by ring
  rw [e]
  calc |(η.stat f - η.stat g) + (η.stat g - ξ.stat g) - (ξ.stat f - ξ.stat g)|
      ≤ |η.stat f - η.stat g| + |η.stat g - ξ.stat g| + |ξ.stat f - ξ.stat g| := by
        have := abs_sub (η.stat f - η.stat g + (η.stat g - ξ.stat g)) (ξ.stat f - ξ.stat g)
        have := abs_add_le (η.stat f - η.stat g) (η.stat g - ξ.stat g)
        linarith
    _ ≤ _ := by nlinarith

/-- **The vague topology is induced by the countable test family.** -/
theorem vague_eq_countable :
    (inferInstance : TopologicalSpace Conf) = TopologicalSpace.induced statCount inferInstance := by
  refine le_antisymm ?_ ?_
  · exact continuous_iff_le_induced.1 (continuous_pi fun k => continuous_stat (testFn k))
  · let τc : TopologicalSpace Conf := TopologicalSpace.induced statCount inferInstance
    have hsc : Continuous statCount := continuous_induced_dom
    have hcoord : ∀ k, Continuous fun ξ : Conf => ξ.stat (testFn k) := fun k =>
      (continuous_apply k).comp hsc
    refine continuous_iff_le_induced.1 (continuous_pi fun f => ?_)
    show Continuous fun ξ : Conf => ξ.stat f
    rw [continuous_iff_continuousAt]
    intro ξ
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε0 hε0
    obtain ⟨n, hn⟩ := exists_radius f
    set S := ξ.stat (testFn (Sum.inl (n + 1)))
    have hS1 : 0 < |S| + 1 := by positivity
    set ε := ε0 / (4 * (|S| + 1)) with hεdef
    have hε : 0 < ε := by positivity
    obtain ⟨i, happ⟩ := exists_test_approx f hn hε
    have hg := (hcoord (Sum.inr (n, i))).continuousAt.eventually
      (Metric.ball_mem_nhds (ξ.stat (testFn (Sum.inr (n, i)))) (half_pos hε0))
    have hh := (hcoord (Sum.inl (n + 1))).continuousAt.eventually
      (Metric.ball_mem_nhds S one_pos)
    filter_upwards [hg, hh] with η hηg hηh
    rw [Real.dist_eq] at hηg hηh
    rw [Real.dist_eq]
    have hb := stat_approx ξ η f happ
    have hSabs : S ≤ |S| := le_abs_self S
    have hηS : η.stat (testFn (Sum.inl (n + 1))) < |S| + 1 := by
      have := (abs_lt.1 hηh).2; linarith
    have hsum : η.stat (testFn (Sum.inl (n + 1))) + S < 2 * (|S| + 1) := by linarith
    have hεS : ε * (η.stat (testFn (Sum.inl (n + 1))) + S) ≤ ε0 / 2 := by
      have : ε * (2 * (|S| + 1)) = ε0 / 2 := by
        rw [hεdef]; field_simp; ring
      nlinarith
    linarith

/-- `statCount` is an inducing map for the vague topology. -/
theorem isInducing_statCount : IsInducing statCount := ⟨vague_eq_countable⟩

/-- **Deliverable 4.**  `Conf` is pseudo-metrizable (pull back the product metric of the countable
product `TestIdx → ℝ` along `statCount`). -/
instance : TopologicalSpace.PseudoMetrizableSpace Conf := isInducing_statCount.pseudoMetrizableSpace


instance : FirstCountableTopology Conf :=
  TopologicalSpace.PseudoMetrizableSpace.firstCountableTopology

/-- An explicit pseudo-distance: the countable-product distance `PiCountable.dist` of the test
statistics. -/
def confDist (ξ η : Conf) : ℝ :=
  @dist (TestIdx → ℝ) PiCountable.dist (statCount ξ) (statCount η)

/-! ## Borel σ-field = count σ-field -/

lemma measurable_stat (f : C_c(ℂ, ℝ)) : Measurable fun ξ : Conf => ξ.stat f := by
  have hf : Measurable fun x : ℂ => ENNReal.ofReal (f x) := f.continuous.measurable.ennreal_ofReal
  have hf' : Measurable fun x : ℂ => ENNReal.ofReal (-f x) :=
    f.continuous.measurable.neg.ennreal_ofReal
  have e : (fun ξ : Conf => ξ.stat f) = fun ξ =>
      (∫⁻ x, ENNReal.ofReal (f x) ∂ξ.toMeasure).toReal -
        (∫⁻ x, ENNReal.ofReal (-f x) ∂ξ.toMeasure).toReal := by
    funext ξ
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (ξ.integrable f)
  rw [e]
  exact (((Measure.measurable_lintegral hf).comp measurable_toMeasure).ennreal_toReal).sub
    (((Measure.measurable_lintegral hf').comp measurable_toMeasure).ennreal_toReal)

/-- Borel ⊆ count σ-field. -/
theorem borel_le_countSigma : borel Conf ≤ (inferInstance : MeasurableSpace Conf) := by
  have h1 : borel Conf = MeasurableSpace.comap statCount (borel (TestIdx → ℝ)) := by
    have h := @borel_comap Conf (TestIdx → ℝ) statCount inferInstance
    rw [← vague_eq_countable] at h
    exact h
  rw [h1, ← BorelSpace.measurable_eq]
  exact measurable_iff_comap_le.1 (measurable_pi_iff.2 fun k => measurable_stat (testFn k))

/-- Lower semicontinuity of open counts. -/
theorem lowerSemicontinuous_count_open {U : Set ℂ} (hU : IsOpen U) :
    LowerSemicontinuous fun ξ : Conf => ξ.toMeasure U := by
  intro ξ y hy
  change y < ξ.toMeasure U at hy
  show ∀ᶠ η in 𝓝 ξ, y < η.toMeasure U
  rw [hU.measure_eq_iSup_isCompact ξ.toMeasure] at hy
  obtain ⟨K, hy⟩ := lt_iSup_iff.1 hy
  obtain ⟨hKU, hy⟩ := lt_iSup_iff.1 hy
  obtain ⟨hK, hy⟩ := lt_iSup_iff.1 hy
  obtain ⟨f, f1, f0, fI⟩ := exists_cc_between hK hU hKU
  have hξ : y < ENNReal.ofReal (ξ.stat f) := by
    refine hy.trans_le ?_
    rw [← ENNReal.ofReal_toReal hK.measure_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (measure_le_stat ξ hK fI f1)
  have hc : Continuous fun η : Conf => ENNReal.ofReal (η.stat f) :=
    ENNReal.continuous_ofReal.comp (continuous_stat f)
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hξ)] with η hη
  refine hη.trans_le ?_
  by_cases htop : η.toMeasure U = ⊤
  · rw [htop]; exact le_top
  · rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal (stat_le_measure η hU.measurableSet fI f0 htop)

/-- Count σ-field ⊆ Borel. -/
theorem countSigma_le_borel : (inferInstance : MeasurableSpace Conf) ≤ borel Conf := by
  let mB : MeasurableSpace Conf := borel Conf
  have : BorelSpace Conf := ⟨rfl⟩
  -- open sets
  have hopen : ∀ U : Set ℂ, IsOpen U → Measurable fun ξ : Conf => ξ.toMeasure U :=
    fun U hU => (lowerSemicontinuous_count_open hU).measurable
  -- bounded truncations of Borel sets
  have htrunc : ∀ (R : ℕ) (s : Set ℂ), MeasurableSet s →
      Measurable fun ξ : Conf => ξ.toMeasure (s ∩ Metric.ball 0 R) := by
    intro R s hs
    set V : Set ℂ := Metric.ball 0 R
    have hVfin : ∀ ξ : Conf, ξ.toMeasure V ≠ ⊤ := fun ξ => (ξ.lt_top_of_bounded Metric.isBounded_ball).ne
    have hgen : (inferInstance : MeasurableSpace ℂ) =
        MeasurableSpace.generateFrom {s : Set ℂ | IsOpen s} := BorelSpace.measurable_eq
    refine MeasurableSpace.induction_on_inter (C := fun s _ =>
      Measurable fun ξ : Conf => ξ.toMeasure (s ∩ V)) hgen isPiSystem_isOpen ?_ ?_ ?_ ?_ s hs
    · simp
    · intro t ht
      exact hopen _ ((show IsOpen t from ht).inter Metric.isOpen_ball)
    · intro t htm ih
      have e : ∀ ξ : Conf, ξ.toMeasure (tᶜ ∩ V) = ξ.toMeasure V - ξ.toMeasure (t ∩ V) := by
        intro ξ
        have : tᶜ ∩ V = V \ (t ∩ V) := by ext x; simp [and_comm]
        rw [this, measure_sdiff Set.inter_subset_right (htm.inter Metric.isOpen_ball.measurableSet).nullMeasurableSet
          (ne_top_of_le_ne_top (hVfin ξ) (measure_mono Set.inter_subset_right))]
      simp_rw [e]
      exact (hopen V Metric.isOpen_ball).sub ih
    · intro g hdisj hgm ih
      have e : ∀ ξ : Conf, ξ.toMeasure ((⋃ i, g i) ∩ V) = ∑' i, ξ.toMeasure (g i ∩ V) := by
        intro ξ
        rw [Set.iUnion_inter]
        exact measure_iUnion (fun i j hij => (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left)
          fun i => (hgm i).inter Metric.isOpen_ball.measurableSet
      simp_rw [e]
      exact Measurable.tsum ih
  have hall : ∀ s : Set ℂ, MeasurableSet s → Measurable fun ξ : Conf => ξ.toMeasure s := by
    intro s hs
    have e : ∀ ξ : Conf, ξ.toMeasure s = ⨆ R : ℕ, ξ.toMeasure (s ∩ Metric.ball 0 R) := by
      intro ξ
      have hU : ⋃ R : ℕ, s ∩ Metric.ball (0 : ℂ) R = s := by
        rw [← Set.inter_iUnion, Metric.iUnion_ball_nat, Set.inter_univ]
      conv_lhs => rw [← hU]
      exact Monotone.measure_iUnion (fun i j hij =>
        Set.inter_subset_inter_right _ (Metric.ball_subset_ball (by exact_mod_cast hij)))
    simp_rw [e]
    exact Measurable.iSup fun R => htrunc R s hs
  have hm : Measurable Conf.toMeasure := Measure.measurable_of_measurable_coe _ hall
  exact measurable_iff_comap_le.1 hm

/-- **Deliverable 2.**  The Borel σ-field of the vague topology equals the count σ-field. -/
theorem borel_eq_countSigma : borel Conf = (inferInstance : MeasurableSpace Conf) :=
  le_antisymm borel_le_countSigma countSigma_le_borel

instance : BorelSpace Conf := ⟨borel_eq_countSigma.symm⟩

/-! ## Separation: the test integrals determine the configuration -/

lemma measure_open_le_of_stat (ξ η : Conf) (h : ∀ f : C_c(ℂ, ℝ), ξ.stat f = η.stat f)
    {U : Set ℂ} (hU : IsOpen U) : ξ.toMeasure U ≤ η.toMeasure U := by
  rw [hU.measure_eq_iSup_isCompact ξ.toMeasure]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  obtain ⟨f, f1, f0, fI⟩ := exists_cc_between hK hU hKU
  by_cases htop : η.toMeasure U = ⊤
  · rw [htop]; exact le_top
  rw [← ENNReal.ofReal_toReal hK.measure_lt_top.ne, ← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal ((measure_le_stat ξ hK fI f1).trans ?_)
  rw [h f]
  exact stat_le_measure η hU.measurableSet fI f0 htop

/-- **The test integrals determine the configuration.** -/
theorem statAll_injective : Function.Injective statAll := by
  intro ξ η h
  have h' : ∀ f, ξ.stat f = η.stat f := fun f => congrFun h f
  have hopen : ∀ U : Set ℂ, IsOpen U → ξ.toMeasure U = η.toMeasure U := fun U hU =>
    le_antisymm (measure_open_le_of_stat ξ η h' hU)
      (measure_open_le_of_stat η ξ (fun f => (h' f).symm) hU)
  ext1
  ext s _
  rw [Set.measure_eq_iInf_isOpen s ξ.toMeasure, Set.measure_eq_iInf_isOpen s η.toMeasure]
  refine iInf_congr fun U => iInf_congr fun _ => iInf_congr fun hU => hopen U hU

/-- `Conf` is Hausdorff. -/
instance : T2Space Conf := T2Space.of_injective_continuous statAll_injective continuous_statAll

/-- **Deliverable 4.**  `Conf` is metrizable. -/
instance : TopologicalSpace.MetrizableSpace Conf := inferInstance

end

end Ginibre.ConfSpace
