import Ginibre.Conf.Space



















namespace Ginibre.ConfSpace

open MeasureTheory Topology Filter Set
open scoped CompactlySupported

noncomputable section

/-! ## Natural counts -/

lemma count_nat_of_bounded (ξ : Conf) {S : Set ℂ} (hS : MeasurableSet S)
    (hb : Bornology.IsBounded S) : ∃ n : ℕ, ξ.toMeasure S = n := ξ.count_nat S hS hb

/-- A natural count below one is zero. -/
lemma eq_zero_of_lt_one (ξ : Conf) {S : Set ℂ} (hS : MeasurableSet S)
    (hb : Bornology.IsBounded S) (h : ξ.toMeasure S < 1) : ξ.toMeasure S = 0 := by
  obtain ⟨n, hn⟩ := ξ.count_nat S hS hb
  rw [hn] at h ⊢
  have : n < 1 := by exact_mod_cast h
  simp [Nat.lt_one_iff.1 this]

/-! ## Atoms -/

/-- Shrinking closed balls about `y` within a bounded set lose all mass not at `y`. -/
lemma exists_ball_null (ξ : Conf) {S : Set ℂ} (hS : MeasurableSet S)
    (hb : Bornology.IsBounded S) (y : ℂ) (hy : ξ.toMeasure ({y} ∩ S) = 0) :
    ∃ ρ > 0, ξ.toMeasure (Metric.ball y ρ ∩ S) = 0 := by
  set B : ℕ → Set ℂ := fun m => Metric.closedBall y (1 / ((m : ℝ) + 1)) ∩ S
  have hanti : Antitone B := fun i j hij => Set.inter_subset_inter_left _
    (Metric.closedBall_subset_closedBall (by
      have : (i : ℝ) + 1 ≤ j + 1 := by exact_mod_cast Nat.succ_le_succ hij
      gcongr))
  have hinter : ⋂ m, B m = {y} ∩ S := by
    ext x
    simp only [B, Set.mem_iInter, Set.mem_inter_iff, Metric.mem_closedBall,
      Set.mem_singleton_iff]
    constructor
    · intro h
      refine ⟨?_, (h 0).2⟩
      by_contra hxy
      have hd : 0 < dist x y := dist_pos.2 hxy
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd
      linarith [(h m).1]
    · rintro ⟨rfl, hx⟩ m
      exact ⟨by rw [dist_self]; positivity, hx⟩
  have ht := tendsto_measure_iInter_atTop (μ := ξ.toMeasure)
    (fun m => (Metric.isClosed_closedBall.measurableSet.inter hS).nullMeasurableSet) hanti
    ⟨0, (ξ.lt_top_of_bounded (hb.subset Set.inter_subset_right)).ne⟩
  rw [hinter, hy] at ht
  obtain ⟨m, hm⟩ := ((tendsto_order.1 ht).2 1 one_pos).exists
  have h0 := eq_zero_of_lt_one ξ (Metric.isClosed_closedBall.measurableSet.inter hS)
    (hb.subset Set.inter_subset_right) hm
  refine ⟨1 / ((m : ℝ) + 1), by positivity, measure_mono_null ?_ h0⟩
  exact Set.inter_subset_inter_left _ Metric.ball_subset_closedBall

/-- **Atom existence.**  A configuration charging a bounded Borel set has an atom in it. -/
theorem exists_atom (ξ : Conf) {S : Set ℂ} (hS : MeasurableSet S)
    (hb : Bornology.IsBounded S) (hpos : ξ.toMeasure S ≠ 0) :
    ∃ x ∈ S, ξ.toMeasure {x} ≠ 0 := by
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  have hnull : ∀ y : ℂ, ξ.toMeasure ({y} ∩ S) = 0 := fun y => by
    by_cases hy : y ∈ S
    · exact measure_mono_null Set.inter_subset_left (hno y hy)
    · rw [Set.singleton_inter_eq_empty.2 hy, measure_empty]
  choose ρ hρ hρ0 using fun y => exists_ball_null ξ hS hb y (hnull y)
  have hK : IsCompact (closure S) := hb.isCompact_closure
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y => Metric.ball y (ρ y))
    (fun y => Metric.isOpen_ball) fun y _ => Set.mem_iUnion.2 ⟨y, Metric.mem_ball_self (hρ y)⟩
  apply hpos
  have hsub : S ⊆ ⋃ y ∈ t, Metric.ball y (ρ y) ∩ S := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (subset_closure hx))
    exact Set.mem_iUnion₂.2 ⟨y, hy, hxy, hx⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff t.countable_toSet).2 fun y _ => hρ0 y)

/-! ## Representation of a window as a finite tuple -/

lemma conf_append {m n : ℕ} (a : Fin m → ℂ) (b : Fin n → ℂ) :
    Ginibre.Finite.conf (Fin.append a b) = Ginibre.Finite.conf a + Ginibre.Finite.conf b := by
  simp [Ginibre.Finite.conf, Fin.sum_univ_add]

lemma conf_const (m : ℕ) (x : ℂ) :
    Ginibre.Finite.conf (fun _ : Fin m => x) = (m : ENNReal) • Measure.dirac x := by
  simp only [Ginibre.Finite.conf, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact (Nat.cast_smul_eq_nsmul ENNReal m _).symm

/-- **Representation.**  The restriction of a configuration to a bounded Borel set `S` is
`Σ_j δ_{a_j}` for a finite tuple of points of `S` (atoms with multiplicity). -/
theorem exists_tuple_restrict (ξ : Conf) {S : Set ℂ} (hS : MeasurableSet S)
    (hb : Bornology.IsBounded S) :
    ∃ (N : ℕ) (a : Fin N → ℂ), ξ.toMeasure.restrict S = Ginibre.Finite.conf a ∧ ∀ j, a j ∈ S := by
  obtain ⟨k, hk⟩ := ξ.count_nat S hS hb
  induction k using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · refine ⟨0, Fin.elim0, ?_, fun j => j.elim0⟩
      rw [Measure.restrict_eq_zero.2 (by rw [hk, h0]; simp)]
      simp [Ginibre.Finite.conf]
    · obtain ⟨x, hxS, hx⟩ := exists_atom ξ hS hb (by rw [hk]; exact_mod_cast hpos.ne')
      obtain ⟨m, hm⟩ := ξ.count_nat {x} (measurableSet_singleton x) Bornology.isBounded_singleton
      have hm0 : 0 < m := by
        rw [hm] at hx
        exact Nat.pos_of_ne_zero (by exact_mod_cast hx)
      have hT : MeasurableSet (S \ {x}) := hS.diff (measurableSet_singleton x)
      have hsplit : ξ.toMeasure S = ξ.toMeasure (S \ {x}) + ξ.toMeasure {x} := by
        rw [← measure_union Set.disjoint_sdiff_left (measurableSet_singleton x),
          Set.sdiff_union_self, Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.2 hxS)]
      obtain ⟨k', hk'⟩ := ξ.count_nat (S \ {x}) hT (hb.subset Set.sdiff_subset)
      have hkk : k' + m = k := by
        have : ((k' + m : ℕ) : ENNReal) = k := by rw [Nat.cast_add, ← hk', ← hm, ← hsplit, hk]
        exact_mod_cast this
      obtain ⟨N, a, ha, haS⟩ := ih k' (by omega) hT (hb.subset Set.sdiff_subset) hk'
      refine ⟨N + m, Fin.append a (fun _ : Fin m => x), ?_, fun j => ?_⟩
      · rw [conf_append, conf_const, ← ha, ← hm, ← Measure.restrict_singleton,
          ← Measure.restrict_union Set.disjoint_sdiff_left (measurableSet_singleton x),
          Set.sdiff_union_self, Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.2 hxS)]
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simp only [Fin.append_left]; exact (haS i).1
        · simp only [Fin.append_right]; exact hxS

/-! ## The window-matching lemma -/

lemma exists_pos_le_finset {α : Type*} (s : Finset α) (g : α → ℝ) (hg : ∀ p ∈ s, 0 < g p) :
    ∃ ρ > 0, ∀ p ∈ s, ρ ≤ g p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ρ, hρ, hρs⟩ := ih fun p hp => hg p (Finset.mem_insert_of_mem hp)
    refine ⟨min ρ (g a), lt_min hρ (hg a (Finset.mem_insert_self a s)), fun p hp => ?_⟩
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hρs p hp)

open Classical in
/-- Masses of points of a window equal the multiplicities in its representing tuple. -/
lemma measure_singleton_eq_card (ξ : Conf) {S : Set ℂ} (_hS : MeasurableSet S) {N : ℕ}
    {a : Fin N → ℂ} (ha : ξ.toMeasure.restrict S = Ginibre.Finite.conf a) {x : ℂ} (hx : x ∈ S) :
    ξ.toMeasure {x} = ((Finset.univ.filter fun j => a j = x).card : ENNReal) := by
  have h1 := congrArg (fun μ : Measure ℂ => μ {x}) ha
  simp only [Measure.restrict_apply (measurableSet_singleton x),
    Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hx)] at h1
  rw [h1, conf_apply_eq_card a (measurableSet_singleton x)]
  simp

open Classical in
/-- **The window-matching lemma** (B12 spec §2, no simplicity hypothesis).  If `ξ_n → ξ` vaguely
along a filter `l` and `ξ` does not charge the boundary of `B̄(c,r)`, write `ξ|_B = Σ_{j<k} δ_{a_j}`
(atoms with multiplicity, all in the open ball).  Then for every `ε > 0`, eventually
`ξ_n|_B = Σ_{j<k} δ_{b_j}` with the same `k`, all `b_j ∈ B̄(c,r)`, and `dist (b_j, a_j) < ε`. -/
theorem window_matching {ι : Type*} {l : Filter ι} {ξs : ι → Conf} {ξ : Conf}
    (hlim : Tendsto ξs l (𝓝 ξ)) (c : ℂ) {r : ℝ} (hr : r ≠ 0)
    (hS : ξ.toMeasure (frontier (Metric.closedBall c r)) = 0) :
    ∃ (k : ℕ) (a : Fin k → ℂ),
      ξ.toMeasure.restrict (Metric.closedBall c r) = Ginibre.Finite.conf a ∧
      (∀ j, a j ∈ Metric.ball c r) ∧
      ∀ ε > 0, ∀ᶠ i in l, ∃ b : Fin k → ℂ,
        (ξs i).toMeasure.restrict (Metric.closedBall c r) = Ginibre.Finite.conf b ∧
        (∀ j, b j ∈ Metric.closedBall c r) ∧ ∀ j, dist (b j) (a j) < ε := by
  set B := Metric.closedBall c r with hBdef
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hBb : Bornology.IsBounded B := Metric.isBounded_closedBall
  rw [frontier_closedBall c hr] at hS
  obtain ⟨k, a, ha, haB⟩ := exists_tuple_restrict ξ hBm hBb
  have hmass : ∀ j, ξ.toMeasure {a j} ≠ 0 := fun j => by
    rw [measure_singleton_eq_card ξ hBm ha (haB j)]
    exact_mod_cast (Finset.card_pos.2 ⟨j, by simp⟩).ne'
  have haBall : ∀ j, a j ∈ Metric.ball c r := fun j => by
    rcases (Metric.mem_closedBall.1 (haB j)).lt_or_eq with h | h
    · exact h
    · exfalso
      exact hmass j (measure_mono_null (Set.singleton_subset_iff.2 (Metric.mem_sphere.2 h)) hS)
  refine ⟨k, a, ha, haBall, fun ε hε => ?_⟩
  -- radii
  choose t ht htle using fun x : ℂ => exists_outer ξ x 0
  set A : Finset ℂ := Finset.univ.image a
  have hA : ∀ x ∈ A, x ∈ Metric.ball c r := fun x hx => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx; exact haBall j
  set gfun : ℂ × ℂ → ℝ := fun p =>
    if p.1 = p.2 then min (min (t p.1 / 2) (r - dist p.1 c)) (ε / 2) else dist p.1 p.2 / 2
  have hgpos : ∀ p ∈ A ×ˢ A, 0 < gfun p := fun p hp => by
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    simp only [gfun]
    split_ifs with h
    · have := ht p.1
      have := hA p.1 h1
      rw [Metric.mem_ball] at this
      exact lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    · exact half_pos (dist_pos.2 h)
  obtain ⟨ρ, hρ, hρle⟩ := exists_pos_le_finset (A ×ˢ A) gfun hgpos
  have hρx : ∀ x ∈ A, ρ ≤ t x / 2 ∧ ρ ≤ r - dist x c ∧ ρ ≤ ε / 2 := fun x hx => by
    have := hρle (x, x) (Finset.mem_product.2 ⟨hx, hx⟩)
    simp only [gfun, ite_true] at this
    exact ⟨this.trans ((min_le_left _ _).trans (min_le_left _ _)),
      this.trans ((min_le_left _ _).trans (min_le_right _ _)), this.trans (min_le_right _ _)⟩
  have hρxy : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2 * ρ ≤ dist x y := fun x hx y hy hxy => by
    have := hρle (x, y) (Finset.mem_product.2 ⟨hx, hy⟩)
    simp only [gfun, hxy, ite_false] at this
    linarith
  have hdisj : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (Metric.ball x ρ) (Metric.ball y ρ) :=
    fun x hx y hy hxy => Metric.ball_disjoint_ball (by linarith [hρxy x hx y hy hxy])
  have hballB : ∀ x ∈ A, Metric.ball x ρ ⊆ B := fun x hx => by
    refine Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall' ?_)
    linarith [(hρx x hx).2.1]
  -- the balls about the atoms carry exactly the atom masses, also in the limit
  have hball_eq : ∀ x ∈ A, ξ.toMeasure (Metric.ball x ρ) = ξ.toMeasure {x} := fun x hx => by
    have hle : ξ.toMeasure (Metric.ball x ρ) ≤ ξ.toMeasure {x} := by
      rw [← Metric.closedBall_zero]
      refine (measure_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall ?_))).trans (htle x)
      linarith [(hρx x hx).1, ht x]
    exact le_antisymm hle (measure_mono (Set.singleton_subset_iff.2 (Metric.mem_ball_self hρ)))
  have hsph : ∀ x ∈ A, ξ.toMeasure (Metric.sphere x ρ) = 0 := fun x hx => by
    have hsub : Metric.sphere x ρ ⊆ Metric.closedBall x (t x) \ {x} := fun y hy => by
      refine ⟨Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall
        (by linarith [(hρx x hx).1, ht x])) hy, fun hyx => ?_⟩
      rw [Set.mem_singleton_iff.1 hyx, Metric.mem_sphere, dist_self] at hy
      linarith
    refine measure_mono_null hsub ?_
    rw [measure_sdiff (Set.singleton_subset_iff.2 (Metric.mem_closedBall_self (ht x).le))
      (measurableSet_singleton x).nullMeasurableSet (measure_ne_top_of_subset
        (Set.singleton_subset_iff.2 (Metric.mem_closedBall_self (ht x).le))
        (ξ.lt_top_of_bounded Metric.isBounded_closedBall).ne)]
    rw [← Metric.closedBall_zero] at *
    exact tsub_eq_zero_of_le (htle x)
  have hev_balls : ∀ᶠ i in l, ∀ x ∈ A, (ξs i).toMeasure (Metric.ball x ρ) = ξ.toMeasure {x} := by
    rw [Filter.eventually_all_finset]
    intro x hx
    filter_upwards [hlim.eventually (eventually_count_eq ξ subset_rfl Metric.ball_subset_closedBall
      Metric.isOpen_ball.measurableSet (hsph x hx))] with i hi
    rw [hi, hball_eq x hx]
  have hev_B : ∀ᶠ i in l, (ξs i).toMeasure B = ξ.toMeasure B :=
    hlim.eventually (eventually_count_eq ξ Metric.ball_subset_closedBall subset_rfl hBm hS)
  have hξB : ξ.toMeasure B = k := by
    have := congrArg (fun μ : Measure ℂ => μ Set.univ) ha
    simp only [Measure.restrict_apply_univ] at this
    rw [this, conf_apply_eq_card a MeasurableSet.univ]
    simp
  filter_upwards [hev_balls, hev_B] with i hib hiB
  obtain ⟨N, a', ha', ha'B⟩ := exists_tuple_restrict (ξs i) hBm hBb
  have hN : k = N := by
    have := congrArg (fun μ : Measure ℂ => μ Set.univ) ha'
    simp only [Measure.restrict_apply_univ] at this
    rw [conf_apply_eq_card a' MeasurableSet.univ] at this
    have h2 : ((N : ℕ) : ENNReal) = k := by rw [← hξB, ← hiB, this]; simp
    exact_mod_cast h2.symm
  subst hN
  -- counts of the new tuple in the balls
  have hcnt : ∀ x ∈ A, (Finset.univ.filter fun i' => a' i' ∈ Metric.ball x ρ).card =
      (Finset.univ.filter fun j => a j = x).card := fun x hx => by
    have h1 := congrArg (fun μ : Measure ℂ => μ (Metric.ball x ρ)) ha'
    simp only [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      Set.inter_eq_left.2 (hballB x hx)] at h1
    rw [conf_apply_eq_card a' Metric.isOpen_ball.measurableSet, hib x hx,
      measure_singleton_eq_card ξ hBm ha (Metric.ball_subset_closedBall
        (hA x hx))] at h1
    exact_mod_cast h1.symm
  -- every new atom lies in one of the balls
  have hcover : ∀ i', ∃ x ∈ A, a' i' ∈ Metric.ball x ρ := by
    have hsum : ∑ x ∈ A, (Finset.univ.filter fun i' => a' i' ∈ Metric.ball x ρ).card = k := by
      rw [Finset.sum_congr rfl hcnt]
      have := Finset.card_eq_sum_card_image a (Finset.univ : Finset (Fin k))
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact this.symm
    have hbu : (A.biUnion fun x => Finset.univ.filter fun i' => a' i' ∈ Metric.ball x ρ).card = k := by
      rw [Finset.card_biUnion]
      · exact hsum
      · intro x hx y hy hxy
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i' h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact Set.disjoint_left.1 (hdisj x hx y hy hxy) h1 h2
    have huniv : (A.biUnion fun x => Finset.univ.filter fun i' => a' i' ∈ Metric.ball x ρ) =
        Finset.univ := Finset.eq_univ_of_card _ (by rw [hbu, Fintype.card_fin])
    intro i'
    have := huniv ▸ Finset.mem_univ i'
    obtain ⟨x, hx, hi'⟩ := Finset.mem_biUnion.1 this
    exact ⟨x, hx, (Finset.mem_filter.1 hi').2⟩
  choose g hgA hgball using hcover
  have hfib : ∀ x ∈ A, ∀ i', g i' = x ↔ a' i' ∈ Metric.ball x ρ := fun x hx i' => by
    constructor
    · rintro rfl; exact hgball i'
    · intro hi'
      by_contra hne
      exact Set.disjoint_left.1 (hdisj (g i') (hgA i') x hx hne) (hgball i') hi'
  have hcard : ∀ y : ℂ, Fintype.card {j // a j = y} = Fintype.card {i' // g i' = y} := fun y => by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    by_cases hy : y ∈ A
    · rw [← hcnt y hy]
      congr 1; ext i'; simp [hfib y hy i']
    · have h1 : (Finset.univ.filter fun j => a j = y) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro rfl; exact hy (Finset.mem_image_of_mem a (Finset.mem_univ j))
      have h2 : (Finset.univ.filter fun i' => g i' = y) = ∅ := by
        ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro rfl; exact hy (hgA i')
      rw [h1, h2]
  set σ : Fin k ≃ Fin k := Equiv.ofFiberEquiv (fun y => Fintype.equivOfCardEq (hcard y))
  have hσ : ∀ j, g (σ j) = a j := Equiv.ofFiberEquiv_map _
  refine ⟨a' ∘ σ, ?_, fun j => ha'B (σ j), fun j => ?_⟩
  · rw [ha']
    simp only [Ginibre.Finite.conf, Function.comp_apply]
    exact (Equiv.sum_comp σ fun i' => Measure.dirac (a' i')).symm
  · have h1 := hgball (σ j)
    rw [hσ j, Metric.mem_ball] at h1
    have h2 := (hρx (a j) (Finset.mem_image_of_mem a (Finset.mem_univ j))).2.2
    simp only [Function.comp_apply]
    linarith

/-! ## Corollaries -/

/-- Vague convergence is convergence of every test integral. -/
lemma tendsto_conf_iff {ι : Type*} {l : Filter ι} {g : ι → Conf} {ξ : Conf} :
    Tendsto g l (𝓝 ξ) ↔ ∀ f : C_c(ℂ, ℝ), Tendsto (fun i => (g i).stat f) l (𝓝 (ξ.stat f)) := by
  rw [(show IsInducing statAll from ⟨rfl⟩).tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

/-- **Matched statistics converge** (generic; reusable for the separation statistic `H` and for
occupancy).  If the tuples `b` satisfying `P i` match `a` eventually within every `ε`, then for any
statistic `F` continuous at `a` and every `δ > 0`, eventually some `b` with `P i b` has
`|F b − F a| < δ`. -/
theorem eventually_exists_close_value {ι : Type*} {l : Filter ι} {k : ℕ} {a : Fin k → ℂ}
    {P : ι → (Fin k → ℂ) → Prop}
    (hmatch : ∀ ε > 0, ∀ᶠ i in l, ∃ b : Fin k → ℂ, P i b ∧ ∀ j, dist (b j) (a j) < ε)
    (F : (Fin k → ℂ) → ℝ) (hF : ContinuousAt F a) :
    ∀ δ > 0, ∀ᶠ i in l, ∃ b : Fin k → ℂ, P i b ∧ |F b - F a| < δ := by
  intro δ hδ
  obtain ⟨ε, hε, hεF⟩ := Metric.continuousAt_iff.1 hF δ hδ
  filter_upwards [hmatch ε hε] with i ⟨b, hPb, hb⟩
  refine ⟨b, hPb, ?_⟩
  have := hεF ((dist_pi_lt_iff hε).2 hb)
  rwa [Real.dist_eq] at this

lemma integrable_dirac_of_continuous {φ : ℂ → ℝ} (hφ : Continuous φ) (x : ℂ) :
    Integrable φ (Measure.dirac x) := by
  refine ⟨hφ.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_dirac]
  exact enorm_lt_top

lemma integral_conf {N : ℕ} (b : Fin N → ℂ) {φ : ℂ → ℝ} (hφ : Continuous φ) :
    ∫ x, φ x ∂(Ginibre.Finite.conf b) = ∑ j, φ (b j) := by
  simp only [Ginibre.Finite.conf]
  rw [integral_finsetSum_measure (f := φ) fun j _ => integrable_dirac_of_continuous hφ (b j)]
  simp [integral_dirac]

/-- **Window integrals converge.**  For continuous `φ` (no compact support needed), the integral of
`φ` over the window `B̄(c,r)` converges when `ξ` does not charge the boundary. -/
theorem tendsto_window_integral {ι : Type*} {l : Filter ι} {ξs : ι → Conf} {ξ : Conf}
    (hlim : Tendsto ξs l (𝓝 ξ)) (c : ℂ) {r : ℝ} (hr : r ≠ 0)
    (hS : ξ.toMeasure (frontier (Metric.closedBall c r)) = 0) {φ : ℂ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun i => ∫ x in Metric.closedBall c r, φ x ∂(ξs i).toMeasure) l
      (𝓝 (∫ x in Metric.closedBall c r, φ x ∂ξ.toMeasure)) := by
  obtain ⟨k, a, ha, -, hmatch⟩ := window_matching hlim c hr hS
  have hF : Continuous fun b : Fin k → ℂ => ∑ j, φ (b j) :=
    continuous_finsetSum _ fun j _ => hφ.comp (continuous_apply j)
  have hclose := eventually_exists_close_value
    (P := fun i b => (ξs i).toMeasure.restrict (Metric.closedBall c r) = Ginibre.Finite.conf b)
    (fun ε hε => (hmatch ε hε).mono fun i hi => by
      obtain ⟨b, hb, -, hd⟩ := hi
      exact ⟨b, hb, hd⟩)
    (fun b => ∑ j, φ (b j)) hF.continuousAt
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [hclose δ hδ] with i ⟨b, hb, hbd⟩
  rw [hb, ha, integral_conf b hφ, integral_conf a hφ, Real.dist_eq]
  exact hbd

/-- The erased remainder `η = ξ − Σ_j δ_{p_j}` (given as `ξ = η + Σ_j δ_{p_j}`) is a configuration. -/
def eraseConf (ξ : Conf) (η : Measure ℂ) {m : ℕ} (p : Fin m → ℂ)
    (h : ξ.toMeasure = η + Ginibre.Finite.conf p) : Conf :=
  ⟨η, fun s hs hb => by
    classical
    obtain ⟨n, hn⟩ := ξ.count_nat s hs hb
    have h1 : η s + ((Finset.univ.filter fun j => p j ∈ s).card : ENNReal) = n := by
      rw [← hn, h, Measure.add_apply, conf_apply_eq_card p hs]
    have hle : (Finset.univ.filter fun j => p j ∈ s).card ≤ n := by
      have : ((Finset.univ.filter fun j => p j ∈ s).card : ENNReal) ≤ n := h1 ▸ le_add_self
      exact_mod_cast this
    refine ⟨n - (Finset.univ.filter fun j => p j ∈ s).card, ?_⟩
    rw [ENNReal.natCast_sub]
    exact ENNReal.eq_sub_of_add_eq (ENNReal.natCast_ne_top _) h1⟩

@[simp] lemma eraseConf_toMeasure (ξ : Conf) (η : Measure ℂ) {m : ℕ} (p : Fin m → ℂ)
    (h : ξ.toMeasure = η + Ginibre.Finite.conf p) : (eraseConf ξ η p h).toMeasure = η := rfl

/-- **Erased statistics**: `∫ f d(ξ − Σ δ_{p_j}) = ∫ f dξ − Σ_j f(p_j)`. -/
theorem stat_erase (ξ : Conf) (η : Measure ℂ) {m : ℕ} (p : Fin m → ℂ)
    (h : ξ.toMeasure = η + Ginibre.Finite.conf p) (f : C_c(ℂ, ℝ)) :
    (eraseConf ξ η p h).stat f = ξ.stat f - ∑ j, f (p j) := by
  have hint : Integrable f η := (eraseConf ξ η p h).integrable f
  have hint' : Integrable f (Ginibre.Finite.conf p) := (ofTuple p).integrable f
  have hξ : ξ.stat f = (eraseConf ξ η p h).stat f + ∑ j, f (p j) := by
    simp only [Conf.stat, eraseConf_toMeasure]
    rw [h, integral_add_measure hint hint', integral_conf p (φ := fun z => f z) f.continuous]
  linarith

/-- **Erased-remainder convergence**: if `ξ_i → ξ` and the erased tuples converge, the erased
remainders converge. -/
theorem tendsto_erase {ι : Type*} {l : Filter ι} {ξs : ι → Conf} {ξ : Conf}
    (hlim : Tendsto ξs l (𝓝 ξ)) {m : ℕ} {ps : ι → Fin m → ℂ} {p : Fin m → ℂ}
    (hp : Tendsto ps l (𝓝 p)) {ηs : ι → Measure ℂ} {η : Measure ℂ}
    (hs : ∀ i, (ξs i).toMeasure = ηs i + Ginibre.Finite.conf (ps i))
    (h : ξ.toMeasure = η + Ginibre.Finite.conf p) :
    Tendsto (fun i => eraseConf (ξs i) (ηs i) (ps i) (hs i)) l (𝓝 (eraseConf ξ η p h)) := by
  rw [tendsto_conf_iff]
  intro f
  simp only [stat_erase]
  refine ((tendsto_conf_iff.1 hlim) f).sub (tendsto_finsetSum _ fun j _ => ?_)
  exact (f.continuous.tendsto (p j)).comp ((continuous_apply j).tendsto p |>.comp hp)

end

end Ginibre.ConfSpace
