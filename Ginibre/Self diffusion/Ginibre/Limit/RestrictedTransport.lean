import Ginibre.Limit.HStat
import Ginibre.Finite.TransportAll





















namespace GinibreLimit.RTrans

open MeasureTheory Filter Set Topology
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Rotation Ginibre.Finite
open GinibreLimit.BoundedMark GinibreLimit.JointWeight GinibreLimit.HStat
open scoped ENNReal

noncomputable section

/-! ## 1. Occurrences of a labelled tuple -/

/-- The fibre of `x` over `z` is enumerated by the occurrences of `z` in `ofTuple x`. -/
def fiberEquiv {N : ℕ} (x : Fin N → ℂ) (z : ℂ) :
    {j : Fin N // x j = z} ≃ {u : Occ (ofTuple x) // u.1 = z} := by
  classical
  have h := mult_cast (ofTuple x) z
  rw [ofTuple_toMeasure, conf_apply_eq_card x (measurableSet_singleton z)] at h
  have hc : Fintype.card {j : Fin N // x j = z} = Fintype.card (Fin (mult (ofTuple x) z)) := by
    rw [Fintype.card_subtype, Fintype.card_fin]
    exact_mod_cast (show (mult (ofTuple x) z : ℝ≥0∞) =
      ((Finset.univ.filter fun j => x j = z).card : ℝ≥0∞) from by
        simpa only [mem_singleton_iff] using h).symm
  refine (Fintype.equivOfCardEq hc).trans ?_
  exact
    { toFun := fun j => ⟨⟨z, j⟩, rfl⟩
      invFun := fun u => u.2 ▸ u.1.2
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨w, j⟩, hw⟩; change w = z at hw; subst w; rfl }

/-- Labels of a tuple are in bijection with the occurrences of its configuration. -/
def occEquiv {N : ℕ} (x : Fin N → ℂ) : Fin N ≃ Occ (ofTuple x) :=
  Equiv.ofFiberEquiv (f := x) (g := fun u : Occ (ofTuple x) => u.1) (fiberEquiv x)

@[simp] lemma occEquiv_fst {N : ℕ} (x : Fin N → ℂ) (j : Fin N) : (occEquiv x j).1 = x j :=
  Equiv.ofFiberEquiv_map (fiberEquiv x) j

/-- The remainder after the labels in `range ι`. -/
lemma conf_eq_restConf_add {N k : ℕ} (x : Fin N → ℂ) (ι : Fin k ↪ Fin N) :
    conf x = restConf x ι + conf (x ∘ ι) := by
  classical
  unfold conf restConf
  have h1 : ∑ i : Fin k, Measure.dirac ((x ∘ ι) i) =
      ∑ j : Fin N, if j ∈ Finset.univ.map ι then Measure.dirac (x j) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_map]
    rfl
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- Embeddings of labels, transported to occurrences. -/
def embOcc {N k : ℕ} (x : Fin N → ℂ) (ι : Fin k ↪ Fin N) : Fin k ↪ Occ (ofTuple x) :=
  ι.trans (occEquiv x).toEmbedding

lemma tuple_embOcc {N k : ℕ} (x : Fin N → ℂ) (ι : Fin k ↪ Fin N) :
    tuple (ofTuple x) (embOcc x ι) = x ∘ ι := by
  funext j; simp [tuple, embOcc]

lemma erase_embOcc {N k : ℕ} (x : Fin N → ℂ) (ι : Fin k ↪ Fin N) :
    (erase (ofTuple x) (embOcc x ι)).toMeasure = restConf x ι := by
  have h1 := erase_add_conf (ofTuple x) (embOcc x ι)
  rw [tuple_embOcc, ofTuple_toMeasure, conf_eq_restConf_add x ι] at h1
  refine Measure.ext fun s hs => ?_
  have hfin : conf (x ∘ ι) s ≠ ⊤ := by
    rw [conf_apply_eq_card _ hs]; exact ENNReal.natCast_ne_top _
  have h2 := congrArg (fun μ : Measure ℂ => μ s) h1
  simp only [Measure.add_apply] at h2
  exact ((ENNReal.add_left_inj hfin).1 h2).symm

/-- **Occurrence sums over `ofTuple x` are ordered label sums.** -/
theorem occSum_ofTuple_eq {N k : ℕ} (x : Fin N → ℂ) (F : (Fin k → ℂ) × Measure ℂ → ℝ≥0∞) :
    (∑' ι : Fin k ↪ Occ (ofTuple x),
        F (tuple (ofTuple x) ι, (erase (ofTuple x) ι).toMeasure)) = orderedSum F x := by
  classical
  let e := Equiv.embeddingCongr (Equiv.refl (Fin k)) (occEquiv x)
  rw [← e.tsum_eq, tsum_fintype]
  unfold orderedSum
  refine Finset.sum_congr rfl fun ι _ => ?_
  have he : e ι = embOcc x ι := rfl
  rw [he, tuple_embOcc, erase_embOcc]

/-! ## 2. Sets of marked configurations are pulled back from measures -/

/-- Forget the `Conf` structure of the remainder. -/
def toM (y : MarkedThree) : (Fin 3 → ℂ) × Measure ℂ := (y.1, y.2.toMeasure)

lemma measurable_toM : Measurable toM :=
  measurable_fst.prodMk (measurable_toMeasure.comp measurable_snd)

lemma le_comap_toM :
    (inferInstance : MeasurableSpace MarkedThree) ≤
      MeasurableSpace.comap toM inferInstance := by
  change MeasurableSpace.comap Prod.fst inferInstance ⊔
      MeasurableSpace.comap Prod.snd (MeasurableSpace.comap Conf.toMeasure inferInstance) ≤ _
  refine sup_le ?_ ?_
  · have e : (Prod.fst : MarkedThree → Fin 3 → ℂ) = Prod.fst ∘ toM := rfl
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_sup_left
  · rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap (Prod.snd ∘ toM) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_sup_right

lemma exists_preimage_toM {S : Set MarkedThree} (hS : MeasurableSet S) :
    ∃ S' : Set ((Fin 3 → ℂ) × Measure ℂ), MeasurableSet S' ∧ toM ⁻¹' S' = S :=
  le_comap_toM S hS

/-! ## 3. The finite third Campbell measure on configurations -/

/-- `(p, ζ) ↦ (p, Σ_k δ_{ζ_k})` as a marked configuration. -/
def hmap (n : ℕ) (q : P3 n) : MarkedThree := (q.1, ofTuple q.2)

lemma measurable_hmap (n : ℕ) : Measurable (hmap n) :=
  measurable_fst.prodMk ((measurable_ofTuple n).comp measurable_snd)

lemma Gamma_gin_apply (N : ℕ) {S : Set MarkedThree} {S' : Set ((Fin 3 → ℂ) × Measure ℂ)}
    (hS' : MeasurableSet S') (hSS : toM ⁻¹' S' = S) :
    Gamma (gin N : Measure Conf) 3 S = ∫⁻ x, orderedSum (S'.indicator 1) x ∂finLaw N := by
  have hS : MeasurableSet S := hSS ▸ measurable_toM hS'
  have hF : Measurable (S.indicator (1 : MarkedThree → ℝ≥0∞)) := measurable_one.indicator hS
  rw [← lintegral_indicator_one hS, lintegral_Gamma _ 3 _ hF, gin_toMeasure,
    lintegral_map (measurable_occSum 3 hF) (measurable_ofTuple N)]
  refine lintegral_congr fun x => ?_
  rw [← occSum_ofTuple_eq]
  congr 1
  funext ι
  rw [← hSS]
  rfl

/-- For `N < 3` the third Campbell measure vanishes. -/
theorem Gamma_gin_of_lt {N : ℕ} (hN : N < 3) : Gamma (gin N : Measure Conf) 3 = 0 := by
  ext S hS
  obtain ⟨S', hS', hSS⟩ := exists_preimage_toM hS
  rw [Gamma_gin_apply N hS' hSS]
  simp [orderedSum_eq_zero_of_lt hN]

/-- **Bridge**: for `N = 3 + n` the ordered third Campbell measure of the finite Ginibre law on
configurations is the image of the labelled `campbell3 n`. -/
theorem Gamma_gin_eq_map (n : ℕ) :
    Gamma (gin (3 + n) : Measure Conf) 3 = Measure.map (hmap n) (campbell3 n) := by
  ext S hS
  obtain ⟨S', hS', hSS⟩ := exists_preimage_toM hS
  rw [Gamma_gin_apply (3 + n) hS' hSS, ← lintegral_campbell3 n (measurable_one.indicator hS'),
    lintegral_indicator_one hS', Measure.map_apply (measurable_toConf n) hS',
    Measure.map_apply (measurable_hmap n) hS, ← hSS]
  rfl



lemma conf_append {k n : ℕ} (p : Fin k → ℂ) (ζ : Fin n → ℂ) :
    conf (Fin.append p ζ) = conf p + conf ζ := by
  unfold conf
  rw [Fin.sum_univ_add]
  simp

lemma Q_hmap (n : ℕ) (q : P3 n) : Q (hmap n q) = ofTuple (Fin.append q.1 q.2) := by
  apply Conf.toMeasure_injective
  rw [Q_toMeasure, ofTuple_toMeasure, conf_append, add_comm]
  rfl

lemma WInf_ofTuple {N : ℕ} (L : ℝ) (a : ℂ) (x : Fin N → ℂ) :
    WInf L a (ofTuple x) = ∑ j, ENNReal.ofReal (wa L a (x j)) := by
  rw [WInf, ofTuple_toMeasure, conf, lintegral_finsetSum_measure]
  simp [lintegral_dirac]





theorem hmap_mem_goodP0A {n : ℕ} {L M δ : ℝ} (hL : 0 < L) (hM : 0 ≤ M) {a : ℂ} {q : P3 n}
    (h2 : ∀ j, (hmap n q).1 j ∈ Metric.ball a (2 * L)) (hs : hmap n q ∈ srcSet L a M δ) :
    q ∈ goodP0A n L δ M a := by
  classical
  obtain ⟨hocc, hW, hH⟩ := hs
  set x := Fin.append q.1 q.2 with hx
  have hQ : Q (hmap n q) = ofTuple x := Q_hmap n q
  rw [hQ] at hocc hW hH
  refine ⟨⟨⟨fun j => ?_, ?_⟩, ?_⟩, ?_⟩
  · have := h2 j
    simpa [hmap, Metric.mem_ball, dist_eq_norm] using this
  · change ∑ j, wa L a (x j) ≤ M
    rw [WInf_ofTuple, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => (wa_pos L hL a _).le),
      ENNReal.ofReal_le_ofReal_iff hM] at hW
    exact hW
  · intro c hc
    have h := (occ3_iff.1 hocc) c hc
    rw [ofTuple_toMeasure, conf_apply_eq_card x measurableSet_ball] at h
    have h' : 0 < (Finset.univ.filter fun j => x j ∈ Metric.ball c (L / 5)).card := by
      exact_mod_cast h
    obtain ⟨j, hj⟩ := Finset.card_pos.1 h'
    refine ⟨j, ?_⟩
    have := (Finset.mem_filter.1 hj).2
    simpa [Metric.mem_ball, dist_eq_norm] using this
  · intro ι hι t ht
    have hT := tuple_embOcc x ι
    have hmem : ∀ d ∈ sepVals L a (ofTuple x), δ < d := fun d hd =>
      hH.trans_le (H_le_of_mem hd)
    have hball : ∀ j, tuple (ofTuple x) (embOcc x ι) j ∈ Metric.ball a (2 * L) := fun j => by
      rw [hT]
      simpa [Metric.mem_ball, dist_eq_norm] using hι j
    refine ⟨fun j j' hjj' => hmem _ ⟨embOcc x ι, hball, t, ht, Or.inl ⟨j, j', hjj', by rw [hT]⟩⟩,
      fun m hm hm12 j => hmem _ ⟨embOcc x ι, hball, t, ht, Or.inr ⟨occEquiv x m, ?_, ?_, j, ?_⟩⟩⟩
    · rintro ⟨i, hi⟩
      exact hm ⟨i, (occEquiv x).injective hi⟩
    · simpa [Metric.mem_ball, dist_eq_norm] using hm12
    · rw [hT, occEquiv_fst]

/-- **The retained set lies in the target event.** -/
theorem hmap_mem_tgt {n : ℕ} {L M : ℝ} {a : ℂ} {q : P3 n} (hq : q ∈ retSet n L M a) :
    (∀ j, (hmap n q).1 j ∈ Metric.ball a (4 * L)) ∧ hmap n q ∈ tgtSet L a (K0 M + 3) := by
  classical
  obtain ⟨hp, hc⟩ := hq
  refine ⟨fun j => by simpa [hmap, Metric.mem_ball, dist_eq_norm] using hp j, ?_⟩
  change (Q (hmap n q)).toMeasure (Metric.ball a (4 * L)) ≤ ((K0 M + 3 : ℕ) : ℝ≥0∞)
  rw [Q_hmap, ofTuple_toMeasure, conf_apply_eq_card _ measurableSet_ball]
  have e : (Finset.univ.filter fun j => Fin.append q.1 q.2 j ∈ Metric.ball a (4 * L)) =
      Finset.univ.filter fun j => ‖Fin.append q.1 q.2 j - a‖ < 4 * L := by
    ext j; simp [Metric.mem_ball, dist_eq_norm]
  rw [e]
  exact_mod_cast hc

/-! ## 5. The finite-`N` inequality on configurations -/

/-- The rotation of the marks, `φ_s(p, ζ) = (O_s p, ζ)`. -/
def phi (s : ℝ) (y : MarkedThree) : MarkedThree := (rot s y.1, y.2)

theorem continuous_phi (s : ℝ) : Continuous (phi s) :=
  ((continuous_pi fun j => GinibreLimit.HStat.continuous_rot_apply s j).comp continuous_fst).prodMk
    continuous_snd

theorem measurable_phi (s : ℝ) : Measurable (phi s) := (continuous_phi s).measurable

lemma law_some (N : ℕ) : law (some N) = gin N := rfl

/-- **Finite-`N` restricted transport on configurations** (B11 pushed to `Conf`), every `N`. -/
theorem restricted_transport_finite (N : ℕ) {L M δ : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M) (hδ : 0 < δ)
    (a : ℂ) (s : ℝ) :
    Measure.map (phi s) (sigma (some N) L a M δ : Measure MarkedThree) ≤
      ENNReal.ofReal (R0 L δ M) • (tau (some N) L a (K0 M + 3) : Measure MarkedThree) := by
  have hL0 : (0 : ℝ) < L := by linarith
  rcases lt_or_ge N 3 with hN | hN
  · have h0 : (sigma (some N) L a M δ : Measure MarkedThree) = 0 := by
      rw [sigma_coe, beta_coe, law_some, Gamma_gin_of_lt hN]
      simp
    rw [h0, Measure.map_zero]
    exact Measure.zero_le _
  obtain ⟨n, rfl⟩ : ∃ n, N = 3 + n := ⟨N - 3, by omega⟩
  rw [Measure.le_iff]
  intro A hA
  have hpA := measurable_phi s hA
  have hhA := measurable_hmap n hA
  have hsrc := measurableSet_srcSet hL a M δ
  have hmk2 : MeasurableSet {y : MarkedThree | ∀ j, y.1 j ∈ Metric.ball a (2 * L)} :=
    measurableSet_marksIn 3 measurableSet_ball
  have hmk4 : MeasurableSet {y : MarkedThree | ∀ j, y.1 j ∈ Metric.ball a (4 * L)} :=
    measurableSet_marksIn 3 measurableSet_ball
  have hfin := Measure.le_iff'.1 (transport_le_P0A_all n hL0 hδ a s (M := M)) (hmap n ⁻¹' A)
  rw [Measure.map_apply (measurable_Phi n s) hhA,
    Measure.restrict_apply (measurable_Phi n s hhA), Measure.smul_apply,
    Measure.restrict_apply hhA, smul_eq_mul] at hfin
  rw [Measure.map_apply (measurable_phi s) hA, Measure.smul_apply, smul_eq_mul, sigma_coe,
    tau_coe, Measure.restrict_apply hpA, Measure.restrict_apply hA, beta_coe, beta_coe,
    Measure.restrict_apply (hpA.inter hsrc),
    Measure.restrict_apply (hA.inter (measurableSet_tgtSet L a _)), law_some,
    Gamma_gin_eq_map, Measure.map_apply (measurable_hmap n) ((hpA.inter hsrc).inter hmk2),
    Measure.map_apply (measurable_hmap n) ((hA.inter (measurableSet_tgtSet L a _)).inter hmk4)]
  calc campbell3 n (hmap n ⁻¹' ((phi s ⁻¹' A ∩ srcSet L a M δ) ∩
        {y : MarkedThree | ∀ j, y.1 j ∈ Metric.ball a (2 * L)}))
      ≤ campbell3 n (Phi n s ⁻¹' (hmap n ⁻¹' A) ∩ goodP0A n L δ M a) :=
        measure_mono fun q hq => ⟨hq.1.1, hmap_mem_goodP0A hL0 hM hq.2 hq.1.2⟩
    _ ≤ ENNReal.ofReal (R0 L δ M) * campbell3 n (hmap n ⁻¹' A ∩ retSet n L M a) := hfin
    _ ≤ _ := by
        gcongr
        intro q hq
        obtain ⟨h4, ht⟩ := hmap_mem_tgt hq.2
        exact ⟨⟨hq.1, ht⟩, h4⟩

/-! ## 6. The infinite-volume inequality at continuity levels -/

/-- **Restricted transport at continuity levels** (weak limit of the finite inequality). -/
theorem restricted_transport_of_goodLevels {L M δ : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hδ1 : δ < 1) {a : ℂ} (h : GoodLevels L a M δ) (s : ℝ) :
    Measure.map (phi s) (sigma none L a M δ : Measure MarkedThree) ≤
      ENNReal.ofReal (R0 L δ M) • (tau none L a (K0 M + 3) : Measure MarkedThree) :=
  map_le_smul_of_tendsto (continuous_phi s) ENNReal.ofReal_ne_top
    (source_tendsto hL a hM hδ hδ1 h) (target_tendsto hL a _)
    (fun N => restricted_transport_finite N hL hM hδ a s)

/-! ## 7. Removal of the continuity thresholds at fixed floor -/

/-- The source event is monotone: larger weight cap, smaller separation threshold. -/
theorem srcSet_mono {L : ℝ} {a : ℂ} {M M' δ δ' : ℝ} (hMM : M ≤ M') (hδδ : δ' ≤ δ) :
    srcSet L a M δ ⊆ srcSet L a M' δ' := fun _ ⟨h1, h2, h3⟩ =>
  ⟨h1, h2.trans (ENNReal.ofReal_le_ofReal hMM), hδδ.trans_lt h3⟩

theorem sigma_mono (κ : Option ℕ) {L : ℝ} {a : ℂ} {M M' δ δ' : ℝ} (hMM : M ≤ M')
    (hδδ : δ' ≤ δ) :
    (sigma κ L a M δ : Measure MarkedThree) ≤ (sigma κ L a M' δ' : Measure MarkedThree) := by
  rw [sigma_coe, sigma_coe]
  exact Measure.restrict_mono_set _ (srcSet_mono hMM hδδ)

/-- The floor `K₀` is constant on `[M, (K₀ M + 1)/13³)`. -/
theorem K0_eq_of_lt {M M' : ℝ} (hM : 0 ≤ M) (hMM : M ≤ M')
    (hM' : M' < ((K0 M : ℝ) + 1) / 13 ^ 3) : K0 M' = K0 M := by
  have h13 : (0 : ℝ) < 13 ^ 3 := by norm_num
  unfold K0 at hM' ⊢
  rw [Nat.floor_eq_iff (mul_nonneg h13.le (hM.trans hMM))]
  refine ⟨(Nat.floor_le (mul_nonneg h13.le hM)).trans (by gcongr), ?_⟩
  rwa [lt_div_iff₀ h13, mul_comm] at hM'

theorem lt_K0_succ (M : ℝ) : M < ((K0 M : ℝ) + 1) / 13 ^ 3 := by
  have h13 : (0 : ℝ) < 13 ^ 3 := by norm_num
  rw [lt_div_iff₀ h13, mul_comm]
  exact Nat.lt_floor_add_one _

/-- **Infinite-volume restricted transport (B12, spec §3 `restricted_transport`).**
For `1 ≤ L`, `0 ≤ M`, `0 < δ < 1`, every centre `a` and every real `s`:
`(φ_s)_# σ(none, L, a, M, δ) ≤ R₀(L, δ, M) · τ(none, L, a, K₀(M) + 3)` as Borel measures.
No continuity-level hypothesis: levels `M_ℓ ↓ M` at the same floor and `δ_ℓ ↑ δ` are chosen
outside the countable atoms, and the constants converge. -/
theorem restricted_transport {L M δ : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M) (hδ : 0 < δ) (hδ1 : δ < 1)
    (a : ℂ) (s : ℝ) :
    Measure.map (phi s) (sigma none L a M δ : Measure MarkedThree) ≤
      ENNReal.ofReal (R0 L δ M) • (tau none L a (K0 M + 3) : Measure MarkedThree) := by
  set ε : ℕ → ℝ := fun ℓ => 1 / ((ℓ : ℝ) + 1) with hε
  have hεpos : ∀ ℓ, 0 < ε ℓ := fun ℓ => Nat.one_div_pos_of_nat
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hup : ∀ ℓ, M < min (M + ε ℓ) (((K0 M : ℝ) + 1) / 13 ^ 3) := fun ℓ =>
    lt_min (by linarith [hεpos ℓ]) (lt_K0_succ M)
  have hlow : ∀ ℓ, max (δ - ε ℓ) (δ / 2) < δ := fun ℓ =>
    max_lt (by linarith [hεpos ℓ]) (by linarith)
  have hex := fun ℓ => exists_goodLevels hL (fun _ : Unit => a) (hup ℓ) (hlow ℓ)
  choose Ms hMs δs hδs hgood using hex
  have hK : ∀ ℓ, K0 (Ms ℓ) = K0 M := fun ℓ =>
    K0_eq_of_lt hM (hMs ℓ).1.le ((hMs ℓ).2.trans_le (min_le_right _ _))
  have hMlim : Tendsto Ms atTop (𝓝 M) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := M)).add hεlim) (fun ℓ => (hMs ℓ).1.le)
      (fun ℓ => ((hMs ℓ).2.trans_le (min_le_left _ _)).le)
  have hδlim : Tendsto δs atTop (𝓝 δ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := δ)).sub hεlim) tendsto_const_nhds
      (fun ℓ => ((le_max_left _ _).trans_lt (hδs ℓ).1).le) (fun ℓ => (hδs ℓ).2.le)
  have hδspos : ∀ ℓ, 0 < δs ℓ := fun ℓ =>
    lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (hδs ℓ).1.le)
  have hR : Tendsto (fun ℓ => R0 L (δs ℓ) (Ms ℓ)) atTop (𝓝 (R0 L δ M)) := by
    have h1 : Tendsto (fun ℓ => 4 * L / δs ℓ) atTop (𝓝 (4 * L / δ)) :=
      tendsto_const_nhds.div hδlim hδ.ne'
    have h2 : Tendsto (fun ℓ => 14 * L / δs ℓ) atTop (𝓝 (14 * L / δ)) :=
      tendsto_const_nhds.div hδlim hδ.ne'
    have h3 : Tendsto (fun ℓ => Real.exp (768 * Ms ℓ)) atTop (𝓝 (Real.exp (768 * M))) :=
      (Real.continuous_exp.tendsto _).comp (hMlim.const_mul 768)
    have h := ((h1.pow 6).mul (h2.pow (6 * K0 M))).mul h3
    refine h.congr fun ℓ => ?_
    simp only [R0, hK ℓ]
  refine map_le_smul_of_relax (σ := fun ℓ => (sigma none L a (Ms ℓ) (δs ℓ) : Measure MarkedThree))
    (measurable_phi s) (ENNReal.tendsto_ofReal hR)
    (fun ℓ => sigma_mono none (hMs ℓ).1.le (hδs ℓ).2.le) (fun ℓ => ?_)
  have h := restricted_transport_of_goodLevels hL (hM.trans (hMs ℓ).1.le) (hδspos ℓ)
    ((hδs ℓ).2.trans hδ1) (hgood ℓ ()) s
  rwa [hK ℓ] at h

/-- **Nonnegative-test corollary.** For every measurable `f ≥ 0` on marked configurations,
`∫ f ∘ φ_s dσ ≤ R₀ ∫ f dτ`. -/
theorem restricted_transport_lintegral {L M δ : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hδ1 : δ < 1) (a : ℂ) (s : ℝ) {f : MarkedThree → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f (phi s y) ∂(sigma none L a M δ : Measure MarkedThree) ≤
      ENNReal.ofReal (R0 L δ M) *
        ∫⁻ y, f y ∂(tau none L a (K0 M + 3) : Measure MarkedThree) := by
  rw [← lintegral_map hf (measurable_phi s)]
  refine (lintegral_mono' (restricted_transport hL hM hδ hδ1 a s) le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, smul_eq_mul]

end

end GinibreLimit.RTrans
