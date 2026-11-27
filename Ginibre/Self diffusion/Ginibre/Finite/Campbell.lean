import Ginibre.Finite.Law


























namespace Ginibre.Finite

open MeasureTheory Finset
open scoped ENNReal

noncomputable section

/-! ## 1. Ordered tuple sums -/

/-- The remainder counting measure: unit masses at the unmarked points. -/
def restConf {N k : ℕ} (x : Fin N → ℂ) (ι : Fin k ↪ Fin N) : Measure ℂ :=
  ∑ j : Fin N, if j ∈ (Finset.univ.map ι) then 0 else Measure.dirac (x j)

/-- The counting measure of a labelled tuple. -/
def conf {n : ℕ} (ζ : Fin n → ℂ) : Measure ℂ := ∑ j : Fin n, Measure.dirac (ζ j)

/-- The sum over ordered distinct `k`-tuples of labels. -/
def orderedSum {N k : ℕ} (F : (Fin k → ℂ) × Measure ℂ → ℝ≥0∞) (x : Fin N → ℂ) : ℝ≥0∞ :=
  ∑ ι : Fin k ↪ Fin N, F (x ∘ ι, restConf x ι)

lemma measurable_restConf {N k : ℕ} (ι : Fin k ↪ Fin N) :
    Measurable fun x : Fin N → ℂ => restConf x ι := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [restConf, Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.measurable_sum _ fun j _ => ?_
  split_ifs
  · exact measurable_const
  · simp only [Measure.dirac_apply' _ hs]
    exact (measurable_const.indicator hs).comp (measurable_pi_apply j)

lemma measurable_conf (n : ℕ) : Measurable fun ζ : Fin n → ℂ => conf ζ := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [conf, Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.measurable_sum _ fun j _ => ?_
  simp only [Measure.dirac_apply' _ hs]
  exact (measurable_const.indicator hs).comp (measurable_pi_apply j)

lemma measurable_comp_emb {N k : ℕ} (ι : Fin k ↪ Fin N) :
    Measurable fun x : Fin N → ℂ => x ∘ ι :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (ι i)

lemma measurable_term {N k : ℕ} {F : (Fin k → ℂ) × Measure ℂ → ℝ≥0∞} (hF : Measurable F)
    (ι : Fin k ↪ Fin N) : Measurable fun x : Fin N → ℂ => F (x ∘ ι, restConf x ι) :=
  hF.comp ((measurable_comp_emb ι).prodMk (measurable_restConf ι))

lemma measurable_orderedSum {N k : ℕ} {F : (Fin k → ℂ) × Measure ℂ → ℝ≥0∞}
    (hF : Measurable F) : Measurable (orderedSum (N := N) F) :=
  Finset.measurable_sum _ fun ι _ => measurable_term hF ι

/-! ## 2. Symmetry -/

/-- Any two `k`-embeddings differ by a permutation of the labels. -/
lemma exists_perm_comp {N k : ℕ} (ι₁ ι₂ : Fin k ↪ Fin N) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, σ (ι₁ i) = ι₂ i := by
  classical
  let e : {j // j ∈ Set.range ι₁} ≃ {j // j ∈ Set.range ι₂} :=
    (Equiv.ofInjective ι₁ ι₁.injective).symm.trans (Equiv.ofInjective ι₂ ι₂.injective)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (ι₁ i) ⟨i, rfl⟩]
  have h1 : (Equiv.ofInjective ι₁ ι₁.injective).symm ⟨ι₁ i, ⟨i, rfl⟩⟩ = i :=
    (Equiv.ofInjective ι₁ ι₁.injective).symm_apply_eq.2 rfl
  simp only [e, Equiv.trans_apply, h1, Equiv.ofInjective_apply]

lemma comp_permAct {N k : ℕ} {σ : Equiv.Perm (Fin N)} {ι₁ ι₂ : Fin k ↪ Fin N}
    (h : ∀ i, σ (ι₁ i) = ι₂ i) (x : Fin N → ℂ) : permAct σ x ∘ ι₁ = x ∘ ι₂ := by
  funext i; simp [permAct, h]

lemma restConf_permAct {N k : ℕ} {σ : Equiv.Perm (Fin N)} {ι₁ ι₂ : Fin k ↪ Fin N}
    (h : ∀ i, σ (ι₁ i) = ι₂ i) (x : Fin N → ℂ) : restConf (permAct σ x) ι₁ = restConf x ι₂ := by
  have hmem : ∀ j, j ∈ Finset.univ.map ι₁ ↔ σ j ∈ Finset.univ.map ι₂ := by
    intro j
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, (h i).symm⟩
    · rintro ⟨i, hi⟩
      refine ⟨i, σ.injective ?_⟩
      rw [h i, hi]
  unfold restConf
  rw [← Equiv.sum_comp σ (fun j => if j ∈ Finset.univ.map ι₂ then 0 else Measure.dirac (x j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [permAct]
  by_cases hj : j ∈ Finset.univ.map ι₁
  · simp [hj, (hmem j).1 hj]
  · have hj' : σ j ∉ Finset.univ.map ι₂ := fun h' => hj ((hmem j).2 h')
    simp only [hj, hj', ite_false]

lemma permAct_eq_piCongrLeft {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (permAct σ) = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℂ) σ.symm) := by
  funext x j
  rw [MeasurableEquiv.coe_piCongrLeft]
  have := Equiv.piCongrLeft_apply_apply (fun _ : Fin N => ℂ) σ.symm x (σ j)
  simpa [permAct] using this.symm

lemma measurableEmbedding_permAct {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurableEmbedding (permAct σ) := by
  rw [permAct_eq_piCongrLeft]; exact MeasurableEquiv.measurableEmbedding _

lemma finLaw_measurePreserving_permAct (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (permAct σ) (finLaw N) (finLaw N) :=
  ⟨(permAct_measurePreserving σ).measurable, finLaw_perm N σ⟩

/-- Each ordered tuple contributes the same expectation as the canonical one. -/
lemma lintegral_term_eq {N k : ℕ} (F : (Fin k → ℂ) × Measure ℂ → ℝ≥0∞)
    (ι₀ ι : Fin k ↪ Fin N) :
    ∫⁻ x, F (x ∘ ι, restConf x ι) ∂finLaw N = ∫⁻ x, F (x ∘ ι₀, restConf x ι₀) ∂finLaw N := by
  obtain ⟨σ, hσ⟩ := exists_perm_comp ι₀ ι
  have := (finLaw_measurePreserving_permAct N σ).lintegral_comp_emb
    (measurableEmbedding_permAct σ) (fun x => F (x ∘ ι₀, restConf x ι₀))
  simp only [comp_permAct hσ, restConf_permAct hσ] at this
  exact this

/-- **Symmetry (item 2).** `E Σ_ι F = (N)_k · E F(first k labels, rest)`. -/
theorem lintegral_orderedSum {N k : ℕ} (hk : k ≤ N) {F : (Fin k → ℂ) × Measure ℂ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, orderedSum F x ∂finLaw N =
      (N.descFactorial k : ℝ≥0∞) *
        ∫⁻ x, F (x ∘ Fin.castLEEmb hk, restConf x (Fin.castLEEmb hk)) ∂finLaw N := by
  unfold orderedSum
  rw [lintegral_finsetSum _ fun ι _ => measurable_term hF ι]
  simp_rw [lintegral_term_eq F (Fin.castLEEmb hk)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul]

/-- No ordered `k`-tuples when `k > N`. -/
theorem orderedSum_eq_zero_of_lt {N k : ℕ} (hk : N < k) (F : (Fin k → ℂ) × Measure ℂ → ℝ≥0∞)
    (x : Fin N → ℂ) : orderedSum F x = 0 := by
  have : IsEmpty (Fin k ↪ Fin N) := Function.Embedding.isEmpty_of_card_lt (by simpa using hk)
  simp [orderedSum]

/-! ## 3. Campbell identity with `N = k + n` -/

/-- `(p, ζ) ↦ p ⧺ ζ` as a measurable equivalence. -/
def appendEquiv (k n : ℕ) : ((Fin k → ℂ) × (Fin n → ℂ)) ≃ᵐ (Fin (k + n) → ℂ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin n => ℂ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + n) => ℂ) finSumFinEquiv)

lemma appendEquiv_apply (k n : ℕ) (q : (Fin k → ℂ) × (Fin n → ℂ)) :
    appendEquiv k n q = Fin.append q.1 q.2 := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin (k + n) => ℂ) finSumFinEquiv
      ((Equiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin n => ℂ)).symm q) (Sum.inl i)
    simp only [finSumFinEquiv_apply_left] at h
    simp only [appendEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
      Fin.append_left]
    exact h
  · have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin (k + n) => ℂ) finSumFinEquiv
      ((Equiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin n => ℂ)).symm q) (Sum.inr i)
    simp only [finSumFinEquiv_apply_right] at h
    simp only [appendEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
      Fin.append_right]
    exact h

lemma appendEquiv_measurePreserving (k n : ℕ) :
    MeasurePreserving (appendEquiv k n) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin n => ℂ)).trans
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (k + n) => ℂ) finSumFinEquiv)

lemma measurable_append (k n : ℕ) :
    Measurable fun q : (Fin k → ℂ) × (Fin n → ℂ) => Fin.append q.1 q.2 := by
  have e : (⇑(appendEquiv k n)) = fun q => Fin.append q.1 q.2 := funext (appendEquiv_apply k n)
  rw [← e]
  exact (appendEquiv k n).measurable

lemma append_comp_castLEEmb {k n : ℕ} (p : Fin k → ℂ) (ζ : Fin n → ℂ) :
    Fin.append p ζ ∘ Fin.castLEEmb (Nat.le_add_right k n) = p := by
  funext i
  simp

lemma restConf_append {k n : ℕ} (p : Fin k → ℂ) (ζ : Fin n → ℂ) :
    restConf (Fin.append p ζ) (Fin.castLEEmb (Nat.le_add_right k n)) = conf ζ := by
  unfold restConf conf
  rw [Fin.sum_univ_add]
  have h1 : ∀ i : Fin k, Fin.castAdd n i ∈ Finset.univ.map (Fin.castLEEmb (Nat.le_add_right k n)) :=
    fun i => Finset.mem_map.2 ⟨i, Finset.mem_univ _, Fin.ext rfl⟩
  have h2 : ∀ j : Fin n, Fin.natAdd k j ∉ Finset.univ.map (Fin.castLEEmb (Nat.le_add_right k n)) := by
    intro j hj
    obtain ⟨i, _, hi⟩ := Finset.mem_map.1 hj
    have := congrArg Fin.val hi
    simp at this
    omega
  simp only [h1, h2, ite_true, ite_false, Finset.sum_const_zero, zero_add, Fin.append_right]

/-- The Campbell density `(N)_k · Z_N⁻¹ · wt(p ⧺ ζ)` on `(Fin k → ℂ) × (Fin n → ℂ)`,
`N = k + n`: the labelled normalised density of `μ_N` times the number of ordered tuples. -/
def campbellDensity (k n : ℕ) (q : (Fin k → ℂ) × (Fin n → ℂ)) : ℝ≥0∞ :=
  ((k + n).descFactorial k : ℝ≥0∞) * ENNReal.ofReal (Zfin (k + n))⁻¹ *
    ENNReal.ofReal (wt (Fin.append q.1 q.2))

lemma measurable_campbellDensity (k n : ℕ) : Measurable (campbellDensity k n) :=
  measurable_const.mul ((continuous_wt (k + n)).measurable.comp (measurable_append k n)).ennreal_ofReal

/-- **Finite Campbell identity (product form).**  For every measurable `F ≥ 0`,
`E_{μ_N} Σ_{ι} F(x ∘ ι, rest) = ∫⁻ (p,ζ), F(p, Σ_j δ_{ζ j}) · (N)_k Z⁻¹ wt(p ⧺ ζ) d(p,ζ)`. -/
theorem campbell (k n : ℕ) {F : (Fin k → ℂ) × Measure ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, orderedSum F x ∂finLaw (k + n) =
      ∫⁻ q : (Fin k → ℂ) × (Fin n → ℂ), F (q.1, conf q.2) * campbellDensity k n q := by
  rw [lintegral_orderedSum (Nat.le_add_right k n) hF]
  set ι₀ := Fin.castLEEmb (Nat.le_add_right k n)
  have hG : Measurable fun x : Fin (k + n) → ℂ => F (x ∘ ι₀, restConf x ι₀) := measurable_term hF ι₀
  have hw : Measurable fun x : Fin (k + n) → ℂ => ENNReal.ofReal (wt x) :=
    (continuous_wt (k + n)).measurable.ennreal_ofReal
  unfold finLaw wtMeasure
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hw hG, smul_eq_mul]
  have hcv := (appendEquiv_measurePreserving k n).lintegral_comp_emb
    (appendEquiv k n).measurableEmbedding
    ((fun x : Fin (k + n) → ℂ => ENNReal.ofReal (wt x)) * fun x => F (x ∘ ι₀, restConf x ι₀))
  rw [← hcv]
  simp only [appendEquiv_apply, Pi.mul_apply, append_comp_castLEEmb, restConf_append, ι₀]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_congr fun q => ?_
  simp only [campbellDensity]
  ring

/-- **Finite Campbell identity (iterated form).** -/
theorem campbell_iterated (k n : ℕ) {F : (Fin k → ℂ) × Measure ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, orderedSum F x ∂finLaw (k + n) =
      ∫⁻ p, ∫⁻ ζ, F (p, conf ζ) * campbellDensity k n (p, ζ) := by
  rw [campbell k n hF, Measure.volume_eq_prod]
  exact lintegral_prod _ ((hF.comp (measurable_fst.prodMk ((measurable_conf n).comp
    measurable_snd))).mul (measurable_campbellDensity k n)).aemeasurable

/-- The unnormalised `k`-point correlation `ρ_{k,N}(p) = (N)_k ∫ (normalised density)(p ⧺ ζ) dζ`. -/
def rhoK (k n : ℕ) (p : Fin k → ℂ) : ℝ≥0∞ := ∫⁻ ζ, campbellDensity k n (p, ζ)

/-- The conditional expectation of `F(p, ·)` under the remainder law given marks at `p`. -/
def condRest (k n : ℕ) (F : (Fin k → ℂ) × Measure ℂ → ℝ≥0∞) (p : Fin k → ℂ) : ℝ≥0∞ :=
  (∫⁻ ζ, F (p, conf ζ) * campbellDensity k n (p, ζ)) / rhoK k n p

lemma measurable_rhoK (k n : ℕ) : Measurable (rhoK k n) :=
  (measurable_campbellDensity k n).lintegral_prod_right'

lemma orderedSum_one {N k : ℕ} (x : Fin N → ℂ) :
    orderedSum (N := N) (k := k) (fun _ => 1) x = (N.descFactorial k : ℝ≥0∞) := by
  simp [orderedSum, Fintype.card_embedding_eq]

/-- **Total mass.** `∫⁻ ρ_{k,N} = (N)_k`. -/
theorem lintegral_rhoK (k n : ℕ) : ∫⁻ p, rhoK k n p = ((k + n).descFactorial k : ℝ≥0∞) := by
  have := campbell_iterated k n (F := fun _ => 1) measurable_const
  simp only [one_mul, orderedSum_one, lintegral_const, measure_univ, mul_one] at this
  exact this.symm

lemma rhoK_lt_top_ae (k n : ℕ) : ∀ᵐ p, rhoK k n p < ⊤ :=
  ae_lt_top (measurable_rhoK k n) (by rw [lintegral_rhoK]; exact ENNReal.natCast_ne_top _)

/-- **Finite Campbell identity (disintegration form, item 3).**
`E Σ_ι F = ∫⁻ p, ρ_{k,N}(p) · E_rest[F | p] dp`. -/
theorem campbell_disintegration (k n : ℕ) {F : (Fin k → ℂ) × Measure ℂ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, orderedSum F x ∂finLaw (k + n) = ∫⁻ p, rhoK k n p * condRest k n F p := by
  rw [campbell_iterated k n hF]
  refine lintegral_congr_ae ((rhoK_lt_top_ae k n).mono fun p hp => ?_)
  dsimp only
  unfold condRest
  by_cases h0 : rhoK k n p = 0
  · have hd : (fun ζ => campbellDensity k n (p, ζ)) =ᵐ[volume] 0 :=
      (lintegral_eq_zero_iff ((measurable_campbellDensity k n).comp measurable_prodMk_left)).1 h0
    have hd' : (fun ζ => F (p, conf ζ) * campbellDensity k n (p, ζ)) =ᵐ[volume] 0 :=
      hd.mono fun ζ h => by
        simp only [Pi.zero_apply] at h ⊢
        rw [h, mul_zero]
    have hX : ∫⁻ ζ, F (p, conf ζ) * campbellDensity k n (p, ζ) = 0 := by
      rw [lintegral_congr_ae hd']; simp
    rw [hX, h0, zero_mul]
  · exact (ENNReal.mul_div_cancel h0 hp.ne).symm

/-! ## 4. The case `k = 3` and the rotation `O_s` -/

open Ginibre.Rotation in



theorem campbell_three_rot (n : ℕ) (s : ℝ) {F : (Fin 3 → ℂ) × Measure ℂ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ q : (Fin 3 → ℂ) × (Fin n → ℂ), F (rot s q.1, conf q.2) * campbellDensity 3 n (rot s q.1, q.2) =
      ∫⁻ x, orderedSum F x ∂finLaw (3 + n) := by
  rw [campbell 3 n hF]
  have hH : Measurable fun q : (Fin 3 → ℂ) × (Fin n → ℂ) => F (q.1, conf q.2) * campbellDensity 3 n q :=
    (hF.comp (measurable_fst.prodMk ((measurable_conf n).comp measurable_snd))).mul
      (measurable_campbellDensity 3 n)
  exact (rotProd_measurePreserving n s).lintegral_comp hH

open Ginibre.Rotation in


theorem campbellDensity_rot_cross (n : ℕ) (s : ℝ) (p : Fin 3 → ℂ) (ζ : Fin n → ℂ) :
    campbellDensity 3 n (rot s p, ζ) * ENNReal.ofReal (vdm2 p * cross p ζ) =
      campbellDensity 3 n (p, ζ) * ENNReal.ofReal (vdm2 (rot s p) * cross (rot s p) ζ) := by
  simp only [campbellDensity, mul_assoc]
  rw [← ENNReal.ofReal_mul (wt_nonneg _), ← ENNReal.ofReal_mul (wt_nonneg _), wt_rot_cross]

end

end Ginibre.Finite
