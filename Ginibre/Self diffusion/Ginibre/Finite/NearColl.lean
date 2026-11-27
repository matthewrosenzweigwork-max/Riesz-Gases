import Ginibre.Finite.GaudinGeneral
import Ginibre.Finite.FactExp
import Ginibre.Finite.TransportAll
import Ginibre.Rotation.Speed





















namespace Ginibre.Finite.NearColl

open MeasureTheory Finset
open Ginibre.Finite
open scoped ENNReal

noncomputable section

/-- The count of ordered distinct `K`-tuples of labels weighted by `G`:
`cnt G x = Σ_{ι : Fin K ↪ Fin N} G (x ∘ ι)`. -/
def cnt {N K : ℕ} (G : (Fin K → ℂ) → ℝ≥0∞) (x : Fin N → ℂ) : ℝ≥0∞ :=
  ∑ ι : Fin K ↪ Fin N, G (x ∘ ι)

lemma cnt_eq_orderedSum {N K : ℕ} (G : (Fin K → ℂ) → ℝ≥0∞) (x : Fin N → ℂ) :
    cnt G x = orderedSum (fun q : (Fin K → ℂ) × Measure ℂ => G q.1) x := rfl

/-- **Factorial-moment bound for tuple functionals** (uses the Gaudin bound `hrho_pi`):
`E_{μ_N} Σ_{ι} G(x∘ι) ≤ π^{-K} ∫ G`. -/
theorem lintegral_cnt_le (N K : ℕ) {G : (Fin K → ℂ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, cnt G x ∂finLaw N ≤ ENNReal.ofReal Real.pi⁻¹ ^ K * ∫⁻ p, G p := by
  by_cases hK : K ≤ N
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hK
    have hF : Measurable fun q : (Fin K → ℂ) × Measure ℂ => G q.1 := hG.comp measurable_fst
    simp_rw [cnt_eq_orderedSum]
    rw [campbell_iterated K n hF]
    calc ∫⁻ p, ∫⁻ ζ, G p * campbellDensity K n (p, ζ)
        = ∫⁻ p, G p * rhoK K n p := by
          refine lintegral_congr fun p => ?_
          have hmc : Measurable fun ζ : Fin n → ℂ => campbellDensity K n (p, ζ) :=
            (measurable_campbellDensity K n).comp measurable_prodMk_left
          rw [lintegral_const_mul _ hmc]
          rfl
      _ ≤ ∫⁻ p, G p * ENNReal.ofReal Real.pi⁻¹ ^ K :=
          lintegral_mono fun p => mul_le_mul_right (GaudinGeneral.rhoK_le_pow K n p) _
      _ = ENNReal.ofReal Real.pi⁻¹ ^ K * ∫⁻ p, G p := by
          rw [lintegral_mul_const _ hG, mul_comm]
  · have hlt : N < K := not_le.1 hK
    have : ∀ x : Fin N → ℂ, cnt G x = 0 := fun x => by
      rw [cnt_eq_orderedSum]; exact orderedSum_eq_zero_of_lt hlt _ x
    simp [this]


/-- Concatenation of tuple functionals: `(g ⊗ h)(p) = g(head p) · h(tail p)`. -/
def cat {a b : ℕ} (g : (Fin a → ℂ) → ℝ≥0∞) (h : (Fin b → ℂ) → ℝ≥0∞) : (Fin (a + b) → ℂ) → ℝ≥0∞ :=
  fun p => g (fun i => p (Fin.castAdd b i)) * h (fun j => p (Fin.natAdd a j))

lemma measurable_cat {a b : ℕ} {g : (Fin a → ℂ) → ℝ≥0∞} {h : (Fin b → ℂ) → ℝ≥0∞}
    (hg : Measurable g) (hh : Measurable h) : Measurable (cat g h) := by
  unfold cat
  refine (hg.comp ?_).mul (hh.comp ?_)
  · exact measurable_pi_iff.2 fun i => measurable_pi_apply _
  · exact measurable_pi_iff.2 fun i => measurable_pi_apply _

/-- The integral of a concatenation is the product of the integrals. -/
theorem lintegral_cat {a b : ℕ} {g : (Fin a → ℂ) → ℝ≥0∞} {h : (Fin b → ℂ) → ℝ≥0∞}
    (hg : Measurable g) (hh : Measurable h) :
    ∫⁻ p, cat g h p = (∫⁻ p, g p) * ∫⁻ p, h p := by
  have hcm := measurable_cat hg hh
  have := (appendEquiv_measurePreserving a b).lintegral_comp_emb
    (appendEquiv a b).measurableEmbedding (cat g h)
  rw [← this, Measure.volume_eq_prod]
  have e : ∀ q : (Fin a → ℂ) × (Fin b → ℂ), cat g h (appendEquiv a b q) = g q.1 * h q.2 := by
    intro q
    simp [cat, appendEquiv_apply]
  simp_rw [e]
  exact lintegral_prod_mul hg.aemeasurable hh.aemeasurable

lemma append_injective {a b N : ℕ} {f : Fin a → Fin N} {g : Fin b → Fin N}
    (hf : Function.Injective f) (hg : Function.Injective g) (hd : ∀ r s, f r ≠ g s) :
    Function.Injective (Fin.append f g : Fin (a + b) → Fin N) := by
  intro u v
  refine Fin.addCases (fun r => ?_) (fun s => ?_) u <;>
    refine Fin.addCases (fun r' => ?_) (fun s' => ?_) v <;>
    intro h <;> simp only [Fin.append_left, Fin.append_right] at h
  · rw [hf h]
  · exact absurd h (hd _ _)
  · exact absurd h.symm (hd _ _)
  · rw [hg h]


lemma disj_of_ne_zero {N a b : ℕ} {g : (Fin a → ℂ) → ℝ≥0∞} {h : (Fin b → ℂ) → ℝ≥0∞} {U U' : Set ℂ}
    (hU : Disjoint U U') (hg : ∀ p, g p ≠ 0 → ∀ i, p i ∈ U) (hh : ∀ p, h p ≠ 0 → ∀ i, p i ∈ U')
    (x : Fin N → ℂ) (ι₁ : Fin a ↪ Fin N) (ι₂ : Fin b ↪ Fin N)
    (hne : g (x ∘ ι₁) * h (x ∘ ι₂) ≠ 0) : ∀ r s, ι₁ r ≠ ι₂ s := by
  intro r s hrs
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
  have a1 := hg _ h1 r
  have a2 := hh _ h2 s
  simp only [Function.comp_apply] at a1 a2
  rw [hrs] at a1
  exact Set.disjoint_left.1 hU a1 a2

/-- **Product of counts over disjoint supports is the count of the concatenation.** -/
theorem cnt_mul_cnt {N a b : ℕ} (g : (Fin a → ℂ) → ℝ≥0∞) (h : (Fin b → ℂ) → ℝ≥0∞) {U U' : Set ℂ}
    (hU : Disjoint U U') (hg : ∀ p, g p ≠ 0 → ∀ i, p i ∈ U) (hh : ∀ p, h p ≠ 0 → ∀ i, p i ∈ U')
    (x : Fin N → ℂ) : cnt g x * cnt h x = cnt (cat g h) x := by
  unfold cnt
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij_ne_zero
    (fun q _ hne => (⟨Fin.append q.1 q.2, append_injective q.1.injective q.2.injective
      (disj_of_ne_zero hU hg hh x q.1 q.2 hne)⟩ : Fin (a + b) ↪ Fin N))
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨ι₁, ι₂⟩ _ _ ⟨ι₁', ι₂'⟩ _ _ h
    have h' : (Fin.append ι₁ ι₂ : Fin (a + b) → Fin N) = Fin.append ι₁' ι₂' := congrArg (⇑) h
    refine Prod.ext (Function.Embedding.ext fun r => ?_) (Function.Embedding.ext fun s => ?_)
    · simpa using congrFun h' (Fin.castAdd b r)
    · simpa using congrFun h' (Fin.natAdd a s)
  · intro ι _ hne
    refine ⟨(⟨fun i => ι (Fin.castAdd b i), ι.injective.comp (Fin.castAdd_injective a b)⟩,
      ⟨fun j => ι (Fin.natAdd a j), ι.injective.comp (Fin.natAdd_injective b a)⟩), Finset.mem_univ _,
      hne, ?_⟩
    refine Function.Embedding.ext fun u => ?_
    refine Fin.addCases (fun r => ?_) (fun s => ?_) u <;> simp
  · rintro ⟨ι₁, ι₂⟩ _ hne
    simp [cat]
    rfl


/-- Site data: a tuple length and a measurable tuple functional. -/
abbrev SiteFn := Σ k : ℕ, (Fin k → ℂ) → ℝ≥0∞

lemma cnt_one_zero {N : ℕ} (x : Fin N → ℂ) : cnt (fun _ : Fin 0 → ℂ => (1 : ℝ≥0∞)) x = 1 := by
  simp [cnt]

/-- **Product of counts over pairwise disjoint regions as one count** (induction on the sites). -/
theorem prod_cnt {ι : Type*} [DecidableEq ι] (A : Finset ι) (s : ι → SiteFn) (U : ι → Set ℂ)
    (hmeas : ∀ i, Measurable (s i).2) (hsupp : ∀ i, ∀ p, (s i).2 p ≠ 0 → ∀ j, p j ∈ U i)
    (hdisj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (U i) (U j)) (N : ℕ) :
    ∃ (K : ℕ) (G : (Fin K → ℂ) → ℝ≥0∞), K = ∑ i ∈ A, (s i).1 ∧ Measurable G ∧
      (∀ x : Fin N → ℂ, ∏ i ∈ A, cnt (s i).2 x = cnt G x) ∧
      ∫⁻ p, G p = ∏ i ∈ A, ∫⁻ p, (s i).2 p ∧
      (∀ p, G p ≠ 0 → ∀ j, p j ∈ ⋃ i ∈ A, U i) := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨0, fun _ => 1, by simp, measurable_const, fun x => ?_, ?_, ?_⟩
    · simp [cnt_one_zero]
    · simp [volume_pi]
    · intro p _ j; exact j.elim0
  | insert a A ha ih =>
    obtain ⟨K, G, hK, hGm, hGc, hGi, hGs⟩ := ih (fun i hi j hj hij =>
      hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    have hdis : Disjoint (U a) (⋃ i ∈ A, U i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj a (Finset.mem_insert_self a A) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    refine ⟨(s a).1 + K, cat (s a).2 G, by rw [Finset.sum_insert ha, hK], measurable_cat (hmeas a) hGm,
      fun x => ?_, ?_, ?_⟩
    · rw [Finset.prod_insert ha, hGc x]
      exact cnt_mul_cnt (s a).2 G hdis (hsupp a) hGs x
    · rw [lintegral_cat (hmeas a) hGm, Finset.prod_insert ha, hGi]
    · intro p hp j
      unfold cat at hp
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hp
      refine Fin.addCases (fun r => ?_) (fun t => ?_) j
      · have := hsupp a _ h1 r
        exact Set.mem_biUnion (Finset.mem_insert_self a A) this
      · have := hGs _ h2 t
        simp only [Set.mem_iUnion] at this ⊢
        obtain ⟨i, hi, hpi⟩ := this
        exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩


lemma measurable_cnt {N K : ℕ} {G : (Fin K → ℂ) → ℝ≥0∞} (hG : Measurable G) :
    Measurable (cnt (N := N) G) :=
  Finset.measurable_sum _ fun ι _ => hG.comp (measurable_comp_emb ι)

/-- Factorial-moment bound for a product of counts over disjoint regions:
`E ∏_{i∈A} cnt_i ≤ ∏_{i∈A} π^{-k_i} ∫ g_i`. -/
theorem lintegral_prod_cnt_le {ι : Type*} [DecidableEq ι] (A : Finset ι) (s : ι → SiteFn)
    (U : ι → Set ℂ) (hmeas : ∀ i, Measurable (s i).2)
    (hsupp : ∀ i, ∀ p, (s i).2 p ≠ 0 → ∀ j, p j ∈ U i)
    (hdisj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (U i) (U j)) (N : ℕ) :
    ∫⁻ x, ∏ i ∈ A, cnt (s i).2 x ∂finLaw N ≤
      ∏ i ∈ A, (ENNReal.ofReal Real.pi⁻¹ ^ (s i).1 * ∫⁻ p, (s i).2 p) := by
  obtain ⟨K, G, hK, hGm, hGc, hGi, -⟩ := prod_cnt A s U hmeas hsupp hdisj N
  simp_rw [hGc]
  refine (lintegral_cnt_le N K hGm).trans ?_
  rw [hGi, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hK]

/-- **Near-collision failure bound at finite `N` (probabilistic reduction).**
Sites `i ∈ A` with pairwise disjoint regions `U i` (the `12L`-disks); `W3 i ⊆ (U i)^3` and
`W4 i ⊆ (U i)^4` measurable witness sets; `hwit`: on the failure event `E i` at site `i` there is a
witness tuple, i.e. `cnt 1_{W3 i} + cnt 1_{W4 i} ≥ 1` (the counts of ordered distinct 3- and 4-tuples of
particles in the witness sets). With the Lebesgue volume bounds `π^{-3} |W3 i| ≤ e3`,
`π^{-4} |W4 i| ≤ e4` (explicit hypotheses), the probability that every site fails is at most
`(e3 + e4)^{|A|}`. -/
theorem nearcoll_bound {ι : Type*} [DecidableEq ι] (A : Finset ι) (U : ι → Set ℂ)
    (W3 : ι → Set (Fin 3 → ℂ)) (W4 : ι → Set (Fin 4 → ℂ))
    (hW3 : ∀ i, MeasurableSet (W3 i)) (hW4 : ∀ i, MeasurableSet (W4 i))
    (hs3 : ∀ i, ∀ p ∈ W3 i, ∀ j, p j ∈ U i) (hs4 : ∀ i, ∀ p ∈ W4 i, ∀ j, p j ∈ U i)
    (hdisj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (U i) (U j)) (N : ℕ)
    (E : ι → Set (Fin N → ℂ))
    (hwit : ∀ i ∈ A, ∀ x ∈ E i,
      1 ≤ cnt ((W3 i).indicator fun _ => (1 : ℝ≥0∞)) x + cnt ((W4 i).indicator fun _ => (1 : ℝ≥0∞)) x)
    (e3 e4 : ℝ≥0∞)
    (hv3 : ∀ i ∈ A, ENNReal.ofReal Real.pi⁻¹ ^ 3 * volume (W3 i) ≤ e3)
    (hv4 : ∀ i ∈ A, ENNReal.ofReal Real.pi⁻¹ ^ 4 * volume (W4 i) ≤ e4) :
    finLaw N {x | ∀ i ∈ A, x ∈ E i} ≤ (e3 + e4) ^ A.card := by
  classical
  set g3 : ∀ i, (Fin 3 → ℂ) → ℝ≥0∞ := fun i => (W3 i).indicator fun _ => 1 with hg3
  set g4 : ∀ i, (Fin 4 → ℂ) → ℝ≥0∞ := fun i => (W4 i).indicator fun _ => 1 with hg4
  have hm3 : ∀ i, Measurable (g3 i) := fun i => measurable_const.indicator (hW3 i)
  have hm4 : ∀ i, Measurable (g4 i) := fun i => measurable_const.indicator (hW4 i)
  set F : (Fin N → ℂ) → ℝ≥0∞ := fun x => ∏ i ∈ A, (cnt (g3 i) x + cnt (g4 i) x) with hF
  have hFm : Measurable F :=
    Finset.measurable_prod _ fun i _ => (measurable_cnt (hm3 i)).add (measurable_cnt (hm4 i))
  have hsub : {x | ∀ i ∈ A, x ∈ E i} ⊆ {x | 1 ≤ F x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact Finset.one_le_prod fun i hi => hwit i hi x (hx i hi)
  have h1 : finLaw N {x | ∀ i ∈ A, x ∈ E i} ≤ ∫⁻ x, F x ∂finLaw N := by
    calc finLaw N {x | ∀ i ∈ A, x ∈ E i} ≤ finLaw N {x | 1 ≤ F x} := measure_mono hsub
      _ = 1 * finLaw N {x | 1 ≤ F x} := (one_mul _).symm
      _ ≤ _ := mul_meas_ge_le_lintegral₀ hFm.aemeasurable 1
  refine h1.trans ?_
  -- site data for a type assignment `S` (sites in `S` use 3-tuples, the others 4-tuples)
  set sS : Finset ι → ι → SiteFn := fun S i => if i ∈ S then ⟨3, g3 i⟩ else ⟨4, g4 i⟩ with hsS
  have hs3' : ∀ S i, i ∈ S → sS S i = ⟨3, g3 i⟩ := fun S i h => by simp [hsS, h]
  have hs4' : ∀ S i, i ∉ S → sS S i = ⟨4, g4 i⟩ := fun S i h => by simp [hsS, h]
  have hcnt : ∀ (S : Finset ι) (i : ι) (x : Fin N → ℂ), cnt (sS S i).2 x = if i ∈ S then cnt (g3 i) x else cnt (g4 i) x := by
    intro S i x
    by_cases h : i ∈ S
    · rw [hs3' S i h]; simp [h]
    · rw [hs4' S i h]; simp [h]
  have hexp : ∀ x, F x = ∑ S ∈ A.powerset, ∏ i ∈ A, cnt (sS S i).2 x := by
    intro x
    simp only [hF]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mem_powerset] at hS
    simp_rw [hcnt]
    rw [Finset.prod_ite]
    have e1 : A.filter (fun i => i ∈ S) = S := by
      ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
    have e2 : A.filter (fun i => ¬ i ∈ S) = A \ S := by
      ext i; simp [Finset.mem_sdiff]
    rw [e1, e2]
  have hmS : ∀ S, Measurable fun x : Fin N → ℂ => ∏ i ∈ A, cnt (sS S i).2 x := by
    intro S
    refine Finset.measurable_prod _ fun i _ => ?_
    by_cases h : i ∈ S
    · rw [hs3' S i h]; exact measurable_cnt (hm3 i)
    · rw [hs4' S i h]; exact measurable_cnt (hm4 i)
  simp_rw [hexp]
  rw [lintegral_finsetSum _ fun S _ => hmS S]
  calc ∑ S ∈ A.powerset, ∫⁻ x, ∏ i ∈ A, cnt (sS S i).2 x ∂finLaw N
      ≤ ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then e3 else e4) := by
        refine Finset.sum_le_sum fun S _ => ?_
        refine (lintegral_prod_cnt_le A (sS S) U ?_ ?_ hdisj N).trans ?_
        · intro i
          by_cases h : i ∈ S
          · rw [hs3' S i h]; exact hm3 i
          · rw [hs4' S i h]; exact hm4 i
        · intro i p hp j
          have k3 : ∀ X : SiteFn, X = ⟨3, g3 i⟩ → ∀ (p : Fin X.1 → ℂ), X.2 p ≠ 0 → ∀ j, p j ∈ U i := by
            intro X hX
            subst hX
            intro p hp j
            have : p ∈ W3 i := by
              by_contra hn; exact hp (by simp [hg3, Set.indicator_of_notMem hn])
            exact hs3 i p this j
          have k4 : ∀ X : SiteFn, X = ⟨4, g4 i⟩ → ∀ (p : Fin X.1 → ℂ), X.2 p ≠ 0 → ∀ j, p j ∈ U i := by
            intro X hX
            subst hX
            intro p hp j
            have : p ∈ W4 i := by
              by_contra hn; exact hp (by simp [hg4, Set.indicator_of_notMem hn])
            exact hs4 i p this j
          by_cases h : i ∈ S
          · exact k3 _ (hs3' S i h) p hp j
          · exact k4 _ (hs4' S i h) p hp j
        · refine Finset.prod_le_prod fun i hi => ?_
          by_cases h : i ∈ S
          · rw [hs3' S i h]
            simp only [h, ↓reduceIte]
            have : ∫⁻ p, g3 i p = volume (W3 i) := by
              simp only [hg3]; exact lintegral_indicator_one (hW3 i)
            show ENNReal.ofReal Real.pi⁻¹ ^ 3 * ∫⁻ p, g3 i p ≤ e3
            rw [this]; exact hv3 i hi
          · rw [hs4' S i h]
            simp only [h, ↓reduceIte]
            have : ∫⁻ p, g4 i p = volume (W4 i) := by
              simp only [hg4]; exact lintegral_indicator_one (hW4 i)
            show ENNReal.ofReal Real.pi⁻¹ ^ 4 * ∫⁻ p, g4 i p ≤ e4
            rw [this]; exact hv4 i hi
    _ = (e3 + e4) ^ A.card := by
        have := Finset.prod_add (fun _ : ι => e3) (fun _ : ι => e4) A
        rw [Finset.prod_const] at this
        rw [this]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.mem_powerset] at hS
        rw [Finset.prod_ite]
        have e1 : A.filter (fun i => i ∈ S) = S := by
          ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
        have e2 : A.filter (fun i => ¬ i ∈ S) = A \ S := by
          ext i; simp [Finset.mem_sdiff]
        rw [e1, e2]








theorem nearcoll_bound_explicit {ι : Type*} [DecidableEq ι] (A : Finset ι) (U : ι → Set ℂ)
    (W3 : ι → Set (Fin 3 → ℂ)) (W4 : ι → Set (Fin 4 → ℂ))
    (hW3 : ∀ i, MeasurableSet (W3 i)) (hW4 : ∀ i, MeasurableSet (W4 i))
    (hs3 : ∀ i, ∀ p ∈ W3 i, ∀ j, p j ∈ U i) (hs4 : ∀ i, ∀ p ∈ W4 i, ∀ j, p j ∈ U i)
    (hdisj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (U i) (U j)) (N : ℕ)
    (E : ι → Set (Fin N → ℂ))
    (hwit : ∀ i ∈ A, ∀ x ∈ E i,
      1 ≤ cnt ((W3 i).indicator fun _ => (1 : ℝ≥0∞)) x + cnt ((W4 i).indicator fun _ => (1 : ℝ≥0∞)) x)
    (L δ C : ℝ) (hL : 1 ≤ L) (hδ : 0 ≤ δ) (hC : 4706 ≤ C)
    (hv3 : ∀ i ∈ A, ENNReal.ofReal Real.pi⁻¹ ^ 3 * volume (W3 i) ≤ ENNReal.ofReal (1996 * L ^ 5 * δ))
    (hv4 : ∀ i ∈ A, ENNReal.ofReal Real.pi⁻¹ ^ 4 * volume (W4 i) ≤ ENNReal.ofReal (2710 * L ^ 7 * δ)) :
    finLaw N {x | ∀ i ∈ A, x ∈ E i} ≤ ENNReal.ofReal (C * L ^ 7 * δ) ^ A.card := by
  refine (nearcoll_bound A U W3 W4 hW3 hW4 hs3 hs4 hdisj N E hwit _ _ hv3 hv4).trans ?_
  gcongr
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h57 : L ^ 5 ≤ L ^ 7 := pow_le_pow_right₀ hL (by norm_num)
  have h0 : 0 ≤ L ^ 5 * δ := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h57 hδ, pow_nonneg (by linarith : (0:ℝ) ≤ L) 7]

open Set Ginibre.Rotation Topology

/-! ## Exact labelled failure and its geometric witnesses -/

/-- The exact finite separation event, expressed without choosing a mark window for the space. -/
def separated {N : ℕ} (L δ : ℝ) (a : ℂ) : Set (Fin N → ℂ) :=
  {x | ∀ ι : Fin 3 ↪ Fin N, (∀ j, ‖x (ι j) - a‖ < 2 * L) →
    ∀ t ∈ Icc (0 : ℝ) alpha,
      (∀ j k : Fin 3, j ≠ k → δ < ‖rot t (x ∘ ι) j - rot t (x ∘ ι) k‖) ∧
      ∀ m : Fin N, m ∉ range ι → ‖x m - a‖ < 12 * L →
        ∀ j, δ < ‖x m - rot t (x ∘ ι) j‖}

/-- Near-collision failure at a site, including equality at the separation threshold. -/
def failure {N : ℕ} (L δ : ℝ) (a : ℂ) : Set (Fin N → ℂ) :=
  (separated L δ a)ᶜ

theorem mem_separated_append (n : ℕ) (L δ : ℝ) (a : ℂ) (q : P3 n) :
    Fin.append q.1 q.2 ∈ separated L δ a ↔ q ∈ sepAllSet n L δ a := Iff.rfl

/-- Under the labelled Gaussian Ginibre law, distinct labels almost surely
represent distinct points, so the labelled witness event is the point event there. -/
theorem ae_injective_finLaw (N : ℕ) : ∀ᵐ x ∂finLaw N, Function.Injective x := by
  let D : Set (Fin N → ℂ) := ⋃ i : Fin N, ⋃ j : Fin N, {x | i < j ∧ x i = x j}
  have hD : MeasurableSet D := by
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
    by_cases h : i < j
    · simpa only [h, true_and] using
        (isClosed_eq (continuous_apply i : Continuous fun x : Fin N → ℂ => x i)
          (continuous_apply j)).measurableSet
    · simp [h]
  have hzero (x : Fin N → ℂ) (hx : x ∈ D) : wt x = 0 := by
    simp only [D, Set.mem_iUnion, Set.mem_ofPred_eq] at hx
    obtain ⟨i, j, hij, he⟩ := hx
    have hz : ‖x i - x j‖ ^ 2 = 0 := by simp [he]
    have hp : (∏ k ∈ Finset.Ioi i, ‖x i - x k‖ ^ 2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_Ioi.mpr hij) hz
    rw [wt, vdm2, Finset.prod_eq_zero (mem_univ i) hp, mul_zero]
  have hnull : finLaw N D = 0 := by
    rw [finLaw_apply N hD]
    have hh : (∫⁻ x in D, ENNReal.ofReal (wt x)) = 0 := by
      rw [← lintegral_zero (μ := volume.restrict D)]
      exact lintegral_congr_ae ((ae_restrict_mem hD).mono fun x hx => by simp [hzero x hx])
    rw [hh, mul_zero]
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hnull
  change ¬ Function.Injective x at hx
  simp only [Function.Injective, not_forall] at hx
  obtain ⟨i, j, he, hne⟩ := hx
  rcases lt_or_gt_of_ne hne with h | h
  · exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, h, he⟩⟩
  · exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨i, h, he.symm⟩⟩

/-- An exact moving-pair witness on the compact exchange interval. -/
def witness3 (L δ : ℝ) (a : ℂ) : Set (Fin 3 → ℂ) :=
  {p | (∀ j, ‖p j - a‖ < 2 * L) ∧
    ∃ j k : Fin 3, j ≠ k ∧ ∃ t ∈ Icc (0 : ℝ) alpha, ‖rot t p j - rot t p k‖ ≤ δ}

private def head3 (p : Fin 4 → ℂ) : Fin 3 → ℂ := fun i => p (Fin.castAdd 1 i)

private def last4 (p : Fin 4 → ℂ) : ℂ := p (Fin.natAdd 3 (0 : Fin 1))

/-- An exact witness with three moving labels and a distinct fourth label held fixed. -/
def witness4 (L δ : ℝ) (a : ℂ) : Set (Fin 4 → ℂ) :=
  {p | (∀ j, ‖head3 p j - a‖ < 2 * L) ∧ ‖last4 p - a‖ < 12 * L ∧
    ∃ j : Fin 3, ∃ t ∈ Icc (0 : ℝ) alpha, ‖last4 p - rot t (head3 p) j‖ ≤ δ}

private theorem measurable_exists_angle {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {h : X × ℝ → ℝ} (hh : Continuous h) (δ : ℝ) :
    MeasurableSet {p | ∃ t ∈ Icc (0 : ℝ) alpha, h (p, t) ≤ δ} := by
  rw [show {p | ∃ t ∈ Icc (0 : ℝ) alpha, h (p, t) ≤ δ} =
      {p | ∀ t ∈ Icc (0 : ℝ) alpha, δ < h (p, t)}ᶜ by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, not_lt]
    tauto]
  exact (isOpen_setOf_forall_lt isCompact_Icc hh δ).measurableSet.compl

theorem measurableSet_witness3 (L δ : ℝ) (a : ℂ) : MeasurableSet (witness3 L δ a) := by
  have hrot (j : Fin 3) : Continuous (fun z : (Fin 3 → ℂ) × ℝ => rot z.2 z.1 j) :=
    Continuous.rot_apply' (f := Prod.snd) (g := Prod.fst) continuous_snd continuous_fst j
  have hd : MeasurableSet {p : Fin 3 → ℂ | ∀ j, ‖p j - a‖ < 2 * L} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt (((continuous_apply j).sub continuous_const).norm.measurable) measurable_const
  change MeasurableSet ({p : Fin 3 → ℂ | ∀ j, ‖p j - a‖ < 2 * L} ∩
    {p | ∃ j k : Fin 3, j ≠ k ∧ ∃ t ∈ Icc (0 : ℝ) alpha, ‖rot t p j - rot t p k‖ ≤ δ})
  refine hd.inter ?_
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k => ?_
  by_cases h : j = k
  · simp [h]
  · simpa only [h, ne_eq, not_false_eq_true, true_and, Pi.sub_apply] using
      (measurable_exists_angle ((hrot j).sub (hrot k)).norm δ)

theorem measurableSet_witness4 (L δ : ℝ) (a : ℂ) : MeasurableSet (witness4 L δ a) := by
  have hh : Continuous head3 := continuous_pi fun j => continuous_apply _
  have hz : Continuous last4 := continuous_apply _
  have hr (j : Fin 3) :
      Continuous (fun z : (Fin 4 → ℂ) × ℝ => rot z.2 (head3 z.1) j) :=
    Continuous.rot_apply' (f := Prod.snd) (g := head3 ∘ Prod.fst)
      continuous_snd (hh.comp continuous_fst) j
  have hd : MeasurableSet {p : Fin 4 → ℂ | ∀ j, ‖head3 p j - a‖ < 2 * L} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt ((((continuous_apply j).comp hh).sub continuous_const).norm.measurable)
        measurable_const
  have hz' : MeasurableSet {p : Fin 4 → ℂ | ‖last4 p - a‖ < 12 * L} :=
    measurableSet_lt ((hz.sub continuous_const).norm.measurable) measurable_const
  change MeasurableSet ({p : Fin 4 → ℂ | ∀ j, ‖head3 p j - a‖ < 2 * L} ∩
    ({p | ‖last4 p - a‖ < 12 * L} ∩
      {p | ∃ j : Fin 3, ∃ t ∈ Icc (0 : ℝ) alpha, ‖last4 p - rot t (head3 p) j‖ ≤ δ}))
  refine hd.inter (hz'.inter ?_)
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun j => ?_
  rw [← Set.ofPred_exists]
  simpa only [Pi.sub_apply, Function.comp_apply] using
    (measurable_exists_angle ((hz.comp continuous_fst).sub (hr j)).norm δ)

theorem witness3_support {L δ : ℝ} (hL : 0 ≤ L) {a : ℂ} {p : Fin 3 → ℂ}
    (hp : p ∈ witness3 L δ a) (j : Fin 3) : p j ∈ Metric.ball a (12 * L) := by
  rw [Metric.mem_ball, dist_eq_norm]
  exact (hp.1 j).trans_le (by linarith)

theorem witness4_support {L δ : ℝ} (hL : 0 ≤ L) {a : ℂ} {p : Fin 4 → ℂ}
    (hp : p ∈ witness4 L δ a) (j : Fin 4) : p j ∈ Metric.ball a (12 * L) := by
  refine Fin.addCases (m := 3) (n := 1) (fun k => ?_) (fun k => ?_) j
  · rw [Metric.mem_ball, dist_eq_norm]
    exact (hp.1 k).trans_le (by linarith)
  · rw [Subsingleton.elim k (0 : Fin 1), Metric.mem_ball, dist_eq_norm]
    exact hp.2.1

private theorem mem_failure_iff {N : ℕ} {L δ : ℝ} {a : ℂ} {x : Fin N → ℂ} :
    x ∈ failure L δ a ↔
      (∃ ι : Fin 3 ↪ Fin N, x ∘ ι ∈ witness3 L δ a) ∨
      (∃ ι : Fin 4 ↪ Fin N, x ∘ ι ∈ witness4 L δ a) := by
  classical
  constructor
  · intro h
    simp only [failure, separated, mem_compl_iff, mem_ofPred_eq, not_forall, not_and, not_lt] at h
    obtain ⟨ι, hι, t, ht, h⟩ := h
    by_cases hj : ∃ j k : Fin 3, j ≠ k ∧ ‖rot t (x ∘ ι) j - rot t (x ∘ ι) k‖ ≤ δ
    · obtain ⟨j, k, hjk, hδ⟩ := hj
      exact Or.inl ⟨ι, hι, j, k, hjk, t, ht, hδ⟩
    · have h3 : ∀ j k : Fin 3, j ≠ k → δ < ‖rot t (x ∘ ι) j - rot t (x ∘ ι) k‖ :=
        fun j k hne => lt_of_not_ge (fun hδ => hj ⟨j, k, hne, hδ⟩)
      have h4 := h h3
      obtain ⟨m, hm, hma, j, hδ⟩ := h4
      let tail : Fin 1 → Fin N := fun _ => m
      have hdis : ∀ r s, ι r ≠ tail s := fun r _ hr => hm ⟨r, hr⟩
      let e : Fin 4 ↪ Fin N := ⟨Fin.append ι tail,
        append_injective ι.injective (fun u v _ => Subsingleton.elim u v) hdis⟩
      have hh : head3 (x ∘ e) = x ∘ ι := by
        funext k
        simp [head3, e, Function.comp_apply]
      have hl : last4 (x ∘ e) = x m := by
        change x (Fin.append ι tail (Fin.natAdd 3 (0 : Fin 1))) = x m
        rw [Fin.append_right]
      right
      refine ⟨e, ?_⟩
      change (∀ j, ‖head3 (x ∘ e) j - a‖ < 2 * L) ∧
        ‖last4 (x ∘ e) - a‖ < 12 * L ∧
        ∃ j : Fin 3, ∃ t ∈ Icc (0 : ℝ) alpha, ‖last4 (x ∘ e) - rot t (head3 (x ∘ e)) j‖ ≤ δ
      rw [hh, hl]
      exact ⟨hι, hma, j, t, ht, hδ⟩
  · rintro (⟨ι, hp, j, k, hjk, t, ht, hd⟩ | ⟨e, hp, hm, j, t, ht, hd⟩) h
    · exact (not_lt_of_ge hd) ((h ι hp t ht).1 j k hjk)
    · let ι : Fin 3 ↪ Fin N := ⟨fun k => e (Fin.castAdd 1 k),
        e.injective.comp (Fin.castAdd_injective 3 1)⟩
      let m : Fin N := e (Fin.natAdd 3 (0 : Fin 1))
      have hnot : m ∉ range ι := by
        rintro ⟨k, he⟩
        have hk := e.injective (show e (Fin.castAdd 1 k) = e (Fin.natAdd 3 (0 : Fin 1)) from he)
        have hk' := congrArg Fin.val hk
        simp at hk'
        omega
      exact (not_lt_of_ge hd) ((h ι hp t ht).2 m hnot hm j)

theorem measurableSet_failure (N : ℕ) (L δ : ℝ) (a : ℂ) :
    MeasurableSet (failure (N := N) L δ a) := by
  have h : failure (N := N) L δ a =
      (⋃ e : Fin 3 ↪ Fin N, (fun x : Fin N → ℂ => x ∘ e) ⁻¹' witness3 L δ a) ∪
      (⋃ e : Fin 4 ↪ Fin N, (fun x : Fin N → ℂ => x ∘ e) ⁻¹' witness4 L δ a) := by
    ext x
    rw [mem_failure_iff]
    simp
  rw [h]
  exact (MeasurableSet.iUnion fun e => (measurableSet_witness3 L δ a).preimage
    (measurable_comp_emb e)).union (MeasurableSet.iUnion fun e =>
      (measurableSet_witness4 L δ a).preimage (measurable_comp_emb e))

theorem failure_le_witness_count {N : ℕ} {L δ : ℝ} {a : ℂ} {x : Fin N → ℂ}
    (h : x ∈ failure L δ a) :
    1 ≤ cnt ((witness3 L δ a).indicator fun _ => (1 : ℝ≥0∞)) x +
      cnt ((witness4 L δ a).indicator fun _ => (1 : ℝ≥0∞)) x := by
  rcases mem_failure_iff.mp h with ⟨e, he⟩ | ⟨e, he⟩
  · refine le_trans ?_ (le_add_of_nonneg_right (zero_le : 0 ≤ (_ : ℝ≥0∞)))
    calc (1 : ℝ≥0∞) = (witness3 L δ a).indicator (fun _ => 1) (x ∘ e) :=
          (indicator_of_mem he (fun _ => (1 : ℝ≥0∞))).symm
      _ ≤ _ := Finset.single_le_sum (f := fun i : Fin 3 ↪ Fin N =>
        (witness3 L δ a).indicator (fun _ => (1 : ℝ≥0∞)) (x ∘ i))
        (fun _ _ => zero_le) (mem_univ e)
  · refine le_trans ?_ (le_add_of_nonneg_left (zero_le : 0 ≤ (_ : ℝ≥0∞)))
    calc (1 : ℝ≥0∞) = (witness4 L δ a).indicator (fun _ => 1) (x ∘ e) :=
          (indicator_of_mem he (fun _ => (1 : ℝ≥0∞))).symm
      _ ≤ _ := Finset.single_le_sum (f := fun i : Fin 4 ↪ Fin N =>
        (witness4 L δ a).indicator (fun _ => (1 : ℝ≥0∞)) (x ∘ i))
        (fun _ _ => zero_le) (mem_univ e)

/-- Exact finite-N near-collision bound conditional on the normalized volumes of the
two specific geometric witness sets. -/
theorem failure_bound {ι : Type*} [DecidableEq ι] (A : Finset ι) (a : ι → ℂ)
    (N : ℕ) {L δ : ℝ} (hL : 1 ≤ L)
    (hdisj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (Metric.ball (a i) (12 * L))
      (Metric.ball (a j) (12 * L)))
    (e3 e4 : ℝ≥0∞)
    (hv3 : ∀ i ∈ A, ENNReal.ofReal Real.pi⁻¹ ^ 3 * volume (witness3 L δ (a i)) ≤ e3)
    (hv4 : ∀ i ∈ A, ENNReal.ofReal Real.pi⁻¹ ^ 4 * volume (witness4 L δ (a i)) ≤ e4) :
    finLaw N {x | ∀ i ∈ A, x ∈ failure L δ (a i)} ≤ (e3 + e4) ^ A.card :=
  nearcoll_bound A (fun i => Metric.ball (a i) (12 * L))
    (fun i => witness3 L δ (a i)) (fun i => witness4 L δ (a i))
    (fun i => measurableSet_witness3 L δ (a i))
    (fun i => measurableSet_witness4 L δ (a i))
    (fun _ _ hp j => witness3_support (by linarith) hp j)
    (fun _ _ hp j => witness4_support (by linarith) hp j) hdisj N
    (fun i => failure L δ (a i)) (fun _ _ _ hx => failure_le_witness_count hx)
    e3 e4 hv3 hv4

/-! ## Near-angle approximation and fixed-angle volume bounds -/

private theorem rot_lipschitz_bound {L : ℝ} (hL : 0 ≤ L) {a : ℂ} {p : Fin 3 → ℂ}
    (hp : ∀ j, ‖p j - a‖ ≤ 2 * L) (j : Fin 3) (t u : ℝ) :
    ‖rot u p j - rot t p j‖ ≤ (4 * L) * |u - t| := by
  rw [← Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_deriv_le
    (s := (Set.univ : Set ℝ)) (f := fun v : ℝ => rot v p j) (C := 4 * L)
    (fun v _ => (hasDerivAt_rot p j v).differentiableAt) (fun v _ => ?_)
    (convex_univ) (Set.mem_univ t) (Set.mem_univ u)
  exact (rot_deriv_le L hL a p hp v j).trans (by nlinarith [two_sqrt3_lt_four])

private def meshSize (L δ : ℝ) : ℕ := ⌊alpha * (4 * L / δ) + 1 / 2⌋₊ + 1

private def meshAngle (L δ : ℝ) (m : ℕ) : ℝ := (m : ℝ) * (δ / (4 * L))

private theorem meshSize_le {L δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) (hδ' : δ < 1) :
    (meshSize L δ : ℝ) ≤ 14 * L / δ := by
  have ha : 0 < alpha := alpha_pos
  have hα : alpha < 3 := by unfold alpha; linarith [Real.pi_lt_four]
  have hq : 1 ≤ L / δ := (le_div_iff₀ hδ).2 (by nlinarith)
  have hp : 0 ≤ alpha * (4 * L / δ) + 1 / 2 := by positivity
  have hf := Nat.floor_le hp
  rw [meshSize, Nat.cast_add, Nat.cast_one]
  have hq' : 4 * L / δ = 4 * (L / δ) := by ring
  rw [hq'] at hf ⊢
  have hm := mul_le_mul_of_nonneg_right hα.le (show 0 ≤ 4 * (L / δ) by positivity)
  rw [show 14 * L / δ = 14 * (L / δ) by ring]
  nlinarith

private theorem mesh_close {L δ t : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ)
    (ht : t ∈ Set.Icc (0 : ℝ) alpha) :
    ∃ m ∈ Finset.range (meshSize L δ), |meshAngle L δ m - t| ≤ δ / (8 * L) := by
  have hLp : 0 < 4 * L := by positivity
  have hs : 0 < δ / (4 * L) := by positivity
  let x := t * (4 * L / δ)
  let m := ⌊x + 1 / 2⌋₊
  have hx : 0 ≤ x := mul_nonneg ht.1 (div_nonneg hLp.le hδ.le)
  have hm1 : x - 1 / 2 ≤ (m : ℝ) := by
    have := Nat.lt_floor_add_one (x + 1 / 2)
    dsimp [m]
    linarith
  have hm2 : (m : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
  have hxt : x * (δ / (4 * L)) = t := by
    dsimp [x]
    field_simp
  refine ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
  · exact Nat.floor_mono (by dsimp [x]; gcongr; exact ht.2)
  · have he : meshAngle L δ m - t = ((m : ℝ) - x) * (δ / (4 * L)) := by
      rw [meshAngle, sub_mul, hxt]
    rw [he, abs_mul, abs_of_pos hs]
    calc |(m : ℝ) - x| * (δ / (4 * L)) ≤ (1 / 2) * (δ / (4 * L)) := by
           exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hs.le
         _ = δ / (8 * L) := by ring

private theorem approximate_internal {L δ t u : ℝ} (hL : 0 < L) {a : ℂ}
    {p : Fin 3 → ℂ} (hp : ∀ j, ‖p j - a‖ ≤ 2 * L) (j k : Fin 3)
    (htu : |u - t| ≤ δ / (8 * L)) (hc : ‖rot t p j - rot t p k‖ ≤ δ) :
    ‖rot u p j - rot u p k‖ ≤ 2 * δ := by
  have h₁ := rot_lipschitz_bound hL.le hp j t u
  have h₂ := rot_lipschitz_bound hL.le hp k t u
  have hh : (8 * L) * |u - t| ≤ δ := by
    have hm := mul_le_mul_of_nonneg_left htu (show 0 ≤ 8 * L by positivity)
    rwa [mul_div_cancel₀ _ (by positivity : 8 * L ≠ 0)] at hm
  calc ‖rot u p j - rot u p k‖
      = ‖(rot u p j - rot t p j) + (rot t p j - rot t p k) -
          (rot u p k - rot t p k)‖ := by congr 1; ring
    _ ≤ ‖rot u p j - rot t p j‖ + ‖rot t p j - rot t p k‖ +
        ‖rot u p k - rot t p k‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ 2 * δ := by linarith

private theorem approximate_external {L δ t u : ℝ} (hL : 0 < L) {a y : ℂ}
    {p : Fin 3 → ℂ} (hp : ∀ j, ‖p j - a‖ ≤ 2 * L) (j : Fin 3)
    (htu : |u - t| ≤ δ / (8 * L)) (hc : ‖y - rot t p j‖ ≤ δ) :
    ‖y - rot u p j‖ ≤ 2 * δ := by
  have h₁ := rot_lipschitz_bound hL.le hp j t u
  have hδ : 0 ≤ δ := by linarith [norm_nonneg (y - rot t p j)]
  have hh : (8 * L) * |u - t| ≤ δ := by
    have hm := mul_le_mul_of_nonneg_left htu (show 0 ≤ 8 * L by positivity)
    rwa [mul_div_cancel₀ _ (by positivity : 8 * L ≠ 0)] at hm
  calc ‖y - rot u p j‖ = ‖(y - rot t p j) - (rot u p j - rot t p j)‖ := by congr 1; ring
    _ ≤ ‖y - rot t p j‖ + ‖rot u p j - rot t p j‖ := norm_sub_le _ _
    _ ≤ 2 * δ := by nlinarith [abs_nonneg (u - t)]

private def diffRow (t : ℝ) (j k : Fin 3) (i : Fin 3) : ℝ :=
  rotMat t j i - rotMat t k i

private theorem rot_sub_eq (t : ℝ) (j k : Fin 3) (p : Fin 3 → ℂ) :
    rot t p j - rot t p k = ∑ i, (diffRow t j k i : ℂ) * p i := by
  simp only [rot, Matrix.mulVec, dotProduct, Matrix.map_apply, diffRow, Complex.ofReal_sub,
    sub_mul, Finset.sum_sub_distrib]

private theorem exists_bigCoeff (t : ℝ) {j k : Fin 3} (hjk : j ≠ k) :
    ∃ i, (1 / 2 : ℝ) ≤ (diffRow t j k i) ^ 2 := by
  have hdot (u v : Fin 3) :
      ∑ i, rotMat t u i * rotMat t v i = if u = v then 1 else 0 := by
    have hm := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A u v) (rotMat_mul_transpose t)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hm
  have hsum : ∑ i, (diffRow t j k i) ^ 2 = 2 := by
    calc ∑ i, (diffRow t j k i) ^ 2
        = (∑ i, rotMat t j i * rotMat t j i) +
          (∑ i, rotMat t k i * rotMat t k i) - 2 * (∑ i, rotMat t j i * rotMat t k i) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          simp only [diffRow]
          ring
      _ = 2 := by simp [hdot, hjk]; norm_num
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [Fin.sum_univ_three] at hsum
  linarith

private theorem adjacent_or_reverse {j k : Fin 3} (h : j ≠ k) :
    k = j + 1 ∨ j = k + 1 := by
  fin_cases j <;> fin_cases k <;> first | contradiction | decide

private theorem volume_disk_eq (a : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.ball a R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hR, ENNReal.ofReal_mul Real.pi_pos.le]
  rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal, mul_comm]

private theorem volume_closedDisk_eq (a : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall a R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow hR, ENNReal.ofReal_mul Real.pi_pos.le]
  rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal, mul_comm]

/-- Bound a section in a single free complex coordinate by a disk. The other coordinates
stay in the same fixed disk, so the determinant intensity powers cancel the planar π factors. -/
private theorem normalized_volume_slice {n : ℕ} (i : Fin (n + 1))
    {S : Set (Fin (n + 1) → ℂ)} (hS : MeasurableSet S) (a : ℂ) {R r : ℝ}
    (hR : 0 ≤ R) (hr : 0 ≤ r) (c : (Fin n → ℂ) → ℂ)
    (hs : ∀ p ∈ S, (∀ j, p (i.succAbove j) ∈ Metric.ball a R) ∧
      p i ∈ Metric.closedBall (c fun j => p (i.succAbove j)) r) :
    ENNReal.ofReal Real.pi⁻¹ ^ (n + 1) * volume S ≤
      ENNReal.ofReal ((R ^ 2) ^ n * r ^ 2) := by
  let e : (Fin (n + 1) → ℂ) ≃ᵐ (Fin n → ℂ) × ℂ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℂ) i).trans MeasurableEquiv.prodComm
  have he : MeasurePreserving e := by
    refine (show MeasurePreserving (Prod.swap : ℂ × (Fin n → ℂ) → (Fin n → ℂ) × ℂ)
      volume volume from ?_).comp (volume_preserving_piFinSuccAbove (fun _ => ℂ) i)
    simpa only [Measure.volume_eq_prod] using
      (Measure.measurePreserving_swap (μ := (volume : Measure ℂ)) (ν := (volume : Measure (Fin n → ℂ))))
  let B : Set (Fin n → ℂ) := Set.pi Set.univ (fun _ => Metric.ball a R)
  let D : Set ((Fin n → ℂ) × ℂ) := e.symm ⁻¹' S
  have hB : MeasurableSet B := MeasurableSet.pi (Set.to_countable _) (fun _ _ =>
    Metric.isOpen_ball.measurableSet)
  have hD : MeasurableSet D := e.symm.measurable hS
  have hsection (p : Fin n → ℂ) :
      volume ((fun x : ℂ => (p, x)) ⁻¹' D) ≤
        B.indicator (fun _ => ENNReal.ofReal (Real.pi * r ^ 2)) p := by
    have hmem (x : ℂ) (hx : (p, x) ∈ D) : p ∈ B ∧ x ∈ Metric.closedBall (c p) r := by
      have hb := hs (e.symm (p, x)) hx
      have h₁ : (fun j => (e.symm (p, x)) (i.succAbove j)) = p := by
        have hp := congrArg Prod.fst (e.apply_symm_apply (p, x))
        change (fun j => (e.symm (p, x)) (i.succAbove j)) = p at hp
        exact hp
      have h₂ : (e.symm (p, x)) i = x := by
        have hp := congrArg Prod.snd (e.apply_symm_apply (p, x))
        change (e.symm (p, x)) i = x at hp
        exact hp
      refine ⟨fun j _ => ?_, ?_⟩
      · rw [← h₁]; exact hb.1 j
      · simpa only [h₁, h₂] using hb.2
    by_cases hp : p ∈ B
    · rw [Set.indicator_of_mem hp, ← volume_closedDisk_eq (c p) hr]
      exact measure_mono fun x hx => (hmem x hx).2
    · rw [Set.indicator_of_notMem hp]
      have hempty : (fun x : ℂ => (p, x)) ⁻¹' D = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => hp (hmem x hx).1
      simp [hempty]
  have hexact : volume S = (volume : Measure ((Fin n → ℂ) × ℂ)) D := by
    have hpre : e ⁻¹' D = S := by ext x; simp [D]
    rw [← hpre, he.measure_preimage hD.nullMeasurableSet]
  have hBvol : volume B = ENNReal.ofReal (Real.pi * R ^ 2) ^ n := by
    change volume (Set.pi Set.univ (fun _ : Fin n => Metric.ball a R)) = _
    rw [volume_pi_pi]
    simp only [volume_disk_eq a hR, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hDle : volume S ≤ ENNReal.ofReal (Real.pi * R ^ 2) ^ n *
      ENNReal.ofReal (Real.pi * r ^ 2) := by
    rw [hexact, Measure.volume_eq_prod, Measure.prod_apply hD]
    apply (lintegral_mono hsection).trans
    rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ, hBvol]
    exact le_of_eq (mul_comm _ _)
  refine (mul_le_mul_right hDle _).trans ?_
  rw [← ENNReal.ofReal_pow (inv_nonneg.mpr Real.pi_pos.le),
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ Real.pi * R ^ 2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (Real.pi * R ^ 2) ^ n),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi⁻¹ ^ (n + 1))]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow, pow_succ Real.pi⁻¹, inv_pow]
  have hp : Real.pi ^ n ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  field_simp [hp, Real.pi_ne_zero]
  ring_nf
  exact le_rfl

private def pairSlice (L δ : ℝ) (a : ℂ) (t : ℝ) (j : Fin 3) :
    Set (Fin 3 → ℂ) :=
  {p | (∀ k, ‖p k - a‖ < 2 * L) ∧ ‖rot t p j - rot t p (j + 1)‖ ≤ 2 * δ}

private def fourthSlice (L δ : ℝ) (a : ℂ) (t : ℝ) (j : Fin 3) :
    Set (Fin 4 → ℂ) :=
  {p | (∀ k, ‖head3 p k - a‖ < 2 * L) ∧ ‖last4 p - rot t (head3 p) j‖ ≤ 2 * δ}

private theorem measurableSet_pairSlice (L δ : ℝ) (a : ℂ) (t : ℝ) (j : Fin 3) :
    MeasurableSet (pairSlice L δ a t j) := by
  have hrot (i : Fin 3) : Continuous (fun p : Fin 3 → ℂ => rot t p i) :=
    Continuous.rot_apply' (f := fun _ : Fin 3 → ℂ => t) (g := id) continuous_const continuous_id i
  change MeasurableSet ({p : Fin 3 → ℂ | ∀ k, ‖p k - a‖ < 2 * L} ∩
    {p | ‖rot t p j - rot t p (j + 1)‖ ≤ 2 * δ})
  refine MeasurableSet.inter ?_ (measurableSet_le ((hrot j).sub (hrot (j + 1))).norm.measurable
    measurable_const)
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k =>
    measurableSet_lt (((continuous_apply k).sub continuous_const).norm.measurable) measurable_const

private theorem measurableSet_fourthSlice (L δ : ℝ) (a : ℂ) (t : ℝ) (j : Fin 3) :
    MeasurableSet (fourthSlice L δ a t j) := by
  have hh : Continuous head3 := continuous_pi fun k => continuous_apply _
  have hz : Continuous last4 := continuous_apply _
  have hr : Continuous (fun p : Fin 4 → ℂ => rot t (head3 p) j) :=
    Continuous.rot_apply' (f := fun _ : Fin 4 → ℂ => t) (g := head3) continuous_const hh j
  change MeasurableSet ({p : Fin 4 → ℂ | ∀ k, ‖head3 p k - a‖ < 2 * L} ∩
    {p | ‖last4 p - rot t (head3 p) j‖ ≤ 2 * δ})
  refine MeasurableSet.inter ?_ (measurableSet_le (hz.sub hr).norm.measurable measurable_const)
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k =>
    measurableSet_lt ((((continuous_apply k).comp hh).sub continuous_const).norm.measurable)
      measurable_const

private theorem pairSlice_volume {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (a : ℂ) (t : ℝ) (j : Fin 3) :
    ENNReal.ofReal Real.pi⁻¹ ^ 3 * volume (pairSlice L δ a t j) ≤
      ENNReal.ofReal (128 * L ^ 4 * δ ^ 2) := by
  have hj : j ≠ j + 1 := by fin_cases j <;> decide
  let w := diffRow t j (j + 1)
  obtain ⟨i, hi⟩ := exists_bigCoeff t hj
  change (1 / 2 : ℝ) ≤ (w i) ^ 2 at hi
  have hwi : w i ≠ 0 := by intro h; rw [h] at hi; norm_num at hi
  have hwc : (w i : ℂ) ≠ 0 := by exact_mod_cast hwi
  let c : (Fin 2 → ℂ) → ℂ := fun z =>
    -(∑ l, (w (i.succAbove l) : ℂ) * z l) / (w i : ℂ)
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hw : 1 ≤ Real.sqrt 2 * ‖(w i : ℂ)‖ := by
    apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (by positivity)).mp
    rw [mul_pow, hsqrt, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    linarith
  have hv := normalized_volume_slice i (measurableSet_pairSlice L δ a t j) a
    (show 0 ≤ 2 * L by positivity) (show 0 ≤ 2 * Real.sqrt 2 * δ by positivity) c ?_
  · refine hv.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
    calc ((2 * L) ^ 2) ^ 2 * (2 * Real.sqrt 2 * δ) ^ 2
        = 64 * L ^ 4 * (Real.sqrt 2 ^ 2) * δ ^ 2 := by ring
      _ = 128 * L ^ 4 * δ ^ 2 := by rw [hsqrt]; ring
  · intro p hp
    have hp' : (∀ k, ‖p k - a‖ < 2 * L) ∧ ‖rot t p j - rot t p (j + 1)‖ ≤ 2 * δ := hp
    refine ⟨fun l => by rw [Metric.mem_ball, dist_eq_norm]; exact hp'.1 _, ?_⟩
    have hsplit : rot t p j - rot t p (j + 1) =
        (w i : ℂ) * (p i - c fun l => p (i.succAbove l)) := by
      rw [rot_sub_eq, Fin.sum_univ_succAbove _ i]
      dsimp only [c]
      have hsplit : (w i : ℂ) * (p i - (-(∑ l, (w (i.succAbove l) : ℂ) *
          p (i.succAbove l)) / (w i : ℂ))) =
          (w i : ℂ) * p i + ∑ l, (w (i.succAbove l) : ℂ) * p (i.succAbove l) := by
        field_simp [hwc]
        ring
      exact hsplit.symm
    have hb : ‖(w i : ℂ)‖ * ‖p i - c fun l => p (i.succAbove l)‖ ≤ 2 * δ := by
      simpa only [hsplit, norm_mul] using hp'.2
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖p i - c fun l => p (i.succAbove l)‖
        ≤ (Real.sqrt 2 * ‖(w i : ℂ)‖) * ‖p i - c fun l => p (i.succAbove l)‖ := by
          simpa only [one_mul] using
            (mul_le_mul_of_nonneg_right hw (norm_nonneg (p i - c fun l => p (i.succAbove l))))
      _ = Real.sqrt 2 * (‖(w i : ℂ)‖ * ‖p i - c fun l => p (i.succAbove l)‖) := by rw [mul_assoc]
      _ ≤ 2 * Real.sqrt 2 * δ := by
        calc _ ≤ Real.sqrt 2 * (2 * δ) := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
          _ = _ := by ring

private theorem fourthSlice_volume {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (a : ℂ) (t : ℝ) (j : Fin 3) :
    ENNReal.ofReal Real.pi⁻¹ ^ 4 * volume (fourthSlice L δ a t j) ≤
      ENNReal.ofReal (256 * L ^ 6 * δ ^ 2) := by
  let i : Fin 4 := Fin.natAdd 3 (0 : Fin 1)
  have hi (k : Fin 3) : i.succAbove k = Fin.castAdd 1 k := by fin_cases k <;> decide
  have hv := normalized_volume_slice i (measurableSet_fourthSlice L δ a t j) a
    (show 0 ≤ 2 * L by positivity) (show 0 ≤ 2 * δ by positivity) (fun z => rot t z j) ?_
  · refine hv.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
    ring
  · intro p hp
    have hp' : (∀ k, ‖head3 p k - a‖ < 2 * L) ∧
      ‖last4 p - rot t (head3 p) j‖ ≤ 2 * δ := hp
    refine ⟨fun k => ?_, ?_⟩
    · rw [hi, Metric.mem_ball, dist_eq_norm]
      exact hp'.1 k
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hhead : (fun l => p (i.succAbove l)) = head3 p := by funext l; rw [hi]; rfl
      rw [hhead]
      exact hp'.2

private theorem witness3_subset_mesh {L δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) (a : ℂ) :
    witness3 L δ a ⊆ ⋃ m ∈ Finset.range (meshSize L δ), ⋃ j ∈ (univ : Finset (Fin 3)),
      pairSlice L δ a (meshAngle L δ m) j := by
  rintro p ⟨hp, j, k, hjk, t, ht, hc⟩
  obtain ⟨m, hm, hmt⟩ := mesh_close hL hδ ht
  have hp' := fun l => (hp l).le
  have he := approximate_internal (by linarith : 0 < L) hp' j k hmt hc
  apply Set.mem_biUnion hm
  rcases adjacent_or_reverse hjk with h | h
  · exact Set.mem_biUnion (mem_univ j) ⟨hp, h ▸ he⟩
  · refine Set.mem_biUnion (mem_univ k) ⟨hp, ?_⟩
    rw [← h, norm_sub_rev]
    exact he

private theorem witness4_subset_mesh {L δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) (a : ℂ) :
    witness4 L δ a ⊆ ⋃ m ∈ Finset.range (meshSize L δ), ⋃ j ∈ (univ : Finset (Fin 3)),
      fourthSlice L δ a (meshAngle L δ m) j := by
  rintro p ⟨hp, -, j, t, ht, hc⟩
  obtain ⟨m, hm, hmt⟩ := mesh_close hL hδ ht
  exact Set.mem_biUnion hm (Set.mem_biUnion (mem_univ j)
    ⟨hp, approximate_external (by linarith : 0 < L) (fun k => (hp k).le) j hmt hc⟩)

private theorem normalized_mesh_volume {X : Type*} [MeasureSpace X]
    {S : Set X} {T : ℕ → Fin 3 → Set X} {L δ b : ℝ} (k : ℕ)
    (hsubset : S ⊆ ⋃ m ∈ Finset.range (meshSize L δ), ⋃ j ∈ (univ : Finset (Fin 3)), T m j)
    (hvol : ∀ m j, ENNReal.ofReal Real.pi⁻¹ ^ k * volume (T m j) ≤ ENNReal.ofReal b) :
    ENNReal.ofReal Real.pi⁻¹ ^ k * volume S ≤
      ENNReal.ofReal ((meshSize L δ : ℝ) * 3 * b) := by
  let c := ENNReal.ofReal Real.pi⁻¹ ^ k
  calc c * volume S
      ≤ c * ∑ m ∈ Finset.range (meshSize L δ), volume (⋃ j ∈ (univ : Finset (Fin 3)), T m j) :=
        mul_le_mul_right ((measure_mono hsubset).trans (measure_biUnion_finset_le _ _)) _
    _ ≤ c * ∑ m ∈ Finset.range (meshSize L δ), ∑ j : Fin 3, volume (T m j) := by
      exact mul_le_mul_right (Finset.sum_le_sum fun m _ => measure_biUnion_finset_le _ _) _
    _ = ∑ m ∈ Finset.range (meshSize L δ), ∑ j : Fin 3, c * volume (T m j) := by
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ _m ∈ Finset.range (meshSize L δ), ∑ _j : Fin 3, ENNReal.ofReal b :=
      Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun j _ => hvol m j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (meshSize L δ : ℝ) * 3),
        ENNReal.ofReal_mul (by positivity : 0 ≤ (meshSize L δ : ℝ))]
      simp [mul_assoc]

/-! ## The finite-N near-collision estimate -/

/-- Normalized volume of three-moving-point witnesses, by a nearest-angle mesh. -/
theorem witness3_volume {L δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) (hδ' : δ < 1) (a : ℂ) :
    ENNReal.ofReal Real.pi⁻¹ ^ 3 * volume (witness3 L δ a) ≤
      ENNReal.ofReal (5376 * L ^ 5 * δ) := by
  refine (normalized_mesh_volume 3 (witness3_subset_mesh hL hδ a)
    (fun m j => pairSlice_volume (by linarith) hδ.le a (meshAngle L δ m) j)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  calc (meshSize L δ : ℝ) * 3 * (128 * L ^ 4 * δ ^ 2)
      ≤ (14 * L / δ) * 3 * (128 * L ^ 4 * δ ^ 2) := by
        gcongr; exact meshSize_le hL hδ hδ'
    _ = _ := by field_simp; ring

/-- Normalized volume of three-moving-plus-fourth-point witnesses. -/
theorem witness4_volume {L δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) (hδ' : δ < 1) (a : ℂ) :
    ENNReal.ofReal Real.pi⁻¹ ^ 4 * volume (witness4 L δ a) ≤
      ENNReal.ofReal (10752 * L ^ 7 * δ) := by
  refine (normalized_mesh_volume 4 (witness4_subset_mesh hL hδ a)
    (fun m j => fourthSlice_volume (by linarith) hδ.le a (meshAngle L δ m) j)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  calc (meshSize L δ : ℝ) * 3 * (256 * L ^ 6 * δ ^ 2)
      ≤ (14 * L / δ) * 3 * (256 * L ^ 6 * δ ^ 2) := by
        gcongr; exact meshSize_le hL hδ hδ'
    _ = _ := by field_simp; ring

/-- Joint near-collision bound for any finite set of sites with disjoint `12L` disks.
This uses the full Gaussian finite Ginibre law and all particle numbers. -/
theorem failure_bound_19806 {ι : Type*} [DecidableEq ι] (A : Finset ι) (a : ι → ℂ)
    (N : ℕ) {L δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) (hδ' : δ < 1)
    (hdisj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (Metric.ball (a i) (12 * L))
      (Metric.ball (a j) (12 * L))) :
    finLaw N {x | ∀ i ∈ A, x ∈ failure L δ (a i)} ≤
      ENNReal.ofReal (19806 * L ^ 7 * δ) ^ A.card := by
  refine (failure_bound A a N hL hdisj _ _
    (fun i _ => witness3_volume hL hδ hδ' (a i))
    (fun i _ => witness4_volume hL hδ hδ' (a i))).trans ?_
  gcongr
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h57 : L ^ 5 ≤ L ^ 7 := pow_le_pow_right₀ hL (by norm_num)
  have hm := mul_le_mul_of_nonneg_right h57 hδ.le
  nlinarith [show 0 ≤ L ^ 7 * δ by positivity]


end

end Ginibre.Finite.NearColl
