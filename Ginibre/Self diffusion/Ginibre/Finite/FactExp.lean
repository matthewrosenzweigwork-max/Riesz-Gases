import Ginibre.Finite.Campbell























namespace Ginibre.Finite

open MeasureTheory Finset
open scoped ENNReal

noncomputable section

/-- Integral of a product over `Fin k → ℂ`: `∫⁻ ∏_i h(p_i) = (∫⁻ h)^k`. -/
theorem lintegral_prod_pow (h : ℂ → ℝ≥0∞) (hm : Measurable h) :
    ∀ k : ℕ, ∫⁻ p : Fin k → ℂ, ∏ i, h (p i) = (∫⁻ z, h z) ^ k := by
  intro k
  induction k with
  | zero => simp [volume_pi]
  | succ k ih =>
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℂ) 0
    have hemb := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℂ) 0).measurableEmbedding
    have hF : Measurable fun q : ℂ × (Fin k → ℂ) => h q.1 * ∏ i, h (q.2 i) :=
      (hm.comp measurable_fst).mul (Finset.measurable_prod _ fun i _ => hm.comp
        ((measurable_pi_apply i).comp measurable_snd))
    have := hmp.lintegral_comp_emb hemb (fun q : ℂ × (Fin k → ℂ) => h q.1 * ∏ i, h (q.2 i))
    have e : ∀ p : Fin (k + 1) → ℂ, ∏ i, h (p i) =
        (fun q : ℂ × (Fin k → ℂ) => h q.1 * ∏ i, h (q.2 i))
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℂ) 0 p) := by
      intro p
      simp [Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove]
      rfl
    simp_rw [e]
    rw [this, Measure.volume_eq_prod, lintegral_prod_mul (f := h)
      (g := fun q : Fin k → ℂ => ∏ i, h (q i)) hm.aemeasurable
      (Finset.measurable_prod _ fun i _ => hm.comp (measurable_pi_apply i)).aemeasurable]
    rw [ih, pow_succ']


/-- The integrand `F_k(p, ζ) = ∏_i h(p_i)` of the `k`-th factorial moment. -/
def prodF (h : ℂ → ℝ≥0∞) (k : ℕ) : (Fin k → ℂ) × Measure ℂ → ℝ≥0∞ := fun q => ∏ i, h (q.1 i)

lemma measurable_prodF {h : ℂ → ℝ≥0∞} (hm : Measurable h) (k : ℕ) : Measurable (prodF h k) :=
  Finset.measurable_prod _ fun i _ => hm.comp ((measurable_pi_apply i).comp measurable_fst)

/-- `m_k = E ∏_{i<k} h(x_i)` (the first `k` labels), junk `0` for `k > N`. -/
def momK (N : ℕ) (h : ℂ → ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  if hk : k ≤ N then ∫⁻ x, ∏ i : Fin k, h (x (Fin.castLEEmb hk i)) ∂finLaw N else 0

/-- Symmetry: for `|S| = k`, `E ∏_{j∈S} h(x_j) = m_k`. -/
lemma lintegral_prod_subset {N : ℕ} {h : ℂ → ℝ≥0∞} (S : Finset (Fin N)) :
    ∫⁻ x, ∏ j ∈ S, h (x j) ∂finLaw N = momK N h S.card := by
  have hk : S.card ≤ N := by simpa using Finset.card_le_univ S
  unfold momK
  simp only [hk, ↓reduceDIte]
  set ι : Fin S.card ↪ Fin N := (S.orderEmbOfFin rfl).toEmbedding with hι
  have hS : Finset.univ.map ι = S := Finset.map_orderEmbOfFin_univ S rfl
  have e1 : ∀ x : Fin N → ℂ, ∏ j ∈ S, h (x j) = prodF h S.card (x ∘ ι, restConf x ι) := by
    intro x
    have : ∏ j ∈ S, h (x j) = ∏ j ∈ Finset.univ.map ι, h (x j) := by rw [hS]
    rw [this, Finset.prod_map]
    rfl
  have e2 : ∀ x : Fin N → ℂ, ∏ i : Fin S.card, h (x (Fin.castLEEmb hk i)) =
      prodF h S.card (x ∘ Fin.castLEEmb hk, restConf x (Fin.castLEEmb hk)) := fun x => rfl
  simp_rw [e1, e2]
  exact lintegral_term_eq (prodF h S.card) (Fin.castLEEmb hk) ι

/-- `C(N,k) · m_k = (k!)⁻¹ · E Σ_ι ∏ h(x_{ι i})`. -/
lemma choose_mul_momK {N k : ℕ} (hk : k ≤ N) {h : ℂ → ℝ≥0∞} (hm : Measurable h) :
    (N.choose k : ℝ≥0∞) * momK N h k =
      ((k.factorial : ℝ≥0∞))⁻¹ * ∫⁻ x, orderedSum (prodF h k) x ∂finLaw N := by
  rw [lintegral_orderedSum hk (measurable_prodF hm k), Nat.descFactorial_eq_factorial_mul_choose]
  unfold momK
  simp only [hk, ↓reduceDIte]
  have : ∫⁻ x, prodF h k (x ∘ Fin.castLEEmb hk, restConf x (Fin.castLEEmb hk)) ∂finLaw N =
      ∫⁻ x, ∏ i : Fin k, h (x (Fin.castLEEmb hk i)) ∂finLaw N := rfl
  rw [this]
  push_cast
  rw [mul_assoc, ← mul_assoc ((k.factorial : ℝ≥0∞))⁻¹, ENNReal.inv_mul_cancel
    (by exact_mod_cast (Nat.factorial_pos k).ne') (ENNReal.natCast_ne_top _), one_mul]

/-- **Campbell for product functionals.** For `k ≤ N`:
`E Σ_ι ∏ h(x_{ι i}) = ∫⁻ p, ρ_{k,N}(p) ∏ h(p_i)`. -/
lemma orderedSum_prodF_eq {N k : ℕ} (hk : k ≤ N) {h : ℂ → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ x, orderedSum (prodF h k) x ∂finLaw N =
      ∫⁻ p : Fin k → ℂ, rhoK k (N - k) p * ∏ i, h (p i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [campbell_iterated k n (measurable_prodF hm k), Nat.add_sub_cancel_left]
  refine lintegral_congr fun p => ?_
  simp only [prodF]
  have hmc : Measurable fun ζ : Fin n → ℂ => campbellDensity k n (p, ζ) :=
    (measurable_campbellDensity k n).comp measurable_prodMk_left
  rw [lintegral_const_mul _ hmc]
  unfold rhoK
  ring

/-- **Factorial expansion of the product** (deliverable 1).  For measurable `h : ℂ → [0,∞]`,
`E_{μ_N} ∏_{j<N} (1 + h(x_j)) = Σ_{k≤N} (1/k!) ∫ ρ_{k,N-k}(p) ∏_i h(p_i) dp`. -/
theorem expand_prod (N : ℕ) {h : ℂ → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ x, ∏ j : Fin N, (1 + h (x j)) ∂finLaw N =
      ∑ k ∈ Finset.range (N + 1),
        ((k.factorial : ℝ≥0∞))⁻¹ * ∫⁻ p : Fin k → ℂ, rhoK k (N - k) p * ∏ i, h (p i) := by
  have e1 : ∀ x : Fin N → ℂ, ∏ j : Fin N, (1 + h (x j)) =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset, ∏ j ∈ S, h (x j) :=
    fun x => Finset.prod_one_add _
  simp_rw [e1]
  have hmS : ∀ S : Finset (Fin N), Measurable fun x : Fin N → ℂ => ∏ j ∈ S, h (x j) :=
    fun S => Finset.measurable_prod _ fun j _ => hm.comp (measurable_pi_apply j)
  rw [lintegral_finsetSum _ fun S _ => hmS S]
  simp_rw [lintegral_prod_subset]
  rw [Finset.sum_powerset_apply_card (fun k => momK N h k)]
  simp only [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [nsmul_eq_mul, choose_mul_momK hkN hm, orderedSum_prodF_eq hkN hm]


/-- `(k!)⁻¹ = ofReal (1 / k!)`. -/
lemma factorial_inv_eq (k : ℕ) : ((k.factorial : ℝ≥0∞))⁻¹ = ENNReal.ofReal (1 / (k.factorial : ℝ)) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  simp

/-- **Product bound** (deliverable 2): under the explicit correlation bound
`ρ_{k,n}(p) ≤ ρ^k` (all `k, n, p`; to be supplied by Gaudin + Hadamard), for measurable
`h ≥ 0` with `∫ h < ∞`, uniformly in `N`:
`E ∏_{j<N} (1 + h(x_j)) ≤ exp (ρ ∫ h)`. -/
theorem prod_one_add_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hrho : ∀ k n p, rhoK k n p ≤ ENNReal.ofReal ρ ^ k)
    {h : ℂ → ℝ≥0∞} (hm : Measurable h) (hI : ∫⁻ z, h z ≠ ⊤) (N : ℕ) :
    ∫⁻ x, ∏ j : Fin N, (1 + h (x j)) ∂finLaw N ≤
      ENNReal.ofReal (Real.exp (ρ * (∫⁻ z, h z).toReal)) := by
  set Ir : ℝ := (∫⁻ z, h z).toReal with hIr
  have hI0 : 0 ≤ Ir := ENNReal.toReal_nonneg
  have hIeq : ∫⁻ z, h z = ENNReal.ofReal Ir := (ENNReal.ofReal_toReal hI).symm
  rw [expand_prod N hm]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      ((k.factorial : ℝ≥0∞))⁻¹ * ∫⁻ p : Fin k → ℂ, rhoK k (N - k) p * ∏ i, h (p i) ≤
        ENNReal.ofReal ((ρ * Ir) ^ k / (k.factorial : ℝ)) := by
    intro k _
    calc ((k.factorial : ℝ≥0∞))⁻¹ * ∫⁻ p : Fin k → ℂ, rhoK k (N - k) p * ∏ i, h (p i)
        ≤ ((k.factorial : ℝ≥0∞))⁻¹ * ∫⁻ p : Fin k → ℂ, ENNReal.ofReal ρ ^ k * ∏ i, h (p i) := by
          gcongr with p
          exact hrho _ _ _
      _ = ((k.factorial : ℝ≥0∞))⁻¹ * (ENNReal.ofReal ρ ^ k * (∫⁻ z, h z) ^ k) := by
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
            lintegral_prod_pow h hm k]
      _ = ENNReal.ofReal ((ρ * Ir) ^ k / (k.factorial : ℝ)) := by
          rw [hIeq, factorial_inv_eq, ← mul_pow, ← ENNReal.ofReal_mul hρ,
            ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  calc _ ≤ ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal ((ρ * Ir) ^ k / (k.factorial : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (∑ k ∈ Finset.range (N + 1), (ρ * Ir) ^ k / (k.factorial : ℝ)) :=
        (ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.sum_le_exp_of_nonneg (by positivity) _)

/-- The bounded-window mgf function `h = e^f - 1`. -/
def expm1 (f : ℂ → ℝ) (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (f z) - 1)

lemma measurable_expm1 {f : ℂ → ℝ} (hf : Measurable f) : Measurable (expm1 f) :=
  (Real.measurable_exp.comp hf |>.sub_const 1).ennreal_ofReal

/-- `∏_j (1 + (e^{f(x_j)} - 1)) = e^{Σ_j f(x_j)}` for `f ≥ 0`. -/
lemma prod_one_add_expm1 {f : ℂ → ℝ} (hf0 : ∀ z, 0 ≤ f z) {N : ℕ} (x : Fin N → ℂ) :
    ∏ j : Fin N, (1 + expm1 f (x j)) = ENNReal.ofReal (Real.exp (∑ j, f (x j))) := by
  have e1 : ∀ j, 1 + expm1 f (x j) = ENNReal.ofReal (Real.exp (f (x j))) := by
    intro j
    unfold expm1
    have : 1 ≤ Real.exp (f (x j)) := Real.one_le_exp (hf0 _)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
    congr 1; ring
  simp_rw [e1]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le), Real.exp_sum]

/-- **Exponential moment** (deliverable 2, `eq:mgf`): for measurable `f ≥ 0` with
`∫ (e^f - 1) < ∞`, `E e^{Σ_j f(x_j)} ≤ exp (ρ ∫ (e^f - 1))`, uniformly in `N`. -/
theorem exp_moment_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hrho : ∀ k n p, rhoK k n p ≤ ENNReal.ofReal ρ ^ k)
    {f : ℂ → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hI : ∫⁻ z, expm1 f z ≠ ⊤) (N : ℕ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (∑ j : Fin N, f (x j))) ∂finLaw N ≤
      ENNReal.ofReal (Real.exp (ρ * (∫⁻ z, expm1 f z).toReal)) := by
  have := prod_one_add_le hρ hrho (measurable_expm1 hf) hI N
  simpa only [prod_one_add_expm1 hf0] using this

/-- When `e^f - 1` is integrable, `(∫⁻ ofReal (e^f - 1)).toReal = ∫ (e^f - 1)`. -/
lemma toReal_lintegral_expm1 {f : ℂ → ℝ} (hf0 : ∀ z, 0 ≤ f z)
    (hint : Integrable (fun z => Real.exp (f z) - 1)) :
    (∫⁻ z, expm1 f z).toReal = ∫ z, (Real.exp (f z) - 1) := by
  symm
  exact integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun z => sub_nonneg.2 (Real.one_le_exp (hf0 z)))
    hint.aestronglyMeasurable

/-- **Exponential Markov bound for weighted counts**: for `f ≥ 0` measurable with finite
`∫⁻ (e^f - 1)`, and `m ∈ ℝ`,
`μ_N {Σ_j f(x_j) ≥ m} ≤ exp (ρ ∫ (e^f - 1) - m)`. -/
theorem weighted_count_markov {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hrho : ∀ k n p, rhoK k n p ≤ ENNReal.ofReal ρ ^ k)
    {f : ℂ → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hI : ∫⁻ z, expm1 f z ≠ ⊤)
    (N : ℕ) (m : ℝ) :
    finLaw N {x | m ≤ ∑ j : Fin N, f (x j)} ≤
      ENNReal.ofReal (Real.exp (ρ * (∫⁻ z, expm1 f z).toReal - m)) := by
  set Ir : ℝ := (∫⁻ z, expm1 f z).toReal
  have hg : Measurable fun x : Fin N → ℂ => ENNReal.ofReal (Real.exp (∑ j : Fin N, f (x j))) :=
    (Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ =>
      hf.comp (measurable_pi_apply j))).ennreal_ofReal
  have h1 : ENNReal.ofReal (Real.exp m) * finLaw N {x | m ≤ ∑ j : Fin N, f (x j)} ≤
      ENNReal.ofReal (Real.exp (ρ * Ir)) := by
    calc ENNReal.ofReal (Real.exp m) * finLaw N {x | m ≤ ∑ j : Fin N, f (x j)}
        ≤ ENNReal.ofReal (Real.exp m) * finLaw N
            {x | ENNReal.ofReal (Real.exp m) ≤ ENNReal.ofReal (Real.exp (∑ j : Fin N, f (x j)))} := by
          exact mul_le_mul_right (measure_mono fun x hx =>
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hx)) _
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (∑ j : Fin N, f (x j))) ∂finLaw N :=
          mul_meas_ge_le_lintegral₀ hg.aemeasurable _
      _ ≤ _ := exp_moment_le hρ hrho hf hf0 hI N
  have hpos : (0 : ℝ) < Real.exp m := Real.exp_pos m
  have hdiv : ENNReal.ofReal (Real.exp (ρ * Ir - m)) =
      ENNReal.ofReal (Real.exp (ρ * Ir)) / ENNReal.ofReal (Real.exp m) := by
    rw [Real.exp_sub, ENNReal.ofReal_div_of_pos hpos]
  rw [hdiv, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hpos)) (Or.inl ENNReal.ofReal_ne_top),
    mul_comm]
  exact h1

/-- **Product form over disjoint sites** (abstract in the witness count): for sites `a ∈ A` with
nonnegative measurable weights `f_a` (e.g. supported in pairwise disjoint disks), and the summed
weight `f = Σ_a f_a` satisfying `ρ ∫ (e^f - 1) ≤ C_c |A|`,
`μ_N {∀ a ∈ A, Σ_j f_a(x_j) ≥ M} ≤ (exp (C_c - M))^{|A|}`. -/
theorem count_product_bound {ι : Type*} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hrho : ∀ k n p, rhoK k n p ≤ ENNReal.ofReal ρ ^ k)
    (A : Finset ι) (fa : ι → ℂ → ℝ) (hfa : ∀ a, Measurable (fa a)) (hfa0 : ∀ a z, 0 ≤ fa a z)
    (hI : ∫⁻ z, expm1 (fun w => ∑ a ∈ A, fa a w) z ≠ ⊤) (M Cc : ℝ)
    (hint : ρ * (∫⁻ z, expm1 (fun w => ∑ a ∈ A, fa a w) z).toReal ≤ Cc * A.card) (N : ℕ) :
    finLaw N {x | ∀ a ∈ A, M ≤ ∑ j : Fin N, fa a (x j)} ≤
      ENNReal.ofReal (Real.exp (Cc - M) ^ A.card) := by
  have hf : Measurable fun w => ∑ a ∈ A, fa a w := Finset.measurable_sum _ fun a _ => hfa a
  have hf0 : ∀ w, 0 ≤ ∑ a ∈ A, fa a w := fun w => Finset.sum_nonneg fun a _ => hfa0 a w
  have hsub : {x : Fin N → ℂ | ∀ a ∈ A, M ≤ ∑ j : Fin N, fa a (x j)} ⊆
      {x | (A.card : ℝ) * M ≤ ∑ j : Fin N, (∑ a ∈ A, fa a (x j))} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [Finset.sum_comm]
    calc (A.card : ℝ) * M = ∑ _a ∈ A, M := by simp
      _ ≤ _ := Finset.sum_le_sum fun a ha => hx a ha
  refine (measure_mono hsub).trans ((weighted_count_markov hρ hrho hf hf0 hI N _).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  nlinarith

end

end Ginibre.Finite
