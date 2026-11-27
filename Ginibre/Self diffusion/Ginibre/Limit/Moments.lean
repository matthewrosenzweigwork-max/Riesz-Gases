import Ginibre.Limit.Tight
import Ginibre.Limit.Abstract
import Ginibre.Finite.GaudinGeneral
import Ginibre.Conf.Campbell
import Ginibre.Limit.Determine
































namespace GinibreLimit.Moments

open Filter MeasureTheory Set Topology Function
open Ginibre.ConfSpace Ginibre.Finite
open scoped ENNReal

noncomputable section

/-! ## Falling factorial counts -/

/-- The falling factorial `(ξ(B))_k = Π_{j<k} (ξ(B) − j)` (truncated subtraction in `ℝ≥0∞`). -/
def facCount (k : ℕ) (B : Set ℂ) (ξ : Conf) : ℝ≥0∞ := ∏ j : Fin k, (ξ.toMeasure B - (j : ℕ))

lemma prod_natCast_sub (m : ℕ) : ∀ k : ℕ,
    ∏ j : Fin k, ((m : ℝ≥0∞) - (j : ℕ)) = (m.descFactorial k : ℝ≥0∞)
  | 0 => by simp
  | k + 1 => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [prod_natCast_sub m k, Nat.descFactorial_succ, ← ENNReal.natCast_sub, Nat.cast_mul, mul_comm]

lemma facCount_eq {k : ℕ} {B : Set ℂ} {ξ : Conf} {m : ℕ} (h : ξ.toMeasure B = m) :
    facCount k B ξ = (m.descFactorial k : ℝ≥0∞) := by
  rw [facCount, h, prod_natCast_sub]

lemma measurable_facCount (k : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (facCount k B) :=
  Finset.measurable_prod _ fun _ _ => (measurable_count hB).sub_const _

lemma facCount_lt_top (k : ℕ) {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    (ξ : Conf) : facCount k B ξ < ⊤ := by
  obtain ⟨m, hm⟩ := ξ.count_nat B hB hb
  rw [facCount_eq hm]
  exact ENNReal.natCast_lt_top _

/-! ## 1. Finite `N` -/

open Classical in
/-- The ordered-tuple sum of the product indicator is the falling factorial of the count. -/
lemma orderedSum_indicator_eq {N : ℕ} (k : ℕ) {B : Set ℂ} (x : Fin N → ℂ) :
    orderedSum (prodF (B.indicator 1) k) x =
      ((Finset.univ.filter fun j => x j ∈ B).card.descFactorial k : ℝ≥0∞) := by
  have hterm (ι : Fin k ↪ Fin N) :
      prodF (B.indicator 1) k (x ∘ ι, restConf x ι) =
        if ∀ i, x (ι i) ∈ B then 1 else 0 := by
    simp only [prodF, Function.comp_apply]
    split_ifs with h
    · exact Finset.prod_eq_one fun i _ => by simp [h i]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp only [orderedSum, hterm]
  rw [Finset.sum_boole]
  congr 1
  have hc : (Finset.univ.filter fun ι : Fin k ↪ Fin N => ∀ i, x (ι i) ∈ B).card =
      Fintype.card {ι : Fin k ↪ Fin N // ∀ i, x (ι i) ∈ B} := (Fintype.card_subtype _).symm
  let e : {ι : Fin k ↪ Fin N // ∀ i, x (ι i) ∈ B} ≃ (Fin k ↪ {j : Fin N // x j ∈ B}) :=
    { toFun := fun ι => ⟨fun i => ⟨ι.1 i, ι.2 i⟩, fun a b h => ι.1.injective (congrArg Subtype.val h)⟩
      invFun := fun f => ⟨f.trans (Function.Embedding.subtype _), fun i => (f i).2⟩
      left_inv := fun ι => by ext; rfl
      right_inv := fun f => by ext; rfl }
  rw [hc, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_subtype]

lemma facCount_ofTuple {N : ℕ} (k : ℕ) {B : Set ℂ} (hB : MeasurableSet B) (x : Fin N → ℂ) :
    facCount k B (ofTuple x) = orderedSum (prodF (B.indicator 1) k) x := by
  classical
  rw [orderedSum_indicator_eq, facCount_eq]
  rw [ofTuple_toMeasure, conf_apply_eq_card x hB]

/-- For `k > N` the `k × k` determinant of the rank-`≤ N` kernel `K_N` vanishes. -/
theorem det_Kfin_eq_zero_of_lt {N k : ℕ} (hk : N < k) (p : Fin k → ℂ) :
    (Matrix.of fun i j => Kfin N (p i) (p j)).det = 0 := by
  by_contra h
  have hu : IsUnit (Matrix.of fun i j => Kfin N (p i) (p j)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  have h1 := Matrix.rank_of_isUnit _ hu
  rw [Kfin_gram] at h1
  set V : Matrix (Fin k) (Fin N) ℂ := Matrix.of fun (i : Fin k) (j : Fin N) => phi j (p i)
  have h2 := (Matrix.rank_mul_le_left V V.conjTranspose).trans (Matrix.rank_le_width V)
  rw [h1, Fintype.card_fin] at h2
  omega

lemma prod_indicator_eq {k : ℕ} (B : Set ℂ) (p : Fin k → ℂ) :
    ∏ i, B.indicator (1 : ℂ → ℝ≥0∞) (p i) = (Set.univ.pi fun _ : Fin k => B).indicator 1 p := by
  classical
  by_cases h : p ∈ Set.univ.pi fun _ : Fin k => B
  · rw [indicator_of_mem h]
    exact Finset.prod_eq_one fun i _ => by simp [(Set.mem_univ_pi.1 h) i]
  · rw [indicator_of_notMem h]
    obtain ⟨i, hi⟩ : ∃ i, p i ∉ B := by simpa [Set.mem_univ_pi] using h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma measurableSet_pi_ball {k : ℕ} {B : Set ℂ} (hB : MeasurableSet B) :
    MeasurableSet (Set.univ.pi fun _ : Fin k => B) :=
  MeasurableSet.univ_pi fun _ => hB

lemma continuous_det_Kfin (N k : ℕ) :
    Continuous fun p : Fin k → ℂ => (Matrix.of fun i j => Kfin N (p i) (p j)).det := by
  have hK : Continuous fun q : ℂ × ℂ => Kfin N q.1 q.2 := by unfold Kfin; fun_prop
  have hdet : Continuous (fun M : Fin k → Fin k → ℂ => (Matrix.of M).det) := by
    change Continuous (fun M : Matrix (Fin k) (Fin k) ℂ => M.det)
    exact continuous_id.matrix_det
  have hij : ∀ i j : Fin k, Continuous (fun x : Fin k → ℂ => Kfin N (x i) (x j)) := fun i j => by
    change Continuous ((fun q : ℂ × ℂ => Kfin N q.1 q.2) ∘ (fun x : Fin k → ℂ => (x i, x j)))
    exact hK.comp ((continuous_apply i).prodMk (continuous_apply j))
  have hM : Continuous (fun (p : Fin k → ℂ) (i j : Fin k) => Kfin N (p i) (p j)) := by
    apply continuous_pi; intro i; apply continuous_pi; intro j; exact hij i j
  exact hdet.comp hM

lemma continuous_det_Kinf (k : ℕ) :
    Continuous fun p : Fin k → ℂ => (Matrix.of fun i j => Kinf (p i) (p j)).det := by
  have hK : Continuous fun q : ℂ × ℂ => Kinf q.1 q.2 := by unfold Kinf; fun_prop
  have hdet : Continuous (fun M : Fin k → Fin k → ℂ => (Matrix.of M).det) := by
    change Continuous (fun M : Matrix (Fin k) (Fin k) ℂ => M.det)
    exact continuous_id.matrix_det
  have hij : ∀ i j : Fin k, Continuous (fun x : Fin k → ℂ => Kinf (x i) (x j)) := fun i j => by
    change Continuous ((fun q : ℂ × ℂ => Kinf q.1 q.2) ∘ (fun x : Fin k → ℂ => (x i, x j)))
    exact hK.comp ((continuous_apply i).prodMk (continuous_apply j))
  have hM : Continuous (fun (p : Fin k → ℂ) (i j : Fin k) => Kinf (p i) (p j)) := by
    apply continuous_pi; intro i; apply continuous_pi; intro j; exact hij i j
  exact hdet.comp hM

/-- **Finite factorial moments (deliverable 1).**  For every `N, k` and Borel `B`,
`E_{gin N}[(ξ(B))_k] = ∫⁻_{B^k} ofReal (det [K_N(p_i,p_j)]).re dp`. -/
theorem lintegral_facCount_gin (N k : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    ∫⁻ ξ, facCount k B ξ ∂(gin N : Measure Conf) =
      ∫⁻ p in Set.univ.pi (fun _ : Fin k => B),
        ENNReal.ofReal (Matrix.of fun i j => Kfin N (p i) (p j)).det.re := by
  rw [gin_toMeasure, lintegral_map (measurable_facCount k hB) (measurable_ofTuple N)]
  simp_rw [facCount_ofTuple k hB]
  by_cases hk : k ≤ N
  · rw [orderedSum_prodF_eq hk (measurable_one.indicator hB),
      ← lintegral_indicator (measurableSet_pi_ball hB)]
    refine lintegral_congr fun p => ?_
    rw [prod_indicator_eq, GaudinGeneral.rhoK_eq_det_Kfin, Nat.add_sub_cancel' hk]
    by_cases hp : p ∈ Set.univ.pi fun _ : Fin k => B
    · simp [indicator_of_mem hp]
    · simp [indicator_of_notMem hp]
  · push Not at hk
    simp only [orderedSum_eq_zero_of_lt hk, lintegral_zero]
    symm
    have h0 : ∀ p : Fin k → ℂ,
        ENNReal.ofReal (Matrix.of fun i j => Kfin N (p i) (p j)).det.re = 0 := fun p => by
      rw [det_Kfin_eq_zero_of_lt hk]; simp
    simp [h0]

/-- The Hadamard bound integrated over `B^k`. -/
theorem setLIntegral_det_Kfin_le (N k : ℕ) (B : Set ℂ) :
    ∫⁻ p in Set.univ.pi (fun _ : Fin k => B),
        ENNReal.ofReal (Matrix.of fun i j => Kfin N (p i) (p j)).det.re ≤
      ENNReal.ofReal Real.pi⁻¹ ^ k * volume B ^ k := by
  calc _ ≤ ∫⁻ _ in Set.univ.pi (fun _ : Fin k => B), ENNReal.ofReal Real.pi⁻¹ ^ k := by
        refine lintegral_mono fun p => ?_
        rw [← ENNReal.ofReal_pow (inv_nonneg.2 Real.pi_pos.le)]
        exact ENNReal.ofReal_le_ofReal (det_Kfin_le N k p).2
    _ = _ := by
      rw [setLIntegral_const, volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `vol(B(c,r)) = π r²` combined with `π^{-1}`. -/
lemma ofReal_pi_inv_pow_mul_volume_ball (k : ℕ) (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal Real.pi⁻¹ ^ k * volume (Metric.ball c r) ^ k = ENNReal.ofReal ((r ^ 2) ^ k) := by
  rw [← mul_pow, Complex.volume_ball, ← ENNReal.ofReal_pow hr, mul_left_comm,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
    inv_mul_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_pow (sq_nonneg r)]

/-- **Uniform bound (deliverable 1).**  `E_{gin N}[(ξ(B(c,r)))_k] ≤ (r²)^k` for all `N`. -/
theorem lintegral_facCount_ball_gin_le (N k : ℕ) (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ ξ, facCount k (Metric.ball c r) ξ ∂(gin N : Measure Conf) ≤ ENNReal.ofReal ((r ^ 2) ^ k) := by
  rw [lintegral_facCount_gin N k measurableSet_ball, ← ofReal_pi_inv_pow_mul_volume_ball k c hr]
  exact setLIntegral_det_Kfin_le N k _

lemma det_Kfin_re_nonneg (N k : ℕ) (p : Fin k → ℂ) :
    0 ≤ (Matrix.of fun i j => Kfin N (p i) (p j)).det.re :=
  (Complex.le_def.1 (det_Kfin_le N k p).1).1

lemma det_Kinf_re_nonneg (k : ℕ) (p : Fin k → ℂ) :
    0 ≤ (Matrix.of fun i j => Kinf (p i) (p j)).det.re :=
  (Complex.le_def.1 (det_Kinf_le k p).1).1

/-- **Finite factorial moments, real form.**  For bounded Borel `B`,
`E_{gin N}[(ξ(B))_k] = ∫_{B^k} (det [K_N(p_i,p_j)]).re dp`. -/
theorem integral_facCount_gin (N k : ℕ) {B : Set ℂ} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) :
    ∫ ξ, (facCount k B ξ).toReal ∂(gin N : Measure Conf) =
      ∫ p in Set.univ.pi (fun _ : Fin k => B), (Matrix.of fun i j => Kfin N (p i) (p j)).det.re := by
  rw [integral_toReal (measurable_facCount k hB).aemeasurable
      (ae_of_all _ (facCount_lt_top k hB hb)), lintegral_facCount_gin N k hB,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (det_Kfin_re_nonneg N k))
      (Complex.continuous_re.comp (continuous_det_Kfin N k)).aestronglyMeasurable]

lemma lintegral_facCount_gin_ne_top (N k : ℕ) {B : Set ℂ} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) :
    ∫⁻ ξ, facCount k B ξ ∂(gin N : Measure Conf) ≠ ⊤ := by
  rw [lintegral_facCount_gin N k hB]
  refine ne_top_of_le_ne_top ?_ (setLIntegral_det_Kfin_le N k B)
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.pow_ne_top hb.measure_lt_top.ne)

lemma integrable_facCount_gin (N k : ℕ) {B : Set ℂ} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) :
    Integrable (fun ξ => (facCount k B ξ).toReal) (gin N : Measure Conf) :=
  integrable_toReal_of_lintegral_ne_top (measurable_facCount k hB).aemeasurable
    (lintegral_facCount_gin_ne_top N k hB hb)

/-! ## 2. Limit of the finite moments -/

/-- **Deliverable 2.**  `∫_{B^k} det K_N → ∫_{B^k} det K` for `vol B < ⊤`. -/
theorem tendsto_integral_det_Kfin (k : ℕ) {B : Set ℂ} (hB : volume B ≠ ⊤) :
    Tendsto (fun N => ∫ p in Set.univ.pi (fun _ : Fin k => B),
        (Matrix.of fun i j => Kfin N (p i) (p j)).det.re) atTop
      (𝓝 (∫ p in Set.univ.pi (fun _ : Fin k => B),
        (Matrix.of fun i j => Kinf (p i) (p j)).det.re)) := by
  have hfin : volume (Set.univ.pi fun _ : Fin k => B) ≠ ⊤ := by
    rw [volume_pi_pi, Finset.prod_const]
    exact ENNReal.pow_ne_top hB
  refine tendsto_integral_of_dominated_convergence (fun _ => Real.pi⁻¹ ^ k) (fun N => ?_)
    (integrableOn_const hfin) (fun N => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
  · exact (Complex.continuous_re.comp (continuous_det_Kfin N k)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (det_Kfin_re_nonneg N k p)]
    exact (det_Kfin_le N k p).2
  · have hT : Tendsto (fun N => (Matrix.of fun i j => Kfin N (p i) (p j)))
        atTop (𝓝 (Matrix.of fun i j => Kinf (p i) (p j))) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => Kfin_tendsto (p i) (p j)
    have hdet : Continuous (fun M : Matrix (Fin k) (Fin k) ℂ => M.det.re) :=
      Complex.continuous_re.comp continuous_id.matrix_det
    exact (hdet.tendsto _).comp hT


/-! ## 4. Mixed factorial moments of disjoint families (Determine vocabulary) -/

open Ginibre.Limit.Determine

section Box

variable {m : ℕ}

/-- The enumeration of `Σ i, Fin (k i)` used by `determinantBoxMoment`. -/
def boxEquiv (k : Fin m → ℕ) : Fin (Fintype.card (Σ i, Fin (k i))) ≃ (Σ i, Fin (k i)) :=
  (Fintype.equivFin (Σ i, Fin (k i))).symm

/-- The windows of `determinantBoxMoment B k`: coordinate `j` of the ordered tuple lies in
`B (e j).1`, `e = (Fintype.equivFin _).symm`. -/
def boxSets (B : Fin m → Set ℂ) (k : Fin m → ℕ) :
    Fin (Fintype.card (Σ i, Fin (k i))) → Set ℂ :=
  fun j => B (boxEquiv k j).1

lemma determinantBoxMoment_eq (B : Fin m → Set ℂ) (k : Fin m → ℕ) :
    determinantBoxMoment B k = ∫⁻ z in Set.pi univ (boxSets B k),
      ENNReal.ofReal (Matrix.of fun i j => Kinf (z i) (z j)).det.re := rfl

/-- The finite analogue of `determinantBoxMoment` with the kernel `K_N`. -/
def finBoxMoment (N : ℕ) (B : Fin m → Set ℂ) (k : Fin m → ℕ) : ℝ≥0∞ :=
  ∫⁻ z in Set.pi univ (boxSets B k), ENNReal.ofReal (Matrix.of fun i j => Kfin N (z i) (z j)).det.re

/-- The count vector `(ξ(B_i))_i`. -/
def cntVec (B : Fin m → Set ℂ) (ξ : Conf) : Fin m → ℕ := fun i => countNat (B i) ξ

lemma measurable_cntVec {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) :
    Measurable (cntVec B) :=
  measurable_pi_iff.mpr fun i => measurable_countNat (hB i)

lemma factorialMoment_jointCountLaw (P : Measure Conf) {B : Fin m → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) (k : Fin m → ℕ) :
    factorialMoment (jointCountLaw P B) k =
      ∫⁻ ξ, ENNReal.ofReal (factorialMonomial k (cntVec B ξ)) ∂P := by
  unfold factorialMoment jointCountLaw
  exact lintegral_map (measurable_of_countable _) (measurable_cntVec hB)

lemma factorialMonomial_nonneg' (k x : Fin m → ℕ) : 0 ≤ factorialMonomial k x :=
  Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _

lemma countNat_ofTuple {N : ℕ} {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    (x : Fin N → ℂ) [DecidablePred fun l => x l ∈ B] :
    countNat B (ofTuple x) = (Finset.univ.filter fun l => x l ∈ B).card := by
  have h := countNat_cast hB hb (ofTuple x)
  rw [ofTuple_toMeasure] at h
  classical
  have h2 := conf_apply_eq_card x hB
  rw [h2] at h
  have := Nat.cast_injective (R := ℝ≥0∞) h
  rw [this]
  congr

open Classical in
/-- **Combinatorics.**  Ordered distinct label tuples with coordinate `j` in `boxSets B k j` are
counted by `Π_i (n_i)_{k_i}`, `n_i = #{l | x_l ∈ B_i}`, for pairwise disjoint `B_i`. -/
lemma orderedSum_box_eq {N : ℕ} {B : Fin m → Set ℂ} (hd : Pairwise (Disjoint on B))
    (k : Fin m → ℕ) (x : Fin N → ℂ) :
    orderedSum (fun q => (Set.pi univ (boxSets B k)).indicator 1 q.1) x =
      ∏ i, ((Finset.univ.filter fun l => x l ∈ B i).card.descFactorial (k i) : ℝ≥0∞) := by
  set K := Fintype.card (Σ i, Fin (k i))
  set e : Fin K ≃ (Σ i, Fin (k i)) := boxEquiv k with he
  have hterm (ι : Fin K ↪ Fin N) :
      (Set.pi univ (boxSets B k)).indicator (1 : (Fin K → ℂ) → ℝ≥0∞) (x ∘ ι) =
        if ∀ j, x (ι j) ∈ B (e j).1 then 1 else 0 := by
    by_cases h : ∀ j, x (ι j) ∈ B (e j).1
    · rw [if_pos h, indicator_of_mem]; · rfl
      exact fun j _ => by change x (ι j) ∈ B (e j).1; exact h j
    · rw [if_neg h, indicator_of_notMem]
      exact fun hm => h fun j => by have := hm j (mem_univ j); change x (ι j) ∈ B (e j).1 at this; exact this
  simp only [orderedSum, hterm]
  rw [Finset.sum_boole]
  have hc : (Finset.univ.filter fun ι : Fin K ↪ Fin N => ∀ j, x (ι j) ∈ B (e j).1).card =
      Fintype.card {ι : Fin K ↪ Fin N // ∀ j, x (ι j) ∈ B (e j).1} := (Fintype.card_subtype _).symm
  -- injectivity of the inverse map uses disjointness
  have hinj (f : (i : Fin m) → (Fin (k i) ↪ {l : Fin N // x l ∈ B i}))
      (a b : Σ i, Fin (k i)) (h : (f a.1 a.2).1 = (f b.1 b.2).1) : a = b := by
    obtain ⟨i, α⟩ := a
    obtain ⟨i', β⟩ := b
    have hii : i = i' := by
      by_contra hne
      have h1 := (f i α).2
      have h2 := (f i' β).2
      simp only at h
      rw [h] at h1
      exact Set.disjoint_left.1 (hd hne) h1 h2
    subst hii
    have : f i α = f i β := Subtype.ext h
    rw [(f i).injective this]
  let E : {ι : Fin K ↪ Fin N // ∀ j, x (ι j) ∈ B (e j).1} ≃
      ((i : Fin m) → (Fin (k i) ↪ {l : Fin N // x l ∈ B i})) :=
    { toFun := fun ι i => ⟨fun a => ⟨ι.1 (e.symm ⟨i, a⟩), by
          have := ι.2 (e.symm ⟨i, a⟩); simpa using this⟩,
        fun a b h => by
          have := ι.1.injective (congrArg Subtype.val h)
          simpa using e.symm.injective this⟩
      invFun := fun f => ⟨⟨fun j => (f (e j).1 (e j).2).1,
          fun j j' h => e.injective (hinj f _ _ h)⟩, fun j => (f (e j).1 (e j).2).2⟩
      left_inv := fun ι => by
        apply Subtype.ext; ext j
        change (ι.1 (e.symm ⟨(e j).1, (e j).2⟩) : ℕ) = ι.1 j
        rw [Sigma.eta, Equiv.symm_apply_apply]
      right_inv := fun f => by
        funext i; ext a
        change ((f (e (e.symm ⟨i, a⟩)).1 (e (e.symm ⟨i, a⟩)).2 : Fin N) : ℕ) = ((f i a : Fin N) : ℕ)
        have key : ∀ c : Σ i, Fin (k i), c = ⟨i, a⟩ → (f c.1 c.2 : Fin N) = (f i a : Fin N) := by
          rintro _ rfl; rfl
        rw [key _ (e.apply_symm_apply _)] }
  rw [hc, Fintype.card_congr E, Fintype.card_pi, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype]

/-- Campbell for a function of the marks only. -/
lemma lintegral_orderedSum_fst {N K : ℕ} (hK : K ≤ N) {g : (Fin K → ℂ) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, orderedSum (fun q => g q.1) x ∂finLaw N = ∫⁻ p, rhoK K (N - K) p * g p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [campbell_iterated K n (F := fun q => g q.1) (hg.comp measurable_fst), Nat.add_sub_cancel_left]
  refine lintegral_congr fun p => ?_
  have hmc : Measurable fun ζ : Fin n → ℂ => campbellDensity K n (p, ζ) :=
    (measurable_campbellDensity K n).comp measurable_prodMk_left
  dsimp only
  rw [lintegral_const_mul _ hmc, rhoK, mul_comm]

/-- **Finite mixed factorial moments.**  For pairwise disjoint bounded Borel `B_i`,
`E_{gin N}[Π_i (ξ(B_i))_{k_i}] = ∫⁻_{Π boxSets} ofReal (det [K_N(z_a,z_b)]).re`. -/
theorem factorialMoment_gin (N : ℕ) {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i))
    (hb : ∀ i, Bornology.IsBounded (B i)) (hd : Pairwise (Disjoint on B)) (k : Fin m → ℕ) :
    factorialMoment (jointCountLaw (gin N : Measure Conf) B) k = finBoxMoment N B k := by
  have hS : MeasurableSet (Set.pi univ (boxSets B k)) :=
    MeasurableSet.univ_pi fun j => hB _
  rw [factorialMoment_jointCountLaw _ hB, gin_toMeasure,
    lintegral_map (f := fun ξ => ENNReal.ofReal (factorialMonomial k (cntVec B ξ)))
      ((measurable_of_countable (fun x => ENNReal.ofReal (factorialMonomial k x))).comp
        (measurable_cntVec hB)) (measurable_ofTuple N)]
  have hpt (x : Fin N → ℂ) : ENNReal.ofReal (factorialMonomial k (cntVec B (ofTuple x))) =
      orderedSum (fun q => (Set.pi univ (boxSets B k)).indicator 1 q.1) x := by
    classical
    rw [orderedSum_box_eq hd k x, factorialMonomial, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => Nat.cast_nonneg _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_natCast, cntVec, countNat_ofTuple (hB i) (hb i)]
  simp_rw [hpt]
  unfold finBoxMoment
  by_cases hK : Fintype.card (Σ i, Fin (k i)) ≤ N
  · rw [lintegral_orderedSum_fst hK (measurable_one.indicator hS), ← lintegral_indicator hS]
    refine lintegral_congr fun p => ?_
    rw [GaudinGeneral.rhoK_eq_det_Kfin, Nat.add_sub_cancel' hK]
    by_cases hp : p ∈ Set.pi univ (boxSets B k)
    · simp [indicator_of_mem hp]
    · simp [indicator_of_notMem hp]
  · push Not at hK
    simp only [orderedSum_eq_zero_of_lt hK, lintegral_zero]
    have h0 : ∀ p : Fin (Fintype.card (Σ i, Fin (k i))) → ℂ,
        ENNReal.ofReal (Matrix.of fun i j => Kfin N (p i) (p j)).det.re = 0 := fun p => by
      rw [det_Kfin_eq_zero_of_lt hK]; simp
    simp [h0]

/-- Uniform-in-`N` bound for the finite box moments. -/
theorem finBoxMoment_le (N : ℕ) (B : Fin m → Set ℂ) (k : Fin m → ℕ) :
    finBoxMoment N B k ≤ ∏ j, ENNReal.ofReal Real.pi⁻¹ * volume (boxSets B k j) := by
  unfold finBoxMoment
  calc _ ≤ ∫⁻ _ in Set.pi univ (boxSets B k),
        ENNReal.ofReal (Real.pi⁻¹ ^ Fintype.card (Σ i, Fin (k i))) :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (det_Kfin_le N _ z).2
    _ = _ := by
      rw [setLIntegral_const, volume_pi_pi, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (inv_nonneg.mpr Real.pi_pos.le)]

lemma boxBound_ne_top {B : Fin m → Set ℂ} (hb : ∀ i, Bornology.IsBounded (B i))
    (k : Fin m → ℕ) : ∏ j, ENNReal.ofReal Real.pi⁻¹ * volume (boxSets B k j) ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (hb _).measure_lt_top.ne

/-- **Limit of the finite box moments.**  `finBoxMoment N B k → determinantBoxMoment B k`. -/
theorem tendsto_finBoxMoment {B : Fin m → Set ℂ} (hb : ∀ i, Bornology.IsBounded (B i))
    (k : Fin m → ℕ) :
    Tendsto (fun N => finBoxMoment N B k) atTop (𝓝 (determinantBoxMoment B k)) := by
  set K := Fintype.card (Σ i, Fin (k i))
  rw [determinantBoxMoment_eq]
  have hfin : volume (Set.pi univ (boxSets B k)) ≠ ⊤ := by
    rw [volume_pi_pi]
    exact ENNReal.prod_ne_top fun j _ => (hb _).measure_lt_top.ne
  refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal (Real.pi⁻¹ ^ K))
    (fun N => (Complex.continuous_re.comp (continuous_det_Kfin N K)).measurable.ennreal_ofReal)
    (fun N => ae_of_all _ fun z => ENNReal.ofReal_le_ofReal (det_Kfin_le N K z).2) ?_
    (ae_of_all _ fun z => ?_)
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  · have hT : Tendsto (fun N => (Matrix.of fun i j => Kfin N (z i) (z j)))
        atTop (𝓝 (Matrix.of fun i j => Kinf (z i) (z j))) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => Kfin_tendsto (z i) (z j)
    have hdet : Continuous (fun M : Matrix (Fin K) (Fin K) ℂ => ENNReal.ofReal M.det.re) :=
      ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp continuous_id.matrix_det)
    exact (hdet.tendsto _).comp hT

end Box

/-! ## 5. Weak limits: local constancy, boundary-null sets, intensity -/

/-- **Local constancy of counts at null-frontier windows.**  If `B` is bounded Borel and
`ξ(∂B) = 0`, then `η(B) = ξ(B)` for all `η` near `ξ`. -/
theorem eventually_count_eq_of_frontier (ξ : Conf) {B : Set ℂ}
    (hb : Bornology.IsBounded B) (hS : ξ.toMeasure (frontier B) = 0) :
    ∀ᶠ η in 𝓝 ξ, η.toMeasure B = ξ.toMeasure B := by
  set K := closure B
  set U := interior B
  have hKc : IsCompact K := hb.isCompact_closure
  have hKb : Bornology.IsBounded K := hb.closure
  have hUb : Bornology.IsBounded U := hb.subset interior_subset
  obtain ⟨n, hn⟩ := ξ.count_nat K isClosed_closure.measurableSet hKb
  have hUn : ξ.toMeasure U = n := by
    refine le_antisymm (hn ▸ measure_mono interior_subset_closure) ?_
    calc (n : ℝ≥0∞) = ξ.toMeasure K := hn.symm
      _ ≤ ξ.toMeasure (U ∪ frontier B) := measure_mono fun z hz => by
          by_cases hzU : z ∈ U
          · exact Or.inl hzU
          · exact Or.inr ⟨hz, hzU⟩
      _ ≤ ξ.toMeasure U + ξ.toMeasure (frontier B) := measure_union_le _ _
      _ = ξ.toMeasure U := by rw [hS, add_zero]
  have hBn : ξ.toMeasure B = n :=
    le_antisymm (hn ▸ measure_mono subset_closure) (hUn ▸ measure_mono interior_subset)
  -- upper bound on the closure
  have hthick : Tendsto (fun δ => ξ.toMeasure (Metric.thickening δ K)) (𝓝[>] 0) (𝓝 (n : ℝ≥0∞)) := by
    rw [← hn]
    exact tendsto_measure_thickening_of_isClosed
      ⟨1, one_pos, (ξ.lt_top_of_bounded hKb.thickening).ne⟩ isClosed_closure
  obtain ⟨δ, hδ, hδ0⟩ := ((hthick.eventually (Iio_mem_nhds (ENNReal.natCast_lt_top n |>.trans_le'
    le_rfl |> fun _ => (show (n : ℝ≥0∞) < n + 1 from ENNReal.lt_add_right
      (ENNReal.natCast_ne_top n) one_ne_zero)))).and self_mem_nhdsWithin).exists
  set V := Metric.thickening δ K
  have hVo : IsOpen V := Metric.isOpen_thickening
  have hKV : K ⊆ V := Metric.self_subset_thickening hδ0 K
  obtain ⟨f, f1, f0, fI⟩ := exists_cc_between hKc hVo hKV
  have hVn : ξ.toMeasure V ≤ n := by
    obtain ⟨j, hj⟩ := ξ.count_nat V hVo.measurableSet hKb.thickening
    rw [hj] at hδ ⊢
    have : (j : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast hδ
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hξf : ξ.stat f < n + 1 := by
    have h1 := stat_le_measure ξ hVo.measurableSet fI f0 (ξ.lt_top_of_bounded hKb.thickening).ne
    have h2 : (ξ.toMeasure V).toReal ≤ n := by
      simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) hVn
    linarith
  have hup := (continuous_stat f).continuousAt.eventually (gt_mem_nhds hξf)
  -- lower bound on the interior
  have hlow : ∀ᶠ η in 𝓝 ξ, (n : ℝ≥0∞) ≤ η.toMeasure U := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact Eventually.of_forall fun η => by rw [h0]; simp
    · have hlt : ((n - 1 : ℕ) : ℝ≥0∞) < ξ.toMeasure U := by
        rw [hUn]; exact_mod_cast Nat.sub_lt hpos one_pos
      filter_upwards [lowerSemicontinuous_count_open isOpen_interior ξ _ hlt] with η hη
      obtain ⟨j, hj⟩ := η.count_nat U isOpen_interior.measurableSet hUb
      rw [hj] at hη ⊢
      have : n - 1 < j := by exact_mod_cast hη
      exact_mod_cast (show n ≤ j by omega)
  filter_upwards [hup, hlow] with η hηf hηU
  rw [hBn]
  refine le_antisymm ?_ (hηU.trans (measure_mono interior_subset))
  obtain ⟨j, hj⟩ := η.count_nat K isClosed_closure.measurableSet hKb
  have h1 := measure_le_stat η hKc fI f1
  rw [hj, ENNReal.toReal_natCast] at h1
  have : j ≤ n := by
    have : (j : ℝ) < n + 1 := lt_of_le_of_lt h1 hηf
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  calc η.toMeasure B ≤ η.toMeasure K := measure_mono subset_closure
    _ = j := hj
    _ ≤ n := by exact_mod_cast this

section Limit

variable {s : ℕ → ℕ} {μ : ProbabilityMeasure Conf}

lemma lintegral_count_gin_le (N : ℕ) {U : Set ℂ} (hU : MeasurableSet U) :
    ∫⁻ ξ, ξ.toMeasure U ∂(gin N : Measure Conf) ≤ ENNReal.ofReal Real.pi⁻¹ * volume U := by
  rw [lintegral_count_gin N hU]
  calc ∫⁻ z in U, ENNReal.ofReal (Kfin N z z).re ≤ ∫⁻ _ in U, ENNReal.ofReal Real.pi⁻¹ :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (Kfin_diag_re_le N z)
    _ = _ := by rw [setLIntegral_const]

/-- **Boundary-null property of weak limit points (proved).**  If `gin (s n) → μ` and `S` is a
closed bounded set of zero area, then `μ`-a.s. `ξ(S) = 0`. -/
theorem ae_null_of_tendsto (hμ : Tendsto (fun n => gin (s n)) atTop (𝓝 μ)) {S : Set ℂ}
    (hSc : IsClosed S) (hSb : Bornology.IsBounded S) (hS0 : volume S = 0) :
    ∀ᵐ ξ ∂(μ : Measure Conf), ξ.toMeasure S = 0 := by
  set bad : Set Conf := {ξ | ξ.toMeasure S ≠ 0}
  have key : ∀ ε > 0, (μ : Measure Conf) bad ≤
      ENNReal.ofReal Real.pi⁻¹ * volume (Metric.thickening ε S) := by
    intro ε hε
    set U := Metric.thickening ε S
    have hUo : IsOpen U := Metric.isOpen_thickening
    have hUb : Bornology.IsBounded U := hSb.thickening
    set G : Set Conf := (fun ξ : Conf => ξ.toMeasure U) ⁻¹' Set.Ioi 0
    have hGo : IsOpen G := (lowerSemicontinuous_count_open hUo).isOpen_preimage 0
    have hbadG : bad ⊆ G := fun ξ hξ => by
      have : ξ.toMeasure S ≤ ξ.toMeasure U := measure_mono (Metric.self_subset_thickening hε S)
      exact pos_iff_ne_zero.2 fun h0 => hξ (le_antisymm (this.trans h0.le) bot_le)
    have hGn : ∀ N, (gin N : Measure Conf) G ≤ ENNReal.ofReal Real.pi⁻¹ * volume U := by
      intro N
      calc (gin N : Measure Conf) G ≤ (gin N : Measure Conf) {ξ | 1 ≤ ξ.toMeasure U} := by
            refine measure_mono fun ξ hξ => ?_
            obtain ⟨j, hj⟩ := ξ.count_nat U hUo.measurableSet hUb
            change 0 < ξ.toMeasure U at hξ
            change 1 ≤ ξ.toMeasure U
            rw [hj] at hξ ⊢
            have : 0 < j := by exact_mod_cast hξ
            exact_mod_cast this
        _ = 1 * (gin N : Measure Conf) {ξ | 1 ≤ ξ.toMeasure U} := (one_mul _).symm
        _ ≤ ∫⁻ ξ, ξ.toMeasure U ∂(gin N : Measure Conf) :=
            mul_meas_ge_le_lintegral (measurable_count hUo.measurableSet) _
        _ ≤ _ := lintegral_count_gin_le N hUo.measurableSet
    calc (μ : Measure Conf) bad ≤ (μ : Measure Conf) G := measure_mono hbadG
      _ ≤ liminf (fun n => (gin (s n) : Measure Conf) G) atTop :=
          ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hGo
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun n => hGn (s n))
  have hlim : Tendsto (fun ε => ENNReal.ofReal Real.pi⁻¹ * volume (Metric.thickening ε S))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal Real.pi⁻¹ * volume S)) :=
    ENNReal.Tendsto.const_mul (tendsto_measure_thickening_of_isClosed
      ⟨1, one_pos, hSb.thickening.measure_lt_top.ne⟩ hSc) (Or.inr ENNReal.ofReal_ne_top)
  rw [hS0, mul_zero] at hlim
  have h0 : (μ : Measure Conf) bad ≤ 0 :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)
  rw [ae_iff]
  simpa [bad] using le_antisymm h0 bot_le

/-- Frontier version. -/
theorem ae_frontier_null_of_tendsto (hμ : Tendsto (fun n => gin (s n)) atTop (𝓝 μ))
    {B : Set ℂ} (hb : Bornology.IsBounded B) (hfr : volume (frontier B) = 0) :
    ∀ᵐ ξ ∂(μ : Measure Conf), ξ.toMeasure (frontier B) = 0 :=
  ae_null_of_tendsto hμ isClosed_frontier (hb.closure.subset frontier_subset_closure) hfr

/-- The circle `∂B(c,r)` carries no point, `μ`-a.s. -/
theorem ae_sphere_null_of_tendsto (hμ : Tendsto (fun n => gin (s n)) atTop (𝓝 μ)) (c : ℂ)
    (r : ℝ) : ∀ᵐ ξ ∂(μ : Measure Conf), ξ.toMeasure (Metric.sphere c r) = 0 :=
  ae_null_of_tendsto hμ Metric.isClosed_sphere Metric.isBounded_sphere
    (Measure.addHaar_sphere volume c r)

/-- Balls have null frontier, so `factorialMoment_of_tendsto` applies to disjoint balls. -/
theorem volume_frontier_ball (c : ℂ) (r : ℝ) : volume (frontier (Metric.ball c r)) = 0 :=
  measure_mono_null Metric.frontier_ball_subset_sphere (Measure.addHaar_sphere volume c r)

lemma tsum_lt_indicator (n : ℕ) :
    ∑' j : ℕ, (if (j : ℝ≥0∞) < n then (1 : ℝ≥0∞) else 0) = n := by
  rw [tsum_eq_sum (s := Finset.range n) (fun j hj => if_neg (by
    simp only [Finset.mem_range, not_lt] at hj; exact_mod_cast not_lt.2 hj))]
  rw [Finset.sum_congr rfl fun j hj => if_pos (by
    simp only [Finset.mem_range] at hj; exact_mod_cast hj)]
  simp

lemma lintegral_count_eq_tsum (ν : Measure Conf) {U : Set ℂ} (hU : MeasurableSet U)
    (hb : Bornology.IsBounded U) :
    ∫⁻ ξ, ξ.toMeasure U ∂ν = ∑' j : ℕ, ν {ξ | (j : ℝ≥0∞) < ξ.toMeasure U} := by
  have hpt : ∀ ξ : Conf, ξ.toMeasure U =
      ∑' j : ℕ, {ξ : Conf | (j : ℝ≥0∞) < ξ.toMeasure U}.indicator 1 ξ := by
    intro ξ
    obtain ⟨n, hn⟩ := ξ.count_nat U hU hb
    rw [hn, ← tsum_lt_indicator n]
    refine tsum_congr fun j => ?_
    by_cases h : (j : ℝ≥0∞) < n
    · rw [if_pos h, indicator_of_mem (show ξ ∈ {ξ : Conf | (j : ℝ≥0∞) < ξ.toMeasure U} by
        simp [hn, h])]; rfl
    · rw [if_neg h, indicator_of_notMem (show ξ ∉ {ξ : Conf | (j : ℝ≥0∞) < ξ.toMeasure U} by
        simp [hn, h])]
  have hms : ∀ j : ℕ, MeasurableSet {ξ : Conf | (j : ℝ≥0∞) < ξ.toMeasure U} := fun j =>
    measurableSet_lt measurable_const (measurable_count hU)
  rw [lintegral_congr hpt, lintegral_tsum fun j => (measurable_one.indicator (hms j)).aemeasurable]
  exact tsum_congr fun j => lintegral_indicator_one (hms j)

/-- **Intensity bound for the limit, open windows.**  `E_μ[ξ(U)] ≤ π⁻¹ |U|` for bounded open `U`. -/
theorem lintegral_count_open_le_of_tendsto (hμ : Tendsto (fun n => gin (s n)) atTop (𝓝 μ))
    {U : Set ℂ} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) :
    ∫⁻ ξ, ξ.toMeasure U ∂(μ : Measure Conf) ≤ ENNReal.ofReal Real.pi⁻¹ * volume U := by
  have hopen : ∀ j : ℕ, IsOpen {ξ : Conf | (j : ℝ≥0∞) < ξ.toMeasure U} := fun j =>
    (lowerSemicontinuous_count_open hUo).isOpen_preimage _
  rw [lintegral_count_eq_tsum _ hUo.measurableSet hUb]
  calc ∑' j : ℕ, (μ : Measure Conf) {ξ | (j : ℝ≥0∞) < ξ.toMeasure U}
      ≤ ∑' j : ℕ, liminf (fun n => (gin (s n) : Measure Conf)
          {ξ | (j : ℝ≥0∞) < ξ.toMeasure U}) atTop :=
        ENNReal.tsum_le_tsum fun j =>
          ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ (hopen j)
    _ = ∫⁻ j : ℕ, liminf (fun n => (gin (s n) : Measure Conf)
          {ξ | (j : ℝ≥0∞) < ξ.toMeasure U}) atTop ∂Measure.count := (lintegral_count _).symm
    _ ≤ liminf (fun n => ∫⁻ j : ℕ, (gin (s n) : Measure Conf)
          {ξ | (j : ℝ≥0∞) < ξ.toMeasure U} ∂Measure.count) atTop :=
        lintegral_liminf_le' fun n => (measurable_of_countable _).aemeasurable
    _ = liminf (fun n => ∫⁻ ξ, ξ.toMeasure U ∂(gin (s n) : Measure Conf)) atTop := by
        congr 1; funext n
        rw [lintegral_count, lintegral_count_eq_tsum _ hUo.measurableSet hUb]
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun n =>
        lintegral_count_gin_le _ hUo.measurableSet)

/-- **Intensity bound for the limit.**  `E_μ[ξ(B)] ≤ π⁻¹ |B|` for every bounded Borel `B`. -/
theorem lintegral_count_le_of_tendsto (hμ : Tendsto (fun n => gin (s n)) atTop (𝓝 μ))
    {B : Set ℂ} (hb : Bornology.IsBounded B) :
    ∫⁻ ξ, ξ.toMeasure B ∂(μ : Measure Conf) ≤ ENNReal.ofReal Real.pi⁻¹ * volume B := by
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : ℂ)
  have := Measure.OuterRegular.smul (volume : Measure ℂ) (ENNReal.ofReal_ne_top (r := Real.pi⁻¹))
  have hν : ∀ A, (ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℂ)) A =
      ENNReal.ofReal Real.pi⁻¹ * volume A := fun A => by
    rw [Measure.smul_apply, smul_eq_mul]
  rw [← hν, Set.measure_eq_iInf_isOpen B]
  refine le_iInf fun V => le_iInf fun hBV => le_iInf fun hVo => ?_
  rw [hν]
  calc ∫⁻ ξ, ξ.toMeasure B ∂(μ : Measure Conf)
      ≤ ∫⁻ ξ, ξ.toMeasure (V ∩ Metric.ball 0 R) ∂(μ : Measure Conf) :=
        lintegral_mono fun ξ => measure_mono (subset_inter hBV hR)
    _ ≤ ENNReal.ofReal Real.pi⁻¹ * volume (V ∩ Metric.ball 0 R) :=
        lintegral_count_open_le_of_tendsto hμ (hVo.inter Metric.isOpen_ball)
          (Metric.isBounded_ball.subset inter_subset_right)
    _ ≤ _ := by gcongr; exact inter_subset_left

/-! ## 6. Mixed factorial moments of weak limits -/

section MainLimit

variable {m : ℕ}

/-- Truncation of the factorial monomial at count levels `T + k i`. -/
def truncFM (k : Fin m → ℕ) (T : ℕ) (x : Fin m → ℕ) : ℝ :=
  if ∀ i, x i ≤ T + k i then factorialMonomial k x else 0

lemma truncFM_nonneg (k : Fin m → ℕ) (T : ℕ) (x : Fin m → ℕ) : 0 ≤ truncFM k T x := by
  unfold truncFM; split_ifs
  · exact factorialMonomial_nonneg' k x
  · exact le_rfl

lemma truncFM_le (k : Fin m → ℕ) (T : ℕ) (x : Fin m → ℕ) :
    truncFM k T x ≤ factorialMonomial k x := by
  unfold truncFM; split_ifs
  · exact le_rfl
  · exact factorialMonomial_nonneg' k x

lemma abs_truncFM_le (k : Fin m → ℕ) (T : ℕ) (x : Fin m → ℕ) :
    |truncFM k T x| ≤ ∏ i, (((T + k i : ℕ) : ℝ) ^ k i) := by
  rw [abs_of_nonneg (truncFM_nonneg k T x)]
  unfold truncFM
  split_ifs with h
  · unfold factorialMonomial
    gcongr with i
    exact_mod_cast (Nat.descFactorial_le_pow (x i) (k i)).trans (Nat.pow_le_pow_left (h i) _)
  · exact Finset.prod_nonneg fun i _ => by positivity

lemma truncFM_mono (k : Fin m → ℕ) (x : Fin m → ℕ) : Monotone fun T => truncFM k T x := by
  intro T T' hT
  simp only [truncFM]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (fun i => (h1 i).trans (by omega)) h2
  · exact factorialMonomial_nonneg' k x
  · exact le_rfl

lemma factorialMonomial_update (k x : Fin m → ℕ) (i : Fin m) :
    factorialMonomial (Function.update k i (k i + 1)) x =
      factorialMonomial k x * ((x i - k i : ℕ) : ℝ) := by
  classical
  unfold factorialMonomial
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  rw [Function.update_self, Nat.descFactorial_succ, Nat.cast_mul]
  ring

lemma factorialMonomial_sub_truncFM_le (k : Fin m → ℕ) (T : ℕ) (x : Fin m → ℕ) :
    factorialMonomial k x - truncFM k T x ≤
      (∑ i, factorialMonomial (Function.update k i (k i + 1)) x) / (T + 1) := by
  unfold truncFM
  split_ifs with h
  · rw [sub_self]
    exact div_nonneg (Finset.sum_nonneg fun i _ => factorialMonomial_nonneg' _ x) (by positivity)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [sub_zero, le_div_iff₀ (by positivity)]
    calc factorialMonomial k x * (T + 1) ≤ factorialMonomial k x * ((x i - k i : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (factorialMonomial_nonneg' k x)
          have : T + 1 ≤ x i - k i := by omega
          exact_mod_cast this
      _ = factorialMonomial (Function.update k i (k i + 1)) x := (factorialMonomial_update k x i).symm
      _ ≤ _ := Finset.single_le_sum (f := fun i => factorialMonomial (Function.update k i (k i + 1)) x)
          (fun j _ => factorialMonomial_nonneg' _ x) (Finset.mem_univ i)

lemma integrable_and_integral_of_factorialMoment_ne_top {ν : Measure Conf} {B : Fin m → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) (k : Fin m → ℕ)
    (h : factorialMoment (jointCountLaw ν B) k ≠ ⊤) :
    Integrable (fun ξ => factorialMonomial k (cntVec B ξ)) ν ∧
      ∫ ξ, factorialMonomial k (cntVec B ξ) ∂ν = (factorialMoment (jointCountLaw ν B) k).toReal := by
  rw [factorialMoment_jointCountLaw ν hB] at h ⊢
  have hm : Measurable fun ξ => ENNReal.ofReal (factorialMonomial k (cntVec B ξ)) :=
    (measurable_of_countable (fun x => ENNReal.ofReal (factorialMonomial k x))).comp
      (measurable_cntVec hB)
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable h
  simp_rw [ENNReal.toReal_ofReal (factorialMonomial_nonneg' _ _)] at hi
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ξ => factorialMonomial_nonneg' _ _)
    hi.aestronglyMeasurable]

/-- A function of the count vector is continuous at configurations charging no frontier. -/
lemma continuousAt_comp_cntVec {β : Type*} [TopologicalSpace β] {B : Fin m → Set ℂ}
    (hb : ∀ i, Bornology.IsBounded (B i)) (Φ : (Fin m → ℕ) → β) (ξ : Conf)
    (hS : ∀ i, ξ.toMeasure (frontier (B i)) = 0) :
    ContinuousAt (fun η => Φ (cntVec B η)) ξ := by
  have hev : ∀ᶠ η in 𝓝 ξ, ∀ i, η.toMeasure (B i) = ξ.toMeasure (B i) :=
    eventually_all.2 fun i => eventually_count_eq_of_frontier ξ (hb i) (hS i)
  refine tendsto_const_nhds.congr' (hev.mono fun η hη => ?_)
  have : cntVec B η = cntVec B ξ := funext fun i => by simp only [cntVec, countNat, hη i]
  simp only [this]

variable {s : ℕ → ℕ} {μ : ProbabilityMeasure Conf}

/-- **Deliverable 3 (Determine vocabulary).**  If `s → ∞` and `gin (s n) → μ` weakly, then for
every finite pairwise-disjoint family of bounded Borel sets `B_i` whose frontiers have zero area,
and every `k`, `factorialMoment (jointCountLaw μ B) k = determinantBoxMoment B k`. -/
theorem factorialMoment_of_tendsto (hs : Tendsto s atTop atTop)
    (hμ : Tendsto (fun n => gin (s n)) atTop (𝓝 μ)) {B : Fin m → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) (hb : ∀ i, Bornology.IsBounded (B i))
    (hd : Pairwise (Disjoint on B)) (hfr : ∀ i, volume (frontier (B i)) = 0) (k : Fin m → ℕ) :
    factorialMoment (jointCountLaw (μ : Measure Conf) B) k = determinantBoxMoment B k := by
  set g : Conf → ℝ := fun ξ => factorialMonomial k (cntVec B ξ)
  set h : ℕ → Conf → ℝ := fun T ξ => truncFM k T (cntVec B ξ)
  have hDfin : determinantBoxMoment B k ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (determinantBoxMoment_le B hb k)
  set L := (determinantBoxMoment B k).toReal
  have hfinN (N : ℕ) (k' : Fin m → ℕ) :
      factorialMoment (jointCountLaw (gin N : Measure Conf) B) k' ≠ ⊤ := by
    rw [factorialMoment_gin N hB hb hd]
    exact ne_top_of_le_ne_top (boxBound_ne_top hb k') (finBoxMoment_le N B k')
  have hgN (N : ℕ) := integrable_and_integral_of_factorialMoment_ne_top hB k (hfinN N k)
  -- finite moments along the subsequence
  have ha : Tendsto (fun n => ∫ ξ, g ξ ∂(gin (s n) : Measure Conf)) atTop (𝓝 L) := by
    have : (fun n => ∫ ξ, g ξ ∂(gin (s n) : Measure Conf)) =
        fun n => (finBoxMoment (s n) B k).toReal := funext fun n => by
      rw [(hgN (s n)).2, factorialMoment_gin _ hB hb hd]
    rw [this]
    exact (ENNReal.tendsto_toReal hDfin).comp ((tendsto_finBoxMoment hb k).comp hs)
  -- the (k + e_i)-moments are uniformly bounded
  set C : ℝ := ∑ i, (∏ j, ENNReal.ofReal Real.pi⁻¹ *
    volume (boxSets B (Function.update k i (k i + 1)) j)).toReal
  have hC (N : ℕ) : ∫ ξ, (∑ i, factorialMonomial (Function.update k i (k i + 1)) (cntVec B ξ))
      ∂(gin N : Measure Conf) ≤ C := by
    have hi := fun i => integrable_and_integral_of_factorialMoment_ne_top hB
      (Function.update k i (k i + 1)) (hfinN N (Function.update k i (k i + 1)))
    rw [integral_finsetSum _ fun i _ => (hi i).1]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [(hi i).2, factorialMoment_gin N hB hb hd]
    exact ENNReal.toReal_mono (boxBound_ne_top hb _) (finBoxMoment_le N B _)
  have hhm (T : ℕ) : Measurable (h T) :=
    (measurable_of_countable (truncFM k T)).comp (measurable_cntVec hB)
  have hhint (ν : Measure Conf) [IsFiniteMeasure ν] (T : ℕ) : Integrable (h T) ν :=
    Integrable.of_bound (C := ∏ i, (((T + k i : ℕ) : ℝ) ^ k i)) (hhm T).aestronglyMeasurable
      (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact abs_truncFM_le k T _)
  -- portmanteau for the truncations
  have hI (T : ℕ) : Tendsto (fun n => ∫ ξ, h T ξ ∂(gin (s n) : Measure Conf)) atTop
      (𝓝 (∫ ξ, h T ξ ∂(μ : Measure Conf))) := by
    refine tendsto_integral_of_ae_continuous_prob hμ (hhm T) (fun ξ => abs_truncFM_le k T _) ?_
    have hae : ∀ᵐ ξ ∂(μ : Measure Conf), ∀ i, ξ.toMeasure (frontier (B i)) = 0 :=
      ae_all_iff.2 fun i => ae_frontier_null_of_tendsto hμ (hb i) (hfr i)
    filter_upwards [hae] with ξ hξ
    exact continuousAt_comp_cntVec hb (truncFM k T) ξ hξ
  set J : ℕ → ℝ := fun T => ∫ ξ, h T ξ ∂(μ : Measure Conf)
  have hJup (T : ℕ) : J T ≤ L :=
    le_of_tendsto_of_tendsto' (hI T) ha fun n =>
      integral_mono (hhint _ T) (hgN (s n)).1 fun ξ => truncFM_le k T _
  have hJlow (T : ℕ) : L - C / (T + 1) ≤ J T := by
    refine le_of_tendsto_of_tendsto' (ha.sub_const _) (hI T) fun n => ?_
    have h1 : ∫ ξ, g ξ ∂(gin (s n) : Measure Conf) - ∫ ξ, h T ξ ∂(gin (s n) : Measure Conf) ≤
        (∫ ξ, (∑ i, factorialMonomial (Function.update k i (k i + 1)) (cntVec B ξ))
          ∂(gin (s n) : Measure Conf)) / (T + 1) := by
      have hsum : Integrable (fun ξ => ∑ i, factorialMonomial (Function.update k i (k i + 1))
          (cntVec B ξ)) (gin (s n) : Measure Conf) :=
        integrable_finsetSum _ fun i _ => (integrable_and_integral_of_factorialMoment_ne_top hB
          (Function.update k i (k i + 1)) (hfinN _ _)).1
      rw [← integral_sub (hgN (s n)).1 (hhint _ T), ← integral_div]
      exact integral_mono ((hgN (s n)).1.sub (hhint _ T)) (hsum.div_const _)
        fun ξ => factorialMonomial_sub_truncFM_le k T _
    have h3 : (∫ ξ, (∑ i, factorialMonomial (Function.update k i (k i + 1)) (cntVec B ξ))
        ∂(gin (s n) : Measure Conf)) / (T + 1) ≤ C / (T + 1) :=
      div_le_div_of_nonneg_right (hC _) (by positivity)
    linarith
  have hJm : Monotone J := fun T T' hT =>
    integral_mono (hhint _ T) (hhint _ T') fun ξ => truncFM_mono k _ hT
  have hJ : Tendsto J atTop (𝓝 L) := by
    have hlow : Tendsto (fun T : ℕ => L - C / ((T : ℝ) + 1)) atTop (𝓝 L) := by
      have : Tendsto (fun T : ℕ => C / ((T : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
      simpa using tendsto_const_nhds.sub this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds hJlow hJup
  -- monotone convergence
  have hpt : ∀ ξ, ENNReal.ofReal (g ξ) = ⨆ T : ℕ, ENNReal.ofReal (h T ξ) := by
    intro ξ
    refine le_antisymm ?_ (iSup_le fun T => ENNReal.ofReal_le_ofReal (truncFM_le k T _))
    refine le_iSup_of_le (∑ i, cntVec B ξ i) (le_of_eq ?_)
    simp only [h, g, truncFM]
    rw [if_pos fun i => (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_add_right _ _)]
  have hint (T : ℕ) : ∫⁻ ξ, ENNReal.ofReal (h T ξ) ∂(μ : Measure Conf) = ENNReal.ofReal (J T) :=
    (ofReal_integral_eq_lintegral_ofReal (hhint _ T)
      (ae_of_all _ fun ξ => truncFM_nonneg k T _)).symm
  rw [factorialMoment_jointCountLaw _ hB, lintegral_congr hpt,
    lintegral_iSup (fun T => (hhm T).ennreal_ofReal)
      (fun T T' hT ξ => ENNReal.ofReal_le_ofReal (truncFM_mono k _ hT))]
  simp_rw [hint]
  rw [iSup_eq_of_tendsto (fun T T' hT => ENNReal.ofReal_le_ofReal (hJm hT))
    ((ENNReal.continuous_ofReal.tendsto L).comp hJ), ENNReal.ofReal_toReal hDfin]

end MainLimit

end Limit

end
end GinibreLimit.Moments
