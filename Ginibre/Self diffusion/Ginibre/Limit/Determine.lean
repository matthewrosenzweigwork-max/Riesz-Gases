import Ginibre.Finite.Kernel
import Ginibre.Conf.Space
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Kernel convergence and factorial-moment determination

These ingredients for the unmarked limit use the finite and infinite Ginibre kernels
and the configuration count σ-field.
-/

namespace Ginibre.Limit.Determine

open Filter MeasureTheory Set Topology Function Ginibre.Finite Ginibre.ConfSpace
open scoped ENNReal

noncomputable section

private def gaussianFactor (p : ℂ × ℂ) : ℂ :=
  ((Real.pi⁻¹ * Real.exp (-‖p.1‖ ^ 2 / 2) * Real.exp (-‖p.2‖ ^ 2 / 2) : ℝ) : ℂ)

private theorem norm_gaussianFactor_le (p : ℂ × ℂ) : ‖gaussianFactor p‖ ≤ Real.pi⁻¹ := by
  have h₁ : Real.exp (-‖p.1‖ ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖p.1‖])
  have h₂ : Real.exp (-‖p.2‖ ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖p.2‖])
  rw [gaussianFactor, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc Real.pi⁻¹ * Real.exp (-‖p.1‖ ^ 2 / 2) * Real.exp (-‖p.2‖ ^ 2 / 2)
    ≤ Real.pi⁻¹ * 1 * 1 := by gcongr
    _ = _ := by simp

private theorem continuous_Kinf : Continuous (fun p : ℂ × ℂ => Kinf p.1 p.2) := by
  have hc : Continuous (fun p : ℂ × ℂ => p.1 * (starRingEnd ℂ) p.2) :=
    continuous_fst.mul (Complex.continuous_conj.comp continuous_snd)
  have hg : Continuous gaussianFactor := by
    unfold gaussianFactor
    fun_prop
  exact hg.mul (Complex.continuous_exp.comp hc)

/-- Uniform convergence on each compact set in the two kernel variables. -/
theorem Kfin_tendstoUniformlyOn {S : Set (ℂ × ℂ)} (hS : IsCompact S) :
    TendstoUniformlyOn (fun N p => Kfin N p.1 p.2) (fun p => Kinf p.1 p.2) atTop S := by
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  let T := max R 0
  have hT : 0 ≤ T := le_max_right _ _
  have hzw (p : ℂ × ℂ) (hp : p ∈ S) : ‖p.1 * (starRingEnd ℂ) p.2‖ ≤ T ^ 2 := by
    have hn : ‖p‖ ≤ T := (hR p hp).trans (le_max_left _ _)
    rw [norm_mul, Complex.norm_conj, pow_two]
    exact mul_le_mul ((norm_fst_le p).trans hn) ((norm_snd_le p).trans hn) (norm_nonneg _) hT
  let f (j : ℕ) (p : ℂ × ℂ) :=
    gaussianFactor p * ((p.1 * (starRingEnd ℂ) p.2) ^ j / (j.factorial : ℂ))
  have hsum : Summable (fun j : ℕ => Real.pi⁻¹ * ((T ^ 2) ^ j / (j.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (T ^ 2)).mul_left _
  have hbound (j : ℕ) (p : ℂ × ℂ) (hp : p ∈ S) :
      ‖f j p‖ ≤ Real.pi⁻¹ * ((T ^ 2) ^ j / (j.factorial : ℝ)) := by
    dsimp only [f]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    gcongr
    · exact norm_gaussianFactor_le p
    · exact hzw p hp
  have h := tendstoUniformlyOn_tsum_nat hsum hbound
  have hpartial (N : ℕ) (p : ℂ × ℂ) : (∑ j ∈ Finset.range N, f j p) = Kfin N p.1 p.2 := by
    simp [f, Kfin, gaussianFactor, Finset.mul_sum]
  have hfull (p : ℂ × ℂ) : ∑' j, f j p = Kinf p.1 p.2 := by
    have hexp := NormedSpace.expSeries_div_hasSum_exp (p.1 * (starRingEnd ℂ) p.2)
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    exact (hexp.mul_left (gaussianFactor p)).tsum_eq
  simpa only [hpartial, hfull] using h

private theorem uniform_pi {ι α β : Type*} [Fintype ι] [PseudoMetricSpace β]
    {S : Set α} {F : ℕ → α → ι → β} {G : α → ι → β}
    (h : ∀ i, TendstoUniformlyOn (fun N x => F N x i) (fun x => G x i) atTop S) :
    TendstoUniformlyOn F G atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h' (i : ι) : ∀ᶠ N in atTop, ∀ x ∈ S, dist (G x i) (F N x i) < ε :=
    Metric.tendstoUniformlyOn_iff.mp (h i) ε hε
  filter_upwards [Filter.eventually_all.2 h'] with N hN
  exact fun x hx => (dist_pi_lt_iff hε).2 fun i => hN i x hx

private theorem continuous_comp_uniformlyOn {α β γ : Type*} [TopologicalSpace α]
    [NormedAddCommGroup β] [ProperSpace β] [UniformSpace γ] {S : Set α} (hS : IsCompact S)
    {F : ℕ → α → β} {G : α → β} (hG : Continuous G)
    (hlim : TendstoUniformlyOn F G atTop S) {g : β → γ} (hg : Continuous g) :
    TendstoUniformlyOn (fun N x => g (F N x)) (fun x => g (G x)) atTop S := by
  obtain ⟨R, hR⟩ := (hS.image hG).isBounded.exists_norm_le
  have hGb (x : α) (hx : x ∈ S) : G x ∈ Metric.closedBall (0 : β) (R + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR _ (mem_image_of_mem G hx)).trans (by linarith)
  have hFb : ∀ᶠ N in atTop, ∀ x ∈ S, F N x ∈ Metric.closedBall (0 : β) (R + 1) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim 1 one_pos] with N hN x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have ht := dist_triangle (F N x) (G x) 0
    rw [dist_comm (F N x) (G x)] at ht
    simp only [dist_zero_right] at ht
    linarith [hN x hx, hR _ (mem_image_of_mem G hx)]
  exact ((isCompact_closedBall (0 : β) (R + 1)).uniformContinuousOn_of_continuous hg.continuousOn)
    |>.comp_tendstoUniformlyOn_eventually hFb hGb hlim

private def pairOf {k : ℕ} (i j : Fin k) (x : Fin k → ℂ) : ℂ × ℂ := (x i, x j)

private theorem continuous_pairOf {k : ℕ} (i j : Fin k) : Continuous (pairOf i j) :=
  (continuous_apply i).prodMk (continuous_apply j)

private theorem matrix_tendstoUniformlyOn {k : ℕ} {S : Set (Fin k → ℂ)} (hS : IsCompact S) :
    TendstoUniformlyOn (β := Fin k → Fin k → ℂ)
      (fun N x i j => Kfin N (x i) (x j)) (fun x i j => Kinf (x i) (x j)) atTop S := by
  refine uniform_pi fun i => uniform_pi fun j => ?_
  exact ((Kfin_tendstoUniformlyOn (hS.image (continuous_pairOf i j))).comp (pairOf i j)).mono
    (fun _ hx => mem_image_of_mem (pairOf i j) hx)

private theorem continuous_Kinf_eval {k : ℕ} (i j : Fin k) :
    Continuous (fun x : Fin k → ℂ => Kinf (x i) (x j)) := by
  change Continuous ((fun p : ℂ × ℂ => Kinf p.1 p.2) ∘ pairOf i j)
  exact continuous_Kinf.comp (continuous_pairOf i j)

private theorem continuous_matrix_Kinf (k : ℕ) :
    Continuous (fun (x : Fin k → ℂ) (i j : Fin k) => Kinf (x i) (x j)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_Kinf_eval i j

/-- Uniform convergence of every fixed-order kernel determinant on compact tuple windows. -/
theorem det_Kfin_tendstoUniformlyOn (k : ℕ) {S : Set (Fin k → ℂ)} (hS : IsCompact S) :
    TendstoUniformlyOn
      (fun N x => (Matrix.of fun i j => Kfin N (x i) (x j)).det)
      (fun x => (Matrix.of fun i j => Kinf (x i) (x j)).det) atTop S := by
  have hdet : Continuous (fun M : Fin k → Fin k → ℂ => (Matrix.of M).det) := by
    change Continuous (fun M : Matrix (Fin k) (Fin k) ℂ => M.det)
    exact continuous_id.matrix_det
  exact continuous_comp_uniformlyOn hS (continuous_matrix_Kinf k)
    (matrix_tendstoUniformlyOn hS) hdet

/-- The integrated determinant bound on a product of Borel windows. -/
theorem det_Kinf_box_lintegral_le (k : ℕ) (B : Fin k → Set ℂ) :
    (∫⁻ z in Set.pi univ B, ENNReal.ofReal (Matrix.of fun i j => Kinf (z i) (z j)).det.re)
      ≤ ∏ i, (ENNReal.ofReal Real.pi⁻¹ * volume (B i)) := by
  calc
    _ ≤ ∫⁻ _ in Set.pi univ B, ENNReal.ofReal ((Real.pi⁻¹) ^ k) :=
      lintegral_mono fun z => ENNReal.ofReal_le_ofReal (det_Kinf_le k z).2
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, volume_pi_pi, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (inv_nonneg.mpr Real.pi_pos.le)]

/-- The ordered determinant integrated over a window repeated once per requested occurrence. -/
def determinantBoxMoment {m : ℕ} (B : Fin m → Set ℂ) (k : Fin m → ℕ) : ℝ≥0∞ :=
  let e : Fin (Fintype.card (Σ i, Fin (k i))) ≃ (Σ i, Fin (k i)) :=
    (Fintype.equivFin _).symm
  ∫⁻ z in Set.pi univ (fun j => B (e j).1),
    ENNReal.ofReal (Matrix.of fun i j => Kinf (z i) (z j)).det.re

/-- The mixed-moment growth scale supplied by the infinite Ginibre density. -/
theorem determinantBoxMoment_le {m : ℕ} (B : Fin m → Set ℂ)
    (hb : ∀ i, Bornology.IsBounded (B i)) (k : Fin m → ℕ) :
    determinantBoxMoment B k ≤ ENNReal.ofReal
      (∏ i, (Real.pi⁻¹ * (volume (B i)).toReal) ^ k i) := by
  classical
  let e : Fin (Fintype.card (Σ i, Fin (k i))) ≃ (Σ i, Fin (k i)) :=
    (Fintype.equivFin _).symm
  let f (i : Fin m) := ENNReal.ofReal Real.pi⁻¹ * volume (B i)
  calc
    determinantBoxMoment B k ≤ ∏ j, f (e j).1 :=
      det_Kinf_box_lintegral_le _ (fun j => B (e j).1)
    _ = ∏ j : (Σ i, Fin (k i)), f j.1 := Fintype.prod_equiv e _ _ fun _ => rfl
    _ = ∏ i, f i ^ k i := by
      rw [Fintype.prod_sigma]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = _ := by
      have hρ : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ => pow_nonneg
        (mul_nonneg hρ ENNReal.toReal_nonneg) _]
      refine Finset.prod_congr rfl fun i _ => ?_
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp (hb i)
      have hfin : volume (B i) ≠ ⊤ :=
        ((measure_mono hR).trans_lt (isCompact_closedBall (0 : ℂ) R).measure_lt_top).ne
      rw [ENNReal.ofReal_pow (mul_nonneg hρ ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul hρ, ENNReal.ofReal_toReal hfin]

/-- A mixed falling-factorial monomial on a finite vector of counts. -/
def factorialMonomial {m : ℕ} (k x : Fin m → ℕ) : ℝ :=
  ∏ i, (Nat.descFactorial (x i) (k i) : ℝ)

/-- Nonnegative mixed factorial moment of a count-vector law. -/
def factorialMoment {m : ℕ} (P : Measure (Fin m → ℕ)) (k : Fin m → ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (factorialMonomial k x) ∂P

private theorem factorialMonomial_nonneg {m : ℕ} (k x : Fin m → ℕ) :
    0 ≤ factorialMonomial k x := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _

private theorem summable_count_product {m : ℕ} (f : Fin m → ℕ → ℝ)
    (hf : ∀ i k, 0 ≤ f i k) (hs : ∀ i, Summable (f i)) :
    Summable (fun k : Fin m → ℕ => ∏ i, f i (k i)) := by
  classical
  refine summable_of_sum_le (c := ∏ i, ∑' k, f i k)
    (fun k => Finset.prod_nonneg fun i _ => hf i (k i)) fun s => ?_
  let t (i : Fin m) := s.image fun k => k i
  have hsub : s ⊆ Fintype.piFinset t := fun k hk =>
    Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hk
  calc (∑ k ∈ s, ∏ i, f i (k i)) ≤ ∑ k ∈ Fintype.piFinset t, ∏ i, f i (k i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => Finset.prod_nonneg fun i _ => hf i (k i)
    _ = ∏ i, ∑ k ∈ t i, f i k := (Finset.prod_univ_sum t f).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun k _ => hf i k)
      (fun i _ => (hs i).sum_le_tsum (t i) (fun k _ => hf i k))

private def inversionWeight {m : ℕ} (a k : Fin m → ℕ) : ℝ :=
  ∏ i, (-1 : ℝ) ^ k i / ((a i).factorial * (k i).factorial : ℝ)

private def inversionTerm {m : ℕ} (a k x : Fin m → ℕ) : ℝ :=
  inversionWeight a k * factorialMonomial (a + k) x

private theorem inversion_coordinate (n a k : ℕ) :
    ((-1 : ℝ) ^ k / (a.factorial * k.factorial : ℝ)) * (n.descFactorial (a + k) : ℝ) =
      (n.choose a : ℝ) * ((-1 : ℝ) ^ k * ((n - a).choose k : ℝ)) := by
  have h := Nat.descFactorial_mul_descFactorial (n := n) (Nat.le_add_right a k)
  rw [Nat.add_sub_cancel_left, Nat.descFactorial_eq_factorial_mul_choose n a,
    Nat.descFactorial_eq_factorial_mul_choose (n - a) k] at h
  rw [← h]
  push_cast
  have ha : (a.factorial : ℝ) ≠ 0 := by positivity
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private theorem sum_inversion_coordinate (n a : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      ((-1 : ℝ) ^ k / (a.factorial * k.factorial : ℝ)) * (n.descFactorial (a + k) : ℝ)) =
        if n = a then 1 else 0 := by
  simp_rw [inversion_coordinate, ← Finset.mul_sum]
  have hs : (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * ((n - a).choose k : ℝ)) =
      (0 : ℝ) ^ (n - a) := by
    calc (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * ((n - a).choose k : ℝ)) =
        ∑ k ∈ Finset.range ((n - a) + 1), (-1 : ℝ) ^ k * ((n - a).choose k : ℝ) := by
          symm
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.sub_le _ _))) ?_
          intro k _ hk
          have hlt : n - a < k := by simpa [Finset.mem_range] using hk
          simp [Nat.choose_eq_zero_of_lt hlt]
      _ = _ := by
        simpa only [one_pow, mul_one, neg_add_cancel] using (add_pow (-1 : ℝ) 1 (n - a)).symm
  rw [hs]
  rcases lt_trichotomy n a with h | rfl | h
  · simp [Nat.choose_eq_zero_of_lt h, h.ne]
  · simp
  · simp [h.ne', (Nat.ne_of_gt (Nat.sub_pos_of_lt h))]

private theorem pointwise_inversion {m : ℕ} (a x : Fin m → ℕ) :
    (∑' k : Fin m → ℕ, inversionTerm a k x) = if x = a then 1 else 0 := by
  classical
  let t (i : Fin m) := Finset.range (x i + 1)
  have hterm (k : Fin m → ℕ) : inversionTerm a k x =
      ∏ i, (((-1 : ℝ) ^ k i / ((a i).factorial * (k i).factorial : ℝ)) *
        (Nat.descFactorial (x i) (a i + k i) : ℝ)) := by
    simp only [inversionTerm, inversionWeight, factorialMonomial, Pi.add_apply, Finset.prod_mul_distrib]
  have hzero (k : Fin m → ℕ) (hk : k ∉ Fintype.piFinset t) : inversionTerm a k x = 0 := by
    have hex : ∃ i, k i ∉ t i := by simpa only [Fintype.mem_piFinset, not_forall] using hk
    obtain ⟨i, hi⟩ := hex
    have hlt : x i < a i + k i := by
      simp only [t, Finset.mem_range, not_lt] at hi
      omega
    rw [hterm]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Nat.descFactorial_of_lt hlt]
  let f (i : Fin m) (k : ℕ) : ℝ :=
    ((-1 : ℝ) ^ k / ((a i).factorial * k.factorial : ℝ)) *
      (Nat.descFactorial (x i) (a i + k) : ℝ)
  rw [tsum_eq_sum hzero]
  calc
    _ = ∑ k ∈ Fintype.piFinset t, ∏ i, f i (k i) :=
      Finset.sum_congr rfl fun k _ => hterm k
    _ = ∏ i, ∑ k ∈ t i, f i k := (Finset.prod_univ_sum t f).symm
    _ = _ := ?_
  simp_rw [t, f, sum_inversion_coordinate]
  by_cases h : x = a
  · simp [h]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ a i := by simpa only [funext_iff, not_forall] using h
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem integrable_factorialMonomial {m : ℕ} {P : Measure (Fin m → ℕ)} (k : Fin m → ℕ)
    (hP : factorialMoment P k < ⊤) : Integrable (factorialMonomial k) P := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_of_nonneg (factorialMonomial_nonneg k _)] using
    (show (∫⁻ x, ENNReal.ofReal (factorialMonomial k x) ∂P) < ⊤ from hP)

private theorem integral_factorialMonomial {m : ℕ} {P : Measure (Fin m → ℕ)} (k : Fin m → ℕ)
    (hi : Integrable (factorialMonomial k) P) :
    (∫ x, factorialMonomial k x ∂P) = (factorialMoment P k).toReal := by
  rw [factorialMoment, ← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (factorialMonomial_nonneg k)),
    ENNReal.toReal_ofReal (integral_nonneg (factorialMonomial_nonneg k))]

private theorem summable_integral_inversionTerm {m : ℕ} {P : Measure (Fin m → ℕ)}
    (a : Fin m → ℕ) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hP : ∀ k, factorialMoment P k ≤ ENNReal.ofReal (∏ i, C i ^ k i)) :
    Summable (fun k => ∫ x, ‖inversionTerm a k x‖ ∂P) := by
  let f (i : Fin m) (k : ℕ) := (C i ^ a i / (a i).factorial) * (C i ^ k / (k.factorial : ℝ))
  have hf (i : Fin m) (k : ℕ) : 0 ≤ f i k :=
    mul_nonneg (div_nonneg (pow_nonneg (hC i) _) (by positivity))
      (div_nonneg (pow_nonneg (hC i) _) (by positivity))
  have hs := summable_count_product f hf
    (fun i => (Real.summable_pow_div_factorial (C i)).mul_left _)
  refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
    (fun k => ?_) hs
  have hi := integrable_factorialMonomial (a + k) ((hP (a + k)).trans_lt ENNReal.ofReal_lt_top)
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hP (a + k))
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => pow_nonneg (hC i) _)] at hb
  simp only [inversionTerm, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (factorialMonomial_nonneg _ _), integral_const_mul, integral_factorialMonomial _ hi]
  refine (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans (le_of_eq ?_)
  rw [inversionWeight, Finset.abs_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, pow_add, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (by positivity : 0 ≤ ((a i).factorial * (k i).factorial : ℝ))]
  dsimp only [f]
  have ha : ((a i).factorial : ℝ) ≠ 0 := by positivity
  have hk : ((k i).factorial : ℝ) ≠ 0 := by positivity
  field_simp

private theorem pointMass_eq_inversion {m : ℕ} {P : Measure (Fin m → ℕ)}
    (a : Fin m → ℕ) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hP : ∀ k, factorialMoment P k ≤ ENNReal.ofReal (∏ i, C i ^ k i)) :
    (P {a}).toReal = ∑' k, (∫ x, inversionTerm a k x ∂P) := by
  have hi (k : Fin m → ℕ) : Integrable (inversionTerm a k) P :=
    (integrable_factorialMonomial (a + k) ((hP (a + k)).trans_lt ENNReal.ofReal_lt_top)).const_mul _
  rw [integral_tsum_of_summable_integral_norm hi (summable_integral_inversionTerm a C hC hP)]
  simp_rw [pointwise_inversion]
  have he : (fun x : Fin m → ℕ => if x = a then (1 : ℝ) else 0) =
      ({a} : Set (Fin m → ℕ)).indicator (1 : (Fin m → ℕ) → ℝ) := by
    funext x; simp [Set.indicator]
  rw [he]
  exact (integral_indicator_one (μ := P) (measurableSet_singleton a)).symm

/-- Mixed factorial moments determine a joint count law under product-exponential growth.
The bound is on the falling factorial itself. -/
theorem countLaw_eq_of_factorialMoments {m : ℕ} {P Q : Measure (Fin m → ℕ)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hEq : ∀ k, factorialMoment P k = factorialMoment Q k)
    (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hP : ∀ k, factorialMoment P k ≤ ENNReal.ofReal (∏ i, C i ^ k i)) : P = Q := by
  have hQ (k : Fin m → ℕ) : factorialMoment Q k ≤ ENNReal.ofReal (∏ i, C i ^ k i) :=
    (hEq k) ▸ hP k
  apply Measure.ext_of_singleton
  intro a
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P {a}) (measure_ne_top Q {a})).mp
  rw [pointMass_eq_inversion a C hC hP, pointMass_eq_inversion a C hC hQ]
  refine tsum_congr fun k => ?_
  have hp := integral_factorialMonomial (P := P) (a + k)
    (integrable_factorialMonomial _ ((hP _).trans_lt ENNReal.ofReal_lt_top))
  have hq := integral_factorialMonomial (P := Q) (a + k)
    (integrable_factorialMonomial _ ((hQ _).trans_lt ENNReal.ofReal_lt_top))
  simp only [inversionTerm, integral_const_mul, hp, hq, hEq]


/-- Natural-valued count query, equal to the measure evaluation on bounded Borel sets. -/
def countNat (B : Set ℂ) (ξ : Conf) : ℕ := ⌊(ξ.toMeasure B).toReal⌋₊

theorem countNat_cast {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    (ξ : Conf) : (countNat B ξ : ℝ≥0∞) = ξ.toMeasure B := by
  obtain ⟨n, hn⟩ := ξ.count_nat B hB hb
  simp [countNat, hn]

theorem measurable_countNat {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (countNat B) :=
  (measurable_count hB).ennreal_toReal.nat_floor

/-- The joint law of a finite family of bounded Borel counts. -/
def jointCountLaw {m : ℕ} (P : Measure Conf) (B : Fin m → Set ℂ) :
    Measure (Fin m → ℕ) :=
  P.map (fun ξ i => countNat (B i) ξ)

private theorem measurable_countVector {m : ℕ} {B : Fin m → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) : Measurable (fun (ξ : Conf) i => countNat (B i) ξ) :=
  measurable_pi_iff.mpr fun i => measurable_countNat (hB i)

private theorem probability_jointCountLaw {m : ℕ} {P : Measure Conf} [IsProbabilityMeasure P]
    {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) :
    IsProbabilityMeasure (jointCountLaw P B) :=
  ⟨by rw [jointCountLaw, Measure.map_apply (measurable_countVector hB) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

private theorem all_jointCountLaw_eq {P Q : Measure Conf}
    (h : ∀ (m : ℕ) (B : Fin m → Set ℂ), (∀ i, MeasurableSet (B i)) →
      (∀ i, Bornology.IsBounded (B i)) → Pairwise (Disjoint on B) →
      jointCountLaw P B = jointCountLaw Q B)
    (m : ℕ) (B : Fin m → Set ℂ) (hB : ∀ i, MeasurableSet (B i))
    (hb : ∀ i, Bornology.IsBounded (B i)) : jointCountLaw P B = jointCountLaw Q B := by
  classical
  let U := ⋃ i, B i
  have hU : MeasurableSet U := MeasurableSet.iUnion hB
  have hbU : Bornology.IsBounded U := Bornology.isBounded_iUnion.mpr hb
  let pattern (x : ℂ) (i : Fin m) : Bool := decide (x ∈ B i)
  have hp : Measurable pattern := measurable_pi_iff.mpr fun i => by
    have hm : Measurable (fun x : ℂ => if x ∈ B i then true else false) :=
      Measurable.ite (hB i) measurable_const measurable_const
    convert hm using 1
    funext x
    by_cases hx : x ∈ B i <;> simp [pattern, hx]
  let e : Fin (Fintype.card (Fin m → Bool)) ≃ (Fin m → Bool) := (Fintype.equivFin _).symm
  let A (j : Fin (Fintype.card (Fin m → Bool))) : Set ℂ := U ∩ pattern ⁻¹' {e j}
  have hA (j : Fin (Fintype.card (Fin m → Bool))) : MeasurableSet (A j) :=
    hU.inter (hp (measurableSet_singleton (e j)))
  have hAb (j : Fin (Fintype.card (Fin m → Bool))) : Bornology.IsBounded (A j) :=
    hbU.subset inter_subset_left
  have hDisj : Pairwise (Disjoint on A) := by
    intro j l hjl
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    exact hjl (e.injective (hx.2.symm.trans hx'.2))
  let J (i : Fin m) := Finset.univ.filter fun j => e j i = true
  have hUnion (i : Fin m) : B i = ⋃ j ∈ J i, A j := by
    ext x
    constructor
    · intro hx
      have hpat : e (e.symm (pattern x)) = pattern x := e.apply_symm_apply _
      refine mem_iUnion.2 ⟨e.symm (pattern x), mem_iUnion.2 ⟨?_, ?_⟩⟩
      · simp [J, hpat, pattern, hx]
      · exact ⟨mem_iUnion.2 ⟨i, hx⟩, hpat.symm⟩
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      obtain ⟨hj, hx⟩ := mem_iUnion.1 hj
      have hpat : pattern x = e j := hx.2
      have he : e j i = true := (Finset.mem_filter.1 hj).2
      simpa [pattern] using (congrFun hpat i).trans he
  let combine (y : Fin (Fintype.card (Fin m → Bool)) → ℕ) (i : Fin m) := ∑ j ∈ J i, y j
  have hcombine : Measurable combine := measurable_of_countable _
  have hcompose : combine ∘ (fun (ξ : Conf) j => countNat (A j) ξ) =
      (fun ξ i => countNat (B i) ξ) := by
    funext ξ i
    apply Nat.cast_injective (R := ℝ≥0∞)
    rw [Function.comp_apply, countNat_cast (hB i) (hb i), Nat.cast_sum]
    simp_rw [countNat_cast (hA _) (hAb _)]
    rw [hUnion i, measure_biUnion_finset (fun j _ l _ hjl => hDisj hjl) (fun j _ => hA j)]
  have heq := congrArg (Measure.map combine) (h _ A hA hAb hDisj)
  simpa only [jointCountLaw, Measure.map_map hcombine (measurable_countVector hA), hcompose]
    using heq

private def countCylinders : Set (Set Conf) :=
  {S | ∃ (m : ℕ) (B : Fin m → Set ℂ) (a : Fin m → ℕ),
    (∀ i, MeasurableSet (B i)) ∧ (∀ i, Bornology.IsBounded (B i)) ∧
      S = {ξ | (fun i => countNat (B i) ξ) = a}}

private theorem countCylinders_pi : IsPiSystem countCylinders := by
  rintro S ⟨m, B, a, hB, hb, rfl⟩ T ⟨n, C, c, hC, hc, rfl⟩ _
  refine ⟨m + n, Fin.append B C, Fin.append a c, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hB j
    · simpa using hC j
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hb j
    · simpa using hc j
  · ext ξ
    constructor
    · rintro ⟨h₁, h₂⟩
      apply funext
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using congrFun h₁ j
      · simpa using congrFun h₂ j
    · intro h
      exact ⟨funext fun j => by simpa using congrFun h (Fin.castAdd n j),
        funext fun j => by simpa using congrFun h (Fin.natAdd m j)⟩

private theorem univ_mem_countCylinders : univ ∈ countCylinders := by
  refine ⟨0, Fin.elim0, Fin.elim0, (fun i => i.elim0), (fun i => i.elim0), ?_⟩
  ext ξ
  exact iff_of_true trivial (Subsingleton.elim _ _)

private theorem generateFrom_countCylinders :
    (inferInstance : MeasurableSpace Conf) = MeasurableSpace.generateFrom countCylinders := by
  apply le_antisymm
  · have hcount : ∀ (B : Set ℂ), MeasurableSet B → Bornology.IsBounded B →
        @Measurable Conf ℝ≥0∞ (MeasurableSpace.generateFrom countCylinders) _
          (fun ξ => ξ.toMeasure B) := by
      intro B hB hb
      let iConf : MeasurableSpace Conf := MeasurableSpace.generateFrom countCylinders
      have hm : Measurable (countNat B) := by
        apply measurable_to_countable'
        intro n
        apply MeasurableSpace.measurableSet_generateFrom
        refine ⟨1, (fun _ => B), (fun _ => n), (fun _ => hB), (fun _ => hb), ?_⟩
        ext ξ
        simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
        exact ⟨fun h => funext fun _ => h, fun h => congrFun h 0⟩
      simpa only [Function.comp_def, countNat_cast hB hb] using
        (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp hm
    let iConf : MeasurableSpace Conf := MeasurableSpace.generateFrom countCylinders
    have ha (B : Set ℂ) (hB : MeasurableSet B) : Measurable (fun ξ : Conf => ξ.toMeasure B) := by
      have he (ξ : Conf) : ξ.toMeasure B = ⨆ r : ℕ, ξ.toMeasure (B ∩ Metric.ball 0 r) := by
        have hu : ⋃ r : ℕ, B ∩ Metric.ball (0 : ℂ) r = B := by
          rw [← Set.inter_iUnion, Metric.iUnion_ball_nat, Set.inter_univ]
        conv_lhs => rw [← hu]
        exact Monotone.measure_iUnion fun i j hij =>
          inter_subset_inter_right _ (Metric.ball_subset_ball (by exact_mod_cast hij))
      simp_rw [he]
      exact Measurable.iSup fun r : ℕ => hcount _ (hB.inter Metric.isOpen_ball.measurableSet)
        (Metric.isBounded_ball.subset inter_subset_right)
    exact measurable_iff_comap_le.mp (Measure.measurable_of_measurable_coe _ ha)
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨m, B, a, hB, _, rfl⟩
    exact (measurable_countVector hB) (measurableSet_singleton a)

/-- Agreement of all disjoint bounded Borel joint count laws determines a configuration law. -/
theorem confLaw_eq_of_disjointCountLaws {P Q : Measure Conf}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ (m : ℕ) (B : Fin m → Set ℂ), (∀ i, MeasurableSet (B i)) →
      (∀ i, Bornology.IsBounded (B i)) → Pairwise (Disjoint on B) →
      jointCountLaw P B = jointCountLaw Q B) : P = Q := by
  refine Measure.ext_of_generateFrom_of_iUnion countCylinders (fun _ => univ)
    generateFrom_countCylinders countCylinders_pi (Set.iUnion_const _) (fun _ => univ_mem_countCylinders)
    (fun _ => measure_ne_top P univ) ?_
  rintro _ ⟨m, B, a, hB, hb, rfl⟩
  have he := congrArg (fun μ : Measure (Fin m → ℕ) => μ {a})
    (all_jointCountLaw_eq h m B hB hb)
  have hs : (fun (ξ : Conf) i => countNat (B i) ξ) ⁻¹' {a} =
      {ξ : Conf | (fun i => countNat (B i) ξ) = a} := by
    ext ξ
    simp
  simpa only [jointCountLaw, Measure.map_apply (measurable_countVector hB) (measurableSet_singleton a),
    hs] using he

/-- The law on configurations is determined by mixed factorial moments of disjoint
bounded Borel counts under an explicit product-exponential moment bound. -/
theorem confLaw_eq_of_factorialMoments {P Q : Measure Conf}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ (m : ℕ) (B : Fin m → Set ℂ), (∀ i, MeasurableSet (B i)) →
      (∀ i, Bornology.IsBounded (B i)) → Pairwise (Disjoint on B) →
      ∃ C : Fin m → ℝ, (∀ i, 0 ≤ C i) ∧
        ∀ k : Fin m → ℕ,
          factorialMoment (jointCountLaw P B) k = factorialMoment (jointCountLaw Q B) k ∧
          factorialMoment (jointCountLaw P B) k ≤ ENNReal.ofReal (∏ i, C i ^ k i)) :
    P = Q := by
  apply confLaw_eq_of_disjointCountLaws
  intro m B hB hb hd
  have := probability_jointCountLaw (P := P) hB
  have := probability_jointCountLaw (P := Q) hB
  obtain ⟨C, hC, hBnd⟩ := h m B hB hb hd
  exact countLaw_eq_of_factorialMoments (fun k => (hBnd k).1) C hC (fun k => (hBnd k).2)

/-- The rectangular factorial identities determine at most one probability law. -/
theorem confLaw_eq_of_determinantBoxMoments {P Q : Measure Conf}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ (m : ℕ) (B : Fin m → Set ℂ), (∀ i, MeasurableSet (B i)) →
      (∀ i, Bornology.IsBounded (B i)) → Pairwise (Disjoint on B) →
      ∀ k : Fin m → ℕ,
        factorialMoment (jointCountLaw P B) k = determinantBoxMoment B k ∧
        factorialMoment (jointCountLaw Q B) k = determinantBoxMoment B k) :
    P = Q := by
  apply confLaw_eq_of_factorialMoments
  intro m B hB hb hd
  refine ⟨fun i => Real.pi⁻¹ * (volume (B i)).toReal,
    fun _ => mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) ENNReal.toReal_nonneg, fun k => ?_⟩
  obtain ⟨hP, hQ⟩ := h m B hB hb hd k
  exact ⟨hP.trans hQ.symm, hP.le.trans (determinantBoxMoment_le B hb k)⟩

end
end Ginibre.Limit.Determine
