import Ginibre.Limit.TheoremD















namespace GinibreLimit.Simple

open Filter MeasureTheory Set Topology Function
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite
open Ginibre.Limit.Determine Ginibre.Limit.BoxOrder
open scoped ENNReal

noncomputable section

/-- A configuration is simple when every point carries multiplicity at most one. -/
def simple (ξ : Conf) : Prop := ∀ z : ℂ, mult ξ z ≤ 1

/-- Pairs of marks that coincide. -/
def diagMarks : Set ((Fin 2 → ℂ) × Conf) := {y | y.1 0 = y.1 1}

lemma measurableSet_diagMarks : MeasurableSet diagMarks :=
  measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_fst)
    ((measurable_pi_apply 1).comp measurable_fst)

/-- The number of ordered pairs of distinct occurrences at a common point. -/
def diagCount (ξ : Conf) : ℝ≥0∞ :=
  ∑' ι : Fin 2 ↪ Occ ξ, diagMarks.indicator 1 (tuple ξ ι, erase ξ ι)

lemma measurable_diagCount : Measurable diagCount :=
  measurable_occSum 2 (measurable_one.indicator measurableSet_diagMarks)

lemma occ_eq_of_fst_eq {ξ : Conf} (h : simple ξ) {u v : Occ ξ} (huv : u.1 = v.1) : u = v := by
  obtain ⟨z, i⟩ := u
  obtain ⟨w, j⟩ := v
  simp only at huv
  subst huv
  have hz := h z
  have hi := i.isLt
  have hj := j.isLt
  have hij : i = j := Fin.ext (by omega)
  rw [hij]

theorem simple_iff_diagCount_eq_zero (ξ : Conf) : simple ξ ↔ diagCount ξ = 0 := by
  rw [diagCount, ENNReal.tsum_eq_zero]
  constructor
  · intro h ι
    apply indicator_of_notMem
    intro hd
    have hne : ι 0 ≠ ι 1 := ι.injective.ne (by decide)
    exact hne (occ_eq_of_fst_eq h hd)
  · intro h z
    by_contra hz'
    have hz : 1 < mult ξ z := not_le.mp hz'
    let ι : Fin 2 ↪ Occ ξ :=
      ⟨fun k => ⟨z, ⟨k.val, lt_of_lt_of_le k.isLt hz⟩⟩, by
        intro a b hab
        simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.mk.injEq] at hab
        exact Fin.ext hab⟩
    have h1 := h ι
    rw [indicator_of_mem (show (tuple ξ ι, erase ξ ι) ∈ diagMarks from rfl)] at h1
    exact one_ne_zero h1

theorem measurableSet_simple : MeasurableSet {ξ : Conf | simple ξ} := by
  have : {ξ : Conf | simple ξ} = diagCount ⁻¹' {0} := by
    ext ξ
    simp [simple_iff_diagCount_eq_zero]
  rw [this]
  exact measurable_diagCount (measurableSet_singleton 0)

/-- `E_P[diagCount] = Γ P 2 (diagonal)`. -/
theorem lintegral_diagCount (P : Measure Conf) :
    ∫⁻ ξ, diagCount ξ ∂P = Gamma P 2 diagMarks := by
  rw [← lintegral_indicator_one measurableSet_diagMarks,
    lintegral_Gamma P 2 _ (measurable_one.indicator measurableSet_diagMarks)]
  rfl

/-- Almost-sure simplicity is equivalent to the second Campbell measure missing the diagonal. -/
theorem ae_simple_iff_Gamma_diag (P : Measure Conf) :
    (∀ᵐ ξ ∂P, simple ξ) ↔ Gamma P 2 diagMarks = 0 := by
  rw [← lintegral_diagCount, lintegral_eq_zero_iff measurable_diagCount]
  simp only [Filter.EventuallyEq, Pi.zero_apply, simple_iff_diagCount_eq_zero]

/-! ## Covering the diagonal by small balls -/

/-- Grid point `(a + b i)/(n+1)`. -/
def gridPt (n : ℕ) (p : ℤ × ℤ) : ℂ := ⟨p.1 / ((n : ℝ) + 1), p.2 / ((n : ℝ) + 1)⟩

/-- Coincident marks whose common position lies in the square `[-R,R]²`. -/
def diagBox (R : ℕ) : Set ((Fin 2 → ℂ) × Conf) :=
  diagMarks ∩ {y | |(y.1 0).re| ≤ R ∧ |(y.1 0).im| ≤ R}

/-- The integer grid index set. -/
def gridIdx (R n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-((R * (n + 1) : ℕ) : ℤ)) ((R * (n + 1) : ℕ) : ℤ) ×ˢ
    Finset.Icc (-((R * (n + 1) : ℕ) : ℤ)) ((R * (n + 1) : ℕ) : ℤ)

lemma card_gridIdx (R n : ℕ) : (gridIdx R n).card = (2 * (R * (n + 1)) + 1) ^ 2 := by
  rw [gridIdx, Finset.card_product, Int.card_Icc, sq]
  congr 1 <;> omega

private lemma round_mem {x : ℝ} {R n : ℕ} (hx : |x| ≤ R) :
    round (x * ((n : ℝ) + 1)) ∈ Finset.Icc (-((R * (n + 1) : ℕ) : ℤ)) ((R * (n + 1) : ℕ) : ℤ) ∧
      |x - (round (x * ((n : ℝ) + 1)) : ℝ) / ((n : ℝ) + 1)| ≤ 1 / (2 * ((n : ℝ) + 1)) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hr := abs_sub_round (x * ((n : ℝ) + 1))
  set a := round (x * ((n : ℝ) + 1))
  have hxn : |x * ((n : ℝ) + 1)| ≤ ((R * (n + 1) : ℕ) : ℝ) := by
    rw [abs_mul, abs_of_pos hn]
    push_cast
    exact mul_le_mul_of_nonneg_right hx hn.le
  have habs : |(a : ℝ)| < ((R * (n + 1) : ℕ) : ℝ) + 1 := by
    have := abs_sub_abs_le_abs_sub (a : ℝ) (x * ((n : ℝ) + 1))
    rw [abs_sub_comm] at this
    linarith
  rw [abs_lt] at habs
  refine ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · have : (-(((R * (n + 1) : ℕ) : ℤ)) : ℝ) - 1 < (a : ℝ) := by push_cast at habs ⊢; linarith
    have : -(((R * (n + 1) : ℕ) : ℤ)) - 1 < a := by exact_mod_cast this
    omega
  · have : (a : ℝ) < (((R * (n + 1) : ℕ) : ℤ) : ℝ) + 1 := by push_cast at habs ⊢; linarith
    have : a < ((R * (n + 1) : ℕ) : ℤ) + 1 := by exact_mod_cast this
    omega
  · have he : x - (a : ℝ) / ((n : ℝ) + 1) = (x * ((n : ℝ) + 1) - a) / ((n : ℝ) + 1) := by
      field_simp
    rw [he, abs_div, abs_of_pos hn, div_le_div_iff₀ hn (by positivity)]
    nlinarith

theorem diagBox_subset (R n : ℕ) :
    diagBox R ⊆ ⋃ p ∈ gridIdx R n,
      Campbell.marksIn 2 (Metric.ball (gridPt n p) (2 / ((n : ℝ) + 1))) := by
  rintro y ⟨hd, hre, him⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨ha, hda⟩ := round_mem (n := n) hre
  obtain ⟨hb, hdb⟩ := round_mem (n := n) him
  refine mem_iUnion₂.2 ⟨(round ((y.1 0).re * ((n : ℝ) + 1)),
    round ((y.1 0).im * ((n : ℝ) + 1))), Finset.mem_product.2 ⟨ha, hb⟩, ?_⟩
  have hdist : dist (y.1 0) (gridPt n (round ((y.1 0).re * ((n : ℝ) + 1)),
      round ((y.1 0).im * ((n : ℝ) + 1)))) < 2 / ((n : ℝ) + 1) := by
    rw [Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [Complex.sub_re, Complex.sub_im, gridPt]
    have : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) < 2 / ((n : ℝ) + 1) := by
      rw [← add_div, div_lt_div_iff₀ (by positivity) hn]
      nlinarith
    linarith
  intro j
  fin_cases j
  · exact hdist
  · change y.1 1 ∈ _
    rw [← show y.1 0 = y.1 1 from hd]
    exact hdist

/-- Abstract simplicity criterion: an order-two falling-factorial bound `E[(ξ(B(c,r)))₂] ≤ (r²)²`
on all balls gives almost-sure simplicity. -/
theorem ae_simple_of_facCount_two_le (P : Measure Conf)
    (hP : ∀ (c : ℂ) (r : ℝ), 0 < r →
      ∫⁻ ξ, Moments.facCount 2 (Metric.ball c r) ξ ∂P ≤ ENNReal.ofReal ((r ^ 2) ^ 2)) :
    ∀ᵐ ξ ∂P, simple ξ := by
  rw [ae_simple_iff_Gamma_diag]
  have hbox (R : ℕ) : Gamma P 2 (diagBox R) = 0 := by
    set C : ℝ := 16 * (2 * (R : ℝ) + 1) ^ 2
    have hbound (n : ℕ) : Gamma P 2 (diagBox R) ≤ ENNReal.ofReal (C / ((n + 1 : ℕ) : ℝ)) := by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc Gamma P 2 (diagBox R)
          ≤ Gamma P 2 (⋃ p ∈ gridIdx R n,
              Campbell.marksIn 2 (Metric.ball (gridPt n p) (2 / ((n : ℝ) + 1)))) :=
            measure_mono (diagBox_subset R n)
        _ ≤ ∑ p ∈ gridIdx R n,
              Gamma P 2 (Campbell.marksIn 2 (Metric.ball (gridPt n p) (2 / ((n : ℝ) + 1)))) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _p ∈ gridIdx R n, ENNReal.ofReal (((2 / ((n : ℝ) + 1)) ^ 2) ^ 2) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [Gamma_marksIn P 2 measurableSet_ball]
            exact hP _ _ (by positivity)
        _ = ENNReal.ofReal (((2 * (R * (n + 1)) + 1) ^ 2 : ℕ) *
              ((2 / ((n : ℝ) + 1)) ^ 2) ^ 2) := by
            rw [Finset.sum_const, card_gridIdx, nsmul_eq_mul,
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (C / ((n + 1 : ℕ) : ℝ)) := by
            apply ENNReal.ofReal_le_ofReal
            push_cast
            have hm1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
            have hR : (0 : ℝ) ≤ R := R.cast_nonneg
            have hlin : 2 * ((R : ℝ) * ((n : ℝ) + 1)) + 1 ≤ (2 * R + 1) * ((n : ℝ) + 1) := by
              nlinarith
            have hsq : (2 * ((R : ℝ) * ((n : ℝ) + 1)) + 1) ^ 2 ≤
                (2 * R + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (by positivity) hlin 2
            rw [div_pow, div_pow, show C = 16 * (2 * (R : ℝ) + 1) ^ 2 from rfl]
            rw [show ((2 : ℝ) ^ 2) ^ 2 = 16 by norm_num]
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hn]
            have h3 : ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ≤ (((n : ℝ) + 1) ^ 2) ^ 2 := by
              nlinarith
            calc (2 * ((R : ℝ) * ((n : ℝ) + 1)) + 1) ^ 2 * 16 * ((n : ℝ) + 1)
                ≤ (2 * R + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * 16 * ((n : ℝ) + 1) := by gcongr
              _ = 16 * (2 * R + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1)) := by ring
              _ ≤ 16 * (2 * R + 1) ^ 2 * (((n : ℝ) + 1) ^ 2) ^ 2 := by gcongr
    have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (C / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal
        ((tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1))
    exact le_antisymm (ge_of_tendsto' htend hbound) zero_le
  refine measure_mono_null (fun y hy => ?_) (measure_iUnion_null hbox)
  obtain ⟨R, hR⟩ := exists_nat_ge (max |(y.1 0).re| |(y.1 0).im|)
  exact mem_iUnion.2 ⟨R, hy, (le_max_left _ _).trans hR, (le_max_right _ _).trans hR⟩

/-! ## The finite and infinite Ginibre laws -/

/-- **Finite-`N` simplicity.** -/
theorem gin_simple (N : ℕ) : ∀ᵐ ξ ∂(gin N : Measure Conf), simple ξ :=
  ae_simple_of_facCount_two_le _ fun c _ hr => Moments.lintegral_facCount_ball_gin_le N 2 c hr.le

/-- The second factorial moment of a disk count under `ginInf`, via `factorialMoment_ginInf` and
the Hadamard bound. -/
theorem lintegral_facCount_two_ball_ginInf_le (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ ξ, Moments.facCount 2 (Metric.ball c r) ξ ∂(ginInf : Measure Conf) ≤
      ENNReal.ofReal ((r ^ 2) ^ 2) := by
  have h := factorialMoment_ginInf (B := fun _ : Fin 1 => Metric.ball c r)
    (fun _ => measurableSet_ball)
    (fun _ => Metric.isBounded_ball) (fun _ _ hne => (hne (Subsingleton.elim _ _)).elim)
    (fun _ => Moments.volume_frontier_ball c r) (fun _ => 2)
  rw [Moments.factorialMoment_jointCountLaw _ (fun _ => measurableSet_ball),
    determinantBoxMoment_single] at h
  have hcount (ξ : Conf) : ENNReal.ofReal (factorialMonomial (fun _ : Fin 1 => 2)
      (Moments.cntVec (fun _ => Metric.ball c r) ξ)) =
        Moments.facCount 2 (Metric.ball c r) ξ := by
    rw [Moments.facCount_eq (countNat_cast measurableSet_ball Metric.isBounded_ball ξ).symm]
    simp only [factorialMonomial, Fin.prod_univ_one, Moments.cntVec, ENNReal.ofReal_natCast]
  simp_rw [hcount] at h
  rw [h, ← Moments.ofReal_pi_inv_pow_mul_volume_ball 2 c hr, ← mul_pow]
  calc _ ≤ ∏ _i : Fin 2, (ENNReal.ofReal Real.pi⁻¹ * volume (Metric.ball c r)) :=
        det_Kinf_box_lintegral_le 2 (fun _ => Metric.ball c r)
    _ = _ := by rw [Fin.prod_const]

/-- **Infinite-volume simplicity** (B2 `ginibre_simple`). -/
theorem ginibre_simple : ∀ᵐ ξ ∂(ginInf : Measure Conf), simple ξ :=
  ae_simple_of_facCount_two_le _ fun c _ hr => lintegral_facCount_two_ball_ginInf_le c hr.le

end

end GinibreLimit.Simple
