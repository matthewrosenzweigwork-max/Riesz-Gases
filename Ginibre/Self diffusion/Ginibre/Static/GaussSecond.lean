import Ginibre.Static.DS0

















namespace Ginibre.Static.GaussSecond

open MeasureTheory ComplexConjugate Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core
open GinibrePalm Ginibre.Static.DS0
open scoped ENNReal

noncomputable section

/-! ## 1. Planar Gaussian monomial moments and the HS integral -/

/-- Any natural power: integrable. -/
lemma integrable_pow_exp (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ℂ => ‖z‖ ^ k * Real.exp (-b * ‖z‖ ^ 2)) := by
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (k : ℝ))
    (b := b) (by norm_num) (by have : (0:ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _; linarith) hb
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  apply Integrable.of_integral_ne_zero
  rw [h]
  have := Real.pi_pos
  have : 0 < Real.Gamma (((k : ℝ) + 2) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have : 0 < b ^ (-((k : ℝ) + 2) / 2) := Real.rpow_pos_of_pos hb _
  positivity

/-- The monomial Gaussian integrand. -/
def monoF (a b : ℕ) (c : ℝ) (z : ℂ) : ℂ :=
  z ^ a * conj z ^ b * ((Real.exp (-c * ‖z‖ ^ 2) : ℝ) : ℂ)

lemma norm_monoF (a b : ℕ) (c : ℝ) (z : ℂ) :
    ‖monoF a b c z‖ = ‖z‖ ^ (a + b) * Real.exp (-c * ‖z‖ ^ 2) := by
  rw [monoF, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), pow_add]

lemma continuous_monoF (a b : ℕ) (c : ℝ) : Continuous (monoF a b c) := by
  unfold monoF; fun_prop

lemma integrable_monoF (a b : ℕ) {c : ℝ} (hc : 0 < c) : Integrable (monoF a b c) := by
  refine (integrable_pow_exp (a + b) hc).mono' (continuous_monoF a b c).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => (norm_monoF a b c z).le)

lemma monoF_rot (a b : ℕ) (c : ℝ) (u : Circle) (z : ℂ) :
    monoF a b c (u * z) = ((u : ℂ) ^ a * conj (u : ℂ) ^ b) * monoF a b c z := by
  simp only [monoF, map_mul, mul_pow, norm_mul, Circle.norm_coe, one_mul]
  ring

lemma integral_monoF_ne (a b : ℕ) (c : ℝ) (hab : a ≠ b) : ∫ z, monoF a b c z = 0 := by
  set θ : ℝ := Real.pi / ((a : ℝ) - b)
  have hd : ((a : ℝ) - b) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab)
  let u : Circle := Circle.exp θ
  have hu : (u : ℂ) ^ a * conj (u : ℂ) ^ b = -1 := by
    simp only [u, Circle.coe_exp]
    rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have : (a : ℂ) * (θ * Complex.I) + (b : ℂ) * conj ((θ : ℂ) * Complex.I) =
        Real.pi * Complex.I := by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      have : (θ : ℂ) * ((a : ℂ) - b) = Real.pi := by
        simp only [θ]; push_cast; field_simp [show ((a:ℂ) - b) ≠ 0 by exact_mod_cast hd]
      linear_combination Complex.I * this
    rw [this, Complex.exp_pi_mul_I]
  have hmp := (rotation u).measurePreserving
  have h := hmp.integral_comp (rotation u).toHomeomorph.measurableEmbedding (monoF a b c)
  simp only [rotation_apply, monoF_rot, hu, integral_const_mul] at h
  have h2 : (2 : ℂ) * ∫ z, monoF a b c z = 0 := by linear_combination -h
  simpa using h2

lemma monoF_diag (a : ℕ) (c : ℝ) (z : ℂ) :
    monoF a a c z = ((‖z‖ ^ (2 * a) * Real.exp (-c * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [monoF, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
  push_cast; ring

lemma integral_monoF_diag (a : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ z, monoF a a c z = ((Real.pi * a.factorial / c ^ (a + 1) : ℝ) : ℂ) := by
  simp_rw [monoF_diag]
  rw [integral_complex_ofReal, integral_radial a hc]

/-- **Moment formula.** -/
lemma integral_monoF (a b : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ z, monoF a b c z =
      if a = b then ((Real.pi * a.factorial / c ^ (a + 1) : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · subst h; exact integral_monoF_diag a hc
  · exact integral_monoF_ne a b c h

/-- `g(z) = h(z) e^{−|z|²}`. -/
def gG (z : ℂ) : ℂ := gaussH z * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ)

lemma gG_mono (N M : ℕ) (z : ℂ) :
    gG z * z ^ N * conj z ^ M =
      monoF N M 2 z - monoF (N + 1) (M + 1) 2 z - monoF (N + 2) M 2 z := by
  have he : ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) =
      ((Real.exp (-2 * ‖z‖ ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hn : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [gG, gaussH, monoF]
  rw [hn]
  linear_combination (z ^ N * conj z ^ M * (1 - z * conj z - z ^ 2)) * he

/-- The coefficient `a_{NM} = ∫ g(z) z^N z̄^M`. -/
def coefA (N M : ℕ) : ℂ := ∫ z, gG z * z ^ N * conj z ^ M

lemma coefA_eq (N M : ℕ) : coefA N M =
    (if N = M then ((Real.pi * N.factorial / 2 ^ (N + 1) : ℝ) : ℂ) else 0) -
    (if N + 1 = M + 1 then ((Real.pi * (N + 1).factorial / 2 ^ (N + 1 + 1) : ℝ) : ℂ) else 0) -
    (if N + 2 = M then ((Real.pi * (N + 2).factorial / 2 ^ (N + 2 + 1) : ℝ) : ℂ) else 0) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  simp_rw [coefA, gG_mono]
  have i1 := integrable_monoF N M h2
  have i2 := integrable_monoF (N + 1) (M + 1) h2
  have i3 := integrable_monoF (N + 2) M h2
  have e1 : ∫ z, monoF N M 2 z - monoF (N + 1) (M + 1) 2 z - monoF (N + 2) M 2 z =
      (∫ z, monoF N M 2 z - monoF (N + 1) (M + 1) 2 z) - ∫ z, monoF (N + 2) M 2 z :=
    integral_sub (i1.sub i2) i3
  rw [e1, integral_sub i1 i2, integral_monoF _ _ h2, integral_monoF _ _ h2,
    integral_monoF _ _ h2]

lemma hasSum_choose2 : HasSum (fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 * (1 / 4) ^ n)
    (64 / 27) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 (r := 1 / 4) (by norm_num)
  convert h using 1
  · funext n
    rw [Nat.cast_choose_two]; push_cast; ring
  · norm_num

lemma hasSum_choose1 : HasSum (fun n : ℕ => ((n : ℝ) + 1) * (1 / 4) ^ n) (16 / 9) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 (r := 1 / 4) (by norm_num)
  convert h using 1
  · funext n
    rw [Nat.choose_one_right]; push_cast; ring
  · norm_num

lemma hasSum_geom4 : HasSum (fun n : ℕ => ((1 : ℝ) / 4) ^ n) (4 / 3) := by
  have h := hasSum_geometric_of_lt_one (r := (1 : ℝ) / 4) (by norm_num) (by norm_num)
  convert h using 1; norm_num

lemma hasSum_sq : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * (1 / 4) ^ n) (20 / 27) := by
  have h := ((hasSum_choose2.mul_left 2).sub (hasSum_choose1.mul_left 3)).add hasSum_geom4
  convert h using 1
  · funext n; ring
  · norm_num

lemma hasSum_shift : HasSum (fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 3) * (1 / 4) ^ n)
    (296 / 27) := by
  have h := ((hasSum_choose2.mul_left 2).add (hasSum_choose1.mul_left 2)).add
    (hasSum_geom4.mul_left 2)
  convert h using 1
  · funext n; ring
  · norm_num

/-- Diagonal and shifted-diagonal parts. -/
def tDiag (p : ℕ × ℕ) : ℝ :=
  if p.2 = p.1 then Real.pi ^ 2 / 64 * ((p.1 : ℝ) ^ 2 * (1 / 4) ^ p.1) else 0

def tOff (p : ℕ × ℕ) : ℝ :=
  if p.2 = p.1 + 2 then Real.pi ^ 2 / 256 * (((p.1 : ℝ) + 2) * ((p.1 : ℝ) + 3) * (1 / 4) ^ p.1)
  else 0

lemma hasSum_tDiag : HasSum tDiag (Real.pi ^ 2 / 64 * (20 / 27)) := by
  have hinj : Function.Injective (fun n : ℕ => (n, n)) := fun a b h => (Prod.ext_iff.1 h).1
  rw [← hinj.hasSum_iff]
  · convert hasSum_sq.mul_left (Real.pi ^ 2 / 64) using 1
    funext n; simp [tDiag]
  · rintro ⟨a, b⟩ hp
    simp only [tDiag, ite_eq_right_iff]
    intro h; exact absurd ⟨a, by simp [h]⟩ hp

lemma hasSum_tOff : HasSum tOff (Real.pi ^ 2 / 256 * (296 / 27)) := by
  have hinj : Function.Injective (fun n : ℕ => (n, n + 2)) := fun a b h => (Prod.ext_iff.1 h).1
  rw [← hinj.hasSum_iff]
  · convert hasSum_shift.mul_left (Real.pi ^ 2 / 256) using 1
    funext n; simp [tOff]
  · rintro ⟨a, b⟩ hp
    simp only [tOff, ite_eq_right_iff]
    intro h; exact absurd ⟨a, by simp [h]⟩ hp

lemma hasSum_tDiag_tOff :
    HasSum (fun p => tDiag p + tOff p) (Real.pi ^ 2 * (47 / 864)) := by
  convert hasSum_tDiag.add hasSum_tOff using 1; ring


lemma four_pow (n : ℕ) : ((1 : ℝ) / 4) ^ n = 1 / ((2 : ℝ) ^ n) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul, one_div_pow]; norm_num

/-- Real form of `a_{n+1,m+1}`. -/
def aR (n m : ℕ) : ℝ :=
  (if n + 1 = m + 1 then Real.pi * (n + 1).factorial / 2 ^ (n + 1 + 1) else 0) -
  (if n + 1 + 1 = m + 1 + 1 then Real.pi * (n + 1 + 1).factorial / 2 ^ (n + 1 + 1 + 1) else 0) -
  (if n + 1 + 2 = m + 1 then Real.pi * (n + 1 + 2).factorial / 2 ^ (n + 1 + 2 + 1) else 0)

lemma coefA_succ (n m : ℕ) : coefA (n + 1) (m + 1) = ((aR n m : ℝ) : ℂ) := by
  rw [coefA_eq, aR]
  split_ifs <;> push_cast <;> ring

/-- The double-series term `|a_{n+1,m+1}|²/((n+1)!(m+1)!)`. -/
def termT (p : ℕ × ℕ) : ℂ :=
  coefA (p.1 + 1) (p.2 + 1) * conj (coefA (p.1 + 1) (p.2 + 1)) /
    (((p.1 + 1).factorial * (p.2 + 1).factorial : ℕ) : ℂ)

lemma aR_sq (n m : ℕ) :
    aR n m ^ 2 / (((n + 1).factorial * (m + 1).factorial : ℕ) : ℝ) = tDiag (n, m) + tOff (n, m) := by
  have hF : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hf2 : ((n + 1 + 1).factorial : ℝ) = (n + 2) * (n + 1).factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf3 : ((n + 1 + 2).factorial : ℝ) = (n + 3) * (n + 2) * (n + 1).factorial := by
    rw [show n + 1 + 2 = (n + 1 + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  simp only [aR, tDiag, tOff]
  by_cases h1 : m = n
  · subst h1
    simp only [ite_true, show m + 1 + 2 ≠ m + 1 by omega, ite_false, show m ≠ m + 2 by omega,
      add_zero, sub_zero]
    rw [hf2, four_pow]
    push_cast
    field_simp
    ring
  · by_cases h3 : m = n + 2
    · subst h3
      simp only [show n + 1 ≠ n + 2 + 1 by omega, show n + 1 + 1 ≠ n + 2 + 1 + 1 by omega,
        show n + 1 + 2 = n + 2 + 1 by omega, show n + 2 ≠ n by omega, ite_true, ite_false,
        zero_add, zero_sub]
      have hf3' : ((n + 2 + 1).factorial : ℝ) = (n + 3) * (n + 2) * (n + 1).factorial := by
        rw [← hf3]
      rw [Nat.cast_mul, hf3', four_pow]
      field_simp
      ring
    · simp only [show n + 1 ≠ m + 1 by omega, show n + 1 + 1 ≠ m + 1 + 1 by omega,
        show n + 1 + 2 ≠ m + 1 by omega, h1, h3, ite_false]
      simp

lemma termT_eq (p : ℕ × ℕ) : termT p = ((tDiag p + tOff p : ℝ) : ℂ) := by
  obtain ⟨n, m⟩ := p
  rw [← aR_sq, termT, coefA_succ, Complex.conj_ofReal]
  push_cast
  ring

lemma hasSum_termT : HasSum termT ((Real.pi ^ 2 * (47 / 864) : ℝ) : ℂ) := by
  have h := Complex.hasSum_ofReal.2 hasSum_tDiag_tOff
  convert h using 1
  funext p; rw [termT_eq]

/-- `e^x − 1 = Σ x^{n+1}/(n+1)!`. -/
lemma hasSum_exp_sub_one (x : ℂ) :
    HasSum (fun n : ℕ => x ^ (n + 1) / ((n + 1).factorial : ℂ)) (Complex.exp x - 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) x
  rw [← Complex.exp_eq_exp_ℂ] at h
  have := (hasSum_nat_add_iff' 1).2 h
  simpa using this

lemma hasSum_rexp_sub_one (x : ℝ) :
    HasSum (fun n : ℕ => x ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp x - 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  rw [← Real.exp_eq_exp_ℝ] at h
  have := (hasSum_nat_add_iff' 1).2 h
  simpa using this

/-- The `(n,m)` term of the expansion of `g(z) ḡ(w) |e^{z w̄} − 1|²`. -/
def fTerm (q : ℕ × ℕ) (p : ℂ × ℂ) : ℂ :=
  gG p.1 * conj (gG p.2) *
    ((p.1 * conj p.2) ^ (q.1 + 1) / ((q.1 + 1).factorial : ℂ) *
      ((conj p.1 * p.2) ^ (q.2 + 1) / ((q.2 + 1).factorial : ℂ)))

/-- The 4-dimensional integrand. -/
def PhiHS (p : ℂ × ℂ) : ℂ :=
  gG p.1 * conj (gG p.2) *
    ((Complex.exp (p.1 * conj p.2) - 1) * (Complex.exp (conj p.1 * p.2) - 1))

lemma summable_norm_expTerm (x : ℂ) :
    Summable (fun n : ℕ => ‖x ^ (n + 1) / ((n + 1).factorial : ℂ)‖) := by
  have := (hasSum_rexp_sub_one ‖x‖).summable
  convert this using 2 with n
  rw [norm_div, norm_pow, Complex.norm_natCast]

lemma PhiHS_eq_tsum (p : ℂ × ℂ) : PhiHS p = ∑' q, fTerm q p := by
  unfold PhiHS fTerm
  rw [← (hasSum_exp_sub_one _).tsum_eq, ← (hasSum_exp_sub_one _).tsum_eq,
    tsum_mul_tsum_of_summable_norm (summable_norm_expTerm _) (summable_norm_expTerm _),
    tsum_mul_left]

lemma integral_fTerm (q : ℕ × ℕ) : ∫ p, fTerm q p = termT q := by
  obtain ⟨n, m⟩ := q
  have hP : ∀ p : ℂ × ℂ, fTerm (n, m) p =
      (1 / (((n + 1).factorial * (m + 1).factorial : ℕ) : ℂ)) *
        ((gG p.1 * p.1 ^ (n + 1) * conj p.1 ^ (m + 1)) *
          conj (gG p.2 * p.2 ^ (n + 1) * conj p.2 ^ (m + 1))) := by
    intro p
    simp only [fTerm, map_mul, map_pow, Complex.conj_conj]
    push_cast
    field_simp
    ring
  simp_rw [hP]
  rw [integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (fun z : ℂ => gG z * z ^ (n + 1) * conj z ^ (m + 1))
      (fun w : ℂ => conj (gG w * w ^ (n + 1) * conj w ^ (m + 1))),
    integral_conj, termT]
  simp only [coefA]
  ring

lemma norm_gG_le (z : ℂ) : ‖gG z‖ ≤ (1 + 2 * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2) *
    Real.exp (-‖z‖ ^ 2) := by
  rw [gG, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (norm_gaussH_le z) (Real.exp_pos _).le

/-- The dominating profile `ψ(z) = (1 + 2|z|²) e^{−|z|²}`. -/
def psiD (z : ℂ) : ℝ := (1 + 2 * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2)

lemma integrable_psiD : Integrable psiD := by
  have h0 := integrable_pow_exp 0 (b := 1) one_pos
  have h2 := integrable_pow_exp 2 (b := 1) one_pos
  have := h0.add (h2.const_mul 2)
  refine this.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [psiD, Pi.add_apply, pow_zero, one_mul, neg_mul]
  ring

lemma continuous_gG : Continuous gG := by
  unfold gG gaussH; fun_prop

lemma continuous_fTerm (q : ℕ × ℕ) : Continuous (fTerm q) := by
  unfold fTerm
  have := continuous_gG
  fun_prop

lemma norm_fTerm (q : ℕ × ℕ) (p : ℂ × ℂ) : ‖fTerm q p‖ =
    (‖gG p.1‖ * ‖gG p.2‖) * ((‖p.1‖ * ‖p.2‖) ^ (q.1 + 1) / ((q.1 + 1).factorial : ℝ) *
      ((‖p.1‖ * ‖p.2‖) ^ (q.2 + 1) / ((q.2 + 1).factorial : ℝ))) := by
  simp only [fTerm, norm_mul, norm_div, norm_pow, Complex.norm_conj, Complex.norm_natCast]

lemma tsum_norm_fTerm_le (p : ℂ × ℂ) :
    (Summable fun q => ‖fTerm q p‖) ∧ ∑' q, ‖fTerm q p‖ ≤ psiD p.1 * psiD p.2 := by
  set s := ‖p.1‖ * ‖p.2‖
  have hu := hasSum_rexp_sub_one s
  have hun : Summable fun n : ℕ => ‖s ^ (n + 1) / ((n + 1).factorial : ℝ)‖ := by
    convert hu.summable using 2 with n
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hprod := summable_mul_of_summable_norm hun hun
  have hsum : Summable fun q => ‖fTerm q p‖ := by
    simp_rw [norm_fTerm]; exact hprod.mul_left _
  refine ⟨hsum, ?_⟩
  simp_rw [norm_fTerm]
  rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hun hun, hu.tsum_eq]
  have hs : 2 * s ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
    nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
  have he : 0 ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s, (by positivity : 0 ≤ s)]
  have he2 : (Real.exp s - 1) * (Real.exp s - 1) ≤ Real.exp (‖p.1‖ ^ 2 / 2 + ‖p.2‖ ^ 2 / 2) *
      Real.exp (‖p.1‖ ^ 2 / 2 + ‖p.2‖ ^ 2 / 2) := by
    have : Real.exp s - 1 ≤ Real.exp (‖p.1‖ ^ 2 / 2 + ‖p.2‖ ^ 2 / 2) := by
      have := Real.exp_le_exp.2 (show s ≤ ‖p.1‖ ^ 2 / 2 + ‖p.2‖ ^ 2 / 2 by linarith)
      linarith
    exact mul_le_mul this this he (Real.exp_pos _).le
  have g1 := norm_gG_le p.1
  have g2 := norm_gG_le p.2
  calc ‖gG p.1‖ * ‖gG p.2‖ * ((Real.exp s - 1) * (Real.exp s - 1))
      ≤ ((1 + 2 * ‖p.1‖ ^ 2) * Real.exp (-‖p.1‖ ^ 2) * Real.exp (-‖p.1‖ ^ 2)) *
        ((1 + 2 * ‖p.2‖ ^ 2) * Real.exp (-‖p.2‖ ^ 2) * Real.exp (-‖p.2‖ ^ 2)) *
        (Real.exp (‖p.1‖ ^ 2 / 2 + ‖p.2‖ ^ 2 / 2) * Real.exp (‖p.1‖ ^ 2 / 2 + ‖p.2‖ ^ 2 / 2)) := by
        gcongr
    _ = psiD p.1 * psiD p.2 := by
        simp only [psiD]
        have : Real.exp (-‖p.1‖ ^ 2) * Real.exp (-‖p.2‖ ^ 2) *
            (Real.exp (‖p.1‖ ^ 2 / 2 + ‖p.2‖ ^ 2 / 2) * Real.exp (‖p.1‖ ^ 2 / 2 + ‖p.2‖ ^ 2 / 2))
            = 1 := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          rw [show -‖p.1‖ ^ 2 + -‖p.2‖ ^ 2 + (‖p.1‖ ^ 2 / 2 + ‖p.2‖ ^ 2 / 2 +
            (‖p.1‖ ^ 2 / 2 + ‖p.2‖ ^ 2 / 2)) = 0 by ring, Real.exp_zero]
        linear_combination ((1 + 2 * ‖p.1‖ ^ 2) * Real.exp (-‖p.1‖ ^ 2) *
          ((1 + 2 * ‖p.2‖ ^ 2) * Real.exp (-‖p.2‖ ^ 2))) * this

lemma lintegral_fTerm_ne_top : ∑' q, ∫⁻ p, ‖fTerm q p‖ₑ ≠ ⊤ := by
  rw [← lintegral_tsum fun q => (continuous_fTerm q).enorm.measurable.aemeasurable]
  have hint : Integrable (fun p : ℂ × ℂ => psiD p.1 * psiD p.2) := by
    rw [Measure.volume_eq_prod]; exact integrable_psiD.mul_prod integrable_psiD
  refine (lt_of_le_of_lt (lintegral_mono fun p => ?_) hint.lintegral_lt_top).ne
  obtain ⟨hs, hle⟩ := tsum_norm_fTerm_le p
  simp_rw [← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs]
  exact ENNReal.ofReal_le_ofReal hle

/-- **The 4-dimensional HS integral.** `∫∫ g(z) ḡ(w) |e^{z w̄} − 1|² = π² · 47/864`. -/
theorem integral_PhiHS : ∫ p, PhiHS p = ((Real.pi ^ 2 * (47 / 864) : ℝ) : ℂ) := by
  simp_rw [PhiHS_eq_tsum]
  rw [integral_tsum (fun q => (continuous_fTerm q).aestronglyMeasurable) lintegral_fTerm_ne_top]
  simp_rw [integral_fTerm]
  exact hasSum_termT.tsum_eq

/-! ## 2. The rooted two-point density -/

open Ginibre.Finite in
/-- `ρ₂⁰(q) = ρ₃(0,q₀,q₁)/ρ` as a real number. -/
def rho2 (q : Fin 2 → ℂ) : ℝ :=
  Real.pi * (Matrix.of fun i j => Kinf ((Fin.cons 0 q : Fin 3 → ℂ) i)
    ((Fin.cons 0 q : Fin 3 → ℂ) j)).det.re

open Ginibre.Finite in
lemma rho2_nonneg (q : Fin 2 → ℂ) : 0 ≤ rho2 q :=
  mul_nonneg Real.pi_pos.le (Complex.le_def.1 (det_Kinf_le 3 (Fin.cons 0 q)).1).1

lemma rootedDensity_two (q : Fin 2 → ℂ) :
    PalmCorollary.rootedDensity 2 q = ENNReal.ofReal (rho2 q) := by
  rw [PalmCorollary.rootedDensity, GinibreLimit.ginibreDensity, rho2,
    ENNReal.ofReal_mul Real.pi_pos.le]

open Ginibre.Finite in
lemma Kinf_swap (z w : ℂ) : Kinf w z = conj (Kinf z w) := by
  simp only [Kinf, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_conj]
  ring_nf

lemma Kzero_swap (z w : ℂ) :
    PalmCorollary.Kzero w z = conj (PalmCorollary.Kzero z w) := by
  rw [PalmCorollary.Kzero, PalmCorollary.Kzero, Kinf_swap w z, Kinf_swap w 0, Kinf_swap 0 z]
  simp only [map_sub, map_mul, map_div₀, Complex.conj_conj, Ginibre.Finite.Kinf_diag,
    Complex.conj_ofReal]
  ring

/-- **Rooted two-point density, explicit:** `ρ₂⁰(z,w) = ρ₁⁰(z) ρ₁⁰(w) − |K⁰(z,w)|²`. -/
lemma rho2_eq (q : Fin 2 → ℂ) :
    rho2 q = resInt (q 0) * resInt (q 1) - ‖PalmCorollary.Kzero (q 0) (q 1)‖ ^ 2 := by
  rw [rho2, PalmCorollary.det_Kinf_cons_zero_eq_schur, Matrix.det_fin_two]
  simp only [Matrix.of_apply, PalmCorollary.Kzero_diag, Kzero_swap (q 0) (q 1)]
  have hK : PalmCorollary.Kzero (q 0) (q 1) * conj (PalmCorollary.Kzero (q 0) (q 1)) =
      ((‖PalmCorollary.Kzero (q 0) (q 1)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hK, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    Complex.ofReal_re, resInt, resInt]
  field_simp

lemma exp_half_sq (x : ℝ) : Real.exp (-x) = Real.exp (-x / 2) ^ 2 := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- `h(z) h̄(w) |K⁰(z,w)|² = π⁻² Φ(z,w)`. -/
lemma gaussH_Kzero_sq (z w : ℂ) :
    gaussH z * conj (gaussH w) * ((‖PalmCorollary.Kzero z w‖ ^ 2 : ℝ) : ℂ) =
      ((Real.pi⁻¹ ^ 2 : ℝ) : ℂ) * PhiHS (z, w) := by
  have hn : ((‖PalmCorollary.Kzero z w‖ ^ 2 : ℝ) : ℂ) =
      PalmCorollary.Kzero z w * conj (PalmCorollary.Kzero z w) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hA : PalmCorollary.Kzero z w =
      ((Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (-‖w‖ ^ 2 / 2) : ℝ) : ℂ) *
        (Complex.exp (z * conj w) - 1) := by
    rw [PalmCorollary.Kzero_eq, Ginibre.Finite.Kinf]; ring
  rw [hn, hA]
  simp only [PhiHS, gG, map_mul, map_sub, map_one, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_conj]
  rw [exp_half_sq (‖z‖ ^ 2), exp_half_sq (‖w‖ ^ 2)]
  push_cast
  ring

/-! ## 3. The complex one-point mean `∫ h ρ₁⁰ = −1/4` -/

/-- `h · ρ₁⁰` (complex). -/
def hRes (z : ℂ) : ℂ := gaussH z * ((resInt z : ℝ) : ℂ)

lemma continuous_hRes : Continuous hRes := by
  unfold hRes resInt; have := continuous_gaussH; fun_prop

lemma integrable_hRes : Integrable hRes := by
  refine (integrable_psiD.const_mul (1 / Real.pi)).mono' continuous_hRes.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [hRes, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (resInt_nonneg z)]
  calc ‖gaussH z‖ * resInt z ≤ psiD z * (1 / Real.pi) :=
        mul_le_mul (norm_gaussH_le z) (resInt_le z) (resInt_nonneg z) (by unfold psiD; positivity)
    _ = 1 / Real.pi * psiD z := mul_comm _ _

lemma gaussH_conj (z : ℂ) : gaussH (conj z) = conj (gaussH z) := by
  simp only [gaussH, Complex.norm_conj, map_mul, map_sub, map_one, map_pow, Complex.conj_ofReal]

lemma hRes_conj (z : ℂ) : hRes (conj z) = conj (hRes z) := by
  simp only [hRes, gaussH_conj, resInt, Complex.norm_conj, map_mul, Complex.conj_ofReal]

theorem integral_hRes : ∫ z, hRes z = ((-1 / 4 : ℝ) : ℂ) := by
  apply Complex.ext
  · have h1 : ∫ z, (hRes z).re = (∫ z, hRes z).re := integral_re integrable_hRes
    have : (fun z => (hRes z).re) = Mj := by
      funext z; simp [hRes, Mj, Complex.mul_re]
    rw [← h1, this, integral_Mj]; simp
  · have hmp := Complex.conjLIE.measurePreserving
    have h := hmp.integral_comp Complex.conjLIE.toHomeomorph.measurableEmbedding hRes
    simp only [Complex.conjLIE_apply, hRes_conj, integral_conj] at h
    have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

/-! ## 4. The planar two-point integral `∫∫ Re(h h̄) ρ₂⁰ = 1/16 − 47/864` -/

lemma continuous_PhiHS : Continuous PhiHS := by
  unfold PhiHS; have := continuous_gG; fun_prop

lemma integrable_PhiHS : Integrable PhiHS := by
  have hint : Integrable (fun p : ℂ × ℂ => psiD p.1 * psiD p.2) := by
    rw [Measure.volume_eq_prod]; exact integrable_psiD.mul_prod integrable_psiD
  refine hint.mono' continuous_PhiHS.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  obtain ⟨hs, hle⟩ := tsum_norm_fTerm_le p
  rw [PhiHS_eq_tsum]
  exact (norm_tsum_le_tsum_norm hs).trans hle

/-- The real pair integrand `Re(h(z) h̄(w))`. -/
def Fpair (z w : ℂ) : ℝ := (gaussH z * conj (gaussH w)).re

/-- The real pair density `ρ₁⁰ρ₁⁰ − |K⁰|²`. -/
def rhoPair (z w : ℂ) : ℝ := resInt z * resInt w - ‖PalmCorollary.Kzero z w‖ ^ 2

lemma Fpair_rhoPair (p : ℂ × ℂ) : Fpair p.1 p.2 * rhoPair p.1 p.2 =
    (hRes p.1 * conj (hRes p.2)).re - Real.pi⁻¹ ^ 2 * (PhiHS p).re := by
  have h := congrArg Complex.re (gaussH_Kzero_sq p.1 p.2)
  rw [Complex.re_ofReal_mul] at h
  rw [← h]
  simp only [Fpair, rhoPair, hRes, map_mul, Complex.conj_ofReal, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma integrable_hRes_pair :
    Integrable (fun p : ℂ × ℂ => hRes p.1 * conj (hRes p.2)) := by
  rw [Measure.volume_eq_prod]
  have hc : Integrable (fun w : ℂ => conj (hRes w)) :=
    integrable_hRes.norm.mono' (continuous_hRes.star).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by simp)
  exact integrable_hRes.mul_prod hc

lemma integrable_FrhoPair : Integrable (fun p : ℂ × ℂ => Fpair p.1 p.2 * rhoPair p.1 p.2) := by
  simp_rw [Fpair_rhoPair]
  exact integrable_hRes_pair.re.sub (integrable_PhiHS.re.const_mul _)

theorem integral_FrhoPair :
    ∫ p : ℂ × ℂ, Fpair p.1 p.2 * rhoPair p.1 p.2 = 1 / 16 - 47 / 864 := by
  simp_rw [Fpair_rhoPair]
  have e : ∫ p : ℂ × ℂ, (hRes p.1 * conj (hRes p.2)).re - Real.pi⁻¹ ^ 2 * (PhiHS p).re =
      (∫ p : ℂ × ℂ, (hRes p.1 * conj (hRes p.2)).re) - ∫ p, Real.pi⁻¹ ^ 2 * (PhiHS p).re :=
    integral_sub integrable_hRes_pair.re (integrable_PhiHS.re.const_mul _)
  rw [e, integral_const_mul]
  have h1 : ∫ p : ℂ × ℂ, (hRes p.1 * conj (hRes p.2)).re =
      (∫ p : ℂ × ℂ, hRes p.1 * conj (hRes p.2)).re := integral_re integrable_hRes_pair
  have h2 : ∫ p : ℂ × ℂ, (PhiHS p).re = (∫ p, PhiHS p).re := integral_re integrable_PhiHS
  rw [h1, h2, integral_PhiHS, Measure.volume_eq_prod, integral_prod_mul hRes (fun w => conj (hRes w)),
    integral_conj, integral_hRes]
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  have := Real.pi_pos
  field_simp
  ring

/-! ## 5. The pair identity on occurrences -/

section Pair

variable {O : Type*}

/-- Ordered pairs of distinct elements as embeddings of `Fin 2`. -/
def embTwoEquiv (O : Type*) : (Fin 2 ↪ O) ≃ ↥({p : O × O | p.1 = p.2}ᶜ) where
  toFun ι := ⟨(ι 0, ι 1), fun h => absurd (ι.injective h) (by decide)⟩
  invFun p := ⟨![p.1.1, p.1.2], by
    intro i j hij
    have hne : p.1.1 ≠ p.1.2 := p.2
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩
  left_inv ι := by
    ext i; fin_cases i <;> rfl
  right_inv p := rfl

/-- `O ≃` the diagonal. -/
def diagEquiv (O : Type*) : O ≃ ↥({p : O × O | p.1 = p.2}) where
  toFun o := ⟨(o, o), rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨⟨a, b⟩, h⟩ := p
    simp only [Set.mem_ofPred_eq] at h
    subst h; rfl

/-- The pair product family. -/
def pairW (v : O → ℂ) (p : O × O) : ℂ := v p.1 * conj (v p.2)

lemma pairW_diag (v : O → ℂ) (o : O) : pairW v (diagEquiv O o) = ((‖v o‖ ^ 2 : ℝ) : ℂ) := by
  simp only [pairW, diagEquiv, Equiv.coe_fn_mk, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma pairW_off (v : O → ℂ) (ι : Fin 2 ↪ O) :
    pairW v (embTwoEquiv O ι) = v (ι 0) * conj (v (ι 1)) := rfl

lemma summable_pairW {v : O → ℂ} (hv : Summable fun o => ‖v o‖) : Summable (pairW v) := by
  have hv' : Summable fun o => ‖conj (v o)‖ := by
    simp only [Complex.norm_conj]; exact hv
  exact summable_mul_of_summable_norm (f := v) (g := fun o => conj (v o)) hv hv'

/-- **Pair identity.** For an absolutely summable family `v`,
`‖Σ v‖² = Σ ‖v‖² + Σ_{ι : Fin 2 ↪ O} Re(v(ι 0) · conj v(ι 1))`, both sums summable. -/
theorem norm_tsum_sq {v : O → ℂ} (hv : Summable fun o => ‖v o‖) :
    (Summable fun o => ‖v o‖ ^ 2) ∧
    (Summable fun ι : Fin 2 ↪ O => (v (ι 0) * conj (v (ι 1))).re) ∧
    ‖∑' o, v o‖ ^ 2 = ∑' o, ‖v o‖ ^ 2 + ∑' ι : Fin 2 ↪ O, (v (ι 0) * conj (v (ι 1))).re := by
  have hW := summable_pairW hv
  have hD : Summable fun o => pairW v (diagEquiv O o) :=
    (diagEquiv O).summable_iff.2 (hW.subtype _)
  have hDc : Summable fun ι => pairW v (embTwoEquiv O ι) :=
    (embTwoEquiv O).summable_iff.2 (hW.subtype _)
  have s1 : Summable fun o => ‖v o‖ ^ 2 := by
    have := Complex.hasSum_re hD.hasSum
    simp only [pairW_diag, Complex.ofReal_re] at this
    exact this.summable
  have s2 : Summable fun ι : Fin 2 ↪ O => (v (ι 0) * conj (v (ι 1))).re := by
    have := Complex.hasSum_re hDc.hasSum
    simp only [pairW_off] at this
    exact this.summable
  refine ⟨s1, s2, ?_⟩
  have hv' : Summable fun o => ‖conj (v o)‖ := by
    simp only [Complex.norm_conj]; exact hv
  have hsq : ‖∑' o, v o‖ ^ 2 = ((∑' o, v o) * conj (∑' o, v o)).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hprod : (∑' o, v o) * conj (∑' o, v o) = ∑' p, pairW v p := by
    rw [Complex.conj_tsum]
    exact tsum_mul_tsum_of_summable_norm (f := v) (g := fun o => conj (v o)) hv hv'
  rw [hsq, hprod, ← hW.tsum_subtype_add_tsum_subtype_compl {p : O × O | p.1 = p.2},
    Complex.add_re, ← (diagEquiv O).tsum_eq, ← (embTwoEquiv O).tsum_eq,
    Complex.re_tsum hD, Complex.re_tsum hDc]
  simp only [pairW_diag, pairW_off, Complex.ofReal_re]

end Pair

/-! ## 6. From configurations to the pair density -/

/-- A summable real family as the difference of its positive and negative `ℝ≥0∞` sums. -/
lemma tsum_eq_pos_sub_neg {α : Type*} {f : α → ℝ} (hf : Summable f) :
    ∑' x, f x = (∑' x, ENNReal.ofReal (f x)).toReal - (∑' x, ENNReal.ofReal (-f x)).toReal := by
  have ha := summable_abs_iff.2 hf
  have hp : Summable fun x => max (f x) 0 :=
    ha.of_nonneg_of_le (fun _ => le_max_right _ _) (fun x => max_le (le_abs_self _) (abs_nonneg _))
  have hn : Summable fun x => max (-f x) 0 :=
    ha.of_nonneg_of_le (fun _ => le_max_right _ _) (fun x => max_le (neg_le_abs _) (abs_nonneg _))
  have e1 : ∀ y : ℝ, ENNReal.ofReal y = ENNReal.ofReal (max y 0) := by
    intro y; rcases le_total y 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  simp_rw [e1 (f _), e1 (-f _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => le_max_right _ _) hp,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => le_max_right _ _) hn,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => le_max_right _ _),
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => le_max_right _ _), ← hp.tsum_sub hn]
  congr 1; funext x
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- The pair integrand on ordered tuples. -/
def Fq (q : Fin 2 → ℂ) : ℝ := (gaussH (q 0) * conj (gaussH (q 1))).re

lemma continuous_Fq : Continuous Fq := by
  unfold Fq; have := continuous_gaussH; fun_prop

lemma measurable_Fp : Measurable fun q => ENNReal.ofReal (Fq q) :=
  ENNReal.measurable_ofReal.comp continuous_Fq.measurable

lemma measurable_Fn : Measurable fun q => ENNReal.ofReal (-Fq q) :=
  ENNReal.measurable_ofReal.comp continuous_Fq.measurable.neg

/-- **Pointwise decomposition** of `‖Σ_η h‖²` for configurations on which `h` is integrable. -/
theorem norm_sq_D_eq {η : Conf} (hη : Integrable gaussH η.toMeasure) :
    ‖gaussTrial.D η‖ ^ 2 =
      (∫⁻ z, ENNReal.ofReal (‖gaussH z‖ ^ 2) ∂η.toMeasure).toReal +
      (∑' ι : Fin 2 ↪ Occ η, ENNReal.ofReal (Fq (tuple η ι))).toReal -
      (∑' ι : Fin 2 ↪ Occ η, ENNReal.ofReal (-Fq (tuple η ι))).toReal := by
  set v : Occ η → ℂ := fun o => gaussH o.1
  have hfin : ∑' o : Occ η, (‖v o‖₊ : ℝ≥0∞) ≠ ⊤ := by
    have h := hη.2
    unfold HasFiniteIntegral at h
    rw [lintegral_eq_tsum_occ] at h
    exact h.ne
  have hv : Summable fun o => ‖v o‖ := by
    have := ENNReal.tsum_coe_ne_top_iff_summable.1 hfin
    exact NNReal.summable_coe.2 this
  have hint : gaussTrial.D η = ∑' o, v o := by
    change ∫ z, gaussH z ∂η.toMeasure = _
    have hη' := hη
    rw [toMeasure_eq_sum] at hη'
    rw [toMeasure_eq_sum, integral_sum_measure hη']
    simp [integral_dirac, v]
  obtain ⟨s1, s2, hid⟩ := norm_tsum_sq hv
  rw [hint, hid, add_sub_assoc]
  congr 1
  · rw [lintegral_eq_tsum_occ, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) s1,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ => by positivity)]
  · exact tsum_eq_pos_sub_neg s2

/-! ## 7. Expectation: `E_ν ‖Σ h‖² = 215/864` -/

lemma Fq_rho2_pair (p : ℂ × ℂ) :
    Fq (MeasurableEquiv.finTwoArrow.symm p) * rho2 (MeasurableEquiv.finTwoArrow.symm p) =
      Fpair p.1 p.2 * rhoPair p.1 p.2 := by
  rw [rho2_eq]
  simp [Fq, Fpair, rhoPair, MeasurableEquiv.finTwoArrow_symm_apply]

lemma integrable_Fq_rho2 : Integrable (fun q : Fin 2 → ℂ => Fq q * rho2 q) := by
  have hmp := (volume_preserving_finTwoArrow ℂ).symm
  refine (hmp.integrable_comp_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding).1 ?_
  refine integrable_FrhoPair.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [Function.comp_apply]
  exact (Fq_rho2_pair p).symm

lemma integral_Fq_rho2 : ∫ q : Fin 2 → ℂ, Fq q * rho2 q = 1 / 16 - 47 / 864 := by
  have hmp := (volume_preserving_finTwoArrow ℂ).symm
  rw [← hmp.integral_comp' (fun q : Fin 2 → ℂ => Fq q * rho2 q)]
  simp_rw [Fq_rho2_pair]
  exact integral_FrhoPair

/-- **`GaussTrialFacts.secondD`, proved:** `∫ ‖Σ h‖² dν = J + |m|² − HS = 215/864`. -/
theorem gauss_secondD : ∫ η, ‖gaussTrial.D η‖ ^ 2 ∂palmLaw = 215 / 864 := by
  set Dg : Conf → ℝ≥0∞ := fun η => ∫⁻ z, ENNReal.ofReal (‖gaussH z‖ ^ 2) ∂η.toMeasure
  set P : Conf → ℝ≥0∞ := fun η => ∑' ι : Fin 2 ↪ Occ η, ENNReal.ofReal (Fq (tuple η ι))
  set N : Conf → ℝ≥0∞ := fun η => ∑' ι : Fin 2 ↪ Occ η, ENNReal.ofReal (-Fq (tuple η ι))
  have hsq : Measurable fun z => ENNReal.ofReal (‖gaussH z‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp (continuous_gaussH.norm.pow 2).measurable
  have mDg : Measurable Dg := measurable_lintegral_conf hsq
  have mP : Measurable P :=
    measurable_occSum 2 (F := fun y => ENNReal.ofReal (Fq y.1)) (measurable_Fp.comp measurable_fst)
  have mN : Measurable N :=
    measurable_occSum 2 (F := fun y => ENNReal.ofReal (-Fq y.1)) (measurable_Fn.comp measurable_fst)
  have lDg : ∫⁻ η, Dg η ∂palmLaw = ENNReal.ofReal (13 / 54) := by
    simp only [Dg]
    rw [lintegral_palmLaw_sum hsq, ← integral_Gj,
      ofReal_integral_eq_lintegral_ofReal integrable_Gj
        (Filter.Eventually.of_forall fun z => mul_nonneg (by positivity) (resInt_nonneg z))]
    refine lintegral_congr fun z => ?_
    rw [Gj, ENNReal.ofReal_mul (by positivity)]
    rfl
  have lP : ∫⁻ η, P η ∂palmLaw = ∫⁻ q, ENNReal.ofReal (Fq q * rho2 q) := by
    simp only [P]
    rw [PalmCorollary.lintegral_palmLaw_ordered 2 measurable_Fp]
    refine lintegral_congr fun q => ?_
    rw [rootedDensity_two, ← ENNReal.ofReal_mul' (rho2_nonneg q)]
  have lN : ∫⁻ η, N η ∂palmLaw = ∫⁻ q, ENNReal.ofReal (-(Fq q * rho2 q)) := by
    simp only [N]
    rw [PalmCorollary.lintegral_palmLaw_ordered 2 measurable_Fn]
    refine lintegral_congr fun q => ?_
    rw [rootedDensity_two, ← ENNReal.ofReal_mul' (rho2_nonneg q), neg_mul]
  have fDg : ∫⁻ η, Dg η ∂palmLaw ≠ ⊤ := by rw [lDg]; exact ENNReal.ofReal_ne_top
  have fP : ∫⁻ η, P η ∂palmLaw ≠ ⊤ := by
    rw [lP]; exact integrable_Fq_rho2.lintegral_lt_top.ne
  have fN : ∫⁻ η, N η ∂palmLaw ≠ ⊤ := by
    rw [lN]; exact integrable_Fq_rho2.neg.lintegral_lt_top.ne
  have iDg := integrable_toReal_of_lintegral_ne_top mDg.aemeasurable fDg
  have iP := integrable_toReal_of_lintegral_ne_top mP.aemeasurable fP
  have iN := integrable_toReal_of_lintegral_ne_top mN.aemeasurable fN
  have hae : (fun η => ‖gaussTrial.D η‖ ^ 2) =ᵐ[palmLaw]
      fun η => (Dg η).toReal + (P η).toReal - (N η).toReal := by
    filter_upwards [ae_integrable_gaussH] with η hη
    exact norm_sq_D_eq hη
  have e1 : ∫ η, (Dg η).toReal + (P η).toReal - (N η).toReal ∂palmLaw =
      (∫ η, (Dg η).toReal + (P η).toReal ∂palmLaw) - ∫ η, (N η).toReal ∂palmLaw :=
    integral_sub (iDg.add iP) iN
  have e2 : ∫ η, (Dg η).toReal + (P η).toReal ∂palmLaw =
      (∫ η, (Dg η).toReal ∂palmLaw) + ∫ η, (P η).toReal ∂palmLaw := integral_add iDg iP
  rw [integral_congr_ae hae, e1, e2,
    integral_toReal mDg.aemeasurable (ae_lt_top mDg fDg),
    integral_toReal mP.aemeasurable (ae_lt_top mP fP),
    integral_toReal mN.aemeasurable (ae_lt_top mN fN), lDg, lP, lN, add_sub_assoc,
    ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part integrable_Fq_rho2,
    integral_Fq_rho2, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-! ## 8. Consequences for node dS0 -/

/-- `GaussTrialFacts` with the `secondD` field discharged. -/
theorem gaussTrialFacts_of (hv : MemLp gaussTrial.val 2 palmLaw)
    (hD : MemLp gaussTrial.D 2 palmLaw)
    (hmem : gaussTrial.toH3 (ν := palmLaw) (νs := GinInst.νs) ⟨hv, hD, gauss_grad_memLp⟩ ∈
      relaxedGraph palmLaw GinInst.νs (trialGraph palmLaw GinInst.νs (GinInst.kin.trials Csector))) :
    GaussTrialFacts :=
  ⟨hv, hD, hmem, gauss_secondD⟩

/-- `d ≤ 41/47` from the two remaining inputs (`L²` and graph membership). -/
theorem dCoef_le_41_47' (hv : MemLp gaussTrial.val 2 palmLaw)
    (hD : MemLp gaussTrial.D 2 palmLaw)
    (hmem : gaussTrial.toH3 (ν := palmLaw) (νs := GinInst.νs) ⟨hv, hD, gauss_grad_memLp⟩ ∈
      relaxedGraph palmLaw GinInst.νs (trialGraph palmLaw GinInst.νs (GinInst.kin.trials Csector))) :
    dCoef ≤ 41 / 47 :=
  dCoef_le_41_47 (gaussTrialFacts_of hv hD hmem)

/-- Node dS0 (all six conjuncts) from the two remaining inputs. -/
theorem staticDS0_of_L2_mem (hv : MemLp gaussTrial.val 2 palmLaw)
    (hD : MemLp gaussTrial.D 2 palmLaw)
    (hmem : gaussTrial.toH3 (ν := palmLaw) (νs := GinInst.νs) ⟨hv, hD, gauss_grad_memLp⟩ ∈
      relaxedGraph palmLaw GinInst.νs (trialGraph palmLaw GinInst.νs (GinInst.kin.trials Csector))) :
    StaticDS0 T1a.witness :=
  staticDS0_of_gaussTrialFacts (gaussTrialFacts_of hv hD hmem)

end

end Ginibre.Static.GaussSecond
