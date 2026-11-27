import Ginibre.Fluct.T2FibreDecay
import Ginibre.Fluct.T2TiltedBranch
import Ginibre.Fluct.PalmGapAssembly
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The Fourier comparator for the physical scaled law, in angular frequency. -/

noncomputable section

namespace Ginibre.Fluct.T2

open MeasureTheory ProbabilityTheory Filter Set
open Ginibre.Fluct.T2.Core
open scoped NNReal ENNReal Topology RealInnerProductSpace ComplexInnerProductSpace

def varianceNN : ℝ≥0 := d.toNNReal
def gD : ℝ → ℝ := gaussianPDFReal 0 varianceNN
def pD (z : ℂ) : ℝ := gD z.re * gD z.im

section Densities

open Laplacian

def correction {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (p : V → ℝ) (K : ℝ) (x : V) : ℝ :=
  c * (Δ p) x + K * (Δ (Δ p)) x

def nextCorrection {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (p : V → ℝ) (K a₄ l₆ : ℝ) (x : V) : ℝ :=
  a₄ * (Δ (Δ p)) x + (l₆ + c * K) * (Δ (Δ (Δ p))) x +
    (K ^ 2 / 2) * (Δ (Δ (Δ (Δ p)))) x

def approx {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (p : V → ℝ) (K T : ℝ) (x : V) : ℝ :=
  p x + correction p K x / T

def approxTwo {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (p : V → ℝ) (K a₄ l₆ T : ℝ) (x : V) : ℝ :=
  approx p K T x + nextCorrection p K a₄ l₆ x / T ^ 2

end Densities

def fourierTwo (L : ModeData) (T s : ℝ) : ℂ :=
  (Real.exp (-d*s^2/2) *
    (1 + (-c*s^2 + L.K*s^4)/T +
      (L.a₄*s^4 - (L.l₆+c*L.K)*s^6 + L.K^2/2*s^8)/T^2) : ℝ)

/-- Three frequency regions for the actual planar characteristic function.
Scalar projection uses `ξ e`, preserving `|ξ|`. -/
def E1Fourier (L : ModeData) : Prop :=
  ∃ B b δ T₀ : ℝ, 0 ≤ B ∧ 0 < b ∧ 0 < δ ∧ 1 ≤ T₀ ∧
    ∀ (T : ℝ), T₀ ≤ T → ∀ ξ : ℂ,
    let s := ‖ξ‖
    (s ≤ T ^ (1 / 8 : ℝ) →
      ‖charAngular (scaledLaw T) ξ - fourierTwo L T s‖ ≤
        B * (1+s)^12 * Real.exp (-b*s^2) / T^3 + B * Real.exp (-b*T)) ∧
    (T ^ (1 / 8 : ℝ) < s → s ≤ δ * Real.sqrt T →
      ‖charAngular (scaledLaw T) ξ - fourierTwo L T s‖ ≤
        B * Real.exp (-b*s^2)) ∧
    (δ * Real.sqrt T < s →
      ‖charAngular (scaledLaw T) ξ‖ ≤ B * Real.exp (-b*T))

section Smoothing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasureSpace V]

def Mollifier (κ : V → ℝ) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞)) κ ∧ (∀ x, 0 ≤ κ x) ∧
  (∀ x, 1 < ‖x‖ → κ x = 0) ∧ Integrable κ ∧ (∫ x, κ x) = 1 ∧
  Integrable (fun ξ => ∫ x, Complex.exp ((inner ℝ ξ x : ℂ) * Complex.I) * (κ x : ℂ))

def smoothKernel (n : ℕ) (κ : V → ℝ) (ε : ℝ) (x : V) : ℝ :=
  κ (ε⁻¹ • x) / ε^n
def smoothProb (n : ℕ) (κ : V → ℝ) (ε : ℝ) (m : Measure V) (x : V) : ℝ :=
  ∫ y, smoothKernel n κ ε (x-y) ∂m
def smoothSigned (n : ℕ) (κ : V → ℝ) (ε : ℝ) (p : V → ℝ) (x : V) : ℝ :=
  ∫ y, smoothKernel n κ ε (x-y) * p y

def E1SmoothOn (n : ℕ) (κ p : V → ℝ) (m : ℝ → Measure V) (L : ModeData) : Prop :=
  Mollifier κ ∧ Integrable (nextCorrection p L.K L.a₄ L.l₆) ∧
  ∃ B T₀ : ℝ, 0 ≤ B ∧ 1 ≤ T₀ ∧ ∀ (T : ℝ), T₀ ≤ T → ∀ x : V,
    |smoothProb n κ (T^3)⁻¹ (m T) x -
      smoothSigned n κ (T^3)⁻¹ (approxTwo p L.K L.a₄ L.l₆ T) x| ≤ B / T^3

end Smoothing

structure Mollifiers where
  planar : ℂ → ℝ
  real : ℝ → ℝ

def E1 (L : ModeData) (κ : Mollifiers) : Prop :=
  E1Fourier L ∧ E1SmoothOn 2 κ.planar pD scaledLaw L ∧
  ∀ e : ℂ, ‖e‖ = 1 → E1SmoothOn 1 κ.real gD (scaledDirLaw e) L

private theorem diffusion_pos : 0 < d :=
  Ginibre.Static.DS0.staticDS0.1.trans_le Ginibre.Static.DS0.staticDS0.2.2.2.1

/-- The exterior E1 bound on the physical law, without a Palm-gap premise. -/
theorem ginInf_fourier_outer (δ : ℝ) (hδ : 0 < δ) (T : ℝ) (hT : 0 < T) (ξ : ℂ)
    (hξ : δ * Real.sqrt T ≤ ‖ξ‖) :
    ‖charAngular (scaledLaw T) ξ‖ ≤ Real.exp (-(δ^2 / (4 + δ^2)) * T) :=
  ginInf_scaled_charAngular_outer_of_intrinsic Palm.p5Targets_holds.1 δ hδ T hT ξ hξ

private theorem gaussian_pow_bound (m : ℕ) {a s : ℝ} (ha : 0 < a) (_hs : 0 ≤ s) :
    s ^ (2*m) * Real.exp (-a*s^2) ≤ (m.factorial : ℝ) / a^m := by
  have h := Real.pow_div_factorial_le_exp (a*s^2) (by positivity) m
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-a * s^2))
  rw [← Real.exp_add, show a * s^2 + -a * s^2 = 0 by ring, Real.exp_zero] at h'
  rw [mul_pow, ← pow_mul] at h'
  rw [div_mul_eq_mul_div] at h'
  have hh := (div_le_iff₀ (by positivity : 0 < (m.factorial : ℝ))).mp h'
  apply (le_div_iff₀ (pow_pos ha _)).mpr
  simpa only [one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using hh


private theorem fourierTwo_decay (L : ModeData) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T s : ℝ, 1 ≤ T → 0 ≤ s →
      ‖fourierTwo L T s‖ ≤ B * Real.exp (-(d/4)*s^2) := by
  let a : ℝ := d / 4
  have ha : 0 < a := by dsimp [a]; linarith [diffusion_pos]
  let C : ℝ := 1 + |c| + |L.K| + |L.a₄| + |L.l₆+c*L.K| + L.K^2/2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C * (1 + ((4 : ℕ).factorial : ℝ) / a^4), by positivity, ?_⟩
  intro T s hT hs
  have hb (j : ℕ) (hj : j ≤ 8) : s^j ≤ 1+s^8 := by
    by_cases h : s ≤ 1
    · have hpow : s^j ≤ 1 := pow_le_one₀ hs h
      linarith [pow_nonneg hs 8]
    · linarith [pow_le_pow_right₀ (le_of_not_ge h) hj, sq_nonneg (0 : ℝ)]
  have hT' : 1 ≤ T^2 := by nlinarith
  have hdiv (x : ℝ) {t : ℝ} (ht : 1 ≤ t) : |x/t| ≤ |x| := by
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ t)]
    exact div_le_self (abs_nonneg _) ht
  let P : ℝ := 1 + (-c*s^2 + L.K*s^4)/T +
      (L.a₄*s^4 - (L.l₆+c*L.K)*s^6 + L.K^2/2*s^8)/T^2
  have hP : |P| ≤ C * (1+s^8) := by
    have h1 : |(-c*s^2 + L.K*s^4)/T| ≤ |c| *s^2 + |L.K| *s^4 := by
      apply (hdiv _ hT).trans
      have h := abs_add_le (-c*s^2) (L.K*s^4)
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (pow_nonneg hs 2),
        abs_of_nonneg (pow_nonneg hs 4)] at h
      exact h
    have h2 : |(L.a₄*s^4 - (L.l₆+c*L.K)*s^6 + L.K^2/2*s^8)/T^2| ≤
        |L.a₄| *s^4 + |L.l₆+c*L.K| *s^6 + L.K^2/2*s^8 := by
      apply (hdiv _ hT').trans
      have h := abs_add_le (L.a₄*s^4 - (L.l₆+c*L.K)*s^6) (L.K^2/2*s^8)
      exact h.trans (by
        rw [abs_of_nonneg (by positivity : 0 ≤ L.K^2/2*s^8)]
        apply add_le_add _ le_rfl
        have h' := abs_add_le (L.a₄*s^4) (-((L.l₆+c*L.K)*s^6))
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hs 4),
          abs_of_nonneg (pow_nonneg hs 6)] at h'
        exact h')
    have hP' := (abs_add_le (1 + (-c*s^2 + L.K*s^4)/T)
      ((L.a₄*s^4 - (L.l₆+c*L.K)*s^6 + L.K^2/2*s^8)/T^2)).trans
      (add_le_add ((abs_add_le 1 _).trans (add_le_add le_rfl h1)) h2)
    change |P| ≤ _ at hP'
    simp only [abs_one] at hP'
    refine hP'.trans ?_
    dsimp only [C]
    calc
      _ ≤ (1+s^8) + (|c| *(1+s^8)+|L.K| *(1+s^8)) +
            (|L.a₄| *(1+s^8)+|L.l₆+c*L.K| *(1+s^8)+L.K^2/2*(1+s^8)) := by
        gcongr
        all_goals first | exact hb _ (by decide) | linarith [pow_nonneg hs 8]
      _ = _ := by ring
  have hE : Real.exp (-d*s^2/2) = Real.exp (-a*s^2) * Real.exp (-a*s^2) := by
    rw [← Real.exp_add]; congr 1; dsimp [a]; ring
  have hg := gaussian_pow_bound 4 ha hs
  change s^8 * Real.exp (-a*s^2) ≤ _ at hg
  have he : Real.exp (-a*s^2) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
  rw [fourierTwo, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), hE]
  change _ * |P| ≤ _
  change _ ≤ _ * Real.exp (-a*s^2)
  calc
    _ ≤ (Real.exp (-a*s^2) * Real.exp (-a*s^2)) * (C*(1+s^8)) := by gcongr
    _ = C * (Real.exp (-a*s^2) + s^8 * Real.exp (-a*s^2)) * Real.exp (-a*s^2) := by ring
    _ ≤ _ := by gcongr

/-- The intermediate comparison bound holds throughout the inner disk of
physical frequencies. -/
theorem ginInf_fourier_middle (L : ModeData) (δ : ℝ) (hδ : 0 < δ) :
    ∃ B b : ℝ, 0 ≤ B ∧ 0 < b ∧ ∀ T : ℝ, 1 ≤ T → ∀ ξ : ℂ,
      ‖ξ‖ ≤ δ * Real.sqrt T →
      ‖charAngular (scaledLaw T) ξ - fourierTwo L T ‖ξ‖‖ ≤ B * Real.exp (-b*‖ξ‖^2) := by
  obtain ⟨C, hC, hcomp⟩ := fourierTwo_decay L
  let b := min (d/4) (1/(4+δ^2))
  have hb : 0 < b := lt_min (by linarith [diffusion_pos]) (by positivity)
  refine ⟨1+C, b, by positivity, hb, ?_⟩
  intro T hT ξ hξ
  have hTp : 0 < T := by linarith
  have hsq : ‖ξ‖^2 / T ≤ δ^2 := by
    apply (div_le_iff₀ hTp).mpr
    have h := pow_le_pow_left₀ (norm_nonneg _) hξ 2
    rwa [mul_pow, Real.sq_sqrt hTp.le] at h
  have haq : ‖charAngular (scaledLaw T) ξ‖ ≤ Real.exp (-b*‖ξ‖^2) := by
    refine (ginInf_scaled_charAngular_decay_of_intrinsic Palm.p5Targets_holds.1 T hTp ξ).trans
      (Real.exp_le_exp.mpr ?_)
    have hden : 0 < 4 + ‖ξ‖^2 / T := by positivity
    have hh : b ≤ 1/(4+‖ξ‖^2/T) := (min_le_right ..).trans (one_div_le_one_div_of_le hden (by linarith))
    rw [neg_div, div_eq_mul_inv, show -b*‖ξ‖^2 = -(‖ξ‖^2*b) by ring, ← neg_mul]
    have h := mul_le_mul_of_nonneg_left hh (sq_nonneg ‖ξ‖)
    simpa only [one_div, neg_mul] using neg_le_neg h
  have hcq : ‖fourierTwo L T ‖ξ‖‖ ≤ C * Real.exp (-b*‖ξ‖^2) := by
    refine (hcomp T ‖ξ‖ hT (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) hC)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _)
  exact (norm_sub_le _ _).trans ((add_le_add haq hcq).trans_eq (by ring))


private theorem abs_add_add_le (x y z : ℝ) : |x+y+z| ≤ |x| + |y| + |z| :=
  (abs_add_le (x+y) z).trans (add_le_add (abs_add_le x y) le_rfl)

private theorem exp_quadratic_error {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1+x+x^2/2)| ≤ |x|^3 := by
  have h := Real.exp_bound hx (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have he : |Real.exp x - (1 + x + x^2/2)| ≤ |x|^3 * (2/9 : ℝ) := by
    convert h using 2
  exact he.trans (mul_le_of_le_one_right (by positivity) (by norm_num))

/-- The second-order product expansion in a dimensionless small parameter.
Both input errors are cubic. The mixed term is the product of the two linear
coefficients. -/
private theorem exp_amp_second_order (C q a b x y r e : ℝ) (hC : 0 ≤ C)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hsmall : 3*C*q ≤ 1)
    (ha : |a| ≤ C*q) (hb : |b| ≤ C*q^2)
    (hx : |x| ≤ C*q) (hy : |y| ≤ C*q^2)
    (hr : |r| ≤ C*q^3) (he : |e| ≤ C*q^3) :
    |(1+a+b+e)*Real.exp (x+y+r) - (1+a+x+b+y+x^2/2+a*x)| ≤
      ((1+3*C)*((3*C)^3+4*C^2+C) +
        C*(1+2*C+C^2/2) + C*(C+C^2/2) + C*(2*C+C^2/2)) * q^3 := by
  have hq2 : q^2 ≤ q := by nlinarith only [mul_nonneg hq (sub_nonneg.mpr hq1)]
  have hq3 : q^3 ≤ q^2 := by nlinarith only [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq1)]
  have hcy : C*q^2 ≤ C*q := mul_le_mul_of_nonneg_left hq2 hC
  have hcr : C*q^3 ≤ C*q^2 := mul_le_mul_of_nonneg_left hq3 hC
  have hCq : C*q ≤ C := mul_le_of_le_one_right hC hq1
  have hCq2 : C*q^2 ≤ C := hcy.trans hCq
  have hCq3 : C*q^3 ≤ C := hcr.trans hCq2
  set z := x+y+r
  set P := 1+x+y+x^2/2
  have hz : |z| ≤ 3*C*q := (abs_add_add_le x y r).trans (by linarith)
  have hzx : |z-x| ≤ 2*C*q^2 := by
    rw [show z-x = y+r by dsimp [z]; ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hzpx : |z+x| ≤ 4*C*q := (abs_add_le _ _).trans (by linarith)
  have hzs : |z^2-x^2| ≤ 8*C^2*q^3 := by
    rw [show z^2-x^2 = (z-x)*(z+x) by ring, abs_mul]
    exact (mul_le_mul hzx hzpx (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hE : |Real.exp z - P| ≤ ((3*C)^3+4*C^2+C)*q^3 := by
    have ht := exp_quadratic_error (hz.trans hsmall)
    rw [show Real.exp z - P =
        (Real.exp z - (1+z+z^2/2)) + (z^2-x^2)/2 + r by dsimp [P,z]; ring]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hz 3
    have hhalf : |(z^2-x^2)/2| ≤ 8*C^2*q^3/2 := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact div_le_div_of_nonneg_right hzs (by norm_num)
    exact (abs_add_add_le _ _ _).trans
      ((add_le_add (add_le_add (ht.trans hpow) hhalf) hr).trans_eq (by ring))
  have hAmp : |1+a+b+e| ≤ 1+3*C := by
    refine (abs_add_add_le (1+a) b e).trans
      ((add_le_add (add_le_add (abs_add_le 1 a) le_rfl) le_rfl).trans ?_)
    rw [abs_one]
    linarith
  have hxx : x^2 ≤ C^2*q^2 := by
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hJ : |y+x^2/2| ≤ (C+C^2/2)*q^2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ x^2/2)]
    nlinarith only [hy, hxx]
  have hL : |x+y+x^2/2| ≤ (2*C+C^2/2)*q := by
    rw [add_assoc]
    refine (abs_add_le _ _).trans ?_
    have h := mul_le_mul_of_nonneg_left hq2 (show 0 ≤ C+C^2/2 by positivity)
    nlinarith only [hx, hJ, h]
  have hP : |P| ≤ 1+2*C+C^2/2 := by
    rw [show P = 1+(x+y+x^2/2) by dsimp [P]; ring]
    refine (abs_add_le _ _).trans ?_
    have h := mul_le_of_le_one_right (show 0 ≤ 2*C+C^2/2 by positivity) hq1
    rw [abs_one]
    linarith
  rw [show (1+a+b+e)*Real.exp (x+y+r) - (1+a+x+b+y+x^2/2+a*x) =
      (1+a+b+e)*(Real.exp z - P) + (e*P + a*(y+x^2/2) + b*(x+y+x^2/2)) by
      dsimp [z,P]; ring]
  have ht : |(1+a+b+e)*(Real.exp z - P)| ≤
      (1+3*C)*(((3*C)^3+4*C^2+C)*q^3) := by
    rw [abs_mul]
    exact mul_le_mul hAmp hE (abs_nonneg _) (by positivity)
  have h₁ : |e*P| ≤ (C*q^3)*(1+2*C+C^2/2) := by
    rw [abs_mul]
    exact mul_le_mul he hP (abs_nonneg _) (by positivity)
  have h₂ : |a*(y+x^2/2)| ≤ (C*q)*((C+C^2/2)*q^2) := by
    rw [abs_mul]
    exact mul_le_mul ha hJ (abs_nonneg _) (by positivity)
  have h₃ : |b*(x+y+x^2/2)| ≤ (C*q^2)*((2*C+C^2/2)*q) := by
    rw [abs_mul]
    exact mul_le_mul hb hL (abs_nonneg _) (by positivity)
  exact (abs_add_le _ _).trans
    ((add_le_add ht ((abs_add_add_le _ _ _).trans (add_le_add (add_le_add h₁ h₂) h₃))).trans_eq (by ring))


private theorem scale_power_bound {s T : ℝ} (hs : 0 ≤ s) (hT : 0 < T)
    {j n : ℕ} (hj : j ≤ 4*n) :
    s^j / T^n ≤ ((1+s)^4/T)^n := by
  rw [div_pow, ← pow_mul]
  exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ hs (by linarith : s ≤ 1+s) j).trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+s) hj)) (by positivity)

private theorem near_frequency_scales {T s : ℝ} (hT : 1 ≤ T) (hs : 0 ≤ s)
    (hnear : s ≤ T ^ (1/8 : ℝ)) :
    (1+s)^4/T ≤ 16*T^(-(1/2) : ℝ) ∧
      (Real.sqrt T)⁻¹*s ≤ T^(-(3/8) : ℝ) := by
  have ht : 0 < T := by linarith
  have h1 : 1 ≤ T^(1/8 : ℝ) := Real.one_le_rpow hT (by norm_num)
  have hp : (T^(1/8 : ℝ))^4 = T^(1/2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    norm_num
  have hh := pow_le_pow_left₀ (show 0 ≤ 1+s by positivity)
    (show 1+s ≤ 2*T^(1/8 : ℝ) by linarith) 4
  rw [mul_pow, hp] at hh
  constructor
  · calc
      _ ≤ (2:ℝ)^4 * T^(1/2 : ℝ) / T := div_le_div_of_nonneg_right hh ht.le
      _ = _ := by
        rw [mul_div_assoc, show T^(1/2:ℝ)/T = T^(-(1/2):ℝ) by
          conv_lhs => arg 2; rw [← Real.rpow_one T]
          rw [← Real.rpow_sub ht]
          congr 1
          norm_num]
        norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le]
    calc
      _ ≤ T^(-(1/2) : ℝ) * T^(1/8 : ℝ) := mul_le_mul_of_nonneg_left hnear (by positivity)
      _ = _ := by rw [← Real.rpow_add ht]; congr 1; norm_num

open private charAngular_scaledLaw_eq decay_pathPairing_one from Ginibre.Fluct.T2FibreDecay

/-- Exact low-frequency expansion on the physical law. The constants in the
additional spectral terms are the Taylor coefficients of the same branch as F2. -/
private theorem low_frequency (L : ModeData) (u : D) (hF2 : F2 L u)
    (hF3 : F3Real fibreData L) :
    ∃ B b T₀ : ℝ, 0 ≤ B ∧ 0 < b ∧ 1 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ ξ : ℂ, ‖ξ‖ ≤ T^(1/8 : ℝ) →
        ‖charAngular (scaledLaw T) ξ - fourierTwo L T ‖ξ‖‖ ≤
          B*(1+‖ξ‖)^12*Real.exp (-d/2*‖ξ‖^2)/T^3 + B*Real.exp (-b*T) := by
  obtain ⟨A, hA, hTaylor⟩ := hF2.2.2.2.2.2.1
  obtain ⟨b, B, hb, hB, hmode⟩ := hF3.2
  let C := 1 + A + |c| + |L.K| + |L.a₄| + |L.l₆|
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [abs_nonneg c, abs_nonneg L.K, abs_nonneg L.a₄, abs_nonneg L.l₆]
  let E : ℝ := (1+3*C)*((3*C)^3+4*C^2+C) + C*(1+2*C+C^2/2) +
      C*(C+C^2/2) + C*(2*C+C^2/2)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hqL : Tendsto (fun T : ℝ => 16*T^(-(1/2) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).const_mul 16
  have hkL := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/8)
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1:ℝ)).and
      ((hqL.eventually (gt_mem_nhds (show 0 < 1/(3*C) by positivity))).and
        (hkL.eventually (gt_mem_nhds hF2.2.1))))
  refine ⟨max B E, b, max 1 T₀, hB.trans (le_max_left _ _), hb, le_max_left _ _, ?_⟩
  intro T hT ξ hξ
  obtain ⟨hT1, hqsmall, hksmall⟩ := hT₀ T ((le_max_right _ _).trans hT)
  have ht : 0 < T := by linarith
  let s : ℝ := ‖ξ‖
  let k : ℂ := (Real.sqrt T)⁻¹ • ξ
  let q : ℝ := (1+s)^4/T
  have hs : 0 ≤ s := norm_nonneg _
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hkn : ‖k‖ = (Real.sqrt T)⁻¹*s := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  obtain ⟨hqs,hks⟩ := near_frequency_scales hT1 hs hξ
  have h3C : 0 < 3*C := by positivity
  have hqsmall' : 3*C*q ≤ 1 := by
    simpa only [mul_comm (3*C) q] using
      ((lt_div_iff₀ h3C).mp (hqs.trans_lt hqsmall)).le
  have hq1 : q ≤ 1 := by
    nlinarith only [hqsmall', mul_nonneg hq (show 0 ≤ 3*C-1 by linarith)]
  have hk : ‖k‖ < L.frequencyRadius := by rw [hkn]; exact hks.trans_lt hksmall
  have hk2 : ‖k‖^2 = s^2/T := by
    rw [hkn, mul_pow, inv_pow, Real.sq_sqrt ht.le, div_eq_inv_mul]
  have hk4 : ‖k‖^4 = s^4/T^2 := by
    have h := congrArg (fun x : ℝ => x^2) hk2
    change (‖k‖^2)^2 = (s^2/T)^2 at h
    simpa only [div_pow, ← pow_mul] using h
  have hk6 : ‖k‖^6 = s^6/T^3 := by
    have h := congrArg (fun x : ℝ => x^3) hk2
    change (‖k‖^2)^3 = (s^2/T)^3 at h
    simpa only [div_pow, ← pow_mul] using h
  have hk8 : ‖k‖^8 = s^8/T^4 := by
    have h := congrArg (fun x : ℝ => x^4) hk2
    change (‖k‖^2)^4 = (s^2/T)^4 at h
    simpa only [div_pow, ← pow_mul] using h
  obtain ⟨hrate,hamp⟩ := hTaylor k hk
  rw [hk2,hk4,hk6,hk8] at hrate
  rw [hk2,hk4,hk6] at hamp
  let a := -c*(s^2/T)
  let a₂ := L.a₄*(s^4/T^2)
  let x := L.K*(s^4/T)
  let y := -L.l₆*(s^6/T^2)
  let r := -T*(L.eigenvalue k - (d*(s^2/T)/2 - L.K*(s^4/T^2) + L.l₆*(s^6/T^3)))
  let e := amp L k - (1 + a + a₂)
  have hc : |c| ≤ C := by dsimp [C]; linarith [abs_nonneg L.K, abs_nonneg L.a₄, abs_nonneg L.l₆]
  have hK : |L.K| ≤ C := by dsimp [C]; linarith [abs_nonneg c, abs_nonneg L.a₄, abs_nonneg L.l₆]
  have ha₄ : |L.a₄| ≤ C := by dsimp [C]; linarith [abs_nonneg c, abs_nonneg L.K, abs_nonneg L.l₆]
  have hl₆ : |L.l₆| ≤ C := by dsimp [C]; linarith [abs_nonneg c, abs_nonneg L.K, abs_nonneg L.a₄]
  have hAC : A ≤ C := by dsimp [C]; linarith [abs_nonneg c, abs_nonneg L.K, abs_nonneg L.a₄, abs_nonneg L.l₆]
  have hcoef (g : ℝ) (hg : |g| ≤ C) (j n : ℕ) (hjn : j ≤ 4*n) : |g*(s^j/T^n)| ≤ C*q^n := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s^j/T^n)]
    exact mul_le_mul hg (scale_power_bound hs ht hjn) (by positivity) (by linarith)
  have ha : |a| ≤ C*q := by
    simpa [a, pow_one] using hcoef (-c) (by simpa using hc) 2 1 (by decide)
  have ha₂ : |a₂| ≤ C*q^2 := hcoef _ ha₄ 4 2 (by decide)
  have hx : |x| ≤ C*q := by simpa [x, pow_one] using hcoef _ hK 4 1 (by decide)
  have hy : |y| ≤ C*q^2 := hcoef _ (by simpa using hl₆) 6 2 (by decide)
  have hr : |r| ≤ C*q^3 := by
    have heq : T*(A*(s^8/T^4)) = A*(s^8/T^3) := by field_simp
    unfold r
    rw [abs_mul, abs_neg, abs_of_nonneg ht.le]
    exact (mul_le_mul_of_nonneg_left hrate ht.le).trans (heq.le.trans
      (by simpa only [abs_mul, abs_of_nonneg hA, abs_of_nonneg (show 0 ≤ s^8/T^3 by positivity)] using hcoef A (by simpa [abs_of_nonneg hA] using hAC) 8 3 (by decide)))
  have he : |e| ≤ C*q^3 := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right hAC (by positivity)).trans
      (mul_le_mul_of_nonneg_left (scale_power_bound hs ht (by decide : 6 ≤ 4*3)) (by linarith)))
    convert hamp using 2
    dsimp [e, a, a₂]
    ring
  have hexp := exp_amp_second_order C q a a₂ x y r e (by linarith) hq hq1 hqsmall' ha ha₂ hx hy hr he
  have hfactor : -(T*L.eigenvalue k) = -d*s^2/2 + (x+y+r) := by
    dsimp [x,y,r]
    field_simp
    ring
  have hF : (amp L k * Real.exp (-T*L.eigenvalue k) : ℝ) -
      (Real.exp (-d*s^2/2) *
        (1 + (-c*s^2 + L.K*s^4)/T +
          (L.a₄*s^4 - (L.l₆+c*L.K)*s^6 + L.K^2/2*s^8)/T^2)) =
      Real.exp (-d*s^2/2) *
        ((1+a+a₂+e)*Real.exp (x+y+r) - (1+a+x+a₂+y+x^2/2+a*x)) := by
    rw [show -T*L.eigenvalue k = -(T*L.eigenvalue k) by ring, hfactor, Real.exp_add]
    dsimp [a,a₂,x,y,e]
    ring
  have hpred : ‖((amp L k * Real.exp (-T*L.eigenvalue k) : ℝ) : ℂ) -
      fourierTwo L T s‖ ≤ max B E * (1+s)^12 * Real.exp (-d/2*s^2) / T^3 := by
    rw [fourierTwo, ← Complex.ofReal_sub, hF, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have hv := mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg (-d*s^2/2))
    change _ ≤ Real.exp (-d*s^2/2) * (E*q^3) at hv
    refine hv.trans ?_
    have hh := mul_le_mul_of_nonneg_right (le_max_right B E) (show 0 ≤ q^3 by positivity)
    calc
      _ ≤ Real.exp (-d*s^2/2) * (max B E*q^3) :=
        mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _)
      _ = _ := by
        dsimp only [q]
        rw [div_pow, ← pow_mul, show -d*s^2/2 = -d/2*s^2 by ring]
        ring
  have hm := hmode k T.toNNReal hk
  rw [Real.coe_toNNReal _ ht.le] at hm
  rw [charAngular_scaledLaw_eq, decay_pathPairing_one]
  change ‖inner ℂ oneC (fibreData.semigroup k T.toNNReal oneC) - fourierTwo L T s‖ ≤ _
  calc
    _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ ((amp L k * Real.exp (-T*L.eigenvalue k) : ℝ) : ℂ) _
    _ ≤ _ := (add_le_add hm hpred).trans (by
      have h := mul_le_mul_of_nonneg_right (le_max_left B E) (Real.exp_nonneg (-b*T))
      linarith)


private theorem e1Fourier_of_modes (L : ModeData) (u : D) (hF2 : F2 L u)
    (hF3 : F3Real fibreData L) : E1Fourier L := by
  obtain ⟨A, a, T₁, hA, ha, hT₁, hnear⟩ := low_frequency L u hF2 hF3
  obtain ⟨C, b, hC, hb, hmid⟩ := ginInf_fourier_middle L 1 one_pos
  let β := min (d/2) (min a (min b (1/5)))
  have hβ : 0 < β := lt_min (by linarith [diffusion_pos]) (lt_min ha (lt_min hb (by norm_num)))
  let B := max 1 (max A C)
  have hBA : A ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBC : C ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hβd : β ≤ d/2 := min_le_left _ _
  have hβa : β ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hβb : β ≤ b := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hβo : β ≤ 1/5 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨B, β, 1, T₁, by linarith, hβ, one_pos, hT₁, ?_⟩
  intro T hT ξ
  have hT1 := hT₁.trans hT
  have ht : 0 < T := by linarith
  have hdec {x r : ℝ} (hx : 0 ≤ x) (hr : β ≤ r) :
      Real.exp (-r*x) ≤ Real.exp (-β*x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) hx)
  refine ⟨fun hξ => (hnear T hT ξ hξ).trans ?_, fun _ hξ => ?_, fun hξ => ?_⟩
  · change _ ≤ B*(1+‖ξ‖)^12*Real.exp (-β*‖ξ‖^2)/T^3 + B*Real.exp (-β*T)
    refine add_le_add ?_ (mul_le_mul hBA (hdec ht.le hβa) (Real.exp_nonneg _) (by linarith))
    exact div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hBA (by positivity))
        (by simpa only [neg_div] using hdec (sq_nonneg ‖ξ‖) hβd) (Real.exp_nonneg _) (by positivity)) (by positivity)
  · apply (hmid T hT1 ξ hξ).trans
    exact mul_le_mul hBC (hdec (sq_nonneg _) hβb) (Real.exp_nonneg _) (by linarith)
  · have h := ginInf_fourier_outer 1 one_pos T ht ξ hξ.le
    norm_num at h
    exact h.trans (by
      simpa only [one_mul, neg_mul] using mul_le_mul hB1 (hdec ht.le hβo) (Real.exp_nonneg _) (by linarith))

/-- The actual tilted branch admits the contract's three Fourier bounds.
Its coefficients are the branch Taylor coefficients. -/
theorem ginInf_E1Fourier : ∃ (L : ModeData) (u : D),
    F2 L u ∧ F3Real fibreData L ∧ E1Fourier L := by
  obtain ⟨L, u, hF2, hF3⟩ := tilted_F2_F3Real Palm.p5Targets_holds.1
  exact ⟨L, u, hF2, hF3, e1Fourier_of_modes L u hF2 hF3⟩


section Inversion

open Laplacian FourierTransform
open scoped SchwartzMap ContDiff
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def gaussian (a : ℝ) (x : V) : ℝ := Real.exp (-a*‖x‖^2)

private theorem gaussian_smooth (a : ℝ) : ContDiff ℝ ∞ (gaussian a : V → ℝ) :=
  Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.norm_sq ℝ))

private theorem gaussian_deriv (a : ℝ) (x : V) :
    fderiv ℝ (gaussian a) x = gaussian a x • ((-2*a) • innerSL ℝ x) := by
  have h := (Real.hasDerivAt_exp (-a*‖x‖^2)).comp_hasFDerivAt x
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-a))
  change fderiv ℝ (Real.exp ∘ fun y : V => -a * ‖y‖ ^ 2) x = _
  rw [h.fderiv]
  ext y
  simp [gaussian, smul_smul]
  ring

private theorem temperate_smulRight {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : V →L[ℝ] StrongDual ℝ V) {P : V → F} (hP : P.HasTemperateGrowth) :
    (fun x => (Q x).smulRight (P x)).HasTemperateGrowth := by
  let B := ContinuousLinearMap.smulRightL ℝ V F
  have hg := ContinuousLinearMap.bilinear_hasTemperateGrowth (𝕜 := ℝ) B Q.hasTemperateGrowth hP
  convert hg using 1
  funext x
  ext y
  simp [B]

set_option backward.isDefEq.respectTransparency false in
private theorem gaussian_deriv_factor (a : ℝ) (n : ℕ) :
    ∃ P : V → ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℝ, P.HasTemperateGrowth ∧
      ∀ x, iteratedFDeriv ℝ n (gaussian a) x = gaussian a x • P x := by
  induction n with
  | zero =>
    refine ⟨fun _ => (continuousMultilinearCurryFin0 ℝ V ℝ).symm 1, by fun_prop, fun x => ?_⟩
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_smul]
    simp
  | succ n ih =>
    obtain ⟨P, hP, hP_eq⟩ := ih
    let Q : V →L[ℝ] (V →L[ℝ] ℝ) := (-2*a) • innerSL ℝ
    let U := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => V) ℝ).symm
    have hP' : (fderiv ℝ P).HasTemperateGrowth := by
      refine ⟨hP.1.fderiv_right (by simp), fun m => ?_⟩
      obtain ⟨k, C, h⟩ := hP.2 (m+1)
      exact ⟨k, C, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact h x⟩
    have hQ := temperate_smulRight Q hP
    let U' : (V →L[ℝ] V [×n]→L[ℝ] ℝ) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin (n+1) => V) ℝ :=
      U.toContinuousLinearEquiv.toContinuousLinearMap
    have hU : (fun x => U (fderiv ℝ P x + (Q x).smulRight (P x))).HasTemperateGrowth := by
      have hh : (fun x => fderiv ℝ P x + (Q x).smulRight (P x)).HasTemperateGrowth :=
        hP'.add hQ
      exact U'.hasTemperateGrowth.comp hh
    refine ⟨_, hU, fun x => ?_⟩
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, funext hP_eq,
      fderiv_fun_smul ((gaussian_smooth (V := V) a).differentiable (by simp) x)
        (hP.1.differentiable (by simp) x)]
    change U _ = gaussian a x • U _
    rw [← map_smul, gaussian_deriv]
    congr 1
    ext y
    have hi : (innerSL ℝ x : V →L[ℝ] ℝ) y = inner ℝ x y := innerSL_apply_apply ℝ x y
    simp [Q, smul_add, add_comm, mul_smul, hi]

private def gaussianSchwartz (a : ℝ) (ha : 0 < a) : 𝓢(V, ℝ) where
  toFun := gaussian a
  smooth' := gaussian_smooth a
  decay' k n := by
    obtain ⟨P, hP, heq⟩ := gaussian_deriv_factor (V := V) a n
    obtain ⟨p, C, hC, hbound⟩ := hP.norm_iteratedFDeriv_le_uniform 0
    refine ⟨C * 2^p * (1 + ((k+p).factorial : ℝ)/a^(k+p)), fun x => ?_⟩
    let s := ‖x‖
    have hs : 0 ≤ s := norm_nonneg x
    have hg : 0 ≤ gaussian a x := Real.exp_nonneg _
    have hp : ‖P x‖ ≤ C*(1+s)^p := by simpa [s] using hbound 0 le_rfl x
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hg]
    calc
      _ ≤ s^k * (gaussian a x * (C*(1+s)^p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hg) (by positivity)
      _ = C * (s^k * (1+s)^p * gaussian a x) := by ring
      _ ≤ C * (2^p * (1 + ((k+p).factorial : ℝ)/a^(k+p))) := by
        apply mul_le_mul_of_nonneg_left _ hC
        by_cases h : s ≤ 1
        · have h₁ : s^k ≤ 1 := pow_le_one₀ hs h
          have h₂ : (1+s)^p ≤ (2:ℝ)^p := by gcongr; linarith
          have h₃ : gaussian a x ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))
          have h₄ := mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by norm_num))
            h₃ hg (by positivity)
          simp only [one_mul, mul_one] at h₄
          exact h₄.trans (by
            have : 0 ≤ ((k+p).factorial : ℝ)/a^(k+p) := by positivity
            nlinarith only [mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) p) this])
        · have h₁ : (1+s)^p ≤ (2*s)^p := by gcongr; linarith
          have h₂ : s^(k+p) ≤ s^(2*(k+p)) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          have h₃ := gaussian_pow_bound (k+p) ha hs
          change s^(2*(k+p))*gaussian a x ≤ _ at h₃
          calc
            _ ≤ s^k * (2*s)^p * gaussian a x := by gcongr
            _ = 2^p * (s^(k+p)*gaussian a x) := by rw [mul_pow, pow_add]; ring
            _ ≤ 2^p * (s^(2*(k+p))*gaussian a x) := by gcongr
            _ ≤ 2^p * (1 + ((k+p).factorial : ℝ)/a^(k+p)) := by gcongr; linarith
      _ = _ := by ring


variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Positive-phase Fourier transform with angular frequencies. -/
def angularTransform (f : V → ℂ) (ξ : V) : ℂ :=
  ∫ x, Complex.exp ((inner ℝ ξ x : ℂ) * Complex.I) * f x

private theorem angular_eq_fourier (f : V → ℂ) (ξ : V) :
    angularTransform f ξ = 𝓕 f (-(2*Real.pi)⁻¹ • ξ) := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_smul_right, real_inner_comm x ξ, smul_eq_mul]
  congr 3
  push_cast
  field_simp [Real.pi_ne_zero]

private def schwartzComplex (f : 𝓢(V, ℝ)) : 𝓢(V, ℂ) :=
  f.postcompCLM Complex.ofRealCLM

omit [MeasurableSpace V] [BorelSpace V] in
private theorem complexify_laplacian (f : 𝓢(V, ℝ)) :
    schwartzComplex (Δ f) = Δ (schwartzComplex f) := by
  ext x
  rw [SchwartzMap.laplacian_apply]
  change ((Δ f x : ℝ) : ℂ) = Δ (Complex.ofRealCLM ∘ (f : V → ℝ)) x
  rw [SchwartzMap.laplacian_apply]
  have hf : ContDiffAt ℝ 2 (f : V → ℝ) x := (f.smooth 2).contDiffAt
  rw [hf.laplacian_CLM_comp_left]
  rfl

private theorem angular_laplacian (f : 𝓢(V, ℂ)) (ξ : V) :
    angularTransform (Δ f : 𝓢(V, ℂ)) ξ =
      -(‖ξ‖ ^ 2 : ℝ) * angularTransform f ξ := by
  let z : V := -(2*Real.pi)⁻¹ • ξ
  rw [angular_eq_fourier, angular_eq_fourier, ← SchwartzMap.fourier_coe,
    ← SchwartzMap.fourier_coe, SchwartzMap.laplacian_eq_fourierMultiplierCLM,
    SchwartzMap.fourierMultiplierCLM_apply, fourier_smul, fourier_fourierInv_eq]
  change _ = _ * (𝓕 f) z
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  simp only [Complex.real_smul, ← mul_assoc]
  congr 1
  simp [norm_smul, mul_pow]
  field_simp [Real.pi_ne_zero]

private def normalization (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : ℝ :=
  ((2 * Real.pi * d) ^ (Module.finrank ℝ V / 2 : ℝ))⁻¹

private def normalDensity : 𝓢(V, ℝ) :=
  normalization V • gaussianSchwartz (2*d)⁻¹ (by have := diffusion_pos; positivity)

private theorem normalDensity_real : (normalDensity : 𝓢(ℝ, ℝ)) = gD := by
  funext x
  have hd : 0 < d := diffusion_pos
  change normalization ℝ * Real.exp (-(2*d)⁻¹*‖x‖^2) = _
  rw [gD, gaussianPDFReal_def]
  rw [show (varianceNN : ℝ) = d by exact Real.coe_toNNReal _ hd.le]
  simp only [sub_zero, Real.norm_eq_abs, sq_abs]
  have hn : normalization ℝ = (√(2 * Real.pi * d))⁻¹ := by
    simp [normalization, Real.sqrt_eq_rpow]
  rw [hn]
  congr 2
  ring

private theorem normalDensity_planar : (normalDensity : 𝓢(ℂ, ℝ)) = pD := by
  funext x
  have hd : 0 < d := diffusion_pos
  have hp : 0 < 2 * Real.pi * d := by positivity
  have hn : x.re^2 + x.im^2 = ‖x‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [normalDensity, smul_apply, smul_eq_mul, normalization,
    Complex.finrank_real_complex, Nat.cast_ofNat, div_self (by norm_num : (2:ℝ) ≠ 0),
    Real.rpow_one, gD, pD, gaussianPDFReal_def, varianceNN, Real.coe_toNNReal _ hd.le,
    sub_zero]
  change (2*Real.pi*d)⁻¹ * Real.exp (-(2*d)⁻¹*‖x‖^2) = _
  rw [mul_mul_mul_comm, ← mul_inv, ← sq, Real.sq_sqrt hp.le, ← Real.exp_add]
  congr 2
  rw [← hn]
  ring

private theorem angular_normal (ξ : V) :
    angularTransform (schwartzComplex (normalDensity : 𝓢(V, ℝ))) ξ =
      (Real.exp (-d*‖ξ‖^2/2) : ℂ) := by
  have hd : 0 < d := diffusion_pos
  let a : ℝ := (2*d)⁻¹
  let z : V := -(2*Real.pi)⁻¹ • ξ
  have hp : 0 < (2 * Real.pi * d) ^ (Module.finrank ℝ V / 2 : ℝ) := by positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hf : (schwartzComplex (normalDensity : 𝓢(V, ℝ)) : V → ℂ) =
      (normalization V : ℂ) • fun x : V => Complex.exp (-(a : ℂ)*‖x‖^2) := by
    funext x
    change ((normalization V * gaussian a x : ℝ) : ℂ) = _
    simp [gaussian, Complex.ofReal_exp]
  have hb : 0 < (a : ℂ).re := ha
  have hpar : (Real.pi : ℂ) / (a : ℂ) = (2*Real.pi*d : ℝ) := by
    rw [show (a : ℂ) = ((2 : ℂ) * (d : ℂ))⁻¹ by dsimp [a]; push_cast; rfl, div_inv_eq_mul]
    push_cast
    ring
  have he : -(Real.pi : ℂ)^2 * (‖z‖ : ℂ)^2 / (a : ℂ) =
      (-d*‖ξ‖^2/2 : ℝ) := by
    simp only [z, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (show 0 ≤ (2*Real.pi)⁻¹ by positivity)]
    push_cast
    simp only [a, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, div_inv_eq_mul]
    field_simp [Real.pi_ne_zero, show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
  let g : V → ℂ := fun x => Complex.exp (-(a : ℂ)*‖x‖^2)
  have hm : 𝓕 ((normalization V : ℂ) • g) z = (normalization V : ℂ) * 𝓕 g z := by
    simp only [Real.fourier_eq', Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm _ (normalization V : ℂ), integral_const_mul]
  rw [angular_eq_fourier, hf]
  change 𝓕 ((normalization V : ℂ) • g) z = _
  rw [hm, fourier_gaussian_innerProductSpace hb, hpar, he, ← Complex.ofReal_exp]
  have hpow := Complex.ofReal_cpow (show 0 ≤ 2*Real.pi*d by positivity)
    (Module.finrank ℝ V / 2 : ℝ)
  have hm' : ((Module.finrank ℝ V : ℂ) / 2) =
      ((Module.finrank ℝ V / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hm', ← hpow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj]
  rw [← mul_assoc]
  simp [normalization, ne_of_gt hp]


private theorem angular_add (f g : 𝓢(V, ℂ)) (ξ : V) :
    angularTransform (f + g : 𝓢(V, ℂ)) ξ =
      angularTransform f ξ + angularTransform g ξ := by
  rw [angular_eq_fourier, angular_eq_fourier, angular_eq_fourier]
  simp only [← SchwartzMap.fourier_coe, ← fourierCLM_apply (R := ℂ), map_add,
    add_apply]

private theorem angular_smul (a : ℂ) (f : 𝓢(V, ℂ)) (ξ : V) :
    angularTransform (a • f : 𝓢(V, ℂ)) ξ = a * angularTransform f ξ := by
  simp only [angular_eq_fourier, ← SchwartzMap.fourier_coe, fourier_smul, smul_apply,
    smul_eq_mul]

private def secondTerm (f : 𝓢(V, ℂ)) (K a₄ l₆ : ℝ) : 𝓢(V, ℂ) :=
  (a₄ : ℂ) • Δ (Δ f) + ((l₆+c*K : ℝ) : ℂ) • Δ (Δ (Δ f)) +
    ((K^2/2 : ℝ) : ℂ) • Δ (Δ (Δ (Δ f)))

private def comparator (f : 𝓢(V, ℂ)) (K a₄ l₆ T : ℝ) : 𝓢(V, ℂ) :=
  f + ((T⁻¹ : ℝ) : ℂ) • ((c : ℂ) • Δ f + (K : ℂ) • Δ (Δ f)) +
    (((T^2)⁻¹ : ℝ) : ℂ) • secondTerm f K a₄ l₆

omit [MeasurableSpace V] [BorelSpace V] in
private theorem coe_real_laplacian (f : 𝓢(V, ℝ)) :
    ((Δ f : 𝓢(V, ℝ)) : V → ℝ) = Δ (f : V → ℝ) :=
  funext (SchwartzMap.laplacian_apply f)

omit [MeasurableSpace V] [BorelSpace V] in
private theorem coe_secondTerm (f : 𝓢(V, ℝ)) (K a₄ l₆ : ℝ) :
    (secondTerm (schwartzComplex f) K a₄ l₆ : V → ℂ) =
      fun x => (nextCorrection f K a₄ l₆ x : ℂ) := by
  funext x
  unfold secondTerm
  simp only [← complexify_laplacian]
  simp only [add_apply, smul_apply,
    smul_eq_mul, schwartzComplex, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    coe_real_laplacian, nextCorrection, Complex.ofReal_add, Complex.ofReal_mul]

omit [MeasurableSpace V] [BorelSpace V] in
private theorem coe_comparator (f : 𝓢(V, ℝ)) (K a₄ l₆ T : ℝ) :
    (comparator (schwartzComplex f) K a₄ l₆ T : V → ℂ) =
      fun x => (approxTwo f K a₄ l₆ T x : ℂ) := by
  funext x
  simp only [comparator, ← complexify_laplacian, add_apply, smul_apply,
    smul_eq_mul, congrFun (coe_secondTerm f K a₄ l₆) x]
  simp only [schwartzComplex, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    coe_real_laplacian, approxTwo, approx, correction, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

private theorem angular_secondTerm (K a₄ l₆ : ℝ) (ξ : V) :
    angularTransform (secondTerm (schwartzComplex normalDensity) K a₄ l₆) ξ =
      ((Real.exp (-d * ‖ξ‖^2 / 2) *
        (a₄ * ‖ξ‖^4 - (l₆ + c*K) * ‖ξ‖^6 + K^2/2 * ‖ξ‖^8) : ℝ) : ℂ) := by
  simp only [secondTerm, angular_add, angular_smul, angular_laplacian, angular_normal]
  push_cast
  ring

private theorem angular_comparator (L : ModeData) (T : ℝ) (ξ : V) :
    angularTransform (comparator (schwartzComplex normalDensity) L.K L.a₄ L.l₆ T) ξ =
      fourierTwo L T ‖ξ‖ := by
  simp only [comparator, angular_add, angular_smul, angular_laplacian, angular_normal,
    angular_secondTerm, fourierTwo]
  push_cast
  ring

/-- The second planar correction is the exact angular inverse of its Taylor symbol. -/
theorem angular_nextCorrection_planar (K a₄ l₆ : ℝ) (ξ : ℂ) :
    angularTransform (fun x => (nextCorrection pD K a₄ l₆ x : ℂ)) ξ =
      ((Real.exp (-d * ‖ξ‖^2 / 2) *
        (a₄ * ‖ξ‖^4 - (l₆ + c*K) * ‖ξ‖^6 + K^2/2 * ‖ξ‖^8) : ℝ) : ℂ) := by
  simpa only [coe_secondTerm, normalDensity_planar] using angular_secondTerm K a₄ l₆ ξ

/-- The second scalar correction is the exact angular inverse of its Taylor symbol. -/
theorem angular_nextCorrection_real (K a₄ l₆ : ℝ) (ξ : ℝ) :
    angularTransform (fun x => (nextCorrection gD K a₄ l₆ x : ℂ)) ξ =
      ((Real.exp (-d * ‖ξ‖^2 / 2) *
        (a₄ * ‖ξ‖^4 - (l₆ + c*K) * ‖ξ‖^6 + K^2/2 * ‖ξ‖^8) : ℝ) : ℂ) := by
  simpa only [coe_secondTerm, normalDensity_real] using angular_secondTerm K a₄ l₆ ξ

/-- The full planar density comparator has Fourier transform `fourierTwo`. -/
theorem angular_approxTwo_planar (L : ModeData) (T : ℝ) (ξ : ℂ) :
    angularTransform (fun x => (approxTwo pD L.K L.a₄ L.l₆ T x : ℂ)) ξ =
      fourierTwo L T ‖ξ‖ := by
  simpa only [coe_comparator, normalDensity_planar] using angular_comparator L T ξ

/-- The full scalar density comparator has Fourier transform `fourierTwo`. -/
theorem angular_approxTwo_real (L : ModeData) (T : ℝ) (ξ : ℝ) :
    angularTransform (fun x => (approxTwo gD L.K L.a₄ L.l₆ T x : ℂ)) ξ =
      fourierTwo L T ‖ξ‖ := by
  simpa only [coe_comparator, normalDensity_real] using angular_comparator L T ξ


private theorem inverse_angular (f : 𝓢(V, ℂ)) (σ : V → ℂ)
    (h : ∀ ξ, angularTransform f ξ = σ ξ) :
    𝓕⁻ (fun z => σ (-(2*Real.pi) • z)) = (f : V → ℂ) := by
  have he : (fun z => σ (-(2*Real.pi) • z)) = (𝓕 (f : V → ℂ)) := by
    funext z
    rw [← h, angular_eq_fourier, smul_smul, neg_mul_neg,
      inv_mul_cancel₀ (by positivity : 2*Real.pi ≠ 0), one_smul]
  rw [he, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]

private theorem inverse_secondTerm (K a₄ l₆ : ℝ) :
    𝓕⁻ (fun z : V =>
      let s := ‖-(2*Real.pi) • z‖
      ((Real.exp (-d * s^2 / 2) *
        (a₄ * s^4 - (l₆ + c*K) * s^6 + K^2/2 * s^8) : ℝ) : ℂ)) =
      (fun x => (nextCorrection (normalDensity : 𝓢(V, ℝ)) K a₄ l₆ x : ℂ)) := by
  rw [← coe_secondTerm]
  exact inverse_angular _ _ (angular_secondTerm K a₄ l₆)

/-- Pointwise Fourier inversion of the second correction in dimension two.
The argument of the multiplier converts the library's frequency to angular frequency. -/
theorem inverse_nextCorrection_planar (K a₄ l₆ : ℝ) :
    𝓕⁻ (fun z : ℂ =>
      let s := ‖-(2*Real.pi) • z‖
      ((Real.exp (-d * s^2 / 2) *
        (a₄ * s^4 - (l₆ + c*K) * s^6 + K^2/2 * s^8) : ℝ) : ℂ)) =
      (fun x => (nextCorrection pD K a₄ l₆ x : ℂ)) := by
  simpa only [normalDensity_planar] using (inverse_secondTerm (V := ℂ) K a₄ l₆)

/-- Pointwise Fourier inversion of the second correction in dimension one. -/
theorem inverse_nextCorrection_real (K a₄ l₆ : ℝ) :
    𝓕⁻ (fun z : ℝ =>
      let s := ‖-(2*Real.pi) • z‖
      ((Real.exp (-d * s^2 / 2) *
        (a₄ * s^4 - (l₆ + c*K) * s^6 + K^2/2 * s^8) : ℝ) : ℂ)) =
      (fun x => (nextCorrection gD K a₄ l₆ x : ℂ)) := by
  simpa only [normalDensity_real] using (inverse_secondTerm (V := ℝ) K a₄ l₆)

private theorem integrable_secondTerm (K a₄ l₆ : ℝ) :
    Integrable (nextCorrection (normalDensity : 𝓢(V, ℝ)) K a₄ l₆) := by
  have h := Complex.reCLM.integrable_comp
    ((secondTerm (schwartzComplex (normalDensity : 𝓢(V, ℝ))) K a₄ l₆).integrable
      (μ := (volume : Measure V)))
  simpa only [coe_secondTerm, Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re] using h

theorem integrable_nextCorrection_planar (K a₄ l₆ : ℝ) :
    Integrable (nextCorrection pD K a₄ l₆) := by
  simpa only [normalDensity_planar] using (integrable_secondTerm (V := ℂ) K a₄ l₆)

theorem integrable_nextCorrection_real (K a₄ l₆ : ℝ) :
    Integrable (nextCorrection gD K a₄ l₆) := by
  simpa only [normalDensity_real] using (integrable_secondTerm (V := ℝ) K a₄ l₆)

end Inversion

/-- Unit-direction projections use the same symbol as the planar law. -/
theorem charAngular_scaledDirLaw (e : ℂ) (T ξ : ℝ) :
    charAngular (scaledDirLaw e T) ξ = charAngular (scaledLaw T) (ξ • e) := by
  unfold charAngular scaledDirLaw
  rw [integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with z
  simp [real_inner_comm z e]
  congr 1
  ring

section MollifierConstruction

open FourierTransform
open scoped SchwartzMap ContDiff
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private def unitBump : ContDiffBump (0 : V) :=
  ⟨1/2, 1, by norm_num, by norm_num⟩

/-- Smooth probability density supported in the closed unit ball. -/
def unitMollifier : V → ℝ := (unitBump (V := V)).normed volume

/-- The unit mollifier has an integrable characteristic transform. -/
theorem mollifier_unitMollifier : Mollifier (unitMollifier (V := V)) := by
  let κ := unitMollifier (V := V)
  let b := unitBump (V := V)
  have hb : ∀ x : V, 1 < ‖x‖ → κ x = 0 := by
    intro x hx
    change b x / _ = 0
    rw [b.zero_of_le_dist (by simpa [b, unitBump, dist_zero_right, dist_zero_left] using hx.le), zero_div]
  refine ⟨b.contDiff_normed, b.nonneg_normed, hb, b.integrable_normed, b.integral_normed, ?_⟩
  let f : 𝓢(V, ℂ) := schwartzComplex
    (b.hasCompactSupport_normed.toSchwartzMap (b.contDiff_normed (μ := volume)))
  change Integrable (angularTransform (f : V → ℂ))
  have hq : -(2*Real.pi)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  have hf : Integrable (𝓕 (f : V → ℂ)) := (𝓕 f).integrable
  rw [show angularTransform (f : V → ℂ) = _ from funext (angular_eq_fourier _)]
  exact hf.comp_smul hq

end MollifierConstruction

/-- The remaining uniform density estimate after smoothing at radius `T⁻³`. -/
def E1DensityError {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasureSpace V]
    (n : ℕ) (κ p : V → ℝ) (m : ℝ → Measure V) (L : ModeData) : Prop :=
  ∃ B T₀ : ℝ, 0 ≤ B ∧ 1 ≤ T₀ ∧ ∀ (T : ℝ), T₀ ≤ T → ∀ x : V,
    |smoothProb n κ (T^3)⁻¹ (m T) x -
      smoothSigned n κ (T^3)⁻¹ (approxTwo p L.K L.a₄ L.l₆ T) x| ≤ B / T^3

/-- The planar and scalar density bounds still needed for E1 with the chosen mollifiers. -/
def E1SmoothingRemaining (L : ModeData) : Prop :=
  E1DensityError 2 unitMollifier pD scaledLaw L ∧
  ∀ e : ℂ, ‖e‖ = 1 → E1DensityError 1 unitMollifier gD (scaledDirLaw e) L

/-- The remaining E1 obligation consists precisely of the two smoothed bounds. -/
theorem E1_with_unitMollifiers_iff (L : ModeData) :
    E1 L ⟨unitMollifier, unitMollifier⟩ ↔ E1Fourier L ∧ E1SmoothingRemaining L := by
  constructor
  · rintro ⟨hF, hp, hr⟩
    exact ⟨hF, hp.2.2, fun e he => (hr e he).2.2⟩
  · rintro ⟨hF, hp, hr⟩
    exact ⟨hF, ⟨mollifier_unitMollifier, integrable_nextCorrection_planar _ _ _, hp⟩,
      fun e he => ⟨mollifier_unitMollifier, integrable_nextCorrection_real _ _ _, hr e he⟩⟩

end Ginibre.Fluct.T2
