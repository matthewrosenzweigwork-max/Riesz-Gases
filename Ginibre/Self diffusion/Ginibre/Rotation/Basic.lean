import Mathlib


















namespace Ginibre.Rotation

open Matrix

noncomputable section

/-- Diagonal entry `c0(s) = (1 + 2 cos s) / 3`. -/
def c0 (s : ℝ) : ℝ := (1 + 2 * Real.cos s) / 3

/-- Entry `c+(s) = (1 - cos s)/3 + sin s / √3` (the `(j, j+1)` entry). -/
def cp (s : ℝ) : ℝ := (1 - Real.cos s) / 3 + Real.sin s / Real.sqrt 3

/-- Entry `c-(s) = (1 - cos s)/3 - sin s / √3` (the `(j, j+2)` entry). -/
def cm (s : ℝ) : ℝ := (1 - Real.cos s) / 3 - Real.sin s / Real.sqrt 3

/-- The real circulant rotation matrix `O_s` (spec D1). -/
def rotMat (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c0 s, cp s, cm s; cm s, c0 s, cp s; cp s, cm s, c0 s]

/-- `O_s` acting coordinatewise on a complex triple, through the entrywise cast `ℝ → ℂ`
(spec D1, 'complex action'). -/
def rot (s : ℝ) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ((rotMat s).map (fun x : ℝ => (x : ℂ))) *ᵥ p

/-- The cyclic endpoint map `(p_1, p_2, p_3) ↦ (p_2, p_3, p_1)` (spec D2). -/
def cyc (p : Fin 3 → ℂ) : Fin 3 → ℂ := fun j => p (j + 1)

/-- The angle `α = 2π/3` of the exchange. -/
def alpha : ℝ := 2 * Real.pi / 3

/-! ### Elementary facts on `√3` -/

lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

lemma div_sqrt3 (x : ℝ) : x / Real.sqrt 3 = x * Real.sqrt 3 / 3 := by
  have h : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  field_simp
  linear_combination (-x) * sqrt3_sq

/-! ### L1: scalar identities -/

lemma c_sum (s : ℝ) : c0 s + cp s + cm s = 1 := by
  simp only [c0, cp, cm]
  ring

lemma c_sq (s : ℝ) : c0 s ^ 2 + cp s ^ 2 + cm s ^ 2 = 1 := by
  simp only [c0, cp, cm, div_sqrt3]
  linear_combination (2 / 3 : ℝ) * Real.cos_sq_add_sin_sq s
    + (2 * Real.sin s ^ 2 / 9) * sqrt3_sq

lemma c_cross (s : ℝ) : c0 s * cp s + cp s * cm s + cm s * c0 s = 0 := by
  simp only [c0, cp, cm, div_sqrt3]
  linear_combination (-1 / 3 : ℝ) * Real.cos_sq_add_sin_sq s
    + (-(Real.sin s ^ 2) / 9) * sqrt3_sq

/-! ### L2: orthogonality, group law, determinant -/

lemma rotMat_transpose_mul (s : ℝ) : (rotMat s)ᵀ * rotMat s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, c0, cp, cm,
      div_sqrt3] <;>
    first
    | linear_combination (2 / 3 : ℝ) * Real.cos_sq_add_sin_sq s
        + (2 * Real.sin s ^ 2 / 9) * sqrt3_sq
    | linear_combination (-1 / 3 : ℝ) * Real.cos_sq_add_sin_sq s
        + (-(Real.sin s ^ 2) / 9) * sqrt3_sq

lemma rotMat_mul_transpose (s : ℝ) : rotMat s * (rotMat s)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, c0, cp, cm,
      div_sqrt3] <;>
    first
    | linear_combination (2 / 3 : ℝ) * Real.cos_sq_add_sin_sq s
        + (2 * Real.sin s ^ 2 / 9) * sqrt3_sq
    | linear_combination (-1 / 3 : ℝ) * Real.cos_sq_add_sin_sq s
        + (-(Real.sin s ^ 2) / 9) * sqrt3_sq

lemma rotMat_zero : rotMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat, c0, cp, cm] <;> norm_num

lemma rotMat_add (s t : ℝ) : rotMat (s + t) = rotMat s * rotMat t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Fin.sum_univ_three, c0, cp, cm, div_sqrt3, Real.cos_add,
      Real.sin_add] <;>
    first
    | linear_combination (2 / 9 : ℝ) * Real.sin s * Real.sin t * sqrt3_sq
    | linear_combination (-1 / 9 : ℝ) * Real.sin s * Real.sin t * sqrt3_sq

lemma rotMat_det (s : ℝ) : (rotMat s).det = 1 := by
  simp [Matrix.det_fin_three, rotMat, c0, cp, cm, div_sqrt3]
  linear_combination Real.cos_sq_add_sin_sq s + (Real.sin s ^ 2 / 3) * sqrt3_sq

/-! ### Coordinates of `rot` -/

lemma rot_apply (s : ℝ) (p : Fin 3 → ℂ) (j : Fin 3) :
    rot s p j = (c0 s : ℂ) * p j + (cp s : ℂ) * p (j + 1) + (cm s : ℂ) * p (j + 2) := by
  fin_cases j <;>
    simp [rot, rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-! ### L3: the cyclic endpoint -/

lemma cos_alpha : Real.cos alpha = -1 / 2 := by
  have h : alpha = Real.pi - Real.pi / 3 := by unfold alpha; ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

lemma sin_alpha : Real.sin alpha = Real.sqrt 3 / 2 := by
  have h : alpha = Real.pi - Real.pi / 3 := by unfold alpha; ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

lemma c0_alpha : c0 alpha = 0 := by
  simp only [c0, cos_alpha]
  norm_num

lemma cp_alpha : cp alpha = 1 := by
  have h : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  simp only [cp, cos_alpha, sin_alpha]
  field_simp
  norm_num

lemma cm_alpha : cm alpha = 0 := by
  have h : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  simp only [cm, cos_alpha, sin_alpha]
  field_simp
  norm_num

/-- The cyclic endpoint with the orientation of N: `O_{2π/3} (p_1,p_2,p_3) = (p_2,p_3,p_1)`
(spec D2, L3; N l.247, E l.78). -/
theorem rot_alpha (p : Fin 3 → ℂ) : rot alpha p = cyc p := by
  ext j
  rw [rot_apply, c0_alpha, cp_alpha, cm_alpha]
  simp [cyc]

/-- The matrix form of the endpoint: `O_{2π/3}` is the cyclic shift matrix. -/
theorem rotMat_alpha :
    rotMat alpha = !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
  simp [rotMat, c0_alpha, cp_alpha, cm_alpha]

/-- The example of N l.259-263 at `s = 2π/3`: `O (0,1,i) = (1, i, 0)`. -/
example : rot alpha ![0, 1, Complex.I] = ![1, Complex.I, 0] := by
  rw [rot_alpha]
  ext j
  fin_cases j <;> simp [cyc]

/-! ### L4: preservation of the moments -/

/-- Bilinear preservation over any commutative ring (the core of L4): if the coefficients satisfy
the three scalar identities of L1 then the circulant action preserves the bilinear pairing. -/
lemma circ_bilinear {R : Type*} [CommRing R] (a b c : R) (hsq : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (hcr : a * b + b * c + c * a = 0) (x y : Fin 3 → R) :
    (∑ j : Fin 3, (a * x j + b * x (j + 1) + c * x (j + 2)) *
        (a * y j + b * y (j + 1) + c * y (j + 2))) = ∑ j : Fin 3, x j * y j := by
  simp only [Fin.sum_univ_three]
  have e1 : ((1 : Fin 3) + 1) = 2 := by decide
  have e2 : ((1 : Fin 3) + 2) = 0 := by decide
  have e3 : ((2 : Fin 3) + 1) = 0 := by decide
  have e4 : ((2 : Fin 3) + 2) = 1 := by decide
  have e5 : ((0 : Fin 3) + 1) = 1 := by decide
  have e6 : ((0 : Fin 3) + 2) = 2 := by decide
  rw [e1, e2, e3, e4, e5, e6]
  linear_combination (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * hsq
    + (x 0 * y 1 + x 0 * y 2 + x 1 * y 0 + x 1 * y 2 + x 2 * y 0 + x 2 * y 1) * hcr

/-- Row sums are one: `O_s (p - a·1) = O_s p - a·1`. -/
lemma rot_sub_const (s : ℝ) (p : Fin 3 → ℂ) (a : ℂ) :
    rot s (fun k => p k - a) = fun j => rot s p j - a := by
  ext j
  have h := c_sum s
  have hc : (c0 s : ℂ) + (cp s : ℂ) + (cm s : ℂ) = 1 := by exact_mod_cast h
  rw [rot_apply, rot_apply]
  linear_combination (-a) * hc

lemma c_sq_complex (s : ℝ) : (c0 s : ℂ) ^ 2 + (cp s : ℂ) ^ 2 + (cm s : ℂ) ^ 2 = 1 := by
  exact_mod_cast c_sq s

lemma c_cross_complex (s : ℝ) :
    (c0 s : ℂ) * (cp s : ℂ) + (cp s : ℂ) * (cm s : ℂ) + (cm s : ℂ) * (c0 s : ℂ) = 0 := by
  exact_mod_cast c_cross s

/-- (i) of eq:moments (N l.250-252, E l.80): `Σ (p'_j - a) = Σ (p_j - a)`. -/
theorem rot_sum_sub (s : ℝ) (p : Fin 3 → ℂ) (a : ℂ) :
    ∑ j : Fin 3, (rot s p j - a) = ∑ j : Fin 3, (p j - a) := by
  have h := c_sum s
  have hc : (c0 s : ℂ) + (cp s : ℂ) + (cm s : ℂ) = 1 := by exact_mod_cast h
  simp only [Fin.sum_univ_three, rot_apply]
  have e1 : ((1 : Fin 3) + 1) = 2 := by decide
  have e2 : ((1 : Fin 3) + 2) = 0 := by decide
  have e3 : ((2 : Fin 3) + 1) = 0 := by decide
  have e4 : ((2 : Fin 3) + 2) = 1 := by decide
  have e5 : ((0 : Fin 3) + 1) = 1 := by decide
  have e6 : ((0 : Fin 3) + 2) = 2 := by decide
  rw [e1, e2, e3, e4, e5, e6]
  linear_combination (p 0 + p 1 + p 2) * hc

/-- Bilinear preservation for `rot`: `Σ (O_s x)_j (O_s y)_j = Σ x_j y_j`. -/
theorem rot_bilinear (s : ℝ) (x y : Fin 3 → ℂ) :
    ∑ j : Fin 3, rot s x j * rot s y j = ∑ j : Fin 3, x j * y j := by
  have key := circ_bilinear (c0 s : ℂ) (cp s : ℂ) (cm s : ℂ) (c_sq_complex s)
    (c_cross_complex s) x y
  simpa only [rot_apply] using key

/-- (ii) of eq:moments (complex bilinear square; N l.252-253, E l.81):
`Σ (p'_j - a)^2 = Σ (p_j - a)^2` (the square is the bilinear one, not `|·|^2`). -/
theorem rot_sum_sq_sub (s : ℝ) (p : Fin 3 → ℂ) (a : ℂ) :
    ∑ j : Fin 3, (rot s p j - a) ^ 2 = ∑ j : Fin 3, (p j - a) ^ 2 := by
  have key := rot_bilinear s (fun k => p k - a) (fun k => p k - a)
  rw [rot_sub_const] at key
  simpa [sq] using key

/-- `O_s` is real, so it commutes with complex conjugation. -/
lemma rot_conj (s : ℝ) (x : Fin 3 → ℂ) (j : Fin 3) :
    (starRingEnd ℂ) (rot s x j) = rot s (fun k => (starRingEnd ℂ) (x k)) j := by
  rw [rot_apply, rot_apply]
  simp [map_add, map_mul, Complex.conj_ofReal]

/-- Hermitian pairing preserved: `Σ (O x)_j conj (O x)_j = Σ x_j conj x_j` for a triple. -/
lemma rot_sum_mul_conj (s : ℝ) (x : Fin 3 → ℂ) :
    ∑ j : Fin 3, rot s x j * (starRingEnd ℂ) (rot s x j) =
      ∑ j : Fin 3, x j * (starRingEnd ℂ) (x j) := by
  have key := rot_bilinear s x (fun k => (starRingEnd ℂ) (x k))
  simpa only [rot_conj] using key

/-- (iii) of eq:moments (N l.254, E l.82): `Σ |p'_j - a|^2 = Σ |p_j - a|^2`, in the form with
`Complex.normSq`. -/
theorem rot_sum_normSq_sub (s : ℝ) (p : Fin 3 → ℂ) (a : ℂ) :
    ∑ j : Fin 3, Complex.normSq (rot s p j - a) = ∑ j : Fin 3, Complex.normSq (p j - a) := by
  have h := rot_sub_const s p a
  have key := rot_sum_mul_conj s (fun k => p k - a)
  have hrow : ∀ j, rot s (fun k => p k - a) j = rot s p j - a := fun j => by rw [h]
  simp only [hrow] at key
  have hn : ∀ z : ℂ, z * (starRingEnd ℂ) z = (Complex.normSq z : ℂ) := fun z => Complex.mul_conj z
  simp only [hn] at key
  exact_mod_cast key

/-- (iii) in the form with the norm: `Σ ‖p'_j - a‖^2 = Σ ‖p_j - a‖^2`. -/
theorem rot_sum_norm_sq_sub (s : ℝ) (p : Fin 3 → ℂ) (a : ℂ) :
    ∑ j : Fin 3, ‖rot s p j - a‖ ^ 2 = ∑ j : Fin 3, ‖p j - a‖ ^ 2 := by
  simp only [Complex.sq_norm]
  exact rot_sum_normSq_sub s p a

/-- The third identity with `a = 0`: `Σ |p'_j|^2 = Σ |p_j|^2`. -/
theorem rot_sum_normSq (s : ℝ) (p : Fin 3 → ℂ) :
    ∑ j : Fin 3, Complex.normSq (rot s p j) = ∑ j : Fin 3, Complex.normSq (p j) := by
  simpa using rot_sum_normSq_sub s p 0

/-! ### Group law on triples and the speed identity -/

lemma rot_zero (p : Fin 3 → ℂ) : rot 0 p = p := by
  simp [rot, rotMat_zero]

/-- `O_{s+t} = O_s O_t` acting on triples (L2 on `Fin 3 → ℂ`). -/
theorem rot_add (s t : ℝ) (p : Fin 3 → ℂ) : rot (s + t) p = rot s (rot t p) := by
  have hmap : ∀ M N : Matrix (Fin 3) (Fin 3) ℝ,
      (M * N).map (fun x : ℝ => (x : ℂ)) =
        M.map (fun x : ℝ => (x : ℂ)) * N.map (fun x : ℝ => (x : ℂ)) :=
    fun M N => Matrix.map_mul (f := Complex.ofRealHom)
  simp only [rot, rotMat_add, hmap, Matrix.mulVec_mulVec]

lemma hasDerivAt_c0 (s : ℝ) : HasDerivAt c0 (-(2 / 3) * Real.sin s) s := by
  have h := ((Real.hasDerivAt_cos s).const_mul 2).const_add 1 |>.div_const 3
  exact h.congr_deriv (by ring)

lemma hasDerivAt_cp (s : ℝ) :
    HasDerivAt cp (Real.sin s / 3 + Real.cos s / Real.sqrt 3) s := by
  have h := ((((Real.hasDerivAt_cos s).const_sub 1).div_const 3).add
    ((Real.hasDerivAt_sin s).div_const (Real.sqrt 3)))
  exact h.congr_deriv (by ring)

lemma hasDerivAt_cm (s : ℝ) :
    HasDerivAt cm (Real.sin s / 3 - Real.cos s / Real.sqrt 3) s := by
  have h := ((((Real.hasDerivAt_cos s).const_sub 1).div_const 3).sub
    ((Real.hasDerivAt_sin s).div_const (Real.sqrt 3)))
  exact h.congr_deriv (by ring)

/-- Pure algebra behind the speed identity (checked entrywise). -/
lemma speed_alg (a0 a1 a2 C S w : ℂ) (hw : w ^ 2 = 3) :
    (-(2 / 3) * S) * a0 + (S / 3 + C / w) * a1 + (S / 3 - C / w) * a2 =
      (((1 + 2 * C) / 3 * a1 + ((1 - C) / 3 + S / w) * a2 + ((1 - C) / 3 - S / w) * a0) -
        ((1 + 2 * C) / 3 * a2 + ((1 - C) / 3 + S / w) * a0 + ((1 - C) / 3 - S / w) * a1)) / w := by
  have hne : w ≠ 0 := by
    intro h; rw [h] at hw; norm_num at hw
  have hinv : w⁻¹ = w / 3 := by
    field_simp
    linear_combination -hw
  simp only [div_eq_mul_inv, hinv]
  linear_combination ((2 * S * a0 - S * a1 - S * a2) / 9) * hw

lemma fin3_add_one_add_one (j : Fin 3) : j + 1 + 1 = j + 2 := by
  revert j; decide

lemma fin3_add_one_add_two (j : Fin 3) : j + 1 + 2 = j := by
  revert j; decide

lemma fin3_add_two_add_one (j : Fin 3) : j + 2 + 1 = j := by
  revert j; decide

lemma fin3_add_two_add_two (j : Fin 3) : j + 2 + 2 = j + 1 := by
  revert j; decide



theorem hasDerivAt_rot (p : Fin 3 → ℂ) (j : Fin 3) (s : ℝ) :
    HasDerivAt (fun u : ℝ => rot u p j)
      ((rot s p (j + 1) - rot s p (j + 2)) / (Real.sqrt 3 : ℂ)) s := by
  have hfun : (fun u : ℝ => rot u p j) =
      fun u : ℝ => (c0 u : ℂ) * p j + (cp u : ℂ) * p (j + 1) + (cm u : ℂ) * p (j + 2) := by
    funext u; exact rot_apply u p j
  rw [hfun]
  have h0 := ((hasDerivAt_c0 s).ofReal_comp).mul_const (p j)
  have h1 := ((hasDerivAt_cp s).ofReal_comp).mul_const (p (j + 1))
  have h2 := ((hasDerivAt_cm s).ofReal_comp).mul_const (p (j + 2))
  convert (h0.add h1).add h2 using 1
  have hw : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast sqrt3_sq
  have key := speed_alg (p j) (p (j + 1)) (p (j + 2)) (Real.cos s : ℂ) (Real.sin s : ℂ)
    ((Real.sqrt 3 : ℝ) : ℂ) hw
  rw [rot_apply, rot_apply, fin3_add_one_add_one, fin3_add_one_add_two, fin3_add_two_add_one,
    fin3_add_two_add_two]
  simp only [c0, cp, cm, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
  linear_combination -key

end

end Ginibre.Rotation
