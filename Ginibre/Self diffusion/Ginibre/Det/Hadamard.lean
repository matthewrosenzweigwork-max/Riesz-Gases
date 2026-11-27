import Mathlib

open ComplexOrder Matrix
open scoped MatrixOrder

namespace Ginibre.Det

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma star_dotProduct_eigvec (H : Matrix n n ℂ) (hH : H.IsHermitian) (i : n) :
    star (hH.eigenvectorBasis i).ofLp ⬝ᵥ (hH.eigenvectorBasis i).ofLp = 1 := by
  have := (hH.eigenvectorBasis.orthonormal).1 i
  have h2 : inner ℂ (hH.eigenvectorBasis i) (hH.eigenvectorBasis i) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, this]; simp
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
  simpa [dotProduct_comm] using h2

/-- `det (1 + X) ≥ 1` for a positive semidefinite `X`. -/
lemma one_le_det_one_add (X : Matrix n n ℂ) (hX : X.PosSemidef) : (1 : ℂ) ≤ (1 + X).det := by
  have hH : (1 + X).PosSemidef := Matrix.PosSemidef.one.add hX
  rw [hH.1.det_eq_prod_eigenvalues]
  have hmu : ∀ i, (1 : ℝ) ≤ hH.1.eigenvalues i := by
    intro i
    set v := (hH.1.eigenvectorBasis i).ofLp with hv
    have h1 : (1 + X) *ᵥ v = (hH.1.eigenvalues i : ℂ) • v := by
      have := hH.1.mulVec_eigenvectorBasis i
      simpa [Complex.coe_smul] using this
    have h2 : X *ᵥ v = ((hH.1.eigenvalues i : ℂ) - 1) • v := by
      have : X *ᵥ v = (1 + X) *ᵥ v - v := by
        rw [add_mulVec, one_mulVec]; abel
      rw [this, h1, sub_smul, one_smul]
    have h3 : star v ⬝ᵥ (X *ᵥ v) = ((hH.1.eigenvalues i : ℂ) - 1) := by
      rw [h2, dotProduct_smul, star_dotProduct_eigvec _ hH.1 i, smul_eq_mul, mul_one]
    have h4 : (0 : ℂ) ≤ star v ⬝ᵥ (X *ᵥ v) := hX.dotProduct_mulVec_nonneg v
    rw [h3] at h4
    have := (Complex.le_def.mp h4).1
    simp at this
    linarith
  have : (1 : ℝ) ≤ ∏ i, hH.1.eigenvalues i :=
    Finset.one_le_prod₀ fun i _ => hmu i
  have h5 : (1 : ℂ) ≤ ((∏ i, hH.1.eigenvalues i : ℝ) : ℂ) := by
    exact_mod_cast this
  simpa [] using h5

/-- Monotonicity of the determinant, positive definite case: `det S ≤ det (S + R)`. -/
lemma det_le_det_add_of_posDef (S R : Matrix n n ℂ) (hS : S.PosDef) (hR : R.PosSemidef) :
    S.det ≤ (S + R).det := by
  have hS0 : (0 : Matrix n n ℂ) ≤ S := Matrix.nonneg_iff_posSemidef.mpr hS.posSemidef
  set T := CFC.sqrt S with hTdef
  have hTT : T * T = S := CFC.sqrt_mul_sqrt_self S hS0
  have hT : T.IsHermitian := ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S))).1
  have hdet : T.det * T.det = S.det := by rw [← det_mul, hTT]
  have hSdet : 0 < S.det := hS.det_pos
  have hTu : IsUnit T.det := by
    rw [isUnit_iff_ne_zero]
    intro h
    rw [h, zero_mul] at hdet
    exact hSdet.ne hdet
  have h1 : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hTu
  have h2 : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hTu
  have hTi : (T⁻¹).IsHermitian := by
    have : T⁻¹ᴴ = T⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hT.eq]
    exact this
  have hY : (T⁻¹ * R * T⁻¹).PosSemidef := by
    have := hR.conjTranspose_mul_mul_same T⁻¹
    rwa [hTi.eq] at this
  have hfac : S + R = T * (1 + T⁻¹ * R * T⁻¹) * T := by
    calc S + R = T * T + (T * T⁻¹) * R * (T⁻¹ * T) := by rw [h1, h2, hTT]; simp
      _ = _ := by simp only [mul_add, add_mul, mul_one, Matrix.mul_assoc]
  have hdet2 : (S + R).det = S.det * (1 + T⁻¹ * R * T⁻¹).det := by
    rw [hfac, det_mul, det_mul, ← hdet]; ring
  rw [hdet2]
  exact le_mul_of_one_le_right hSdet.le (one_le_det_one_add _ hY)

/-- A limit argument: `f ε ≤ g ε` for `ε > 0` and continuity give `f 0 ≤ g 0`. -/
lemma le_zero_of_pos_le (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ ε : ℝ, 0 < ε → f ε ≤ g ε) : f 0 ≤ g 0 := by
  have h1 : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) :=
    (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    (hg.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto h1 h2
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => h ε hε)

lemma continuous_det_add_eps (M : Matrix n n ℂ) :
    Continuous fun ε : ℝ => (M + (ε : ℂ) • (1 : Matrix n n ℂ)).det := by
  apply Continuous.matrix_det
  fun_prop

omit [Fintype n] in
lemma posDef_add_eps (M : Matrix n n ℂ) (hM : M.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (M + (ε : ℂ) • (1 : Matrix n n ℂ)).PosDef := by
  have h1 : ((ε : ℂ) • (1 : Matrix n n ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by exact_mod_cast hε)
  rw [add_comm]
  exact h1.add_posSemidef hM

/-- Monotonicity of the determinant for positive semidefinite `S`, `R`: `det S ≤ det (S + R)`. -/
theorem det_le_det_add (S R : Matrix n n ℂ) (hS : S.PosSemidef) (hR : R.PosSemidef) :
    S.det ≤ (S + R).det := by
  have key := le_zero_of_pos_le (fun ε : ℝ => (S + (ε : ℂ) • (1 : Matrix n n ℂ)).det)
    (fun ε : ℝ => (S + R + (ε : ℂ) • (1 : Matrix n n ℂ)).det)
    (continuous_det_add_eps S) (continuous_det_add_eps (S + R)) (fun ε hε => by
      have := det_le_det_add_of_posDef (S + (ε : ℂ) • (1 : Matrix n n ℂ)) R
        (posDef_add_eps S hS hε) hR
      convert this using 2
      abel)
  simpa using key

section Fischer

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Fischer's inequality when the first diagonal block is positive definite. -/
lemma fischer_of_posDef (A : Matrix α α ℂ) (B : Matrix α β ℂ) (D : Matrix β β ℂ) (hA : A.PosDef)
    (h : (fromBlocks A B Bᴴ D).PosSemidef) : (fromBlocks A B Bᴴ D).det ≤ A.det * D.det := by
  have : Invertible A := hA.isUnit.nonempty_invertible.some
  have hdet := Matrix.det_fromBlocks₁₁ A B Bᴴ D
  rw [Matrix.invOf_eq_nonsing_inv] at hdet
  have hS : (D - Bᴴ * A⁻¹ * B).PosSemidef := (Matrix.PosDef.fromBlocks₁₁ B D hA).mp h
  have hR : (Bᴴ * A⁻¹ * B).PosSemidef := hA.posSemidef.inv.conjTranspose_mul_mul_same B
  have hD : D = (D - Bᴴ * A⁻¹ * B) + Bᴴ * A⁻¹ * B := by abel
  have hmono : (D - Bᴴ * A⁻¹ * B).det ≤ D.det := by
    have := det_le_det_add _ _ hS hR
    rwa [← hD] at this
  rw [hdet]
  exact mul_le_mul_of_nonneg_left hmono hA.posSemidef.det_nonneg

omit [Fintype α] [Fintype β] in
lemma fromBlocks_add_eps (A : Matrix α α ℂ) (B : Matrix α β ℂ) (D : Matrix β β ℂ) (ε : ℂ) :
    fromBlocks A B Bᴴ D + ε • (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ) =
      fromBlocks (A + ε • 1) B Bᴴ (D + ε • 1) := by
  rw [← fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
  simp

/-- **Fischer's inequality** (block form): for a positive semidefinite
`[[A, B], [Bᴴ, D]]`, `det M ≤ det A · det D`. -/
theorem fischer (A : Matrix α α ℂ) (B : Matrix α β ℂ) (D : Matrix β β ℂ)
    (h : (fromBlocks A B Bᴴ D).PosSemidef) : (fromBlocks A B Bᴴ D).det ≤ A.det * D.det := by
  have hA : A.PosSemidef := by
    have e : (fromBlocks A B Bᴴ D).submatrix (Sum.inl : α → α ⊕ β) Sum.inl = A := by
      ext i j; simp
    simpa [e] using h.submatrix (Sum.inl : α → α ⊕ β)
  have hD : D.PosSemidef := by
    have e : (fromBlocks A B Bᴴ D).submatrix (Sum.inr : β → α ⊕ β) Sum.inr = D := by
      ext i j; simp
    simpa [e] using h.submatrix (Sum.inr : β → α ⊕ β)
  have key := le_zero_of_pos_le
    (fun ε : ℝ => (fromBlocks A B Bᴴ D + (ε : ℂ) • (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ)).det)
    (fun ε : ℝ => (A + (ε : ℂ) • (1 : Matrix α α ℂ)).det * (D + (ε : ℂ) • (1 : Matrix β β ℂ)).det)
    (continuous_det_add_eps _)
    ((continuous_det_add_eps A).mul (continuous_det_add_eps D))
    (fun ε hε => by
      have hPD := posDef_add_eps (fromBlocks A B Bᴴ D) h hε
      rw [fromBlocks_add_eps] at hPD ⊢
      exact fischer_of_posDef _ _ _ (by
        have := posDef_add_eps A hA hε
        exact this) hPD.posSemidef)
  simpa using key

end Fischer

/-- Fischer's inequality for a positive semidefinite matrix indexed by a sum type. -/
theorem fischer_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix (α ⊕ β) (α ⊕ β) ℂ) (hM : M.PosSemidef) :
    M.det ≤ (M.submatrix Sum.inl Sum.inl).det * (M.submatrix Sum.inr Sum.inr).det := by
  have hB : M.toBlocks₂₁ = (M.toBlocks₁₂)ᴴ := by
    ext i j
    have := congrFun (congrFun hM.1.eq (Sum.inr i)) (Sum.inl j)
    simp only [Matrix.conjTranspose_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.of_apply]
    rw [← this]; simp
  have hM' : M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ (M.toBlocks₁₂)ᴴ M.toBlocks₂₂ := by
    rw [← hB, fromBlocks_toBlocks]
  have e1 : M.toBlocks₁₁ = M.submatrix Sum.inl Sum.inl := by ext i j; simp [Matrix.toBlocks₁₁]
  have e2 : M.toBlocks₂₂ = M.submatrix Sum.inr Sum.inr := by ext i j; simp [Matrix.toBlocks₂₂]
  rw [← e1, ← e2]
  have h := fischer M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ (by rw [← hM']; exact hM)
  rwa [← hM'] at h

/-- Hadamard's inequality on `Fin n`. -/
theorem det_le_prod_diag_fin : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ), M.PosSemidef →
    M.det ≤ ∏ i, M i i := by
  intro n
  induction n with
  | zero => intro M _; simp
  | succ k ih =>
    intro M hM
    let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
    have hM' : (M.submatrix e e).PosSemidef := (Matrix.posSemidef_submatrix_equiv e).mpr hM
    have hF := fischer_sum (M.submatrix e e) hM'
    rw [Matrix.det_submatrix_equiv_self] at hF
    have h1 : ((M.submatrix e e).submatrix Sum.inl Sum.inl) =
        M.submatrix Fin.castSucc Fin.castSucc := by
      ext i j; simp [e, finSumFinEquiv_apply_left]; rfl
    have h2 : ((M.submatrix e e).submatrix Sum.inr Sum.inr).det = M (Fin.last k) (Fin.last k) := by
      rw [Matrix.det_unique]
      have : (Fin.natAdd k 0 : Fin (k + 1)) = Fin.last k := by ext; simp
      simp [e, finSumFinEquiv_apply_right, this]
    rw [h1, h2] at hF
    have hih := ih (M.submatrix Fin.castSucc Fin.castSucc) (hM.submatrix _)
    rw [Fin.prod_univ_castSucc, mul_comm]
    refine hF.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa using hih) (by
      have := hM.diag_nonneg (i := Fin.last k); exact this)

/-- **Hadamard's inequality.**  For a positive semidefinite (Hermitian) complex matrix `M`,
`det M` is real (in the complex order: `0 ≤ det M`) and `det M ≤ ∏ i, M i i`. -/
theorem det_le_prod_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (hM : M.PosSemidef) :
    0 ≤ M.det ∧ M.det ≤ ∏ i, M i i := by
  refine ⟨hM.det_nonneg, ?_⟩
  let e := Fintype.equivFin ι
  have hM' : (M.submatrix e.symm e.symm).PosSemidef := (Matrix.posSemidef_submatrix_equiv e.symm).mpr hM
  have h := det_le_prod_diag_fin (Fintype.card ι) (M.submatrix e.symm e.symm) hM'
  rw [Matrix.det_submatrix_equiv_self] at h
  simpa [Matrix.submatrix_apply, Equiv.prod_comp e.symm (fun i => M i i)] using h

/-- Real-part form of Hadamard's inequality: `Re det M ≤ ∏ i, Re (M i i)`, and `det M` is real. -/
theorem det_re_le_prod_diag_re {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (hM : M.PosSemidef) :
    0 ≤ M.det.re ∧ M.det.im = 0 ∧ M.det.re ≤ ∏ i, (M i i).re := by
  obtain ⟨h0, h1⟩ := det_le_prod_diag M hM
  have hprod : ∏ i, M i i = ((∏ i, (M i i).re : ℝ) : ℂ) := by
    push_cast
    exact Finset.prod_congr rfl fun i _ => (hM.1.coe_re_apply_self i).symm
  rw [hprod] at h1
  have h0' := Complex.le_def.mp h0
  have h1' := Complex.le_def.mp h1
  have h1r := h1'.1
  rw [Complex.ofReal_re] at h1r
  exact ⟨h0'.1, h0'.2.symm, h1r⟩

/-- **Correlation-kernel corollary.**  Let `K : X → X → ℂ` be positive semidefinite on every finite
family of points (`[K (p i) (p j)]` is a positive semidefinite matrix for every `p : Fin k → X`)
with `Re K z z ≤ ρ` for all `z`.  Then `0 ≤ det [K (p i) (p j)]` and
`Re det [K (p i) (p j)] ≤ ρ ^ k`. -/
theorem det_kernel_le {X : Type*} (K : X → X → ℂ) (ρ : ℝ)
    (hK : ∀ (k : ℕ) (p : Fin k → X), (Matrix.of fun i j => K (p i) (p j)).PosSemidef)
    (hρ : ∀ z, (K z z).re ≤ ρ) (k : ℕ) (p : Fin k → X) :
    0 ≤ (Matrix.of fun i j => K (p i) (p j)).det ∧
      (Matrix.of fun i j => K (p i) (p j)).det.re ≤ ρ ^ k := by
  have hM := hK k p
  obtain ⟨h0, -, h2⟩ := det_re_le_prod_diag_re _ hM
  refine ⟨hM.det_nonneg, h2.trans ?_⟩
  calc ∏ i : Fin k, ((Matrix.of fun i j => K (p i) (p j)) i i).re
      ≤ ∏ _i : Fin k, ρ :=
        Finset.prod_le_prod₀ (fun i _ => by
          have := hM.diag_nonneg (i := i)
          simpa using (Complex.le_def.mp this).1) (fun i _ => hρ (p i))
    _ = ρ ^ k := by simp

/-- Complex-order form of `det_kernel_le`: `det [K (p i) (p j)] ≤ ρ ^ k` in `ℂ`. -/
theorem det_kernel_le_complex {X : Type*} (K : X → X → ℂ) (ρ : ℝ)
    (hK : ∀ (k : ℕ) (p : Fin k → X), (Matrix.of fun i j => K (p i) (p j)).PosSemidef)
    (hρ : ∀ z, (K z z).re ≤ ρ) (k : ℕ) (p : Fin k → X) :
    (Matrix.of fun i j => K (p i) (p j)).det ≤ ((ρ ^ k : ℝ) : ℂ) := by
  obtain ⟨h0, h2⟩ := det_kernel_le K ρ hK hρ k p
  have him := (Complex.le_def.mp h0).2.symm
  rw [Complex.le_def]
  exact ⟨by rw [Complex.ofReal_re]; exact h2, by rw [Complex.ofReal_im]; exact him⟩

end Ginibre.Det
