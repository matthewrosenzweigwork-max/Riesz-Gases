import Ginibre.Finite.Gaudin

namespace Ginibre.Finite.Void

open MeasureTheory Finset Equiv Matrix ComplexOrder
open scoped ENNReal

noncomputable section

/-- The Gram matrix of the monomials over a set `B`: `M_B[j,l] = ∫_B φ_j conj(φ_l)`. -/
def Mset (B : Set ℂ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j l => ∫ z in B, phi j z * (starRingEnd ℂ) (phi l z)

/-- Leibniz-type identity (Andréief algebra): `Σ_{σ,τ} ε_σ ε_τ ∏_i M[σ i, τ i] = N! det M`. -/
lemma sum_perm_perm_prod {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    ∑ σ : Perm (Fin N), ∑ τ : Perm (Fin N),
      (Gaudin.epsC σ * Gaudin.epsC τ) * ∏ i, M (σ i) (τ i) = (N.factorial : ℂ) * M.det := by
  have hdet : M.det = ∑ ρ : Perm (Fin N), Gaudin.epsC ρ * ∏ j, M j (ρ j) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    simp [Gaudin.epsC]
  have hmul : ∀ ρ σ : Perm (Fin N), Gaudin.epsC (ρ * σ) = Gaudin.epsC ρ * Gaudin.epsC σ := by
    intro ρ σ
    simp [Gaudin.epsC, Equiv.Perm.sign_mul]
  have h1 : ∀ σ : Perm (Fin N), ∑ τ : Perm (Fin N), (Gaudin.epsC σ * Gaudin.epsC τ) * ∏ i, M (σ i) (τ i)
      = M.det := by
    intro σ
    rw [← Equiv.sum_comp (Equiv.mulRight σ)]
    simp only [Equiv.coe_mulRight, hmul, Equiv.Perm.mul_apply]
    rw [hdet]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hp : ∏ i, M (σ i) (ρ (σ i)) = ∏ j, M j (ρ j) := Equiv.prod_comp σ (fun j => M j (ρ j))
    rw [hp]
    have := Gaudin.sign_sq σ
    have e : Gaudin.epsC σ * Gaudin.epsC σ = 1 := this
    linear_combination (Gaudin.epsC ρ * ∏ j, M j (ρ j)) * e
  simp_rw [h1]
  simp [Fintype.card_perm]

/-- The restricted product measure `(vol|_B)^{⊗N}`. -/
def nuB (B : Set ℂ) (N : ℕ) : Measure (Fin N → ℂ) := Measure.pi fun _ => volume.restrict B

lemma det_mul_conj_expand {N : ℕ} (x : Fin N → ℂ) :
    (Gaudin.Phi x).det * (starRingEnd ℂ) (Gaudin.Phi x).det =
      ∑ σ : Perm (Fin N), ∑ τ : Perm (Fin N), (Gaudin.epsC σ * Gaudin.epsC τ) *
        ∏ i, (phi (σ i) (x i) * (starRingEnd ℂ) (phi (τ i) (x i))) := by
  have hd : (Gaudin.Phi x).det = ∑ σ : Perm (Fin N), Gaudin.epsC σ * ∏ i, phi (σ i) (x i) :=
    Gaudin.det_Phi_apply x
  rw [hd, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [map_mul, map_prod, Finset.prod_mul_distrib]
  have : (starRingEnd ℂ) (Gaudin.epsC τ) = Gaudin.epsC τ := by simp [Gaudin.epsC]
  rw [this]; ring

lemma integrable_nuB_term {N : ℕ} (B : Set ℂ) (σ τ : Perm (Fin N)) :
    Integrable (fun x : Fin N → ℂ => ∏ i, (phi (σ i) (x i) * (starRingEnd ℂ) (phi (τ i) (x i))))
      (nuB B N) :=
  Integrable.fintype_prod (μ := fun _ : Fin N => volume.restrict B)
    (f := fun i (z : ℂ) => phi (σ i) z * (starRingEnd ℂ) (phi (τ i) z))
    (fun _ => (Gaudin.integrable_phi_mul_conj _ _).restrict)

lemma integral_nuB_term {N : ℕ} (B : Set ℂ) (σ τ : Perm (Fin N)) :
    ∫ x : Fin N → ℂ, ∏ i, (phi (σ i) (x i) * (starRingEnd ℂ) (phi (τ i) (x i))) ∂(nuB B N) =
      ∏ i, Mset B N (σ i) (τ i) := by
  unfold nuB
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin N => volume.restrict B)
    (fun i (z : ℂ) => phi (σ i) z * (starRingEnd ℂ) (phi (τ i) z))]
  rfl

/-- **Andréief identity** for the restricted product measure:
`∫_{B^N} det Φ · conj det Φ = N! · det M_B`. -/
theorem integral_det_sq_nuB (N : ℕ) (B : Set ℂ) :
    ∫ x : Fin N → ℂ, (Gaudin.Phi x).det * (starRingEnd ℂ) (Gaudin.Phi x).det ∂(nuB B N) =
      (N.factorial : ℂ) * (Mset B N).det := by
  simp_rw [det_mul_conj_expand]
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ =>
    (integrable_nuB_term B σ τ).const_mul _))]
  have h1 : ∀ σ : Perm (Fin N), ∫ x : Fin N → ℂ, ∑ τ : Perm (Fin N), (Gaudin.epsC σ * Gaudin.epsC τ) *
        ∏ i, (phi (σ i) (x i) * (starRingEnd ℂ) (phi (τ i) (x i))) ∂(nuB B N) =
      ∑ τ : Perm (Fin N), (Gaudin.epsC σ * Gaudin.epsC τ) * ∏ i, Mset B N (σ i) (τ i) := by
    intro σ
    rw [integral_finsetSum _ (fun τ _ => (integrable_nuB_term B σ τ).const_mul _)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [integral_const_mul, integral_nuB_term]
  simp_rw [h1]
  exact sum_perm_perm_prod _

lemma integral_normsq_nuB (N : ℕ) (B : Set ℂ) :
    ∫ x : Fin N → ℂ, ‖(Gaudin.Phi x).det‖ ^ 2 ∂(nuB B N) = (N.factorial : ℝ) * (Mset B N).det.re := by
  have h := integral_det_sq_nuB N B
  have e : ∀ x : Fin N → ℂ, (Gaudin.Phi x).det * (starRingEnd ℂ) (Gaudin.Phi x).det =
      ((‖(Gaudin.Phi x).det‖ ^ 2 : ℝ) : ℂ) := fun x => (Gaudin.normsq_eq_det_mul_conj x).symm
  simp_rw [e] at h
  rw [integral_complex_ofReal] at h
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul] at h2
  exact h2

/-- The event "no point in `A`" on labelled configurations. -/
def voidSet (N : ℕ) (A : Set ℂ) : Set (Fin N → ℂ) := Set.univ.pi fun _ => Aᶜ

lemma measurableSet_voidSet (N : ℕ) {A : Set ℂ} (hA : MeasurableSet A) :
    MeasurableSet (voidSet N A) :=
  MeasurableSet.univ_pi fun _ => hA.compl

/-- **Void probability = Gram determinant (real part)**:
`μ_N{no point in A} = Re det M_{Aᶜ}` where `M_{Aᶜ}[j,l] = ∫_{Aᶜ} φ_j conj φ_l`. -/
theorem finLaw_voidSet_eq (N : ℕ) {A : Set ℂ} (hA : MeasurableSet A) :
    finLaw N (voidSet N A) = ENNReal.ofReal ((Mset Aᶜ N).det.re) := by
  rw [finLaw_apply N (measurableSet_voidSet N hA)]
  have hint : Integrable (fun x : Fin N → ℂ => wt x) (volume.restrict (voidSet N A)) :=
    (integrable_wt N).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall wt_nonneg)]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Gaudin.Zfin_eq_const_mul N ▸ by positivity : 0 ≤ Zfin N))]
  congr 1
  have hrestr : (volume : Measure (Fin N → ℂ)).restrict (voidSet N A) = nuB Aᶜ N :=
    Measure.restrict_pi_pi _ _
  rw [hrestr]
  simp_rw [Gaudin.wt_eq_det_sq]
  rw [integral_const_mul, integral_normsq_nuB, Gaudin.Zfin_eq_const_mul]
  have hc : 0 < Real.pi ^ N * ∏ j : Fin N, (j.val.factorial : ℝ) :=
    mul_pos (pow_pos Real.pi_pos _) (Finset.prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos _)
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  field_simp

/-- Orthonormality: `M_{Aᶜ} = I - M_A`. -/
lemma Mset_compl (N : ℕ) {A : Set ℂ} (hA : MeasurableSet A) :
    Mset Aᶜ N = 1 - Mset A N := by
  ext j l
  have h := integral_add_compl hA (Gaudin.integrable_phi_mul_conj (j : ℕ) (l : ℕ))
  rw [Gaudin.phi_orthonormal] at h
  simp only [Fin.val_inj] at h
  simp only [Mset, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply]
  rw [eq_sub_iff_add_eq, add_comm]
  exact h

lemma Mset_hermitian (N : ℕ) (S : Set ℂ) : (Mset S N).IsHermitian := by
  ext j l
  simp only [Matrix.conjTranspose_apply, Mset, Matrix.of_apply, Complex.star_def]
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp [mul_comm]

lemma Mset_quad (N : ℕ) (S : Set ℂ) (x : Fin N → ℂ) :
    star x ⬝ᵥ (Mset S N *ᵥ x) =
      ∫ z in S, (∑ j, star (x j) * phi j z) * (starRingEnd ℂ) (∑ j, star (x j) * phi j z) := by
  have hint : ∀ j l : Fin N, Integrable (fun z : ℂ => star (x j) * (phi j z * (starRingEnd ℂ) (phi l z)) * x l)
      (volume.restrict S) := fun j l =>
    (((Gaudin.integrable_phi_mul_conj (j : ℕ) (l : ℕ)).restrict).const_mul _).mul_const _
  have e : ∀ z : ℂ, (∑ j, star (x j) * phi j z) * (starRingEnd ℂ) (∑ j, star (x j) * phi j z) =
      ∑ j : Fin N, ∑ l : Fin N, star (x j) * (phi j z * (starRingEnd ℂ) (phi l z)) * x l := by
    intro z
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    simp; ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun l _ => hint j l))]
  simp only [dotProduct, Matrix.mulVec, Mset, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun l _ => hint j l), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_mul_const, integral_const_mul]
  simp only [Pi.star_apply]
  ring

/-- `M_S` is positive semidefinite for every measurable `S`. -/
theorem Mset_posSemidef (N : ℕ) {S : Set ℂ} (hS : MeasurableSet S) : (Mset S N).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Mset_hermitian N S, fun x => ?_⟩
  rw [Mset_quad]
  have e : ∀ z : ℂ, (∑ j, star (x j) * phi j z) * (starRingEnd ℂ) (∑ j, star (x j) * phi j z) =
      ((‖∑ j, star (x j) * phi j z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [e]
  rw [integral_complex_ofReal]
  exact_mod_cast setIntegral_nonneg hS fun z _ => by positivity

/-- **`0 ≤ G_A ≤ I`**: `G_A = M_A` and `I - G_A = M_{Aᶜ}` are both positive semidefinite. -/
theorem Gram_between (N : ℕ) {A : Set ℂ} (hA : MeasurableSet A) :
    (Mset A N).PosSemidef ∧ (1 - Mset A N).PosSemidef := by
  refine ⟨Mset_posSemidef N hA, ?_⟩
  rw [← Mset_compl N hA]
  exact Mset_posSemidef N hA.compl

/-! ### The diagonal and the trace -/

lemma phi_mul_conj_self (j : ℕ) (z : ℂ) :
    phi j z * (starRingEnd ℂ) (phi j z) = ((‖phi j z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `K_N(z,z) = Σ_{j<N} |φ_j(z)|²`. -/
lemma Kfin_diag_re_eq (N : ℕ) (z : ℂ) : (Kfin N z z).re = ∑ j : Fin N, ‖phi j z‖ ^ 2 := by
  have h := congrFun (congrFun (Kfin_gram N 1 (fun _ => z)) 0) 0
  have hG : Kfin N z z = ∑ j : Fin N, phi j z * (starRingEnd ℂ) (phi j z) := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def] using h
  rw [hG, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [phi_mul_conj_self, Complex.ofReal_re]

lemma integrable_normsq_phi (j : ℕ) : Integrable (fun z : ℂ => ‖phi j z‖ ^ 2) := by
  have h := (Gaudin.integrable_phi_mul_conj j j).re
  convert h using 2 with z
  rw [phi_mul_conj_self]
  exact (Complex.ofReal_re _).symm

/-- `Re tr M_A = ∫_A K_N(z,z) dz`. -/
lemma trace_Mset (N : ℕ) (A : Set ℂ) :
    ∑ j : Fin N, (Mset A N j j).re = ∫ z in A, (Kfin N z z).re := by
  simp_rw [Kfin_diag_re_eq]
  rw [integral_finsetSum _ (fun (j : Fin N) _ => (integrable_normsq_phi (j : ℕ)).restrict)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Mset, Matrix.of_apply]
  simp_rw [phi_mul_conj_self]
  rw [integral_complex_ofReal, Complex.ofReal_re]

lemma Mset_diag_re_nonneg (N : ℕ) {A : Set ℂ} (hA : MeasurableSet A) (j : Fin N) :
    0 ≤ (Mset A N j j).re := by
  have := (Mset_posSemidef N hA).diag_nonneg (i := j)
  exact (Complex.le_def.mp this).1

/-- **Hadamard bound**: `det (I - G_A) ≤ exp (-tr G_A)` (real parts). -/
theorem det_one_sub_Mset_le (N : ℕ) {A : Set ℂ} (hA : MeasurableSet A) :
    (Mset Aᶜ N).det.re ≤ Real.exp (-∫ z in A, (Kfin N z z).re) := by
  have hH : (Mset Aᶜ N).PosSemidef := Mset_posSemidef N hA.compl
  obtain ⟨-, -, h2⟩ := Ginibre.Det.det_re_le_prod_diag_re _ hH
  refine h2.trans ?_
  rw [← trace_Mset, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · have := (Complex.le_def.mp (hH.diag_nonneg (i := j))).1
    simpa using this
  · rw [Mset_compl N hA]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re]
    linarith [Real.add_one_le_exp (-(Mset A N j j).re)]

/-- **Finite void bound** (`μ_N{no point in A} ≤ exp(-∫_A K_N(z,z) dz)`). -/
theorem finLaw_voidSet_le (N : ℕ) {A : Set ℂ} (hA : MeasurableSet A) :
    finLaw N (voidSet N A) ≤ ENNReal.ofReal (Real.exp (-∫ z in A, (Kfin N z z).re)) := by
  rw [finLaw_voidSet_eq N hA]
  exact ENNReal.ofReal_le_ofReal (det_one_sub_Mset_le N hA)

/-- `ρ_{1,N}(z) = K_N(z,z)` as a real number, for `N = 1 + n`. -/
lemma rhoK_one_toReal (n : ℕ) (z : ℂ) :
    (rhoK 1 n (fun _ => z)).toReal = (Kfin (1 + n) z z).re := by
  rw [Gaudin.rhoK_one, Matrix.det_unique]
  have : (Matrix.of fun i j : Fin 1 => Kfin (1 + n) ((fun _ : Fin 1 => z) i) ((fun _ : Fin 1 => z) j))
      default default = Kfin (1 + n) z z := rfl
  rw [this, ENNReal.toReal_ofReal]
  rw [Kfin_diag_re_eq]
  exact Finset.sum_nonneg fun j _ => by positivity

/-- **Corollary** (`N = 1 + n`): `μ_N{ξ(A) = 0} ≤ exp(-∫_A ρ_{1,N})`, with `ρ_{1,N}` the Campbell
one-point density `rhoK 1 n`. -/
theorem finLaw_voidSet_le_rhoK (n : ℕ) {A : Set ℂ} (hA : MeasurableSet A) :
    finLaw (1 + n) (voidSet (1 + n) A) ≤
      ENNReal.ofReal (Real.exp (-∫ z in A, (rhoK 1 n (fun _ => z)).toReal)) := by
  simp_rw [rhoK_one_toReal]
  exact finLaw_voidSet_le (1 + n) hA

end
end Ginibre.Finite.Void
