import Ginibre.Finite.GaudinGeneral
import Ginibre.Limit.PalmCorollary
import Ginibre.Limit.JointWeight
import Ginibre.Limit.IsGinUnique

namespace Ginibre.Dyn.FiniteOrbit

open MeasureTheory Filter Set Topology Function Equiv Matrix Finset
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Finite Ginibre.Finite.Gaudin
open Ginibre.Det.CauchyBinet GinibreLimit GinibrePalm GinibrePalm.PalmCorollary
open scoped ENNReal NNReal ComplexOrder

noncomputable section

/-- The projection kernel of the consecutive orbitals from `s` to `s + N - 1`. -/
def Korbit (s N : ℕ) (z w : ℂ) : ℂ := ∑ j : Fin N, phi (s + j.val) z * star (phi (s + j.val) w)

private theorem Kfin_eq_Korbit (N : ℕ) (z w : ℂ) : Kfin N z w = Korbit 0 N z w := by
  rw [Korbit, Kfin, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  simp only [Nat.zero_add, phi_mul_conj, Complex.star_def]

theorem Korbit_eq_sub (s N : ℕ) (z w : ℂ) :
    Korbit s N z w = Kfin (s + N) z w - Kfin s z w := by
  rw [Kfin_eq_Korbit, Kfin_eq_Korbit]
  unfold Korbit
  rw [Fin.sum_univ_add]
  simp

/-- The orbital matrix with one row for each specified particle. -/
def orbitalMatrix (s N : ℕ) {k : ℕ} (p : Fin k → ℂ) : Matrix (Fin k) (Fin N) ℂ :=
  Matrix.of fun i j => phi (s + j.val) (p i)

theorem Korbit_gram (s N : ℕ) {k : ℕ} (p : Fin k → ℂ) :
    (Matrix.of fun i j => Korbit s N (p i) (p j)) =
      orbitalMatrix s N p * (orbitalMatrix s N p)ᴴ := by
  ext i j
  simp [Korbit, orbitalMatrix, Matrix.mul_apply]

theorem Korbit_posSemidef (s N : ℕ) {k : ℕ} (p : Fin k → ℂ) :
    (Matrix.of fun i j => Korbit s N (p i) (p j)).PosSemidef := by
  rw [Korbit_gram]
  exact Matrix.posSemidef_self_mul_conjTranspose _

private theorem Korbit_diag_nonneg (s N : ℕ) (z : ℂ) : 0 ≤ (Korbit s N z z).re := by
  unfold Korbit
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun j _ => by simpa [Complex.mul_conj] using Complex.normSq_nonneg (phi (s + j.val) z)

theorem Korbit_diag_le (s N : ℕ) (z : ℂ) : (Korbit s N z z).re ≤ Real.pi⁻¹ := by
  rw [Korbit_eq_sub]
  exact (sub_le_self _ (by rw [Kfin_eq_Korbit]; exact Korbit_diag_nonneg 0 s z)).trans
    (Kfin_diag_re_le _ _)

/-- Ordered factorial density, including the empty tuple and orders above the particle count. -/
def orbitDensity (s N k : ℕ) (p : Fin k → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Matrix.of fun i j => Korbit s N (p i) (p j)).det.re

theorem orbitDensity_le (s N k : ℕ) (p : Fin k → ℂ) :
    orbitDensity s N k p ≤ ENNReal.ofReal Real.pi⁻¹ ^ k := by
  rw [← ENNReal.ofReal_pow (inv_nonneg.mpr Real.pi_pos.le)]
  exact ENNReal.ofReal_le_ofReal
    (Ginibre.Det.det_kernel_le (Korbit s N) Real.pi⁻¹ (fun _ p => Korbit_posSemidef s N p)
      (Korbit_diag_le s N) k p).2

private theorem continuous_phi (j : ℕ) : Continuous (phi j) := by
  unfold phi
  fun_prop

private theorem continuous_Korbit (s N : ℕ) : Continuous fun p : ℂ × ℂ => Korbit s N p.1 p.2 := by
  unfold Korbit
  exact continuous_finsetSum _ fun j _ => ((continuous_phi _).comp continuous_fst).mul
    (((continuous_phi _).comp continuous_snd).star)

theorem measurable_orbitDensity (s N k : ℕ) : Measurable (orbitDensity s N k) := by
  unfold orbitDensity
  have hdet : Continuous (fun M : Fin k → Fin k → ℂ => (Matrix.of M).det) := by
    change Continuous (fun M : Matrix (Fin k) (Fin k) ℂ => M.det)
    exact continuous_id.matrix_det
  have hij (i j : Fin k) : Continuous (fun p : Fin k → ℂ => Korbit s N (p i) (p j)) := by
    change Continuous ((fun q : ℂ × ℂ => Korbit s N q.1 q.2) ∘ fun p : Fin k → ℂ => (p i, p j))
    exact (continuous_Korbit s N).comp ((continuous_apply i).prodMk (continuous_apply j))
  have h := hdet.comp (continuous_pi fun i => continuous_pi fun j => hij i j)
  exact (Complex.continuous_re.comp h).measurable.ennreal_ofReal

private def tailTerm (s : ℕ) {k n : ℕ} (σ τ : Perm (Fin (k + n))) (x : Fin n → ℂ) : ℂ :=
  ∏ j : Fin n, phi (s + (σ (Fin.natAdd k j)).val) (x j) *
    (starRingEnd ℂ) (phi (s + (τ (Fin.natAdd k j)).val) (x j))

private theorem integrable_tail (s : ℕ) {k n : ℕ} (σ τ : Perm (Fin (k + n))) :
    Integrable (tailTerm s σ τ) :=
  Integrable.fintype_prod (f := fun (j : Fin n) (z : ℂ) =>
    phi (s + (σ (Fin.natAdd k j)).val) z * (starRingEnd ℂ) (phi (s + (τ (Fin.natAdd k j)).val) z))
    (fun _ => integrable_phi_mul_conj _ _)

private theorem integral_tail (s : ℕ) {k n : ℕ} (σ τ : Perm (Fin (k + n))) :
    ∫ x, tailTerm s σ τ x = if TailEqCB σ τ then 1 else 0 := by
  classical
  unfold tailTerm
  rw [integral_fintype_prod_volume_eq_prod (fun (j : Fin n) (z : ℂ) =>
    phi (s + (σ (Fin.natAdd k j)).val) z * (starRingEnd ℂ) (phi (s + (τ (Fin.natAdd k j)).val) z))]
  simp_rw [phi_orthonormal, Nat.add_left_cancel_iff, Fin.val_inj]
  by_cases h : TailEqCB σ τ
  · simp only [h, ite_true]
    exact Finset.prod_eq_one fun j _ => by simp [h j]
  · simp only [h, ite_false]
    obtain ⟨j, hj⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

private def headCoef {k n : ℕ} (A : Matrix (Fin k) (Fin (k + n)) ℂ)
    (σ τ : Perm (Fin (k + n))) : ℂ :=
  epsCB σ * epsCB τ * headProdCB A σ * (starRingEnd ℂ) (headProdCB A τ)

private theorem det_append (s : ℕ) {k n : ℕ} (p : Fin k → ℂ) (x : Fin n → ℂ) :
    (orbitalMatrix s (k + n) (Fin.append p x)).det =
      ∑ σ : Perm (Fin (k + n)), epsCB σ * headProdCB (orbitalMatrix s (k + n) p) σ *
        ∏ j : Fin n, phi (s + (σ (Fin.natAdd k j)).val) (x j) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fin.prod_univ_add]
  simp only [Matrix.transpose_apply, orbitalMatrix, Matrix.of_apply, Fin.append_left,
    Fin.append_right, headProdCB, epsCB]
  ring

private theorem det_mul_conj_append (s : ℕ) {k n : ℕ} (p : Fin k → ℂ) (x : Fin n → ℂ) :
    (orbitalMatrix s (k + n) (Fin.append p x)).det *
      (starRingEnd ℂ) (orbitalMatrix s (k + n) (Fin.append p x)).det =
      ∑ σ : Perm (Fin (k + n)), ∑ τ : Perm (Fin (k + n)),
        headCoef (orbitalMatrix s (k + n) p) σ τ * tailTerm s σ τ x := by
  rw [det_append, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [map_mul, map_mul, map_prod]
  have ht : (starRingEnd ℂ) (epsCB τ) = epsCB τ := by simp [epsCB]
  rw [ht]
  unfold headCoef tailTerm
  rw [Finset.prod_mul_distrib]
  ring

private theorem integrable_det_mul_conj_append (s : ℕ) {k n : ℕ} (p : Fin k → ℂ) :
    Integrable (fun x : Fin n → ℂ => (orbitalMatrix s (k + n) (Fin.append p x)).det *
      (starRingEnd ℂ) (orbitalMatrix s (k + n) (Fin.append p x)).det) := by
  simp_rw [det_mul_conj_append]
  exact integrable_finsetSum _ fun σ _ =>
    integrable_finsetSum _ fun τ _ => (integrable_tail s σ τ).const_mul _

private theorem integral_det_mul_conj_append (s : ℕ) {k n : ℕ} (p : Fin k → ℂ) :
    (∫ x : Fin n → ℂ, (orbitalMatrix s (k + n) (Fin.append p x)).det *
      (starRingEnd ℂ) (orbitalMatrix s (k + n) (Fin.append p x)).det) =
      (n.factorial : ℂ) * (Matrix.of fun i j => Korbit s (k + n) (p i) (p j)).det := by
  classical
  rw [Korbit_gram, ← slaterCB_eq]
  simp_rw [det_mul_conj_append]
  rw [integral_finsetSum _ (fun σ _ =>
    integrable_finsetSum _ fun τ _ => (integrable_tail s σ τ).const_mul _)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ (fun τ _ => (integrable_tail s σ τ).const_mul _)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [integral_const_mul, integral_tail]
  by_cases h : TailEqCB σ τ <;> simp [h, headCoef]

/-- The squared Slater marginal integral retains the factorial of the omitted labels. -/
theorem lintegral_det_orbital_append (s : ℕ) {k n : ℕ} (p : Fin k → ℂ) :
    (∫⁻ x : Fin n → ℂ, ENNReal.ofReal (‖(orbitalMatrix s (k + n) (Fin.append p x)).det‖ ^ 2)) =
      (n.factorial : ℝ≥0∞) * orbitDensity s (k + n) k p := by
  let D := fun x : Fin n → ℂ => (orbitalMatrix s (k + n) (Fin.append p x)).det
  have hr (x : Fin n → ℂ) : (D x * (starRingEnd ℂ) (D x)).re = ‖D x‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hI : Integrable (fun x => ‖D x‖ ^ 2) := by
    have h := (integrable_det_mul_conj_append s (n := n) p).re
    change Integrable (fun x => (D x * (starRingEnd ℂ) (D x)).re) at h
    simpa only [hr] using h
  have h := congrArg (RCLike.re (K := ℂ)) (integral_det_mul_conj_append s (n := n) p)
  rw [← integral_re (integrable_det_mul_conj_append s (n := n) p)] at h
  change (∫ x, (D x * (starRingEnd ℂ) (D x)).re) = _ at h
  simp_rw [hr] at h
  change (∫ x, ‖D x‖ ^ 2) = ((n.factorial : ℂ) * _).re at h
  rw [Complex.mul_re] at h
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => sq_nonneg _),
    h, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, orbitDensity]

private def unnormalized (s N : ℕ) (x : Fin N → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖(orbitalMatrix s N x).det‖ ^ 2)

private theorem measurable_unnormalized (s N : ℕ) : Measurable (unnormalized s N) := by
  have h : Continuous (fun x : Fin N → ℂ => (orbitalMatrix s N x).det) := by
    apply Continuous.matrix_det
    exact continuous_matrix fun i j => (continuous_phi _).comp (continuous_apply i)
  exact (h.norm.pow 2).measurable.ennreal_ofReal

/-- The labelled joint probability density is the Slater norm square divided by `N!`. -/
def shiftedFiniteLaw (s N : ℕ) : Measure (Fin N → ℂ) :=
  (N.factorial : ℝ≥0∞)⁻¹ • volume.withDensity (unnormalized s N)

theorem shiftedFiniteLaw_apply (s N : ℕ) {A : Set (Fin N → ℂ)} (hA : MeasurableSet A) :
    shiftedFiniteLaw s N A = (N.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ x in A, ENNReal.ofReal (‖(orbitalMatrix s N x).det‖ ^ 2) := by
  rw [shiftedFiniteLaw, Measure.smul_apply, withDensity_apply _ hA, smul_eq_mul]
  rfl

/-- Expanding the orbital determinant exposes the Gaussian Vandermonde weight and
the factor for the shift. At shift one each particle contributes one squared modulus. -/
theorem norm_det_orbital_sq_eq (s : ℕ) {N : ℕ} (x : Fin N → ℂ) :
    ‖(orbitalMatrix s N x).det‖ ^ 2 =
      (∏ j : Fin N, cphi (s + j.val)) ^ 2 * wt x * (∏ i, ‖x i‖ ^ (2 * s)) := by
  let a (i : Fin N) : ℂ := (Real.exp (-‖x i‖ ^ 2 / 2) : ℂ) * x i ^ s
  let b (j : Fin N) : ℂ := (cphi (s + j.val) : ℂ)
  have hA : orbitalMatrix s N x = Matrix.diagonal a * Matrix.vandermonde x * Matrix.diagonal b := by
    ext i j
    simp [orbitalMatrix, Matrix.vandermonde_apply, phi_eq, a, b, pow_add]
    ring
  have hgauss : (∏ i, Real.exp (-‖x i‖ ^ 2 / 2)) ^ 2 = Real.exp (-∑ i, ‖x i‖ ^ 2) := by
    rw [← Real.exp_sum, ← Real.exp_nat_mul]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have ha : (∏ i, ‖a i‖) ^ 2 = Real.exp (-∑ i, ‖x i‖ ^ 2) * ∏ i, ‖x i‖ ^ (2 * s) := by
    unfold a
    simp_rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow]
    rw [Finset.prod_mul_distrib, mul_pow, hgauss, ← Finset.prod_pow]
    simp only [← pow_mul, Nat.mul_comm s 2]
  have hb (j : Fin N) : ‖b j‖ = cphi (s + j.val) :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (cphi_pos _).le)
  rw [hA, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    norm_mul, norm_mul, mul_pow, mul_pow, norm_prod, norm_prod, ha, norm_det_vandermonde_sq, wt]
  simp_rw [hb]
  ring

theorem shiftedFiniteLaw_zero (N : ℕ) : shiftedFiniteLaw 0 N = finLaw N := by
  ext A hA
  rw [shiftedFiniteLaw_apply 0 N hA, finLaw_apply N hA]
  let c := Real.pi ^ N * ∏ j : Fin N, (j.val.factorial : ℝ)
  have hc : 0 < c := mul_pos (pow_pos Real.pi_pos _)
    (Finset.prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos j.val)
  have he (x : Fin N → ℂ) : ENNReal.ofReal (wt x) = ENNReal.ofReal c *
      ENNReal.ofReal (‖(orbitalMatrix 0 N x).det‖ ^ 2) := by
    have hPhi : orbitalMatrix 0 N x = Phi x := by ext i j; simp [orbitalMatrix, Phi]
    rw [hPhi, ← ENNReal.ofReal_mul hc.le]
    exact congrArg ENNReal.ofReal (wt_eq_det_sq x)
  have hn : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hZ : Zfin N = (N.factorial : ℝ) * c := Zfin_eq_const_mul N
  have hcancel : (Zfin N)⁻¹ * c = (N.factorial : ℝ)⁻¹ := by
    rw [hZ]
    field_simp [hc.ne', hn.ne']
  have hcoef : ENNReal.ofReal (Zfin N)⁻¹ * ENNReal.ofReal c = (N.factorial : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Zfin_pos N).le), hcancel,
      ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_natCast]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, hcoef]

theorem lintegral_det_orbital (s N : ℕ) :
    (∫⁻ x : Fin N → ℂ, ENNReal.ofReal (‖(orbitalMatrix s N x).det‖ ^ 2)) = N.factorial := by
  have h := lintegral_det_orbital_append s (n := N) (Fin.elim0 : Fin 0 → ℂ)
  have he (x : Fin N → ℂ) : orbitalMatrix s (0 + N) (Fin.append Fin.elim0 x) =
      (orbitalMatrix s N x).submatrix (finCongr (Nat.zero_add N)) (finCongr (Nat.zero_add N)) := by
    ext i j
    simp [orbitalMatrix, Fin.append_left_nil]
  simp_rw [he, Matrix.det_submatrix_equiv_self] at h
  simpa [orbitDensity] using h

instance shiftedFiniteLaw_isProbabilityMeasure (s N : ℕ) : IsProbabilityMeasure (shiftedFiniteLaw s N) := by
  constructor
  rw [shiftedFiniteLaw_apply s N MeasurableSet.univ, Measure.restrict_univ, lintegral_det_orbital]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.factorial_pos N).ne') (ENNReal.natCast_ne_top _)

private theorem unnormalized_perm (s : ℕ) {N : ℕ} (σ : Perm (Fin N)) (x : Fin N → ℂ) :
    unnormalized s N (permAct σ x) = unnormalized s N x := by
  have h : orbitalMatrix s N (permAct σ x) = (orbitalMatrix s N x).submatrix σ id := rfl
  rw [unnormalized, unnormalized, h, Matrix.det_permute, norm_mul]
  rw [Complex.norm_intCast, abs_unit_intCast, one_mul]

theorem shiftedFiniteLaw_perm (s N : ℕ) (σ : Perm (Fin N)) :
    MeasurePreserving (permAct σ) (shiftedFiniteLaw s N) (shiftedFiniteLaw s N) := by
  refine ⟨(permAct_measurePreserving σ).measurable, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply (permAct_measurePreserving σ).measurable hA,
    shiftedFiniteLaw_apply _ _ ((permAct_measurePreserving σ).measurable hA), shiftedFiniteLaw_apply _ _ hA]
  congr 1
  have h := (permAct_measurePreserving σ).setLIntegral_comp_preimage hA (measurable_unnormalized s N)
  simp only [unnormalized_perm] at h
  exact h

private theorem lintegral_orderedSum_shifted (s : ℕ) {N k : ℕ} (hk : k ≤ N)
    {F : (Fin k → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, orderedSum (fun q => F q.1) x ∂shiftedFiniteLaw s N) =
      (N.descFactorial k : ℝ≥0∞) * ∫⁻ x, F (x ∘ Fin.castLEEmb hk) ∂shiftedFiniteLaw s N := by
  have he (ι : Fin k ↪ Fin N) :
      (∫⁻ x, F (x ∘ ι) ∂shiftedFiniteLaw s N) =
        ∫⁻ x, F (x ∘ Fin.castLEEmb hk) ∂shiftedFiniteLaw s N := by
    obtain ⟨σ, hσ⟩ := exists_perm_comp (Fin.castLEEmb hk) ι
    have h := (shiftedFiniteLaw_perm s N σ).lintegral_comp_emb (measurableEmbedding_permAct σ)
      (fun x => F (x ∘ Fin.castLEEmb hk))
    simpa only [comp_permAct hσ] using h
  unfold orderedSum
  have hterm (ι : Fin k ↪ Fin N) : Measurable (fun x : Fin N → ℂ => F (x ∘ ι)) :=
    hF.comp (measurable_comp_emb ι)
  rw [lintegral_finsetSum Finset.univ (fun (ι : Fin k ↪ Fin N) _ => hterm ι)]
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul]

private theorem det_Korbit_eq_zero_of_lt (s : ℕ) {N k : ℕ} (hk : N < k) (p : Fin k → ℂ) :
    (Matrix.of fun i j => Korbit s N (p i) (p j)).det = 0 := by
  by_contra h
  have hu := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  have h1 := Matrix.rank_of_isUnit _ hu
  rw [Korbit_gram] at h1
  let V : Matrix (Fin k) (Fin N) ℂ := orbitalMatrix s N p
  have h2 := (Matrix.rank_mul_le_left V V.conjTranspose).trans (Matrix.rank_le_width V)
  change (V * V.conjTranspose).rank = _ at h1
  rw [h1, Fintype.card_fin] at h2
  omega

/-- The ordered factorial formula on the labelled law, for every order. -/
theorem lintegral_orderedSum_orbit (s N k : ℕ) {F : (Fin k → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, orderedSum (fun q => F q.1) x ∂shiftedFiniteLaw s N) =
      ∫⁻ p, F p * orbitDensity s N k p := by
  by_cases hk : k ≤ N
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [lintegral_orderedSum_shifted s hk hF]
    unfold shiftedFiniteLaw
    have hg : Measurable (fun x : Fin (k + n) → ℂ => F (x ∘ Fin.castLEEmb hk)) :=
      hF.comp (measurable_comp_emb (Fin.castLEEmb hk))
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _
      (measurable_unnormalized s (k + n)) hg]
    simp only [Pi.mul_apply]
    have h := (appendEquiv_measurePreserving k n).lintegral_comp_emb (appendEquiv k n).measurableEmbedding
      (fun x => unnormalized s (k + n) x * F (x ∘ Fin.castLEEmb hk))
    rw [← h]
    simp only [appendEquiv_apply, append_comp_castLEEmb]
    rw [Measure.volume_eq_prod, lintegral_prod _]
    · rw [← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.factorial_pos (k + n)).ne')))]
      apply lintegral_congr
      intro p
      simp only
      have hm : Measurable (fun x : Fin n → ℂ => unnormalized s (k + n) (Fin.append p x)) :=
        (measurable_unnormalized s (k + n)).comp ((measurable_append k n).comp measurable_prodMk_left)
      rw [lintegral_mul_const _ hm]
      simp only [unnormalized]
      rw [lintegral_det_orbital_append]
      have hn : ((k + n).descFactorial k : ℝ≥0∞) * (n.factorial : ℝ≥0∞) = ((k + n).factorial : ℝ≥0∞) := by
        have he := Nat.factorial_mul_descFactorial (Nat.le_add_right k n)
        rw [Nat.add_sub_cancel_left, mul_comm] at he
        exact_mod_cast he
      calc
        _ = (((k + n).descFactorial k : ℝ≥0∞) * (n.factorial : ℝ≥0∞) *
            ((k + n).factorial : ℝ≥0∞)⁻¹) * (F p * orbitDensity s (k + n) k p) := by ring
        _ = _ := by rw [hn, ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.factorial_pos (k + n)).ne')
            (ENNReal.natCast_ne_top _), one_mul]
    · exact (((measurable_unnormalized s _).comp (measurable_append k n)).mul
        (hF.comp measurable_fst)).aemeasurable
  · simp [orderedSum_eq_zero_of_lt (lt_of_not_ge hk), orbitDensity,
      det_Korbit_eq_zero_of_lt s (lt_of_not_ge hk)]

/-- Forget the labels of the shifted orbital ensemble. -/
def shiftedProcess (s N : ℕ) : ProbabilityMeasure Conf :=
  ProbabilityMeasure.map ⟨shiftedFiniteLaw s N, inferInstance⟩ (ofTuple (N := N))

open private occSum_ofTuple from Ginibre.Limit.JointWeight

theorem lintegral_orbit_ordered (s N k : ℕ) {F : (Fin k → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ξ, ∑' e : Fin k ↪ Occ ξ, F (tuple ξ e) ∂(shiftedProcess s N : Measure Conf)) =
      ∫⁻ p, F p * orbitDensity s N k p := by
  have hm : Measurable (fun ξ : Conf => ∑' e : Fin k ↪ Occ ξ, F (tuple ξ e)) :=
    measurable_occSum k (hF.comp measurable_fst)
  change (∫⁻ ξ, ∑' e : Fin k ↪ Occ ξ, F (tuple ξ e) ∂(shiftedFiniteLaw s N).map ofTuple) = _
  rw [lintegral_map hm (measurable_ofTuple N)]
  simp_rw [occSum_ofTuple]
  exact lintegral_orderedSum_orbit s N k hF

theorem factorialMarks_orbit (s N k : ℕ) :
    factorialMarks (shiftedProcess s N) k = volume.withDensity (orbitDensity s N k) := by
  ext A hA
  rw [factorialMarks, Measure.map_apply measurable_fst hA, ← lintegral_indicator_one (measurable_fst hA),
    lintegral_Gamma _ _ _ (measurable_one.indicator (measurable_fst hA)), withDensity_apply _ hA,
    ← lintegral_indicator hA]
  have h := lintegral_orbit_ordered s N k (measurable_one.indicator hA)
  convert h using 2
  · rfl
  · funext p; by_cases hp : p ∈ A <;> simp [hp]

private theorem Kfin_one_eq_factor (z w : ℂ) : Kfin 1 z w =
    ((Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (-‖w‖ ^ 2 / 2) : ℝ) : ℂ) := by
  simp [Kfin]

theorem Korbit_one_tendsto (z w : ℂ) :
    Tendsto (fun N => Korbit 1 N z w) atTop (𝓝 (Kzero z w)) := by
  simp_rw [Korbit_eq_sub, Kzero_eq, ← Kfin_one_eq_factor, Nat.add_comm 1]
  exact ((Kfin_tendsto z w).comp (tendsto_add_atTop_nat 1)).sub_const _

theorem Korbit_one_diag_le (N : ℕ) (z : ℂ) : (Korbit 1 N z z).re ≤ (Kzero z z).re := by
  rw [Korbit_eq_sub, Kzero_eq, ← Kfin_one_eq_factor]
  simp only [Complex.sub_re, Kinf_diag, Complex.ofReal_re]
  exact sub_le_sub_right (Kfin_diag_re_le _ z) _

theorem rootedDensity_eq_det_Kzero (k : ℕ) (p : Fin k → ℂ) :
    rootedDensity k p = ENNReal.ofReal (Matrix.of fun i j => Kzero (p i) (p j)).det.re := by
  rw [rootedDensity, ginibreDensity, det_Kinf_cons_zero_eq_schur, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← ENNReal.ofReal_mul Real.pi_pos.le, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]

theorem factorialMarks_palmLaw_Kzero (k : ℕ) :
    factorialMarks palmLaw k = volume.withDensity
      (fun p => ENNReal.ofReal (Matrix.of fun i j => Kzero (p i) (p j)).det.re) := by
  rw [factorialMarks_palmLaw]
  congr 1
  exact funext (rootedDensity_eq_det_Kzero k)

theorem orbitDensity_one_tendsto (k : ℕ) (p : Fin k → ℂ) :
    Tendsto (fun N => orbitDensity 1 N k p) atTop (𝓝 (rootedDensity k p)) := by
  have hM : Tendsto (fun N => (Matrix.of fun i j => Korbit 1 N (p i) (p j))) atTop
      (𝓝 (Matrix.of fun i j => Kzero (p i) (p j))) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact Korbit_one_tendsto (p i) (p j)
  rw [rootedDensity_eq_det_Kzero]
  exact ((ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp continuous_id.matrix_det)).tendsto _).comp hM

/-- At a fixed order the factorial integrals of any bounded Borel window test converge. -/
theorem localFactorialTest_tendsto (k : ℕ) {B : Set ℂ} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) {F : (Fin k → ℂ) → ℂ} (hF : Measurable F)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ p ∈ Set.univ.pi (fun _ : Fin k => B), ‖F p‖ ≤ C) :
    Tendsto (fun N => ∫ p in Set.univ.pi (fun _ : Fin k => B),
      F p * ((orbitDensity 1 N k p).toReal : ℂ)) atTop
      (𝓝 (∫ p in Set.univ.pi (fun _ : Fin k => B), F p * ((rootedDensity k p).toReal : ℂ))) := by
  let W := Set.univ.pi (fun _ : Fin k => B)
  have hW : MeasurableSet W := GinibreLimit.Moments.measurableSet_pi_ball hB
  have hfin : volume W ≠ ⊤ := by
    change volume (Set.univ.pi fun _ : Fin k => B) ≠ ⊤
    rw [volume_pi_pi, Finset.prod_const]
    exact ENNReal.pow_ne_top hb.measure_lt_top.ne
  refine tendsto_integral_of_dominated_convergence (fun _ => C * Real.pi⁻¹ ^ k)
    (fun N => (hF.mul (Complex.continuous_ofReal.measurable.comp
      ((measurable_orbitDensity 1 N k).ennreal_toReal))).aestronglyMeasurable)
    (integrableOn_const hfin) (fun N => ?_) (ae_of_all _ fun p => ?_)
  · rw [ae_restrict_iff' hW]
    exact ae_of_all _ fun p hp => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      apply mul_le_mul (hbound p hp) _ ENNReal.toReal_nonneg hC
      rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi⁻¹ ^ k)]
      apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
      simpa only [ENNReal.ofReal_pow (by positivity : 0 ≤ Real.pi⁻¹)] using orbitDensity_le 1 N k p
  · have hz : rootedDensity k p ≠ ⊤ :=
      ((rootedDensity_le k p).trans_lt ENNReal.ofReal_lt_top).ne
    exact ((Complex.continuous_ofReal.tendsto _).comp
      ((ENNReal.tendsto_toReal hz).comp (orbitDensity_one_tendsto k p))).const_mul _


section Local

private def subsetConfig {α : Type*} (x : α → ℂ) (s : Finset α) : Conf :=
  ofTuple (fun i : Fin s.card => x (s.equivFin.symm i).val)

private theorem subsetConfig_measure {α : Type*} (x : α → ℂ) (s : Finset α) :
    (subsetConfig x s).toMeasure = ∑ i ∈ s, Measure.dirac (x i) := by
  rw [subsetConfig, ofTuple_toMeasure, Ginibre.Finite.conf]
  exact (s.equivFin.symm.sum_comp (fun j : ↥s => Measure.dirac (x j.val))).trans (Finset.sum_coe_sort s (fun j => Measure.dirac (x j)))

private theorem measurable_subsetConfig {α : Type*} [Fintype α] (s : Finset α) :
    Measurable (fun x : α → ℂ => subsetConfig x s) :=
  (measurable_ofTuple s.card).comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

private theorem subsetConfig_map {α β : Type*} (x : β → ℂ) (e : α ↪ β) (s : Finset α) :
    subsetConfig (x ∘ e) s = subsetConfig x (s.map e) := by
  apply Conf.toMeasure_injective
  simp [subsetConfig_measure]

private def winEmb (ξ : Conf) {B : Set ℂ} (k : ℕ) :
    {e : Fin k ↪ Occ ξ // ∀ j, tuple ξ e j ∈ B} ≃
      (Fin k ↪ {u : Occ ξ // u.1 ∈ B}) where
  toFun e := ⟨fun i => ⟨e.1 i, e.2 i⟩, fun _ _ h => e.1.injective (congrArg Subtype.val h)⟩
  invFun e := ⟨e.trans (Function.Embedding.subtype _), fun i => (e i).2⟩
  left_inv _ :=  Subtype.ext (Function.Embedding.ext fun _ => rfl)
  right_inv _ :=  Function.Embedding.ext fun _ => rfl

private theorem subsetConfig_window (ξ : Conf) {B : Set ℂ} (hB : MeasurableSet B)
    [Fintype {u : Occ ξ // u.1 ∈ B}] :
    (subsetConfig (fun u : {u : Occ ξ // u.1 ∈ B} => u.val.1) Finset.univ).toMeasure =
      ξ.toMeasure.restrict B := by
  ext A hA
  rw [subsetConfig_measure, Measure.restrict_apply hA, toMeasure_eq_sum ξ, Measure.sum_apply _ (hA.inter hB)]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.dirac_apply' _ hA,
    Measure.dirac_apply' _ (hA.inter hB)]
  calc
    _ = ∑' u : {u : Occ ξ // u.1 ∈ B}, A.indicator (1 : ℂ → ℝ≥0∞) u.val.1 :=
      (tsum_fintype _).symm
    _ = ∑' u : Occ ξ, ({u : Occ ξ | u.1 ∈ B}).indicator
        (fun u => A.indicator (1 : ℂ → ℝ≥0∞) u.1) u :=
      _root_.tsum_subtype {u : Occ ξ | u.1 ∈ B} (fun u : Occ ξ => A.indicator (1 : ℂ → ℝ≥0∞) u.1)
    _ = _ := tsum_congr fun u => by
      by_cases h : u.1 ∈ B <;> by_cases ha : u.1 ∈ A <;>
        simp [h, ha, Set.indicator, Set.mem_inter_iff]

private def toRangeEquiv {α β : Type*} [Fintype α] (e : α ↪ β) :
    α ≃ ↥(Finset.univ.map e) :=
  Equiv.ofBijective (fun i => ⟨e i, mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩) (by
    constructor
    · intro i j h
      exact e.injective (congrArg Subtype.val h)
    · intro y
      obtain ⟨i, _, h⟩ := mem_map.mp y.property
      exact ⟨i, Subtype.ext h⟩)

private def orderedSubsetEquiv (α : Type*) (k : ℕ) :
    Set.powersetCard α k × Equiv.Perm (Fin k) ≃ (Fin k ↪ α) := by
  classical
  let order (s : Set.powersetCard α k) := (s.val.equivFinOfCardEq s.property).symm
  let emb (p : Set.powersetCard α k × Equiv.Perm (Fin k)) : Fin k ↪ α :=
    ((p.2.trans (order p.1)).toEmbedding).trans (Function.Embedding.subtype _)
  have hr (s : Set.powersetCard α k) (σ : Equiv.Perm (Fin k)) :
      Finset.univ.map (emb (s, σ)) = s.val := by
    ext a
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := mem_map.mp h
      exact ((σ.trans (order s)) i).property
    · intro h
      obtain ⟨i, hi⟩ := (σ.trans (order s)).surjective ⟨a, h⟩
      exact mem_map.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩
  refine Equiv.ofBijective emb ⟨?_, ?_⟩
  · rintro ⟨s, σ⟩ ⟨t, τ⟩ h
    have he : s = t := Subtype.ext (by rw [← hr s σ, ← hr t τ, h])
    subst t
    congr 1
    apply Equiv.ext
    intro i
    exact (order s).injective (Subtype.ext (DFunLike.congr_fun h i))
  · intro e
    let s : Set.powersetCard α k := ⟨Finset.univ.map e, by simp⟩
    refine ⟨(s, (toRangeEquiv e).trans (order s).symm), ?_⟩
    ext i
    change ((order s) ((order s).symm (toRangeEquiv e i))).val = e i
    rw [(order s).apply_symm_apply]
    rfl

private theorem orderedSubsetEquiv_range (α : Type*) (k : ℕ)
    (s : Set.powersetCard α k) (σ : Equiv.Perm (Fin k)) :
    Finset.univ.map (orderedSubsetEquiv α k (s, σ)) = s.val := by
  classical
  let e := σ.trans (s.val.equivFinOfCardEq s.property).symm
  have he : orderedSubsetEquiv α k (s, σ) =
      e.toEmbedding.trans (Function.Embedding.subtype _) := rfl
  ext a
  rw [he]
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := mem_map.mp h
    exact (e i).property
  · intro h
    obtain ⟨i, hi⟩ := e.surjective ⟨a, h⟩
    exact mem_map.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩


section Inversion

variable {α : Type*} [DecidableEq α]

private def subsetDifference (f : Finset α → ℂ) (s : Finset α) : ℂ :=
  ∑ t ∈ s.powerset, (-1 : ℂ) ^ (s.card - t.card) * f t

private lemma sum_powerset_insert' {a : α} {s : Finset α} (ha : a ∉ s) (g : Finset α → ℂ) :
    (∑ t ∈ (insert a s).powerset, g t) =
      (∑ t ∈ s.powerset, g t) + ∑ t ∈ s.powerset, g (insert a t) := by
  have hd : Disjoint s.powerset (s.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro t ht hu
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hu
    exact ha (mem_powerset.mp ht (mem_insert_self _ _))
  rw [Finset.powerset_insert, sum_union hd, sum_image]
  intro t ht u hu h
  have hta : a ∉ t := fun h => ha (mem_powerset.mp ht h)
  have hua : a ∉ u := fun h => ha (mem_powerset.mp hu h)
  simpa [erase_insert, hta, hua] using congrArg (fun v : Finset α => v.erase a) h

private theorem subsetDifference_insert {a : α} {s : Finset α} (ha : a ∉ s) (f : Finset α → ℂ) :
    subsetDifference f (insert a s) = subsetDifference (fun t => f (insert a t) - f t) s := by
  unfold subsetDifference
  rw [sum_powerset_insert' ha]
  simp only [mul_sub, sum_sub_distrib, card_insert_of_notMem ha]
  have h₁ : (∑ t ∈ s.powerset, (-1 : ℂ) ^ (s.card + 1 - t.card) * f t) =
      -(∑ t ∈ s.powerset, (-1 : ℂ) ^ (s.card - t.card) * f t) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' := Finset.card_le_card (mem_powerset.mp ht)
    rw [show s.card + 1 - t.card = s.card - t.card + 1 by omega, pow_succ]
    ring
  have h₂ : (∑ t ∈ s.powerset, (-1 : ℂ) ^ (s.card + 1 - (insert a t).card) * f (insert a t)) =
      (∑ t ∈ s.powerset, (-1 : ℂ) ^ (s.card - t.card) * f (insert a t)) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have hta : a ∉ t := fun h => ha (mem_powerset.mp ht h)
    rw [card_insert_of_notMem hta, Nat.add_sub_add_right]
  rw [h₁, h₂]
  ring

private theorem sum_subsetDifference (f : Finset α → ℂ) (s : Finset α) :
    (∑ t ∈ s.powerset, subsetDifference f t) = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [subsetDifference]
  | insert a s ha ih =>
    rw [sum_powerset_insert' ha, ih]
    have he : (∑ t ∈ s.powerset, subsetDifference f (insert a t)) =
        ∑ t ∈ s.powerset, subsetDifference (fun t => f (insert a t) - f t) t := by
      apply Finset.sum_congr rfl
      intro t ht
      exact subsetDifference_insert (fun h => ha (mem_powerset.mp ht h)) f
    rw [he, ih]
    ring


end Inversion

private def localCoeff (F : Conf → ℂ) (k : ℕ) (p : Fin k → ℂ) : ℂ :=
  subsetDifference (fun s => F (subsetConfig p s)) Finset.univ

private theorem measurable_localCoeff {F : Conf → ℂ} (hF : Measurable F) (k : ℕ) :
    Measurable (localCoeff F k) := by
  classical
  unfold localCoeff subsetDifference
  exact Finset.measurable_sum _ fun s _ => measurable_const.mul (hF.comp (measurable_subsetConfig s))

private theorem map_powerset_finset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (s : Finset α) :
    (s.map e).powerset = s.powerset.map
      ⟨fun t => t.map e, Finset.map_injective e⟩ := by
  classical
  simp [Finset.map_eq_image, Finset.powerset_image]

private theorem localCoeff_eq {α : Type*} [DecidableEq α] (F : Conf → ℂ)
    (x : α → ℂ) (k : ℕ) (e : Fin k ↪ α) :
    localCoeff F k (x ∘ e) =
      subsetDifference (fun s => F (subsetConfig x s)) (Finset.univ.map e) := by
  classical
  unfold localCoeff subsetDifference
  rw [map_powerset_finset, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.card_map, subsetConfig_map]

private theorem sum_localCoeff {α : Type*} [Fintype α] [DecidableEq α]
    (F : Conf → ℂ) (x : α → ℂ) (k : ℕ) :
    (∑ e : Fin k ↪ α, localCoeff F k (x ∘ e)) =
      (k.factorial : ℂ) * ∑ s ∈ (Finset.univ : Finset α).powersetCard k,
        subsetDifference (fun t => F (subsetConfig x t)) s := by
  classical
  have h := (orderedSubsetEquiv α k).sum_comp (fun e => localCoeff F k (x ∘ e))
  rw [← h, Fintype.sum_prod_type]
  simp_rw [localCoeff_eq, orderedSubsetEquiv_range]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  exact (Finset.sum_subtype _ (fun t => by simp [Finset.mem_powersetCard])
    (fun t => subsetDifference (fun s => F (subsetConfig x s)) t)).symm

private theorem tsum_localCoeff {α : Type*} [Fintype α] [DecidableEq α]
    (F : Conf → ℂ) (x : α → ℂ) :
    (∑' k : ℕ, (k.factorial : ℂ)⁻¹ * ∑ e : Fin k ↪ α, localCoeff F k (x ∘ e)) =
      F (subsetConfig x Finset.univ) := by
  classical
  simp_rw [sum_localCoeff, ← mul_assoc]
  have hFac (k : ℕ) : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
  simp_rw [inv_mul_cancel₀ (hFac _), one_mul]
  rw [tsum_eq_sum (s := Finset.range (Fintype.card α + 1))]
  · rw [← Finset.card_univ (α := α), ← Finset.sum_disjiUnion _ _
      ((Finset.univ : Finset α).pairwise_disjoint_powersetCard.set_pairwise _),
      ← Finset.powerset_card_disjiUnion, sum_subsetDifference]
  · intro k hk
    have hk' : Fintype.card α < k := by simpa using hk
    have hz : (Finset.univ : Finset α).powersetCard k = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using hk')
    rw [hz, Finset.sum_empty]

open ProbabilityTheory

private def windowTuples (k : ℕ) (B : Set ℂ) : Set (Fin k → ℂ) :=
  Set.univ.pi fun _ => B

private theorem measurableSet_windowTuples (k : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    MeasurableSet (windowTuples k B) := GinibreLimit.Moments.measurableSet_pi_ball hB

private def localMarksKernel (k : ℕ) {B : Set ℂ} (hB : MeasurableSet B) : Kernel Conf (Fin k → ℂ) :=
  (campbellKernel k).fst.restrict (measurableSet_windowTuples k hB)

private instance (k : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    IsSFiniteKernel (localMarksKernel k hB) := by
  unfold localMarksKernel
  infer_instance

private theorem localMarksKernel_apply (k : ℕ) {B : Set ℂ} (hB : MeasurableSet B) (ξ : Conf)
    [Fintype {u : Occ ξ // u.1 ∈ B}] :
    localMarksKernel k hB ξ = ∑ e : Fin k ↪ {u : Occ ξ // u.1 ∈ B},
      Measure.dirac (fun i => (e i).1.1) := by
  ext A hA
  rw [localMarksKernel, Kernel.restrict_apply' _ _ _ hA,
    Kernel.fst_apply' _ _ (hA.inter (measurableSet_windowTuples k hB))]
  change campbellKernel k ξ (Prod.fst ⁻¹' (A ∩ windowTuples k B)) = _
  rw [← lintegral_indicator_one (measurable_fst (hA.inter (measurableSet_windowTuples k hB))),
    lintegral_campbellKernel k ξ ((measurable_one).indicator
      (measurable_fst (hA.inter (measurableSet_windowTuples k hB))))]
  have he (e : Fin k ↪ Occ ξ) :
      (Prod.fst ⁻¹' (A ∩ windowTuples k B)).indicator (1 : (Fin k → ℂ) × Conf → ℝ≥0∞)
        (tuple ξ e, erase ξ e) =
        ({e : Fin k ↪ Occ ξ | ∀ i, tuple ξ e i ∈ B}).indicator
          (fun e => A.indicator (1 : (Fin k → ℂ) → ℝ≥0∞) (tuple ξ e)) e := by
    by_cases hj : ∀ i, tuple ξ e i ∈ B <;> by_cases ha : tuple ξ e ∈ A <;>
      simp [Set.indicator, hj, ha, windowTuples, Set.mem_pi]
  simp_rw [he]
  rw [← _root_.tsum_subtype]
  have h := (winEmb ξ (B := B) k).symm.tsum_eq
    (fun e : {e : Fin k ↪ Occ ξ // ∀ j, tuple ξ e j ∈ B} =>
      A.indicator (1 : (Fin k → ℂ) → ℝ≥0∞) (tuple ξ e.1))
  calc
    _ = ∑' e : Fin k ↪ {u : Occ ξ // u.1 ∈ B},
      A.indicator (1 : (Fin k → ℂ) → ℝ≥0∞) (fun i => (e i).1.1) := h.symm
    _ = _ := by
      rw [tsum_fintype]
      simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.dirac_apply' _ hA]

private theorem localMarksKernel_integral (F : Conf → ℂ) (k : ℕ) {B : Set ℂ}
    (hB : MeasurableSet B) (ξ : Conf) [Fintype {u : Occ ξ // u.1 ∈ B}] :
    (∫ p, localCoeff F k p ∂localMarksKernel k hB ξ) =
      ∑ e : Fin k ↪ {u : Occ ξ // u.1 ∈ B},
        localCoeff F k ((fun u : {u : Occ ξ // u.1 ∈ B} => u.1.1) ∘ e) := by
  rw [localMarksKernel_apply]
  rw [integral_finsetSum_measure]
  · simp [integral_dirac, Function.comp_def]
  · intro e _
    exact integrable_dirac (f := localCoeff F k) (by simp)

private theorem local_inversion {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    {F : Conf → ℂ} (hF : ∀ ξ η : Conf,
      ξ.toMeasure.restrict B = η.toMeasure.restrict B → F ξ = F η) (ξ : Conf) :
    (∑' k : ℕ, (k.factorial : ℂ)⁻¹ * ∫ p, localCoeff F k p ∂localMarksKernel k hB ξ) = F ξ := by
  classical
  let : Finite {u : Occ ξ // u.1 ∈ B} := GinibreLimit.IsGinUnique.finite_occIn ξ hB hb
  let : Fintype {u : Occ ξ // u.1 ∈ B} := Fintype.ofFinite _
  simp_rw [localMarksKernel_integral]
  rw [tsum_localCoeff]
  apply hF
  rw [subsetConfig_window ξ hB, Measure.restrict_restrict hB, inter_self]

private theorem localMarks_marginal (P : Measure Conf) [SFinite P] (k : ℕ)
    {B : Set ℂ} (hB : MeasurableSet B) :
    (P ⊗ₘ localMarksKernel k hB).snd = (GinibreLimit.factorialMarks P k).restrict (windowTuples k B) := by
  ext A hA
  rw [Measure.snd_compProd, Measure.bind_apply hA (Kernel.aemeasurable _),
    Measure.restrict_apply hA, GinibreLimit.factorialMarks, Measure.map_apply measurable_fst
      (hA.inter (measurableSet_windowTuples k hB)), Gamma,
    Measure.bind_apply (measurable_fst (hA.inter (measurableSet_windowTuples k hB))) (Kernel.aemeasurable _)]
  apply lintegral_congr
  intro ξ
  rw [localMarksKernel, Kernel.restrict_apply' _ _ _ hA,
    Kernel.fst_apply' _ _ (hA.inter (measurableSet_windowTuples k hB))]
  rfl

private def windowTerm {B : Set ℂ} (hB : MeasurableSet B) (F : Conf → ℂ)
    (k : ℕ) (ξ : Conf) : ℂ :=
  (k.factorial : ℂ)⁻¹ * ∫ p, localCoeff F k p ∂localMarksKernel k hB ξ

private theorem measurable_windowTerm {B : Set ℂ} (hB : MeasurableSet B)
    {F : Conf → ℂ} (hF : Measurable F) (k : ℕ) : Measurable (windowTerm hB F k) :=
  measurable_const.mul (measurable_localCoeff hF k).stronglyMeasurable.integral_kernel.measurable

private theorem volume_windowTuples (k : ℕ) (B : Set ℂ) :
    volume (windowTuples k B) = volume B ^ k := by
  simp [windowTuples, volume_pi_pi, Finset.prod_const]

private theorem localMoments {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    (P : ProbabilityMeasure Conf) (r : ∀ k : ℕ, (Fin k → ℂ) → ℝ≥0∞)
    (hP : ∀ k, GinibreLimit.factorialMarks P k = volume.withDensity (r k))
    (hr : ∀ k p, r k p ≤ ENNReal.ofReal (Real.pi⁻¹ ^ k))
    (k : ℕ) :
    ((P : Measure Conf) ⊗ₘ localMarksKernel k hB).snd Set.univ ≤
      ENNReal.ofReal ((Real.pi⁻¹ * (volume B).toReal) ^ k) := by
  have hfin : volume B ≠ ⊤ := hb.measure_lt_top.ne
  rw [localMarks_marginal, hP, Measure.restrict_apply_univ,
    withDensity_apply _ (measurableSet_windowTuples k hB)]
  refine (lintegral_mono (hr k)).trans_eq ?_
  rw [lintegral_const, Measure.restrict_apply_univ, volume_windowTuples,
    ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

private theorem integrable_comp_local {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    (P : ProbabilityMeasure Conf) (r : ∀ k : ℕ, (Fin k → ℂ) → ℝ≥0∞)
    (hP : ∀ k, GinibreLimit.factorialMarks P k = volume.withDensity (r k))
    (hr : ∀ k p, r k p ≤ ENNReal.ofReal (Real.pi⁻¹ ^ k))
    {F : Conf → ℂ} (hF : Measurable F) (k : ℕ) {C : ℝ} (hC : ∀ p, ‖localCoeff F k p‖ ≤ C) :
    Integrable (fun p : Conf × (Fin k → ℂ) => localCoeff F k p.2)
      ((P : Measure Conf) ⊗ₘ localMarksKernel k hB) := by
  let μ := (P : Measure Conf) ⊗ₘ localMarksKernel k hB
  have hm : IsFiniteMeasure μ := ⟨by
    have h := (localMoments hB hb P r hP hr k).trans_lt ENNReal.ofReal_lt_top
    simpa [Measure.snd, Measure.map_apply measurable_snd MeasurableSet.univ] using h⟩
  exact Integrable.of_bound ((measurable_localCoeff hF k).comp measurable_snd).aestronglyMeasurable
    C (ae_of_all _ fun p => hC p.2)

private def coeffIntegral {B : Set ℂ} (F : Conf → ℂ)
    (r : ∀ k : ℕ, (Fin k → ℂ) → ℝ≥0∞) (k : ℕ) : ℂ :=
  (k.factorial : ℂ)⁻¹ * ∫ p in windowTuples k B, localCoeff F k p * ((r k p).toReal : ℂ)

private theorem integral_windowTerm {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    (P : ProbabilityMeasure Conf) (r : ∀ k : ℕ, (Fin k → ℂ) → ℝ≥0∞)
    (hP : ∀ k, GinibreLimit.factorialMarks P k = volume.withDensity (r k))
    (hr : ∀ k p, r k p ≤ ENNReal.ofReal (Real.pi⁻¹ ^ k))
    (hrm : ∀ k, Measurable (r k)) {F : Conf → ℂ} (hF : Measurable F)
    (k : ℕ) {C : ℝ} (hC : ∀ p, ‖localCoeff F k p‖ ≤ C) :
    (∫ ξ, windowTerm hB F k ξ ∂(P : Measure Conf)) = coeffIntegral (B := B) F r k := by
  let μ := (P : Measure Conf) ⊗ₘ localMarksKernel k hB
  have hi := integrable_comp_local hB hb P r hP hr hF k hC
  have h₁ : (∫ ξ, ∫ p, localCoeff F k p ∂localMarksKernel k hB ξ ∂(P : Measure Conf)) =
      ∫ p, localCoeff F k p ∂μ.snd := by
    rw [← Measure.integral_compProd hi, Measure.snd, integral_map measurable_snd.aemeasurable
      (measurable_localCoeff hF k).aestronglyMeasurable]
  simp only [windowTerm, coeffIntegral, integral_const_mul]
  rw [h₁, localMarks_marginal, hP, restrict_withDensity (measurableSet_windowTuples k hB),
    integral_withDensity_eq_integral_toReal_smul (hrm k)
      (ae_of_all _ fun p => (hr k p).trans_lt ENNReal.ofReal_lt_top)]
  simp [Complex.real_smul, mul_comm]

private theorem lintegral_windowTerm_le {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    (P : ProbabilityMeasure Conf) (r : ∀ k : ℕ, (Fin k → ℂ) → ℝ≥0∞)
    (hP : ∀ k, GinibreLimit.factorialMarks P k = volume.withDensity (r k))
    (hr : ∀ k p, r k p ≤ ENNReal.ofReal (Real.pi⁻¹ ^ k))
    {F : Conf → ℂ} (hF : Measurable F) (k : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ p, ‖localCoeff F k p‖ ≤ C) :
    (∫⁻ ξ, ‖windowTerm hB F k ξ‖ₑ ∂(P : Measure Conf)) ≤
      ENNReal.ofReal (C * (Real.pi⁻¹ * (volume B).toReal) ^ k / k.factorial) := by
  let μ := (P : Measure Conf) ⊗ₘ localMarksKernel k hB
  have hkpos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hme := measurable_localCoeff hF k
  calc
    _ ≤ ∫⁻ ξ, ENNReal.ofReal (k.factorial : ℝ)⁻¹ *
        (∫⁻ p, ‖localCoeff F k p‖ₑ ∂localMarksKernel k hB ξ) ∂(P : Measure Conf) := by
      apply lintegral_mono
      intro ξ
      change ‖(k.factorial : ℂ)⁻¹ * ∫ p, localCoeff F k p ∂localMarksKernel k hB ξ‖ₑ ≤ _
      rw [enorm_mul, ← ofReal_norm, norm_inv, Complex.norm_natCast]
      exact mul_le_mul_right
        (enorm_integral_le_lintegral_enorm (μ := localMarksKernel k hB ξ) (localCoeff F k)) _
    _ = ENNReal.ofReal (k.factorial : ℝ)⁻¹ * ∫⁻ p, ‖localCoeff F k p‖ₑ ∂μ.snd := by
      rw [lintegral_const_mul _ (hme.enorm.lintegral_kernel), Measure.snd,
        lintegral_map hme.enorm measurable_snd]
      congr 1
      have hm : Measurable (fun p : Conf × (Fin k → ℂ) => ‖localCoeff F k p.2‖ₑ) :=
        hme.enorm.comp measurable_snd
      exact (Measure.lintegral_compProd hm).symm
    _ ≤ ENNReal.ofReal (k.factorial : ℝ)⁻¹ * (ENNReal.ofReal C *
        ENNReal.ofReal ((Real.pi⁻¹ * (volume B).toReal) ^ k)) := by
      apply mul_le_mul_right
      calc
        _ ≤ ∫⁻ _p : Fin k → ℂ, ENNReal.ofReal C ∂μ.snd := lintegral_mono fun p => by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hbound p)
        _ ≤ _ := by rw [lintegral_const]; exact mul_le_mul_right (localMoments hB hb P r hP hr k) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul hC,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hkpos.le)]
      congr 1
      ring

private theorem norm_localCoeff_le {F : Conf → ℂ} {B : Set ℂ} {C : ℝ} (hC : 0 ≤ C)
    (d : ℕ) (hF : ∀ ξ, ‖F ξ‖ ≤ C * (1 + (ξ.toMeasure B).toReal) ^ d)
    (k : ℕ) (p : Fin k → ℂ) :
    ‖localCoeff F k p‖ ≤ C * ((2 : ℝ) ^ (d + 1)) ^ k := by
  classical
  have ht (s : Finset (Fin k)) : (subsetConfig p s).toMeasure B ≤ (k : ℝ≥0∞) := by
    calc
      _ ≤ (subsetConfig p s).toMeasure Set.univ := measure_mono (Set.subset_univ _)
      _ = (s.card : ℝ≥0∞) := by
        rw [subsetConfig_measure]
        simp [Measure.coe_finsetSum]
      _ ≤ _ := by exact_mod_cast (show s.card ≤ k by simpa using Finset.card_le_univ s)
  have hb : ∀ s : Finset (Fin k), ‖F (subsetConfig p s)‖ ≤ C * ((2 : ℝ) ^ d) ^ k := by
    intro s
    refine (hF _).trans ?_
    have hst := ENNReal.toReal_mono (ENNReal.natCast_ne_top k) (ht s)
    rw [ENNReal.toReal_natCast] at hst
    have hk : (1 + (k : ℝ)) ≤ (2 : ℝ) ^ k := by
      have h := Nat.choose_succ_le_two_pow k 1
      rw [Nat.choose_one_right] at h
      exact_mod_cast (by simpa only [Nat.add_comm] using h : 1 + k ≤ 2 ^ k)
    rw [← pow_mul, Nat.mul_comm d k, pow_mul]
    have hs : 1 + ((subsetConfig p s).toMeasure B).toReal ≤ 1 + (k : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hs.trans hk) d) hC
  unfold localCoeff subsetDifference
  calc
    _ ≤ ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset, ‖(-1 : ℂ) ^ (Finset.univ.card - t.card) *
        F (subsetConfig p t)‖ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ (Finset.univ : Finset (Fin k)).powerset, C * ((2 : ℝ) ^ d) ^ k :=
      Finset.sum_le_sum fun t _ => by simpa [norm_mul, norm_pow] using hb t
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ (2 : ℝ) d, mul_pow]
      ring

private theorem summable_window_bound (C a : ℝ) :
    Summable (fun k : ℕ => C * a ^ k / k.factorial) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp a).summable.mul_left C
  simpa only [mul_div_assoc] using h

private theorem local_ordered_series {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    (P : ProbabilityMeasure Conf) (r : ∀ k : ℕ, (Fin k → ℂ) → ℝ≥0∞)
    (hP : ∀ k, GinibreLimit.factorialMarks P k = volume.withDensity (r k))
    (hr : ∀ k p, r k p ≤ ENNReal.ofReal (Real.pi⁻¹ ^ k))
    (hrm : ∀ k, Measurable (r k))
    {F : Conf → ℂ} (hF : Measurable F)
    (hLoc : ∀ ξ η : Conf, ξ.toMeasure.restrict B = η.toMeasure.restrict B → F ξ = F η)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hbound : ∀ k p, ‖localCoeff F k p‖ ≤ C * D ^ k) :
    (∫ ξ, F ξ ∂(P : Measure Conf)) = ∑' k, coeffIntegral (B := B) F r k := by
  have he : (fun ξ => ∑' k, windowTerm hB F k ξ) = F :=
    funext (local_inversion hB hb hLoc)
  conv_lhs => rw [← he]
  rw [integral_tsum (fun k => (measurable_windowTerm hB hF k).aestronglyMeasurable)]
  · exact tsum_congr fun k => integral_windowTerm hB hb P r hP hr hrm hF k (hbound k)
  · let a := D * (Real.pi⁻¹ * (volume B).toReal)
    have hs := summable_window_bound C a
    have hnon (k : ℕ) : 0 ≤ C * a ^ k / k.factorial := by
      dsimp [a]
      positivity
    apply ne_of_lt
    calc
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (C * a ^ k / k.factorial) := by
        apply ENNReal.tsum_le_tsum
        intro k
        simpa only [a, mul_pow, ← mul_assoc] using
          (lintegral_windowTerm_le hB hb P r hP hr hF k (by positivity) (hbound k))
      _ = ENNReal.ofReal (∑' k : ℕ, C * a ^ k / k.factorial) :=
        (ENNReal.ofReal_tsum_of_nonneg hnon hs).symm
      _ < ⊤ := ENNReal.ofReal_lt_top

/-- Local convergence on bounded Borel windows, for measurable tests of polynomial count growth. -/
theorem localTest_tendsto {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    {F : Conf → ℂ} (hF : Measurable F)
    (hLoc : ∀ ξ η : Conf, ξ.toMeasure.restrict B = η.toMeasure.restrict B → F ξ = F η)
    {C : ℝ} (hC : 0 ≤ C) (d : ℕ) (hBound : ∀ ξ, ‖F ξ‖ ≤ C * (1 + (ξ.toMeasure B).toReal) ^ d) :
    Tendsto (fun N => ∫ ξ, F ξ ∂(shiftedProcess 1 N : Measure Conf)) atTop
      (𝓝 (∫ ξ, F ξ ∂(palmLaw : Measure Conf))) := by
  let D : ℝ := (2 : ℝ) ^ (d + 1)
  let a : ℝ := D * (Real.pi⁻¹ * (volume B).toReal)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hcf : ∀ k p, ‖localCoeff F k p‖ ≤ C * D ^ k := norm_localCoeff_le hC d hBound
  have hr (N k : ℕ) (p : Fin k → ℂ) :
      orbitDensity 1 N k p ≤ ENNReal.ofReal (Real.pi⁻¹ ^ k) := by
    rw [ENNReal.ofReal_pow (by positivity)]
    exact orbitDensity_le 1 N k p
  have hseries (N : ℕ) :=
    local_ordered_series hB hb (shiftedProcess 1 N) (orbitDensity 1 N)
      (factorialMarks_orbit 1 N) (hr N) (measurable_orbitDensity 1 N) hF hLoc hC hD hcf
  let P : ProbabilityMeasure Conf := ⟨palmLaw, inferInstance⟩
  have hpalm : (∫ ξ, F ξ ∂palmLaw) = ∑' k, coeffIntegral (B := B) F rootedDensity k :=
    local_ordered_series hB hb P rootedDensity factorialMarks_palmLaw
      rootedDensity_le measurable_rootedDensity hF hLoc hC hD hcf
  rw [hpalm]
  simp only [hseries]
  apply tendsto_tsum_of_dominated_convergence (summable_window_bound C a)
  · intro k
    exact (localFactorialTest_tendsto k hB hb (measurable_localCoeff hF k)
      (by positivity) (fun p _ => hcf k p)).const_mul _
  · apply Eventually.of_forall
    intro N k
    change ‖coeffIntegral (B := B) F (orbitDensity 1 N) k‖ ≤ C * a ^ k / k.factorial
    rw [← integral_windowTerm hB hb (shiftedProcess 1 N) (orbitDensity 1 N)
      (factorialMarks_orbit 1 N) (hr N) (measurable_orbitDensity 1 N) hF k (hcf k)]
    have hbound := (enorm_integral_le_lintegral_enorm (windowTerm hB F k)).trans
      (lintegral_windowTerm_le hB hb (shiftedProcess 1 N) (orbitDensity 1 N)
        (factorialMarks_orbit 1 N) (hr N) hF k (by positivity) (hcf k))
    have hre := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (by positivity)] at hre
    simpa only [a, mul_pow, ← mul_assoc] using hre

/-- The bounded local test case requires neither continuity nor a boundary-null condition. -/
theorem localTest_tendsto_bounded {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    {F : Conf → ℂ} (hF : Measurable F)
    (hLoc : ∀ ξ η : Conf, ξ.toMeasure.restrict B = η.toMeasure.restrict B → F ξ = F η)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ ξ, ‖F ξ‖ ≤ C) :
    Tendsto (fun N => ∫ ξ, F ξ ∂(shiftedProcess 1 N : Measure Conf)) atTop
      (𝓝 (∫ ξ, F ξ ∂(palmLaw : Measure Conf))) :=
  localTest_tendsto hB hb hF hLoc hC 0 (by simpa using hBound)

end Local

end
end Ginibre.Dyn.FiniteOrbit
