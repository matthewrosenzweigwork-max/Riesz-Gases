import Ginibre.Limit.TheoremD
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-! # Isometry invariance of the infinite Ginibre law -/

namespace GinibreLimit.Invariance

open MeasureTheory Set Matrix
open Ginibre.ConfSpace Ginibre.Finite Ginibre.Limit.Determine
open scoped ENNReal ComplexConjugate

noncomputable section

private lemma isBounded_preimage_iso (T : ℂ ≃ᵢ ℂ) {B : Set ℂ}
    (hB : Bornology.IsBounded B) : Bornology.IsBounded (T ⁻¹' B) := by
  have h : T ⁻¹' B = T.symm '' B := by
    ext z
    constructor
    · intro hz
      exact ⟨T z, hz, T.symm_apply_apply z⟩
    · rintro ⟨y, hy, rfl⟩
      change T (T.symm y) ∈ B
      rwa [T.apply_symm_apply]
  rw [h]
  exact T.symm.isometry.lipschitzWith.isBounded_image hB

/-- Push forward a locally finite counting measure by a Euclidean isometry. -/
def mapConf (T : ℂ ≃ᵢ ℂ) (ξ : Conf) : Conf where
  toMeasure := Measure.map T ξ.toMeasure
  count_nat B hB hb := by
    rw [Measure.map_apply T.continuous.measurable hB]
    exact ξ.count_nat _ (T.continuous.measurable hB) (isBounded_preimage_iso T hb)

theorem mapConf_apply (T : ℂ ≃ᵢ ℂ) (ξ : Conf) {B : Set ℂ} (hB : MeasurableSet B) :
    (mapConf T ξ).toMeasure B = ξ.toMeasure (T ⁻¹' B) :=
  Measure.map_apply T.continuous.measurable hB

theorem measurable_mapConf (T : ℂ ≃ᵢ ℂ) : Measurable (mapConf T) := by
  apply measurable_iff_toMeasure.2
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp_rw [mapConf_apply T _ hB]
  exact measurable_count (T.continuous.measurable hB)

private lemma iso_eq_linear_add (T : ℂ ≃ᵢ ℂ) (z : ℂ) :
    T z = T.toRealLinearIsometryEquiv z + T 0 := by
  rw [IsometryEquiv.toRealLinearIsometryEquiv_apply, sub_add_cancel]

/-- Every Euclidean isometry of the complex plane preserves planar volume. -/
theorem measurePreserving_iso (T : ℂ ≃ᵢ ℂ) :
    MeasurePreserving T (volume : Measure ℂ) volume := by
  have h := (measurePreserving_add_right (volume : Measure ℂ) (T 0)).comp
    T.toRealLinearIsometryEquiv.measurePreserving
  convert h using 1
  exact funext (iso_eq_linear_add T)

/-- The phase multiplying the left coordinate of the kernel after translation by `a`. -/
def translationPhase (a z : ℂ) : ℂ :=
  Complex.exp (((z * conj a).im : ℂ) * Complex.I)

theorem norm_translationPhase (a z : ℂ) : ‖translationPhase a z‖ = 1 := by
  simp [translationPhase, Complex.norm_exp, Complex.mul_re]

private def kernelExponent (z w : ℂ) : ℂ :=
  ((-Complex.normSq z / 2 : ℝ) : ℂ) + ((-Complex.normSq w / 2 : ℝ) : ℂ) + z * conj w

private lemma Kinf_eq_exp (z w : ℂ) :
    Kinf z w = (Real.pi⁻¹ : ℝ) * Complex.exp (kernelExponent z w) := by
  rw [Kinf, kernelExponent, Complex.exp_add, Complex.exp_add,
    ← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

/-- Translation changes the infinite Ginibre kernel by a diagonal gauge. -/
theorem Kinf_add_gauge (a z w : ℂ) :
    Kinf (z + a) (w + a) = translationPhase a z * Kinf z w * conj (translationPhase a w) := by
  have hE : kernelExponent (z + a) (w + a) =
      ((z * conj a).im : ℂ) * Complex.I + kernelExponent z w +
        conj (((w * conj a).im : ℂ) * Complex.I) := by
    apply Complex.ext <;>
      simp [kernelExponent, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring
  rw [Kinf_eq_exp, Kinf_eq_exp, hE, Complex.exp_add, Complex.exp_add, Complex.exp_conj,
    translationPhase, translationPhase]
  ring

/-- Multiplication by a unit complex number leaves the kernel itself invariant. -/
theorem Kinf_unit_mul (u z w : ℂ) (hu : ‖u‖ = 1) :
    Kinf (u * z) (u * w) = Kinf z w := by
  have hu' : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have hprod : (u * z) * conj (u * w) = z * conj w := by
    rw [map_mul]
    calc
      _ = (u * conj u) * (z * conj w) := by ring
      _ = _ := by rw [hu', one_mul]
  unfold Kinf
  change _ * Complex.exp ((u * z) * conj (u * w)) = _ * Complex.exp (z * conj w)
  rw [hprod]
  simp [hu]

/-- Reflection conjugates all kernel entries. -/
theorem Kinf_conj (z w : ℂ) : Kinf (conj z) (conj w) = conj (Kinf z w) := by
  rw [Kinf_eq_exp, Kinf_eq_exp, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [kernelExponent, Complex.normSq_conj, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_conj]

/-- The translation gauge cancels from the determinant. -/
theorem det_Kinf_add (a : ℂ) {n : ℕ} (p : Fin n → ℂ) :
    (Matrix.of fun i j => Kinf (p i + a) (p j + a)).det =
      (Matrix.of fun i j => Kinf (p i) (p j)).det := by
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => Kinf (p i) (p j)
  let d : Fin n → ℂ := fun i => translationPhase a (p i)
  have hM : (Matrix.of fun i j => Kinf (p i + a) (p j + a)) =
      Matrix.diagonal d * M * Matrix.diagonal (fun j => conj (d j)) := by
    ext i j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, M, d, Kinf_add_gauge]
  have hu : (∏ i, d i) * (∏ i, conj (d i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_translationPhase]
    norm_num
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  change (∏ i, d i) * M.det * (∏ i, conj (d i)) = M.det
  rw [mul_right_comm, hu, one_mul]

/-- Reflection preserves the determinant because the Hermitian Gram determinant is real. -/
theorem det_Kinf_conj {n : ℕ} (p : Fin n → ℂ) :
    (Matrix.of fun i j => Kinf (conj (p i)) (conj (p j))).det =
      (Matrix.of fun i j => Kinf (p i) (p j)).det := by
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => Kinf (p i) (p j)
  have hM : (Matrix.of fun i j => Kinf (conj (p i)) (conj (p j))) =
      M.map (starRingEnd ℂ) := by
    ext i j
    exact Kinf_conj _ _
  have h := (Complex.le_def.mp (det_Kinf_le n p).1).2
  rw [hM]
  calc
    _ = conj M.det := ((starRingEnd ℂ).map_det M).symm
    _ = M.det := by
      apply Complex.ext <;> simp [show M.det.im = 0 from h.symm]

/-- The infinite Ginibre determinant is invariant under every Euclidean isometry. -/
theorem det_Kinf_iso (T : ℂ ≃ᵢ ℂ) {n : ℕ} (p : Fin n → ℂ) :
    (Matrix.of fun i j => Kinf (T (p i)) (T (p j))).det =
      (Matrix.of fun i j => Kinf (p i) (p j)).det := by
  have h : (Matrix.of fun i j => Kinf (T (p i)) (T (p j))) =
      Matrix.of (fun i j => Kinf (T.toRealLinearIsometryEquiv (p i) + T 0)
        (T.toRealLinearIsometryEquiv (p j) + T 0)) := by
    ext i j
    simp only [Matrix.of_apply, iso_eq_linear_add T (p i), iso_eq_linear_add T (p j)]
  rw [h, det_Kinf_add]
  obtain ⟨u, hu | hu⟩ := linear_isometry_complex T.toRealLinearIsometryEquiv
  · simp_rw [hu, rotation_apply, Kinf_unit_mul _ _ _ (Circle.norm_coe u)]
  · simp_rw [hu, LinearIsometryEquiv.trans_apply, rotation_apply,
      Kinf_unit_mul _ _ _ (Circle.norm_coe u), Complex.conjLIE_apply]
    exact det_Kinf_conj p

/-- The box determinant integral is unchanged by taking the isometric preimages of all windows. -/
theorem determinantBoxMoment_preimage_iso (T : ℂ ≃ᵢ ℂ) {m : ℕ}
    (B : Fin m → Set ℂ) (k : Fin m → ℕ) :
    determinantBoxMoment (fun i => T ⁻¹' B i) k = determinantBoxMoment B k := by
  let J := Fin (Fintype.card (Σ i, Fin (k i)))
  let e : J ≃ (Σ i, Fin (k i)) := (Fintype.equivFin _).symm
  let C : J → Set ℂ := fun j => B (e j).1
  let S : (J → ℂ) ≃ᵐ (J → ℂ) :=
    MeasurableEquiv.piCongrRight fun _ => T.toHomeomorph.toMeasurableEquiv
  have hS : MeasurePreserving S volume volume :=
    volume_preserving_pi fun _ : J => measurePreserving_iso T
  have hpre : S ⁻¹' Set.pi univ C = Set.pi univ (fun j => T ⁻¹' C j) := by
    ext p
    rfl
  let f : (J → ℂ) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Matrix.of fun i j => Kinf (p i) (p j)).det.re
  have hf (p : J → ℂ) : f (S p) = f p := by
    change ENNReal.ofReal (Matrix.of fun i j => Kinf (T (p i)) (T (p j))).det.re = _
    rw [det_Kinf_iso T p]
  have h := hS.setLIntegral_comp_preimage_emb S.measurableEmbedding f (Set.pi univ C)
  rw [hpre] at h
  simp_rw [hf] at h
  exact h

/-- Isometric pushforward transports joint count laws by the corresponding window preimages. -/
theorem jointCountLaw_mapConf (T : ℂ ≃ᵢ ℂ) (P : ProbabilityMeasure Conf) {m : ℕ}
    {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) :
    jointCountLaw (P.map (mapConf T) : Measure Conf) B =
      jointCountLaw (P : Measure Conf) (fun i => T ⁻¹' B i) := by
  have hm : Measurable (fun ξ : Conf => fun i => countNat (B i) ξ) :=
    measurable_pi_iff.2 fun i => measurable_countNat (hB i)
  rw [jointCountLaw, ProbabilityMeasure.toMeasure_map, Measure.map_map hm (measurable_mapConf T),
    jointCountLaw]
  congr 1
  funext ξ i
  simp only [Function.comp_apply, countNat, mapConf_apply T ξ (hB i)]

/-- The pushforward of Ginibre by any Euclidean isometry has Ginibre box moments. -/
theorem hasGinibreBoxMoments_map_iso (T : ℂ ≃ᵢ ℂ) :
    HasGinibreBoxMoments (ginInf.map (mapConf T)) := by
  intro m B hB hb hd hfront k
  rw [jointCountLaw_mapConf T ginInf hB, ← determinantBoxMoment_preimage_iso T B k]
  refine factorialMoment_ginInf (fun i => T.continuous.measurable (hB i))
    (fun i => isBounded_preimage_iso T (hb i))
    (fun i j hij => (hd hij).preimage T) (fun i => ?_) k
  change volume (frontier (T.toHomeomorph ⁻¹' B i)) = 0
  rw [← T.toHomeomorph.preimage_frontier]
  change volume (T ⁻¹' frontier (B i)) = 0
  rw [(measurePreserving_iso T).measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet]
  exact hfront i

/-- The infinite Ginibre law is invariant under every Euclidean isometry of `ℂ`. -/
theorem map_ginInf_iso (T : ℂ ≃ᵢ ℂ) : ginInf.map (mapConf T) = ginInf :=
  ginibre_existsUnique.unique (hasGinibreBoxMoments_map_iso T) ginInf_hasGinibreBoxMoments

theorem map_ginInf_translate (a : ℂ) : ginInf.map (mapConf (IsometryEquiv.addRight a)) = ginInf :=
  map_ginInf_iso _

theorem map_ginInf_rotate (θ : ℝ) :
    ginInf.map (mapConf (rotation (Circle.exp θ)).toIsometryEquiv) = ginInf :=
  map_ginInf_iso _

theorem map_ginInf_conj :
    ginInf.map (mapConf Complex.conjLIE.toIsometryEquiv) = ginInf :=
  map_ginInf_iso _

end
end GinibreLimit.Invariance
