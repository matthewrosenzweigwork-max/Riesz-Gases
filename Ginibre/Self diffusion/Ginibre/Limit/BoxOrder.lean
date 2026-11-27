import Ginibre.Limit.Determine

/-!
# Ordering invariance of `determinantBoxMoment`
-/

noncomputable section

namespace Ginibre.Limit.BoxOrder

open MeasureTheory Set Ginibre.Finite Ginibre.Limit.Determine
open scoped ENNReal

/-- The Ginibre determinant is invariant under relabelling of the points. -/
theorem det_Kinf_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ) :
    (Matrix.of fun i j => Kinf (z (σ i)) (z (σ j))).det =
      (Matrix.of fun i j => Kinf (z i) (z j)).det := by
  have h := Matrix.det_submatrix_equiv_self σ (Matrix.of fun i j => Kinf (z i) (z j))
  simpa [Matrix.submatrix] using h

/-- Determinant of the Ginibre kernel matrix, for an arbitrary finite index type. -/
def kinfDet {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℂ) : ℂ :=
  (Matrix.of fun i j : ι => Kinf (z i) (z j)).det

/-- Determinant invariance under an equivalence of finite index types. -/
theorem kinfDet_equiv {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (τ : ι' ≃ ι) (z : ι → ℂ) : kinfDet (fun i => z (τ i)) = kinfDet z := by
  have h := Matrix.det_submatrix_equiv_self τ (Matrix.of fun i j : ι => Kinf (z i) (z j))
  simpa [kinfDet, Matrix.submatrix] using h

/-- Reindexing a box integral of the determinant by an equivalence of coordinate index types. -/
theorem lintegral_box_equiv {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (C : ι → Set ℂ) (τ : ι' ≃ ι) :
    ∫⁻ z in Set.pi univ (fun j => C (τ j)), ENNReal.ofReal (kinfDet z).re =
      ∫⁻ z in Set.pi univ C, ENNReal.ofReal (kinfDet z).re := by
  classical
  let g := MeasurableEquiv.piCongrLeft (fun _ : ι => ℂ) τ
  have hg : MeasurePreserving g volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : ι => ℂ) τ
  have hpre : g ⁻¹' Set.pi univ C = Set.pi univ (fun j => C (τ j)) :=
    Equiv.piCongrLeft_preimage_univ_pi τ C
  have hf : ∀ x : ι' → ℂ,
      ENNReal.ofReal (kinfDet (g x)).re = ENNReal.ofReal (kinfDet x).re := by
    intro x
    have hgx : ∀ i, g x (τ i) = x i := fun i => by
      simp [g, MeasurableEquiv.coe_piCongrLeft]
    have := kinfDet_equiv τ (g x)
    simp only [hgx] at this
    rw [this]
  have key := hg.setLIntegral_comp_preimage_emb g.measurableEmbedding
    (fun z : ι → ℂ => ENNReal.ofReal (kinfDet z).re) (Set.pi univ C)
  rw [hpre] at key
  simp only [hf] at key
  exact key

/-- Determinant invariance under permutations of the points. -/
theorem det_Kinf_equiv {n : ℕ} (τ : Fin n ≃ Fin n) (z : Fin n → ℂ) :
    (Matrix.of fun i j => Kinf (z (τ i)) (z (τ j))).det =
      (Matrix.of fun i j => Kinf (z i) (z j)).det :=
  det_Kinf_perm τ z

/-- Reindexing a box integral of the determinant by a permutation of coordinates. -/
theorem lintegral_box_perm {n : ℕ} (C : Fin n → Set ℂ) (τ : Fin n ≃ Fin n) :
    ∫⁻ z in Set.pi univ (fun j => C (τ j)),
        ENNReal.ofReal (Matrix.of fun i j => Kinf (z i) (z j)).det.re =
      ∫⁻ z in Set.pi univ C,
        ENNReal.ofReal (Matrix.of fun i j => Kinf (z i) (z j)).det.re :=
  lintegral_box_equiv C τ

/-- **Ordering invariance**: any enumeration of the occurrences gives `determinantBoxMoment`. -/
theorem determinantBoxMoment_eq_of_equiv {m : ℕ} (B : Fin m → Set ℂ) (k : Fin m → ℕ) {n : ℕ}
    (e' : Fin n ≃ (Σ i, Fin (k i))) :
    determinantBoxMoment B k =
      ∫⁻ z in Set.pi univ (fun j => B (e' j).1),
        ENNReal.ofReal (Matrix.of fun i j => Kinf (z i) (z j)).det.re := by
  have hn : n = Fintype.card (Σ i, Fin (k i)) := by simpa using Fintype.card_congr e'
  subst hn
  let e : Fin (Fintype.card (Σ i, Fin (k i))) ≃ (Σ i, Fin (k i)) := (Fintype.equivFin _).symm
  have h := lintegral_box_perm (fun j => B (e j).1) (e'.trans e.symm)
  have hc : ∀ j, e ((e'.trans e.symm) j) = e' j := fun j => by simp
  simp only [hc] at h
  rw [h]
  rfl

/-- Ordering invariance, indexed by an arbitrary finite type. -/
theorem determinantBoxMoment_eq_of_equiv_fintype {m : ℕ} (B : Fin m → Set ℂ) (k : Fin m → ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e' : ι ≃ (Σ i, Fin (k i))) :
    determinantBoxMoment B k =
      ∫⁻ z in Set.pi univ (fun j : ι => B (e' j).1),
        ENNReal.ofReal (Matrix.of fun i j : ι => Kinf (z i) (z j)).det.re := by
  have hn : Fintype.card ι = Fintype.card (Σ i, Fin (k i)) := Fintype.card_congr e'
  let φ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [determinantBoxMoment_eq_of_equiv B k (φ.trans e')]
  exact lintegral_box_equiv (fun j : ι => B (e' j).1) φ

/-- The one-window case: `k` points all in the same window `B`. -/
theorem determinantBoxMoment_single (B : Set ℂ) (k : ℕ) :
    determinantBoxMoment (fun _ : Fin 1 => B) (fun _ => k) =
      ∫⁻ z in Set.pi univ (fun _ : Fin k => B),
        ENNReal.ofReal (Matrix.of fun i j : Fin k => Kinf (z i) (z j)).det.re := by
  let e' : Fin k ≃ (Σ _ : Fin 1, Fin k) := (Equiv.uniqueSigma (fun _ : Fin 1 => Fin k)).symm
  exact determinantBoxMoment_eq_of_equiv (fun _ : Fin 1 => B) (fun _ => k) e'

end Ginibre.Limit.BoxOrder
