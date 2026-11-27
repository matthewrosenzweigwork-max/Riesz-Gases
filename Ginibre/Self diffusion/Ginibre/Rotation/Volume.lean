import Ginibre.Rotation.Basic









namespace Ginibre.Rotation

open MeasureTheory Matrix

noncomputable section

/-- `rot s` as an `ℝ`-linear map of `Fin 3 → ℂ`. -/
def rotLin (s : ℝ) : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ) :=
  (Matrix.toLin' ((rotMat s).map (fun x : ℝ => (x : ℂ)))).restrictScalars ℝ

lemma rotLin_apply (s : ℝ) (p : Fin 3 → ℂ) : rotLin s p = rot s p := by
  simp [rotLin, rot, Matrix.toLin'_apply']

/-- The real determinant of `rot s` is `1`. -/
theorem rotLin_det (s : ℝ) : LinearMap.det (rotLin s) = 1 := by
  have h1 : LinearMap.det (rotLin s) =
      Algebra.norm ℝ (LinearMap.det (Matrix.toLin' ((rotMat s).map (fun x : ℝ => (x : ℂ))))) :=
    LinearMap.det_restrictScalars
  rw [h1, LinearMap.det_toLin']
  have h2 : ((rotMat s).map (fun x : ℝ => (x : ℂ))).det = ((rotMat s).det : ℂ) := by
    have := RingHom.map_det Complex.ofRealHom (rotMat s)
    exact this.symm
  rw [h2, rotMat_det]
  simp

/-- **L5 (Jacobian 1).**  `p ↦ O_s p` preserves Lebesgue measure on `ℂ³ = Fin 3 → ℂ`. -/
theorem rot_measurePreserving (s : ℝ) :
    MeasurePreserving (rot s) (volume : Measure (Fin 3 → ℂ)) volume := by
  have hdet : LinearMap.det (rotLin s) ≠ 0 := by rw [rotLin_det]; exact one_ne_zero
  have hfun : (rotLin s : (Fin 3 → ℂ) → (Fin 3 → ℂ)) = rot s := funext (rotLin_apply s)
  have hmeas : Measurable (rot s) := by
    rw [← hfun]; exact (LinearMap.continuous_of_finiteDimensional (rotLin s)).measurable
  refine ⟨hmeas, ?_⟩
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin 3 → ℂ)) hdet
  rw [hfun] at this
  rw [this, rotLin_det]
  simp

/-- The same statement as an equation of measures. -/
theorem map_rot_volume (s : ℝ) :
    Measure.map (rot s) (volume : Measure (Fin 3 → ℂ)) = volume :=
  (rot_measurePreserving s).map_eq

end

end Ginibre.Rotation
