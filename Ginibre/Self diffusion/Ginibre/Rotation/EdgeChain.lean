import Ginibre.Rotation.Speed















open MeasureTheory intervalIntegral

namespace Ginibre.Rotation

noncomputable section

/-- Cauchy-Schwarz for the interval integral: `(∫ f)² ≤ α ∫ f²` on `[0, α]`, `f` continuous. -/
theorem sq_integral_le (f : ℝ → ℝ) (hf : Continuous f) (α : ℝ) (hα : 0 < α) :
    (∫ s in (0 : ℝ)..α, f s) ^ 2 ≤ α * ∫ s in (0 : ℝ)..α, f s ^ 2 := by
  set m : ℝ := (∫ s in (0 : ℝ)..α, f s) / α with hm
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..α, (f s - m) ^ 2 :=
    intervalIntegral.integral_nonneg hα.le (fun s _ => sq_nonneg _)
  have h2 : ∫ s in (0 : ℝ)..α, (f s - m) ^ 2 =
      (∫ s in (0 : ℝ)..α, f s ^ 2) - 2 * m * (∫ s in (0 : ℝ)..α, f s) + m ^ 2 * α := by
    have e : ∀ s, (f s - m) ^ 2 = f s ^ 2 - 2 * m * f s + m ^ 2 := fun s => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    · simp; ring
    · exact (hf.pow 2).intervalIntegrable _ _
    · exact (continuous_const.mul hf).intervalIntegrable _ _
    · exact ((hf.pow 2).sub (continuous_const.mul hf)).intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
  rw [h2] at h1
  have hI : (∫ s in (0 : ℝ)..α, f s) = m * α := by rw [hm]; field_simp
  rw [hI] at h1 ⊢
  nlinarith


/-- Squared total speed of the three marks along `y(s) = O_s p`: `Σ_j ‖ẏ_j(s)‖²`. -/
def speedSq (p : Fin 3 → ℂ) (s : ℝ) : ℝ := ∑ j : Fin 3, ‖Sop (rot s p) j‖ ^ 2

/-- Squared gradient `Σ_j ‖∂_{y_j} Φ‖²` of a function of the three moving positions (each `y_j ∈ ℂ`
carries its real-linear derivative `ℂ →L[ℝ] ℝ`). -/
def gradSq (Φ : (Fin 3 → ℂ) → ℝ) (y : Fin 3 → ℂ) : ℝ :=
  ∑ j : Fin 3, ‖(fderiv ℝ Φ y).comp (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j)‖ ^ 2

theorem speedSq_nonneg (p : Fin 3 → ℂ) (s : ℝ) : 0 ≤ speedSq p s := by
  unfold speedSq; positivity

theorem gradSq_nonneg (Φ : (Fin 3 → ℂ) → ℝ) (y : Fin 3 → ℂ) : 0 ≤ gradSq Φ y := by
  unfold gradSq; positivity

/-- Total squared speed: `Σ_j ‖ẏ_j‖² ≤ 12 L²` when all `‖p_j - a‖ ≤ 2L`. (Sharper than three
times the per-mark bound `(2√3 L)² = 12 L²`.) -/
theorem speedSq_le (L : ℝ) (a : ℂ) (p : Fin 3 → ℂ) (hp : ∀ j, ‖p j - a‖ ≤ 2 * L) (s : ℝ) :
    speedSq p s ≤ 12 * L ^ 2 := by
  have hS : ∀ k, Sop (rot s p) k = Sop (fun m => rot s p m - a) k := fun k => by
    simp only [Sop_apply]; congr 1; ring
  unfold speedSq
  calc ∑ j : Fin 3, ‖Sop (rot s p) j‖ ^ 2 = ∑ j : Fin 3, ‖Sop (fun m => rot s p m - a) j‖ ^ 2 := by
        simp only [hS]
    _ ≤ ∑ k : Fin 3, ‖rot s p k - a‖ ^ 2 := sum_norm_sq_Sop_le _
    _ ≤ 12 * L ^ 2 := rot_sum_norm_sq_le_twelve L a p hp s

/-- The path `s ↦ O_s p` has derivative `S (O_s p)`. -/
theorem hasDerivAt_path (p : Fin 3 → ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => rot u p) (Sop (rot s p)) s :=
  hasDerivAt_pi.2 fun j => hasDerivAt_rot_Sop p j s

theorem continuous_path (p : Fin 3 → ℂ) : Continuous (fun u : ℝ => rot u p) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_path p s).continuousAt

theorem continuous_Sop_path (p : Fin 3 → ℂ) : Continuous (fun u : ℝ => Sop (rot u p)) := by
  refine continuous_pi fun j => ?_
  simp only [Sop_apply]
  exact (((continuous_pi_iff.1 (continuous_path p)) (j + 1)).sub
    ((continuous_pi_iff.1 (continuous_path p)) (j + 2))).div_const _

theorem continuous_speedSq (p : Fin 3 → ℂ) : Continuous (speedSq p) := by
  unfold speedSq
  refine continuous_finsetSum _ fun j _ => ?_
  exact ((continuous_norm.comp ((continuous_pi_iff.1 (continuous_Sop_path p)) j))).pow 2

/-- Chain rule along the orbit. -/
theorem hasDerivAt_comp_path (Φ : (Fin 3 → ℂ) → ℝ) (hΦ : Differentiable ℝ Φ) (p : Fin 3 → ℂ)
    (s : ℝ) :
    HasDerivAt (fun u : ℝ => Φ (rot u p)) (fderiv ℝ Φ (rot s p) (Sop (rot s p))) s :=
  (hΦ (rot s p)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_path p s)

/-- Pointwise Cauchy-Schwarz: `(DΦ(y) v)² ≤ (Σ_j ‖∂_j Φ‖²)(Σ_j ‖v_j‖²)`. -/
theorem fderiv_sq_le (Φ : (Fin 3 → ℂ) → ℝ) (y v : Fin 3 → ℂ) :
    (fderiv ℝ Φ y v) ^ 2 ≤ gradSq Φ y * ∑ j : Fin 3, ‖v j‖ ^ 2 := by
  set D := fderiv ℝ Φ y
  have hv : D v = ∑ j : Fin 3, (D.comp (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j)) (v j) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    simp
  have hbound : ∀ j, |(D.comp (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j)) (v j)| ≤
      ‖D.comp (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j)‖ * ‖v j‖ := fun j => by
    have := ContinuousLinearMap.le_opNorm (D.comp (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j)) (v j)
    simpa [Real.norm_eq_abs] using this
  have h1 : |D v| ≤ ∑ j : Fin 3, ‖D.comp (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j)‖ * ‖v j‖ := by
    rw [hv]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hbound j)
  calc (D v) ^ 2 = |D v| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ j : Fin 3, ‖D.comp (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j)‖ * ‖v j‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ (∑ j : Fin 3, ‖D.comp (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j)‖ ^ 2) *
          ∑ j : Fin 3, ‖v j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = gradSq Φ y * ∑ j : Fin 3, ‖v j‖ ^ 2 := rfl


/-- **Chain-rule bound, abstract form**: for `Φ` of class `C¹` on the three moving positions,
`|Φ(O_α p) - Φ(p)|² ≤ α ∫_0^α ‖∇Φ(y(s))‖² ‖ẏ(s)‖² ds`. -/
theorem chain_rule_bound (Φ : (Fin 3 → ℂ) → ℝ) (hΦ : ContDiff ℝ 1 Φ) (p : Fin 3 → ℂ) :
    (Φ (rot alpha p) - Φ p) ^ 2 ≤
      alpha * ∫ s in (0 : ℝ)..alpha, gradSq Φ (rot s p) * speedSq p s := by
  have hα : 0 < alpha := by unfold alpha; positivity
  have hdiff : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have hcf : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv (by norm_num)
  set f : ℝ → ℝ := fun s => fderiv ℝ Φ (rot s p) (Sop (rot s p)) with hf
  have hfc : Continuous f :=
    ((hcf.comp (continuous_path p)).clm_apply (continuous_Sop_path p))
  have hFTC : ∫ s in (0 : ℝ)..alpha, f s = Φ (rot alpha p) - Φ p := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => Φ (rot u p))
      (fun s _ => hasDerivAt_comp_path Φ hdiff p s) (hfc.intervalIntegrable _ _), rot_zero]
  have hG : Continuous fun s : ℝ => gradSq Φ (rot s p) := by
    unfold gradSq
    refine continuous_finsetSum _ fun j _ => ?_
    have h1 : Continuous fun s : ℝ => (fderiv ℝ Φ (rot s p)).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j) :=
      (hcf.comp (continuous_path p)).clm_comp continuous_const
    exact (continuous_norm.comp h1).pow 2
  have hGV : Continuous fun s : ℝ => gradSq Φ (rot s p) * speedSq p s := hG.mul (continuous_speedSq p)
  calc (Φ (rot alpha p) - Φ p) ^ 2 = (∫ s in (0 : ℝ)..alpha, f s) ^ 2 := by rw [hFTC]
    _ ≤ alpha * ∫ s in (0 : ℝ)..alpha, f s ^ 2 := sq_integral_le f hfc alpha hα
    _ ≤ alpha * ∫ s in (0 : ℝ)..alpha, gradSq Φ (rot s p) * speedSq p s := by
        apply mul_le_mul_of_nonneg_left _ hα.le
        apply intervalIntegral.integral_mono_on hα.le ((hfc.pow 2).intervalIntegrable _ _)
          (hGV.intervalIntegrable _ _)
        intro s _
        exact fderiv_sq_le Φ (rot s p) (Sop (rot s p))

/-- **Chain-rule bound with the speed cap**: if `‖p_j - a‖ ≤ 2L` for all `j`,
`|Φ(O_α p) - Φ(p)|² ≤ 12 α L² ∫_0^α ‖∇Φ(O_s p)‖² ds` (`‖∇Φ‖² = Σ_j ‖∂_{y_j}Φ‖²`). -/
theorem chain_rule_bound_twelve (Φ : (Fin 3 → ℂ) → ℝ) (hΦ : ContDiff ℝ 1 Φ) (L : ℝ) (a : ℂ)
    (p : Fin 3 → ℂ) (hp : ∀ j, ‖p j - a‖ ≤ 2 * L) :
    (Φ (rot alpha p) - Φ p) ^ 2 ≤
      12 * alpha * L ^ 2 * ∫ s in (0 : ℝ)..alpha, gradSq Φ (rot s p) := by
  have hα : 0 < alpha := by unfold alpha; positivity
  have hcf : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv (by norm_num)
  have hG : Continuous fun s : ℝ => gradSq Φ (rot s p) := by
    unfold gradSq
    refine continuous_finsetSum _ fun j _ => ?_
    have h1 : Continuous fun s : ℝ => (fderiv ℝ Φ (rot s p)).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) j) :=
      (hcf.comp (continuous_path p)).clm_comp continuous_const
    exact (continuous_norm.comp h1).pow 2
  have hGV : Continuous fun s : ℝ => gradSq Φ (rot s p) * speedSq p s := hG.mul (continuous_speedSq p)
  refine (chain_rule_bound Φ hΦ p).trans ?_
  have h2 : ∫ s in (0 : ℝ)..alpha, gradSq Φ (rot s p) * speedSq p s ≤
      ∫ s in (0 : ℝ)..alpha, 12 * L ^ 2 * gradSq Φ (rot s p) := by
    apply intervalIntegral.integral_mono_on hα.le (hGV.intervalIntegrable _ _)
      ((continuous_const.mul hG).intervalIntegrable _ _)
    intro s _
    have h1 := speedSq_le L a p hp s
    have h2 := gradSq_nonneg Φ (rot s p)
    show gradSq Φ (rot s p) * speedSq p s ≤ 12 * L ^ 2 * gradSq Φ (rot s p)
    nlinarith
  rw [intervalIntegral.integral_const_mul] at h2
  calc alpha * ∫ s in (0 : ℝ)..alpha, gradSq Φ (rot s p) * speedSq p s
      ≤ alpha * (12 * L ^ 2 * ∫ s in (0 : ℝ)..alpha, gradSq Φ (rot s p)) :=
        mul_le_mul_of_nonneg_left h2 hα.le
    _ = 12 * alpha * L ^ 2 * ∫ s in (0 : ℝ)..alpha, gradSq Φ (rot s p) := by ring

section Laboratory

variable {Z : Type*}

/-- The function of the three moving positions `y = (tag, other₁, other₂)` obtained from
`F : ℂ × (Fin 2 → ℂ) × Z → ℝ` by fixing the data `z`. -/
def liftF (F : ℂ × (Fin 2 → ℂ) × Z → ℝ) (z : Z) (y : Fin 3 → ℂ) : ℝ := F (y 0, ![y 1, y 2], z)

/-- `F` is `C¹` in the tag position and the two other moving positions (data `z` fixed). -/
def C1Moving (F : ℂ × (Fin 2 → ℂ) × Z → ℝ) (z : Z) : Prop :=
  ContDiff ℝ 1 (fun x : ℂ × (Fin 2 → ℂ) => F (x.1, x.2, z))

theorem contDiff_liftF (F : ℂ × (Fin 2 → ℂ) × Z → ℝ) (z : Z) (h : C1Moving F z) :
    ContDiff ℝ 1 (liftF F z) := by
  have hm : ContDiff ℝ 1 (fun y : Fin 3 → ℂ => ((y 0, ![y 1, y 2]) : ℂ × (Fin 2 → ℂ))) := by
    refine ContDiff.prodMk (contDiff_apply ℝ ℂ 0) (contDiff_pi.2 fun k => ?_)
    fin_cases k
    · exact contDiff_apply ℝ ℂ 1
    · exact contDiff_apply ℝ ℂ 2
  exact h.comp hm

/-- Gradient energy `G_F(y) = Σ_j ‖∂_{y_j} F‖²` at the moving configuration `y`. -/
def gradEnergy (F : ℂ × (Fin 2 → ℂ) × Z → ℝ) (z : Z) (y : Fin 3 → ℂ) : ℝ := gradSq (liftF F z) y

/-- Endpoint identity (L3, `rot_alpha`): at `s = α` the marks are cyclically permuted, so the tag
sits at `p_2` (1-indexed; index `1` here): `F(y(α)) = F(p_1, (p_2, p_0), z)` and
`F(y(0)) = F(p_0, (p_1, p_2), z)`. -/
theorem endpoint_identity (F : ℂ × (Fin 2 → ℂ) × Z → ℝ) (z : Z) (p : Fin 3 → ℂ) :
    liftF F z (rot alpha p) = F (p 1, ![p 2, p 0], z) ∧ liftF F z (rot 0 p) = F (p 0, ![p 1, p 2], z) := by
  refine ⟨?_, ?_⟩
  · rw [rot_alpha]
    simp [liftF, cyc]
  · rw [rot_zero]; rfl





theorem edge_chain (F : ℂ × (Fin 2 → ℂ) × Z → ℝ) (z : Z) (hF : C1Moving F z) (L : ℝ) (a : ℂ)
    (p : Fin 3 → ℂ) (hp : ∀ j, ‖p j - a‖ ≤ 2 * L) :
    (F (p 1, ![p 2, p 0], z) - F (p 0, ![p 1, p 2], z)) ^ 2 ≤
      12 * alpha * L ^ 2 * ∫ s in (0 : ℝ)..alpha, gradEnergy F z (rot s p) := by
  have h := chain_rule_bound_twelve (liftF F z) (contDiff_liftF F z hF) L a p hp
  obtain ⟨e1, e2⟩ := endpoint_identity F z p
  rw [e1] at h
  have e3 : liftF F z p = F (p 0, ![p 1, p 2], z) := rfl
  rw [e3] at h
  exact h

end Laboratory

end

end Ginibre.Rotation
