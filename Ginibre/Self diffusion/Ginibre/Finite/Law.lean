import Ginibre.Finite.Weight
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

namespace Ginibre.Finite

open MeasureTheory Finset

noncomputable section

/-! ### One-point polynomial-Gaussian integrability -/

/-- `(1 + t)^k ≤ (k+1)^k e^t` for `t ≥ 0`. -/
lemma one_add_pow_le (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (1 + t) ^ k ≤ ((k : ℝ) + 1) ^ k * Real.exp t := by
  have hc : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : 1 + t ≤ ((k : ℝ) + 1) * (1 + t / ((k : ℝ) + 1)) := by
    have : 1 ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    field_simp
    nlinarith
  have h2 : 1 + t / ((k : ℝ) + 1) ≤ Real.exp (t / ((k : ℝ) + 1)) := by
    linarith [Real.add_one_le_exp (t / ((k : ℝ) + 1))]
  have h3 : (1 + t) ^ k ≤ (((k : ℝ) + 1) * Real.exp (t / ((k : ℝ) + 1))) ^ k :=
    pow_le_pow_left₀ (by positivity) (h1.trans (mul_le_mul_of_nonneg_left h2 hc.le)) k
  calc (1 + t) ^ k ≤ (((k : ℝ) + 1) * Real.exp (t / ((k : ℝ) + 1))) ^ k := h3
    _ = ((k : ℝ) + 1) ^ k * Real.exp ((k : ℝ) * (t / ((k : ℝ) + 1))) := by
        rw [mul_pow, ← Real.exp_nat_mul]
    _ ≤ ((k : ℝ) + 1) ^ k * Real.exp t := by
        gcongr
        rw [mul_div_assoc', div_le_iff₀ hc]
        nlinarith

/-- Pointwise bound: `(1 + r²)^m e^{-r²} ≤ C (1 + r)^{-3}`. -/
lemma poly_gauss_le (m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (1 + r ^ 2) ^ m * Real.exp (-r ^ 2) ≤
      (2 ^ (m + 2) * ((m : ℝ) + 3) ^ (m + 2)) * (1 + r) ^ (-3 : ℝ) := by
  have hs : 1 ≤ 1 + r := by linarith
  have hs0 : 0 < 1 + r := by linarith
  have hrp : (1 + r) ^ (-3 : ℝ) = ((1 + r) ^ 3)⁻¹ := by
    rw [Real.rpow_neg hs0.le]; norm_cast
  rw [hrp]
  have hsq : 1 + r ^ 2 ≤ (1 + r) ^ 2 := by nlinarith
  have hs2 : (1 + r) ^ 2 ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
  have e1 : (1 + r ^ 2) ^ m ≤ (1 + r) ^ (2 * m) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hsq m
  have e2 : (1 + r) ^ (2 * m + 3) ≤ (1 + r) ^ (2 * (m + 2)) :=
    pow_le_pow_right₀ hs (by omega)
  have e3 : (1 + r) ^ (2 * (m + 2)) ≤ (2 * (1 + r ^ 2)) ^ (m + 2) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hs2 _
  have e4 := one_add_pow_le (m + 2) (r ^ 2) (by positivity)
  have hexp : Real.exp (-r ^ 2) * Real.exp (r ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hE : 0 < Real.exp (-r ^ 2) := Real.exp_pos _
  have hm : ((m + 2 : ℕ) : ℝ) + 1 = (m : ℝ) + 3 := by push_cast; ring
  rw [hm] at e4
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (1 + r ^ 2) ^ m * Real.exp (-r ^ 2) * (1 + r) ^ 3
      ≤ (1 + r) ^ (2 * m) * Real.exp (-r ^ 2) * (1 + r) ^ 3 := by gcongr
    _ = (1 + r) ^ (2 * m + 3) * Real.exp (-r ^ 2) := by ring
    _ ≤ (2 * (1 + r ^ 2)) ^ (m + 2) * Real.exp (-r ^ 2) := by
        gcongr; exact e2.trans e3
    _ = 2 ^ (m + 2) * (1 + r ^ 2) ^ (m + 2) * Real.exp (-r ^ 2) := by rw [mul_pow]
    _ ≤ 2 ^ (m + 2) * (((m : ℝ) + 3) ^ (m + 2) * Real.exp (r ^ 2)) * Real.exp (-r ^ 2) := by
        gcongr
    _ = 2 ^ (m + 2) * ((m : ℝ) + 3) ^ (m + 2) := by
        have := hexp
        calc _ = 2 ^ (m + 2) * ((m : ℝ) + 3) ^ (m + 2) * (Real.exp (-r ^ 2) * Real.exp (r ^ 2)) := by
              ring
          _ = _ := by rw [this, mul_one]

lemma integrable_poly_gauss (m : ℕ) :
    Integrable (fun z : ℂ => (1 + ‖z‖ ^ 2) ^ m * Real.exp (-‖z‖ ^ 2)) := by
  have hI : Integrable (fun z : ℂ => (1 + ‖z‖) ^ (-3 : ℝ)) volume := by
    apply integrable_one_add_norm
    simp [Complex.finrank_real_complex]; norm_num
  refine Integrable.mono' (hI.const_mul (2 ^ (m + 2) * ((m : ℝ) + 3) ^ (m + 2))) ?_ ?_
  · exact (by fun_prop : Continuous fun z : ℂ => (1 + ‖z‖ ^ 2) ^ m * Real.exp (-‖z‖ ^ 2)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact poly_gauss_le m ‖z‖ (norm_nonneg z)

lemma vdm2_nonneg {m : ℕ} (x : Fin m → ℂ) : 0 ≤ vdm2 x :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity

lemma wt_nonneg {m : ℕ} (x : Fin m → ℂ) : 0 ≤ wt x :=
  mul_nonneg (Real.exp_pos _).le (vdm2_nonneg x)

lemma continuous_vdm2 (m : ℕ) : Continuous (fun x : Fin m → ℂ => vdm2 x) := by
  unfold vdm2
  refine continuous_finsetProd _ fun j _ => continuous_finsetProd _ fun k _ => ?_
  fun_prop

lemma continuous_wt (m : ℕ) : Continuous (fun x : Fin m → ℂ => wt x) := by
  unfold wt
  have := continuous_vdm2 m
  fun_prop

/-- Pair bound: for `j ≠ k`, `|x_j - x_k|² ≤ 2 ∏_i (1 + |x_i|²)`. -/
lemma pair_le {m : ℕ} (x : Fin m → ℂ) {j k : Fin m} (h : j ≠ k) :
    ‖x j - x k‖ ^ 2 ≤ 2 * ∏ i, (1 + ‖x i‖ ^ 2) := by
  have h1 : ‖x j - x k‖ ^ 2 ≤ 2 * (‖x j‖ ^ 2 + ‖x k‖ ^ 2) := by
    have := norm_sub_le (x j) (x k)
    nlinarith [sq_nonneg (‖x j‖ - ‖x k‖), norm_nonneg (x j), norm_nonneg (x k),
      sq_nonneg (‖x j - x k‖), norm_nonneg (x j - x k)]
  have h2 : (1 + ‖x j‖ ^ 2) * (1 + ‖x k‖ ^ 2) ≤ ∏ i, (1 + ‖x i‖ ^ 2) := by
    have hp := Finset.prod_pair (f := fun i => 1 + ‖x i‖ ^ 2) h
    rw [← hp]
    exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun i _ => by positivity)
      fun i _ _ => by have : 0 ≤ ‖x i‖ ^ 2 := by positivity
                      linarith
  nlinarith [sq_nonneg ‖x j‖, sq_nonneg ‖x k‖, mul_nonneg (sq_nonneg ‖x j‖) (sq_nonneg ‖x k‖)]

lemma vdm2_le_pow {m : ℕ} (x : Fin m → ℂ) :
    vdm2 x ≤ (2 * ∏ i, (1 + ‖x i‖ ^ 2)) ^ (m * m) := by
  set P := 2 * ∏ i, (1 + ‖x i‖ ^ 2) with hP
  have hP1 : 1 ≤ P := by
    have : 1 ≤ ∏ i, (1 + ‖x i‖ ^ 2) :=
      Finset.one_le_prod₀ fun i _ => by have : 0 ≤ ‖x i‖ ^ 2 := by positivity
                                        linarith
    linarith
  unfold vdm2
  calc ∏ j : Fin m, ∏ k ∈ Ioi j, ‖x j - x k‖ ^ 2
      ≤ ∏ j : Fin m, ∏ k ∈ Ioi j, P :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
          fun j _ => Finset.prod_le_prod₀ (fun _ _ => by positivity)
            fun k hk => pair_le x (Finset.mem_Ioi.mp hk).ne
    _ = ∏ j : Fin m, P ^ (Ioi j).card := by simp
    _ ≤ ∏ j : Fin m, P ^ m := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ =>
        pow_le_pow_right₀ hP1 (by
          calc (Ioi j).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = m := by simp)
    _ = P ^ (m * m) := by simp [pow_mul]

lemma wt_le_prod {N : ℕ} (x : Fin N → ℂ) :
    wt x ≤ 2 ^ (N * N) *
      ∏ i, ((1 + ‖x i‖ ^ 2) ^ (N * N) * Real.exp (-‖x i‖ ^ 2)) := by
  have hv := vdm2_le_pow x
  have hE : Real.exp (-∑ j, ‖x j‖ ^ 2) = ∏ i, Real.exp (-‖x i‖ ^ 2) := by
    rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
  rw [Finset.prod_mul_distrib, Finset.prod_pow, ← hE]
  unfold wt
  rw [mul_pow] at hv
  calc Real.exp (-∑ j, ‖x j‖ ^ 2) * vdm2 x
      ≤ Real.exp (-∑ j, ‖x j‖ ^ 2) * (2 ^ (N * N) * (∏ i, (1 + ‖x i‖ ^ 2)) ^ (N * N)) := by
        gcongr
    _ = _ := by ring

/-- **Integrability.**  `wt` is integrable on `Fin N → ℂ` for `volume`. -/
theorem integrable_wt (N : ℕ) : Integrable (fun x : Fin N → ℂ => wt x) volume := by
  have hg : Integrable (fun x : Fin N → ℂ =>
      ∏ i, ((1 + ‖x i‖ ^ 2) ^ (N * N) * Real.exp (-‖x i‖ ^ 2))) volume :=
    Integrable.fintype_prod (f := fun (_ : Fin N) (z : ℂ) =>
      (1 + ‖z‖ ^ 2) ^ (N * N) * Real.exp (-‖z‖ ^ 2)) (fun _ => integrable_poly_gauss (N * N))
  refine Integrable.mono' (hg.const_mul (2 ^ (N * N))) (continuous_wt N).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (wt_nonneg x)]
  exact wt_le_prod x

/-- A configuration of pairwise distinct points: `x₀ j = j`. -/
def x0 (N : ℕ) : Fin N → ℂ := fun j => ((j : ℕ) : ℂ)

lemma wt_x0_pos (N : ℕ) : 0 < wt (x0 N) := by
  unfold wt vdm2
  refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun j _ => Finset.prod_pos fun k hk => ?_)
  have hjk : j ≠ k := (Finset.mem_Ioi.mp hk).ne
  have : x0 N j - x0 N k ≠ 0 := by
    intro h
    apply hjk
    have h' : ((j : ℕ) : ℂ) = ((k : ℕ) : ℂ) := sub_eq_zero.mp h
    exact Fin.ext (by exact_mod_cast h')
  positivity

/-- **Positivity of the partition function.**  `∫ wt > 0`. -/
theorem integral_wt_pos (N : ℕ) : 0 < ∫ x : Fin N → ℂ, wt x := by
  rw [integral_pos_iff_support_of_nonneg wt_nonneg (integrable_wt N)]
  have hopen : IsOpen {x : Fin N → ℂ | 0 < wt x} := isOpen_lt continuous_const (continuous_wt N)
  have hpos : 0 < volume {x : Fin N → ℂ | 0 < wt x} :=
    hopen.measure_pos volume ⟨x0 N, wt_x0_pos N⟩
  refine lt_of_lt_of_le hpos (measure_mono fun x hx => ?_)
  exact (ne_of_gt (show 0 < wt x from hx))

/-! ### The finite Ginibre law -/

/-- The partition function `Z̃_N = ∫ wt` (for the weight `exp(-Σ|x_j|²) ∏_{j<k}|x_j - x_k|²`
on `ℂ^N`, labelled coordinates). -/
def Zfin (N : ℕ) : ℝ := ∫ x : Fin N → ℂ, wt x

lemma Zfin_pos (N : ℕ) : 0 < Zfin N := integral_wt_pos N

/-- The unnormalised measure `wt · dx`. -/
def wtMeasure (N : ℕ) : Measure (Fin N → ℂ) :=
  volume.withDensity fun x => ENNReal.ofReal (wt x)

/-- The finite Ginibre law `μ_N = (∫ wt)⁻¹ · volume.withDensity (ofReal ∘ wt)`. -/
def finLaw (N : ℕ) : Measure (Fin N → ℂ) :=
  ENNReal.ofReal (Zfin N)⁻¹ • wtMeasure N

lemma wtMeasure_univ (N : ℕ) : wtMeasure N Set.univ = ENNReal.ofReal (Zfin N) := by
  unfold wtMeasure Zfin
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal (integrable_wt N) (Filter.Eventually.of_forall wt_nonneg)]

/-- **The finite Ginibre law is a probability measure.** -/
instance finLaw_isProbabilityMeasure (N : ℕ) : IsProbabilityMeasure (finLaw N) := by
  refine ⟨?_⟩
  unfold finLaw
  rw [Measure.smul_apply, wtMeasure_univ, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Zfin_pos N).le),
    inv_mul_cancel₀ (Zfin_pos N).ne', ENNReal.ofReal_one]

/-- `finLaw N` has density `wt / Z` with respect to `volume`. -/
lemma finLaw_apply (N : ℕ) {A : Set (Fin N → ℂ)} (hA : MeasurableSet A) :
    finLaw N A = ENNReal.ofReal (Zfin N)⁻¹ * ∫⁻ x in A, ENNReal.ofReal (wt x) := by
  unfold finLaw wtMeasure
  rw [Measure.smul_apply, withDensity_apply _ hA, smul_eq_mul]

/-! ### Invariances -/

/-- A measure-preserving map of `volume` leaving `wt` invariant leaves `finLaw` invariant. -/
theorem map_finLaw_eq (N : ℕ) (Φ : (Fin N → ℂ) → (Fin N → ℂ))
    (hΦ : MeasurePreserving Φ volume volume) (hw : ∀ x, wt (Φ x) = wt x) :
    Measure.map Φ (finLaw N) = finLaw N := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hΦ.measurable hs, finLaw_apply N (hΦ.measurable hs), finLaw_apply N hs]
  congr 1
  have hf : Measurable fun x : Fin N → ℂ => ENNReal.ofReal (wt x) :=
    (continuous_wt N).measurable.ennreal_ofReal
  have := hΦ.setLIntegral_comp_preimage hs hf
  simpa only [hw] using this

/-- Preimage form of the invariance. -/
theorem finLaw_preimage (N : ℕ) (Φ : (Fin N → ℂ) → (Fin N → ℂ))
    (hΦ : MeasurePreserving Φ volume volume) (hw : ∀ x, wt (Φ x) = wt x)
    {s : Set (Fin N → ℂ)} (hs : MeasurableSet s) : finLaw N (Φ ⁻¹' s) = finLaw N s := by
  rw [← Measure.map_apply hΦ.measurable hs, map_finLaw_eq N Φ hΦ hw]

/-- Coordinate permutations: `(σ·x)_j = x_{σ j}`. -/
def permAct {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℂ) : Fin N → ℂ := fun j => x (σ j)

lemma wt_permAct {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℂ) : wt (permAct σ x) = wt x := by
  unfold wt
  rw [vdm2_eq_vdmD, vdm2_eq_vdmD]
  congr 1
  · congr 2
    exact Equiv.sum_comp σ (fun j => ‖x j‖ ^ 2)
  · unfold vdmD permAct
    let F : Fin N → ℝ := fun j => ∏ k : Fin N, if j = k then (1 : ℝ) else ‖x j - x k‖
    have h1 : ∏ j, F (σ j) = ∏ j, F j := Equiv.prod_comp σ F
    rw [← h1]
    refine Finset.prod_congr rfl fun j _ => ?_
    let G : Fin N → ℝ := fun k => if σ j = k then (1 : ℝ) else ‖x (σ j) - x k‖
    have h2 : ∏ k, G (σ k) = ∏ k, G k := Equiv.prod_comp σ G
    show _ = ∏ k, G k
    rw [← h2]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [G, σ.injective.eq_iff]

theorem permAct_measurePreserving {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (permAct σ) (volume : Measure (Fin N → ℂ)) volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℂ) σ.symm
  have e : (permAct σ) = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℂ) σ.symm) := by
    funext x j
    rw [MeasurableEquiv.coe_piCongrLeft]
    have := Equiv.piCongrLeft_apply_apply (fun _ : Fin N => ℂ) σ.symm x (σ j)
    simpa [permAct] using this.symm
  rw [e]; exact h

/-- **Permutation invariance** of the finite Ginibre law. -/
theorem finLaw_perm (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    Measure.map (permAct σ) (finLaw N) = finLaw N :=
  map_finLaw_eq N _ (permAct_measurePreserving σ) (wt_permAct σ)

/-- Applying a real-linear isometry equivalence `T` of `ℂ` to every point. -/
def isoAct {N : ℕ} (T : ℂ ≃ₗᵢ[ℝ] ℂ) (x : Fin N → ℂ) : Fin N → ℂ := fun j => T (x j)

lemma wt_isoAct {N : ℕ} (T : ℂ ≃ₗᵢ[ℝ] ℂ) (x : Fin N → ℂ) : wt (isoAct T x) = wt x := by
  have h1 : ∑ j, ‖isoAct T x j‖ ^ 2 = ∑ j, ‖x j‖ ^ 2 := by simp [isoAct]
  have h2 : vdm2 (isoAct T x) = vdm2 x := by
    unfold vdm2
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k _ => ?_
    simp only [isoAct]
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  unfold wt
  rw [h2, h1]

theorem isoAct_measurePreserving {N : ℕ} (T : ℂ ≃ₗᵢ[ℝ] ℂ) :
    MeasurePreserving (isoAct (N := N) T) (volume : Measure (Fin N → ℂ)) volume :=
  volume_preserving_pi (fun _ => T.measurePreserving)

/-- **Isometry invariance.**  Any real-linear isometry of `ℂ` applied to all points. -/
theorem finLaw_iso (N : ℕ) (T : ℂ ≃ₗᵢ[ℝ] ℂ) :
    Measure.map (isoAct T) (finLaw N) = finLaw N :=
  map_finLaw_eq N _ (isoAct_measurePreserving T) (wt_isoAct T)

/-- **Rotation invariance**: `z ↦ e^{iθ} z` applied to all points. -/
theorem finLaw_rotation (N : ℕ) (θ : ℝ) :
    Measure.map (fun x : Fin N → ℂ => fun j => Complex.exp (θ * Complex.I) * x j) (finLaw N) =
      finLaw N := by
  have h := finLaw_iso N (rotation (Circle.exp θ))
  convert h using 2
  funext x j
  simp [isoAct, rotation_apply, Circle.coe_exp]

/-- **Reflection invariance**: complex conjugation applied to all points. -/
theorem finLaw_conj (N : ℕ) :
    Measure.map (fun x : Fin N → ℂ => fun j => (starRingEnd ℂ) (x j)) (finLaw N) = finLaw N := by
  have h := finLaw_iso N Complex.conjLIE
  convert h using 2
  rfl
end
end Ginibre.Finite
