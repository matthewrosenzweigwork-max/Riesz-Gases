import Ginibre.Witness.Window

























open MeasureTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace GinibreCenter

open GinibreWitness GinibreWindow

/-! ## 1. Lipschitz bound for `φ` and the centering estimate -/

/-- Scalar Lipschitz estimate for `r ↦ r²/(1+r²)` on `r ≥ 0`, constant `1`. -/
lemma sq_div_one_add_sq_lipschitz {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ 2 / (1 + a ^ 2) - b ^ 2 / (1 + b ^ 2)| ≤ |a - b| := by
  have h1 : 0 < 1 + a ^ 2 := by positivity
  have h2 : 0 < 1 + b ^ 2 := by positivity
  have e : a ^ 2 / (1 + a ^ 2) - b ^ 2 / (1 + b ^ 2)
      = (a - b) * (a + b) / ((1 + a ^ 2) * (1 + b ^ 2)) := by
    field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_nonneg (add_nonneg ha hb),
    abs_of_pos (mul_pos h1 h2), div_le_iff₀ (mul_pos h1 h2)]
  have hab : a + b ≤ (1 + a ^ 2) * (1 + b ^ 2) := by
    nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), mul_nonneg (sq_nonneg a) (sq_nonneg b),
      sq_nonneg a, sq_nonneg b]
  calc |a - b| * (a + b) ≤ |a - b| * ((1 + a ^ 2) * (1 + b ^ 2)) :=
        mul_le_mul_of_nonneg_left hab (abs_nonneg _)
    _ = _ := rfl

variable {E : Type*} [NormedAddCommGroup E]

/-- **`φ` is `1`-Lipschitz:** `|φ x − φ y| ≤ ‖x − y‖`. -/
theorem phi_lipschitz (x y : E) : |phi x - phi y| ≤ ‖x - y‖ := by
  unfold phi
  calc _ ≤ |‖x‖ - ‖y‖| := sq_div_one_add_sq_lipschitz (norm_nonneg x) (norm_nonneg y)
    _ ≤ ‖x - y‖ := abs_norm_sub_norm_le x y

variable [NormedSpace ℝ E]

/-- **Centering estimate.** For `T > 0` and `‖x₀‖ ≤ R`,
`|φ((x − x₀)/√T) − φ(x/√T)| ≤ R/√T`. -/
theorem phi_center_le {T R : ℝ} (hT : 0 < T) (x x₀ : E) (hx₀ : ‖x₀‖ ≤ R) :
    |phi ((Real.sqrt T)⁻¹ • (x - x₀)) - phi ((Real.sqrt T)⁻¹ • x)| ≤ R / Real.sqrt T := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  calc _ ≤ ‖(Real.sqrt T)⁻¹ • (x - x₀) - (Real.sqrt T)⁻¹ • x‖ := phi_lipschitz _ _
    _ = (Real.sqrt T)⁻¹ * ‖x₀‖ := by
        rw [← smul_sub, sub_sub_cancel_left, norm_smul, norm_neg, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hs)]
    _ ≤ (Real.sqrt T)⁻¹ * R := mul_le_mul_of_nonneg_left hx₀ (inv_nonneg.mpr hs.le)
    _ = R / Real.sqrt T := by rw [inv_mul_eq_div]


/-! ## 2. Paths, rescaling and the published collapse statement -/

/-- Diffusive rescaling of a path: `(rescale ε γ)(t) = ε · γ(t/ε²)` (time clipped at `0`). -/
noncomputable def rescale (ε : ℝ) (γ : C(ℝ≥0, E)) : C(ℝ≥0, E) where
  toFun t := ε • γ (Real.toNNReal ((t : ℝ) / ε ^ 2))
  continuous_toFun := by
    refine continuous_const.smul (γ.continuous.comp ?_)
    exact continuous_real_toNNReal.comp (NNReal.continuous_coe.div_const _)

/-- The time-one test `γ ↦ φ(γ 1)` as a bounded continuous function on path space. -/
noncomputable def phiTimeOne : C(ℝ≥0, E) →ᵇ ℝ :=
  (phiBCF (E := E)).compContinuous ⟨fun γ => γ 1, continuous_eval_const 1⟩

omit [NormedSpace ℝ E] in
lemma phiTimeOne_apply (γ : C(ℝ≥0, E)) : phiTimeOne γ = phi (γ 1) := rfl

omit [NormedSpace ℝ E] in
lemma phiTimeOne_zero : phiTimeOne (0 : C(ℝ≥0, E)) = 0 := by
  rw [phiTimeOne_apply]; simp

/-- At `ε = (√T)⁻¹`, the time-one test of the rescaled path is `φ(X_T/√T)`. -/
lemma phiTimeOne_rescale {T : ℝ} (hT : 0 < T) (γ : C(ℝ≥0, E)) :
    phiTimeOne (rescale (Real.sqrt T)⁻¹ γ) = phi ((Real.sqrt T)⁻¹ • γ (Real.toNNReal T)) := by
  rw [phiTimeOne_apply]
  congr 1
  show (Real.sqrt T)⁻¹ • γ (Real.toNNReal (((1 : ℝ≥0) : ℝ) / ((Real.sqrt T)⁻¹) ^ 2)) = _
  congr 3
  rw [NNReal.coe_one, inv_pow, Real.sq_sqrt hT.le, one_div, inv_inv]

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]







def PublishedCollapse (P : Measure Ω) (K : Ω → Measure W) (X : ℕ → W → C(ℝ≥0, E)) : Prop :=
  ∀ (i : ℕ) (F : C(ℝ≥0, E) →ᵇ ℝ) (κ : ℝ), 0 < κ →
    Tendsto (fun ε : ℝ => P {ξ | κ < |∫ w, F (rescale ε (X i w)) ∂(K ξ) - F 0|})
      (𝓝[>] 0) (𝓝 0)

/-- The uncentred conditional time-`T` test of label `i`. -/
noncomputable def uncTest (K : Ω → Measure W) (X : ℕ → W → C(ℝ≥0, E)) (i : ℕ) (T : ℝ)
    (ξ : Ω) : ℝ :=
  ∫ w, phi ((Real.sqrt T)⁻¹ • X i w (Real.toNNReal T)) ∂(K ξ)

/-- The centred conditional time-`T` test of label `i` (displacement from the initial position). -/
noncomputable def cenTest (K : Ω → Measure W) (X : ℕ → W → C(ℝ≥0, E)) (i : ℕ) (T : ℝ)
    (ξ : Ω) : ℝ :=
  ∫ w, phi ((Real.sqrt T)⁻¹ • (X i w (Real.toNNReal T) - X i w 0)) ∂(K ξ)

lemma tendsto_inv_sqrt_nhdsGT : Tendsto (fun T : ℝ => (Real.sqrt T)⁻¹) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact inv_pos.mpr (Real.sqrt_pos.mpr hT)

/-- Published collapse, tested with `φ(γ 1)` at `ε = T^{-1/2}`, gives convergence in
`P`-probability of the uncentred conditional tests. -/
theorem uncTest_tendsto_prob {P : Measure Ω} {K : Ω → Measure W} {X : ℕ → W → C(ℝ≥0, E)}
    (hcol : PublishedCollapse P K X) (i : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun T => P {ξ | κ < |uncTest K X i T ξ|}) atTop (𝓝 0) := by
  have h := (hcol i phiTimeOne κ hκ).comp tendsto_inv_sqrt_nhdsGT
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp only [Function.comp_apply, phiTimeOne_zero, sub_zero, uncTest]
  congr 2
  ext ξ
  simp only [phiTimeOne_rescale hT]


/-! ## 3. From the published statement to the per-label hypothesis, and node F4 -/

section Transfer

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [NormedSpace ℝ E] [SecondCountableTopology E] in
lemma integrable_phi_comp {μ : Measure W} [IsFiniteMeasure μ] {f : W → E} (hf : Measurable f) :
    Integrable (fun w => phi (f w)) μ :=
  Integrable.of_bound (C := 1) (continuous_phi.measurable.comp hf).aestronglyMeasurable
    (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (phi_nonneg _)]; exact phi_le_one _)

omit [NormedSpace ℝ E] [SecondCountableTopology E] in
lemma integral_phi_comp_mem {μ : Measure W} [IsProbabilityMeasure μ] {f : W → E}
    (hf : Measurable f) : |∫ w, phi (f w) ∂μ| ≤ 1 := by
  rw [abs_of_nonneg (integral_nonneg fun w => phi_nonneg _)]
  calc ∫ w, phi (f w) ∂μ ≤ ∫ _w, (1 : ℝ) ∂μ :=
        integral_mono (integrable_phi_comp hf) (integrable_const 1) fun w => phi_le_one _
    _ = 1 := by simp

omit [MeasurableSpace Ω] in
/-- On the window, the centred and uncentred conditional tests differ by at most `R/√T`. -/
lemma cenTest_sub_uncTest_le {K : Ω → Measure W} [∀ ξ, IsProbabilityMeasure (K ξ)]
    {X : ℕ → W → C(ℝ≥0, E)} (hXm : ∀ i (t : ℝ≥0), Measurable fun w => X i w t)
    {i : ℕ} {T R : ℝ} (hT : 0 < T) {ξ : Ω} (hstart : ∀ᵐ w ∂(K ξ), ‖X i w 0‖ ≤ R) :
    |cenTest K X i T ξ - uncTest K X i T ξ| ≤ R / Real.sqrt T := by
  unfold cenTest uncTest
  have hm1 : Measurable fun w => (Real.sqrt T)⁻¹ • (X i w (Real.toNNReal T) - X i w 0) :=
    ((hXm i _).sub (hXm i 0)).const_smul _
  have hm2 : Measurable fun w => (Real.sqrt T)⁻¹ • X i w (Real.toNNReal T) :=
    (hXm i _).const_smul _
  rw [← integral_sub (integrable_phi_comp hm1) (integrable_phi_comp hm2)]
  have h := norm_integral_le_of_norm_le_const (μ := K ξ) (C := R / Real.sqrt T)
    (f := fun w => phi ((Real.sqrt T)⁻¹ • (X i w (Real.toNNReal T) - X i w 0))
      - phi ((Real.sqrt T)⁻¹ • X i w (Real.toNNReal T)))
    (hstart.mono fun w hw => by
      rw [Real.norm_eq_abs]; exact phi_center_le hT _ _ hw)
  simpa using h

/-- **Published collapse ⇒ the per-label hypothesis of `tendsto_window_sum`** (centred tests).
Side conditions: probability measures; 0/1 measurable windows; measurable label evaluations;
measurable conditional tests; on the window the initial position of label `i` is in the
closed `R`-ball (`R` = radius of the window disk `B` about the origin). -/
theorem tendsto_window_cenTest_of_publishedCollapse {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Ω → Measure W} [∀ ξ, IsProbabilityMeasure (K ξ)] {X : ℕ → W → C(ℝ≥0, E)}
    (hcol : PublishedCollapse P K X) {w : ℕ → Ω → ℝ}
    (hw01 : ∀ i ξ, w i ξ = 0 ∨ w i ξ = 1) (hwm : ∀ i, Measurable (w i))
    (hXm : ∀ i (t : ℝ≥0), Measurable fun ω => X i ω t)
    (huncm : ∀ i T, Measurable (uncTest K X i T)) (hcenm : ∀ i T, Measurable (cenTest K X i T))
    {R : ℝ} (hstart : ∀ i ξ, w i ξ = 1 → ∀ᵐ ω ∂(K ξ), ‖X i ω 0‖ ≤ R) (i : ℕ) :
    Tendsto (fun T => ∫ ξ, w i ξ * cenTest K X i T ξ ∂P) atTop (𝓝 0) := by
  -- bounds on the conditional tests
  have hub : ∀ T ξ, |uncTest K X i T ξ| ≤ 1 := fun T ξ =>
    integral_phi_comp_mem ((hXm i _).const_smul _)
  have hcb : ∀ T ξ, |cenTest K X i T ξ| ≤ 1 := fun T ξ =>
    integral_phi_comp_mem (((hXm i _).sub (hXm i 0)).const_smul _)
  have hw0 : ∀ ξ, 0 ≤ w i ξ ∧ w i ξ ≤ 1 := fun ξ => by
    rcases hw01 i ξ with h | h <;> simp [h]
  -- uncentred: convergence in probability, then in expectation
  have hunc : Tendsto (fun T => ∫ ξ, w i ξ * uncTest K X i T ξ ∂P) atTop (𝓝 0) := by
    refine tendsto_integral_mul_of_tendsto_prob (hw01 i) (hwm i) (huncm i) hub fun κ hκ => ?_
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (uncTest_tendsto_prob hcol i hκ)
    simpa [Function.comp_def, measureReal_def] using h
  -- the centring error
  have hint : ∀ T, Integrable (fun ξ => w i ξ * uncTest K X i T ξ) P := fun T =>
    Integrable.of_bound (C := 1) ((hwm i).mul (huncm i T)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 ξ).1]
        nlinarith [hw0 ξ, hub T ξ, abs_nonneg (uncTest K X i T ξ)])
  have hint' : ∀ T, Integrable (fun ξ => w i ξ * cenTest K X i T ξ) P := fun T =>
    Integrable.of_bound (C := 1) ((hwm i).mul (hcenm i T)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 ξ).1]
        nlinarith [hw0 ξ, hcb T ξ, abs_nonneg (cenTest K X i T ξ)])
  have herr : Tendsto (fun T => ∫ ξ, w i ξ * cenTest K X i T ξ ∂P
      - ∫ ξ, w i ξ * uncTest K X i T ξ ∂P) atTop (𝓝 0) := by
    have hRs : Tendsto (fun T : ℝ => |R| / Real.sqrt T) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul |R|
      simpa [div_eq_mul_inv] using this
    refine squeeze_zero_norm' ?_ hRs
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [← integral_sub (hint' T) (hint T)]
    have hpt : ∀ ξ, ‖w i ξ * cenTest K X i T ξ - w i ξ * uncTest K X i T ξ‖
        ≤ |R| / Real.sqrt T := fun ξ => by
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hw0 ξ).1]
      rcases hw01 i ξ with h | h
      · rw [h, zero_mul]; positivity
      · rw [h, one_mul]
        exact (cenTest_sub_uncTest_le hXm hT (hstart i ξ h)).trans
          (div_le_div_of_nonneg_right (le_abs_self R) (Real.sqrt_nonneg T))
    have := norm_integral_le_of_norm_le_const (μ := P) (Eventually.of_forall hpt)
    simpa using this
  have := herr.add hunc
  simpa using this

/-- **Node F4 in dependency form.** Upstream inputs as explicit hypotheses:
the window identity `E_Q φ(D_T/√T) = c⁻¹ · E_P[∑_i w_i · (centred conditional test)_i]`
(an upstream node statement: marked-path/window correspondence), the integrable window count,
and the published fixed-label collapse. Conclusion: `E_Q φ(D_T/√T) → 0`. -/
theorem windowTransfer_of_publishedCollapse {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Ω → Measure W} [∀ ξ, IsProbabilityMeasure (K ξ)] {X : ℕ → W → C(ℝ≥0, E)}
    (hcol : PublishedCollapse P K X) {w : ℕ → Ω → ℝ} {NB : Ω → ℝ}
    (hw01 : ∀ i ξ, w i ξ = 0 ∨ w i ξ = 1) (hwm : ∀ i, Measurable (w i))
    (hsum : ∀ ξ n, ∑ i ∈ Finset.range n, w i ξ ≤ NB ξ) (hNB : Integrable NB P)
    (hXm : ∀ i (t : ℝ≥0), Measurable fun ω => X i ω t)
    (huncm : ∀ i T, Measurable (uncTest K X i T)) (hcenm : ∀ i T, Measurable (cenTest K X i T))
    {R : ℝ} (hstart : ∀ i ξ, w i ξ = 1 → ∀ᵐ ω ∂(K ξ), ‖X i ω 0‖ ≤ R)
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {D : ℝ → Ω' → E} {c : ℝ}
    (hwin : ∀ᶠ T in atTop, ∫ ω', phi ((Real.sqrt T)⁻¹ • D T ω') ∂Q
      = c⁻¹ * ∫ ξ, ∑' i, w i ξ * cenTest K X i T ξ ∂P) :
    Tendsto (fun T => ∫ ω', phi ((Real.sqrt T)⁻¹ • D T ω') ∂Q) atTop (𝓝 0) := by
  have hcb : ∀ i T ξ, |cenTest K X i T ξ| ≤ 1 := fun i T ξ =>
    integral_phi_comp_mem (((hXm i _).sub (hXm i 0)).const_smul _)
  have hS := tendsto_window_sum hw01 hwm hsum hNB hcenm hcb
    (tendsto_window_cenTest_of_publishedCollapse hcol hw01 hwm hXm huncm hcenm hstart)
  have h := hS.const_mul c⁻¹
  rw [mul_zero] at h
  exact h.congr' (hwin.mono fun T hT => hT.symm)

/-- **Contradiction in published form.** Published collapse, the window identity with centred
conditional tests, and the rooted moment hypotheses of `GinibreWitness` (for large `T`:
`2 d₀ ≤ E Z_T ≤ 2`, `E Z_T² ≤ 12`, `Z_T = ‖D_T‖²/T`, `d₀ > 0`) are incompatible. -/
theorem false_of_publishedCollapse {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Ω → Measure W} [∀ ξ, IsProbabilityMeasure (K ξ)] {X : ℕ → W → C(ℝ≥0, E)}
    (hcol : PublishedCollapse P K X) {w : ℕ → Ω → ℝ} {NB : Ω → ℝ}
    (hw01 : ∀ i ξ, w i ξ = 0 ∨ w i ξ = 1) (hwm : ∀ i, Measurable (w i))
    (hsum : ∀ ξ n, ∑ i ∈ Finset.range n, w i ξ ≤ NB ξ) (hNB : Integrable NB P)
    (hXm : ∀ i (t : ℝ≥0), Measurable fun ω => X i ω t)
    (huncm : ∀ i T, Measurable (uncTest K X i T)) (hcenm : ∀ i T, Measurable (cenTest K X i T))
    {R : ℝ} (hstart : ∀ i ξ, w i ξ = 1 → ∀ᵐ ω ∂(K ξ), ‖X i ω 0‖ ≤ R)
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {D : ℝ → Ω' → E} {d₀ c : ℝ} (hd₀ : 0 < d₀)
    (hmom : ∀ᶠ T in atTop, Measurable (D T)
      ∧ Integrable (fun ω' => ‖D T ω'‖ ^ 2 / T) Q
      ∧ Integrable (fun ω' => (‖D T ω'‖ ^ 2 / T) ^ 2) Q
      ∧ 2 * d₀ ≤ ∫ ω', ‖D T ω'‖ ^ 2 / T ∂Q
      ∧ ∫ ω', ‖D T ω'‖ ^ 2 / T ∂Q ≤ 2
      ∧ ∫ ω', (‖D T ω'‖ ^ 2 / T) ^ 2 ∂Q ≤ 12)
    (hwin : ∀ᶠ T in atTop, ∫ ω', phi ((Real.sqrt T)⁻¹ • D T ω') ∂Q
      = c⁻¹ * ∫ ξ, ∑' i, w i ξ * cenTest K X i T ξ ∂P) : False := by
  have hcb : ∀ i T ξ, |cenTest K X i T ξ| ≤ 1 := fun i T ξ =>
    integral_phi_comp_mem (((hXm i _).sub (hXm i 0)).const_smul _)
  exact false_of_window_identity_of_moments hw01 hwm hsum hNB hcenm hcb
    (tendsto_window_cenTest_of_publishedCollapse hcol hw01 hwm hXm huncm hcenm hstart)
    hd₀ hmom hwin

end Transfer

end GinibreCenter
