import Ginibre.Static.Guard











namespace Ginibre.Static

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

/-- A bounded smooth clip family: `χ_k` are `C¹`, bounded, `|χ_k t| ≤ |t|`, `0 ≤ χ_k' ≤ 1`,
`χ_k → id` and `χ_k' → 1` pointwise. -/
structure ClipFamily where
  χ : ℕ → ℝ → ℝ
  χ' : ℕ → ℝ → ℝ
  hasDerivAt : ∀ k s, HasDerivAt (χ k) (χ' k s) s
  continuous_deriv : ∀ k, Continuous (χ' k)
  abs_le : ∀ k s, |χ k s| ≤ |s|
  bounded : ∀ k, ∃ M : ℝ, ∀ s, |χ k s| ≤ M
  deriv_nonneg : ∀ k s, 0 ≤ χ' k s
  deriv_le_one : ∀ k s, χ' k s ≤ 1
  tendsto_val : ∀ s, Tendsto (fun k => χ k s) atTop (𝓝 s)
  tendsto_deriv : ∀ s, Tendsto (fun k => χ' k s) atTop (𝓝 1)

namespace ClipFamily

variable (cf : ClipFamily)

lemma continuous (k : ℕ) : Continuous (cf.χ k) :=
  continuous_iff_continuousAt.2 fun s => (cf.hasDerivAt k s).continuousAt

end ClipFamily

/-! ## The tanh family -/

section Tanh

open Real

lemma hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have e : Real.tanh = fun y => Real.sinh y / Real.cosh y := by
    funext y; exact Real.tanh_eq_sinh_div_cosh y
  rw [e]
  convert h using 1
  beta_reduce
  have := Real.cosh_sq x
  field_simp

lemma continuous_tanh' : Continuous Real.tanh :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_tanh' x).continuousAt

lemma abs_tanh_le_abs (x : ℝ) : |Real.tanh x| ≤ |x| := by
  have hd : ∀ y ∈ (Set.univ : Set ℝ), HasDerivAt Real.tanh (1 - Real.tanh y ^ 2) y :=
    fun y _ => hasDerivAt_tanh' y
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.tanh) (f' := fun y => 1 - Real.tanh y ^ 2) (s := Set.univ) (C := 1)
    (fun y hy => (hd y hy).hasDerivWithinAt)
    (fun y _ => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [Real.abs_tanh_lt_one y, sq_abs (Real.tanh y), abs_nonneg (Real.tanh y)])
    convex_univ (Set.mem_univ 0) (Set.mem_univ x)
  simpa using this

lemma tendsto_tanh_scale (s : ℝ) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * Real.tanh (s / ((k : ℝ) + 1))) atTop (𝓝 s) := by
  have h0 : HasDerivAt (fun u : ℝ => Real.tanh (s * u)) s 0 := by
    have := (hasDerivAt_tanh' (s * 0)).comp (0 : ℝ) ((hasDerivAt_id (0:ℝ)).const_mul s)
    simpa [Function.comp_def] using this
  have hs := h0.tendsto_slope_zero
  have hk : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · exact tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity
  refine (hs.comp hk).congr fun k => ?_
  simp [div_eq_mul_inv]

/-- The clip family `χ_k(t) = (k+1) tanh (t/(k+1))`. -/
def tanhClip : ClipFamily where
  χ k s := ((k : ℝ) + 1) * Real.tanh (s / ((k : ℝ) + 1))
  χ' k s := 1 - Real.tanh (s / ((k : ℝ) + 1)) ^ 2
  hasDerivAt k s := by
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun y : ℝ => y / ((k : ℝ) + 1)) (((k : ℝ) + 1)⁻¹) s := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const (((k : ℝ) + 1)⁻¹)
    have h2 := ((hasDerivAt_tanh' (s / ((k : ℝ) + 1))).comp s h1).const_mul ((k : ℝ) + 1)
    convert h2 using 1
    · funext y; rfl
    · field_simp
  continuous_deriv k := by
    have := continuous_tanh'.comp (continuous_id.div_const ((k : ℝ) + 1))
    exact continuous_const.sub (this.pow 2)
  abs_le k s := by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc |((k : ℝ) + 1) * Real.tanh (s / ((k : ℝ) + 1))|
        = ((k : ℝ) + 1) * |Real.tanh (s / ((k : ℝ) + 1))| := by rw [abs_mul, abs_of_pos hk]
      _ ≤ ((k : ℝ) + 1) * |s / ((k : ℝ) + 1)| := mul_le_mul_of_nonneg_left (abs_tanh_le_abs _) hk.le
      _ = |s| := by rw [abs_div, abs_of_pos hk]; field_simp
  bounded k := ⟨(k : ℝ) + 1, fun s => by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [abs_mul, abs_of_pos hk]
    calc ((k : ℝ) + 1) * |Real.tanh (s / ((k : ℝ) + 1))|
        ≤ ((k : ℝ) + 1) * 1 := by gcongr; exact (Real.abs_tanh_lt_one _).le
      _ = _ := mul_one _⟩
  deriv_nonneg k s := by
    nlinarith [Real.abs_tanh_lt_one (s / ((k : ℝ) + 1)), sq_abs (Real.tanh (s / ((k : ℝ) + 1))),
      abs_nonneg (Real.tanh (s / ((k : ℝ) + 1)))]
  deriv_le_one k s := by nlinarith [sq_nonneg (Real.tanh (s / ((k : ℝ) + 1)))]
  tendsto_val s := tendsto_tanh_scale s
  tendsto_deriv s := by
    have h1 : Tendsto (fun k : ℕ => s / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)).const_mul s
    have h2 := ((continuous_tanh'.tendsto 0).comp h1)
    have h3 := (tendsto_const_nhds (x := (1:ℝ))).sub (h2.pow 2)
    simpa using h3

end Tanh

/-! ## Chain rule for the kinematic gradients -/

/-- Chain rule for `gradient` along a `C¹` scalar map. -/
lemma gradient_comp_hasDerivAt {f : ℂ → ℝ} {x : ℂ} (hf : DifferentiableAt ℝ f x)
    {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (f x)) :
    gradient (fun y => φ (f y)) x = φ' • gradient f x := by
  have h := hφ.comp_hasFDerivAt x hf.hasFDerivAt
  unfold gradient
  have : (fun y => φ (f y)) = φ ∘ f := rfl
  rw [this, h.fderiv, map_smul]

section Measured

variable {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
  {ν : Measure Ω} {νs : Measure Ωs}

/-- The clipped function. -/
def ClipFamily.clip (cf : ClipFamily) (k : ℕ) (g : Ω → ℝ) : Ω → ℝ := fun η => cf.χ k (g η)

omit [MeasurableSpace Ω] [MeasurableSpace Ωs] in
/-- `D(χ_k ∘ g) = χ_k'(g(shift 0 η)) · Dg` for guarded `g`. -/
lemma D_clip (κ : Kinematics Ω Ωs) (cf : ClipFamily) {g : Ω → ℝ} (hg : KinematicDifferentiable κ g)
    (k : ℕ) (η : Ω) :
    κ.D (cf.clip k g) η = cf.χ' k (g (κ.shift 0 η)) • κ.D g η :=
  gradient_comp_hasDerivAt (hg.1 η) (cf.hasDerivAt k _)

omit [MeasurableSpace Ω] [MeasurableSpace Ωs] in
/-- `∇(χ_k ∘ g) = χ_k'(g(move p 0)) · ∇g` for guarded `g`. -/
lemma grad_clip (κ : Kinematics Ω Ωs) (cf : ClipFamily) {g : Ω → ℝ}
    (hg : KinematicDifferentiable κ g) (k : ℕ) (p : Ωs) :
    κ.grad (cf.clip k g) p = cf.χ' k (g (κ.move p 0)) • κ.grad g p :=
  gradient_comp_hasDerivAt (hg.2 p) (cf.hasDerivAt k _)

/-- Dominated `L²` convergence of `toLp`. -/
lemma tendsto_toLp_of_dominated {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {F : ℕ → α → E} {f h : α → E}
    (hF : ∀ n, MemLp (F n) 2 μ) (hf : MemLp f 2 μ) (hh : MemLp h 2 μ)
    (hbd : ∀ n, ∀ᵐ x ∂μ, ‖F n x - f x‖ ≤ ‖h x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fi := atTop) F hF f hf]
  have hint : ∫⁻ x, ‖h x‖ₑ ^ 2 ∂μ ≠ ⊤ := (lintegral_enorm_sq_lt_top hh).ne
  have key : Tendsto (fun n => ∫⁻ x, ‖F n x - f x‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun n x => ‖F n x - f x‖ₑ ^ 2) (f := fun _ => 0) (fun x => ‖h x‖ₑ ^ 2)
      (fun n => ((hF n).sub hf).aestronglyMeasurable.enorm.pow_const 2)
      (fun n => (hbd n).mono fun x hx => by simp only; gcongr; exact enorm_le_iff_norm_le.2 hx)
      hint
      (hlim.mono fun x hx => by
        have h1 := tendsto_sub_nhds_zero_iff.2 hx
        have := (((ENNReal.continuous_pow 2).comp continuous_enorm).tendsto 0).comp h1
        simpa [Function.comp_def] using this)
    simpa using this
  have e : ∀ n, eLpNorm (F n - f) 2 μ = (∫⁻ x, ‖F n x - f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    intro n
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp
    · exact ((hF n).sub hf).aestronglyMeasurable
  simp_rw [e]
  have := key.ennrpow_const (1 / 2 : ℝ)
  simpa using this


/-- `L²` is preserved by a `[0,1]`-valued measurable scalar factor. -/
lemma memLp_smul_of_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : α → ℝ} {v : α → ℂ}
    (hv : MemLp v 2 μ) (hc : AEStronglyMeasurable c μ) (h0 : ∀ x, 0 ≤ c x) (h1 : ∀ x, c x ≤ 1) :
    MemLp (fun x => c x • v x) 2 μ := by
  refine hv.of_le (hc.smul hv.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h0 x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (h1 x)

lemma norm_smul_sub_le {c : ℝ} {v : ℂ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : ‖c • v - v‖ ≤ ‖v‖ := by
  have : c • v - v = (c - 1) • v := by rw [sub_smul, one_smul]
  rw [this, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)

variable (κ : Kinematics Ω Ωs) (cf : ClipFamily) {C : Set (Ω → ℝ)}

/-- The clipped trial `(χ_k ∘ g, D(χ_k ∘ g), ∇(χ_k ∘ g))` of a trial. -/
def ClipFamily.truncTrial (k : ℕ) (t : Trial Ω Ωs) : Trial Ω Ωs :=
  κ.trialOf (cf.clip k t.val)

/-- Clipping a guarded `L²` core trial gives an `L²` trial. -/
lemma isL2_clip {g : Ω → ℝ} (hgd : KinematicDifferentiable κ g)
    (hmD : AEStronglyMeasurable (fun η => g (κ.shift 0 η)) ν)
    (hmG : AEStronglyMeasurable (fun p => g (κ.move p 0)) νs)
    (h : IsL2 ν νs (κ.trialOf g)) (k : ℕ) : IsL2 ν νs (κ.trialOf (cf.clip k g)) := by
  obtain ⟨hv, hD, hG⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · refine MemLp.of_le hv ((cf.continuous k).comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    show ‖cf.χ k (g x)‖ ≤ ‖g x‖
    simpa [Real.norm_eq_abs] using cf.abs_le k (g x)
  · have e : (κ.trialOf (cf.clip k g)).D = fun η => cf.χ' k (g (κ.shift 0 η)) • κ.D g η :=
      funext fun η => D_clip κ cf hgd k η
    rw [e]
    exact memLp_smul_of_le_one hD ((cf.continuous_deriv k).comp_aestronglyMeasurable hmD)
      (fun x => cf.deriv_nonneg _ _) (fun x => cf.deriv_le_one _ _)
  · have e : (κ.trialOf (cf.clip k g)).grad = fun p => cf.χ' k (g (κ.move p 0)) • κ.grad g p :=
      funext fun p => grad_clip κ cf hgd k p
    rw [e]
    exact memLp_smul_of_le_one hG ((cf.continuous_deriv k).comp_aestronglyMeasurable hmG)
      (fun x => cf.deriv_nonneg _ _) (fun x => cf.deriv_le_one _ _)

/-- Graph-norm convergence of the clipped trials of a guarded `L²` core trial. -/
lemma tendsto_clip {g : Ω → ℝ} (hgd : KinematicDifferentiable κ g)
    (hmD : AEStronglyMeasurable (fun η => g (κ.shift 0 η)) ν)
    (hmG : AEStronglyMeasurable (fun p => g (κ.move p 0)) νs)
    (h : IsL2 ν νs (κ.trialOf g)) :
    Tendsto (fun k => (κ.trialOf (cf.clip k g)).toH3 (isL2_clip κ cf hgd hmD hmG h k)) atTop
      (𝓝 ((κ.trialOf g).toH3 h)) := by
  have hv := h.1
  have hD := h.2.1
  have hG := h.2.2
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
  · refine tendsto_toLp_of_dominated (F := fun n => (κ.trialOf (cf.clip n g)).val) (f := (κ.trialOf g).val)
      (h := fun x => (2 : ℝ) • g x) (fun n => (isL2_clip κ cf hgd hmD hmG h n).1) hv (hv.const_smul (2 : ℝ)) ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      show ‖cf.χ n (g x) - g x‖ ≤ ‖(2 : ℝ) • g x‖
      rw [norm_smul, Real.norm_two]
      have h1 := norm_sub_le (cf.χ n (g x)) (g x)
      have h2 := cf.abs_le n (g x)
      simp only [Real.norm_eq_abs] at h1 ⊢
      linarith
    · exact Eventually.of_forall fun x => cf.tendsto_val (g x)
  · refine tendsto_toLp_of_dominated (F := fun n => (κ.trialOf (cf.clip n g)).D) (f := (κ.trialOf g).D)
      (h := κ.D g) (fun n => (isL2_clip κ cf hgd hmD hmG h n).2.1) hD hD ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      show ‖κ.D (cf.clip n g) x - κ.D g x‖ ≤ ‖κ.D g x‖
      rw [D_clip κ cf hgd]
      exact norm_smul_sub_le (cf.deriv_nonneg _ _) (cf.deriv_le_one _ _)
    · refine Eventually.of_forall fun x => ?_
      show Tendsto (fun n => κ.D (cf.clip n g) x) atTop (𝓝 (κ.D g x))
      simp_rw [D_clip κ cf hgd]
      simpa using (cf.tendsto_deriv (g (κ.shift 0 x))).smul_const (κ.D g x)
  · refine tendsto_toLp_of_dominated (F := fun n => (κ.trialOf (cf.clip n g)).grad) (f := (κ.trialOf g).grad)
      (h := κ.grad g) (fun n => (isL2_clip κ cf hgd hmD hmG h n).2.2) hG hG ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      show ‖κ.grad (cf.clip n g) x - κ.grad g x‖ ≤ ‖κ.grad g x‖
      rw [grad_clip κ cf hgd]
      exact norm_smul_sub_le (cf.deriv_nonneg _ _) (cf.deriv_le_one _ _)
    · refine Eventually.of_forall fun x => ?_
      show Tendsto (fun n => κ.grad (cf.clip n g) x) atTop (𝓝 (κ.grad g x))
      simp_rw [grad_clip κ cf hgd]
      simpa using (cf.tendsto_deriv (g (κ.move x 0))).smul_const (κ.grad g x)


/-- **`Truncation.ofClip`.**  From a clip family, the guard on `C`, closure of `C` under the clip
(`hclip`), and a.e.-measurability of the base-point maps, the clipped trials form a truncation of
the core trials into the bounded part of the core trials. -/
def Truncation.ofClip (cf : ClipFamily) (hguard : ∀ g ∈ C, KinematicDifferentiable κ g)
    (hclip : ∀ g ∈ C, ∀ k, cf.clip k g ∈ C)
    (hmD : ∀ g ∈ C, AEStronglyMeasurable (fun η => g (κ.shift 0 η)) ν)
    (hmG : ∀ g ∈ C, AEStronglyMeasurable (fun p => g (κ.move p 0)) νs) :
    Truncation ν νs (κ.trials C) (boundedPart (κ.trials C)) where
  trunc k t := cf.truncTrial κ k t
  trunc_mem k t ht := by
    obtain ⟨g, hg, rfl⟩ := ht
    obtain ⟨M, hM⟩ := cf.bounded k
    exact ⟨⟨cf.clip k g, hclip g hg k, rfl⟩, M, fun η => hM (g η)⟩
  trunc_isL2 k t ht hL := by
    obtain ⟨g, hg, rfl⟩ := ht
    exact isL2_clip κ cf (hguard g hg) (hmD g hg) (hmG g hg) hL k
  tendsto t ht hL := by
    obtain ⟨g, hg, rfl⟩ := ht
    exact tendsto_clip κ cf (hguard g hg) (hmD g hg) (hmG g hg) hL

/-- `Truncation.ofClip` under the concrete measurability side conditions: `shift 0 = id`,
`move p 0 = π p` for a measurable `π`, and measurable core functions. -/
def Truncation.ofClip' (cf : ClipFamily) (hguard : ∀ g ∈ C, KinematicDifferentiable κ g)
    (hclip : ∀ g ∈ C, ∀ k, cf.clip k g ∈ C) (hmeas : ∀ g ∈ C, Measurable g)
    (hshift : ∀ η, κ.shift 0 η = η) (π : Ωs → Ω) (hπ : Measurable π)
    (hmove : ∀ p, κ.move p 0 = π p) :
    Truncation ν νs (κ.trials C) (boundedPart (κ.trials C)) :=
  Truncation.ofClip κ cf hguard hclip
    (fun g hg => by simpa [hshift] using (hmeas g hg).aestronglyMeasurable)
    (fun g hg => by simpa [hmove, Function.comp_def] using ((hmeas g hg).comp hπ).aestronglyMeasurable)

end Measured

end

end Ginibre.Static
