import Ginibre.Dyn.TaggedCutoff
import Ginibre.Dyn.ConfQRAssembly

/-! The compact form nest for the residual Campbell form. -/

noncomputable section

namespace Ginibre.Dyn.TaggedNest

open Filter MeasureTheory Set Topology
open Ginibre.ConfSpace Ginibre.Dyn.TaggedCore Ginibre.Dyn.TaggedCutoff
open Ginibre.Dyn.TaggedForm (FormSpace coreEmbed i tagDer otherDer E markedForm)
open scoped ENNReal NNReal ContDiff

/-- Bounded tag windows give a countable finite-mass cover of the laboratory law. -/
instance gamma_sigmaFinite : SigmaFinite Γ := by
  let A (n : ℕ) : Set Lab := CompactCaps.capBall n ×ˢ (univ : Set Conf)
  apply Measure.sigmaFinite_of_countable (S := range A) (countable_range A)
  · rintro _ ⟨n, rfl⟩
    have h := MarkedWindowBounds.gamma_tag_window_finite (A := CompactCaps.capBall n)
      Metric.isOpen_ball.measurableSet Metric.isBounded_ball
    simpa only [A, Measure.restrict_apply_univ] using h.measure_univ_lt_top
  · rw [sUnion_range]
    apply eq_univ_of_forall
    intro q
    obtain ⟨n, hn⟩ := exists_nat_gt ‖q.1‖
    have h : ‖q.1‖ < (n : ℝ) + 1 := by linarith
    exact mem_iUnion.2 ⟨n, by simpa [A, CompactCaps.capBall, Metric.mem_ball, dist_zero_right]
      using h⟩

private def height (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem height_pos (n : ℕ) : 0 < height n := by
  unfold height
  positivity

private theorem tendsto_height : Tendsto height atTop atTop :=
  tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

private theorem Cχ_nonneg : 0 ≤ Cχ :=
  (norm_nonneg _).trans (norm_deriv_χ_le 0)

/-- The residual cutoff at a fixed height after taking the full statistic.
The infinite-statistic branch is set explicitly to zero. -/
def etaLimit (r : ℝ) (ζ : Conf) : ℝ :=
  if H ζ < ⊤ then χ ((H ζ).toReal / r) else 0

/-- The extra residual derivative for a bounded raw trial after taking the
full statistic at fixed height. -/
def extraLimit (r : ℝ) (F : Lab → ℝ) (q : PointedLab) : ℂ :=
  if H q.1.2 < ⊤ then
    F q.1 • ((deriv χ ((H q.1.2).toReal / r) / r) • V q.2)
  else 0

private theorem contDiff_χ : ContDiff ℝ ∞ χ :=
  ConfFormNest.nestCutoff.contDiff

theorem measurable_etaLimit (r : ℝ) : Measurable (etaLimit r) :=
  (contDiff_χ.continuous.measurable.comp
    (measurable_H.ennreal_toReal.div_const r)).ite (measurableSet_lt measurable_H measurable_const)
    measurable_const

theorem etaLimit_nonneg (r : ℝ) (ζ : Conf) : 0 ≤ etaLimit r ζ := by
  unfold etaLimit
  split
  · exact ConfFormNest.nestCutoff.nonneg
  · exact le_rfl

theorem etaLimit_le_one (r : ℝ) (ζ : Conf) : etaLimit r ζ ≤ 1 := by
  unfold etaLimit
  split
  · exact ConfFormNest.nestCutoff.le_one
  · exact zero_le_one

private theorem continuous_deriv_χ : Continuous (deriv χ) :=
  contDiff_χ.continuous_deriv (by simp)

private theorem continuous_V : Continuous V :=
  tendstoUniformly_gradient_w_m.continuous ((Eventually.of_forall fun m =>
    (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
      ((w_m_smooth m).continuous_fderiv (by simp))).frequently)

theorem measurable_extraLimit (r : ℝ) {F : Lab → ℝ} (hF : Measurable F) :
    Measurable (extraLimit r F) := by
  exact ((hF.comp measurable_fst).smul
    (((continuous_deriv_χ.measurable.comp
      ((measurable_H.comp measurable_fst.snd).ennreal_toReal.div_const r)).div_const r).smul
        (continuous_V.measurable.comp measurable_snd))).ite
    (measurableSet_lt (measurable_H.comp measurable_fst.snd) measurable_const) measurable_const

private theorem tendsto_eta_fixed (r : ℝ) {ζ : Conf} (hζ : H ζ < ⊤) :
    Tendsto (fun m => eta m r ζ) atTop (𝓝 (etaLimit r ζ)) := by
  rw [etaLimit, ite_eq_left hζ]
  exact contDiff_χ.continuous.continuousAt.tendsto.comp
    ((tendsto_H_m_of_lt_top ζ hζ).div_const r)

private theorem tendsto_etaLimit_height {ζ : Conf} (hζ : H ζ < ⊤) :
    Tendsto (fun n => etaLimit (height n) ζ) atTop (𝓝 1) := by
  simpa only [etaLimit, ite_eq_left hζ, χ_zero, Function.comp_def] using
    (contDiff_χ.continuous.tendsto (0 : ℝ)).comp
      (tendsto_height.const_div_atTop (H ζ).toReal)

private theorem tendsto_extra_fixed (r : ℝ) (F : Lab → ℝ) {q : PointedLab}
    (hq : H q.1.2 < ⊤) :
    Tendsto (fun m => extra m r F q) atTop (𝓝 (extraLimit r F q)) := by
  rw [extraLimit, ite_eq_left hq]
  exact tendsto_const_nhds.smul
    (((continuous_deriv_χ.continuousAt.tendsto.comp
      ((tendsto_H_m_of_lt_top _ hq).div_const r)).div_const r).smul
        (tendstoUniformly_gradient_w_m.tendsto_at q.2))

private theorem eLpNorm_two_sq {X E' : Type*} [MeasurableSpace X] [NormedAddCommGroup E']
    {μ : Measure X} {f : X → E'} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] using h

private theorem memLp_of_lintegral_sq_lt_top {X E' : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E'] {μ : Measure X} {f : X → E'} (hf : AEStronglyMeasurable f μ)
    (hfin : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ < ⊤) : MemLp f 2 μ := by
  apply lt_top_iff_ne_top.2
  intro h
  rw [← eLpNorm_two_sq hf, h] at hfin
  simp at hfin

private theorem memLp_smul_unit {X E' : Type*} [MeasurableSpace X] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {μ : Measure X} {f : X → E'} (hf : MemLp f 2 μ) {s : X → ℝ}
    (hs : Measurable s) (h0 : ∀ x, 0 ≤ s x) (h1 : ∀ x, s x ≤ 1) :
    MemLp (fun x => s x • f x) 2 μ :=
  hf.of_le (hs.aestronglyMeasurable.smul hf.aestronglyMeasurable) (ae_of_all _ fun x => by
    rw [norm_smul, Real.norm_of_nonneg (h0 x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (h1 x))

private theorem tendsto_toLp_smul_unit {X E' : Type*} [MeasurableSpace X] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {μ : Measure X} {f : X → E'} (hf : MemLp f 2 μ)
    {s : ℕ → X → ℝ} {t : X → ℝ}
    (hs : ∀ n, Measurable (s n)) (h0 : ∀ n x, 0 ≤ s n x) (h1 : ∀ n x, s n x ≤ 1)
    (ht : Measurable t) (ht0 : ∀ x, 0 ≤ t x) (ht1 : ∀ x, t x ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => s n x) atTop (𝓝 (t x))) :
    Tendsto (fun n => (memLp_smul_unit hf (hs n) (h0 n) (h1 n)).toLp
      (fun x => s n x • f x)) atTop (𝓝 ((memLp_smul_unit hf ht ht0 ht1).toLp
        (fun x => t x • f x))) := by
  apply Ginibre.Static.tendsto_toLp_of_dominated _ _ hf
  · intro n
    refine ae_of_all _ fun x => ?_
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (abs_le.2 ⟨by linarith [h0 n x, ht1 x], by linarith [h1 n x, ht0 x]⟩)
  · exact hlim.mono fun x hx => hx.smul_const (f x)

/-- The form norm is the value norm plus the two gradient norms with their
Brownian energy weight. Convergence of all three projections suffices. -/
theorem tendsto_form_of_components {u : FormSpace} {v : ℕ → FormSpace}
    (hi : Tendsto (fun n => i (v n)) atTop (𝓝 (i u)))
    (ht : Tendsto (fun n => tagDer (v n)) atTop (𝓝 (tagDer u)))
    (ho : Tendsto (fun n => otherDer (v n)) atTop (𝓝 (otherDer u))) :
    Tendsto v atTop (𝓝 u) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hs : Tendsto (fun n => ‖v n - u‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [← real_inner_self_eq_norm_sq, TaggedForm.graph_inner, TaggedForm.E_apply,
      real_inner_self_eq_norm_sq, map_sub]
    have h := ((tendsto_iff_norm_sub_tendsto_zero.1 hi).pow 2).add
      ((((tendsto_iff_norm_sub_tendsto_zero.1 ht).pow 2).add
        ((tendsto_iff_norm_sub_tendsto_zero.1 ho).pow 2)).const_mul (1 / 2 : ℝ))
    simpa using h
  have hh := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hs
  dsimp only [Function.comp_def] at hh
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hh


private def pointedWindow (A : Set ℂ) : Set PointedLab :=
  (A ×ˢ (univ : Set Conf)) ×ˢ (univ : Set ℂ)

private def windowWeight (A : Set ℂ) : PointedLab → ℝ :=
  (pointedWindow A).indicator (fun q => Real.sqrt (w q.2))

private theorem memLp_windowWeight {A : Set ℂ} (hA : IsCompact A) :
    MemLp (windowWeight A) 2 Γsharp := by
  have hs : MeasurableSet (pointedWindow A) :=
    (hA.isClosed.measurableSet.prod MeasurableSet.univ).prod MeasurableSet.univ
  have hf : Measurable (windowWeight A) :=
    (Real.continuous_sqrt.measurable.comp (measurable_w.comp measurable_snd)).indicator hs
  apply memLp_of_lintegral_sq_lt_top hf.aestronglyMeasurable
  have he : (fun q => ‖windowWeight A q‖ₑ ^ (2 : ℕ)) =
      (pointedWindow A).indicator (fun q => ENNReal.ofReal (w q.2)) := by
    funext q
    by_cases hq : q ∈ pointedWindow A
    · rw [windowWeight, indicator_of_mem hq, indicator_of_mem hq, ← ofReal_norm,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (w_nonneg _)]
    · simp [windowWeight, hq]
  rw [he, lintegral_indicator hs]
  exact (lintegral_w_pointed_le hA.isClosed.measurableSet).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hA.measure_lt_top)

private theorem norm_extra_le_windowWeight {A : Set ℂ} {F : Lab → ℝ}
    {M r : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hF : ∀ q, ‖F q‖ ≤ M)
    (hzero : ∀ q : Lab, q.1 ∉ A → F q = 0) (m : ℕ) (q : PointedLab) :
    ‖extra m r F q‖ ≤ (2 * M * Cχ / r) * windowWeight A q := by
  by_cases hq : q ∈ pointedWindow A
  · have hgrad : ‖gradient (w_m m) q.2‖ ≤ 2 * Real.sqrt (w q.2) := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
      rw [mul_pow, Real.sq_sqrt (w_nonneg _)]
      norm_num
      exact (gradient_w_m_sq_le m q.2).trans
        (mul_le_mul_of_nonneg_left (w_m_le_w m q.2) (by norm_num))
    rw [extra, dEta, norm_smul, norm_smul, norm_div, Real.norm_of_nonneg hr.le,
      windowWeight, indicator_of_mem hq]
    calc
      _ ≤ M * (Cχ / r * (2 * Real.sqrt (w q.2))) := by
        have h₁ := div_le_div_of_nonneg_right (norm_deriv_χ_le (H_m m q.1.2 / r)) hr.le
        have hc : 0 ≤ Cχ / r := div_nonneg Cχ_nonneg hr.le
        exact mul_le_mul (hF q.1) (mul_le_mul h₁ hgrad (norm_nonneg _) hc)
          (mul_nonneg (div_nonneg (norm_nonneg _) hr.le) (norm_nonneg _)) hM
      _ = _ := by ring
  · have htag : q.1.1 ∉ A := fun h => hq ⟨⟨h, mem_univ _⟩, mem_univ _⟩
    simp [extra, hzero q.1 htag, windowWeight, hq]

private theorem majorizes_extra (F : BoundedCore) {r : ℝ} (hr : 0 < r) :
    ∃ g : PointedLab → ℝ, MemLp g 2 Γsharp ∧
      ∀ m q, ‖extra m r F.1.1 q‖ ≤ ‖g q‖ := by
  obtain ⟨A, hA, hzero, _⟩ := labTensor_window F.1.2.1
  obtain ⟨M', hM'⟩ := F.2
  let M := max M' 0
  have hM (q : Lab) : ‖F.1.1 q‖ ≤ M := (hM' q).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  refine ⟨fun q => (2 * M * Cχ / r) * windowWeight A q,
    (memLp_windowWeight hA).const_smul (2 * M * Cχ / r), fun m q => ?_⟩
  exact (norm_extra_le_windowWeight hr hM0 hM hzero m q).trans (Real.le_norm_self _)

private theorem norm_toLp_extra_le (F : LabD0) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ‖(memLp_extra m hr (measurable_of_mem_LabTensor F.2.1) F.2.2.1).toLp
        (extra m r F.1)‖ ≤ (2 * Cχ / Real.sqrt r) * ‖value F‖ := by
  have hmem := memLp_extra m hr (measurable_of_mem_LabTensor F.2.1) F.2.2.1
  have hfinite : ENNReal.ofReal (4 * Cχ ^ 2 / r) * (∫⁻ q, ‖F.1 q‖ₑ ^ 2 ∂Γ) ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (Ginibre.Static.lintegral_enorm_sq_lt_top F.2.2.1)).ne
  have h := ENNReal.toReal_mono hfinite (lintegral_extra_sq_le m hr
    (measurable_of_mem_LabTensor F.2.1))
  rw [← eLpNorm_two_sq hmem.aestronglyMeasurable, ← eLpNorm_two_sq F.2.2.1.aestronglyMeasurable,
    ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * Cχ ^ 2 / r)] at h
  have hnn : 0 ≤ (2 * Cχ / Real.sqrt r) * ‖value F‖ :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) Cχ_nonneg) (Real.sqrt_nonneg _)) (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) hnn).1
  rw [mul_pow, div_pow, Real.sq_sqrt hr.le,
    show (2 * Cχ) ^ 2 = 4 * Cχ ^ 2 by ring]
  simpa only [value, Lp.norm_toLp] using h

theorem strong_extra_limit (F : BoundedCore) {r : ℝ} (hr : 0 < r) :
    ∃ h : MemLp (extraLimit r F.1.1) 2 Γsharp,
      Tendsto (fun m => (memLp_extra m hr (measurable_of_mem_LabTensor F.1.2.1)
        F.1.2.2.1).toLp (extra m r F.1.1)) atTop (𝓝 (h.toLp (extraLimit r F.1.1))) ∧
      ‖h.toLp (extraLimit r F.1.1)‖ ≤ (2 * Cχ / Real.sqrt r) * ‖value F.1‖ := by
  obtain ⟨g, hg, hbound⟩ := majorizes_extra F hr
  have hlim := ae_H_lt_top_pointed.mono (fun q hq => tendsto_extra_fixed r F.1.1 hq)
  have hb : ∀ᵐ q ∂Γsharp, ‖extraLimit r F.1.1 q‖ ≤ ‖g q‖ := hlim.mono fun q hq =>
    le_of_tendsto' (continuous_norm.continuousAt.tendsto.comp hq) (fun m => hbound m q)
  have hin : MemLp (extraLimit r F.1.1) 2 Γsharp :=
    hg.of_le (measurable_extraLimit r (measurable_of_mem_LabTensor F.1.2.1)).aestronglyMeasurable hb
  have ht : Tendsto (fun m => (memLp_extra m hr (measurable_of_mem_LabTensor F.1.2.1)
      F.1.2.2.1).toLp (extra m r F.1.1)) atTop (𝓝 (hin.toLp (extraLimit r F.1.1))) := by
    have hg' : MemLp (fun q => (g q : ℂ)) 2 Γsharp := hg.of_le
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (ae_of_all _ fun q => by simp)
    refine Ginibre.Static.tendsto_toLp_of_dominated (F := fun m => extra m r F.1.1)
      (f := extraLimit r F.1.1) _ hin (hg'.const_smul (2 : ℝ)) ?_ ?_
    · intro m
      refine hb.mono fun q hq => ?_
      calc
        _ ≤ ‖extra m r F.1.1 q‖ + ‖extraLimit r F.1.1 q‖ := norm_sub_le _ _
        _ ≤ ‖g q‖ + ‖g q‖ := add_le_add (hbound m q) hq
        _ = ‖(2 : ℝ) • (g q : ℂ)‖ := by rw [norm_smul]; simp [two_mul]
    · exact hlim
  exact ⟨hin, ht, le_of_tendsto' (continuous_norm.continuousAt.tendsto.comp ht)
    (norm_toLp_extra_le F.1 hr)⟩


section Scale

variable {X D : Type*} [MeasurableSpace X] [NormedAddCommGroup D]
  [NormedSpace ℝ D] {μ : Measure X} {f : X → D}

private def scaleEta (hf : MemLp f 2 μ) {residual : X → Conf} (hres : Measurable residual)
    (m : ℕ) (r : ℝ) : Lp D 2 μ :=
  (memLp_smul_unit hf ((eta_mem_Csector m r).1.comp hres)
    (fun q => eta_nonneg m r (residual q)) (fun q => eta_le_one m r (residual q))).toLp
      (fun q => eta m r (residual q) • f q)

private theorem scaleEta_ae (hf : MemLp f 2 μ) {residual : X → Conf} (hres : Measurable residual)
    (m : ℕ) (r : ℝ) :
    (⇑(scaleEta hf hres m r)) =ᵐ[μ] fun q => eta m r (residual q) • f q :=
  MemLp.coeFn_toLp _

private def scaleLimit (hf : MemLp f 2 μ) {residual : X → Conf} (hres : Measurable residual)
    (r : ℝ) : Lp D 2 μ :=
  (memLp_smul_unit hf ((measurable_etaLimit r).comp hres)
    (fun q => etaLimit_nonneg r (residual q)) (fun q => etaLimit_le_one r (residual q))).toLp
      (fun q => etaLimit r (residual q) • f q)

private theorem scaleLimit_ae (hf : MemLp f 2 μ) {residual : X → Conf}
    (hres : Measurable residual) (r : ℝ) :
    (⇑(scaleLimit hf hres r)) =ᵐ[μ] fun q => etaLimit r (residual q) • f q :=
  MemLp.coeFn_toLp _

private theorem tendsto_scaleEta (hf : MemLp f 2 μ) {residual : X → Conf}
    (hres : Measurable residual) (hae : ∀ᵐ q ∂μ, H (residual q) < ⊤) (r : ℝ) :
    Tendsto (fun m => scaleEta hf hres m r) atTop (𝓝 (scaleLimit hf hres r)) :=
  tendsto_toLp_smul_unit hf (fun m => (eta_mem_Csector m r).1.comp hres)
    (fun m q => eta_nonneg m r (residual q)) (fun m q => eta_le_one m r (residual q))
    ((measurable_etaLimit r).comp hres) (fun q => etaLimit_nonneg r (residual q))
    (fun q => etaLimit_le_one r (residual q)) (hae.mono fun _ h => tendsto_eta_fixed r h)

private theorem tendsto_scaleLimit (hf : MemLp f 2 μ) {residual : X → Conf}
    (hres : Measurable residual) (hae : ∀ᵐ q ∂μ, H (residual q) < ⊤) :
    Tendsto (fun n => scaleLimit hf hres (height n)) atTop (𝓝 (hf.toLp f)) := by
  have ht := tendsto_toLp_smul_unit hf (t := fun _ => 1)
    (fun n => (measurable_etaLimit (height n)).comp hres)
    (fun n q => etaLimit_nonneg (height n) (residual q))
    (fun n q => etaLimit_le_one (height n) (residual q))
    measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
    (hae.mono fun _ h => tendsto_etaLimit_height h)
  let hOne := memLp_smul_unit hf (s := fun _ => 1) measurable_const
    (fun _ => zero_le_one) (fun _ => le_rfl)
  have he : hOne.toLp (fun q => (1 : ℝ) • f q) = hf.toLp f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp hOne, MemLp.coeFn_toLp hf] with q hq hq'
    rw [hq, hq', one_smul]
  rw [show (memLp_smul_unit hf (s := fun _ => 1) measurable_const
      (fun _ => zero_le_one) (fun _ => le_rfl)).toLp (fun q => (1 : ℝ) • f q) =
      hf.toLp f from he] at ht
  exact ht

end Scale

/-- At each positive height the finite residual cutoff trials have a strong
limit in the pinned form domain. Both original gradients are multiplied by
the limiting cutoff, and the residual derivative has the stated extra term. -/
theorem exists_cutoffLimit (F : BoundedCore) {r : ℝ} (hr : 0 < r) :
    ∃ (u : FormSpace) (e : Lp ℂ 2 Γsharp),
      Tendsto (fun m => coreEmbed (cutoffCore F.1 m r hr)) atTop (𝓝 u) ∧
      (⇑(i u)) =ᵐ[Γ] (fun q : Lab => etaLimit r q.2 * F.1.1 q) ∧
      (⇑(tagDer u)) =ᵐ[Γ] (fun q : Lab => etaLimit r q.2 • tagGrad F.1.1 q) ∧
      (⇑(otherDer u)) =ᵐ[Γsharp] (fun q : PointedLab =>
        etaLimit r q.1.2 • otherGrad F.1.1 q + e q) ∧
      (⇑e) =ᵐ[Γsharp] extraLimit r F.1.1 ∧
      ‖e‖ ≤ (2 * Cχ / Real.sqrt r) * ‖value F.1‖ := by
  obtain ⟨he, het, heb⟩ := strong_extra_limit F hr
  let e := he.toLp (extraLimit r F.1.1)
  let u₀ : LabH := scaleLimit F.1.2.2.1 measurable_snd r
  let ux : Lp ℂ 2 Γ := scaleLimit F.1.2.2.2.1 measurable_snd r
  let uy : Lp ℂ 2 Γsharp := scaleLimit F.1.2.2.2.2 measurable_fst.snd r
  let v (m : ℕ) := cutoffCore F.1 m r hr
  have hi (m : ℕ) : value (v m) = scaleEta F.1.2.2.1 measurable_snd m r := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (v m).2.2.1,
      scaleEta_ae F.1.2.2.1 measurable_snd m r] with q hv hsc
    exact hv.trans hsc.symm
  have hx (m : ℕ) : tagClass (v m) = scaleEta F.1.2.2.2.1 measurable_snd m r := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (v m).2.2.2.1,
      scaleEta_ae F.1.2.2.2.1 measurable_snd m r] with q hv hsc
    exact hv.trans ((tagGrad_cutoff_mul m r F.1.2.1 q).trans hsc.symm)
  have hy (m : ℕ) : otherClass (v m) = scaleEta F.1.2.2.2.2 measurable_fst.snd m r +
      (memLp_extra m hr (measurable_of_mem_LabTensor F.1.2.1)
        F.1.2.2.1).toLp (extra m r F.1.1) := by
    apply Lp.ext
    let em := (memLp_extra m hr (measurable_of_mem_LabTensor F.1.2.1)
      F.1.2.2.1).toLp (extra m r F.1.1)
    filter_upwards [MemLp.coeFn_toLp (v m).2.2.2.2,
      scaleEta_ae F.1.2.2.2.2 measurable_fst.snd m r,
      Lp.coeFn_add (scaleEta F.1.2.2.2.2 measurable_fst.snd m r) em,
      MemLp.coeFn_toLp (memLp_extra m hr (measurable_of_mem_LabTensor F.1.2.1) F.1.2.2.1),
      ae_otherGrad_cutoff_mul m r F.1.2.1] with q hv hsc hadd hE hgrad
    show otherClass (v m) q = (scaleEta F.1.2.2.2.2 measurable_fst.snd m r + em) q
    rw [hadd, Pi.add_apply, hsc, hE]
    exact hv.trans hgrad
  have ti : Tendsto (fun m => value (v m)) atTop (𝓝 u₀) := by
    simpa only [hi, u₀] using tendsto_scaleEta F.1.2.2.1 measurable_snd ae_H_lt_top r
  have tx : Tendsto (fun m => tagClass (v m)) atTop (𝓝 ux) := by
    simpa only [hx, ux] using tendsto_scaleEta F.1.2.2.2.1 measurable_snd ae_H_lt_top r
  have ty : Tendsto (fun m => otherClass (v m)) atTop (𝓝 (uy + e)) := by
    simpa only [hy, uy, e] using
      (tendsto_scaleEta F.1.2.2.2.2 measurable_fst.snd ae_H_lt_top_pointed r).add het
  let p : LabH × LabK := (u₀, ux, uy + e)
  have hp : p ∈ labGraph.topologicalClosure :=
    labGraph.isClosed_topologicalClosure.mem_of_tendsto
      (show Tendsto (fun m => graphMap (v m)) atTop (𝓝 p) from ti.prodMk_nhds (tx.prodMk_nhds ty))
      (Eventually.of_forall fun m => labGraph.le_topologicalClosure ⟨v m, rfl⟩)
  let u := TaggedForm.ofGraph p hp
  have hu₀ : i u = u₀ := TaggedForm.i_ofGraph p hp
  have hux : tagDer u = ux := TaggedForm.tagDer_ofGraph p hp
  have huy : otherDer u = uy + e := TaggedForm.otherDer_ofGraph p hp
  refine ⟨u, e, ?_, ?_, ?_, ?_, MemLp.coeFn_toLp he, heb⟩
  · apply tendsto_form_of_components
    · simpa only [TaggedForm.i_coreEmbed, hu₀, v] using ti
    · simpa only [TaggedForm.tagDer_coreEmbed, hux, v] using tx
    · simpa only [TaggedForm.otherDer_coreEmbed, huy, v] using ty
  · rw [hu₀]
    exact scaleLimit_ae F.1.2.2.1 measurable_snd r
  · rw [hux]
    exact scaleLimit_ae F.1.2.2.2.1 measurable_snd r
  · rw [huy]
    filter_upwards [Lp.coeFn_add uy e, scaleLimit_ae F.1.2.2.2.2 measurable_fst.snd r] with q hq hs
    rw [hq, Pi.add_apply]
    exact congrArg (· + e q) hs


/-- The full-statistic multiplier vanishes outside the residual sublevel. -/
theorem etaLimit_eq_zero_of_not_le {r : ℝ} (hr : 0 < r) {ζ : Conf}
    (hζ : ¬ H ζ ≤ ENNReal.ofReal r) : etaLimit r ζ = 0 := by
  unfold etaLimit
  split
  · rename_i hfin
    apply χ_eq_zero
    apply (le_div_iff₀ hr).2
    rw [one_mul, ← ENNReal.toReal_ofReal hr.le]
    exact ENNReal.toReal_mono hfin.ne (le_of_lt (lt_of_not_ge hζ))
  · rfl

/-- Every bounded raw trial has a sequence of form-norm approximants whose
values vanish almost everywhere off the corresponding prescribed set `K n`. -/
theorem boundedCore_supported_cutoff_approximation (F : BoundedCore) :
    ∃ u : ℕ → FormSpace,
      (∀ n, u n ∈ ConfFormNest.supported Γ markedForm.incl (K n)) ∧
      Tendsto u atTop (𝓝 (boundedCoreEmbed F)) ∧
      ∀ᶠ n : ℕ in atTop, Tendsto (fun m => coreEmbed
        (cutoffCore F.1 m ((n : ℝ) + 1) (by positivity))) atTop (𝓝 (u n)) := by
  classical
  choose v e hm hval htag hother _ heb using fun n : ℕ => exists_cutoffLimit F (height_pos n)
  have he : Tendsto e atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hz : Tendsto (fun n => (2 * Cχ / Real.sqrt (height n)) * ‖value F.1‖) atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_def] using
        ((Real.tendsto_sqrt_atTop.comp tendsto_height).const_div_atTop (2 * Cχ)).mul_const
          ‖value F.1‖
    exact squeeze_zero (fun _ => norm_nonneg _) heb hz
  have hi : Tendsto (fun n => i (v n)) atTop (𝓝 (value F.1)) := by
    apply (tendsto_scaleLimit F.1.2.2.1 measurable_snd ae_H_lt_top).congr
    intro n
    apply Lp.ext
    filter_upwards [hval n, scaleLimit_ae F.1.2.2.1 measurable_snd (height n)] with q hv hs
    exact hs.trans hv.symm
  have hx : Tendsto (fun n => tagDer (v n)) atTop (𝓝 (tagClass F.1)) := by
    apply (tendsto_scaleLimit F.1.2.2.2.1 measurable_snd ae_H_lt_top).congr
    intro n
    apply Lp.ext
    filter_upwards [htag n, scaleLimit_ae F.1.2.2.2.1 measurable_snd (height n)] with q hv hs
    exact hs.trans hv.symm
  have hy : Tendsto (fun n => otherDer (v n)) atTop (𝓝 (otherClass F.1)) := by
    have ht := (tendsto_scaleLimit F.1.2.2.2.2 measurable_fst.snd ae_H_lt_top_pointed).add he
    rw [add_zero] at ht
    apply ht.congr
    intro n
    apply Lp.ext
    let s := scaleLimit F.1.2.2.2.2 measurable_fst.snd (height n)
    filter_upwards [hother n, Lp.coeFn_add s (e n),
      scaleLimit_ae F.1.2.2.2.2 measurable_fst.snd (height n)] with q hv hadd hs
    show (s + e n) q = otherDer (v n) q
    rw [hadd, Pi.add_apply, hs, hv]
  have hv : Tendsto v atTop (𝓝 (boundedCoreEmbed F)) := by
    apply tendsto_form_of_components
    · simpa only [boundedCoreEmbed, TaggedForm.i_coreEmbed] using hi
    · simpa only [boundedCoreEmbed, TaggedForm.tagDer_coreEmbed] using hx
    · simpa only [boundedCoreEmbed, TaggedForm.otherDer_coreEmbed] using hy
  obtain ⟨A, hA, hzero, _⟩ := labTensor_window F.1.2.1
  obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall (0 : ℂ)
  have hsupport : ∀ᶠ n in atTop, v n ∈ ConfFormNest.supported Γ markedForm.incl (K n) := by
    filter_upwards [tendsto_height.eventually (eventually_ge_atTop R)] with n hn
    change (⇑(i (v n))) =ᵐ[Γ.restrict (K n)ᶜ] 0
    filter_upwards [(hval n).filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (μ := Γ) (isCompact_K n).isClosed.measurableSet.compl] with q hq hnq
    rw [hq, Pi.zero_apply]
    by_cases htag : q.1 ∈ A
    · have hin : q.1 ∈ Metric.closedBall 0 (height n) :=
        Metric.closedBall_subset_closedBall hn (hR htag)
      have hbad : ¬ H q.2 ≤ ENNReal.ofReal (height n) := fun h => hnq ⟨hin, h⟩
      rw [etaLimit_eq_zero_of_not_le (height_pos n) hbad, zero_mul]
    · rw [hzero q htag, mul_zero]
  let u (n : ℕ) := if v n ∈ ConfFormNest.supported Γ markedForm.incl (K n) then v n else 0
  have huv : v =ᶠ[atTop] u := hsupport.mono fun _ hn => (ite_eq_left hn).symm
  refine ⟨u, fun n => ?_, hv.congr' huv, huv.mono fun n hn => ?_⟩
  · by_cases hn : v n ∈ ConfFormNest.supported Γ markedForm.incl (K n)
    · simpa only [u, ite_eq_left hn] using hn
    · simpa only [u, ite_eq_right hn] using
        (ConfFormNest.supported Γ markedForm.incl (K n)).zero_mem
  · rw [← hn]
    exact hm n

/-- Supported form-domain elements approximate every pointwise bounded raw trial. -/
theorem boundedCore_supported_approximation (F : BoundedCore) :
    ∃ u : ℕ → FormSpace,
      (∀ n, u n ∈ ConfFormNest.supported Γ markedForm.incl (K n)) ∧
      Tendsto u atTop (𝓝 (boundedCoreEmbed F)) := by
  obtain ⟨u, hs, ht, _⟩ := boundedCore_supported_cutoff_approximation F
  exact ⟨u, hs, ht⟩

/-- Q.1 for the pinned one-mark form, on the exact cutoff sets of C2-C. -/
theorem markedForm_compactNest :
    ConfQRAssembly.FormNest markedForm K ∧ ∀ n, IsCompact (K n) := by
  refine ⟨⟨monotone_K, fun n => (isCompact_K n).isClosed, ?_⟩, isCompact_K⟩
  let S : Set FormSpace := ⋃ n, (ConfFormNest.supported Γ markedForm.incl (K n) : Set FormSpace)
  have hsubset : range boundedCoreEmbed ⊆ closure S := by
    rintro _ ⟨F, rfl⟩
    obtain ⟨u, hs, ht⟩ := boundedCore_supported_approximation F
    exact isClosed_closure.mem_of_tendsto ht
      (Eventually.of_forall fun n => subset_closure (mem_iUnion.2 ⟨n, hs n⟩))
  exact fun u => closure_minimal hsubset isClosed_closure (denseRange_boundedCoreEmbed u)

end Ginibre.Dyn.TaggedNest
