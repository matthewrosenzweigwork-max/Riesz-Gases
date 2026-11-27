import Ginibre.Static.DS0

/-! Second-moment bounds for additive statistics under the reduced Ginibre Palm law. -/

namespace Ginibre.Static.DS0

open MeasureTheory Ginibre.ConfSpace Ginibre.ConfSpace.Campbell GinibrePalm
open scoped ENNReal

noncomputable section

private def offDiagonalEquiv (α : Type*) :
    (Fin 2 ↪ α) ≃ {p : α × α // p.1 ≠ p.2} where
  toFun e := ⟨(e 0, e 1), fun h => Fin.zero_ne_one (e.injective h)⟩
  invFun p :=
    ⟨![p.1.1, p.1.2], by
      intro i j h
      fin_cases i <;> fin_cases j
      · rfl
      · exact (p.2 h).elim
      · exact (p.2 h.symm).elim
      · rfl⟩
  left_inv e := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    apply Subtype.ext
    rfl

private theorem tsum_occ_sq_split (η : Conf) (u : ℂ → ℝ≥0∞) :
    (∑' z : Occ η, u z.1) ^ 2 =
      (∑' z : Occ η, u z.1 ^ 2) +
        ∑' i : Fin 2 ↪ Occ η, u (tuple η i 0) * u (tuple η i 1) := by
  classical
  rw [pow_two, ← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]
  let s : Set (Occ η × Occ η) := {p | p.1 = p.2}
  let e : (Fin 2 ↪ Occ η) ≃ ↥sᶜ := offDiagonalEquiv (Occ η)
  let f : Occ η × Occ η → ℝ≥0∞ := fun p => u p.1.1 * u p.2.1
  let d : Occ η ≃ s :=
    { toFun := fun z => ⟨(z, z), rfl⟩
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl p.2) }
  change ∑' p, f p = _
  calc
    (∑' p, f p) = ∑' p, (s.indicator f p + sᶜ.indicator f p) := by
      apply tsum_congr
      intro p
      by_cases hp : p ∈ s <;> simp [Set.indicator, hp]
    _ = (∑' p : s, f p) + ∑' p : (sᶜ : Set (Occ η × Occ η)), f p := by
      rw [ENNReal.tsum_add, ← tsum_subtype s f, ← tsum_subtype sᶜ f]
    _ = _ := by
      rw [← d.tsum_eq, ← e.tsum_eq]
      simp only [pow_two]
      rfl

/-- The one-point density bound for a measurable nonnegative test. -/
theorem lintegral_palmLaw_sum_le {u : ℂ → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ η, ∫⁻ z, u z ∂η.toMeasure ∂palmLaw) ≤
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z, u z := by
  rw [lintegral_palmLaw_sum hu, ← lintegral_const_mul _ hu]
  apply lintegral_mono
  intro z
  change u z * ENNReal.ofReal ((1 - Real.exp (-‖z‖ ^ 2)) / Real.pi) ≤
    ENNReal.ofReal Real.pi⁻¹ * u z
  rw [mul_comm (ENNReal.ofReal Real.pi⁻¹), ← PalmCorollary.rootedDensity_one (fun _ => z)]
  simpa only [pow_one] using mul_le_mul_of_nonneg_left
    (PalmCorollary.rootedDensity_le 1 (fun _ => z)) (zero_le : 0 ≤ u z)

private theorem lintegral_ordered_pair_le {u : ℂ → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ η, ∑' i : Fin 2 ↪ Occ η, u (tuple η i 0) * u (tuple η i 1) ∂palmLaw) ≤
      ENNReal.ofReal Real.pi⁻¹ ^ 2 * (∫⁻ z, u z) ^ 2 := by
  let F : (Fin 2 → ℂ) → ℝ≥0∞ := fun q => u (q 0) * u (q 1)
  have hF : Measurable F := (hu.comp (measurable_pi_apply 0)).mul
    (hu.comp (measurable_pi_apply 1))
  calc
    _ = ∫⁻ q, F q * PalmCorollary.rootedDensity 2 q :=
      PalmCorollary.lintegral_palmLaw_ordered 2 hF
    _ ≤ ∫⁻ q, F q * ENNReal.ofReal Real.pi⁻¹ ^ 2 := by
      refine lintegral_mono fun q => mul_le_mul_of_nonneg_left ?_ (zero_le : 0 ≤ F q)
      rw [← ENNReal.ofReal_pow (inv_nonneg.mpr Real.pi_pos.le)]
      exact PalmCorollary.rootedDensity_le 2 q
    _ = _ := by
      rw [lintegral_mul_const _ hF, mul_comm]
      congr 1
      let e := MeasurableEquiv.piFinTwo (fun _ => ℂ)
      have hm := volume_preserving_piFinTwo (fun _ => ℂ)
      calc
        (∫⁻ q, F q) = ∫⁻ p : ℂ × ℂ, u p.1 * u p.2 ∂(volume : Measure ℂ).prod volume :=
          hm.lintegral_comp_emb e.measurableEmbedding (fun p => u p.1 * u p.2)
        _ = _ := by rw [lintegral_prod_mul hu.aemeasurable hu.aemeasurable, pow_two]

/-- The second moment of a nonnegative additive statistic, with separate diagonal
    and ordered off-diagonal contributions. -/
theorem lintegral_palmLaw_sum_sq_le {u : ℂ → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ η, (∫⁻ z, u z ∂η.toMeasure) ^ 2 ∂palmLaw) ≤
      ENNReal.ofReal Real.pi⁻¹ * (∫⁻ z, u z ^ 2) +
        ENNReal.ofReal Real.pi⁻¹ ^ 2 * (∫⁻ z, u z) ^ 2 := by
  have hsplit (η : Conf) :
      (∫⁻ z, u z ∂η.toMeasure) ^ 2 =
        (∫⁻ z, u z ^ 2 ∂η.toMeasure) +
          ∑' i : Fin 2 ↪ Occ η, u (tuple η i 0) * u (tuple η i 1) := by
    simp only [lintegral_eq_tsum_occ]
    exact tsum_occ_sq_split η u
  have hm : Measurable fun η => ∑' i : Fin 2 ↪ Occ η,
      u (tuple η i 0) * u (tuple η i 1) := by
    apply measurable_occSum 2 (F := fun p => u (p.1 0) * u (p.1 1))
    exact (hu.comp ((measurable_pi_apply 0).comp measurable_fst)).mul
      (hu.comp ((measurable_pi_apply 1).comp measurable_fst))
  simp_rw [hsplit]
  rw [lintegral_add_left (measurable_lintegral_conf (hu.pow_const 2))]
  exact add_le_add (lintegral_palmLaw_sum_le (hu.pow_const 2)) (lintegral_ordered_pair_le hu)

section Bochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A strongly measurable test has a strongly measurable integral on configuration space. -/
theorem stronglyMeasurable_conf_integral {k : ℂ → E} (hk : StronglyMeasurable k) :
    StronglyMeasurable fun η : Conf => ∫ z, k z ∂η.toMeasure :=
  hk.integral_kernel (κ := confKernel)

/-- The additive-statistic bound for a signed or vector-valued test. The right side is
    the L² norm squared and the L¹ norm squared, with their respective density factors. -/
theorem lintegral_palmLaw_integral_enorm_sq_le {k : ℂ → E} (hk : StronglyMeasurable k) :
    (∫⁻ η : Conf, ‖∫ z, k z ∂η.toMeasure‖ₑ ^ 2 ∂palmLaw) ≤
      ENNReal.ofReal Real.pi⁻¹ * (∫⁻ z, ‖k z‖ₑ ^ 2) +
        ENNReal.ofReal Real.pi⁻¹ ^ 2 * (∫⁻ z, ‖k z‖ₑ) ^ 2 := by
  refine le_trans (lintegral_mono fun η => ?_) (lintegral_palmLaw_sum_sq_le hk.enorm)
  exact pow_le_pow_left' (enorm_integral_le_lintegral_enorm k) 2

/-- Lebesgue L¹ and L² tests give square-integrable additive statistics under the Palm law. -/
private theorem memLp_palmLaw_conf_integral_of_stronglyMeasurable {k : ℂ → E} (hk : StronglyMeasurable k)
    (h1 : Integrable k) (h2 : MemLp k 2 volume) :
    MemLp (fun η : Conf => ∫ z, k z ∂η.toMeasure) 2 palmLaw := by
  have hnorm (x : E) : ENNReal.ofReal (‖x‖ ^ 2) = ‖x‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hbase2 := ((memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).1 h2).lintegral_lt_top
  simp_rw [hnorm] at hbase2
  apply (memLp_two_iff_integrable_sq_norm (stronglyMeasurable_conf_integral hk).aestronglyMeasurable).2
  refine ⟨((stronglyMeasurable_conf_integral hk).norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  simp_rw [hnorm]
  refine (lintegral_palmLaw_integral_enorm_sq_le hk).trans_lt ?_
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbase2,
    ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      (ENNReal.pow_lt_top ((hasFiniteIntegral_iff_enorm).1 h1.hasFiniteIntegral))⟩

/-- A Lebesgue null set contains no particle of a Palm configuration almost surely. -/
private theorem ae_conf_ae_eq {F : Type*} {k l : ℂ → F} (heq : k =ᵐ[volume] l) :
    ∀ᵐ η : Conf ∂palmLaw, k =ᵐ[η.toMeasure] l := by
  obtain ⟨s, hs, hm, hvol⟩ := exists_measurable_superset_of_null (ae_iff.1 heq)
  have hcount := lintegral_palmLaw_sum_le (measurable_one.indicator hm)
  simp_rw [lintegral_indicator_one hm] at hcount
  rw [hvol, mul_zero] at hcount
  have hae := (lintegral_eq_zero_iff (measurable_count hm)).1 (nonpos_iff_eq_zero.1 hcount)
  filter_upwards [hae] with η hη
  exact ae_iff.2 (measure_mono_null hs hη)

/-- The L² result also holds for Lebesgue-a.e. representatives, because null spatial
    modifications are invisible to Palm counting measures almost surely. -/
theorem memLp_palmLaw_conf_integral {k : ℂ → E} (h1 : Integrable k)
    (h2 : MemLp k 2 volume) :
    MemLp (fun η : Conf => ∫ z, k z ∂η.toMeasure) 2 palmLaw := by
  have hm := h1.aestronglyMeasurable
  refine (memLp_palmLaw_conf_integral_of_stronglyMeasurable hm.stronglyMeasurable_mk
    (h1.congr hm.ae_eq_mk) (h2.ae_eq hm.ae_eq_mk)).ae_eq ?_
  filter_upwards [ae_conf_ae_eq hm.ae_eq_mk.symm] with η hη
  exact integral_congr_ae hη


/-- Real-valued form of the Palm second-moment bound for L¹ ∩ L² tests. -/
private theorem integral_palmLaw_integral_norm_sq_le_of_stronglyMeasurable
    {k : ℂ → E} (hk : StronglyMeasurable k)
    (h1 : Integrable k) (h2 : MemLp k 2 volume) :
    (∫ η : Conf, ‖∫ z, k z ∂η.toMeasure‖ ^ 2 ∂palmLaw) ≤
      Real.pi⁻¹ * (∫ z, ‖k z‖ ^ 2) +
        Real.pi⁻¹ ^ 2 * (∫ z, ‖k z‖) ^ 2 := by
  have hnorm (x : E) : ENNReal.ofReal (‖x‖ ^ 2) = ‖x‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hnonneg : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  have hs1 : 0 ≤ ∫ z, ‖k z‖ := integral_nonneg fun _ => norm_nonneg _
  have hs2 : 0 ≤ ∫ z, ‖k z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hlp := memLp_palmLaw_conf_integral h1 h2
  have hl := (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).1 hlp
  have hr := (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
  rw [ofReal_integral_eq_lintegral_ofReal hl (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.ofReal_add (mul_nonneg hnonneg hs2) (by positivity),
    ENNReal.ofReal_mul hnonneg, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow hnonneg, ENNReal.ofReal_pow hs1,
    ofReal_integral_eq_lintegral_ofReal hr (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ofReal_integral_norm_eq_lintegral_enorm h1]
  simp_rw [hnorm]
  exact lintegral_palmLaw_integral_enorm_sq_le hk


/-- The real second-moment estimate for every Lebesgue L¹ ∩ L² test. -/
theorem integral_palmLaw_integral_norm_sq_le {k : ℂ → E} (h1 : Integrable k)
    (h2 : MemLp k 2 volume) :
    (∫ η : Conf, ‖∫ z, k z ∂η.toMeasure‖ ^ 2 ∂palmLaw) ≤
      Real.pi⁻¹ * (∫ z, ‖k z‖ ^ 2) +
        Real.pi⁻¹ ^ 2 * (∫ z, ‖k z‖) ^ 2 := by
  have hm := h1.aestronglyMeasurable
  have heq := hm.ae_eq_mk
  have hstat : (fun η : Conf => ∫ z, k z ∂η.toMeasure) =ᵐ[palmLaw]
      fun η => ∫ z, hm.mk k z ∂η.toMeasure := by
    filter_upwards [ae_conf_ae_eq heq] with η hη
    exact integral_congr_ae hη
  have hstatSq := hstat.fun_comp (fun x => ‖x‖ ^ 2)
  have h1Eq := heq.fun_comp (fun x => ‖x‖)
  have h2Eq := heq.fun_comp (fun x => ‖x‖ ^ 2)
  simp only [Function.comp_def] at hstatSq h1Eq h2Eq
  rw [integral_congr_ae hstatSq, integral_congr_ae h2Eq, integral_congr_ae h1Eq]
  exact integral_palmLaw_integral_norm_sq_le_of_stronglyMeasurable hm.stronglyMeasurable_mk
    (h1.congr heq) (h2.ae_eq heq)

end Bochner

private theorem norm_gaussF_le (z : ℂ) :
    ‖gaussF z‖ ≤ (1 + 2 * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2) := by
  rw [gaussF, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact (Complex.abs_re_le_norm z).trans (by nlinarith [sq_nonneg (‖z‖ - 1 / 4)])

private theorem integrable_gaussEnvelope :
    Integrable (fun z : ℂ => (1 + 2 * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2)) := by
  have h := (integrable_radial 0 (b := 1) zero_lt_one).add
    ((integrable_radial 1 (b := 1) zero_lt_one).const_mul 2)
  convert h using 1
  ext z
  simp only [Nat.mul_zero, pow_zero, one_mul, neg_one_mul, Nat.mul_one, Pi.add_apply]
  ring

private theorem integrable_gaussEnvelope_sq :
    Integrable (fun z : ℂ => ((1 + 2 * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2)) ^ 2) := by
  have h := ((integrable_radial 0 (b := 2) (by norm_num)).add
    ((integrable_radial 1 (b := 2) (by norm_num)).const_mul 4)).add
    ((integrable_radial 2 (b := 2) (by norm_num)).const_mul 4)
  convert h using 1
  ext z
  have hexp : Real.exp (-‖z‖ ^ 2) ^ 2 = Real.exp (-(2 : ℝ) * ‖z‖ ^ 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, hexp]
  simp only [Nat.mul_zero, pow_zero, one_mul, Nat.mul_one, Pi.add_apply]
  norm_num
  ring

private theorem memLp_two_gauss_majorant {E : Type*} [NormedAddCommGroup E] {k : ℂ → E}
    (hk : Continuous k)
    (hb : ∀ z, ‖k z‖ ≤ (1 + 2 * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2)) :
    Integrable k ∧ MemLp k 2 volume := by
  refine ⟨integrable_gaussEnvelope.mono' hk.aestronglyMeasurable
      (Filter.Eventually.of_forall hb), ?_⟩
  apply (memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).2
  apply integrable_gaussEnvelope_sq.mono' (hk.norm.pow 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb z) 2

/-- The Gaussian trial's value is in L² of the reduced Palm law. -/
theorem gaussTrial_val_memLp : MemLp gaussTrial.val 2 palmLaw := by
  have hf : Continuous gaussF := by unfold gaussF; fun_prop
  obtain ⟨h1, h2⟩ := memLp_two_gauss_majorant hf norm_gaussF_le
  exact memLp_palmLaw_conf_integral h1 h2

/-- The Gaussian trial's translation coordinate is in L² of the reduced Palm law. -/
theorem gaussTrial_D_memLp : MemLp gaussTrial.D 2 palmLaw := by
  obtain ⟨h1, h2⟩ := memLp_two_gauss_majorant continuous_gaussH norm_gaussH_le
  exact memLp_palmLaw_conf_integral h1 h2

end

end Ginibre.Static.DS0
