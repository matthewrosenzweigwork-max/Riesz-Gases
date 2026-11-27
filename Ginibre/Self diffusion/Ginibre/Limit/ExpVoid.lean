import Ginibre.Limit.IsGin
import Ginibre.Limit.ExpBound
import Ginibre.Finite.Void
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Data.Set.PowersetCard

/-! # Exponential moments of spatial statistics and infinite-volume voids

We expand finite products over occurrences and bound their limit by the ordered factorial
series. All spatial statistics take values in the extended nonnegative reals. -/

namespace GinibreLimit.ExpVoid

open MeasureTheory Filter Set Topology
open Ginibre.Finite Ginibre.ConfSpace Ginibre.ConfSpace.Campbell
open scoped ENNReal

noncomputable section

private theorem exp_series (a : ℝ≥0∞) :
    (∑' k : ℕ, ((k.factorial : ℝ≥0∞)⁻¹ * a ^ k)) ≤ EReal.exp (a : EReal) := by
  by_cases ht : a = ⊤
  · simp [ht]
  have ha := a.toReal_nonneg
  have hs : HasSum (fun k : ℕ => a.toReal ^ k / (k.factorial : ℝ)) (Real.exp a.toReal) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hterm (k : ℕ) : (k.factorial : ℝ≥0∞)⁻¹ * a ^ k =
      ENNReal.ofReal (a.toReal ^ k / (k.factorial : ℝ)) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal ht, factorial_inv_eq, ← ENNReal.ofReal_pow ha,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable, hs.tsum_eq]
  conv_rhs => rw [← ENNReal.ofReal_toReal ht, EReal.coe_ennreal_ofReal, max_eq_left ha, EReal.exp_coe]

/-- Summing over all orderings counts each finite subset exactly k! times. -/
private theorem subset_mass_le {α : Type*} (g : α → ℝ≥0∞) (k : ℕ) :
    (∑' t : powersetCard α k, ∏ z ∈ t.val, g z) ≤
      (k.factorial : ℝ≥0∞)⁻¹ * ∑' e : Fin k ↪ α, ∏ i, g (e i) := by
  classical
  let order (t : powersetCard α k) : Fin k ≃ ↥t.val :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card ↥t.val = k)).symm
  let emb (p : powersetCard α k × Equiv.Perm (Fin k)) : Fin k ↪ α :=
    ((p.2.trans (order p.1)).toEmbedding).trans (Function.Embedding.subtype _)
  have hr (t : powersetCard α k) (σ : Equiv.Perm (Fin k)) :
      range (emb (t, σ)) = (↑t.val : Set α) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ((σ.trans (order t)) i).property
    · intro hz
      obtain ⟨i, hi⟩ := (σ.trans (order t)).surjective ⟨z, hz⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  have hinj : Function.Injective emb := by
    rintro ⟨s, σ⟩ ⟨t, τ⟩ he
    have hst : s = t := Subtype.ext (Finset.coe_injective (by rw [← hr s σ, ← hr t τ, he]))
    subst t
    congr 1
    apply Equiv.ext
    intro i
    apply (order s).injective
    apply Subtype.ext
    exact DFunLike.congr_fun he i
  have hp (t : powersetCard α k) (σ : Equiv.Perm (Fin k)) :
      (∏ i, g (emb (t, σ) i)) = ∏ z ∈ t.val, g z := by
    exact ((σ.trans (order t)).prod_comp (fun z => g z.val)).trans (Finset.prod_coe_sort _ _)
  have h := ENNReal.tsum_comp_le_tsum_of_injective hinj (fun e : Fin k ↪ α => ∏ i, g (e i))
  rw [ENNReal.tsum_prod'] at h
  simp_rw [hp, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul] at h
  rw [ENNReal.tsum_mul_left] at h
  calc
    _ = (k.factorial : ℝ≥0∞)⁻¹ * ((k.factorial : ℝ≥0∞) *
          ∑' t : powersetCard α k, ∏ z ∈ t.val, g z) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.factorial_pos k).ne')
        (ENNReal.natCast_ne_top _), one_mul]
    _ ≤ _ := mul_le_mul_right h _

private theorem exp_tsum_le {α : Type*} (f : α → ℝ) (h0 : ∀ z, 0 ≤ f z) :
    EReal.exp ((∑' z, ENNReal.ofReal (f z) : ℝ≥0∞) : EReal) ≤
      ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ *
        ∑' e : Fin k ↪ α, ∏ i, ENNReal.ofReal (Real.exp (f (e i)) - 1) := by
  classical
  let g z := ENNReal.ofReal (Real.exp (f z) - 1)
  have hlim := (ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal).continuousAt.tendsto.comp
    ((ENNReal.summable (f := fun z : α => ENNReal.ofReal (f z))).hasSum)
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro s
  change EReal.exp ((∑ z ∈ s, ENNReal.ofReal (f z) : ℝ≥0∞) : EReal) ≤ _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => h0 z), EReal.coe_ennreal_ofReal,
    max_eq_left (Finset.sum_nonneg fun z _ => h0 z), EReal.exp_coe, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun z _ => (Real.exp_pos _).le)]
  have he (z : α) : ENNReal.ofReal (Real.exp (f z)) = 1 + g z := by
    dsimp [g]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (sub_nonneg.mpr (Real.one_le_exp (h0 z)))]
    congr 1
    ring
  simp_rw [he]
  rw [Finset.prod_one_add]
  calc
    _ ≤ ∑' t : Finset α, ∏ z ∈ t, g z := ENNReal.sum_le_tsum _
    _ = ∑' k : ℕ, ∑' t : powersetCard α k, ∏ z ∈ t.val, g z := by
      rw [← ENNReal.tsum_sigma]
      exact (powersetCard.prodEquiv.tsum_eq (fun t : Finset α => ∏ z ∈ t, g z)).symm
    _ ≤ _ := ENNReal.tsum_le_tsum (subset_mass_le g)

/-- Exponential moment of any nonnegative measurable spatial weight for a law with the
Ginibre ordered factorial identities. The extended exponential also covers infinite integrals. -/
theorem exp_stat_le_of_isGin {P : ProbabilityMeasure Conf} (hP : IsGin P)
    {h : ℂ → ℝ} (hm : Measurable h) (h0 : ∀ z, 0 ≤ h z) :
    ∫⁻ ξ, EReal.exp ((∫⁻ z, ENNReal.ofReal (h z) ∂ξ.toMeasure) : EReal) ∂(P : Measure Conf) ≤
      EReal.exp ((ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z, expm1 h z : ℝ≥0∞) : EReal) := by
  let g := expm1 h
  let F (k : ℕ) (p : Fin k → ℂ) := ∏ i, g (p i)
  have hg : Measurable g := measurable_expm1 hm
  have hF (k : ℕ) : Measurable (F k) := Finset.measurable_prod _ fun i _ =>
    hg.comp (measurable_pi_apply i)
  let term (k : ℕ) (ξ : Conf) := ∑' e : Fin k ↪ Occ ξ, F k (tuple ξ e)
  have ht (k : ℕ) : Measurable (term k) :=
    measurable_occSum k (F := fun q => F k q.1) ((hF k).comp measurable_fst)
  have hk (k : ℕ) : ∫⁻ ξ, term k ξ ∂(P : Measure Conf) ≤
      (ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z, g z) ^ k := by
    rw [show (∫⁻ ξ, term k ξ ∂(P : Measure Conf)) = ∫⁻ p, F k p * ginibreDensity k p from
      isGin_iff_lintegral.mp hP k _ (hF k)]
    calc
      _ ≤ ∫⁻ p, (ENNReal.ofReal Real.pi⁻¹ ^ k) * F k p := lintegral_mono fun p => by
        rw [mul_comm]
        gcongr
        rw [← ENNReal.ofReal_pow (inv_nonneg.mpr Real.pi_pos.le)]
        exact ENNReal.ofReal_le_ofReal (det_Kinf_le k p).2
      _ = _ := by rw [lintegral_const_mul _ (hF k), mul_pow, ← lintegral_prod_pow g hg]
  have htm (k : ℕ) : Measurable (fun ξ => (k.factorial : ℝ≥0∞)⁻¹ * term k ξ) :=
    measurable_const.mul (ht k)
  calc
    _ ≤ ∫⁻ ξ, ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ * term k ξ ∂(P : Measure Conf) :=
      lintegral_mono fun ξ => by
        rw [lintegral_eq_tsum_occ]
        exact exp_tsum_le (fun z : Occ ξ => h z.1) (fun z => h0 z.1)
    _ = ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ * ∫⁻ ξ, term k ξ ∂(P : Measure Conf) := by
      rw [lintegral_tsum (fun k => (htm k).aemeasurable)]
      simp_rw [lintegral_const_mul _ (ht _)]
    _ ≤ _ := (ENNReal.tsum_le_tsum fun k => mul_le_mul_right (hk k) _).trans (exp_series _)

theorem exp_stat_ginInf {h : ℂ → ℝ} (hm : Measurable h) (h0 : ∀ z, 0 ≤ h z) :
    ∫⁻ ξ, EReal.exp ((∫⁻ z, ENNReal.ofReal (h z) ∂ξ.toMeasure) : EReal) ∂(ginInf : Measure Conf) ≤
      EReal.exp ((ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z, expm1 h z : ℝ≥0∞) : EReal) :=
  exp_stat_le_of_isGin ginInf_isGin hm h0

/-- The infinite diagonal is constant, so the diagonal and envelope exponents agree. -/
theorem exp_stat_ginInf_diag {h : ℂ → ℝ} (hm : Measurable h) (h0 : ∀ z, 0 ≤ h z) :
    ∫⁻ ξ, EReal.exp ((∫⁻ z, ENNReal.ofReal (h z) ∂ξ.toMeasure) : EReal) ∂(ginInf : Measure Conf) ≤
      EReal.exp ((∫⁻ z, ENNReal.ofReal (Kinf z z).re * expm1 h z) : EReal) := by
  simp_rw [Kinf_diag, Complex.ofReal_re, lintegral_const_mul _ (measurable_expm1 hm)]
  exact exp_stat_ginInf hm h0

/-- At finite rank Hadamard gives a spatially varying diagonal inside the exponential. -/
theorem exp_stat_finLaw_diag (N : ℕ) {h : ℂ → ℝ} (hm : Measurable h) (h0 : ∀ z, 0 ≤ h z) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (∑ j : Fin N, h (x j))) ∂finLaw N ≤
      EReal.exp ((∫⁻ z, ENNReal.ofReal (Kfin N z z).re * expm1 h z) : EReal) := by
  let w (z : ℂ) := ENNReal.ofReal (Kfin N z z).re * expm1 h z
  have hd : Measurable fun z : ℂ => ENNReal.ofReal (Kfin N z z).re := by
    simp_rw [Kfin_diag, Complex.ofReal_re]
    fun_prop
  have hw : Measurable w := hd.mul (measurable_expm1 hm)
  have hdiag (z : ℂ) : 0 ≤ (Kfin N z z).re := by
    rw [Void.Kfin_diag_re_eq]
    positivity
  rw [lintegral_congr (fun x => (prod_one_add_expm1 h0 x).symm), expand_prod N (measurable_expm1 hm)]
  apply le_trans _ (exp_series (∫⁻ z, w z))
  apply le_trans _ (ENNReal.sum_le_tsum (Finset.range (N + 1)))
  apply Finset.sum_le_sum
  intro k hk
  apply mul_le_mul_right
  rw [← lintegral_prod_pow w hw k]
  apply lintegral_mono
  intro p
  simp only [w, Finset.prod_mul_distrib]
  apply mul_le_mul_left
  have hkN := Finset.mem_range.mp hk
  rw [GaudinGeneral.rhoK_eq_det_Kfin, show k + (N - k) = N by omega,
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hdiag (p i))]
  exact ENNReal.ofReal_le_ofReal (Ginibre.Det.det_re_le_prod_diag_re _ (Kfin_posSemidef N k p)).2.2

/-- The diagonal bound in the finite exponential moment is at most the constant envelope. -/
theorem exp_diag_le_envelope (N : ℕ) {h : ℂ → ℝ} (hm : Measurable h) :
    EReal.exp ((∫⁻ z, ENNReal.ofReal (Kfin N z z).re * expm1 h z) : EReal) ≤
      EReal.exp ((ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z, expm1 h z : ℝ≥0∞) : EReal) := by
  apply EReal.expOrderIso.monotone
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
  rw [← lintegral_const_mul _ (measurable_expm1 hm)]
  exact lintegral_mono fun z => mul_le_mul_left (ENNReal.ofReal_le_ofReal (Kfin_diag_re_le N z)) _

/-- Uniform bound on configuration space for the finite laws and their weak limit. -/
theorem exp_stat_law (κ : Option ℕ) {h : ℂ → ℝ} (hm : Measurable h) (h0 : ∀ z, 0 ≤ h z) :
    ∫⁻ ξ, EReal.exp ((∫⁻ z, ENNReal.ofReal (h z) ∂ξ.toMeasure) : EReal) ∂(law κ : Measure Conf) ≤
      EReal.exp ((ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z, expm1 h z : ℝ≥0∞) : EReal) := by
  cases κ with
  | none => exact exp_stat_ginInf hm h0
  | some N =>
    have hmstat : Measurable fun ξ : Conf => EReal.exp ((∫⁻ z, ENNReal.ofReal (h z) ∂ξ.toMeasure) : EReal) :=
      EReal.measurable_exp.comp (continuous_coe_ennreal_ereal.measurable.comp
        ((Measure.measurable_lintegral hm.ennreal_ofReal).comp measurable_toMeasure))
    rw [law, gin_toMeasure, lintegral_map hmstat (measurable_ofTuple N)]
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) ((exp_stat_finLaw_diag N hm h0).trans
      (exp_diag_le_envelope N hm))
    simp only [ofTuple_toMeasure, Ginibre.Finite.conf]
    rw [lintegral_finsetSum_measure]
    simp only [lintegral_dirac, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => h0 (x j)),
      EReal.coe_ennreal_ofReal, max_eq_left (Finset.sum_nonneg fun j _ => h0 (x j)), EReal.exp_coe]

private theorem isOpen_void_compact {K : Set ℂ} (hK : IsCompact K) :
    IsOpen {ξ : Conf | ξ.toMeasure K = 0} := by
  refine isOpen_iff_mem_nhds.mpr fun ξ hξ => ?_
  change ξ.toMeasure K = 0 at hξ
  obtain ⟨U, hKU, hUo, hU1⟩ := K.exists_isOpen_lt_of_lt (μ := ξ.toMeasure) 1 (by simp [hξ])
  obtain ⟨f, h1, hzero, hI⟩ := exists_cc_between hK hUo hKU
  have hufin := (hU1.trans ENNReal.one_lt_top).ne
  have hs : ξ.stat f < 1 := (stat_le_measure ξ hUo.measurableSet hI hzero hufin).trans_lt
    (by simpa using (ENNReal.toReal_lt_toReal hufin ENNReal.one_ne_top).mpr hU1)
  filter_upwards [(continuous_stat f).continuousAt.eventually (gt_mem_nhds hs)] with η hη
  obtain ⟨n, hn⟩ := η.count_nat K hK.measurableSet hK.isBounded
  have hl := (measure_le_stat η hK hI h1).trans_lt hη
  rw [hn, ENNReal.toReal_natCast] at hl
  have : n < 1 := by exact_mod_cast hl
  change η.toMeasure K = 0
  simp [hn, show n = 0 by omega]

private theorem ginInf_void_compact {K : Set ℂ} (hK : IsCompact K) :
    (ginInf : Measure Conf) {ξ | ξ.toMeasure K = 0} ≤
      ENNReal.ofReal (Real.exp (-(Real.pi⁻¹ * (volume K).toReal))) := by
  have ho := isOpen_void_compact hK
  have hfin (N : ℕ) : (gin N : Measure Conf) {ξ | ξ.toMeasure K = 0} ≤
      ENNReal.ofReal (Real.exp (-∫ z in K, (Kfin N z z).re)) := by
    rw [gin_toMeasure, Measure.map_apply (measurable_ofTuple N) ho.measurableSet]
    convert Void.finLaw_voidSet_le N hK.measurableSet using 2
    ext x
    classical
    simp [Void.voidSet, ofTuple_toMeasure, conf_apply_eq_card x hK.measurableSet,
      Finset.filter_eq_empty_iff, Set.mem_pi]
  have hlim : Tendsto (fun N => ∫ z in K, (Kfin N z z).re) atTop
      (𝓝 (∫ _ : ℂ in K, Real.pi⁻¹)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => Real.pi⁻¹)
    · intro N
      simp_rw [Kfin_diag, Complex.ofReal_re]
      fun_prop
    · exact integrableOn_const hK.measure_lt_top.ne
    · intro N
      apply ae_of_all
      intro z
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (Kfin N z z).re by
        rw [Void.Kfin_diag_re_eq]; positivity)]
      exact Kfin_diag_re_le N z
    · apply ae_of_all
      intro z
      simpa only [Function.comp_def, Kinf_diag, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp (Kfin_tendsto z z)
  have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp hlim.neg)
  calc
    _ ≤ _ := ProbabilityMeasure.le_liminf_measure_open_of_tendsto unmarked_tendsto ho
    _ ≤ _ := Filter.liminf_le_liminf (Eventually.of_forall hfin)
    _ = _ := by simpa [Function.comp_def, measureReal_def, mul_comm] using he.liminf_eq

/-- Void probability for arbitrary bounded Borel windows, including windows with
positive-area boundary. Compact subsets suffice by inner regularity of planar area. -/
theorem ginInf_void_le {A : Set ℂ} (hA : MeasurableSet A) (hb : Bornology.IsBounded A) :
    (ginInf : Measure Conf) {ξ | ξ.toMeasure A = 0} ≤
      ENNReal.ofReal (Real.exp (-(Real.pi⁻¹ * (volume A).toReal))) := by
  have hε (ε : ℝ) (hpos : 0 < ε) : (ginInf : Measure Conf) {ξ | ξ.toMeasure A = 0} ≤
      ENNReal.ofReal (Real.exp (-(Real.pi⁻¹ * ((volume A).toReal - ε)))) := by
    obtain ⟨K, hKA, hK, hv⟩ := hA.exists_isCompact_lt_add (μ := volume) hb.measure_lt_top.ne
      (ENNReal.ofReal_pos.mpr hpos).ne'
    have hkr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hK.measure_lt_top.ne, ENNReal.ofReal_ne_top⟩) hv.le
    rw [ENNReal.toReal_add hK.measure_lt_top.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpos.le] at hkr
    calc
      _ ≤ (ginInf : Measure Conf) {ξ | ξ.toMeasure K = 0} := measure_mono fun ξ hξ =>
        le_antisymm ((measure_mono hKA).trans_eq hξ) bot_le
      _ ≤ _ := ginInf_void_compact hK
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr Real.pi_pos.le))))
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp
    (((tendsto_const_nhds (x := (volume A).toReal)).sub hid).const_mul Real.pi⁻¹).neg)
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (-(Real.pi⁻¹ * ((volume A).toReal - ε)))))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp (-(Real.pi⁻¹ * (volume A).toReal))))) := by
    simpa [Function.comp_def] using ht
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hpos => hε ε hpos)

/-- The equivalent kernel-diagonal formulation of the infinite-volume void estimate. -/
theorem ginInf_void_diag_le {A : Set ℂ} (hA : MeasurableSet A) (hb : Bornology.IsBounded A) :
    (ginInf : Measure Conf) {ξ | ξ.toMeasure A = 0} ≤
      ENNReal.ofReal (Real.exp (-∫ z in A, (Kinf z z).re)) := by
  simpa [Kinf_diag, measureReal_def, mul_comm] using ginInf_void_le hA hb

end
end GinibreLimit.ExpVoid
