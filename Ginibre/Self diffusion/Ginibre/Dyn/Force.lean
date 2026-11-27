import Ginibre.Static.GaussSecond

/-! Static additive statistics of the reduced Ginibre Palm law. -/

namespace Ginibre.Dyn.Force

open MeasureTheory Filter Set ComplexConjugate
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core Ginibre.Static
open GinibrePalm GinibrePalm.PalmCorollary Ginibre.Static.DS0 Ginibre.Static.GaussSecond
open scoped ENNReal Topology ProbabilityTheory

noncomputable section

/-- The plain and simple-guarded common translations have the same Palm derivative. -/
theorem kin_D_ae_eq_kinD_D (g : Conf → ℝ) :
    GinInst.kin.D g =ᵐ[palmLaw] kinD.D g := by
  filter_upwards [ae_palmLaw_simpleNoOrigin] with η hη
  simp [Kinematics.D, GinInst.kin, kinD, shiftD, hη.1]

/-- Additive statistic, integrated against the counting measure. -/
def statistic (f : ℂ → ℂ) (η : Conf) : ℂ := ∫ z, f z ∂η.toMeasure

/-- Strictly centered reciprocal cutoff. -/
def poleIntegrand (r : ℝ) (z : ℂ) : ℂ := (Metric.ball (0 : ℂ) r).indicator Inv.inv z

def poleCutoff (r : ℝ) : Conf → ℂ := statistic (poleIntegrand r)

theorem measurable_poleIntegrand (r : ℝ) : Measurable (poleIntegrand r) :=
  measurable_inv.indicator Metric.isOpen_ball.measurableSet

/-- All configurations have a finite list of occurrences in the cutoff disk. -/
theorem integrable_poleIntegrand (r : ℝ) (η : Conf) :
    Integrable (poleIntegrand r) η.toMeasure := by
  obtain ⟨N, w, hw, _⟩ := exists_tuple_restrict η Metric.isOpen_ball.measurableSet
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := r))
  unfold poleIntegrand
  rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet, IntegrableOn,
    hw, Ginibre.Finite.conf, integrable_finsetSum_measure]
  exact fun _ _ => integrable_dirac (by simp)

theorem measurable_poleCutoff (r : ℝ) : Measurable (poleCutoff r) :=
  ((measurable_poleIntegrand r).stronglyMeasurable.integral_kernel (κ := confKernel)).measurable

theorem poleCutoff_eq_tsum (r : ℝ) (η : Conf) :
    poleCutoff r η = ∑' o : Occ η, poleIntegrand r o.1 := by
  have hi := integrable_poleIntegrand r η
  rw [toMeasure_eq_sum] at hi
  change ∫ z, poleIntegrand r z ∂η.toMeasure = _
  rw [toMeasure_eq_sum, integral_sum_measure hi]
  simp [integral_dirac]

private def pairTest (f : ℂ → ℂ) (q : Fin 2 → ℂ) : ℝ := (f (q 0) * conj (f (q 1))).re

private theorem pointwise_moment {f : ℂ → ℂ} {η : Conf} (hi : Integrable f η.toMeasure) :
    ‖statistic f η‖ ^ 2 =
      (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂η.toMeasure).toReal +
      (∑' ι : Fin 2 ↪ Occ η, ENNReal.ofReal (pairTest f (tuple η ι))).toReal -
      (∑' ι : Fin 2 ↪ Occ η, ENNReal.ofReal (-pairTest f (tuple η ι))).toReal := by
  let v : Occ η → ℂ := fun o => f o.1
  have hfin : ∑' o : Occ η, (‖v o‖₊ : ℝ≥0∞) ≠ ⊤ := by
    have h := hi.2
    unfold HasFiniteIntegral at h
    rw [lintegral_eq_tsum_occ] at h
    exact h.ne
  have hv : Summable fun o => ‖v o‖ :=
    NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hfin)
  have hint : statistic f η = ∑' o, v o := by
    unfold statistic
    rw [toMeasure_eq_sum] at hi ⊢
    rw [integral_sum_measure hi]
    simp [integral_dirac, v]
  obtain ⟨s1, s2, he⟩ := norm_tsum_sq hv
  rw [hint, he, add_sub_assoc]
  congr 1
  · rw [lintegral_eq_tsum_occ, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) s1,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ => by positivity)]
  · exact tsum_eq_pos_sub_neg s2

private theorem measurable_pairTest {f : ℂ → ℂ} (hf : Measurable f) :
    Measurable (pairTest f) := by
  unfold pairTest
  fun_prop

private theorem moment_integrable_and_eq {f : ℂ → ℂ} (hf : Measurable f)
    (hi : ∀ η : Conf, Integrable f η.toMeasure)
    (hdiag : Integrable (fun z => ‖f z‖ ^ 2 * resInt z))
    (hpair : Integrable (fun q => pairTest f q * rho2 q)) :
    Integrable (fun η => ‖statistic f η‖ ^ 2) palmLaw ∧
      (∫ η, ‖statistic f η‖ ^ 2 ∂palmLaw) =
        (∫ z, ‖f z‖ ^ 2 * resInt z) + ∫ q, pairTest f q * rho2 q := by
  let D : Conf → ℝ≥0∞ := fun η => ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂η.toMeasure
  let P : Conf → ℝ≥0∞ := fun η => ∑' ι : Fin 2 ↪ Occ η, ENNReal.ofReal (pairTest f (tuple η ι))
  let N : Conf → ℝ≥0∞ := fun η => ∑' ι : Fin 2 ↪ Occ η, ENNReal.ofReal (-pairTest f (tuple η ι))
  have hd := ENNReal.measurable_ofReal.comp (hf.norm.pow_const 2)
  have hp := ENNReal.measurable_ofReal.comp (measurable_pairTest hf)
  have hn := ENNReal.measurable_ofReal.comp (measurable_pairTest hf).neg
  have mD : Measurable D := measurable_lintegral_conf hd
  have mP : Measurable P :=
    measurable_occSum 2 (F := fun y => ENNReal.ofReal (pairTest f y.1)) (hp.comp measurable_fst)
  have mN : Measurable N :=
    measurable_occSum 2 (F := fun y => ENNReal.ofReal (-pairTest f y.1)) (hn.comp measurable_fst)
  have lD : ∫⁻ η, D η ∂palmLaw = ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * resInt z) := by
    rw [show (∫⁻ η, D η ∂palmLaw) = _ from lintegral_palmLaw_sum hd]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    rfl
  have lP : ∫⁻ η, P η ∂palmLaw = ∫⁻ q, ENNReal.ofReal (pairTest f q * rho2 q) := by
    simp only [P]
    rw [show (∫⁻ η, ∑' ι : Fin 2 ↪ Occ η, ENNReal.ofReal (pairTest f (tuple η ι)) ∂palmLaw) = _ from
      lintegral_palmLaw_ordered 2 hp]
    exact lintegral_congr fun q => by
      simp only [Function.comp_apply]
      rw [rootedDensity_two, ← ENNReal.ofReal_mul' (rho2_nonneg q)]
  have lN : ∫⁻ η, N η ∂palmLaw = ∫⁻ q, ENNReal.ofReal (-(pairTest f q * rho2 q)) := by
    simp only [N]
    rw [show (∫⁻ η, ∑' ι : Fin 2 ↪ Occ η, ENNReal.ofReal (-pairTest f (tuple η ι)) ∂palmLaw) = _ from
      lintegral_palmLaw_ordered 2 hn]
    exact lintegral_congr fun q => by
      simp only [Function.comp_apply, Pi.neg_apply]
      rw [rootedDensity_two, ← ENNReal.ofReal_mul' (rho2_nonneg q), neg_mul]
  have fD : ∫⁻ η, D η ∂palmLaw ≠ ⊤ := by rw [lD]; exact hdiag.lintegral_lt_top.ne
  have fP : ∫⁻ η, P η ∂palmLaw ≠ ⊤ := by rw [lP]; exact hpair.lintegral_lt_top.ne
  have fN : ∫⁻ η, N η ∂palmLaw ≠ ⊤ := by rw [lN]; exact hpair.neg.lintegral_lt_top.ne
  have iD := integrable_toReal_of_lintegral_ne_top mD.aemeasurable fD
  have iP := integrable_toReal_of_lintegral_ne_top mP.aemeasurable fP
  have iN := integrable_toReal_of_lintegral_ne_top mN.aemeasurable fN
  have hη : (fun η => ‖statistic f η‖ ^ 2) =ᵐ[palmLaw]
      (fun η => (D η).toReal + (P η).toReal - (N η).toReal) :=
    Filter.Eventually.of_forall (fun η => pointwise_moment (hi η))
  refine ⟨((iD.add iP).sub iN).congr hη.symm, ?_⟩
  rw [integral_congr_ae hη]
  have hsub := integral_sub (iD.add iP) iN
  have hadd := integral_add iD iP
  simp only [Pi.add_apply] at hsub hadd
  rw [hsub, hadd,
    integral_toReal mD.aemeasurable (ae_lt_top mD fD),
    integral_toReal mP.aemeasurable (ae_lt_top mP fP),
    integral_toReal mN.aemeasurable (ae_lt_top mN fN), lD, lP, lN, add_sub_assoc,
    ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hpair,
    ← ofReal_integral_eq_lintegral_ofReal hdiag (Filter.Eventually.of_forall fun z =>
      mul_nonneg (sq_nonneg _) (resInt_nonneg z)),
    ENNReal.toReal_ofReal (integral_nonneg fun z => mul_nonneg (sq_nonneg _) (resInt_nonneg z))]

private theorem measurable_resInt : Measurable resInt := by
  unfold resInt
  fun_prop

private theorem integrable_pair_weight {f : ℂ → ℂ} (hf : Measurable f)
    (hfirst : Integrable (fun z => resInt z • f z)) {w : (Fin 2 → ℂ) → ℝ}
    (hw : Measurable w) (hbound : ∀ q, |w q| ≤ resInt (q 0) * resInt (q 1)) :
    Integrable (fun q => pairTest f q * w q) := by
  let v := fun z => resInt z • f z
  have hprod : Integrable (fun p : ℂ × ℂ => ‖v p.1‖ * ‖v p.2‖)
      ((volume : Measure ℂ).prod volume) :=
    hfirst.norm.mul_prod hfirst.norm
  have hb : Integrable (fun q : Fin 2 → ℂ => ‖v (q 0)‖ * ‖v (q 1)‖) := by
    exact (volume_preserving_finTwoArrow ℂ).integrable_comp_of_integrable hprod
  refine hb.mono ((measurable_pairTest hf).mul hw).aestronglyMeasurable ?_
  filter_upwards [] with q
  have hp : |pairTest f q| ≤ ‖f (q 0)‖ * ‖f (q 1)‖ := by
    unfold pairTest
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
  simp only [v, Real.norm_eq_abs, abs_mul, norm_smul,
    abs_of_nonneg (resInt_nonneg _), abs_of_nonneg (norm_nonneg _)]
  calc
    |pairTest f q| * |w q| ≤ (‖f (q 0)‖ * ‖f (q 1)‖) * (resInt (q 0) * resInt (q 1)) :=
      mul_le_mul hp (hbound q) (abs_nonneg _) (by positivity)
    _ = _ := by ring

private theorem measurable_rho2 : Measurable rho2 := by
  have h : rho2 = fun q => resInt (q 0) * resInt (q 1) -
      ‖Ginibre.Finite.Kinf (q 0) (q 1) -
        (↑(Real.pi⁻¹ * Real.exp (-‖q 0‖ ^ 2 / 2) * Real.exp (-‖q 1‖ ^ 2 / 2)) : ℂ)‖ ^ 2 := by
    funext q
    rw [rho2_eq, Kzero_eq]
  rw [h]
  unfold Ginibre.Finite.Kinf resInt
  fun_prop

private theorem integrable_pair_rho2 {f : ℂ → ℂ} (hf : Measurable f)
    (hfirst : Integrable (fun z => resInt z • f z)) :
    Integrable (fun q => pairTest f q * rho2 q) := by
  apply integrable_pair_weight hf hfirst measurable_rho2
  intro q
  rw [abs_of_nonneg (rho2_nonneg q), rho2_eq]
  exact sub_le_self _ (sq_nonneg _)

private theorem palm_snd_eq :
    GinibrePalmRot.palmMarked.map Prod.snd =
      (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (resInt z)) := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, withDensity_apply _ hs]
  rw [show Prod.snd ⁻¹' s = (univ : Set Conf) ×ˢ s by ext; simp]
  exact palmMarked_univ_prod hs

/-- The first moment of an integrable Palm additive statistic. -/
theorem integral_statistic {f : ℂ → ℂ} (hf : Measurable f)
    (hfirst : Integrable (fun z => resInt z • f z)) :
    (∫ η, statistic f η ∂palmLaw) = ∫ z, resInt z • f z := by
  have hm : Measurable (fun z => ENNReal.ofReal (resInt z)) :=
    ENNReal.measurable_ofReal.comp measurable_resInt
  have hi : Integrable f (GinibrePalmRot.palmMarked.map Prod.snd) := by
    rw [palm_snd_eq, integrable_withDensity_iff_integrable_smul' hm
      (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
    simpa [ENNReal.toReal_ofReal (resInt_nonneg _)] using hfirst
  have hi' := (integrable_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable).1 hi
  change (∫ η, ∫ z, (f ∘ Prod.snd) (η, z) ∂confKernel η ∂palmLaw) = _
  rw [← Measure.integral_compProd hi']
  change (∫ p : Conf × ℂ, f p.2 ∂GinibrePalmRot.palmMarked) = _
  rw [← integral_map measurable_snd.aemeasurable
    hf.aestronglyMeasurable, palm_snd_eq,
    integral_withDensity_eq_integral_toReal_smul hm (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (resInt_nonneg _)]

private theorem integral_pair_product {f : ℂ → ℂ}
    (hfirst : Integrable (fun z => resInt z • f z)) :
    (∫ q : Fin 2 → ℂ, pairTest f q * (resInt (q 0) * resInt (q 1))) =
      ‖∫ z, resInt z • f z‖ ^ 2 := by
  let v : ℂ → ℂ := fun z => resInt z • f z
  have hv : Integrable v := hfirst
  have hv' : Integrable (fun z => conj (v z)) :=
    hv.mono (Complex.conjLIE.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => by rw [Complex.norm_conj])
  rw [← (volume_preserving_finTwoArrow ℂ).symm.integral_comp'
    (fun q : Fin 2 → ℂ => pairTest f q * (resInt (q 0) * resInt (q 1)))]
  have hpoint (p : ℂ × ℂ) :
      pairTest f (MeasurableEquiv.finTwoArrow.symm p) * (resInt p.1 * resInt p.2) =
        (v p.1 * conj (v p.2)).re := by
    simp [pairTest, v, MeasurableEquiv.finTwoArrow_symm_apply, Complex.real_smul,
      map_mul, Complex.mul_re, Complex.mul_im]
    ring
  change (∫ p : ℂ × ℂ, pairTest f (MeasurableEquiv.finTwoArrow.symm p) *
    (resInt ((MeasurableEquiv.finTwoArrow.symm p) 0) *
      resInt ((MeasurableEquiv.finTwoArrow.symm p) 1)) ∂(volume : Measure ℂ).prod volume) = _
  have hfun : (fun p : ℂ × ℂ => pairTest f (MeasurableEquiv.finTwoArrow.symm p) *
      (resInt ((MeasurableEquiv.finTwoArrow.symm p) 0) *
        resInt ((MeasurableEquiv.finTwoArrow.symm p) 1))) =
        fun p => Complex.reCLM (v p.1 * conj (v p.2)) := by
    funext p
    exact hpoint p
  rw [hfun, Complex.reCLM.integral_comp_comm (hv.mul_prod hv'),
    integral_prod_mul v (fun z => conj (v z))]
  rw [integral_conj, Complex.mul_conj, Complex.reCLM_apply, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- Centered variance written with the reduced Palm projection kernel. -/
theorem palm_projectionVariance {f : ℂ → ℂ} (hf : Measurable f)
    (hi : ∀ η : Conf, Integrable f η.toMeasure)
    (hfirst : Integrable (fun z => resInt z • f z))
    (hdiag : Integrable (fun z => ‖f z‖ ^ 2 * resInt z)) :
    (∫ η, ‖statistic f η‖ ^ 2 ∂palmLaw) - ‖∫ η, statistic f η ∂palmLaw‖ ^ 2 =
      (∫ z, ‖f z‖ ^ 2 * resInt z) -
        ∫ q : Fin 2 → ℂ, (f (q 0) * conj (f (q 1))).re * ‖Kzero (q 0) (q 1)‖ ^ 2 := by
  have hp : Integrable (fun q : Fin 2 → ℂ => pairTest f q * (resInt (q 0) * resInt (q 1))) := by
    refine integrable_pair_weight hf hfirst ?_ ?_
    · exact (measurable_resInt.comp (measurable_pi_apply 0)).mul
        (measurable_resInt.comp (measurable_pi_apply 1))
    · intro q
      rw [abs_of_nonneg (mul_nonneg (resInt_nonneg _) (resInt_nonneg _))]
  have hr := integrable_pair_rho2 hf hfirst
  have hs : (fun q : Fin 2 → ℂ => pairTest f q * ‖Kzero (q 0) (q 1)‖ ^ 2) =
      fun q => pairTest f q * (resInt (q 0) * resInt (q 1)) - pairTest f q * rho2 q := by
    funext q
    rw [rho2_eq]
    ring
  change _ = _ - ∫ q, pairTest f q * ‖Kzero (q 0) (q 1)‖ ^ 2
  rw [(moment_integrable_and_eq hf hi hdiag hr).2, integral_statistic hf hfirst, hs,
    integral_sub hp hr, integral_pair_product hfirst]
  ring

private theorem resInt_le_norm_sq (z : ℂ) : resInt z ≤ ‖z‖ ^ 2 / Real.pi := by
  unfold resInt
  apply (div_le_div_iff_of_pos_right Real.pi_pos).2
  linarith [Real.add_one_le_exp (-‖z‖ ^ 2)]

private theorem integrable_of_ball_bound {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {v : ℂ → E}
    (hv : Measurable v) {r C : ℝ} (hz : ∀ z ∉ Metric.ball (0 : ℂ) r, v z = 0)
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖v z‖ ≤ C) :
    Integrable v := by
  let B := Metric.ball (0 : ℂ) r
  have hm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB : B.indicator v = v := by
    funext z
    by_cases h : z ∈ B
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hz z h]
  rw [← hB, integrable_indicator_iff hm]
  exact Measure.integrableOn_of_bounded (measure_ball_lt_top.ne) hv.aestronglyMeasurable
    ((ae_restrict_mem hm).mono hb)

private theorem pole_weighted_first (r : ℝ) :
    Integrable (fun z => resInt z • poleIntegrand r z) := by
  have hmeas := measurable_resInt.smul (measurable_poleIntegrand r)
  apply integrable_of_ball_bound hmeas (r := r) (C := max r 0 / Real.pi)
  · intro z hz
    simp [poleIntegrand, indicator_of_notMem hz]
  · intro z hz
    change ‖resInt z • poleIntegrand r z‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (resInt_nonneg _), poleIntegrand, indicator_of_mem hz, norm_inv]
    by_cases h : z = 0
    · simp [h]
      positivity
    · have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr h
      calc
        _ ≤ (‖z‖ ^ 2 / Real.pi) * ‖z‖⁻¹ :=
          mul_le_mul_of_nonneg_right (resInt_le_norm_sq z) (inv_nonneg.mpr (norm_nonneg _))
        _ = ‖z‖ / Real.pi := by field_simp
        _ ≤ max r 0 / Real.pi := by
          have hh : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
          gcongr
          exact hh.le.trans (le_max_left _ _)

private theorem pole_weighted_diag (r : ℝ) :
    Integrable (fun z => ‖poleIntegrand r z‖ ^ 2 * resInt z) := by
  have hmeas := ((measurable_poleIntegrand r).norm.pow_const 2).mul measurable_resInt
  apply integrable_of_ball_bound hmeas (r := r) (C := Real.pi⁻¹)
  · intro z hz
    simp [poleIntegrand, indicator_of_notMem hz]
  · intro z hz
    change ‖‖poleIntegrand r z‖ ^ 2 * resInt z‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (resInt_nonneg _)),
      poleIntegrand, indicator_of_mem hz, norm_inv]
    by_cases h : z = 0
    · simp [h, Real.pi_pos.le]
    · have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h
      calc
        _ ≤ ‖z‖⁻¹ ^ 2 * (‖z‖ ^ 2 / Real.pi) :=
          mul_le_mul_of_nonneg_left (resInt_le_norm_sq z) (sq_nonneg _)
        _ = Real.pi⁻¹ := by field_simp

/-- Each centered reciprocal cutoff is square integrable under the reduced Palm law. -/
theorem pole_memLp (r : ℝ) : MemLp (poleCutoff r) 2 palmLaw := by
  apply (memLp_two_iff_integrable_sq_norm (measurable_poleCutoff r).aestronglyMeasurable).2
  exact (moment_integrable_and_eq (measurable_poleIntegrand r) (integrable_poleIntegrand r)
    (pole_weighted_diag r) (integrable_pair_rho2 (measurable_poleIntegrand r) (pole_weighted_first r))).1

def poleCutoffLp (r : ℝ) : Lp ℂ 2 palmLaw := (pole_memLp r).toLp (poleCutoff r)

/-- All centered reciprocal cutoffs have zero mean. -/
theorem poleCutoff_mean (r : ℝ) : (∫ η, poleCutoff r η ∂palmLaw) = 0 := by
  unfold poleCutoff
  rw [integral_statistic (measurable_poleIntegrand r) (pole_weighted_first r)]
  let v : ℂ → ℂ := fun z => resInt z • poleIntegrand r z
  have he (z : ℂ) : v (-z) = -v z := by
    have h (w : ℂ) : w ∈ Metric.ball (0 : ℂ) r ↔ ‖w‖ < r := by
      simp [Metric.mem_ball, dist_zero_right]
    by_cases hz : ‖z‖ < r <;> simp [v, resInt, poleIntegrand, h, hz]
  have hm := (Measure.measurePreserving_neg (volume : Measure ℂ)).integral_comp
    measurableEmbedding_neg v
  change (∫ z, v (-z)) = ∫ z, v z at hm
  simp_rw [he, integral_neg] at hm
  change (∫ z, v z) = 0
  linear_combination -(1 / 2 : ℂ) * hm

/-- The ordinary integral expression for the squared norm of an L² class. -/
theorem norm_toLp_sq_eq_integral {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : Conf → F} (hg : MemLp g 2 palmLaw) :
    ‖hg.toLp g‖ ^ 2 = ∫ η, ‖g η‖ ^ 2 ∂palmLaw := by
  rw [@norm_sq_eq_re_inner ℝ _ _ _ _ (hg.toLp g), L2.inner_def]
  simp only [RCLike.re_to_real, real_inner_self_eq_norm_sq]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with η hη
  rw [hη]

/-- The cutoff second moment expressed by the two rooted factorial densities. -/
theorem poleCutoff_norm_sq (r : ℝ) :
    ‖poleCutoffLp r‖ ^ 2 = (∫ z, ‖poleIntegrand r z‖ ^ 2 * resInt z) -
      ∫ q : Fin 2 → ℂ,
        (poleIntegrand r (q 0) * conj (poleIntegrand r (q 1))).re * ‖Kzero (q 0) (q 1)‖ ^ 2 := by
  rw [poleCutoffLp, norm_toLp_sq_eq_integral]
  have h := palm_projectionVariance (measurable_poleIntegrand r) (integrable_poleIntegrand r)
    (pole_weighted_first r) (pole_weighted_diag r)
  change (∫ η, ‖poleCutoff r η‖ ^ 2 ∂palmLaw) - ‖∫ η, poleCutoff r η ∂palmLaw‖ ^ 2 = _ at h
  simpa [poleCutoff_mean] using h

open GinibrePalmRot in
/-- A quarter turn multiplies the reciprocal statistic by \(-i\). -/
theorem poleCutoff_quarter (r : ℝ) (η : Conf) :
    poleCutoff r (rotConf quarter η) = (-Complex.I) * poleCutoff r η := by
  change (∫ z, poleIntegrand r z ∂η.toMeasure.map (rotIso quarter)) = _
  unfold poleCutoff statistic
  rw [integral_map (rotIso quarter).continuous.measurable.aemeasurable
    (measurable_poleIntegrand r).aestronglyMeasurable]
  have h (z : ℂ) : poleIntegrand r (rotIso quarter z) = (-Complex.I) * poleIntegrand r z := by
    rw [rotIso_apply]
    change poleIntegrand r (Complex.I * z) = _
    have hI : Complex.I⁻¹ = -Complex.I := Complex.inv_I
    by_cases hz : ‖z‖ < r <;>
      simp [poleIntegrand, Metric.mem_ball, dist_zero_right, hz, hI, mul_comm]
  simp_rw [h]
  exact integral_const_mul _ _

/-- The planar drift representative associated with a reciprocal-pole L² class. -/
def forceOfLp (S : Lp ℂ 2 palmLaw) (η : Conf) : ℂ := -conj (S η)

theorem forceOfLp_memLp (S : Lp ℂ 2 palmLaw) : MemLp (forceOfLp S) 2 palmLaw := by
  exact (Complex.conjCLE.toContinuousLinearMap.comp_memLp S).neg

/-- Directional component of the drift representative. -/
def forceDirOfLp (S : Lp ℂ 2 palmLaw) (e : ℂ) (η : Conf) : ℝ :=
  inner ℝ e (forceOfLp S η)

theorem forceDirOfLp_memLp (S : Lp ℂ 2 palmLaw) (e : ℂ) :
    MemLp (forceDirOfLp S e) 2 palmLaw :=
  ((InnerProductSpace.toDual ℝ ℂ) e).comp_memLp' (forceOfLp_memLp S)

/-- Angular orthogonality survives arbitrary radial restrictions of the Gaussian moment. -/
theorem integral_monoF_radial_ne (a b : ℕ) {c : ℝ} (hc : 0 < c)
    {B : Set ℝ} (hB : MeasurableSet B) (hab : a ≠ b) :
    (∫ z : ℂ in (fun z : ℂ => ‖z‖) ⁻¹' B, monoF a b c z) = 0 := by
  set θ : ℝ := Real.pi / ((a : ℝ) - b)
  have hd : ((a : ℝ) - b) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab)
  let u : Circle := Circle.exp θ
  have hu : (u : ℂ) ^ a * conj (u : ℂ) ^ b = -1 := by
    simp only [u, Circle.coe_exp]
    rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have he : (a : ℂ) * (θ * Complex.I) + (b : ℂ) * conj ((θ : ℂ) * Complex.I) =
        Real.pi * Complex.I := by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      have ht : (θ : ℂ) * ((a : ℂ) - b) = Real.pi := by
        simp only [θ]
        push_cast
        field_simp [show ((a : ℂ) - b) ≠ 0 by exact_mod_cast hd]
      linear_combination Complex.I * ht
    rw [he, Complex.exp_pi_mul_I]
  let A : Set ℂ := (fun z : ℂ => ‖z‖) ⁻¹' B
  let v := A.indicator (monoF a b c)
  have hm : MeasurableSet A := continuous_norm.measurable hB
  have hv : Integrable v := (integrable_monoF a b hc).indicator hm
  have hn (z : ℂ) : v (rotation u z) = -v z := by
    have hnorm : ‖rotation u z‖ = ‖z‖ := by simp [rotation_apply]
    by_cases hz : z ∈ A
    · have hz' : rotation u z ∈ A := by simpa [A, hnorm] using hz
      change A.indicator (monoF a b c) (rotation u z) = -A.indicator (monoF a b c) z
      rw [indicator_of_mem hz', indicator_of_mem hz, rotation_apply, monoF_rot, hu, neg_one_mul]
    · have hz' : rotation u z ∉ A := by simpa [A, hnorm] using hz
      rw [show v (rotation u z) = 0 from indicator_of_notMem hz' _,
        show v z = 0 from indicator_of_notMem hz _, neg_zero]
  have heq := (rotation u).measurePreserving.integral_comp
    (rotation u).toHomeomorph.measurableEmbedding v
  simp_rw [hn, integral_neg] at heq
  change (∫ z in A, monoF a b c z) = 0
  rw [← integral_indicator hm]
  change (∫ z, v z) = 0
  linear_combination -(1 / 2 : ℂ) * heq

/-- Completeness step for the reciprocal cutoffs, once the quantitative tail bound is available. -/
theorem exists_poleLimitLp_of_rate
    (hRate : ∀ {r u : ℝ}, 0 < r → r ≤ u →
      ‖poleCutoffLp u - poleCutoffLp r‖ ^ 2 ≤
        Real.exp (-r ^ 2) + Real.sqrt 2 / r + Real.sqrt 2 / u) :
    ∃! S : Lp ℂ 2 palmLaw, Tendsto poleCutoffLp atTop (𝓝 S) := by
  have hT : Tendsto (fun r : ℝ => Real.exp (-r ^ 2) + Real.sqrt 2 / r + Real.sqrt 2 / r)
      atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_pow_atTop (α := ℝ) (by decide : (2 : ℕ) ≠ 0))
    have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
    simpa [Function.comp_def, div_eq_mul_inv] using (he.add (hi.const_mul (Real.sqrt 2))).add
      (hi.const_mul (Real.sqrt 2))
  have hc : Cauchy (Filter.map poleCutoffLp atTop) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    have hh : ∀ᶠ r : ℝ in atTop,
        Real.exp (-r ^ 2) + Real.sqrt 2 / r + Real.sqrt 2 / r < ε ^ 2 :=
      hT.eventually (gt_mem_nhds (sq_pos_of_pos hε))
    obtain ⟨R, hR⟩ := eventually_atTop.1 hh
    let A := Set.Ici (max 1 R)
    refine ⟨poleCutoffLp '' A, ?_, ?_⟩
    · exact Filter.mem_map.mpr (Filter.mem_of_superset (Ici_mem_atTop _) (subset_preimage_image _ _))
    · rintro x ⟨r, hr, rfl⟩ y ⟨u, hu, rfl⟩
      have hd {r u : ℝ} (hr : r ∈ A) (hru : r ≤ u) :
          dist (poleCutoffLp u) (poleCutoffLp r) < ε := by
        have hrp : 0 < r := zero_lt_one.trans_le ((le_max_left 1 R).trans hr)
        have hdiv : Real.sqrt 2 / u ≤ Real.sqrt 2 / r :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hrp hru
        rw [dist_eq_norm]
        have h := (hRate hrp hru).trans_lt
          ((add_le_add_right hdiv _).trans_lt (hR r ((le_max_right 1 R).trans hr)))
        nlinarith [norm_nonneg (poleCutoffLp u - poleCutoffLp r)]
      rcases le_total r u with h | h
      · rw [dist_comm]
        exact hd hr h
      · exact hd hu h
  obtain ⟨S, hS⟩ := cauchy_map_iff_exists_tendsto.1 hc
  exact ⟨S, hS, fun _ h => tendsto_nhds_unique h hS⟩

open Ginibre.Finite Ginibre.Finite.Gaudin in
/-- The reduced Palm kernel is the Gaussian orbital series with the constant orbital omitted. -/
theorem hasSum_Kzero_orbitals (z w : ℂ) :
    HasSum (fun n : ℕ => phi (n + 1) z * conj (phi (n + 1) w)) (Kzero z w) := by
  let c : ℂ := ↑(Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (-‖w‖ ^ 2 / 2))
  have hk : Kzero z w = c * (Complex.exp (z * conj w) - 1) := by
    rw [Kzero_eq, Kinf]
    unfold c
    push_cast
    ring
  rw [hk]
  simpa only [Ginibre.Finite.phi_mul_conj] using
    (hasSum_exp_sub_one (z * conj w)).mul_left c

open Ginibre.Finite in
private def palmKernelPartial (N : ℕ) (z w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range N, phi (j + 1) z * conj (phi (j + 1) w)

open Ginibre.Finite in
private theorem orbital_diag_hasSum (z : ℂ) :
    HasSum (fun j : ℕ => ‖phi (j + 1) z‖ ^ 2) (resInt z) := by
  have h := Complex.hasSum_re (hasSum_Kzero_orbitals z z)
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Kzero_diag, resInt, div_eq_mul_inv, mul_comm] using h

open Ginibre.Finite in
private theorem orbital_diag_sum_le (N : ℕ) (z : ℂ) :
    (∑ j ∈ Finset.range N, ‖phi (j + 1) z‖ ^ 2) ≤ resInt z := by
  rw [← (orbital_diag_hasSum z).tsum_eq]
  exact (orbital_diag_hasSum z).summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)

open Ginibre.Finite in
private theorem palmKernelPartial_sq_le (N : ℕ) (z w : ℂ) :
    ‖palmKernelPartial N z w‖ ^ 2 ≤ resInt z * resInt w := by
  have h : ‖palmKernelPartial N z w‖ ≤
      ∑ j ∈ Finset.range N, ‖phi (j + 1) z‖ * ‖phi (j + 1) w‖ := by
    unfold palmKernelPartial
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [norm_mul, Complex.norm_conj]
  calc
    _ ≤ (∑ j ∈ Finset.range N, ‖phi (j + 1) z‖ * ‖phi (j + 1) w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h _
    _ ≤ (∑ j ∈ Finset.range N, ‖phi (j + 1) z‖ ^ 2) *
        (∑ j ∈ Finset.range N, ‖phi (j + 1) w‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq ..
    _ ≤ _ := mul_le_mul (orbital_diag_sum_le N z) (orbital_diag_sum_le N w)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (resInt_nonneg _)

open Ginibre.Finite in
/-- Matrix coefficient of multiplication by a test between occupied Palm orbitals. -/
def orbitalTest (f : ℂ → ℂ) (j k : ℕ) (z : ℂ) : ℂ :=
  f z * phi (j + 1) z * conj (phi (k + 1) z)

open Ginibre.Finite in
private theorem integrable_orbitalTest {f : ℂ → ℂ} (hf : Measurable f)
    (hfirst : Integrable (fun z => resInt z • f z)) (j k : ℕ) :
    Integrable (orbitalTest f j k) := by
  apply hfirst.mono (by
    have hm (m : ℕ) : Measurable (phi m) := by unfold phi; fun_prop
    unfold orbitalTest
    exact ((hf.mul (hm _)).mul (Complex.continuous_conj.measurable.comp (hm _))).aestronglyMeasurable)
  filter_upwards [] with z
  have h (m : ℕ) : ‖phi (m + 1) z‖ ^ 2 ≤ resInt z := by
    rw [← (orbital_diag_hasSum z).tsum_eq]
    exact (orbital_diag_hasSum z).summable.le_tsum m (fun i _ => sq_nonneg _)
  have hp : ‖phi (j + 1) z‖ * ‖phi (k + 1) z‖ ≤ resInt z := by
    nlinarith [sq_nonneg (‖phi (j + 1) z‖ - ‖phi (k + 1) z‖), h j, h k]
  simp only [orbitalTest, norm_mul, Complex.norm_conj, norm_smul,
    Real.norm_of_nonneg (resInt_nonneg _)]
  calc
    _ = ‖f z‖ * (‖phi (j + 1) z‖ * ‖phi (k + 1) z‖) := by ring
    _ ≤ ‖f z‖ * resInt z := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = _ := mul_comm _ _

private theorem integral_re_conj_product {v : ℂ → ℂ} (hv : Integrable v) :
    (∫ p : ℂ × ℂ, (v p.1 * conj (v p.2)).re ∂(volume : Measure ℂ).prod volume) =
      ‖∫ z, v z‖ ^ 2 := by
  have hv' : Integrable (fun z => conj (v z)) :=
    hv.mono (Complex.conjLIE.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => by rw [Complex.norm_conj])
  change (∫ p : ℂ × ℂ, Complex.reCLM (v p.1 * conj (v p.2)) ∂(volume : Measure ℂ).prod volume) = _
  rw [Complex.reCLM.integral_comp_comm (hv.mul_prod hv'), integral_prod_mul v (fun z => conj (v z)),
    integral_conj, Complex.mul_conj, Complex.reCLM_apply, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

open Ginibre.Finite in
private theorem partial_cross_eq (N : ℕ) (f : ℂ → ℂ) (z w : ℂ) :
    (f z * conj (f w)).re * ‖palmKernelPartial N z w‖ ^ 2 =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (orbitalTest f j k z * conj (orbitalTest f j k w)).re := by
  let L (j : ℕ) := phi (j + 1) z * conj (phi (j + 1) w)
  let K := ∑ j ∈ Finset.range N, L j
  change _ * ‖K‖ ^ 2 = _
  have hx : (↑(‖K‖ ^ 2) : ℂ) = K * conj K := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    _ = (f z * conj (f w) * (↑(‖K‖ ^ 2) : ℂ)).re := by
      have hr (a : ℂ) (x : ℝ) : (a * (x : ℂ)).re = a.re * x := by simp [Complex.mul_re]
      rw [hr]
    _ = _ := by
      rw [hx]
      unfold K
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      unfold L orbitalTest
      simp only [map_mul, Complex.conj_conj]
      congr 1
      ring

/-- The covariance correction is the limit of the squared finite sections of the
multiplication matrix in the occupied Palm orbitals. -/
theorem tendsto_palm_orbitalMoment {f : ℂ → ℂ} (hf : Measurable f)
    (hfirst : Integrable (fun z => resInt z • f z)) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      ‖∫ z, orbitalTest f j k z‖ ^ 2) atTop
      (𝓝 (∫ p : ℂ × ℂ, (f p.1 * conj (f p.2)).re * ‖Kzero p.1 p.2‖ ^ 2
        ∂(volume : Measure ℂ).prod volume)) := by
  let F (N : ℕ) (p : ℂ × ℂ) := (f p.1 * conj (f p.2)).re * ‖palmKernelPartial N p.1 p.2‖ ^ 2
  let B (p : ℂ × ℂ) := ‖resInt p.1 • f p.1‖ * ‖resInt p.2 • f p.2‖
  let μ := (volume : Measure ℂ).prod (volume : Measure ℂ)
  have hprod (j k : ℕ) :
      Integrable (fun p : ℂ × ℂ => (orbitalTest f j k p.1 * conj (orbitalTest f j k p.2)).re) μ := by
    have hv := integrable_orbitalTest hf hfirst j k
    have hc : Integrable (fun z => conj (orbitalTest f j k z)) :=
      hv.mono (Complex.conjLIE.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => by rw [Complex.norm_conj])
    exact Complex.reCLM.integrable_comp (hv.mul_prod hc)
  have hsplit (N : ℕ) :
      F N = fun p => ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (orbitalTest f j k p.1 * conj (orbitalTest f j k p.2)).re := by
    funext p
    exact partial_cross_eq N f p.1 p.2
  have hI (N : ℕ) : ∫ p, F N p ∂μ =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ‖∫ z, orbitalTest f j k z‖ ^ 2 := by
    rw [hsplit, integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro k _
        exact integral_re_conj_product (integrable_orbitalTest hf hfirst j k)
      · exact fun k _ => hprod j k
    · exact fun j _ => integrable_finsetSum _ (fun k _ => hprod j k)
  simp_rw [← hI]
  refine tendsto_integral_of_dominated_convergence B (fun N => ?_)
    (hfirst.norm.mul_prod hfirst.norm) (fun N => ?_) ?_
  · rw [hsplit]
    exact (integrable_finsetSum _ (fun j _ =>
      integrable_finsetSum _ (fun k _ => hprod j k))).aestronglyMeasurable
  · filter_upwards [] with p
    have hp : |(f p.1 * conj (f p.2)).re| ≤ ‖f p.1‖ * ‖f p.2‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
    change ‖(f p.1 * conj (f p.2)).re * ‖palmKernelPartial N p.1 p.2‖ ^ 2‖ ≤ B p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖palmKernelPartial N p.1 p.2‖)]
    calc
      _ ≤ (‖f p.1‖ * ‖f p.2‖) * (resInt p.1 * resInt p.2) :=
        mul_le_mul hp (palmKernelPartial_sq_le N p.1 p.2) (sq_nonneg _) (by positivity)
      _ = B p := by
        simp only [B, norm_smul, Real.norm_of_nonneg (resInt_nonneg _)]
        ring
  · filter_upwards [] with p
    have h := (hasSum_Kzero_orbitals p.1 p.2).tendsto_sum_nat
    exact ((h.norm.pow 2).const_mul _)

open Ginibre.Finite Ginibre.Finite.Gaudin in
/-- A reciprocal disk cutoff couples only adjacent occupied orbitals. The indices
in this statement start at zero after deleting the constant orbital. -/
theorem integral_orbitalTest_pole_off (r : ℝ) {j k : ℕ} (hjk : j ≠ k + 1) :
    (∫ z, orbitalTest (poleIntegrand r) j k z) = 0 := by
  have h (z : ℂ) : orbitalTest (poleIntegrand r) j k z =
      (↑(cphi (j + 1) * cphi (k + 1)) : ℂ) *
        (Metric.ball (0 : ℂ) r).indicator (monoF j (k + 1) 1) z := by
    unfold orbitalTest
    rw [mul_assoc, phi_mul_conj_eq_Fm, poleIntegrand]
    by_cases hz : z ∈ Metric.ball (0 : ℂ) r
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      unfold Fm monoF
      by_cases h0 : z = 0
      · simp [h0]
      · rw [pow_succ z j]
        field_simp
    · simp [indicator_of_notMem hz]
  simp_rw [h]
  rw [integral_const_mul, integral_indicator Metric.isOpen_ball.measurableSet]
  have hb : Metric.ball (0 : ℂ) r = (fun z : ℂ => ‖z‖) ⁻¹' Iio r := by
    ext z
    simp [Metric.mem_ball, dist_zero_right]
  rw [hb, integral_monoF_radial_ne j (k + 1) zero_lt_one measurableSet_Iio hjk, mul_zero]

open GinibrePalmRot in
/-- Any L² limit inherits the covariance of the pole under the quarter-turn map. -/
theorem poleLimit_quarter_of_tendsto {S : Lp ℂ 2 palmLaw}
    (hS : Tendsto poleCutoffLp atTop (𝓝 S)) :
    (fun η => S (rotConf quarter η)) =ᵐ[palmLaw] fun η => (-Complex.I) * S η := by
  let R := rotConf quarter
  have hm : MeasurePreserving R palmLaw palmLaw := measurePreserving_rotConf_palmLaw quarter
  let P : Lp ℂ 2 palmLaw →ₗᵢ[ℂ] Lp ℂ 2 palmLaw := Lp.compMeasurePreservingₗᵢ ℂ R hm
  have he (r : ℝ) : P (poleCutoffLp r) = (-Complex.I) • poleCutoffLp r := by
    have h1 : P (poleCutoffLp r) =ᵐ[palmLaw] (poleCutoffLp r) ∘ R :=
      Lp.coeFn_compMeasurePreserving (poleCutoffLp r) hm
    have h2 : (poleCutoffLp r : Conf → ℂ) =ᵐ[palmLaw] poleCutoff r :=
      (pole_memLp r).coeFn_toLp
    have h3 := hm.quasiMeasurePreserving.ae h2
    apply Lp.ext
    filter_upwards [h1, h2, h3, Lp.coeFn_smul (-Complex.I) (poleCutoffLp r)] with η h1η h2η h3η h4η
    change poleCutoffLp r (R η) = poleCutoff r (R η) at h3η
    rw [h1η, Function.comp_apply, h3η, poleCutoff_quarter, h4η, Pi.smul_apply, h2η, smul_eq_mul]
  have hl : Tendsto (fun r => P (poleCutoffLp r)) atTop (𝓝 (P S)) :=
    P.continuous.continuousAt.tendsto.comp hS
  simp_rw [he] at hl
  have hz : P S = (-Complex.I) • S := tendsto_nhds_unique hl (hS.const_smul _)
  have hP : P S =ᵐ[palmLaw] S ∘ R := Lp.coeFn_compMeasurePreserving S hm
  filter_upwards [hP, Lp.coeFn_smul (-Complex.I) S] with η h1 h2
  change S (R η) = _
  rw [← show P S η = S (R η) from h1, hz, h2, Pi.smul_apply, smul_eq_mul]

open GinibrePalmRot in
/-- The directional norm of any reciprocal-pole limit is fixed by Palm rotation symmetry. -/
theorem forceDirOfLp_norm_sq_of_tendsto {S : Lp ℂ 2 palmLaw}
    (hS : Tendsto poleCutoffLp atTop (𝓝 S)) (e : ℂ) :
    ‖(forceDirOfLp_memLp S e).toLp (forceDirOfLp S e)‖ ^ 2 =
      ‖e‖ ^ 2 * ‖S‖ ^ 2 / 2 := by
  let b := forceOfLp S
  let x : Conf → ℝ := fun η => (b η).re
  let y : Conf → ℝ := fun η => (b η).im
  have hb : MemLp b 2 palmLaw := forceOfLp_memLp S
  have hx : MemLp x 2 palmLaw := Complex.reCLM.comp_memLp' hb
  have hy : MemLp y 2 palmLaw := Complex.imCLM.comp_memLp' hb
  have ix := (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).1 hx
  have iy := (memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable).1 hy
  simp only [Real.norm_eq_abs, sq_abs] at ix iy
  have ixy : Integrable (fun η => x η * y η) palmLaw := by
    refine (ix.add iy).mono (hx.aestronglyMeasurable.mul hy.aestronglyMeasurable) ?_
    filter_upwards [] with η
    change ‖x η * y η‖ ≤ ‖x η ^ 2 + y η ^ 2‖
    rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (|x η| - |y η|), sq_abs (x η), sq_abs (y η)]
  have hQ : (fun η => b (rotConf quarter η)) =ᵐ[palmLaw] fun η => Complex.I * b η := by
    filter_upwards [poleLimit_quarter_of_tendsto hS] with η hη
    change -conj (S (rotConf quarter η)) = Complex.I * -conj (S η)
    rw [hη, map_mul, map_neg, Complex.conj_I]
    ring
  have hm := measurePreserving_rotConf_palmLaw quarter
  have heqX : (∫ η, x η ^ 2 ∂palmLaw) = ∫ η, y η ^ 2 ∂palmLaw := by
    rw [← hm.integral_comp' (fun η => x η ^ 2)]
    apply integral_congr_ae
    filter_upwards [hQ] with η hη
    simp [x, y, hη, Complex.mul_re]
  have heqXY : (∫ η, x η * y η ∂palmLaw) = 0 := by
    have hp : (∫ η, x (rotConf quarter η) * y (rotConf quarter η) ∂palmLaw) =
        ∫ η, x η * y η ∂palmLaw := hm.integral_comp' (fun η => x η * y η)
    have hneg : (∫ η, x (rotConf quarter η) * y (rotConf quarter η) ∂palmLaw) =
        ∫ η, -(x η * y η) ∂palmLaw := by
      apply integral_congr_ae
      filter_upwards [hQ] with η hη
      simp [x, y, hη, Complex.mul_re, Complex.mul_im, mul_comm]
    rw [hneg, integral_neg] at hp
    linarith
  have hSsq : ‖S‖ ^ 2 = (∫ η, x η ^ 2 ∂palmLaw) + ∫ η, y η ^ 2 ∂palmLaw := by
    have heq := norm_toLp_sq_eq_integral (Lp.memLp S)
    rw [Lp.toLp_coeFn] at heq
    rw [heq, ← integral_add ix iy]
    apply integral_congr_ae
    filter_upwards [] with η
    have hn : ‖b η‖ = ‖S η‖ := by simp [b, forceOfLp]
    rw [← hn, norm_sq_eq_re_im]
  have hp (η : Conf) : ‖forceDirOfLp S e η‖ ^ 2 =
      (e.re ^ 2 * x η ^ 2 + 2 * (e.re * e.im) * (x η * y η)) + e.im ^ 2 * y η ^ 2 := by
    have hdot : forceDirOfLp S e η = e.re * x η + e.im * y η := by
      simp [forceDirOfLp, Complex.inner, Complex.mul_re, x, y, b]
      ring
    rw [hdot, Real.norm_eq_abs, sq_abs]
    ring
  rw [norm_toLp_sq_eq_integral]
  simp_rw [hp]
  have h_add1 := integral_add ((ix.const_mul (e.re ^ 2)).add
    (ixy.const_mul (2 * (e.re * e.im)))) (iy.const_mul (e.im ^ 2))
  have h_add2 := integral_add (ix.const_mul (e.re ^ 2)) (ixy.const_mul (2 * (e.re * e.im)))
  simp only [Pi.add_apply] at h_add1 h_add2
  rw [h_add1, h_add2,
    integral_const_mul, integral_const_mul, integral_const_mul, heqXY, mul_zero, add_zero,
    norm_sq_eq_re_im]
  rw [hSsq, heqX]
  ring

open Ginibre.Finite Ginibre.Finite.Gaudin in
/-- Lowering an orbital by the reciprocal function, off the origin. -/
theorem inv_mul_phi_succ (j : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z⁻¹ * phi (j + 1) z = (↑((Real.sqrt (j + 1 : ℝ))⁻¹) : ℂ) * phi j z := by
  have h : cphi (j + 1) = (Real.sqrt (j + 1 : ℝ))⁻¹ * cphi j := by
    unfold cphi
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.sqrt_mul (by positivity : 0 ≤ (j : ℝ) + 1)]
    ring
  rw [phi_eq, phi_eq, h, pow_succ z j]
  push_cast
  field_simp

open Ginibre.Finite in
/-- Mass of a disk for a single normalized orbital. -/
def orbitalDiskMass (r : ℝ) (j : ℕ) : ℝ :=
  ∫ z in Metric.ball (0 : ℂ) r, ‖phi j z‖ ^ 2

open Ginibre.Finite in
/-- Squared one-orbital mass after multiplication by the reciprocal cutoff. -/
theorem integral_pole_orbital_diag (r : ℝ) (j : ℕ) :
    (∫ z, ‖poleIntegrand r z * phi (j + 1) z‖ ^ 2) = orbitalDiskMass r j / (j + 1 : ℝ) := by
  have h :
      (fun z => ‖poleIntegrand r z * phi (j + 1) z‖ ^ 2) =ᵐ[(volume : Measure ℂ)]
      fun z => (Metric.ball (0 : ℂ) r).indicator (fun z => ‖phi j z‖ ^ 2 / (j + 1 : ℝ)) z := by
    have hzero : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := ae_iff.2 (by
      simp)
    filter_upwards [hzero] with z hz
    by_cases hB : z ∈ Metric.ball (0 : ℂ) r
    · rw [poleIntegrand, indicator_of_mem hB, indicator_of_mem hB, inv_mul_phi_succ j hz,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (j : ℝ) + 1)]
      ring
    · simp [poleIntegrand, indicator_of_notMem hB]
  rw [integral_congr_ae h, integral_indicator Metric.isOpen_ball.measurableSet, integral_div,
    orbitalDiskMass]

open Ginibre.Finite in
/-- The nonzero candidate coefficient in the occupied reciprocal multiplication matrix. -/
theorem integral_orbitalTest_pole_lower (r : ℝ) (k : ℕ) :
    (∫ z, orbitalTest (poleIntegrand r) (k + 1) k z) =
      (↑((Real.sqrt (k + 2 : ℝ))⁻¹ * orbitalDiskMass r (k + 1)) : ℂ) := by
  have h : (orbitalTest (poleIntegrand r) (k + 1) k) =ᵐ[(volume : Measure ℂ)]
      (fun z => (↑((Real.sqrt (k + 2 : ℝ))⁻¹) : ℂ) *
        (Metric.ball (0 : ℂ) r).indicator (fun z => (↑(‖phi (k + 1) z‖ ^ 2) : ℂ)) z) := by
    have hzero : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := ae_iff.2 (by
      simp)
    filter_upwards [hzero] with z hz
    by_cases hB : z ∈ Metric.ball (0 : ℂ) r
    · rw [orbitalTest, poleIntegrand, indicator_of_mem hB, indicator_of_mem hB,
        inv_mul_phi_succ (k + 1) hz, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    · simp [orbitalTest, poleIntegrand, indicator_of_notMem hB]
  rw [integral_congr_ae h, integral_const_mul, integral_indicator Metric.isOpen_ball.measurableSet,
    integral_complex_ofReal, orbitalDiskMass, Complex.ofReal_mul]

open Ginibre.Finite in
private theorem tendsto_orbital_diagonal {f : ℂ → ℂ} (hf : Measurable f)
    (hB : Integrable (fun z => ‖f z‖ ^ 2 * resInt z)) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, ∫ z, ‖f z * phi (j + 1) z‖ ^ 2) atTop
      (𝓝 (∫ z, ‖f z‖ ^ 2 * resInt z)) := by
  let F (N : ℕ) (z : ℂ) := ∑ j ∈ Finset.range N, ‖f z * phi (j + 1) z‖ ^ 2
  let B (z : ℂ) := ‖f z‖ ^ 2 * resInt z
  have hb (N : ℕ) (z : ℂ) : F N z ≤ B z := by
    unfold F B
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (orbital_diag_sum_le N z) (sq_nonneg _)
  have hm (j : ℕ) : Measurable (fun z => ‖f z * phi (j + 1) z‖ ^ 2) := by
    have hp : Measurable (phi (j + 1)) := by unfold phi; fun_prop
    exact (hf.mul hp).norm.pow_const 2
  have hi (j : ℕ) : Integrable (fun z => ‖f z * phi (j + 1) z‖ ^ 2) := by
    refine hB.mono (hm j).aestronglyMeasurable ?_
    filter_upwards [] with z
    rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (resInt_nonneg _))]
    refine le_trans ?_ (hb (j + 1) z)
    exact Finset.single_le_sum
      (f := fun i => ‖f z * phi (i + 1) z‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self j))
  have hInt (N : ℕ) : (∫ z, F N z) =
      ∑ j ∈ Finset.range N, ∫ z, ‖f z * phi (j + 1) z‖ ^ 2 := by
    unfold F
    rw [integral_finsetSum _ (fun j _ => hi j)]
  simp_rw [← hInt]
  refine tendsto_integral_of_dominated_convergence B (fun N =>
    (integrable_finsetSum _ (fun j _ => hi j)).aestronglyMeasurable) hB (fun N => ?_) ?_
  · filter_upwards [] with z
    rw [Real.norm_of_nonneg (show 0 ≤ F N z from Finset.sum_nonneg fun j _ => sq_nonneg _)]
    exact hb N z
  · filter_upwards [] with z
    have h := ((orbital_diag_hasSum z).tendsto_sum_nat).const_mul (‖f z‖ ^ 2)
    simpa only [F, B, norm_mul, mul_pow, ← Finset.mul_sum] using h
private theorem tendsto_pole_diagonal (r : ℝ) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, orbitalDiskMass r j / (j + 1 : ℝ)) atTop
      (𝓝 (∫ z, ‖poleIntegrand r z‖ ^ 2 * resInt z)) := by
  simpa only [integral_pole_orbital_diag] using
    tendsto_orbital_diagonal (measurable_poleIntegrand r) (pole_weighted_diag r)

private theorem pole_finite_orbital_sum (r : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ‖∫ z, orbitalTest (poleIntegrand r) j k z‖ ^ 2) =
      ∑ j ∈ Finset.range N, if j = 0 then 0 else orbitalDiskMass r j ^ 2 / (j + 1 : ℝ) := by
  apply Finset.sum_congr rfl
  intro j hj
  cases j with
  | zero =>
    simp only [ite_true]
    apply Finset.sum_eq_zero
    intro k _
    rw [integral_orbitalTest_pole_off r (by omega : 0 ≠ k + 1), norm_zero, zero_pow (by decide)]
  | succ j =>
    simp only [Nat.succ_ne_zero, ite_false]
    rw [Finset.sum_eq_single j]
    · rw [integral_orbitalTest_pole_lower r j, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        mul_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (j : ℝ) + 2)]
      push_cast
      ring
    · intro k _ h
      rw [integral_orbitalTest_pole_off r (by omega : j + 1 ≠ k + 1), norm_zero, zero_pow (by decide)]
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.lt_of_succ_lt (Finset.mem_range.mp hj)))).elim

/-- The exact finite-section formula for the centered cutoff norms. -/
theorem tendsto_poleCutoff_orbital (r : ℝ) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N,
      (orbitalDiskMass r j -
        (if j = 0 then 0 else orbitalDiskMass r j ^ 2)) / (j + 1 : ℝ)) atTop
      (𝓝 (‖poleCutoffLp r‖ ^ 2)) := by
  have hD := tendsto_pole_diagonal r
  have hC := tendsto_palm_orbitalMoment (measurable_poleIntegrand r) (pole_weighted_first r)
  simp_rw [pole_finite_orbital_sum] at hC
  rw [poleCutoff_norm_sq]
  have hchange := (volume_preserving_finTwoArrow ℂ).symm.integral_comp'
    (fun q : Fin 2 → ℂ => (poleIntegrand r (q 0) * conj (poleIntegrand r (q 1))).re *
      ‖Kzero (q 0) (q 1)‖ ^ 2)
  change (∫ p : ℂ × ℂ, (poleIntegrand r p.1 * conj (poleIntegrand r p.2)).re * ‖Kzero p.1 p.2‖ ^ 2
      ∂(volume : Measure ℂ).prod volume) =
    (∫ q : Fin 2 → ℂ, (poleIntegrand r (q 0) * conj (poleIntegrand r (q 1))).re *
      ‖Kzero (q 0) (q 1)‖ ^ 2) at hchange
  rw [← hchange]
  convert hD.sub hC using 1
  funext N
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj <;> simp [hj, sub_div]

private def poleAnnulus (r u : ℝ) : ℂ → ℂ := fun z => poleIntegrand u z - poleIntegrand r z

private theorem poleAnnulus_measurable (r u : ℝ) : Measurable (poleAnnulus r u) :=
  (measurable_poleIntegrand u).sub (measurable_poleIntegrand r)

private theorem poleAnnulus_first (r u : ℝ) :
    Integrable (fun z => resInt z • poleAnnulus r u z) := by
  refine ((pole_weighted_first u).sub (pole_weighted_first r)).congr
    (Filter.Eventually.of_forall fun z => ?_)
  change resInt z • poleIntegrand u z - resInt z • poleIntegrand r z =
    resInt z • (poleIntegrand u z - poleIntegrand r z)
  exact (smul_sub _ _ _).symm

private theorem poleAnnulus_mul_sq (r u : ℝ) (hru : r ≤ u) (z v : ℂ) :
    ‖poleAnnulus r u z * v‖ ^ 2 =
      ‖poleIntegrand u z * v‖ ^ 2 - ‖poleIntegrand r z * v‖ ^ 2 := by
  have hm : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 u := Metric.ball_subset_ball hru
  by_cases hr : z ∈ Metric.ball (0 : ℂ) r
  · simp [poleAnnulus, poleIntegrand, indicator_of_mem hr, indicator_of_mem (hm hr)]
  · simp [poleAnnulus, poleIntegrand, indicator_of_notMem hr]

private theorem poleAnnulus_diag (r u : ℝ) (hru : r ≤ u) :
    Integrable (fun z => ‖poleAnnulus r u z‖ ^ 2 * resInt z) := by
  have he (z : ℂ) := poleAnnulus_mul_sq r u hru z 1
  have hi := (pole_weighted_diag u).sub (pole_weighted_diag r)
  refine hi.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [mul_one] at he
  change ‖poleIntegrand u z‖ ^ 2 * resInt z - ‖poleIntegrand r z‖ ^ 2 * resInt z =
    ‖poleAnnulus r u z‖ ^ 2 * resInt z
  rw [he, sub_mul]

private theorem statistic_poleAnnulus (r u : ℝ) (η : Conf) :
    statistic (poleAnnulus r u) η = poleCutoff u η - poleCutoff r η := by
  exact integral_sub (integrable_poleIntegrand u η) (integrable_poleIntegrand r η)

private theorem annulus_orbital_entry (r u : ℝ) (j k : ℕ) :
    (∫ z, orbitalTest (poleAnnulus r u) j k z) =
      (∫ z, orbitalTest (poleIntegrand u) j k z) - ∫ z, orbitalTest (poleIntegrand r) j k z := by
  have hi := fun t => integrable_orbitalTest (measurable_poleIntegrand t) (pole_weighted_first t) j k
  rw [← integral_sub (hi u) (hi r)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by simp only [orbitalTest, poleAnnulus, sub_mul]

private theorem annulus_finite_orbital_sum (r u : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ‖∫ z, orbitalTest (poleAnnulus r u) j k z‖ ^ 2) =
      ∑ j ∈ Finset.range N, if j = 0 then 0
        else (orbitalDiskMass u j - orbitalDiskMass r j) ^ 2 / (j + 1 : ℝ) := by
  apply Finset.sum_congr rfl
  intro j hj
  cases j with
  | zero =>
    simp only [ite_true]
    apply Finset.sum_eq_zero
    intro k _
    simp [annulus_orbital_entry, integral_orbitalTest_pole_off _ (by omega : 0 ≠ k + 1)]
  | succ j =>
    simp only [Nat.succ_ne_zero, ite_false]
    rw [Finset.sum_eq_single j]
    · rw [annulus_orbital_entry, integral_orbitalTest_pole_lower u j, integral_orbitalTest_pole_lower r j,
        ← Complex.ofReal_sub, ← mul_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        mul_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (j : ℝ) + 2)]
      push_cast
      ring
    · intro k _ h
      simp [annulus_orbital_entry, integral_orbitalTest_pole_off _ (by omega : j + 1 ≠ k + 1)]
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.lt_of_succ_lt (Finset.mem_range.mp hj)))).elim

/-- The annular cutoff's exact squared L² distance, as a limit of orbital sums. -/
theorem tendsto_poleCutoff_dist_orbital {r u : ℝ} (hru : r ≤ u) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N,
      ((orbitalDiskMass u j - orbitalDiskMass r j) -
        (if j = 0 then 0 else (orbitalDiskMass u j - orbitalDiskMass r j) ^ 2)) / (j + 1 : ℝ)) atTop
      (𝓝 (‖poleCutoffLp u - poleCutoffLp r‖ ^ 2)) := by
  let f := poleAnnulus r u
  have hf : Measurable f := poleAnnulus_measurable r u
  have hD := tendsto_orbital_diagonal hf (poleAnnulus_diag r u hru)
  have hC := tendsto_palm_orbitalMoment hf (poleAnnulus_first r u)
  change Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
    ‖∫ z, orbitalTest (poleAnnulus r u) j k z‖ ^ 2) _ _ at hC
  simp_rw [annulus_finite_orbital_sum] at hC
  have hmean : (∫ η, statistic f η ∂palmLaw) = 0 := by
    simp_rw [show ∀ η, statistic f η = _ from statistic_poleAnnulus r u]
    rw [integral_sub ((pole_memLp u).integrable (by norm_num)) ((pole_memLp r).integrable (by norm_num)),
      poleCutoff_mean, poleCutoff_mean, sub_zero]
  have hi : ∀ η : Conf, Integrable f η.toMeasure :=
    fun η => (integrable_poleIntegrand u η).sub (integrable_poleIntegrand r η)
  have hV := palm_projectionVariance hf hi (poleAnnulus_first r u) (poleAnnulus_diag r u hru)
  rw [hmean, norm_zero, zero_pow (by decide), sub_zero] at hV
  have hnorm : ‖poleCutoffLp u - poleCutoffLp r‖ ^ 2 = ∫ η, ‖statistic f η‖ ^ 2 ∂palmLaw := by
    have hx := norm_toLp_sq_eq_integral (Lp.memLp (poleCutoffLp u - poleCutoffLp r))
    rw [Lp.toLp_coeFn] at hx
    rw [hx]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (poleCutoffLp u) (poleCutoffLp r), (pole_memLp u).coeFn_toLp,
      (pole_memLp r).coeFn_toLp] with η h₁ h₂ h₃
    change poleCutoffLp u η = _ at h₂
    change poleCutoffLp r η = _ at h₃
    rw [h₁, Pi.sub_apply, h₂, h₃, statistic_poleAnnulus]
  have hchange : (∫ p : ℂ × ℂ, (f p.1 * conj (f p.2)).re * ‖Kzero p.1 p.2‖ ^ 2
      ∂(volume : Measure ℂ).prod volume) =
      (∫ q : Fin 2 → ℂ, (f (q 0) * conj (f (q 1))).re * ‖Kzero (q 0) (q 1)‖ ^ 2) :=
    (volume_preserving_finTwoArrow ℂ).symm.integral_comp'
      (fun q : Fin 2 → ℂ => (f (q 0) * conj (f (q 1))).re * ‖Kzero (q 0) (q 1)‖ ^ 2)
  rw [hnorm, hV, ← hchange]
  convert hD.sub hC using 1
  funext N
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hdiag : (∫ z, ‖f z * Ginibre.Finite.phi (j + 1) z‖ ^ 2) =
      (orbitalDiskMass u j - orbitalDiskMass r j) / (j + 1 : ℝ) := by
    have hEq (z : ℂ) := poleAnnulus_mul_sq r u hru z (Ginibre.Finite.phi (j + 1) z)
    simp_rw [show ∀ z, f z = poleAnnulus r u z from fun _ => rfl, hEq]
    have hiD (t : ℝ) : Integrable (fun z => ‖poleIntegrand t z * Ginibre.Finite.phi (j + 1) z‖ ^ 2) := by
      refine (pole_weighted_diag t).mono ?_ ?_
      · have hm : Measurable (Ginibre.Finite.phi (j + 1)) := by unfold Ginibre.Finite.phi; fun_prop
        exact ((measurable_poleIntegrand t).mul hm).norm.pow_const 2 |>.aestronglyMeasurable
      · filter_upwards [] with z
        rw [norm_mul, mul_pow, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (resInt_nonneg z))]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← (orbital_diag_hasSum z).tsum_eq]
        exact (orbital_diag_hasSum z).summable.le_tsum j (fun _ _ => sq_nonneg _)
    rw [integral_sub (hiD u) (hiD r), integral_pole_orbital_diag, integral_pole_orbital_diag, sub_div]
  rw [hdiag]
  split_ifs with h <;> simp [h, sub_div]

open Ginibre.Finite Ginibre.Finite.Gaudin in
private theorem integrable_phi_sq (j : ℕ) : Integrable (fun z => ‖phi j z‖ ^ 2) := by
  have h := Complex.reCLM.integrable_comp (integrable_phi_mul_conj j j)
  simpa only [Function.comp_apply, Complex.reCLM_apply, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re] using h

open Ginibre.Finite Ginibre.Finite.Gaudin in
private theorem integral_phi_sq (j : ℕ) : (∫ z, ‖phi j z‖ ^ 2) = 1 := by
  have h := Complex.reCLM.integral_comp_comm (integrable_phi_mul_conj j j)
  rw [phi_orthonormal] at h
  simp only [ite_true] at h
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
    Complex.reCLM_apply, Complex.one_re] using h

theorem orbitalDiskMass_nonneg (r : ℝ) (j : ℕ) : 0 ≤ orbitalDiskMass r j :=
  integral_nonneg fun _ => sq_nonneg _

theorem orbitalDiskMass_le_one (r : ℝ) (j : ℕ) : orbitalDiskMass r j ≤ 1 := by
  rw [← integral_phi_sq j, orbitalDiskMass]
  exact setIntegral_le_integral (integrable_phi_sq j) (ae_of_all _ fun _ => sq_nonneg _)

theorem orbitalDiskMass_mono {r u : ℝ} (hru : r ≤ u) (j : ℕ) :
    orbitalDiskMass r j ≤ orbitalDiskMass u j := by
  unfold orbitalDiskMass
  exact setIntegral_mono_set (integrable_phi_sq j).integrableOn (ae_of_all _ fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun _ hz => Metric.ball_subset_ball hru hz)

open Ginibre.Finite in
/-- Every fixed orbital has total mass one in the increasing disk limit. -/
theorem tendsto_orbitalDiskMass (j : ℕ) : Tendsto (fun r => orbitalDiskMass r j) atTop (𝓝 1) := by
  rw [← integral_phi_sq j]
  simp only [orbitalDiskMass, ← integral_indicator Metric.isOpen_ball.measurableSet]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖phi j z‖ ^ 2) ?_ ?_
    (integrable_phi_sq j) ?_
  · exact Eventually.of_forall fun r =>
      ((integrable_phi_sq j).indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable
  · exact Eventually.of_forall fun r => ae_of_all _ fun z => by
      by_cases hz : z ∈ Metric.ball (0 : ℂ) r <;> simp [hz]
  · exact ae_of_all _ fun z => tendsto_const_nhds.congr' <|
      (eventually_gt_atTop ‖z‖).mono fun r hr => by
        change ‖phi j z‖ ^ 2 = (Metric.ball (0 : ℂ) r).indicator (fun z => ‖phi j z‖ ^ 2) z
        rw [indicator_of_mem (by simpa [Metric.mem_ball, dist_zero_right] using hr)]

/-- Reduction of the quantitative annular estimate to the disk-mass scalar bound. -/
theorem poleCutoff_dist_sq_le_of_mass_bounds
    (hzero : ∀ r > 0, orbitalDiskMass r 0 = 1 - Real.exp (-r ^ 2))
    (hsum : ∀ r > 0, ∀ N : ℕ,
      (∑ j ∈ Finset.range N, orbitalDiskMass r j * (1 - orbitalDiskMass r j) / (j + 1 : ℝ))
        ≤ Real.sqrt 2 / r)
    {r u : ℝ} (hr : 0 < r) (hru : r ≤ u) :
    ‖poleCutoffLp u - poleCutoffLp r‖ ^ 2 ≤
      Real.exp (-r ^ 2) + Real.sqrt 2 / r + Real.sqrt 2 / u := by
  apply le_of_tendsto' (tendsto_poleCutoff_dist_orbital hru)
  intro N
  have hsum0 : (∑ j ∈ Finset.range N, if j = 0 then Real.exp (-r ^ 2) else 0)
      ≤ Real.exp (-r ^ 2) := by
    by_cases hz : 0 ∈ Finset.range N
    · rw [Finset.sum_eq_single_of_mem 0 hz (by intro j _ hj; simp [hj])]
      simp
    · rw [Finset.sum_eq_zero (fun j hj => by have h : j ≠ 0 := fun h => hz (h ▸ hj); simp [h])]
      exact (Real.exp_pos _).le
  calc
    _ ≤ ∑ j ∈ Finset.range N, ((if j = 0 then Real.exp (-r ^ 2) else 0) +
        orbitalDiskMass r j * (1 - orbitalDiskMass r j) / (j + 1 : ℝ) +
        orbitalDiskMass u j * (1 - orbitalDiskMass u j) / (j + 1 : ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      have hp := orbitalDiskMass_nonneg r j
      have hq := orbitalDiskMass_le_one u j
      by_cases hj : j = 0
      · subst j
        simp only [ite_true, Nat.cast_zero, zero_add, div_one, sub_zero]
        have hd : orbitalDiskMass u 0 - orbitalDiskMass r 0 ≤ Real.exp (-r ^ 2) := by
          linarith [hzero r hr, orbitalDiskMass_le_one u 0]
        nlinarith [mul_nonneg (orbitalDiskMass_nonneg r 0) (sub_nonneg.mpr (orbitalDiskMass_le_one r 0)),
          mul_nonneg (orbitalDiskMass_nonneg u 0) (sub_nonneg.mpr (orbitalDiskMass_le_one u 0))]
      · simp [hj, ← add_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [mul_nonneg hp (sub_nonneg.mpr hq)]
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      exact add_le_add (add_le_add hsum0 (hsum r hr N)) (hsum u (hr.trans_le hru) N)

/-- Once the disk-mass series bound is available, the exact variance limits to one. -/
theorem tendsto_poleCutoff_norm_sq_of_mass_bound
    (hsum : ∀ r > 0, ∀ N : ℕ,
      (∑ j ∈ Finset.range N, orbitalDiskMass r j * (1 - orbitalDiskMass r j) / (j + 1 : ℝ))
        ≤ Real.sqrt 2 / r) :
    Tendsto (fun r => ‖poleCutoffLp r‖ ^ 2) atTop (𝓝 1) := by
  have hlow (r : ℝ) : orbitalDiskMass r 0 ≤ ‖poleCutoffLp r‖ ^ 2 := by
    apply ge_of_tendsto (tendsto_poleCutoff_orbital r)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have h : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hnon (j : ℕ) :
        0 ≤ (orbitalDiskMass r j - (if j = 0 then 0 else orbitalDiskMass r j ^ 2)) / (j + 1 : ℝ) := by
      by_cases hj : j = 0
      · simpa [hj] using orbitalDiskMass_nonneg r 0
      · simpa only [hj, ite_false] using div_nonneg (by
          nlinarith [mul_nonneg (orbitalDiskMass_nonneg r j)
            (sub_nonneg.mpr (orbitalDiskMass_le_one r j))]) (by positivity)
    have hs := Finset.single_le_sum (f := fun j =>
      (orbitalDiskMass r j - (if j = 0 then 0 else orbitalDiskMass r j ^ 2)) / (j + 1 : ℝ))
      (fun j _ => hnon j) h
    simpa using hs
  have hupp (r : ℝ) (hr : 0 < r) : ‖poleCutoffLp r‖ ^ 2 ≤ orbitalDiskMass r 0 + Real.sqrt 2 / r := by
    apply le_of_tendsto' (tendsto_poleCutoff_orbital r)
    intro N
    have hs0 : (∑ j ∈ Finset.range N, if j = 0 then orbitalDiskMass r 0 else 0)
        ≤ orbitalDiskMass r 0 := by
      by_cases h : 0 ∈ Finset.range N
      · rw [Finset.sum_eq_single_of_mem 0 h (by intro j _ hj; simp [hj])]
        simp
      · rw [Finset.sum_eq_zero (fun j hj => by have he : j ≠ 0 := fun he => h (he ▸ hj); simp [he])]
        exact orbitalDiskMass_nonneg r 0
    calc
      _ ≤ ∑ j ∈ Finset.range N, ((if j = 0 then orbitalDiskMass r 0 else 0) +
          orbitalDiskMass r j * (1 - orbitalDiskMass r j) / (j + 1 : ℝ)) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j = 0
        · subst j
          simp only [ite_true, Nat.cast_zero, zero_add, div_one, sub_zero]
          linarith [mul_nonneg (orbitalDiskMass_nonneg r 0) (sub_nonneg.mpr (orbitalDiskMass_le_one r 0))]
        · simp [hj]
          ring_nf
          exact le_rfl
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add hs0 (hsum r hr N)
  have ht := tendsto_orbitalDiskMass 0
  have hdiv : Tendsto (fun r : ℝ => Real.sqrt 2 / r) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (Real.sqrt 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht (by simpa using ht.add hdiv)
  · exact Eventually.of_forall hlow
  · exact (eventually_gt_atTop (0 : ℝ)).mono hupp

end
end Ginibre.Dyn.Force
