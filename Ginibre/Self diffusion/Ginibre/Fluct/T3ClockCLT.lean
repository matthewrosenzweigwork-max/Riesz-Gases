import Ginibre.Fluct.T3ClockCorrector
import Ginibre.Fluct.T3ContinuousArray

/-! Clock unboundedness and bracket identities for the pinned rooted pair. -/

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace
open Ginibre.ConfSpace (Conf)
open GinibrePalm (palmLaw)
open Ginibre.Dyn.JointCovariance (JointPath)
open Ginibre.Dyn.RelativeForm (RelDom relativeForm forceLp)
open Ginibre.Dirichlet.GeneratorMartingale (GeneratorPair)
open Ginibre.Dirichlet.FiltrationTransportGeneric (ambient)

namespace Ginibre.Fluct.T3

open RootedMixedBracket
open private raw_density_integrable from Ginibre.Fluct.T3ContinuousArray

private theorem diffCoef_pos : 0 < d :=
  Ginibre.Static.DS0.staticDS0_five.1.trans_le Ginibre.Static.DS0.staticDS0_five.2.2.2.1

private theorem clock_norm_inMeasure {e : ℂ} {c : ClockData}
    (hmean : (∫ η, g e c.u η ∂palmLaw) = d) :
    TendstoInMeasure root (fun n : ℕ => fun w => ((n : ℝ)⁻¹) * A e c n w)
      atTop (fun _ => d) := by
  have ho := tendsto_scaledClockError_L1 (clockDensity_measurable e c.u)
    (clockDensity_integrable e c.u) (fun _ => 0) 1
  have h : Tendsto (fun n : ℕ => ∫ w, |(n : ℝ)⁻¹ * A e c n w - d| ∂root)
      atTop (𝓝 0) := by
    simpa [scaledClockError, A, timeDensity, hmean, Function.comp_def] using
      (ho.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0)))
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hb (n : ℕ) :
      root {w | ε ≤ ‖(n : ℝ)⁻¹ * A e c n w - d‖} ≤
        ENNReal.ofReal (ε⁻¹ * (∫ w, |(n : ℝ)⁻¹ * A e c n w - d| ∂root)) := by
    let f := fun w => (n : ℝ)⁻¹ * A e c n w - d
    have hi : Integrable f root :=
      ((raw_density_integrable
        (clockDensity_measurable e c.u) (clockDensity_integrable e c.u) n).const_mul _).sub
        (integrable_const _)
    rw [← ofReal_measureReal (measure_ne_top root _)]
    apply ENNReal.ofReal_le_ofReal
    simp only [Real.norm_eq_abs]
    have hh := mul_meas_ge_le_integral_of_nonneg (.of_forall fun w => abs_nonneg (f w)) hi.abs ε
    rwa [← div_eq_inv_mul, le_div_iff₀ hε, mul_comm]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h.const_mul ε⁻¹))
    (fun _ => bot_le) hb

/-- A monotone clock with positive limiting occupation rate is unbounded on
one rooted full-measure event. -/
theorem clock_unbounded_ae {e : ℂ} {c : ClockData}
    (hmean : (∫ η, g e c.u η ∂palmLaw) = d)
    (hmono : ∀ᵐ w ∂root, Monotone (fun t => A e c t w)) :
    ∀ᵐ w ∂root, Tendsto (fun t => A e c t w) atTop atTop := by
  obtain ⟨ns, hns, hh⟩ := (clock_norm_inMeasure hmean).exists_seq_tendsto_ae
  filter_upwards [hmono, hh] with w hm hw
  apply hm.tendsto_atTop_atTop
  intro b
  have h1 : ∀ᶠ n in atTop, d/2 < (ns n : ℝ)⁻¹ * A e c (ns n) w :=
    hw.eventually (lt_mem_nhds (half_lt_self diffCoef_pos))
  have hn : Tendsto (fun n => (ns n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hns.tendsto_atTop
  have h2 := hn.eventually (eventually_ge_atTop (max 1 (b/(d/2))))
  obtain ⟨n, hl, hn⟩ := (h1.and h2).exists
  have hnp : 0 < (ns n : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hn)
  have hb := (div_le_iff₀ (show 0 < d/2 by positivity [diffCoef_pos])).mp
    ((le_max_right _ _).trans hn)
  have ha := (lt_div_iff₀ hnp).mp (by simpa only [← div_eq_inv_mul] using hl)
  exact ⟨ns n, hb.trans (by rw [mul_comm]; exact ha.le)⟩

theorem formClock_of_beforeUnboundedness {e : ℂ} {c : ClockData}
    (h : FormClockBeforeUnboundedness e c) : FormClock e c :=
  (formClock_iff e c).mpr ⟨h, clock_unbounded_ae h.2.2.2.2.2.2.2.2
    (h.2.2.2.2.2.2.2.1.mono fun _ hw => hw.1)⟩

private theorem rooted_pair_mul_const {Z : RealProcess} (h : PairMartingale Z) (a : ℝ) :
    PairMartingale (fun t w => a * Z t w) := by
  let : MeasurableSpace JointPath := ambient root
  refine ⟨fun t => ⟨(h.1 t).1.const_mul a, (h.1 t).2.const_mul a⟩, ?_⟩
  intro s t hst U hU
  rw [integral_const_mul, integral_const_mul, h.2 s t hst U hU]

private theorem rooted_square_mul_const {Z : RealProcess} (h : SquareMartingale Z) (a : ℝ) :
    SquareMartingale (fun t w => a * Z t w) := by
  refine ⟨rooted_pair_mul_const h.1 a, fun t => (h.2.1 t).const_mul a, ?_⟩
  filter_upwards [h.2.2] with w hw
  exact ⟨by rw [hw.1, mul_zero], continuous_const.mul hw.2⟩

private theorem density_const_mul (a : ℝ) (f : Conf → ℝ) (t : ℝ≥0) (w : JointPath) :
    timeDensity (fun η => a * f η) t w = a * timeDensity f t w := by
  unfold timeDensity
  rw [intervalIntegral.integral_const_mul]

private theorem rooted_product_mul_left {Z W : RealProcess} {f : Conf → ℝ}
    (hZ : SquareMartingale Z) (hW : SquareMartingale W)
    (hf : ProductCompensator Z W f) (a : ℝ) :
    ProductCompensator (fun t w => a * Z t w) W (fun η => a * f η) := by
  let : MeasurableSpace JointPath := ambient root
  have hm : Measurable (fun η => a * f η) := hf.1.const_mul a
  have hi : Integrable (fun η => a * f η) palmLaw := hf.2.1.const_mul a
  apply (productCompensator_iff_increment (rooted_square_mul_const hZ a) hW hm hi).mpr
  intro s t hst U hU
  have h := (productCompensator_iff_increment hZ hW hf.1 hf.2.1).mp hf s t hst U hU
  calc
    _ = a * ∫ w in U, (Z t w - Z s w) * (W t w - W s w) ∂rootCompleted := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun (RelativeDynkin.history.le s _ hU)
      intro w _
      exact congrArg (· * (W t w - W s w)) (mul_sub a (Z t w) (Z s w)).symm |>.trans
        (mul_assoc _ _ _)
    _ = a * ∫ w in U, (timeDensity f t w - timeDensity f s w) ∂rootCompleted := congrArg (a * ·) h
    _ = _ := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun (RelativeDynkin.history.le s _ hU)
      intro w _
      exact (mul_sub a _ _).trans
        (congrArg₂ (· - ·) (density_const_mul a f t w).symm (density_const_mul a f s w).symm)

private theorem clock_harmonic_representative {e : ℂ} (he : ‖e‖ = 1) {c : ClockData}
    (hu : T2.Poisson e c.u) (hc : FormClock e c) :
    ∀ᵐ w ∂root, ∀ t, M c t w = bProj e t w + c.envMart c.u t w := by
  obtain ⟨m, hm, h⟩ := PalmCorrector.ginInf_H1
  obtain ⟨u, f, v, Z, hmean, hgen, _, hv, _, hpath, _⟩ := h e he
  have hp : T2.Poisson e u := by
    refine ⟨hmean, ?_⟩
    obtain ⟨j, hj, h⟩ := hgen
    have heq := relativeForm.injective hj
    subst j
    intro i
    simpa only [inner_neg_left, neg_neg] using h i
  obtain ⟨u₀, _, huniq⟩ := T2.mode_poisson_of_intrinsic Palm.p5Targets_holds.1 e
  have hEq : u = c.u := (huniq _ hp).trans (huniq _ hu).symm
  subst u
  filter_upwards [hc.2.2.2.2.2.2.1, hpath, qcPath_indistinguishable hc.1 hv,
    envMartsQC_indistinguishable hm hc.2.2.1 c.u] with w hC hZ hV hE t
  
  have hv : M c t w = Z t w := by
    rw [(hC t).1, hV t, hV 0, (hZ t).1]
    rfl
  rw [hv, (hZ t).2, hE t]

theorem clock_N_squareMartingale {e : ℂ} {c : ClockData} (hc : FormClock e c) :
    SquareMartingale (N c) :=
  rooted_square_mul_const (hc.2.2.1.1 c.h) (-2)

/-- The continuous bracket identities hold for the very same corrector paths
that define the occupation clock. -/
theorem continuousBrackets_of_clock {L : T2.ModeData} {e : ℂ} (he : ‖e‖ = 1) {c : ClockData}
    (hcor : ClockCorrector L e c) (hc : FormClock e c) : ContinuousBrackets e c := by
  obtain ⟨m, hm, hEE, hBE⟩ :=
    mixedBracket_of_chartGradientCovariation ginInf_chartGradientCovariation
  have hEnv := hc.2.2.1
  have hQ t : c.envMart c.u t =ᵐ[root] m c.u t :=
    (envMartsQC_indistinguishable hEnv hm c.u).mono fun _ h => h t
  have hH t : m c.h t =ᵐ[root] c.envMart c.h t :=
    (envMartsQC_indistinguishable hm hEnv c.h).mono fun _ h => h t
  have hM := hc.2.2.2.2.2.1
  have hN := clock_N_squareMartingale hc
  have hRep t : (fun w => bProj e t w + m c.u t w) =ᵐ[root] M c t := by
    filter_upwards [hQ t, clock_harmonic_representative he hcor.1 hc] with w hq hr
    rw [hr t, hq]
  have hMM : ProductCompensator (M c) (M c) (g e c.u) :=
    productCompensator_congr_process hM hM hRep hRep
      (harmonic_square_compensator hm (hEE c.u c.u) (hBE e c.u))
  have hNN₀ := productCompensator_congr_process (hEnv.1 c.h) (hEnv.1 c.h) hH hH (hEE c.h c.h)
  have hhS := hEnv.1 c.h
  have hNN : ProductCompensator (N c) (N c) (clockVar c) := by
    have hh := rooted_product_mul_left hhS hN
      (productCompensator_comm (rooted_product_mul_left hhS hhS hNN₀ (-2))) (-2)
    apply productCompensator_congr_density hN hN hh (measurable_const.mul (slotPair_measurable 0 0 c.h c.h))
    exact Eventually.of_forall fun η => by change -2 * (-2 * slotPair 0 0 c.h c.h η) = 4 * slotPair 0 0 c.h c.h η; ring
  have hMN₀ := productCompensator_congr_process hM (hEnv.1 c.h) hRep hH
    (harmonic_mixed_compensator hm (hEE c.u c.h) (hBE e c.h))
  have hMN : ProductCompensator (M c) (N c) (clockCross e c) :=
    productCompensator_comm (rooted_product_mul_left hhS hM (productCompensator_comm hMN₀) (-2))
  refine ⟨hMM,hNN,hMN,ginInf_bracketRealization _ _ _ hM hM hMM,
    ginInf_bracketRealization _ _ _ hN hN hNN,ginInf_bracketRealization _ _ _ hM hN hMN,?_,?_⟩
  · unfold clockVar K
    rw [integral_const_mul, integral_slotPair_zero]
    ring
  · unfold clockCross
    rw [integral_const_mul, integral_mixed_zero_of_generator hcor.2.1, mul_zero]

/-- A single spectral mode supplies the full occupation clock and its
continuous brackets in every unit direction. -/
theorem ginInf_formClock :
    ∃ (L : T2.ModeData) (u : RelDom), T2.F2 L u ∧ T2.F3Real T2.fibreData L ∧
      ∀ e : ℂ, ‖e‖ = 1 → ∃ c : ClockData,
        ClockCorrector L e c ∧ FormClock e c ∧ ContinuousBrackets e c := by
  obtain ⟨L,u,h2,h3,hclock⟩ := ginInf_clockCorrector
  refine ⟨L,u,h2,h3,?_⟩
  intro e he
  obtain ⟨c,hcor,hbefore⟩ := hclock e he
  have hc := formClock_of_beforeUnboundedness hbefore
  exact ⟨c,hcor,hc,continuousBrackets_of_clock he hcor hc⟩


/-- Weak convergence of the scaled physical tag and centered occupation
clock to the two independently sampled reference paths. -/
def H8 (e : ℂ) (c : ClockData) (P : ProbabilityMeasure PlanarPath) : Prop :=
  Tendsto (fun T : ℝ≥0 => rootProb.map (macroPath e c T)) atTop (𝓝 (macroLaw P c))

private def projectedRate (e : ℂ) (c : ClockData) (a b : ℝ) : Conf → ℝ :=
  (fun η => a * (a * g e c.u η) + a * (b * clockCross e c η)) +
    (fun η => b * (a * clockCross e c η) + b * (b * clockVar c η))

private theorem rooted_product_mul_right {Z W : RealProcess} {f : Conf → ℝ}
    (hZ : SquareMartingale Z) (hW : SquareMartingale W)
    (hf : ProductCompensator Z W f) (a : ℝ) :
    ProductCompensator Z (fun t w => a * W t w) (fun η => a * f η) :=
  productCompensator_comm (rooted_product_mul_left hW hZ (productCompensator_comm hf) a)

/-- The Cramér–Wold projection has the signed mixed term twice, and the
diagonal rates retain their physical normalization. -/
private theorem projected_compensator {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) (a b : ℝ) :
    SquareMartingale (fun t w => a * M c t w + b * N c t w) ∧
    ProductCompensator (fun t w => a * M c t w + b * N c t w)
      (fun t w => a * M c t w + b * N c t w) (projectedRate e c a b) := by
  have hM := hc.2.2.2.2.2.1
  have hN := clock_N_squareMartingale hc
  have hm := rooted_square_mul_const hM a
  have hn := rooted_square_mul_const hN b
  have hsum := squareMartingale_add hm hn
  have hmm := rooted_product_mul_right hm hM (rooted_product_mul_left hM hM hb.1 a) a
  have hmn := rooted_product_mul_right hm hN (rooted_product_mul_left hM hN hb.2.2.1 a) b
  have hnm := rooted_product_mul_right hn hM
    (rooted_product_mul_left hN hM (productCompensator_comm hb.2.2.1) b) a
  have hnn := rooted_product_mul_right hn hN (rooted_product_mul_left hN hN hb.2.1 b) b
  have hleft := productCompensator_add_left hm hn hm hmm hnm
  have hright := productCompensator_add_left hm hn hn hmn hnn
  have h := productCompensator_add_left hm hn hsum
    (productCompensator_comm hleft) (productCompensator_comm hright)
  refine ⟨hsum, productCompensator_congr_density hsum hsum h ?_ ?_⟩
  · exact ((hb.1.1.const_mul a).const_mul a |>.add
      ((hb.2.2.1.1.const_mul b).const_mul a)).add
      (((hb.2.2.1.1.const_mul a).const_mul b).add ((hb.2.1.1.const_mul b).const_mul b))
  · exact Eventually.of_forall fun η => by
      simp only [projectedRate, Pi.add_apply]

private theorem clockVar_mean {e : ℂ} {c : ClockData} (hb : ContinuousBrackets e c) :
    (∫ η, clockVar c η ∂palmLaw) = 8 * K c :=
  hb.2.2.2.2.2.2.1

private theorem clockCross_mean {e : ℂ} {c : ClockData} (hb : ContinuousBrackets e c) :
    (∫ η, clockCross e c η ∂palmLaw) = 0 :=
  hb.2.2.2.2.2.2.2

/-- The actual clock martingale has the exact second moment on every
deterministic time increment under the completed rooted law. -/
theorem clock_martingale_increment_secondMoment {e : ℂ} {c : ClockData}
    (hc : FormClock e c) (hb : ContinuousBrackets e c) {s t : ℝ≥0} (hst : s ≤ t) :
    let _ : MeasurableSpace JointPath := ambient root
    (∫ w, (N c t w - N c s w)^2 ∂rootCompleted) = (8*K c)*((t:ℝ)-(s:ℝ)) := by
  let : MeasurableSpace JointPath := ambient root
  have hf := hb.2.1
  have hm := clock_N_squareMartingale hc
  have h := (productCompensator_iff_increment hm hm hf.1 hf.2.1).mp hf s t hst univ MeasurableSet.univ
  simp only [setIntegral_univ, ← pow_two] at h
  rw [h, integral_sub (timeDensity_integrable hf.1 hf.2.1 t)
    (timeDensity_integrable hf.1 hf.2.1 s), integral_timeDensity hf.1 hf.2.1,
    integral_timeDensity hf.1 hf.2.1, clockVar_mean hb]
  ring

private theorem projected_mean {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) (a b : ℝ) :
    (∫ η, projectedRate e c a b η ∂palmLaw) = a^2*d + b^2*(8*K c) := by
  have hG := hb.1.2.1
  have hV := hb.2.1.2.1
  have hC := hb.2.2.1.2.1
  have hGa := (hG.const_mul a).const_mul a
  have hCa := (hC.const_mul b).const_mul a
  have hCb := (hC.const_mul a).const_mul b
  have hVb := (hV.const_mul b).const_mul b
  have hs := integral_add (hGa.add hCa) (hCb.add hVb)
  have hl := integral_add hGa hCa
  have hr := integral_add hCb hVb
  simp only [Pi.add_apply] at hs hl hr
  unfold projectedRate
  simp only [Pi.add_apply]
  rw [hs, hl, hr]
  simp only [integral_const_mul, clockCross_mean hb, clockVar_mean hb, hc.2.2.2.2.2.2.2.2]
  ring

open private occInner_integrable from Ginibre.Fluct.RootedMixedBracket

private theorem occurrence_pair_ae_integrable (u v : RelDom) :
    ∀ᵐ η ∂palmLaw, Integrable
      (fun z => inner ℝ (Ginibre.Dyn.RelativeForm.occDer u (η,z))
        (Ginibre.Dyn.RelativeForm.occDer v (η,z))) η.toMeasure :=
  ((Measure.integrable_compProd_iff (occInner_integrable u v).aestronglyMeasurable).mp
    (occInner_integrable u v)).1

private theorem projected_nonneg {e : ℂ} {c : ClockData} (a b : ℝ) :
    ∀ᵐ η ∂palmLaw, 0 ≤ projectedRate e c a b η := by
  filter_upwards [occurrence_pair_ae_integrable c.u c.u, occurrence_pair_ae_integrable c.h c.h,
    occurrence_pair_ae_integrable c.u c.h] with η hu hh huh
  let U (z : ℂ) := Ginibre.Dyn.RelativeForm.occDer c.u (η,z)
  let V (z : ℂ) := Ginibre.Dyn.RelativeForm.occDer c.h (η,z)
  let p := dSlot e c.u η
  let q := dSlot 0 c.h η
  let r := -2*b
  have h₁ := hu.const_mul (a*a)
  have h₂ := huh.const_mul (2*a*r)
  have h₃ := hh.const_mul (r*r)
  have hinner (x y : ℂ) : inner ℝ (a • x + r • y) (a • x + r • y) =
      (a*a)*inner ℝ x x + (2*a*r)*inner ℝ x y + (r*r)*inner ℝ y y := by
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm y x]
    ring
  have hOcc : 0 ≤
      (a*a) * (∫ z, inner ℝ (U z) (U z) ∂η.toMeasure) +
      (2*a*r) * (∫ z, inner ℝ (U z) (V z) ∂η.toMeasure) +
      (r*r) * (∫ z, inner ℝ (V z) (V z) ∂η.toMeasure) := by
    have hp : 0 ≤ ∫ z, inner ℝ (a • U z + r • V z) (a • U z + r • V z) ∂η.toMeasure :=
      integral_nonneg fun _ => real_inner_self_nonneg
    simp_rw [hinner] at hp
    have h12 := integral_add h₁ h₂
    have h123 := integral_add (h₁.add h₂) h₃
    simp only [Pi.add_apply] at h12 h123
    rw [h123, h12] at hp
    simpa only [integral_const_mul] using hp
  have hTag : 0 ≤ (a*a)*inner ℝ p p + (2*a*r)*inner ℝ p q + (r*r)*inner ℝ q q := by
    rw [← hinner]
    exact real_inner_self_nonneg
  unfold projectedRate g clockVar clockCross slotPair
  simp only [Pi.add_apply]
  dsimp only [U, V, p, q, r] at hOcc hTag
  linarith only [hOcc, hTag]

private theorem density_clock_mono_ae {f : Conf → ℝ} (hf : Measurable f)
    (hi : Integrable f palmLaw) (hn : ∀ᵐ η ∂palmLaw, 0 ≤ f η) :
    ∀ᵐ w ∂root, Monotone (fun t => timeDensity f t w) := by
  let h : Conf → ℝ := fun η => max 0 (f η)
  have hm : Measurable h := measurable_const.max hf
  have hfh : f =ᵐ[palmLaw] h := hn.mono fun _ hz => (max_eq_right hz).symm
  have hh : Integrable h palmLaw := hi.congr hfh
  filter_upwards [timeDensity_congr_ae_all hf hm hfh, timeDensity_intervalIntegrable hm hh]
    with w hw hI
  intro s t hst
  change timeDensity f s w ≤ timeDensity f t w
  rw [hw s, hw t]
  unfold timeDensity
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI s) ((hI s).symm.trans (hI t))]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall
    (show (s : ℝ) ≤ (t : ℝ) from hst) fun r => le_max_left _ _)

private theorem pair_history_null (t : ℝ≥0) {U : Set JointPath} (hU : root U = 0) :
    MeasurableSet[pairPast t] U := by
  have he : Uᶜ ∈ ae root := ae_iff.mpr (by simpa using hU)
  let m := Ginibre.Dirichlet.DiffusionUniqueness.past (X := Ginibre.Dyn.TaggedCore.Lab) t
  refine ⟨∅, @MeasurableSet.empty JointPath m, ?_⟩
  filter_upwards [he] with w hw
  simp [show w ∉ U from hw]

private theorem clt_history_martingale {Z : RealProcess} (hZ : PairMartingale Z) :
    Martingale Z RelativeDynkin.history rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  refine ⟨fun t => (hZ.1 t).1.stronglyMeasurable, fun s t hst => ?_⟩
  exact (ae_eq_condExp_of_forall_setIntegral_eq (RelativeDynkin.history.le s) (hZ.1 t).2
    (fun _ _ _ => (hZ.1 s).2.integrableOn) (fun U hU _ => (hZ.2 s t hst U hU).symm)
    (hZ.1 s).1.stronglyMeasurable.aestronglyMeasurable).symm

private theorem pair_eq_ae_transfer {Z W : RealProcess} (hZ : PairMartingale Z)
    (he : ∀ t, Z t =ᵐ[root] W t) (hW : ∀ t, Measurable[pairPast t] (W t)) :
    PairMartingale W := by
  let : MeasurableSpace JointPath := ambient root
  have hEq (t : ℝ≥0) : Z t =ᵐ[rootCompleted] W t := he t
  refine ⟨fun t => ⟨hW t, (hZ.1 t).2.congr (hEq t)⟩, ?_⟩
  intro s t hst U hU
  rw [← integral_congr_ae (ae_restrict_of_ae (hEq t)),
    ← integral_congr_ae (ae_restrict_of_ae (hEq s))]
  exact hZ.2 s t hst U hU

/-- All-path continuous versions suitable for the generic terminal array
theorem, retaining the completed history and the original a.e. values. -/
private theorem clt_continuous_versions {Z : RealProcess} {f : Conf → ℝ}
    (hZ : SquareMartingale Z) (hf : ProductCompensator Z Z f)
    (hmono : ∀ᵐ w ∂root, Monotone (fun t => timeDensity f t w)) :
    ∃ Z' C : RealProcess,
      (∀ w, Continuous (fun t => Z' t w)) ∧
      (∀ w, Continuous (fun t => C t w) ∧ Monotone (fun t => C t w)) ∧
      (∀ᵐ w ∂root, ∀ t, Z' t w = Z t w ∧ C t w = timeDensity f t w) ∧
      Martingale Z' RelativeDynkin.history rootCompleted ∧
      (∀ t, MemLp (Z' t) 2 rootCompleted) ∧
      (∀ t, Measurable[pairPast t] (C t) ∧ Integrable (C t) rootCompleted) ∧
      Martingale (fun t w => (Z' t w)^2 - C t w) RelativeDynkin.history rootCompleted := by
  classical
  let : MeasurableSpace JointPath := ambient root
  let U := {w | ¬ (Continuous (fun t => Z t w) ∧ Continuous (fun t => timeDensity f t w) ∧
    Monotone (fun t => timeDensity f t w))}
  have hU : root U = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hZ.2.2, timeDensity_continuous_ae hf.1 hf.2.1, hmono] with w hw hC hM
    exact fun hn => hn ⟨hw.2, hC, hM⟩
  let Z' (t : ℝ≥0) := Uᶜ.indicator (Z t)
  let C (t : ℝ≥0) := Uᶜ.indicator (timeDensity f t)
  have hP t : MeasurableSet[pairPast t] Uᶜ := (pair_history_null t hU).compl
  have hCm (t : ℝ≥0) := (timeDensity_history hf.1 t).indicator (hP t)
  have hZm (t : ℝ≥0) := (hZ.1.1 t).1.indicator (hP t)
  have hEq : ∀ᵐ w ∂root, ∀ t, Z' t w = Z t w ∧ C t w = timeDensity f t w := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hU] with w hw t
    simp [Z', C, hw]
  refine ⟨Z', C, ?_, ?_, hEq, clt_history_martingale (pair_eq_ae_transfer hZ.1
    (fun t => hEq.mono fun _ hw => (hw t).1.symm) hZm), ?_, ?_, ?_⟩
  · intro w
    by_cases hw : w ∈ U
    · simpa [Z', hw] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
    · have h : Continuous (fun t => Z t w) ∧ Continuous (fun t => timeDensity f t w) ∧
          Monotone (fun t => timeDensity f t w) := not_not.mp hw
      simpa [Z', hw] using h.1
  · intro w
    by_cases hw : w ∈ U
    · have hzero : (fun t => C t w) = (fun _ : ℝ≥0 => (0 : ℝ)) := by
        funext t
        exact indicator_of_notMem (show w ∉ Uᶜ from fun h => h hw) _
      rw [hzero]
      exact ⟨continuous_const, monotone_const⟩
    · have h : Continuous (fun t => Z t w) ∧ Continuous (fun t => timeDensity f t w) ∧
          Monotone (fun t => timeDensity f t w) := not_not.mp hw
      simpa [C, hw] using h.2
  · intro t
    exact MemLp.ae_eq (show Z t =ᵐ[rootCompleted] Z' t from hEq.mono fun _ hw => (hw t).1.symm) (hZ.2.1 t)
  · intro t
    have hA : timeDensity f t =ᵐ[rootCompleted] C t := hEq.mono fun _ hw => (hw t).2.symm
    exact ⟨hCm t, (timeDensity_integrable hf.1 hf.2.1 t).congr hA⟩
  · let W (t : ℝ≥0) := Z' t * Z' t - C t
    have hW (t : ℝ≥0) : Measurable[pairPast t] (W t) :=
      ((hZm t).mul (hZm t)).sub (hCm t)
    have hV (t : ℝ≥0) : (fun w => Z t w * Z t w - timeDensity f t w) =ᵐ[root] W t := by
      filter_upwards [hEq] with w hw
      change Z t w * Z t w - timeDensity f t w = Z' t w * Z' t w - C t w
      rw [(hw t).1, (hw t).2]
    have hh := clt_history_martingale (pair_eq_ae_transfer hf.2.2.2 hV hW)
    have heq : (fun t w => (Z' t w)^2 - C t w) = W := by
      funext t w
      simp only [W, pow_two, Pi.sub_apply, Pi.mul_apply]
    exact heq.symm ▸ hh

private theorem inv_halfPow_sq (T : ℝ≥0) : ((halfPow T)⁻¹)^2 = (T : ℝ)⁻¹ := by
  have hs : (Real.sqrt (T : ℝ)) ^ 2 = (T : ℝ) := Real.sq_sqrt T.2
  exact (inv_pow (halfPow T) 2).trans (congrArg Inv.inv hs)

private theorem real_tendstoInMeasure_zero_of_L1 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ι : Type*} {l : Filter ι}
    {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hL : Tendsto (fun i => ∫ w, |f i w| ∂μ) l (𝓝 0)) :
    TendstoInMeasure μ f l 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs]
  have hb (i : ι) : μ {w | ε ≤ |f i w|} ≤
      ENNReal.ofReal (ε⁻¹ * (∫ w, |f i w| ∂μ)) := by
    rw [← ofReal_measureReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_meas_ge_le_integral_of_nonneg (.of_forall fun w => abs_nonneg (f i w)) (hf i).abs ε
    rwa [← div_eq_inv_mul, le_div_iff₀ hε, mul_comm]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hL.const_mul ε⁻¹))
    (fun _ => bot_le) hb

private theorem projection_terminal_CLT {I : Type} [Fintype I] {e : ℂ} {c : ClockData}
    (hc : FormClock e c) (hb : ContinuousBrackets e c) (a b : I → ℝ≥0) (H : ℝ≥0)
    (hab : ∀ i, a i ≤ b i) (hH : ∀ i, b i ≤ H)
    (hsep : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (p q : I → ℝ) {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop) :
    let m : @ProbabilityMeasure JointPath (ambient root) := ⟨rootCompleted,
      ⟨show root univ = 1 from measure_univ⟩⟩
    let W (i : I) (t : ℝ≥0) (w : JointPath) := p i * M c t w + q i * N c t w
    let v := ∑ i, ((b i - a i : ℝ≥0) : ℝ) * ((p i)^2*d + (q i)^2*(8*K c))
    Tendsto (fun n => @ProbabilityMeasure.map JointPath ℝ (ambient root) _ m (fun w => ∑ i,
      (halfPow (T n))⁻¹ * (W i (T n * b i) w - W i (T n * a i) w)))
      atTop (𝓝 (⟨gaussianReal 0 v.toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  classical
  let : MeasurableSpace JointPath := ambient root
  let : IsProbabilityMeasure rootCompleted := by
    constructor
    change root univ = 1
    exact measure_univ
  let f (i : I) := projectedRate e c (p i) (q i)
  let W (i : I) : RealProcess := fun t w => p i * M c t w + q i * N c t w
  let v := ∑ i, ((b i - a i : ℝ≥0) : ℝ) * ((p i)^2*d + (q i)^2*(8*K c))
  have hv : 0 ≤ v := by
    have hK : 0 ≤ K c := relativeForm.nonneg c.h
    exact Finset.sum_nonneg fun i _ => mul_nonneg (NNReal.coe_nonneg _) (by positivity [diffCoef_pos])
  have hP (i : I) := projected_compensator hc hb (p i) (q i)
  choose Z C h using fun i : I => clt_continuous_versions (hP i).1 (hP i).2
    (density_clock_mono_ae (hP i).2.1 (hP i).2.2.1 (projected_nonneg (p i) (q i)))
  have hZc (i : I) := (h i).1
  have hCc (i : I) := (h i).2.1
  have hEq (i : I) := (h i).2.2.1
  have hZ (i : I) := (h i).2.2.2.1
  have hZ2 (i : I) := (h i).2.2.2.2.1
  have hC (i : I) := (h i).2.2.2.2.2.1
  have hComp (i : I) := (h i).2.2.2.2.2.2
  let Xn (n : ℕ) (i : I) : RealProcess := fun t w => (halfPow (T n))⁻¹ * Z i t w
  let Cn (n : ℕ) (i : I) : RealProcess := fun t w => (T n : ℝ)⁻¹ * C i t w
  let a' (n : ℕ) (i : I) := T n * a i
  let b' (n : ℕ) (i : I) := T n * b i
  let S (n : ℕ) : RealProcess := fun t w => ∑ i, deterministicStep (Xn n i) (a' n i) (b' n i) t w
  let B (n : ℕ) : RealProcess := fun t w => ∑ i, deterministicStep (Cn n i) (a' n i) (b' n i) t w
  have hab' n i : a' n i ≤ b' n i := mul_le_mul_of_nonneg_left (hab i) (T n).2
  have hsep' (n : ℕ) (i j : I) (h : i ≠ j) : b' n i ≤ a' n j ∨ b' n j ≤ a' n i :=
    (hsep i j h).imp (fun h => mul_le_mul_of_nonneg_left h (T n).2) (fun h => mul_le_mul_of_nonneg_left h (T n).2)
  have hN (n : ℕ) :
      Martingale (S n) RelativeDynkin.history rootCompleted ∧
      Martingale (fun t w => (S n t w)^2 - B n t w) RelativeDynkin.history rootCompleted := by
    apply finite_disjoint_step_compensator (a' n) (b' n) (hab' n) (hsep' n)
    · intro i
      exact (hZ i).smul ((halfPow (T n))⁻¹)
    · intro i t
      exact (hZ2 i t).const_mul _
    · intro i
      have hi := (hComp i).smul ((T n : ℝ)⁻¹)
      have hq : (fun t w => (Xn n i t w)^2 - Cn n i t w) =
          ((T n : ℝ)⁻¹) • (fun t w => (Z i t w)^2 - C i t w) := by
        funext t w
        simp only [Xn, Cn, mul_pow, inv_halfPow_sq, Pi.smul_apply, smul_eq_mul, mul_sub]
      exact hq ▸ hi
  have hS2 n t : MemLp (S n t) 2 rootCompleted := by
    apply memLp_finsetSum
    intro i _
    exact ((hZ2 i _).const_mul _).sub ((hZ2 i _).const_mul _)
  have hSc n w : Continuous (fun t => S n t w) := by
    apply continuous_finsetSum
    intro i _
    exact deterministicStep_continuous (Z := Xn n i) (fun w => continuous_const.mul (hZc i w)) _ _ w
  have hBc n w : Continuous (fun t => B n t w) := by
    apply continuous_finsetSum
    intro i _
    exact deterministicStep_continuous (Z := Cn n i) (fun w => continuous_const.mul (hCc i w).1) _ _ w
  have hBm n w : Monotone (fun t => B n t w) := by
    intro s t hst
    apply Finset.sum_le_sum
    intro i _
    exact deterministicStep_monotone (Z := Cn n i) (w := w) (fun r s hrs =>
      mul_le_mul_of_nonneg_left ((hCc i w).2 hrs) (inv_nonneg.mpr (T n).2))
      (hab' n i) hst
  have hBA n (t : ℝ≥0) : Measurable[pairPast t] (B n t) := by
    apply Finset.measurable_sum
    intro i _
    exact (((hC i (min t (b' n i))).1.mono
      (RelativeDynkin.history.mono (min_le_left _ _)) le_rfl).const_mul _).sub
      (((hC i (min t (a' n i))).1.mono
        (RelativeDynkin.history.mono (min_le_left _ _)) le_rfl).const_mul _)
  have hBi n t : Integrable (B n t) rootCompleted := by
    apply integrable_finsetSum
    intro i _
    exact ((hC i _).2.const_mul _).sub ((hC i _).2.const_mul _)
  let Row (n : ℕ) (w : JointPath) := ∑ i,
    scaledClockError (f i) (T n * a i) (T n) (b i - a i) w
  have hRow (n : ℕ) : Integrable (Row n) root := by
    apply integrable_finsetSum
    intro i _
    have hme := (hP i).2.1
    have hin := (hP i).2.2.1
    exact (((raw_density_integrable hme hin _).sub (raw_density_integrable hme hin _)).const_mul _).sub
      (integrable_const _)
  have hRowT : TendstoInMeasure root Row atTop 0 := by
    let : MeasurableSpace JointPath := ContinuousMap.measurableSpace
    apply real_tendstoInMeasure_zero_of_L1 hRow
    simpa only [Function.comp_def, Row] using (finite_clockVariance_L1 f
      (fun i => (hP i).2.1) (fun i => (hP i).2.2.1)
      (fun i L => L * a i) (fun i => b i - a i)).comp hT
  have hmass n : (fun w => B n (T n * H) w - B n 0 w - v) =ᵐ[root] Row n := by
    filter_upwards [ae_all_iff.mpr hEq] with w hw
    have h₀ (i : I) : deterministicStep (Cn n i) (a' n i) (b' n i) 0 w = 0 := by
      simp [deterministicStep]
    have h₁ (i : I) : b' n i ≤ T n * H := mul_le_mul_of_nonneg_left (hH i) (T n).2
    have h₂ (i : I) : T n * a i + T n * (b i - a i) = T n * b i := by
      rw [← mul_add, add_tsub_cancel_of_le (hab i)]
    change (∑ i, deterministicStep (Cn n i) (a' n i) (b' n i) (T n * H) w) -
      (∑ i, deterministicStep (Cn n i) (a' n i) (b' n i) 0 w) - v = Row n w
    simp only [h₀, Finset.sum_const_zero, sub_zero]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change _ - _ = scaledClockError (f i) (T n*a i) (T n) (b i-a i) w
    rw [deterministicStep, min_eq_right (h₁ i), min_eq_right ((hab' n i).trans (h₁ i))]
    have hm : (∫ η, f i η ∂palmLaw) = (p i)^2*d + (q i)^2*(8*K c) :=
      projected_mean hc hb _ _
    simp only [Cn, a', b', Pi.sub_apply, (hw i _).2, scaledClockError, h₂, hm]
    ring
  have hBr : InProb rootCompleted atTop
      (fun n w => B n (T n * H) w - B n 0 w) v := by
    intro ε hε
    rw [tendstoInMeasure_iff_norm] at hRowT
    have h := hRowT ε hε
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun n => ?_)
    change root {w | ε < |B n (T n * H) w - B n 0 w - v|} ≤ root {w | ε ≤ |Row n w|}
    apply measure_mono_ae
    filter_upwards [hmass n] with w heq hw
    exact le_of_lt (heq ▸ hw)
  have ht := continuous_terminal_clt rootCompleted (fun _ => RelativeDynkin.history) S B
    (fun n => T n * H) hv (fun n => (hN n).1) hS2 hSc (fun n => (hN n).2) hBA hBi
    (fun n => .of_forall (hBm n)) hBc hBr
  apply ht.congr
  intro n
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.map_congr
  filter_upwards [show ∀ᵐ w ∂rootCompleted, ∀ i t, Z i t w = W i t w ∧
    C i t w = timeDensity (f i) t w from ae_all_iff.mpr hEq] with w hw
  have hB' (i : I) : b' n i ≤ T n * H := mul_le_mul_of_nonneg_left (hH i) (T n).2
  have hzero (i : I) : deterministicStep (Xn n i) (a' n i) (b' n i) 0 w = 0 := by
    simp [deterministicStep]
  change (∑ i, deterministicStep (Xn n i) (a' n i) (b' n i) (T n * H) w) -
    (∑ i, deterministicStep (Xn n i) (a' n i) (b' n i) 0 w) = _
  simp only [hzero, Finset.sum_const_zero, sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [deterministicStep, min_eq_right (hB' i), min_eq_right ((hab' n i).trans (hB' i))]
  simp only [Xn, Pi.sub_apply, (hw i _).1, W, mul_sub, a', b']


private theorem compactSup_dominates (v : JointPath → ScalarPath) {R t : ℝ≥0}
    (ht : t ≤ R) (w : JointPath) : |v w t| ≤ IntervalSup v 0 R w := by
  apply le_csSup (((isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) R)).image
    (v w).continuous.abs).bddAbove)
  exact ⟨t, ⟨bot_le, ht⟩, rfl⟩

/-- Both scaled endpoint correctors vanish in probability uniformly on
each compact time window. -/
theorem macro_corrector_removal {e : ℂ} {c : ClockData}
    (hc : FormClock e c) (R : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun T : ℝ≥0 => root {w | ∃ t ≤ R,
      ε < max
        |(macroPath e c T w t).1 - (halfPow T)⁻¹ * M c (T*t) w|
        |(macroPath e c T w t).2 - (halfPow T)⁻¹ * N c (T*t) w|})
      atTop (𝓝 0) := by
  let U (T : ℝ≥0) (w : JointPath) := (halfPow T)⁻¹ * IntervalSup c.uPath 0 (T*R) w
  let V (T : ℝ≥0) (w : JointPath) := (halfPow T)⁻¹ * IntervalSup c.hPath 0 (T*R) w
  have hu : InProb root atTop U 0 :=
    RelativePathVersions.intervalSup_negligible hc.1
      (by simpa only [zero_add] using (ginInf_H7MaximalEstimate _ _ _ hc.1 0).1) (fun _ => 0) (fun T => T*R)
      (fun _ => bot_le) ⟨R, .of_forall fun T => by rw [tsub_zero, mul_comm]⟩
  have hv : InProb root atTop V 0 :=
    RelativePathVersions.intervalSup_negligible hc.2.1
      (by simpa only [zero_add] using (ginInf_H7MaximalEstimate _ _ _ hc.2.1 0).1) (fun _ => 0) (fun T => T*R)
      (fun _ => bot_le) ⟨R, .of_forall fun T => by rw [tsub_zero, mul_comm]⟩
  have hu0 := hu (ε/2) (by positivity)
  have hv0 := hv (ε/4) (by positivity)
  simp only [sub_zero] at hu0 hv0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hu0.add hv0) (fun _ => bot_le) (fun T => ?_)
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hc.2.2.2.2.2.2.1] with w hw h
  obtain ⟨t,ht,h⟩ := h
  have hi : 0 ≤ (halfPow T)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have ht' : T*t ≤ T*R := mul_le_mul_of_nonneg_left ht T.2
  have hu1 : |c.uPath w (T*t)| ≤ IntervalSup c.uPath 0 (T*R) w := compactSup_dominates _ ht' _
  have hu2 : |c.uPath w 0| ≤ IntervalSup c.uPath 0 (T*R) w := compactSup_dominates _ bot_le _
  have hv1 : |c.hPath w (T*t)| ≤ IntervalSup c.hPath 0 (T*R) w := compactSup_dominates _ ht' _
  have hv2 : |c.hPath w 0| ≤ IntervalSup c.hPath 0 (T*R) w := compactSup_dominates _ bot_le _
  change ε < max
    |(halfPow T)⁻¹ * scalarDisp e (T*t) w - (halfPow T)⁻¹ * M c (T*t) w|
    |(halfPow T)⁻¹ * (c.clockPath w (T*t) - d * ((T*t : ℝ≥0) : ℝ)) -
      (halfPow T)⁻¹ * N c (T*t) w| at h
  rw [(hw (T*t)).1, ← (hw (T*t)).2.1, (hw (T*t)).2.2] at h
  unfold N at h
  rw [show (halfPow T)⁻¹ * scalarDisp e (T*t) w -
      (halfPow T)⁻¹ * (scalarDisp e (T*t) w + c.uPath w (T*t) - c.uPath w 0) =
      (halfPow T)⁻¹ * (c.uPath w 0 - c.uPath w (T*t)) by ring,
    show (halfPow T)⁻¹ * (2 * (c.hPath w (T*t) - c.hPath w 0 - c.envMart c.h (T*t) w)) -
      (halfPow T)⁻¹ * (-2 * c.envMart c.h (T*t) w) =
      (halfPow T)⁻¹ * 2 * (c.hPath w (T*t) - c.hPath w 0) by ring] at h
  have hU : (halfPow T)⁻¹ * |c.uPath w 0 - c.uPath w (T*t)| ≤ 2 * U T w := by
    calc
      _ ≤ (halfPow T)⁻¹ * (|c.uPath w 0| + |c.uPath w (T*t)|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) hi
      _ ≤ (halfPow T)⁻¹ * (IntervalSup c.uPath 0 (T*R) w * 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hu1, hu2]) hi
      _ = _ := by unfold U; ring
  have hV : (halfPow T)⁻¹ * 2 * |c.hPath w (T*t) - c.hPath w 0| ≤ 4 * V T w := by
    have hi' : 0 ≤ (halfPow T)⁻¹ * 2 := mul_nonneg hi (by norm_num)
    calc
      _ ≤ (halfPow T)⁻¹ * 2 * (|c.hPath w (T*t)| + |c.hPath w 0|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) hi'
      _ ≤ (halfPow T)⁻¹ * 2 * (IntervalSup c.hPath 0 (T*R) w * 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hv1, hv2]) hi'
      _ = _ := by unfold V; ring
  rw [abs_mul, abs_mul ((halfPow T)⁻¹ * 2), abs_of_nonneg hi,
    abs_of_nonneg (mul_nonneg hi (by norm_num : (0:ℝ) ≤ 2))] at h
  rcases lt_max_iff.mp h with h | h
  · exact Or.inl ((by linarith only [h.trans_le hU, le_abs_self (U T w)]) : ε/2 < |U T w|)
  · exact Or.inr ((by linarith only [h.trans_le hV, le_abs_self (V T w)]) : ε/4 < |V T w|)


private theorem wiener_weighted_increment_law {P : ProbabilityMeasure ScalarPath}
    (hP : IsFullRealWiener P) {n : ℕ} (t : Fin (n+1) → ℝ≥0) (ht : Monotone t)
    (h0 : t 0 = 0) (p : Fin n → ℝ) :
    (P : Measure ScalarPath).map (fun w => ∑ i : Fin n, p i * (w (t i.succ) - w (t i.castSucc))) =
      gaussianReal 0 (∑ i : Fin n, (p i ^ 2).toNNReal * (t i.succ - t i.castSucc)) := by
  have hm : Measurable (realIncrementArray t) := measurable_pi_iff.mpr fun _ =>
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hsum : Measurable (fun x : Fin n → ℝ => ∑ i, p i * x i) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _
  have he : (fun w : ScalarPath => ∑ i : Fin n, p i * (w (t i.succ) - w (t i.castSucc))) =
      (fun x : Fin n → ℝ => ∑ i, p i * x i) ∘ realIncrementArray t := rfl
  rw [he, ← Measure.map_map hsum hm, hP.2 n t ht h0]
  exact FDD.gaussianProduct_map_weightedSum _ p

private def macroStepTest {n : ℕ} (t : Fin (n+1) → ℝ≥0)
    (p q : Fin n → ℝ) (w : MacroPath) : ℝ :=
  ∑ i : Fin n, (p i * ((w (t i.succ)).1 - (w (t i.castSucc)).1) +
    q i * ((w (t i.succ)).2 - (w (t i.castSucc)).2))

private theorem continuous_macroStepTest {n : ℕ} (t : Fin (n+1) → ℝ≥0) (p q : Fin n → ℝ) :
    Continuous (macroStepTest t p q) := by
  unfold macroStepTest
  apply continuous_finsetSum
  intro i _
  have ha : Continuous (fun w : MacroPath => w (t i.succ)) := continuous_eval_const _
  have hb : Continuous (fun w : MacroPath => w (t i.castSucc)) := continuous_eval_const _
  exact (continuous_const.mul (ha.fst.sub hb.fst)).add (continuous_const.mul (ha.snd.sub hb.snd))

/-- Linear tests on the independent reference laws have the diagonal
variance, including when the second reference path has zero coefficient. -/
theorem macroStepTest_reference {P : ProbabilityMeasure PlanarPath} (hP : IsFullPlanarWiener P)
    (c : ClockData) {n : ℕ} (t : Fin (n+1) → ℝ≥0) (ht : Monotone t)
    (h0 : t 0 = 0) (p q : Fin n → ℝ) :
    (macroLaw P c : Measure MacroPath).map (macroStepTest t p q) =
      gaussianReal 0 (∑ i : Fin n, ((t i.succ - t i.castSucc : ℝ≥0) : ℝ) *
        ((p i)^2*d + (q i)^2*(8*K c))).toNNReal := by
  let μ : Measure ScalarPath := oneSided P
  let u (i : Fin n) := p i * Real.sqrt d
  let v (i : Fin n) := q i * Real.sqrt (8*K c)
  let X (w : ScalarPath) := ∑ i : Fin n, u i * (w (t i.succ) - w (t i.castSucc))
  let Y (w : ScalarPath) := ∑ i : Fin n, v i * (w (t i.succ) - w (t i.castSucc))
  let D (i : Fin n) := t i.succ - t i.castSucc
  let f (w : ScalarPath × ScalarPath) : MacroPath :=
    ⟨fun t => (Real.sqrt d * w.1 t, Real.sqrt (8*K c) * w.2 t), by fun_prop⟩
  let vx : ℝ≥0 := ∑ i : Fin n, (u i ^ 2).toNNReal * D i
  let vy : ℝ≥0 := ∑ i : Fin n, (v i ^ 2).toNNReal * D i
  have hW := isFullRealWiener_oneSided hP
  have hX : Measurable X := Finset.measurable_sum _ fun i _ =>
    ((ContinuousMap.measurable_eval (t i.succ)).sub (ContinuousMap.measurable_eval (t i.castSucc))).const_mul _
  have hY : Measurable Y := Finset.measurable_sum _ fun i _ =>
    ((ContinuousMap.measurable_eval (t i.succ)).sub (ContinuousMap.measurable_eval (t i.castSucc))).const_mul _
  have hx : HasLaw (fun w : ScalarPath × ScalarPath => X w.1) (gaussianReal 0 vx) (μ.prod μ) := by
    refine ⟨(hX.comp measurable_fst).aemeasurable, ?_⟩
    rw [← Function.comp_def, ← Measure.map_map hX measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
    exact wiener_weighted_increment_law hW t ht h0 u
  have hy : HasLaw (fun w : ScalarPath × ScalarPath => Y w.2) (gaussianReal 0 vy) (μ.prod μ) := by
    refine ⟨(hY.comp measurable_snd).aemeasurable, ?_⟩
    rw [← Function.comp_def, ← Measure.map_map hY measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]
    exact wiener_weighted_increment_law hW t ht h0 v
  have hsum := gaussianReal_add_gaussianReal_of_indepFun (indepFun_prod hX hY) hx hy
  have hcomp : macroStepTest t p q ∘ f =
      (fun w : ScalarPath × ScalarPath => X w.1) + (fun w : ScalarPath × ScalarPath => Y w.2) := by
    funext w
    simp only [Function.comp_apply, macroStepTest, f, X, Y, u, v, Pi.add_apply,
      ContinuousMap.coe_mk, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hK : 0 ≤ K c := relativeForm.nonneg c.h
  have hD : 0 ≤ 8*K c := mul_nonneg (by norm_num) hK
  have hvar : vx + vy = (∑ i : Fin n, (D i : ℝ) * ((p i)^2*d + (q i)^2*(8*K c))).toNNReal := by
    apply NNReal.coe_injective
    have hpos : 0 ≤ ∑ i : Fin n, (D i : ℝ) * ((p i)^2*d + (q i)^2*(8*K c)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (D i).2 (by positivity [diffCoef_pos])
    rw [Real.coe_toNNReal _ hpos]
    simp only [vx, vy, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul,
      u, v, mul_pow,
      Real.sq_sqrt diffCoef_pos.le, Real.sq_sqrt hD,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg (p i)) diffCoef_pos.le),
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg (q i)) hD)]
    ring
  change ((productLaw (oneSided P) (oneSided P)).map f : Measure MacroPath).map _ = _
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (continuous_macroStepTest _ _ _).measurable
    (measurable_macroLawMap c), hcomp]
  change (μ.prod μ).map _ = _
  simpa only [zero_add, hvar, D] using hsum


private def macroEvaluations (s : Finset ℝ≥0) (w : MacroPath) : s → ℝ × ℝ :=
  fun i => w i.val

private theorem continuous_macroEvaluations (s : Finset ℝ≥0) :
    Continuous (macroEvaluations s) :=
  continuous_pi fun i => continuous_eval_const i.val

/-- The finite-evaluation part of the macro limit, including all (possibly
unordered) finite collections of nonnegative times. -/
def H8FiniteEvaluations (e : ℂ) (c : ClockData) (P : ProbabilityMeasure PlanarPath) : Prop :=
  ∀ s : Finset ℝ≥0, Tendsto
    (fun T : ℝ≥0 => (rootProb.map (macroPath e c T)).map (macroEvaluations s)) atTop
    (𝓝 ((macroLaw P c).map (macroEvaluations s)))

/-- The compact-open tightness obligation along every sequence of diverging
real scales, on the original physical pair, including the centered clock. -/
private def H8SequenceTightness (e : ℂ) (c : ClockData) : Prop :=
  ∀ T : ℕ → ℝ≥0, Tendsto T atTop atTop →
    IsTightMeasureSet (Set.range fun n =>
      (rootProb.map (macroPath e c (T n)) : Measure MacroPath))

open private measures_eq_of_finite_evaluations from Ginibre.Fluct.T3ReferenceLaws

private theorem macro_convergence_of_tight {μ : ℕ → ProbabilityMeasure MacroPath}
    {ν : ProbabilityMeasure MacroPath}
    (ht : IsTightMeasureSet (Set.range fun n => (μ n : Measure MacroPath)))
    (hf : ∀ s : Finset ℝ≥0,
      Tendsto (fun n => (μ n).map (macroEvaluations s)) atTop (𝓝 (ν.map (macroEvaluations s)))) :
    Tendsto μ atTop (𝓝 ν) := by
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  have hc : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by
      have he : {((p : ProbabilityMeasure MacroPath) : Measure MacroPath) | p ∈ Set.range μ} =
          Set.range (fun i => (μ i : Measure MacroPath)) := by ext x; simp
      exact he ▸ ht)
  obtain ⟨ν', -, hν' : Tendsto _ _ _⟩ :=
    hc.ultrafilter_le_nhds (U.map μ)
      ((by simp : (U.map μ : Filter (ProbabilityMeasure MacroPath)) ≤ 𝓟 (Set.range μ)).trans
        (monotone_principal subset_closure))
  have hν : ν' = ν := by
    apply measures_eq_of_finite_evaluations
    intro s
    have he : ν'.map (macroEvaluations s) = ν.map (macroEvaluations s) :=
      tendsto_nhds_unique
        ((ProbabilityMeasure.continuous_map (continuous_macroEvaluations s)).continuousAt.tendsto.comp hν')
        ((hf s).mono_left hU)
    change (ν' : Measure MacroPath).map (macroEvaluations s) = (ν : Measure MacroPath).map (macroEvaluations s)
    exact congrArg (fun p : ProbabilityMeasure (s → ℝ × ℝ) => p.toMeasure) he
  simpa only [hν] using hν'

private theorem h8_of_finiteEvaluations_of_tightness {e : ℂ} {c : ClockData}
    {P : ProbabilityMeasure PlanarPath} (hf : H8FiniteEvaluations e c P)
    (ht : H8SequenceTightness e c) : H8 e c P := by
  rw [H8, Filter.tendsto_iff_seq_tendsto]
  intro T hT
  exact macro_convergence_of_tight (ht T hT) (fun s => (hf s).comp hT)


private theorem macroPath_measurable_clt {e : ℂ} {c : ClockData}
    (hc : FormClock e c) (T : ℝ≥0) : Measurable (macroPath e c T) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hX (u : ℝ≥0) : Measurable (X u) := (ContinuousMap.measurable_eval u).fst
  exact ((measurable_const.inner ((hX _).sub (hX 0))).const_mul _).prodMk
    (((ContinuousMap.measurable_eval (T*t)).comp hc.2.2.2.2.1).sub measurable_const |>.const_mul _)

private theorem law_completed_map_eq (f : JointPath → ℝ) (hf : Measurable f) :
    @Measure.map JointPath ℝ (ambient root) _ f rootCompleted = root.map f := by
  apply Measure.ext
  intro U hU
  have hf' : @Measurable JointPath ℝ (ambient root) _ f :=
    hf.mono le_eventuallyMeasurableSpace le_rfl
  rw [@Measure.map_apply JointPath ℝ (ambient root) _ rootCompleted f hf' U hU,
    Measure.map_apply hf hU]
  rfl

private theorem macro_test_raw_map {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (L : ℝ≥0) (f : MacroPath → ℝ) (hf : Measurable f) :
    (root.map (macroPath e c L)).map f = root.map (f ∘ macroPath e c L) :=
  Measure.map_map hf (macroPath_measurable_clt hc L)

private theorem macro_step_error_inMeasure {e : ℂ} {c : ClockData} (hc : FormClock e c)
    {n : ℕ} (t : Fin (n+1) → ℝ≥0) (H : ℝ≥0) (hH : ∀ i, t i ≤ H) (p q : Fin n → ℝ)
    {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop) :
    let S (k : ℕ) (w : JointPath) := ∑ i : Fin n, (halfPow (T k))⁻¹ *
      ((p i * M c (T k*t i.succ) w + q i * N c (T k*t i.succ) w) -
        (p i * M c (T k*t i.castSucc) w + q i * N c (T k*t i.castSucc) w))
    let U (k : ℕ) (w : JointPath) := macroStepTest t p q (macroPath e c (T k) w)
    TendstoInMeasure rootCompleted (U-S) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let C : ℝ := ∑ i : Fin n, (2 * |p i| + 2 * |q i|)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => by positivity
  let δ := ε / (C+1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hd := (macro_corrector_removal hc H δ hδ).comp hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun _ => bot_le) (fun k => ?_)
  change root _ ≤ root _
  apply measure_mono
  intro w hw
  by_contra hbad
  have hgood (r : ℝ≥0) (hr : r ≤ H) :
      max |(macroPath e c (T k) w r).1 - (halfPow (T k))⁻¹ * M c (T k*r) w|
          |(macroPath e c (T k) w r).2 - (halfPow (T k))⁻¹ * N c (T k*r) w| ≤ δ :=
    le_of_not_gt fun h => hbad ⟨r,hr,h⟩
  let U (r : ℝ≥0) := (macroPath e c (T k) w r).1 - (halfPow (T k))⁻¹ * M c (T k*r) w
  let V (r : ℝ≥0) := (macroPath e c (T k) w r).2 - (halfPow (T k))⁻¹ * N c (T k*r) w
  have hU r (hr : r ≤ H) : |U r| ≤ δ := (le_max_left _ _).trans (hgood r hr)
  have hV r (hr : r ≤ H) : |V r| ≤ δ := (le_max_right _ _).trans (hgood r hr)
  have heq : macroStepTest t p q (macroPath e c (T k) w) -
      (∑ i : Fin n, (halfPow (T k))⁻¹ *
        ((p i * M c (T k*t i.succ) w + q i * N c (T k*t i.succ) w) -
          (p i * M c (T k*t i.castSucc) w + q i * N c (T k*t i.castSucc) w))) =
      ∑ i : Fin n, (p i * (U (t i.succ)-U (t i.castSucc)) + q i * (V (t i.succ)-V (t i.castSucc))) := by
    unfold macroStepTest
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [U,V]
    ring
  have hbound (i : Fin n) :
      |p i*(U (t i.succ)-U (t i.castSucc)) + q i*(V (t i.succ)-V (t i.castSucc))| ≤
        (2 * |p i| + 2 * |q i|)*δ := by
    have hu := (abs_sub (U (t i.succ)) (U (t i.castSucc))).trans
      (add_le_add (hU _ (hH i.succ)) (hU _ (hH i.castSucc)))
    have hv := (abs_sub (V (t i.succ)) (V (t i.castSucc))).trans
      (add_le_add (hV _ (hH i.succ)) (hV _ (hH i.castSucc)))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc
      _ ≤ |p i| * (δ+δ) + |q i| * (δ+δ) :=
        add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
      _ = _ := by ring
  have hh : |∑ i : Fin n, (p i * (U (t i.succ)-U (t i.castSucc)) +
      q i * (V (t i.succ)-V (t i.castSucc)))| ≤ C*δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hbound i
  have hcε : C*δ < ε := by
    calc
      C*δ < (C+1)*δ := mul_lt_mul_of_pos_right (by linarith) hδ
      _ = ε := by dsimp [δ]; field_simp
  simp only [mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hw
  rw [heq] at hw
  exact (not_lt_of_ge (hw.trans hh)) hcε

/-- Every deterministic step projection of the physical macro pair
converges to that of the independent reference pair. -/
theorem macroStepTest_tendsto {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) {P : ProbabilityMeasure PlanarPath} (hP : IsFullPlanarWiener P)
    {n : ℕ} (t : Fin (n+1) → ℝ≥0) (ht : Monotone t) (h0 : t 0 = 0) (p q : Fin n → ℝ) :
    Tendsto (fun L : ℝ≥0 => (rootProb.map (macroPath e c L)).map (macroStepTest t p q))
      atTop (𝓝 ((macroLaw P c).map (macroStepTest t p q))) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro T hT
  let S (k : ℕ) (w : JointPath) := ∑ i : Fin n, (halfPow (T k))⁻¹ *
    ((p i * M c (T k*t i.succ) w + q i * N c (T k*t i.succ) w) -
      (p i * M c (T k*t i.castSucc) w + q i * N c (T k*t i.castSucc) w))
  let U (k : ℕ) := macroStepTest t p q ∘ macroPath e c (T k)
  let ref := macroStepTest t p q
  let μ : Measure MacroPath := macroLaw P c
  have hU (k : ℕ) : Measurable (U k) :=
    (continuous_macroStepTest _ _ _).measurable.comp (macroPath_measurable_clt hc _)
  let : MeasurableSpace JointPath := ambient root
  let : IsProbabilityMeasure rootCompleted := ⟨show root univ = 1 from measure_univ⟩
  have hS (k : ℕ) : Measurable (S k) := by
    have hm r := (hc.2.2.2.2.2.1.1.1 r).1.mono (RelativeDynkin.history.le r) le_rfl
    have hn r := ((clock_N_squareMartingale hc).1.1 r).1.mono (RelativeDynkin.history.le r) le_rfl
    apply Finset.measurable_sum
    intro i _
    exact ((((hm _).const_mul _).add ((hn _).const_mul _)).sub
      (((hm _).const_mul _).add ((hn _).const_mul _))).const_mul _
  have hord (i : Fin n) : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  have hsep (i j : Fin n) (h : i ≠ j) :
      t i.succ ≤ t j.castSucc ∨ t j.succ ≤ t i.castSucc := by
    obtain hij | hji := lt_or_gt_of_ne h
    · exact Or.inl (ht (Fin.le_def.mpr (Nat.succ_le_of_lt hij)))
    · exact Or.inr (ht (Fin.le_def.mpr (Nat.succ_le_of_lt hji)))
  have hs := projection_terminal_CLT hc hb (fun i : Fin n => t i.castSucc) (fun i => t i.succ)
    (t (Fin.last n)) hord (fun i => ht (Fin.le_last i.succ)) hsep p q hT
  have hD : TendstoInDistribution S atTop ref (fun _ => rootCompleted) μ := by
    refine ⟨fun k => (hS k).aemeasurable, (continuous_macroStepTest _ _ _).measurable.aemeasurable, ?_⟩
    have he : (macroLaw P c).map ref =
        (⟨gaussianReal 0 (∑ i : Fin n, ((t i.succ - t i.castSucc : ℝ≥0) : ℝ) *
          ((p i)^2*d + (q i)^2*(8*K c))).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ) :=
      ProbabilityMeasure.toMeasure_injective (macroStepTest_reference hP c t ht h0 p q)
    rw [show (⟨μ.map ref, inferInstance⟩ : ProbabilityMeasure ℝ) = (macroLaw P c).map ref from rfl, he]
    exact hs
  have hS' := tendstoInDistribution_of_tendstoInMeasure_sub U ref hD
    (macro_step_error_inMeasure hc t (t (Fin.last n)) (fun i => ht (Fin.le_last i)) p q hT)
    (fun k => (show @Measurable JointPath ℝ (ambient root) _ (U k) from
      (hU k).mono le_eventuallyMeasurableSpace le_rfl).aemeasurable)
  apply hS'.tendsto.congr
  intro k
  let : MeasurableSpace JointPath := ContinuousMap.measurableSpace
  apply ProbabilityMeasure.toMeasure_injective
  change @Measure.map JointPath ℝ (ambient root) _ (U k) rootCompleted =
    (root.map (macroPath e c (T k))).map ref
  exact (law_completed_map_eq (U k) (hU k)).trans
    (macro_test_raw_map hc (T k) ref (continuous_macroStepTest _ _ _).measurable).symm


private def macroGridIncrements {n : ℕ} (t : Fin (n+1) → ℝ≥0) (w : MacroPath) :
    EuclideanSpace ℝ (Fin n × Fin 2) :=
  WithLp.toLp 2 fun i =>
    if i.2 = 0 then (w (t i.1.succ)).1 - (w (t i.1.castSucc)).1
    else (w (t i.1.succ)).2 - (w (t i.1.castSucc)).2

private theorem continuous_macroGridIncrements {n : ℕ} (t : Fin (n+1) → ℝ≥0) :
    Continuous (macroGridIncrements t) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  have ha : Continuous (fun w : MacroPath => w (t i.1.succ)) := continuous_eval_const _
  have hb : Continuous (fun w : MacroPath => w (t i.1.castSucc)) := continuous_eval_const _
  by_cases h : i.2 = 0
  · have hh : Continuous (fun w : MacroPath => (w (t i.1.succ)).1 - (w (t i.1.castSucc)).1) :=
      ha.fst.sub hb.fst
    simpa only [ite_eq_left h] using hh
  · have hh : Continuous (fun w : MacroPath => (w (t i.1.succ)).2 - (w (t i.1.castSucc)).2) :=
      ha.snd.sub hb.snd
    simpa only [ite_eq_right h] using hh

private theorem inner_macroGridIncrements {n : ℕ} (t : Fin (n+1) → ℝ≥0)
    (u : EuclideanSpace ℝ (Fin n × Fin 2)) (w : MacroPath) :
    inner ℝ (macroGridIncrements t w) u = macroStepTest t (fun i => u (i,0)) (fun i => u (i,1)) w := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, macroStepTest, macroGridIncrements]

/-- Joint laws of the entire two-coordinate increment array on an
arbitrary ordered finite grid starting at zero. -/
theorem macroGridIncrements_tendsto {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) {P : ProbabilityMeasure PlanarPath} (hP : IsFullPlanarWiener P)
    {n : ℕ} (t : Fin (n+1) → ℝ≥0) (ht : Monotone t) (h0 : t 0 = 0) :
    Tendsto (fun L : ℝ≥0 => (rootProb.map (macroPath e c L)).map (macroGridIncrements t))
      atTop (𝓝 ((macroLaw P c).map (macroGridIncrements t))) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro L hL
  let ν := macroLaw P c
  let f := macroGridIncrements t
  let X (k : ℕ) := f ∘ macroPath e c (L k)
  have hf : Measurable f := (continuous_macroGridIncrements t).measurable
  have hX (k : ℕ) : Measurable (X k) := hf.comp (macroPath_measurable_clt hc _)
  have hw : TendstoInDistribution X atTop f (fun _ => root) (ν : Measure MacroPath) := by
    apply TendstoInDistribution.of_inner hf.aemeasurable (fun k => (hX k).aemeasurable)
    intro u
    have h (k : ℕ) : Measurable (fun w : JointPath => inner ℝ (X k w) u) :=
      (hX k).inner measurable_const
    refine ⟨fun k => (h k).aemeasurable, (hf.inner measurable_const).aemeasurable, ?_⟩
    have he : (fun w : MacroPath => inner ℝ (f w) u) =
        macroStepTest t (fun i => u (i,0)) (fun i => u (i,1)) := funext (inner_macroGridIncrements t u)
    have hu := (macroStepTest_tendsto hc hb hP t ht h0 (fun i => u (i,0)) (fun i => u (i,1))).comp hL
    change Tendsto (fun k => rootProb.map (fun w => inner ℝ (X k w) u)) atTop
      (𝓝 (ν.map (fun w => inner ℝ (f w) u)))
    rw [he]
    refine hu.congr ?_
    intro k
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (continuous_macroStepTest _ _ _).measurable (macroPath_measurable_clt hc _)]
    change root.map _ = root.map ((fun w : MacroPath => inner ℝ (f w) u) ∘ _)
    rw [he]
  refine hw.tendsto.congr ?_
  intro k
  exact ProbabilityMeasure.toMeasure_injective (Measure.map_map hf (macroPath_measurable_clt hc _)).symm


private theorem prefix_grid_sum {n : ℕ} (j : Fin (n+1)) (x : Fin (n+1) → ℝ) :
    (∑ i : Fin n, if i.val < j.val then x i.succ - x i.castSucc else 0) = x j - x 0 := by
  let z (k : ℕ) := if h : k < n+1 then x ⟨k,h⟩ else 0
  let g (i : ℕ) := if i < j.val then z (i+1)-z i else 0
  have hz (i : Fin n) : (if i.val < j.val then x i.succ - x i.castSucc else 0) = g i.val := by
    have hi : i.val + 1 < n + 1 := i.succ.isLt
    have hj : i.val < n + 1 := i.castSucc.isLt
    simp only [g, z, dite_eq_left hi, dite_eq_left hj]
    rfl
  simp_rw [hz]
  rw [Fin.sum_univ_eq_sum_range g]
  dsimp only [g]
  have hsub : Finset.range j.val ⊆ Finset.range n :=
    Finset.range_subset_range.mpr (Nat.le_of_lt_succ j.isLt)
  rw [← Finset.sum_subset hsub (fun i _ hi => ite_eq_right (fun h => hi (Finset.mem_range.mpr h)))]
  rw [show (∑ i ∈ Finset.range j.val, if i < j.val then z (i+1)-z i else 0) =
      ∑ i ∈ Finset.range j.val, (z (i+1)-z i) from
    Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)]
  rw [Finset.sum_range_sub]
  have hzj : z j.val = x j := by
    unfold z
    rw [dite_eq_left j.isLt]
  have hz0 : z 0 = x 0 := by simp [z]
  rw [hzj, hz0]

private theorem physical_macro_zero_ae {e : ℂ} {c : ClockData} (hc : FormClock e c) (L : ℝ≥0) :
    ∀ᵐ w ∂(rootProb.map (macroPath e c L) : Measure MacroPath), w 0 = 0 := by
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (macroPath_measurable_clt hc L).aemeasurable
    ((ContinuousMap.measurable_eval (0 : ℝ≥0)) (measurableSet_singleton (0 : ℝ × ℝ)))).mpr
  filter_upwards [hc.2.2.2.2.2.2.1,hc.2.2.2.2.2.2.2.1] with w hp h
  have h0 : c.clockPath w 0 = 0 := (hp 0).2.1.symm.trans h.2.1
  simp [macroPath, scalarDisp, h0]

private theorem reference_macro_zero_ae {P : ProbabilityMeasure PlanarPath}
    (hP : IsFullPlanarWiener P) (c : ClockData) :
    ∀ᵐ w ∂(macroLaw P c : Measure MacroPath), w 0 = 0 := by
  let μ : Measure ScalarPath := oneSided P
  have hz : ∀ᵐ w ∂μ, w 0 = 0 := (isFullRealWiener_oneSided hP).1
  let f (w : ScalarPath × ScalarPath) : MacroPath :=
    ⟨fun t => (Real.sqrt d * w.1 t, Real.sqrt (8*K c) * w.2 t), by fun_prop⟩
  have he : ∀ᵐ w ∂μ.prod μ, w.1 0 = 0 ∧ w.2 0 = 0 := by
    have hm : MeasurableSet {w : ScalarPath × ScalarPath | w.1 0 = 0 ∧ w.2 0 = 0} :=
      (measurableSet_eq_fun ((ContinuousMap.measurable_eval _).comp measurable_fst) measurable_const).inter
      (measurableSet_eq_fun ((ContinuousMap.measurable_eval _).comp measurable_snd) measurable_const)
    exact (Measure.ae_prod_iff_ae_ae hm).mpr (hz.mono fun a ha => hz.mono fun b hb => ⟨ha,hb⟩)
  change ∀ᵐ w ∂(μ.prod μ).map f, w 0 = 0
  apply (ae_map_iff (measurable_macroLawMap c).aemeasurable
    ((ContinuousMap.measurable_eval (0 : ℝ≥0)) (measurableSet_singleton (0 : ℝ × ℝ)))).mpr
  exact he.mono fun w hw => by simp [hw.1,hw.2]

/-- The finite evaluations follow from the joint increment laws by
telescoping on a sorted grid containing the evaluation times and zero. -/
theorem macro_finiteEvaluations {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) {P : ProbabilityMeasure PlanarPath} (hP : IsFullPlanarWiener P) :
    H8FiniteEvaluations e c P := by
  classical
  intro s
  let S := insert (0 : ℝ≥0) s
  have h0 : (0 : ℝ≥0) ∈ S := Finset.mem_insert_self _ _
  have hs : 0 < S.card := Finset.card_pos.mpr ⟨0,h0⟩
  let n := S.card - 1
  have hn : S.card = n+1 := by dsimp [n]; omega
  let t : Fin (n+1) → ℝ≥0 := S.orderEmbOfFin hn
  let j (i : s) : Fin (n+1) :=
    (S.orderIsoOfFin hn).symm ⟨i.val, Finset.mem_insert_of_mem i.2⟩
  have ht : Monotone t := (S.orderEmbOfFin hn).monotone
  have ht0 : t 0 = 0 := le_antisymm
    (show t 0 ≤ 0 from
      (ht (bot_le : (0 : Fin (n+1)) ≤ (S.orderIsoOfFin hn).symm ⟨0,h0⟩)).trans_eq
        (congrArg Subtype.val ((S.orderIsoOfFin hn).apply_symm_apply ⟨0,h0⟩))) bot_le
  have hti (i : s) : t (j i) = i.val :=
    congrArg Subtype.val ((S.orderIsoOfFin hn).apply_symm_apply ⟨i.val, Finset.mem_insert_of_mem i.2⟩)
  let D (z : EuclideanSpace ℝ (Fin n × Fin 2)) (i : s) : ℝ × ℝ :=
    (∑ k : Fin n, if k.val < (j i).val then z (k,0) else 0,
     ∑ k : Fin n, if k.val < (j i).val then z (k,1) else 0)
  have hD : Continuous D := by
    apply continuous_pi
    intro i
    have h (a : Fin 2) :
        Continuous (fun z : EuclideanSpace ℝ (Fin n × Fin 2) =>
          ∑ k : Fin n, if k.val < (j i).val then z (k,a) else 0) := by
      apply continuous_finsetSum
      intro k _
      by_cases hb : k.val < (j i).val
      · have hh : Continuous (fun z : EuclideanSpace ℝ (Fin n × Fin 2) => z (k,a)) :=
          PiLp.continuous_apply _ _ (k,a)
        simpa only [ite_eq_left hb] using hh
      · simpa only [ite_eq_right hb] using
          (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin n × Fin 2) => (0 : ℝ)))
    exact (h 0).prodMk (h 1)
  have hEq (w : MacroPath) (hw : w 0 = 0) : D (macroGridIncrements t w) = macroEvaluations s w := by
    funext i
    have hfst := prefix_grid_sum (j i) (fun k => (w (t k)).1)
    have hsnd := prefix_grid_sum (j i) (fun k => (w (t k)).2)
    apply Prod.ext
    · simpa [D, macroGridIncrements, macroEvaluations, hti, ht0, hw] using hfst
    · simpa [D, macroGridIncrements, macroEvaluations, hti, ht0, hw] using hsnd
  have hm := (ProbabilityMeasure.continuous_map hD).continuousAt.tendsto.comp
    (macroGridIncrements_tendsto hc hb hP t ht ht0)
  have hdmap (m : ProbabilityMeasure MacroPath) (hm : ∀ᵐ w ∂(m : Measure MacroPath), w 0 = 0) :
      (m.map (macroGridIncrements t)).map D = m.map (macroEvaluations s) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hD.measurable (continuous_macroGridIncrements t).measurable]
    exact Measure.map_congr (hm.mono fun w hw => hEq w hw)
  rw [hdmap _ (reference_macro_zero_ae hP c)] at hm
  exact hm.congr fun L => hdmap _ (physical_macro_zero_ae hc L)


private abbrev ScalarBox (R : ℝ≥0) := C(Icc (0 : ℝ≥0) R, ℝ)

private def macroCoordBox (R : ℝ≥0) (second : Bool) (w : MacroPath) : ScalarBox R :=
  ⟨fun t => if second then (w t.val).2 else (w t.val).1, by cases second <;> simp <;> fun_prop⟩

private theorem continuous_macroCoordBox (R : ℝ≥0) (second : Bool) :
    Continuous (macroCoordBox R second) := by
  cases second
  · exact (ContinuousMap.continuous_postcomp (⟨Prod.fst, continuous_fst⟩ : C(ℝ×ℝ,ℝ))).comp
      (ContinuousMap.continuous_restrict (Icc 0 R))
  · exact (ContinuousMap.continuous_postcomp (⟨Prod.snd, continuous_snd⟩ : C(ℝ×ℝ,ℝ))).comp
      (ContinuousMap.continuous_restrict (Icc 0 R))

private theorem compact_macro_boxes (K : (i : ℕ × Bool) → Set (ScalarBox i.1))
    (hK : ∀ i, IsCompact (K i)) :
    IsCompact (⋂ i, macroCoordBox i.1 i.2 ⁻¹' K i) := by
  let D := ⋂ i, macroCoordBox i.1 i.2 ⁻¹' K i
  have hD : IsClosed D := isClosed_iInter fun i =>
    (hK i).isClosed.preimage (continuous_macroCoordBox _ _)
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro U hU
  have hin (i : ℕ × Bool) : (U.map (macroCoordBox i.1 i.2) : Filter (ScalarBox i.1)) ≤ 𝓟 (K i) := by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
    exact hU (mem_principal.mpr (iInter_subset _ i))
  choose h hmem hlim using fun i => (hK i).ultrafilter_le_nhds _ (hin i)
  have hex : ∃ w : MacroPath, Tendsto id (U : Filter MacroPath) (𝓝 w) := by
    apply (ContinuousMap.exists_tendsto_compactOpen_iff_forall id).mpr
    intro s hs
    obtain ⟨R, hR⟩ := hs.bddAbove
    obtain ⟨n, hn⟩ := exists_nat_ge R
    let inc : C(s, Icc (0 : ℝ≥0) (n : ℝ≥0)) :=
      ⟨fun r => ⟨r.val, bot_le, (hR r.property).trans hn⟩, by fun_prop⟩
    let : CompactSpace s := isCompact_iff_compactSpace.mp hs
    let merge (x : C(s,ℝ) × C(s,ℝ)) : C(s, ℝ×ℝ) := x.1.prodMk x.2
    have hm : Continuous merge := ContinuousMap.continuous_of_continuous_uncurry merge (by
      dsimp [Function.uncurry, merge]
      fun_prop)
    have h0 : Tendsto (fun w => (macroCoordBox n false w).comp inc) (U : Filter MacroPath)
        (𝓝 ((h (n,false)).comp inc)) :=
      (ContinuousMap.continuous_precomp inc).continuousAt.tendsto.comp (hlim (n,false))
    have h1 : Tendsto (fun w => (macroCoordBox n true w).comp inc) (U : Filter MacroPath)
        (𝓝 ((h (n,true)).comp inc)) :=
      (ContinuousMap.continuous_precomp inc).continuousAt.tendsto.comp (hlim (n,true))
    refine ⟨merge ((h (n,false)).comp inc, (h (n,true)).comp inc), ?_⟩
    exact (hm.continuousAt.tendsto.comp (h0.prodMk_nhds h1)).congr fun w => by
      ext t <;> rfl
  obtain ⟨w, hw⟩ := hex
  refine ⟨w,hD.mem_of_tendsto hw ?_,hw⟩
  exact hU (mem_principal.mpr subset_rfl)

set_option maxHeartbeats 500000 in
private theorem tight_of_macro_boxes {S : Set (Measure MacroPath)}
    (h : ∀ (n : ℕ) (j : Bool), IsTightMeasureSet (Measure.map (macroCoordBox n j) '' S)) :
    IsTightMeasureSet S := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨a, hap, ha⟩ := ENNReal.exists_pos_sum_of_countable' (ne_of_gt hε) (ℕ × Bool)
  have hs (i : ℕ × Bool) := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h i.1 i.2)) (a i) (hap i)
  choose K hK hmass using hs
  refine ⟨⋂ i, macroCoordBox i.1 i.2 ⁻¹' K i, compact_macro_boxes K hK, ?_⟩
  intro μ hμ
  simp only [compl_iInter, ← preimage_compl]
  refine (measure_iUnion_le _).trans ?_
  refine (ENNReal.tsum_le_tsum fun i => ?_).trans ha.le
  have he := Measure.map_apply (μ := μ) (continuous_macroCoordBox i.1 i.2).measurable
    (hK i).isClosed.measurableSet.compl
  exact he.symm.le.trans (hmass i _ ⟨μ,hμ,rfl⟩)

/-- Remaining tightness obligation on the centered clock alone. The
physical tag projection is already tight by T1. -/
def H8ClockBoxTightnessOpen (e : ℂ) (c : ClockData) : Prop :=
  ∀ T : ℕ → ℝ≥0, Tendsto T atTop atTop → ∀ n : ℕ,
    IsTightMeasureSet (Set.range fun k =>
      ((rootProb.map (macroPath e c (T k))).map (macroCoordBox n true) : Measure (ScalarBox n)))

private theorem sequenceTightness_of_clockBoxes {e : ℂ} {c : ClockData}
    (he : ‖e‖ = 1) (hc : FormClock e c) (h : H8ClockBoxTightnessOpen e c) :
    H8SequenceTightness e c := by
  intro T hT
  apply tight_of_macro_boxes
  intro n j
  cases j
  · apply (ginInf_directionalTightness e he n).subset
    rintro μ ⟨_, ⟨k,rfl⟩,rfl⟩
    refine ⟨T k, ?_⟩
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (continuous_macroCoordBox _ _).measurable (macroPath_measurable_clt hc _)]
    rfl
  · exact (h T hT n).subset (by rintro μ ⟨_, ⟨k,rfl⟩,rfl⟩; exact ⟨k,rfl⟩)

private theorem h8_of_clockBoxTightness {e : ℂ} (he : ‖e‖ = 1) {c : ClockData}
    (hc : FormClock e c) (hb : ContinuousBrackets e c)
    {P : ProbabilityMeasure PlanarPath} (hP : IsFullPlanarWiener P)
    (ht : H8ClockBoxTightnessOpen e c) : H8 e c P :=
  h8_of_finiteEvaluations_of_tightness (macro_finiteEvaluations hc hb hP)
    (sequenceTightness_of_clockBoxes he hc ht)

/-- One spectral mode and the same clock witnesses serve all unit
directions and all finite macro evaluation laws. -/
theorem ginInf_formClock_finiteEvaluations :
    ∃ (L : T2.ModeData) (u : RelDom), T2.F2 L u ∧ T2.F3Real T2.fibreData L ∧
      ∀ e : ℂ, ‖e‖ = 1 → ∃ c : ClockData,
        ClockCorrector L e c ∧ FormClock e c ∧ ContinuousBrackets e c ∧
        ∀ P : ProbabilityMeasure PlanarPath, IsFullPlanarWiener P → H8FiniteEvaluations e c P := by
  obtain ⟨L,u,h2,h3,he⟩ := ginInf_formClock
  refine ⟨L,u,h2,h3,?_⟩
  intro e hu
  obtain ⟨c,hcor,hc,hb⟩ := he e hu
  exact ⟨c,hcor,hc,hb,fun P hP => macro_finiteEvaluations hc hb hP⟩

end Ginibre.Fluct.T3
