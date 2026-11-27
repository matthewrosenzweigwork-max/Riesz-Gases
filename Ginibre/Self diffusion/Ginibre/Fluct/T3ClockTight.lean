import Ginibre.Fluct.T3ClockCLT

/-! Compact-window tightness of the centered occupation clock. -/

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology
open Ginibre.Dyn.JointCovariance (JointPath)
open Ginibre.Dirichlet.FiltrationTransportGeneric (ambient)

namespace Ginibre.Fluct.T3

private def excess (r x : ℝ) : ℝ := max (|x| - r) 0

private theorem excess_nonneg (r x : ℝ) : 0 ≤ excess r x := le_max_right _ _

private theorem excess_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (r : ℝ) :
    Integrable (fun x => excess r (f x)) μ :=
  (hf.abs.sub (integrable_const r)).sup (integrable_const 0)

private theorem excess_submartingale {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℕ m₀}
    {Z : ℕ → Ω → ℝ} (hZ : Martingale Z F μ) (r : ℝ) :
    Submartingale (fun n w => excess r (Z n w)) F μ := by
  let H (n : ℕ) (w : Ω) := excess r (Z n w)
  have hI (n : ℕ) : Integrable (H n) μ := excess_integrable (hZ.integrable n) r
  refine ⟨?_, ?_, hI⟩
  · intro n
    let : MeasurableSpace Ω := F n
    exact (((hZ.stronglyMeasurable n).measurable.abs.sub measurable_const).max
      measurable_const).stronglyMeasurable
  intro i j hij
  have hA (w : Ω) : Z j w - r ≤ H j w :=
    (sub_le_sub_right (le_abs_self _) _).trans (le_max_left _ _)
  have hB (w : Ω) : -Z j w - r ≤ H j w :=
    (sub_le_sub_right (neg_le_abs _) _).trans (le_max_left _ _)
  have hm := condExp_mono ((hZ.integrable j).sub (integrable_const r)) (hI j) (.of_forall hA)
    (m := F i)
  have hn := condExp_mono ((hZ.integrable j).neg.sub (integrable_const r)) (hI j) (.of_forall hB)
    (m := F i)
  have h₁ := condExp_sub (hZ.integrable j) (integrable_const (μ := μ) r) (F i)
  have h₂ := condExp_sub (hZ.integrable j).neg (integrable_const (μ := μ) r) (F i)
  filter_upwards [hm, hn, h₁, h₂, hZ.condExp_ae_eq hij, condExp_neg (m := F i) (μ := μ) (Z j),
    condExp_nonneg (μ := μ) (m := F i) (f := H j) (.of_forall fun w => excess_nonneg r (Z j w))]
    with w hm hn hd he hz hh hp
  rw [hd, Pi.sub_apply, condExp_const (F.le i), hz] at hm
  rw [he, Pi.sub_apply, hh, Pi.neg_apply, condExp_const (F.le i), hz] at hn
  change max (|Z i w| - r) 0 ≤ μ[H j | F i] w
  refine max_le ?_ hp
  rcases le_total 0 (Z i w) with hw | hw
  · simpa only [abs_of_nonneg hw] using hm
  · simpa only [abs_of_nonpos hw] using hn

open private Ginibre.Fluct.RelativePathVersions.intervalPoint
  Ginibre.Fluct.RelativePathVersions.intervalPoint_mem
  Ginibre.Fluct.RelativePathVersions.intervalPoint_dense
  from Ginibre.Fluct.RelativePathVersions

private def blockBad {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0)
    (r : ℝ) : Set Ω :=
  {w | ∃ t ∈ Icc a b, 2 * r < |Z t w - Z a w|}

/-- A continuous-time block bound from Doob on nested dyadic meshes.
The terminal payoff removes the linear-size contribution of small increments. -/
private theorem blockBad_mul_le {Ω : Type} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m₀}
    {Z : ℝ≥0 → Ω → ℝ} (hZ : Martingale Z F μ)
    (hCont : ∀ᵐ w ∂μ, Continuous (fun t => Z t w))
    {a b : ℝ≥0} (hab : a ≤ b) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r * μ (blockBad Z a b r) ≤ ENNReal.ofReal
      (∫ w, excess r (Z b w - Z a w) ∂μ) := by
  classical
  let q (n k : ℕ) := Ginibre.Fluct.RelativePathVersions.intervalPoint a b n ⟨min k (2^n), Nat.lt_succ_iff.mpr (min_le_right _ _)⟩
  have hqm (n : ℕ) : Monotone (q n) := by
    intro i j hij
    change a + (b-a) * ((min i (2^n) : ℕ) / (2^n : ℕ)) ≤
      a + (b-a) * ((min j (2^n) : ℕ) / (2^n : ℕ))
    gcongr
  let G (n : ℕ) : Filtration ℕ m₀ :=
    ⟨fun k => F (q n k), fun i j hij => F.mono (hqm n hij), fun _ => F.le _⟩
  let W (n k : ℕ) (w : Ω) := Z (q n k) w - Z a w
  have hWa (n k : ℕ) : a ≤ q n k := (Ginibre.Fluct.RelativePathVersions.intervalPoint_mem hab _ _).1
  have hWi (n k : ℕ) : Integrable (W n k) μ :=
    (hZ.integrable _).sub (hZ.integrable _)
  have hM (n : ℕ) : Martingale (W n) (G n) μ := by
    refine ⟨fun k => (hZ.stronglyMeasurable _).sub
      ((hZ.stronglyMeasurable a).mono (F.mono (hWa n k))), ?_⟩
    intro i j hij
    refine (condExp_sub (hZ.integrable _) (hZ.integrable a) (F (q n i))).trans ?_
    have ha := condExp_of_stronglyMeasurable (F.le (q n i))
      ((hZ.stronglyMeasurable a).mono (F.mono (hWa n i))) (hZ.integrable a)
    rw [ha]
    exact (hZ.condExp_ae_eq (hqm n hij)).sub EventuallyEq.rfl
  let B (n : ℕ) : Set Ω := {w | ∃ k : Fin (2^n+1),
    2 * r < |Z (Ginibre.Fluct.RelativePathVersions.intervalPoint a b n k) w - Z a w|}
  have hBm : Monotone B := by
    apply monotone_nat_of_le_succ
    intro n w hw
    obtain ⟨k,hk⟩ := hw
    let j : Fin (2^(n+1)+1) := ⟨k.val*2, by have := k.2; rw [pow_succ]; omega⟩
    have he : Ginibre.Fluct.RelativePathVersions.intervalPoint a b (n+1) j = Ginibre.Fluct.RelativePathVersions.intervalPoint a b n k := by
      simp [Ginibre.Fluct.RelativePathVersions.intervalPoint, j, pow_succ, mul_div_mul_right]
    exact ⟨j, by rw [he]; exact hk⟩
  have hsub : ∀ᵐ w ∂μ, w ∈ blockBad Z a b r → w ∈ ⋃ n, B n := by
    filter_upwards [hCont] with w hw h
    obtain ⟨t,ht,hlt⟩ := h
    obtain ⟨k,hk⟩ := Ginibre.Fluct.RelativePathVersions.intervalPoint_dense ht
    have hd := (((hw.sub continuous_const).abs.continuousAt.tendsto).comp hk).eventually
      (lt_mem_nhds hlt)
    obtain ⟨n,hn⟩ := hd.exists
    exact mem_iUnion.mpr ⟨n,k n,hn⟩
  have hterminal (n : ℕ) : q n (2^n) = b := by
    simp [q, Ginibre.Fluct.RelativePathVersions.intervalPoint, add_tsub_cancel_of_le hab]
  have hb (n : ℕ) : ENNReal.ofReal r * μ (B n) ≤ ENNReal.ofReal
      (∫ w, excess r (Z b w - Z a w) ∂μ) := by
    let f (k : ℕ) (w : Ω) := excess r (W n k w)
    let S : Set Ω := {w | (r : ℝ) ≤ (Finset.range (2^n+1)).sup'
      Finset.nonempty_range_add_one (fun k => f k w)}
    have hDS : B n ⊆ S := by
      intro w hw
      obtain ⟨k, hk⟩ := hw
      have hq : q n k.val = Ginibre.Fluct.RelativePathVersions.intervalPoint a b n k :=
        congrArg (Ginibre.Fluct.RelativePathVersions.intervalPoint a b n) (Fin.ext (min_eq_left (Nat.lt_succ_iff.mp k.2)))
      have hlim : r ≤ f k.val w := by
        change r ≤ max (|Z (q n k.val) w - Z a w| - r) 0
        rw [hq]
        exact (by linarith : r ≤ |Z (Ginibre.Fluct.RelativePathVersions.intervalPoint a b n k) w - Z a w| - r) |>.trans
          (le_max_left _ _)
      exact hlim.trans (Finset.le_sup' (f := fun k => f k w) (Finset.mem_range.mpr k.2))
    have hd := maximal_ineq (excess_submartingale (hM n) r)
      (fun k w => excess_nonneg r (W n k w)) (ε := r.toNNReal) (2^n)
    have hd' : ENNReal.ofReal r * μ S ≤ ENNReal.ofReal (∫ w in S, f (2^n) w ∂μ) := by
      change (r.toNNReal : ℝ≥0∞) * μ S ≤ _
      simpa only [Real.coe_toNNReal _ hr.le] using hd
    refine ((mul_le_mul_of_nonneg_left (measure_mono hDS) bot_le).trans hd').trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hi := excess_integrable (hWi n (2^n)) r
    simpa only [f,W,hterminal] using
      setIntegral_le_integral hi (.of_forall fun w => excess_nonneg r (W n (2^n) w))
  calc
    _ ≤ ENNReal.ofReal r * μ (⋃ n, B n) := mul_le_mul_of_nonneg_left (measure_mono_ae hsub) bot_le
    _ = ⨆ n, ENNReal.ofReal r * μ (B n) := by
      rw [hBm.directed_le.measure_iUnion, ENNReal.mul_iSup]
    _ ≤ _ := iSup_le hb


private theorem excess_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) (hm : Measurable f)
    {r u : ℝ} (hr : 0 ≤ r) (hu : 0 < u) :
    (∫ w, excess r (f w) ∂μ) ≤ (∫ w, (f w)^2 ∂μ) / u +
      u * μ.real {w | r ≤ |f w|} := by
  let F := {w | r ≤ |f w|}
  have hF : MeasurableSet F := measurableSet_le measurable_const hm.abs
  have hfi : Integrable f μ := hf.integrable (by norm_num)
  have hsq : Integrable (fun w => (f w)^2 / u) μ := hf.integrable_sq.div_const _
  have hi : Integrable (F.indicator (fun _ => u)) μ := (integrable_const u).indicator hF
  have h := integral_mono (excess_integrable hfi r) (hsq.add hi) (fun w => by
    change excess r (f w) ≤ (f w)^2/u + F.indicator (fun _ => u) w
    by_cases hw : w ∈ F
    · rw [indicator_of_mem hw]
      have h₁ : excess r (f w) ≤ |f w| := max_le (sub_le_self _ hr) (abs_nonneg _)
      refine h₁.trans ?_
      rcases le_total |f w| u with hl | hl
      · exact hl.trans (le_add_of_nonneg_left (div_nonneg (sq_nonneg _) hu.le))
      · have hh : |f w| * u ≤ (f w)^2 := by
          calc
            _ ≤ |f w| * |f w| := mul_le_mul_of_nonneg_left hl (abs_nonneg _)
            _ = _ := by rw [← pow_two, sq_abs]
        exact ((le_div_iff₀ hu).mpr hh).trans (le_add_of_nonneg_right hu.le)
    · rw [indicator_of_notMem hw, add_zero]
      have hw' : |f w| < r := lt_of_not_ge hw
      rw [excess, max_eq_right (sub_nonpos.mpr hw'.le)]
      exact div_nonneg (sq_nonneg _) hu.le)
  have hAdd := integral_add hsq hi
  refine h.trans_eq ?_
  calc
    _ = _ := hAdd
    _ = _ := by rw [integral_div, integral_indicator hF, setIntegral_const, smul_eq_mul, mul_comm _ u]

private def scaledN (c : ClockData) (L : ℝ≥0) : RealProcess :=
  fun t w => (halfPow L)⁻¹ * N c (L*t) w

private abbrev completedRootProb : @ProbabilityMeasure JointPath (ambient root) :=
  ⟨rootCompleted, ⟨show root univ = 1 from measure_univ⟩⟩

open private clt_history_martingale inv_halfPow_sq projection_terminal_CLT
  macroCoordBox continuous_macroCoordBox macroPath_measurable_clt physical_macro_zero_ae
  sequenceTightness_of_clockBoxes h8_of_finiteEvaluations_of_tightness
  from Ginibre.Fluct.T3ClockCLT

private theorem scaledN_martingale {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (L : ℝ≥0) :
    let F : Filtration ℝ≥0 (ambient root) :=
      ⟨fun t => RelativeDynkin.history (L*t),
        fun _ _ h => RelativeDynkin.history.mono (mul_le_mul_of_nonneg_left h L.2),
        fun _ => RelativeDynkin.history.le _⟩
    Martingale (scaledN c L) F rootCompleted := by
  intro F
  let : MeasurableSpace JointPath := ambient root
  have h := clt_history_martingale (clock_N_squareMartingale hc).1
  have hM : Martingale (fun t => N c (L*t)) F rootCompleted :=
    ⟨fun t => h.stronglyMeasurable (L*t), fun s t hst =>
      h.condExp_ae_eq (mul_le_mul_of_nonneg_left hst L.2)⟩
  exact hM.smul (halfPow L)⁻¹

private theorem scaledN_continuous_ae {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (L : ℝ≥0) : ∀ᵐ w ∂rootCompleted, Continuous (fun t => scaledN c L t w) := by
  filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from (clock_N_squareMartingale hc).2.2] with w hw
  exact continuous_const.mul (hw.2.comp (continuous_const.mul continuous_id))

private theorem scaledN_memLp {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (L t : ℝ≥0) : MemLp (scaledN c L t) 2 rootCompleted :=
  ((clock_N_squareMartingale hc).2.1 (L*t)).const_mul _

private theorem scaledN_increment_sq_le {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) (L : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b) :
    let _ : MeasurableSpace JointPath := ambient root
    (∫ w, (scaledN c L b w - scaledN c L a w)^2 ∂rootCompleted) ≤
      (8*K c)*((b:ℝ)-(a:ℝ)) := by
  let : MeasurableSpace JointPath := ambient root
  have hK : 0 ≤ K c := Ginibre.Dyn.RelativeForm.relativeForm.nonneg c.h
  by_cases hL : L = 0
  · subst L
    simp only [scaledN, zero_mul, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0),
      integral_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))
  have h := clock_martingale_increment_secondMoment hc hb
    (mul_le_mul_of_nonneg_left hab L.2)
  calc
    _ = (L:ℝ)⁻¹ * ∫ w, (N c (L*b) w - N c (L*a) w)^2 ∂rootCompleted := by
      simp only [scaledN, ← mul_sub, mul_pow, inv_halfPow_sq, integral_const_mul]
    _ ≤ _ := le_of_eq <| by
      rw [h]
      push_cast
      have hp : (L:ℝ) ≠ 0 := by exact_mod_cast hL
      field_simp

private theorem scaledN_increment_limit {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) {L : ℕ → ℝ≥0} (hL : Tendsto L atTop atTop)
    {a b : ℝ≥0} (hab : a ≤ b) :
    Tendsto (fun n => @ProbabilityMeasure.map JointPath ℝ (ambient root) _ completedRootProb
      (fun w => scaledN c (L n) b w - scaledN c (L n) a w)) atTop
      (𝓝 (⟨gaussianReal 0 (((b-a : ℝ≥0) : ℝ)*(8*K c)).toNNReal, inferInstance⟩ :
        ProbabilityMeasure ℝ)) := by
  simpa only [Fintype.sum_unique, zero_mul, zero_pow (by decide : (2:ℕ) ≠ 0), one_pow,
    one_mul, zero_add, scaledN, mul_sub] using
    projection_terminal_CLT (I := Unit) hc hb (fun _ => a) (fun _ => b) b
      (fun _ => hab) (fun _ => le_rfl) (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
      (fun _ => 0) (fun _ => 1) hL

open private Ginibre.Dyn.RootedSDE.gaussian_fourth Ginibre.Dyn.RootedSDE.gaussian_pow_integrable
  from Ginibre.Dyn.RootedSDE

private theorem gaussian_absTail_le (v : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    gaussianReal 0 v {x | r ≤ |x|} ≤ ENNReal.ofReal (3 * (v:ℝ)^2 / r^4) := by
  have hsub : {x : ℝ | r ≤ |x|} ⊆ {x | ENNReal.ofReal (r^4) ≤ ENNReal.ofReal (x^4)} := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    have he : |x|^4 = x^4 := by
      rw [show (4:ℕ) = 2*2 from rfl, pow_mul, sq_abs, ← pow_mul]
    exact he ▸ pow_le_pow_left₀ hr.le hx 4
  refine (measure_mono hsub).trans ?_
  refine (meas_ge_le_lintegral_div (by fun_prop) (ENNReal.ofReal_pos.mpr (pow_pos hr 4)).ne'
    ENNReal.ofReal_ne_top).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (Ginibre.Dyn.RootedSDE.gaussian_pow_integrable v 4)
    (.of_forall fun _ => by positivity), Ginibre.Dyn.RootedSDE.gaussian_fourth, ← ENNReal.ofReal_div_of_pos (pow_pos hr 4)]

private theorem scaledN_tail_eventually {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) {L : ℕ → ℝ≥0} (hL : Tendsto L atTop atTop)
    {a b : ℝ≥0} (hab : a ≤ b) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∀ᶠ n in atTop, rootCompleted {w | r ≤ |scaledN c (L n) b w - scaledN c (L n) a w|} ≤
      ENNReal.ofReal (3 * ((8*K c)*((b:ℝ)-(a:ℝ)))^2 / r^4 + η) := by
  let : MeasurableSpace JointPath := ambient root
  let F : Set ℝ := {x | r ≤ |x|}
  let v := (((b-a : ℝ≥0) : ℝ)*(8*K c)).toNNReal
  let μ (n : ℕ) := completedRootProb.map (fun w => scaledN c (L n) b w - scaledN c (L n) a w)
  have hF : IsClosed F := isClosed_le continuous_const continuous_abs
  have hh := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (scaledN_increment_limit hc hb hL hab) hF
  have hK : 0 ≤ K c := Ginibre.Dyn.RelativeForm.relativeForm.nonneg c.h
  have hv : (v : ℝ) = (8*K c)*((b:ℝ)-(a:ℝ)) := by
    unfold v
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_sub hab, mul_comm]
  have hbnd : atTop.limsup (fun n => (μ n : Measure ℝ) F) ≤
      ENNReal.ofReal (3 * ((8*K c)*((b:ℝ)-(a:ℝ)))^2 / r^4) := by
    refine hh.trans ?_
    change gaussianReal 0 v F ≤ _
    rw [← hv]
    exact gaussian_absTail_le v hr
  have hlt : ENNReal.ofReal (3 * ((8*K c)*((b:ℝ)-(a:ℝ)))^2 / r^4) <
      ENNReal.ofReal (3 * ((8*K c)*((b:ℝ)-(a:ℝ)))^2 / r^4 + η) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hη)
  filter_upwards [eventually_lt_of_limsup_lt (hbnd.trans_lt hlt)] with n hn
  have hm := scaledN_martingale hc (L n)
  have hme : Measurable (fun w => scaledN c (L n) b w - scaledN c (L n) a w) :=
    ((hm.stronglyMeasurable b).measurable.mono (RelativeDynkin.history.le (L n*b)) le_rfl).sub
      ((hm.stronglyMeasurable a).measurable.mono (RelativeDynkin.history.le (L n*a)) le_rfl)
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hme hF.measurableSet] at hn
  exact hn.le


private theorem ofReal_mul_measure_of_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (s : Set Ω) {r v : ℝ} (hr : 0 < r)
    (h : ENNReal.ofReal r * μ s ≤ ENNReal.ofReal v) :
    μ s ≤ ENNReal.ofReal (v/r) := by
  rw [ENNReal.ofReal_div_of_pos hr, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr hr).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h

private theorem scaledN_block_eventually {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) {L : ℕ → ℝ≥0} (hL : Tendsto L atTop atTop)
    {a b : ℝ≥0} (hab : a ≤ b) {r u η : ℝ} (hr : 0 < r) (hu : 0 < u) (hη : 0 < η) :
    ∀ᶠ n in atTop, rootCompleted (blockBad (scaledN c (L n)) a b r) ≤
      ENNReal.ofReal (((8*K c)*((b:ℝ)-(a:ℝ))/u +
        u * (3 * ((8*K c)*((b:ℝ)-(a:ℝ)))^2 / r^4 + η))/r) := by
  let : MeasurableSpace JointPath := ambient root
  let : IsProbabilityMeasure rootCompleted := completedRootProb.2
  filter_upwards [scaledN_tail_eventually hc hb hL hab hr hη] with n hn
  let f (w : JointPath) := scaledN c (L n) b w - scaledN c (L n) a w
  let Q := 3 * ((8*K c)*((b:ℝ)-(a:ℝ)))^2 / r^4 + η
  have hm := scaledN_martingale hc (L n)
  have hF : Measurable f :=
    ((hm.stronglyMeasurable b).measurable.mono (RelativeDynkin.history.le (L n*b)) le_rfl).sub
      ((hm.stronglyMeasurable a).measurable.mono (RelativeDynkin.history.le (L n*a)) le_rfl)
  have hE := blockBad_mul_le hm (scaledN_continuous_ae hc (L n)) hab hr
  apply ofReal_mul_measure_of_le _ hr
  refine hE.trans (ENNReal.ofReal_le_ofReal ((excess_bound
    ((scaledN_memLp hc (L n) b).sub (scaledN_memLp hc (L n) a)) hF hr.le hu).trans ?_))
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hreal : rootCompleted.real {w | r ≤ |f w|} ≤ Q := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq (ENNReal.toReal_ofReal hQ)
  exact add_le_add (div_le_div_of_nonneg_right (scaledN_increment_sq_le hc hb (L n) hab) hu.le)
    (mul_le_mul_of_nonneg_left hreal hu.le)

private def clockScaledPath (c : ClockData) (L : ℝ≥0) (w : JointPath) : ScalarPath :=
  ⟨fun t => (halfPow L)⁻¹ * (c.clockPath w (L*t) - d * ((L*t : ℝ≥0) : ℝ)), by fun_prop⟩

private theorem clockScaledPath_measurable {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (L : ℝ≥0) : Measurable (clockScaledPath c L) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (((ContinuousMap.measurable_eval (L*t)).comp hc.2.2.2.2.1).sub measurable_const).const_mul _

private theorem clockScaledPath_zero_ae {e : ℂ} {c : ClockData} (hc : FormClock e c) (L : ℝ≥0) :
    ∀ᵐ w ∂root, clockScaledPath c L w 0 = 0 := by
  filter_upwards [hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1] with w h₁ h₂
  have hz := (h₁ 0).2.1.symm.trans h₂.2.1
  simp [clockScaledPath, hz]

private def clockRemainderBad (c : ClockData) (L R : ℝ≥0) (r : ℝ) : Set JointPath :=
  {w | ∃ t ≤ R, r < |clockScaledPath c L w t - scaledN c L t w|}

private theorem clockRemainder_tendsto {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (R : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun L : ℝ≥0 => root (clockRemainderBad c L R r)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (macro_corrector_removal hc R r hr) (fun _ => bot_le) (fun L => ?_)
  apply measure_mono
  rintro w ⟨t,ht,hr⟩
  exact ⟨t,ht,hr.trans_le (le_max_right _ _)⟩

/-- On a grid of width h, nearby times lie in a common block of width 2h. -/
private theorem near_times_block (R h : ℝ≥0) (m : ℕ) (hh : 0 < h)
    (hR : R < (m:ℝ≥0)*h) {s t : ℝ≥0} (hs : s ≤ R) (ht : t ≤ R)
    (hst : dist s t ≤ (h:ℝ)) :
    ∃ i : Fin m, s ∈ Icc ((i.val:ℝ≥0)*h) ((i.val+2:ℕ)*h) ∧
      t ∈ Icc ((i.val:ℝ≥0)*h) ((i.val+2:ℕ)*h) := by
  suffices H : ∀ x y : ℝ≥0, x ≤ R → x ≤ y → dist x y ≤ (h:ℝ) →
      ∃ i : Fin m, x ∈ Icc ((i.val:ℝ≥0)*h) ((i.val+2:ℕ)*h) ∧
        y ∈ Icc ((i.val:ℝ≥0)*h) ((i.val+2:ℕ)*h) by
    rcases le_total s t with h | h
    · exact H s t hs h hst
    · obtain ⟨i,hi,hj⟩ := H t s ht h (by rwa [dist_comm])
      exact ⟨i,hj,hi⟩
  intro x y hx hxy hd
  let i := ⌊x/h⌋₊
  have hi : (i:ℝ≥0) ≤ x/h := Nat.floor_le bot_le
  have hix : (i:ℝ≥0)*h ≤ x := (le_div_iff₀ hh).mp hi
  have him : i < m := Nat.cast_lt.mp (hi.trans_lt ((div_lt_iff₀ hh).mpr (hx.trans_lt hR)))
  have hj : x < ((i:ℝ≥0)+1)*h :=
    (div_lt_iff₀ hh).mp (by exact Nat.lt_floor_add_one (x/h))
  have hdy : y ≤ x+h := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hxy))] at hd
    push_cast
    linarith only [hd]
  have hjj : y ≤ ((i+2 : ℕ):ℝ≥0)*h := by
    have hhj : x+h < ((i:ℝ≥0)+1)*h+h := by
      simpa only [add_comm h] using (add_lt_add_right hj h)
    refine hdy.trans (hhj.le.trans_eq ?_)
    push_cast
    ring
  exact ⟨⟨i,him⟩, ⟨hix,hxy.trans hjj⟩,⟨hix.trans hxy,hjj⟩⟩


private theorem clock_asymptotic_oscillation {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) {L : ℕ → ℝ≥0} (hL : Tendsto L atTop atTop)
    (R : ℝ≥0) {ε ζ : ℝ} (hε : 0 < ε) (hζ : 0 < ζ) :
    ∃ h : ℝ≥0, 0 < h ∧ ∀ᶠ n in atTop,
      root ((clockScaledPath c (L n)) ⁻¹' scalarOscillation R h ε) ≤ ENNReal.ofReal ζ := by
  let r : ℝ := ε/8
  have hr : 0 < r := by dsimp [r]; positivity
  let σ := 8*K c
  have hσ : 0 ≤ σ := mul_nonneg (by norm_num) (Ginibre.Dyn.RelativeForm.relativeForm.nonneg c.h)
  let D := (R:ℝ)+1
  have hD : 0 < D := by dsimp [D]; positivity
  let C := 3*(2*σ)^2/r^4+1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (2*σ*D/(r*(ζ/4)))
  let u : ℝ := (k:ℝ)+1
  have hu : 0 < u := by dsimp [u]; positivity
  have huB : 2*σ*D/u < r*(ζ/4) := by
    apply (div_lt_iff₀ hu).mpr
    have hk' := (div_lt_iff₀ (show 0 < r*(ζ/4) by positivity)).mp hk
    dsimp only [u]
    nlinarith only [hk', show 0 < r*(ζ/4) by positivity]
  obtain ⟨j,hj⟩ := exists_nat_gt (u*C*D^2/(r*(ζ/4)))
  let m := j+1
  have hm : 0 < (m:ℝ) := by dsimp [m]; positivity
  have hmB : u*C*D^2/(m:ℝ) < r*(ζ/4) := by
    apply (div_lt_iff₀ hm).mpr
    have hj' := (div_lt_iff₀ (show 0 < r*(ζ/4) by positivity)).mp hj
    dsimp only [m]
    push_cast
    nlinarith only [hj', show 0 < r*(ζ/4) by positivity]
  let h : ℝ≥0 := (R+1)/(m:ℝ≥0)
  have hh : 0 < h := by dsimp [h]; positivity
  have hhCast : (h:ℝ) = D/(m:ℝ) := by simp [h,D]
  have hm_h : (m:ℝ≥0)*h = R+1 := by
    dsimp only [h]
    rw [mul_comm, div_mul_cancel₀ _ (by exact_mod_cast hm.ne')]
  have hR : R < (m:ℝ≥0)*h := by rw [hm_h]; exact lt_add_of_pos_right _ zero_lt_one
  let a (i : Fin m) : ℝ≥0 := (i.val:ℝ≥0)*h
  let b (i : Fin m) : ℝ≥0 := ((i.val+2:ℕ):ℝ≥0)*h
  have hab (i : Fin m) : a i ≤ b i := by
    apply mul_le_mul_of_nonneg_right _ h.2
    exact Nat.cast_le.mpr (Nat.le_add_right i.val 2)
  have hba (i : Fin m) : (b i:ℝ)-(a i:ℝ) = 2*(h:ℝ) := by
    simp only [a,b,NNReal.coe_mul,NNReal.coe_natCast]
    push_cast
    ring
  let B := ((2*σ*(h:ℝ))/u+u*C*(h:ℝ)^2)/r
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hEach (i : Fin m) :
      ∀ᶠ n in atTop, root (blockBad (scaledN c (L n)) (a i) (b i) r) ≤ ENNReal.ofReal B := by
    have hEv := scaledN_block_eventually hc hb hL (hab i) hr hu
      (show 0 < (h:ℝ)^2 by exact pow_pos (NNReal.coe_pos.mpr hh) 2)
    filter_upwards [hEv] with n hn
    change root (blockBad (scaledN c (L n)) (a i) (b i) r) ≤ _ at hn
    rw [hba i] at hn
    change _ ≤ ENNReal.ofReal ((σ * (2 * ↑h) / u + u * (3 * (σ * (2 * ↑h)) ^ 2 / r ^ 4 + ↑h ^ 2)) / r) at hn
    apply hn.trans_eq
    congr 1
    dsimp only [B,C]
    ring
  have hLim := ((clockRemainder_tendsto hc R (show 0 < 2*r by positivity)).comp hL).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (show 0 < ζ/2 by positivity)))
  refine ⟨h,hh,?_⟩
  filter_upwards [Filter.eventually_all.mpr hEach, hLim] with n hn hrem
  have hSub : (clockScaledPath c (L n)) ⁻¹' scalarOscillation R h ε ⊆
      clockRemainderBad c (L n) R (2*r) ∪ ⋃ i : Fin m, blockBad (scaledN c (L n)) (a i) (b i) r := by
    intro w hw
    obtain ⟨s,hs,t,ht,hst,hst'⟩ := hw
    by_contra hbad
    have hr₁ : |clockScaledPath c (L n) w s-scaledN c (L n) s w| ≤ 2*r :=
      le_of_not_gt fun h => hbad (Or.inl ⟨s,hs,h⟩)
    have hr₂ : |clockScaledPath c (L n) w t-scaledN c (L n) t w| ≤ 2*r :=
      le_of_not_gt fun h => hbad (Or.inl ⟨t,ht,h⟩)
    obtain ⟨i,his,hit⟩ := near_times_block R h m hh hR hs ht hst
    have h₁ : |scaledN c (L n) s w-scaledN c (L n) (a i) w| ≤ 2*r :=
      le_of_not_gt fun hh => hbad (Or.inr (mem_iUnion.mpr ⟨i,s,his,hh⟩))
    have h₂ : |scaledN c (L n) t w-scaledN c (L n) (a i) w| ≤ 2*r :=
      le_of_not_gt fun hh => hbad (Or.inr (mem_iUnion.mpr ⟨i,t,hit,hh⟩))
    have hdist := dist_triangle4 (clockScaledPath c (L n) w t)
      (scaledN c (L n) t w) (scaledN c (L n) (a i) w) (scaledN c (L n) s w)
    have hdist' := dist_triangle (clockScaledPath c (L n) w t)
      (scaledN c (L n) s w) (clockScaledPath c (L n) w s)
    rw [dist_comm (scaledN c (L n) (a i) w) (scaledN c (L n) s w)] at hdist
    rw [dist_comm (scaledN c (L n) s w) (clockScaledPath c (L n) w s)] at hdist'
    simp only [Real.dist_eq] at hdist hdist'
    dsimp only [r] at *
    linarith only [hst', h₁, h₂, hr₁, hr₂, hdist, hdist']
  have hSum : root (⋃ i : Fin m, blockBad (scaledN c (L n)) (a i) (b i) r) ≤ ENNReal.ofReal (ζ/2) := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hn).trans ?_)
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine le_of_mul_le_mul_right ?_ hr
    have he : (m:ℝ)*B*r = 2*σ*D/u + u*C*D^2/(m:ℝ) := by
      dsimp only [B]
      rw [hhCast]
      field_simp
    calc
      _ = _ := he
      _ ≤ _ := by linarith only [huB,hmB]
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
  calc
    _ ≤ ENNReal.ofReal (ζ/2)+ENNReal.ofReal (ζ/2) := add_le_add hrem.le hSum
    _ = ENNReal.ofReal ζ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf


private theorem scalarOscillation_mono (R : ℝ≥0) {δ δ' : ℝ≥0} (h : δ ≤ δ') (ε : ℝ) :
    scalarOscillation R δ ε ⊆ scalarOscillation R δ' ε := by
  rintro w ⟨s,hs,t,ht,hd,hw⟩
  exact ⟨s,hs,t,ht,hd.trans (NNReal.coe_le_coe.mpr h),hw⟩

private theorem clock_uniform_oscillation {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) {L : ℕ → ℝ≥0} (hL : Tendsto L atTop atTop)
    (R : ℝ≥0) {ε ζ : ℝ} (hε : 0 < ε) (hζ : 0 < ζ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ n,
      root ((clockScaledPath c (L n)) ⁻¹' scalarOscillation R δ ε) ≤ ENNReal.ofReal ζ := by
  obtain ⟨δ,hδ,h⟩ := clock_asymptotic_oscillation hc hb hL R hε hζ
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hFixed (i : Fin N) : ∀ᶠ m : ℕ in atTop,
      root ((clockScaledPath c (L i)) ⁻¹' scalarOscillation R (1/(m+1)) ε) ≤ ENNReal.ofReal ζ := by
    have hm := (scalarOscillation_tendsto
      (ν := root.map (clockScaledPath c (L i))) R hε).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hζ))
    filter_upwards [hm] with m hm
    rw [Measure.map_apply (clockScaledPath_measurable hc _) (scalarOscillation_measurable _ _ _)] at hm
    exact hm.le
  obtain ⟨m,hm⟩ := (Filter.eventually_all.mpr hFixed).exists
  refine ⟨min δ (1/(m+1)), lt_min hδ (by positivity), fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (measure_mono (preimage_mono (scalarOscillation_mono R (min_le_left _ _) ε))).trans (hN n hn)
  · exact (measure_mono (preimage_mono (scalarOscillation_mono R (min_le_right _ _) ε))).trans
      (hm ⟨n, Nat.lt_of_not_ge hn⟩)

private theorem scalar_bound_of_modulus {w : ScalarPath} {R δ : ℝ≥0} (hw : w 0 = 0)
    {m : ℕ} (hm : 0 < m) (hR : R ≤ (m:ℝ≥0)*δ)
    (hmod : w ∉ scalarOscillation R δ 1) {t : ℝ≥0} (ht : t ≤ R) :
    |w t| ≤ (m:ℝ) := by
  let q (k : ℕ) : ℝ≥0 := (k:ℝ≥0)*(t/(m:ℝ≥0))
  have hm' : 0 < (m:ℝ≥0) := Nat.cast_pos.mpr hm
  have hside : t/(m:ℝ≥0) ≤ δ := by
    apply (div_le_iff₀ hm').mpr
    simpa only [mul_comm δ] using ht.trans hR
  have hq (k : ℕ) (hk : k ≤ m) : q k ≤ t := by
    calc
      _ ≤ (m:ℝ≥0)*(t/(m:ℝ≥0)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) bot_le
      _ = t := mul_div_cancel₀ _ hm'.ne'
  have hstep (k : ℕ) : q (k+1) = q k + t/(m:ℝ≥0) := by
    simp only [q,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  have hdiff (k : ℕ) : dist (q k) (q (k+1)) ≤ (δ:ℝ) := by
    rw [hstep, NNReal.dist_eq, NNReal.coe_add, sub_add_cancel_left,
      abs_neg, abs_of_nonneg (NNReal.coe_nonneg _)]
    exact NNReal.coe_le_coe.mpr hside
  have he (k : ℕ) (hk : k ≤ m) : |w (q k)| ≤ (k:ℝ) := by
    induction k with
    | zero => simp [q,hw]
    | succ k ih =>
        have hb : |w (q (k+1)) - w (q k)| ≤ 1 := le_of_not_gt fun h =>
          hmod ⟨q k,(hq k (by omega)).trans ht,q (k+1),(hq _ hk).trans ht,hdiff k,h⟩
        calc
          _ ≤ |w (q (k+1)) - w (q k)| + |w (q k)| := by
            simpa only [Real.dist_eq, sub_zero] using dist_triangle (w (q (k+1))) (w (q k)) 0
          _ ≤ 1 + (k:ℝ) := add_le_add hb (ih (by omega))
          _ = _ := by push_cast; ring
  have hqm : q m = t := mul_div_cancel₀ _ hm'.ne'
  simpa only [hqm] using he m le_rfl

private abbrev ClockBox (R : ℝ≥0) := C(Icc (0:ℝ≥0) R, ℝ)

private def clockBoxRestrict (R : ℝ≥0) : ScalarPath → ClockBox R :=
  ContinuousMap.restrict (Icc 0 R)

private def clockCompactSet (R : ℝ≥0) (B : ℝ) (δ : ℕ → ℝ≥0) : Set (ClockBox R) :=
  {w | (∀ t, dist (w t) 0 ≤ B) ∧
    ∀ (n : ℕ) (s t : Icc (0:ℝ≥0) R), dist s t ≤ (δ n:ℝ) →
      dist (w s) (w t) ≤ (1:ℝ)/(n+1)}

private theorem clockCompactSet_compact {R : ℝ≥0} {B : ℝ} {δ : ℕ → ℝ≥0}
    (hδ : ∀ n, 0 < δ n) : IsCompact (clockCompactSet R B δ) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact (Icc (0:ℝ≥0) R) ℝ
  let S := e '' clockCompactSet R B δ
  have hClosed : IsClosed (clockCompactSet R B δ) := by
    change IsClosed
      ({w : ClockBox R | ∀ t, dist (w t) 0 ≤ B} ∩
        {w : ClockBox R | ∀ (n : ℕ) (s t : Icc (0:ℝ≥0) R), dist s t ≤ (δ n:ℝ) →
          dist (w s) (w t) ≤ (1:ℝ)/(n+1)})
    apply IsClosed.inter
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_le (by fun_prop) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  have hEq : Equicontinuous ((↑) : S → Icc (0:ℝ≥0) R → ℝ) := by
    intro s
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨n,hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hε)).exists
    refine ⟨δ n, NNReal.coe_pos.mpr (hδ n), fun t ht w => ?_⟩
    obtain ⟨v,hv,hvw⟩ := w.property
    rw [← hvw]
    rw [dist_comm]
    exact (hv.2 n t s ht.le).trans_lt hn
  have hS := BoundedContinuousFunction.arzela_ascoli₂ _ (isCompact_closedBall (0:ℝ) B)
      S (e.toHomeomorph.isClosedMap _ hClosed)
      (fun f t hf => by obtain ⟨w,hw,rfl⟩ := hf; exact hw.1 t) hEq
  have he : e.symm '' S = clockCompactSet R B δ := by
    change e.symm '' (e '' clockCompactSet R B δ) = _
    rw [image_image]
    simp
  rw [← he]
  exact hS.image e.symm.isometry.continuous

private theorem clock_box_tight {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) {L : ℕ → ℝ≥0} (hL : Tendsto L atTop atTop)
    (R : ℝ≥0) : IsTightMeasureSet (range fun k => root.map (clockBoxRestrict R ∘ clockScaledPath c (L k))) := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨v,hv,hSum⟩ := ENNReal.exists_pos_sum_of_countable' (ne_of_gt hε) (Option ℕ)
  let η (i : Option ℕ) : ℝ := (min (v i) 1).toReal
  have hη (i) : 0 < η i :=
    ENNReal.toReal_pos (ne_of_gt (lt_min (hv i) zero_lt_one))
      (ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top))
  have hηv (i) : ENNReal.ofReal (η i) ≤ v i := by
    dsimp [η]
    rw [ENNReal.ofReal_toReal (ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top))]
    exact min_le_left _ _
  let b : Option ℕ → ℝ := fun i => i.elim 1 (fun n => 1/(n+1))
  have hpos (i) : 0 < b i := by
    cases i with
    | none => norm_num [b]
    | some n => dsimp [b]; positivity
  choose δ hδ hBd using fun i =>
    clock_uniform_oscillation hc hb hL R (hpos i) (hη i)
  obtain ⟨j,hj⟩ := exists_nat_ge (R / δ none)
  let m : ℕ := j+1
  have hm : 0 < m := Nat.succ_pos _
  have hR : R ≤ (m:ℝ≥0)*δ none :=
    (div_le_iff₀ (hδ none)).mp (hj.trans (Nat.cast_le.mpr (Nat.le_succ _)))
  let S := clockCompactSet R (m:ℝ) (δ ∘ some)
  have hS := clockCompactSet_compact (R := R) (B := (m:ℝ)) (fun n => hδ (some n))
  refine ⟨S,hS,?_⟩
  rintro _ ⟨k,rfl⟩
  let W := clockScaledPath c (L k)
  have hMeas : Measurable (clockBoxRestrict R ∘ W) :=
    (ContinuousMap.continuous_restrict (Icc (0:ℝ≥0) R)).measurable.comp (clockScaledPath_measurable hc _)
  change (root.map (clockBoxRestrict R ∘ W)) Sᶜ ≤ ε
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  rw [Measure.map_apply hMeas hSm.compl]
  have hsub : ∀ᵐ w ∂root, w ∈ (clockBoxRestrict R ∘ W) ⁻¹' Sᶜ →
      w ∈ ⋃ i : Option ℕ, W ⁻¹' scalarOscillation R (δ i) (b i) := by
    filter_upwards [clockScaledPath_zero_ae hc (L k)] with w hw hbad
    by_contra h
    apply hbad
    constructor
    · intro t
      have hnot : W w ∉ scalarOscillation R (δ none) 1 :=
        fun hn => h (mem_iUnion.mpr ⟨none,hn⟩)
      simpa only [clockBoxRestrict, Function.comp_apply, ContinuousMap.restrict_apply, Real.dist_eq,
        sub_zero] using scalar_bound_of_modulus hw hm hR hnot t.2.2
    · intro n s t hst
      have hnot : W w ∉ scalarOscillation R (δ (some n)) (1/(n+1)) :=
        fun hn => h (mem_iUnion.mpr ⟨some n,hn⟩)
      change dist (W w s.val) (W w t.val) ≤ _
      rw [dist_comm, Real.dist_eq]
      exact le_of_not_gt fun hlt => hnot ⟨s.val,s.2.2,t.val,t.2.2,hst,hlt⟩
  refine (measure_mono_ae hsub).trans ((measure_iUnion_le _).trans ?_)
  exact (ENNReal.tsum_le_tsum fun i => (hBd i k).trans (hηv i)).trans hSum.le

/-- The compact restrictions of the centered occupation clock are tight along every diverging scale sequence. -/
theorem ginInf_clockBoxTightness {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (hb : ContinuousBrackets e c) : H8ClockBoxTightnessOpen e c := by
  intro T hT n
  apply (clock_box_tight hc hb hT (n:ℝ≥0)).subset
  rintro _ ⟨k,rfl⟩
  refine ⟨k,?_⟩
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_macroCoordBox _ _).measurable (macroPath_measurable_clt hc _)]
  rfl

/-- H8 follows from compact-clock tightness for the original clock and the supplied Wiener law. -/
theorem h8_of_clockBoxTightness {e : ℂ} (he : ‖e‖ = 1) {c : ClockData}
    (hc : FormClock e c) (hb : ContinuousBrackets e c)
    {P : ProbabilityMeasure PlanarPath} (hP : IsFullPlanarWiener P)
    (ht : H8ClockBoxTightnessOpen e c) : H8 e c P :=
  h8_of_finiteEvaluations_of_tightness (macro_finiteEvaluations hc hb hP)
    (sequenceTightness_of_clockBoxes he hc ht)

/-- One spectral mode and the original form-clock witnesses realize the joint macro-path limit
against every full planar Wiener reference law. -/
theorem ginInf_H8 :
    ∃ (L : T2.ModeData) (u : Ginibre.Dyn.RelativeForm.RelDom),
      T2.F2 L u ∧ T2.F3Real T2.fibreData L ∧
      ∀ e : ℂ, ‖e‖ = 1 → ∃ c : ClockData,
        ClockCorrector L e c ∧ FormClock e c ∧ ContinuousBrackets e c ∧
        ∀ P : ProbabilityMeasure PlanarPath, IsFullPlanarWiener P → H8 e c P := by
  obtain ⟨L,u,h2,h3,h⟩ := ginInf_formClock
  refine ⟨L,u,h2,h3,fun e he => ?_⟩
  obtain ⟨c,hcor,hc,hb⟩ := h e he
  exact ⟨c,hcor,hc,hb,fun P hP =>
    h8_of_clockBoxTightness he hc hb hP (ginInf_clockBoxTightness hc hb)⟩


/-- A pointwise affine approximation at two bracketing times controls the
normalized strict inverse, including when the clock has flat intervals. -/
theorem window_inverse_sandwich {a : ℝ≥0 → ℝ}
    (ha : Continuous a) (hm : Monotone a) (h0 : a 0 = 0)
    (hTop : Tendsto a atTop atTop) (v l u : ℝ≥0)
    {m r s y δ : ℝ} (hr : 0 < r)
    (hl : (l:ℝ) = m + r*(y-δ)) (hu : (u:ℝ) = m + r*(y+δ))
    (hLower : |a l - ((v:ℝ)-r*s*δ)| < r*s*δ)
    (hUpper : |a u - ((v:ℝ)+r*s*δ)| < r*s*δ) :
    |(((strictClockInverse a v):ℝ) - m) / r - y| ≤ δ := by
  have havl : a l ≤ v := by linarith only [(abs_lt.mp hLower).2]
  have havu : (v:ℝ) < a u := by linarith only [(abs_lt.mp hUpper).1]
  have hleft := NNReal.coe_le_coe.mpr ((le_strictClockInverse_iff ha hm h0 hTop v l).mpr havl)
  have hright := NNReal.coe_le_coe.mpr
    ((strictClockInverse_lt_iff ha hm h0 hTop v u).mpr havu).le
  rw [hl] at hleft
  rw [hu] at hright
  have hLow := (le_div_iff₀ hr).mpr (show (y-δ)*r ≤ ((strictClockInverse a v):ℝ)-m by
    linarith only [hleft])
  have hUp := (div_le_iff₀ hr).mpr (show ((strictClockInverse a v):ℝ)-m ≤ (y+δ)*r by
    linarith only [hright])
  exact abs_le.mpr ⟨by linarith only [hLow], by linarith only [hUp]⟩

/-- Pathwise identity for the local physical error on the original rooted
DDS coupling. The two martingale evaluations use the strict inverse of
the same occupation clock. -/
theorem localError_eq_martingale_window {e : ℂ} {c : ClockData} {B : JointPath → ScalarPath}
    (hc : FormClock e c) (hB : DDS e c B) :
    ∀ᵐ w ∂root, ∀ (T t : ℝ≥0) (a b : ℝ) (x : Icc a b),
      localError e B T t a b w x =
        (quarterPow T)⁻¹ *
          (M c (localTime T t x.val) w - M c (tau e c (d.toNNReal * localTime T t x.val) w) w -
            (c.uPath w (localTime T t x.val) - c.uPath w 0)) := by
  filter_upwards [hc.2.2.2.2.2.2.1, hB.2.2.1] with w hClock hDDS
  intro T t a b x
  let q := localTime T t x.val
  have hM := (hClock q).1
  have hInverse := (hDDS.2.1 (d.toNNReal * q)).2
  change (quarterPow T)⁻¹ * (scalarDisp e q w - B w (d.toNNReal * q)) = _
  rw [hInverse]
  congr 1
  linarith only [hM]


/-- The pinned corrector has negligible supremum at scale `T^(1/4)`
on moving windows of physical width `O(sqrt T)`. -/
theorem window_corrector_sup_negligible {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (a b : ℝ≥0 → ℝ≥0) (hab : ∀ T, a T ≤ b T)
    (hwidth : ∃ C : ℝ≥0, ∀ᶠ T in atTop, b T-a T ≤ C*NNReal.sqrt T) :
    InProb root atTop (fun (T : ℝ≥0) w =>
      (quarterPow T)⁻¹ * IntervalSup c.uPath (a T) (b T) w) 0 := by
  obtain ⟨C, hC⟩ := hwidth
  have hpow : Tendsto (fun r : ℝ≥0 => r^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hlen : ∃ C : ℝ≥0, ∀ᶠ r in atTop, b (r^2)-a (r^2) ≤ C*r := by
    refine ⟨C, ?_⟩
    filter_upwards [hpow.eventually hC] with r hr
    simpa only [NNReal.sqrt_sq] using hr
  have hL2 : MemLp (IntervalSup c.uPath 0 1) 2 root := by
    simpa only [zero_add] using (ginInf_H7MaximalEstimate _ _ _ hc.1 0).1
  have hIP := RelativePathVersions.intervalSup_negligible hc.1 hL2
    (fun r => a (r^2)) (fun r => b (r^2)) (fun r => hab _) hlen
  have hSqrt : Tendsto NNReal.sqrt atTop atTop := by
    apply NNReal.tendsto_coe_atTop.mp
    simpa only [Function.comp_def, id_eq, Real.coe_sqrt] using
      (Real.tendsto_sqrt_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id))
  intro ε hε
  simpa only [Function.comp_def, NNReal.sq_sqrt, quarterPow, halfPow, Real.coe_sqrt]
    using (hIP ε hε).comp hSqrt

end Ginibre.Fluct.T3
