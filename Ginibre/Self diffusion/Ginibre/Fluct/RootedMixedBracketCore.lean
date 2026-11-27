import Ginibre.Fluct.RootedMixedBracket
import Mathlib.Topology.UniformSpace.Dini

/-! Dyadic reconstruction in the completed rooted pair history. -/

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace BigOperators
open Ginibre.ConfSpace (Conf)
open GinibrePalm (palmLaw)
open Ginibre.Dirichlet.FiltrationTransportGeneric (ambient)
open Ginibre.Dyn.JointCovariance (JointPath)
open Ginibre.Dyn.RelativeForm (V RelDom relativeForm commonDer occDer)
open Ginibre.Dirichlet.GeneratorMartingale (GeneratorPair)
open Ginibre.Static
open Ginibre.Fluct.RelativeDynkin (history pairMartingale_martingale ZeroEnergyResidual
  meshSquare)

namespace Ginibre.Fluct.RootedMixedBracket

open private assemble_H1 dyadic_sum_compensated dyadic_mesh_tendsto_zero
  from Ginibre.Fluct.RootedMixedBracket

/-- The remaining contract clauses suffice for the frozen H1 statement. -/
theorem h1_of_remaining (h : H1Remaining) : H1 :=
  assemble_H1 h.2.2 h.1 h.2.1

private instance bracketCompletedProbability :
    @IsProbabilityMeasure JointPath (ambient root) rootCompleted where
  measure_univ := by
    change root univ = 1
    exact measure_univ

private def meshIncrement (M : RealProcess) (q : ℕ → ℝ≥0) (k : ℕ) (w : JointPath) : ℝ :=
  M (q (k+1)) w - M (q k) w

private def quadraticSum (M : RealProcess) (q : ℕ → ℝ≥0) (n : ℕ) (w : JointPath) : ℝ :=
  ∑ k ∈ Finset.range n, (meshIncrement M q k w)^2

private theorem meshIncrement_measurable {M : RealProcess} (hM : PairMartingale M)
    {q : ℕ → ℝ≥0} (hq : Monotone q) (k : ℕ) :
    Measurable[pairPast (q (k+1))] (meshIncrement M q k) :=
  (hM.1 _).1.sub ((hM.1 _).1.mono (history.mono (hq (Nat.le_succ k))) le_rfl)

private theorem meshIncrement_centered {M : RealProcess} (hM : PairMartingale M)
    {q : ℕ → ℝ≥0} (hq : Monotone q) (k : ℕ) (C : Set JointPath)
    (hC : MeasurableSet[pairPast (q k)] C) :
    (∫ w in C, meshIncrement M q k w ∂rootCompleted) = 0 := by
  unfold meshIncrement
  rw [integral_sub (hM.1 _).2.integrableOn (hM.1 _).2.integrableOn,
    hM.2 _ _ (hq (Nat.le_succ k)) C hC, sub_self]

private theorem quadraticSum_integrable {M : RealProcess}
    (hL : ∀ t, MemLp (M t) 2 rootCompleted) (q : ℕ → ℝ≥0) (n : ℕ) :
    Integrable (quadraticSum M q n) rootCompleted := by
  exact integrable_finsetSum _ fun k _ => ((hL _).sub (hL _)).integrable_sq

set_option maxHeartbeats 800000 in
private theorem quadraticSum_mean_sub {M : RealProcess} (hM : PairMartingale M)
    (hL : ∀ t, MemLp (M t) 2 rootCompleted)
    {q : ℕ → ℝ≥0} (hq : Monotone q) (n : ℕ) :
    (∫ w, quadraticSum M q n w ∂rootCompleted) =
      (∫ w, (M (q n) w)^2 ∂rootCompleted) - ∫ w, (M (q 0) w)^2 ∂rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  unfold quadraticSum
  rw [integral_finsetSum (f := fun k w => (meshIncrement M q k w)^2) _
    (fun k _ => ((hL (q (k+1))).sub (hL (q k))).integrable_sq)]
  rw [← centered_sum_secondMoment (D := meshIncrement M q) hq (fun k _ => (hL (q (k+1))).sub (hL (q k)))
    (fun k _ => meshIncrement_measurable hM hq k) (fun k _ => meshIncrement_centered hM hq k)]
  have hsum (w : JointPath) : (∑ k ∈ Finset.range n, meshIncrement M q k w) =
      M (q n) w - M (q 0) w := Finset.sum_range_sub (fun k => M (q k) w) n
  simp_rw [hsum]
  have hZ' : (∫ w, M (q 0) w * (M (q n) w - M (q 0) w) ∂rootCompleted) = 0 := by
    apply past_mul_centered (hM.1 _).1 (hL _) ((hL _).sub (hL _))
    intro C hC
    change (∫ w in C, M (q n) w - M (q 0) w ∂rootCompleted) = 0
    rw [integral_sub (hM.1 _).2.integrableOn (hM.1 _).2.integrableOn,
      hM.2 _ _ (hq (Nat.zero_le n)) C hC, sub_self]
  have he (w : JointPath) :
      (M (q n) w)^2 =
        (M (q n) w-M (q 0) w)^2 + (M (q 0) w)^2 +
          2*(M (q 0) w*(M (q n) w-M (q 0) w)) := by ring
  rw [show (∫ w, (M (q n) w)^2 ∂rootCompleted) =
      ∫ w, (M (q n) w-M (q 0) w)^2 + (M (q 0) w)^2 +
        2*(M (q 0) w*(M (q n) w-M (q 0) w)) ∂rootCompleted from
    integral_congr_ae (Eventually.of_forall he)]
  have hA : Integrable (fun w => (M (q n) w - M (q 0) w)^2) rootCompleted :=
    ((hL _).sub (hL _)).integrable_sq
  have hB : Integrable (fun w => (M (q 0) w)^2) rootCompleted := (hL _).integrable_sq
  have hC : Integrable (fun w => M (q 0) w * (M (q n) w - M (q 0) w)) rootCompleted :=
    (hL _).integrable_mul ((hL _).sub (hL _))
  let A (w : JointPath) := (M (q n) w-M (q 0) w)^2
  let B (w : JointPath) := (M (q 0) w)^2
  let C (w : JointPath) := M (q 0) w * (M (q n) w-M (q 0) w)
  change (∫ w, A w ∂rootCompleted) =
    (∫ w, (A w+B w)+2*C w ∂rootCompleted) - ∫ w, B w ∂rootCompleted
  have hAB : Integrable (fun w => A w + B w) rootCompleted := hA.add hB
  have hC2 : Integrable (fun w => 2*C w) rootCompleted := hC.const_mul 2
  rw [integral_add hAB hC2, integral_add hA hB, integral_const_mul (f := C)]
  change (∫ w, A w ∂rootCompleted) =
    ((∫ w, A w ∂rootCompleted) + (∫ w, B w ∂rootCompleted) +
      2*(∫ w, C w ∂rootCompleted)) - ∫ w, B w ∂rootCompleted
  rw [show (∫ w, C w ∂rootCompleted) = 0 from hZ', mul_zero, add_zero, add_sub_cancel_right]

private theorem quadraticSum_mean {M : RealProcess} (hM : PairMartingale M)
    (hL : ∀ t, MemLp (M t) 2 rootCompleted)
    {q : ℕ → ℝ≥0} (hq : Monotone q) (n : ℕ) :
    (∫ w, quadraticSum M q n w ∂rootCompleted) ≤ ∫ w, (M (q n) w)^2 ∂rootCompleted := by
  rw [quadraticSum_mean_sub hM hL hq n]
  exact sub_le_self _ (integral_nonneg fun _ => sq_nonneg _)


private theorem condExp_pairMartingale (f : JointPath → ℝ)
    (hf : Integrable f rootCompleted) :
    PairMartingale (fun t => rootCompleted[f | pairPast t]) := by
  let : MeasurableSpace JointPath := ambient root
  refine ⟨fun _ => ⟨stronglyMeasurable_condExp.measurable,integrable_condExp⟩, ?_⟩
  intro s t hst C hC
  change (∫ w in C, rootCompleted[f | pairPast t] w ∂rootCompleted) =
    ∫ w in C, rootCompleted[f | pairPast s] w ∂rootCompleted
  let (u : ℝ≥0) : IsFiniteMeasure
      (@Measure.trim JointPath (pairPast u) (ambient root) rootCompleted (history.le u)) :=
    isFiniteMeasure_trim (history.le u)
  exact (setIntegral_condExp (μ := rootCompleted) (m := pairPast t) (history.le t) hf (history.mono hst C hC)).trans
    (setIntegral_condExp (μ := rootCompleted) (m := pairPast s) (history.le s) hf hC).symm

private theorem condExp_bound {f : JointPath → ℝ} (hf : Integrable f rootCompleted)
    {K : ℝ} (h : ∀ᵐ w ∂rootCompleted, |f w| ≤ K) (t : ℝ≥0) :
    ∀ᵐ w ∂rootCompleted, |rootCompleted[f | pairPast t] w| ≤ K := by
  let : MeasurableSpace JointPath := ambient root
  have hmin : (fun _ : JointPath => -K) ≤ᵐ[rootCompleted] f :=
    h.mono fun _ hw => (abs_le.mp hw).1
  have hmax : f ≤ᵐ[rootCompleted] fun _ => K :=
    h.mono fun _ hw => (abs_le.mp hw).2
  have h1 := condExp_mono (m := pairPast t) (integrable_const (-K)) hf hmin
  have h2 := condExp_mono (m := pairPast t) hf (integrable_const K) hmax
  rw [condExp_const (m := pairPast t) (μ := rootCompleted) (history.le t)] at h1 h2
  exact h1.mp (h2.mono fun _ h2 h1 => abs_le.mpr ⟨h1,h2⟩)

private theorem norm_toLp_sq_completed {g : JointPath → ℝ} (h : MemLp g 2 rootCompleted) :
    ‖h.toLp g‖^2 = ∫ w, (g w)^2 ∂rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (h.coeFn_toLp.mono fun _ hw => by
    simp only [Real.inner_apply, hw, pow_two])

private theorem condExp_sq_le {f : JointPath → ℝ} (hf : MemLp f 2 rootCompleted)
    (t : ℝ≥0) :
    (∫ w, (rootCompleted[f | pairPast t] w)^2 ∂rootCompleted) ≤
      ∫ w, (f w)^2 ∂rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  have hL := hf.condExp (m := pairPast t) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [← norm_toLp_sq_completed hL, ← norm_toLp_sq_completed hf, Lp.norm_toLp, Lp.norm_toLp]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hf.eLpNorm_ne_top
      (eLpNorm_condExp_le_eLpNorm (m := pairPast t) f (by norm_num))) _

private theorem exists_bounded_sq_approx {f : JointPath → ℝ} (hf : MemLp f 2 rootCompleted)
    (hm : Measurable[ambient root] f) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ g : JointPath → ℝ, MemLp g 2 rootCompleted ∧
      (∀ w, |g w| ≤ K) ∧ (∫ w, (f w - g w)^2 ∂rootCompleted) < ε := by
  let : MeasurableSpace JointPath := ambient root
  let B (n : ℕ) := {w : JointPath | (n:ℝ) < |f w|}
  have hBm (n) : MeasurableSet (B n) := measurableSet_lt measurable_const hm.abs
  let err (n : ℕ) := (B n).indicator (fun w => (f w)^2)
  have h := tendsto_integral_of_dominated_convergence (fun w => (f w)^2)
    (F := err) (f := 0) (fun n => ((hm.pow_const 2).indicator (hBm n)).aestronglyMeasurable)
    hf.integrable_sq (fun n => Eventually.of_forall fun w => by
      by_cases hw : w ∈ B n <;> simp [err, hw, Real.norm_eq_abs, sq_nonneg])
    (Eventually.of_forall fun w => by
      obtain ⟨a,ha⟩ := exists_nat_gt |f w|
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop a] with n hn
      have hn' : w ∉ B n := not_lt_of_ge (ha.le.trans (Nat.cast_le.mpr hn))
      simp [err, hn'])
  obtain ⟨n, hn⟩ := ((h.eventually (gt_mem_nhds (show (∫ w, (0 : JointPath → ℝ) w
    ∂rootCompleted) < ε by simpa using hε))).exists)
  refine ⟨n, by positivity, (B n)ᶜ.indicator f, hf.indicator (hBm n).compl, ?_, ?_⟩
  · intro w
    by_cases hw : w ∈ B n
    · simp [hw]
    · simpa [hw] using (show |f w| ≤ n from le_of_not_gt hw)
  · refine (integral_congr_ae (Eventually.of_forall fun w => ?_)).trans_lt hn
    by_cases hw : w ∈ B n <;> simp [hw,err]

private theorem bounded_quadraticSum_secondMoment {M : RealProcess} (hM : PairMartingale M)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ t, ∀ᵐ w ∂rootCompleted, |M t w| ≤ K)
    {q : ℕ → ℝ≥0} (hq : Monotone q) (n : ℕ) :
    Integrable (fun w => (quadraticSum M q n w)^2) rootCompleted ∧
      (∫ w, (quadraticSum M q n w)^2 ∂rootCompleted) ≤ 10*K^4 := by
  let : MeasurableSpace JointPath := ambient root
  have hL (t : ℝ≥0) : MemLp (M t) 2 rootCompleted :=
    MemLp.of_bound (hM.1 t).2.aestronglyMeasurable K (by simpa only [Real.norm_eq_abs] using hb t)
  let S (w : JointPath) : ℝ := ∑ k ∈ Finset.range n, M (q k) w * meshIncrement M q k w
  have hS : (∫ w, (S w)^2 ∂rootCompleted) ≤ K^4 := by
    calc
      _ ≤ K^2 * ∑ k ∈ Finset.range n, ∫ w, (meshIncrement M q k w)^2 ∂rootCompleted :=
        weighted_centered_sum_le (W := fun k => M (q k)) (D := meshIncrement M q) hq hK
          (fun k _ => (hL (q (k+1))).sub (hL (q k)))
          (fun k _ => meshIncrement_measurable hM hq k)
          (fun k _ => meshIncrement_centered hM hq k)
          (fun k _ => (hM.1 (q k)).1) (fun k _ => hb (q k))
      _ ≤ K^2 * (∫ w, (M (q n) w)^2 ∂rootCompleted) := by
        gcongr
        rw [← integral_finsetSum (f := fun k w => (meshIncrement M q k w)^2) _
          (fun k _ => ((hL (q (k+1))).sub (hL (q k))).integrable_sq)]
        exact quadraticSum_mean hM hL hq n
      _ ≤ K^2 * K^2 := by
        gcongr
        calc
          _ ≤ ∫ _ : JointPath, K^2 ∂rootCompleted :=
            integral_mono_ae (hL _).integrable_sq (integrable_const _) <|
              (hb _).mono fun w hw => by
                simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2
          _ = K^2 := by simp
      _ = K^4 := by ring
  have hmall : ∀ᵐ w ∂rootCompleted, ∀ k : ℕ, |M (q k) w| ≤ K :=
    ae_all_iff.mpr (fun k => hb (q k))
  have hSqM : Measurable (quadraticSum M q n) :=
    Finset.measurable_sum _ fun k _ =>
      ((meshIncrement_measurable hM hq k).mono (history.le _) le_rfl).pow_const _
  have hSqB : ∀ᵐ w ∂rootCompleted, ‖quadraticSum M q n w‖ ≤ n*(2*K)^2 := by
    filter_upwards [hmall] with w hw
    unfold quadraticSum
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc
      _ ≤ ∑ _ ∈ Finset.range n, (2*K)^2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have he : |meshIncrement M q k w| ≤ 2*K := by
          unfold meshIncrement
          exact (show |M (q (k+1)) w - M (q k) w| ≤ |M (q (k+1)) w| + |M (q k) w| by
            simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (M (q (k+1)) w) (-M (q k) w)).trans
            (by linarith [hw k, hw (k+1)])
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
      _ = _ := by simp
  have hSqL := MemLp.of_bound (p := (2:ℝ≥0∞)) hSqM.aestronglyMeasurable _ hSqB
  have hSM : Measurable S := by
    apply Finset.measurable_sum
    intro k _
    exact ((hM.1 (q k)).1.mono (history.le _) le_rfl).mul
      ((meshIncrement_measurable hM hq k).mono (history.le _) le_rfl)
  have hSB : ∀ᵐ w ∂rootCompleted, ‖S w‖ ≤ n*(K*(2*K)) := by
    filter_upwards [hmall] with w hw
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ∑ k ∈ Finset.range n, |M (q k) w * meshIncrement M q k w| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _ ∈ Finset.range n, K*(2*K) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        apply mul_le_mul (hw k) _ (abs_nonneg _) hK
        exact (show |M (q (k+1)) w - M (q k) w| ≤ |M (q (k+1)) w| + |M (q k) w| by
            simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (M (q (k+1)) w) (-M (q k) w)).trans
            (by linarith [hw k, hw (k+1)])
      _ = _ := by simp
  have hSL := MemLp.of_bound (p := (2:ℝ≥0∞)) hSM.aestronglyMeasurable _ hSB
  have he (w : JointPath) : quadraticSum M q n w =
      (M (q n) w)^2 - (M (q 0) w)^2 - 2*S w := by
    have hstep (i : ℕ) : (meshIncrement M q i w)^2 =
        ((M (q (i+1)) w)^2 - (M (q i) w)^2) - 2*(M (q i) w * meshIncrement M q i w) := by
      unfold meshIncrement
      ring
    unfold quadraticSum S
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => (M (q k) w)^2), Finset.mul_sum]
  refine ⟨hSqL.integrable_sq, ?_⟩
  calc
    _ ≤ ∫ w, 2*K^4 + 8*(S w)^2 ∂rootCompleted := by
      apply integral_mono_ae hSqL.integrable_sq ((integrable_const _).add (hSL.integrable_sq.const_mul 8))
      filter_upwards [hmall] with w hw
      have hA (k : ℕ) : (M (q k) w)^2 ≤ K^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw k) 2
      have habs : |(M (q n) w)^2 - (M (q 0) w)^2| ≤ K^2 :=
        abs_le.mpr ⟨by linarith [hA 0, sq_nonneg (M (q n) w)],
          by linarith [hA n, sq_nonneg (M (q 0) w)]⟩
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, show (K^2)^2 = K^4 by ring] at hsq
      change (quadraticSum M q n w)^2 ≤ 2*K^4 + 8*(S w)^2
      rw [he]
      nlinarith [sq_nonneg ((M (q n) w)^2 - (M (q 0) w)^2 + 2*S w)]
    _ = 2*K^4 + 8*(∫ w, (S w)^2 ∂rootCompleted) := by
      calc
        _ = (∫ _ : JointPath, 2*K^4 ∂rootCompleted) +
            ∫ w, 8*(S w)^2 ∂rootCompleted :=
          integral_add (integrable_const _) (hSL.integrable_sq.const_mul 8)
        _ = _ := by
          rw [integral_const_mul (f := fun w => (S w)^2)]
          simp
    _ ≤ _ := by linarith

private theorem quadraticSum_small_event {M : RealProcess} (hM : SquareMartingale M)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {q : ℕ → ℝ≥0}, Monotone q → ∀ (n : ℕ), q n = T →
      ∀ A : Set JointPath, MeasurableSet[ambient root] A →
        (∫ w in A, quadraticSum M q n w ∂rootCompleted) ≤
          B * rootCompleted.real A + ε := by
  let : MeasurableSpace JointPath := ambient root
  obtain ⟨K,hK,f,hf,hfb,hfa⟩ := exists_bounded_sq_approx (hM.2.1 T)
    ((hM.1.1 T).1.mono (history.le T) le_rfl) (show 0 < ε/4 by positivity)
  let C : RealProcess := fun t => rootCompleted[f | pairPast t]
  let R : RealProcess := fun t => rootCompleted[M T - f | pairPast t]
  have hMf : MemLp (M T - f) 2 rootCompleted := (hM.2.1 T).sub hf
  have hC : PairMartingale C := condExp_pairMartingale f (hf.integrable one_le_two)
  have hR : PairMartingale R := condExp_pairMartingale _ (hMf.integrable one_le_two)
  have hCL (t : ℝ≥0) : MemLp (C t) 2 rootCompleted := hf.condExp one_le_two
  have hRL (t : ℝ≥0) : MemLp (R t) 2 rootCompleted := hMf.condExp one_le_two
  have he (t : ℝ≥0) (ht : t ≤ T) : M t =ᵐ[rootCompleted] fun w => C t w + R t w := by
    filter_upwards [(pairMartingale_martingale hM.1).condExp_ae_eq ht,
      condExp_sub ((hM.2.1 T).integrable one_le_two) (hf.integrable one_le_two) (pairPast t)]
      with w h1 h2
    change rootCompleted[M T | pairPast t] w = M t w at h1
    simp only [C,R,h1,Pi.sub_apply] at h2 ⊢
    linarith
  let L := 4*(10*K^4+1)/ε
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨2*L, by positivity, ?_⟩
  intro q hq n hn A _hA
  have hm (i : ℕ) : M (q (min i n)) =ᵐ[rootCompleted]
      fun w => C (q (min i n)) w + R (q (min i n)) w :=
    he _ ((hq (min_le_right i n)).trans_eq hn)
  have hAe : ∀ᵐ w ∂rootCompleted, ∀ i, M (q (min i n)) w =
      C (q (min i n)) w + R (q (min i n)) w := ae_all_iff.mpr hm
  have hmain : (∫ w in A, quadraticSum M q n w ∂rootCompleted) ≤
      2*(∫ w in A, quadraticSum C q n w ∂rootCompleted) +
        2*(∫ w in A, quadraticSum R q n w ∂rootCompleted) := by
    have hI (P : RealProcess) (hP : ∀ t, MemLp (P t) 2 rootCompleted) :
        IntegrableOn (quadraticSum P q n) A rootCompleted :=
      (quadraticSum_integrable hP q n).integrableOn
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hI C hCL).const_mul 2) ((hI R hRL).const_mul 2)]
    apply integral_mono_ae (hI M hM.2.1) (((hI C hCL).const_mul 2).add ((hI R hRL).const_mul 2))
    filter_upwards [ae_restrict_of_ae hAe] with w hw
    change quadraticSum M q n w ≤ 2*quadraticSum C q n w + 2*quadraticSum R q n w
    unfold quadraticSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have h0 := hw k
    have h1 := hw (k+1)
    rw [min_eq_left hk'.le] at h0
    rw [min_eq_left hk'] at h1
    unfold meshIncrement
    rw [h0,h1]
    nlinarith [sq_nonneg ((C (q (k+1)) w - C (q k) w) - (R (q (k+1)) w - R (q k) w))]
  have hRC : (∫ w in A, quadraticSum R q n w ∂rootCompleted) ≤ ε/4 := by
    calc
      _ ≤ ∫ w, quadraticSum R q n w ∂rootCompleted :=
        setIntegral_le_integral (quadraticSum_integrable hRL _ _)
          (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ ∫ w, (R (q n) w)^2 ∂rootCompleted := quadraticSum_mean hR hRL hq n
      _ ≤ ∫ w, (M T w - f w)^2 ∂rootCompleted := by
        simpa only [R, hn, Pi.sub_apply] using condExp_sq_le hMf T
      _ ≤ ε/4 := hfa.le
  obtain ⟨hCI,hbound⟩ := bounded_quadraticSum_secondMoment hC hK
    (fun t => condExp_bound (hf.integrable one_le_two) (Eventually.of_forall hfb) t) hq n
  have hCC : (∫ w in A, quadraticSum C q n w ∂rootCompleted) ≤
      L * rootCompleted.real A + ε/4 := by
    calc
      _ ≤ ∫ w in A, L + (quadraticSum C q n w)^2/L ∂rootCompleted := by
        apply integral_mono (quadraticSum_integrable hCL _ _).integrableOn
          ((integrable_const _).add (hCI.div_const L)).integrableOn
        intro w
        change quadraticSum C q n w ≤ L + (quadraticSum C q n w)^2/L
        have hh : (quadraticSum C q n w - L)*L ≤ (quadraticSum C q n w)^2 := by
          nlinarith [sq_nonneg (quadraticSum C q n w - L)]
        linarith [(le_div_iff₀ hL).mpr hh]
      _ = L * rootCompleted.real A +
          (∫ w in A, (quadraticSum C q n w)^2 ∂rootCompleted)/L := by
        calc
          _ = (∫ _ : JointPath in A, L ∂rootCompleted) +
              ∫ w in A, (quadraticSum C q n w)^2/L ∂rootCompleted :=
            integral_add (integrable_const _) (hCI.div_const L).integrableOn
          _ = _ := by
            rw [integral_div (f := fun w => (quadraticSum C q n w)^2), setIntegral_const, smul_eq_mul]
            ring
      _ ≤ L * rootCompleted.real A + ε/4 := by
        refine add_le_add le_rfl ((div_le_iff₀ hL).mpr ?_)
        have hbnd : (∫ w in A, (quadraticSum C q n w)^2 ∂rootCompleted) ≤ 10*K^4 :=
          (setIntegral_le_integral hCI (Eventually.of_forall fun _ => sq_nonneg _)).trans hbound
        have hL' : ε/4*L = 10*K^4+1 := by dsimp [L]; field_simp
        rw [hL']
        linarith
  linarith

private def largeCross (M N : RealProcess) (q : ℕ → ℝ≥0) (δ : ℝ) (k : ℕ) : Set JointPath :=
  {w | δ < |meshIncrement M q k w| ∨ δ < |meshIncrement N q k w|}

private theorem largeCross_measurable {M N : RealProcess} (hM : PairMartingale M)
    (hN : PairMartingale N) {q : ℕ → ℝ≥0} (hq : Monotone q) (δ : ℝ) (k : ℕ) :
    MeasurableSet[pairPast (q (k+1))] (largeCross M N q δ k) := by
  let : MeasurableSpace JointPath := pairPast (q (k+1))
  exact (measurableSet_lt measurable_const (meshIncrement_measurable hM hq k).abs).union
    (measurableSet_lt measurable_const (meshIncrement_measurable hN hq k).abs)

private def crossTail (M N : RealProcess) (q : ℕ → ℝ≥0) (n : ℕ) (δ : ℝ)
    (w : JointPath) : ℝ :=
  ∑ k ∈ Finset.range n, (largeCross M N q δ k).indicator
    (fun z => |meshIncrement M q k z * meshIncrement N q k z|) w

private theorem crossTail_integrable {M N : RealProcess} (hM : SquareMartingale M)
    (hN : SquareMartingale N) {q : ℕ → ℝ≥0} (hq : Monotone q) (n : ℕ) (δ : ℝ) :
    Integrable (crossTail M N q n δ) rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  apply integrable_finsetSum
  intro k _
  exact (((hM.2.1 _).sub (hM.2.1 _)).integrable_mul
    ((hN.2.1 _).sub (hN.2.1 _))).abs.indicator
    (history.le _ _ (largeCross_measurable hM.1 hN.1 hq δ k))

private theorem crossTail_nonneg (M N : RealProcess) (q : ℕ → ℝ≥0) (n : ℕ)
    (δ : ℝ) (w : JointPath) : 0 ≤ crossTail M N q n δ w := by
  apply Finset.sum_nonneg
  intro k _
  exact indicator_nonneg (fun _ _ => abs_nonneg _) _

private theorem crossTail_le_on_event (M N : RealProcess) (q : ℕ → ℝ≥0) (n : ℕ)
    (δ : ℝ) (w : JointPath) :
    crossTail M N q n δ w ≤ (⋃ k ∈ Finset.range n, largeCross M N q δ k).indicator
      (fun z => (quadraticSum M q n z + quadraticSum N q n z)/2) w := by
  classical
  let A := ⋃ k ∈ Finset.range n, largeCross M N q δ k
  change _ ≤ A.indicator _ w
  by_cases hw : w ∈ A
  · rw [indicator_of_mem hw]
    have h : ∀ k, (largeCross M N q δ k).indicator
        (fun z => |meshIncrement M q k z * meshIncrement N q k z|) w ≤
        ((meshIncrement M q k w)^2 + (meshIncrement N q k w)^2)/2 := by
      intro k
      by_cases hk : w ∈ largeCross M N q δ k
      · rw [indicator_of_mem hk,abs_mul]
        nlinarith [sq_nonneg (|meshIncrement M q k w|-|meshIncrement N q k w|),
          sq_abs (meshIncrement M q k w),sq_abs (meshIncrement N q k w)]
      · simp [hk]
        positivity
    calc
      _ ≤ ∑ k ∈ Finset.range n, ((meshIncrement M q k w)^2 + (meshIncrement N q k w)^2)/2 :=
        Finset.sum_le_sum (fun k _ => h k)
      _ = _ := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        rfl
  · rw [indicator_of_notMem hw]
    unfold crossTail
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro k hk
    exact indicator_of_notMem (fun hx => hw (mem_iUnion₂.mpr ⟨k,hk,hx⟩)) _

/-- Large-increment cross terms vanish in mean on the dyadic mesh. Each
process needs only its fixed-time square moment and a.e. continuity. -/
private theorem dyadic_crossTail_zero {M N : RealProcess} (hM : SquareMartingale M)
    (hN : SquareMartingale N) (T : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n =>
      ∫ w, crossTail M N (dyadicTime T n) (2^n) δ w ∂rootCompleted) atTop (𝓝 0) := by
  classical
  let : MeasurableSpace JointPath := ambient root
  let A (n : ℕ) := ⋃ k ∈ Finset.range (2^n), largeCross M N (dyadicTime T n) δ k
  have hA (n : ℕ) : MeasurableSet (A n) := by
    apply MeasurableSet.biUnion (Finset.countable_toSet _)
    intro k _
    exact history.le _ _ (largeCross_measurable hM.1 hN.1 (dyadicTime_mono T n) δ k)
  have hμ : Tendsto (fun n => rootCompleted.real (A n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => rootCompleted (A n)) atTop (𝓝 0) := by
      rw [← measure_empty (μ := rootCompleted)]
      apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty hA
      filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from hM.2.2,
        show ∀ᵐ w ∂rootCompleted, _ from hN.2.2] with w hm hn
      filter_upwards [continuous_dyadic_increments_small hm.2 T hδ,
        continuous_dyadic_increments_small hn.2 T hδ] with n hm' hn'
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hw
      obtain ⟨k,hk,he⟩ := mem_iUnion₂.mp hw
      rcases he with hm | hn
      · exact (not_lt_of_ge (hm' k (Finset.mem_range.mp hk)).le) hm
      · exact (not_lt_of_ge (hn' k (Finset.mem_range.mp hk)).le) hn
    simpa only [measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (integral_nonneg fun w => crossTail_nonneg _ _ _ _ _ w)
  · intro a ha
    obtain ⟨B,hB,hMbound⟩ := quadraticSum_small_event hM T (show 0 < a/4 by positivity)
    obtain ⟨C,hC,hNbound⟩ := quadraticSum_small_event hN T (show 0 < a/4 by positivity)
    have hsmall : Tendsto (fun n => ((B+C)/2)*rootCompleted.real (A n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hμ.const_mul ((B+C)/2)
    filter_upwards [hsmall.eventually (gt_mem_nhds (show 0 < a/2 by positivity))] with n hn
    have hqm := quadraticSum_integrable hM.2.1 (dyadicTime T n) (2^n)
    have hqn := quadraticSum_integrable hN.2.1 (dyadicTime T n) (2^n)
    have h0 := integral_mono (crossTail_integrable hM hN (dyadicTime_mono T n) (2^n) δ)
      ((hqm.add hqn).div_const 2 |>.indicator (hA n)) (crossTail_le_on_event M N _ _ δ)
    have h0' : (∫ w, crossTail M N (dyadicTime T n) (2^n) δ w ∂rootCompleted) ≤
        ((∫ w in A n, quadraticSum M (dyadicTime T n) (2^n) w ∂rootCompleted) +
          ∫ w in A n, quadraticSum N (dyadicTime T n) (2^n) w ∂rootCompleted)/2 := by
      calc
        _ ≤ ∫ w in A n,
            (quadraticSum M (dyadicTime T n) (2^n) w +
              quadraticSum N (dyadicTime T n) (2^n) w)/2 ∂rootCompleted := by
          rw [← integral_indicator (hA n)]
          exact h0
        _ = _ := by rw [integral_div, integral_add hqm.integrableOn hqn.integrableOn]
    have h1 := hMbound (dyadicTime_mono T n) (2^n) (dyadicTime_end T n) (A n) (hA n)
    have h2 := hNbound (dyadicTime_mono T n) (2^n) (dyadicTime_end T n) (A n) (hA n)
    change (B+C)/2*rootCompleted.real (A n) < a/2 at hn
    linarith

private theorem integral_abs_sum_le {n : ℕ} {F : ℕ → JointPath → ℝ}
    (hF : ∀ k < n, Integrable (F k) rootCompleted) :
    (∫ w, |∑ k ∈ Finset.range n, F k w| ∂rootCompleted) ≤
      ∑ k ∈ Finset.range n, ∫ w, |F k w| ∂rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  rw [← integral_finsetSum (f := fun k w => |F k w|) _
    (fun k hk => (hF k (Finset.mem_range.mp hk)).abs)]
  apply integral_mono (integrable_finsetSum _ (fun k hk => hF k (Finset.mem_range.mp hk))).abs
    (integrable_finsetSum _ (fun k hk => (hF k (Finset.mem_range.mp hk)).abs))
  intro w
  exact Finset.abs_sum_le_sum_abs ..

set_option maxHeartbeats 800000 in
private theorem centered_row_mean_error {q : ℕ → ℝ≥0} (hq : Monotone q)
    {n : ℕ} {D F : ℕ → JointPath → ℝ}
    (hD : ∀ i < n, Integrable (D i) rootCompleted)
    (hzero : ∀ i < n, ∀ C : Set JointPath, MeasurableSet[pairPast (q i)] C →
      (∫ w in C, D i w ∂rootCompleted) = 0)
    (hF : ∀ i < n, MemLp (F i) 2 rootCompleted)
    (hm : ∀ i < n, Measurable[pairPast (q (i+1))] (F i)) {r : ℝ} (hr : 0 < r) :
    (∫ w, |∑ i ∈ Finset.range n, D i w| ∂rootCompleted) ≤
      r + (∑ i ∈ Finset.range n, ∫ w, (F i w)^2 ∂rootCompleted) / r +
        2 * ∑ i ∈ Finset.range n, ∫ w, |D i w - F i w| ∂rootCompleted := by
  classical
  let : MeasurableSpace JointPath := ambient root
  have hex (i : ℕ) (hi : i < n) := recenter_increment_bounds (hq (Nat.le_succ i))
    (hD i hi) (hzero i hi) (hF i hi) (hm i hi)
  let R (i : ℕ) : JointPath → ℝ := if hi : i < n then (hex i hi).choose else 0
  have hg (i : ℕ) (hi : i < n) :
      MemLp (R i) 2 rootCompleted ∧ Measurable[pairPast (q (i+1))] (R i) ∧
      (∀ C : Set JointPath, MeasurableSet[pairPast (q i)] C →
        (∫ w in C, R i w ∂rootCompleted) = 0) ∧
      (∫ w, (R i w)^2 ∂rootCompleted) ≤ ∫ w, (F i w)^2 ∂rootCompleted ∧
      (∫ w, |D i w - R i w| ∂rootCompleted) ≤ 2 * ∫ w, |D i w - F i w| ∂rootCompleted := by
    rw [show R i = (hex i hi).choose from dite_eq_left hi]
    exact (hex i hi).choose_spec
  let S (w : JointPath) := ∑ i ∈ Finset.range n, R i w
  have hSL : MemLp S 2 rootCompleted :=
    memLp_finsetSum _ fun i hi => (hg i (Finset.mem_range.mp hi)).1
  have hS2 : (∫ w, (S w)^2 ∂rootCompleted) ≤
      ∑ i ∈ Finset.range n, ∫ w, (F i w)^2 ∂rootCompleted := by
    unfold S
    rw [centered_sum_secondMoment (D := R) hq (fun i hi => (hg i hi).1)
      (fun i hi => (hg i hi).2.1) (fun i hi => (hg i hi).2.2.1)]
    exact Finset.sum_le_sum (fun i hi => (hg i (Finset.mem_range.mp hi)).2.2.2.1)
  have hSbound : (∫ w, |S w| ∂rootCompleted) ≤ r +
      (∑ i ∈ Finset.range n, ∫ w, (F i w)^2 ∂rootCompleted)/r := by
    calc
      _ ≤ ∫ w, r + (S w)^2/r ∂rootCompleted := by
        apply integral_mono (hSL.integrable one_le_two).abs
          ((integrable_const _).add (hSL.integrable_sq.div_const r))
        intro w
        change |S w| ≤ r + (S w)^2/r
        have hd : (|S w|-r)*r ≤ (S w)^2 := by
          nlinarith [sq_nonneg (|S w|-r), sq_abs (S w)]
        linarith [(le_div_iff₀ hr).mpr hd]
      _ = r + (∫ w, (S w)^2 ∂rootCompleted)/r := by
        calc
          _ = (∫ _ : JointPath, r ∂rootCompleted) + ∫ w, (S w)^2/r ∂rootCompleted :=
            integral_add (integrable_const _) (hSL.integrable_sq.div_const r)
          _ = _ := by rw [integral_div (f := fun w => (S w)^2)]; simp
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right hS2 hr.le)
  have hDR (i : ℕ) (hi : i < n) : Integrable (fun w => D i w - R i w) rootCompleted :=
    (hD i hi).sub ((hg i hi).1.integrable one_le_two)
  have hErr :
      (∫ w, |∑ i ∈ Finset.range n, (D i w - R i w)| ∂rootCompleted) ≤
        2 * ∑ i ∈ Finset.range n, ∫ w, |D i w-F i w| ∂rootCompleted := by
    refine (integral_abs_sum_le (F := fun i w => D i w-R i w) hDR).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => (hg i (Finset.mem_range.mp hi)).2.2.2.2)
  have hInt := (integrable_finsetSum _ (fun i hi => hDR i (Finset.mem_range.mp hi))).abs
  calc
    _ ≤ ∫ w, |S w| + |∑ i ∈ Finset.range n, (D i w - R i w)| ∂rootCompleted := by
      apply integral_mono (integrable_finsetSum _ (fun i hi => hD i (Finset.mem_range.mp hi))).abs
        (((hSL.integrable one_le_two).abs).add hInt)
      intro w
      change |∑ i ∈ Finset.range n, D i w| ≤ |S w| + |∑ i ∈ Finset.range n, (D i w-R i w)|
      simpa only [Finset.sum_sub_distrib, ← show S w = ∑ i ∈ Finset.range n, R i w from rfl,
        add_sub_cancel] using abs_add_le (S w) (∑ i ∈ Finset.range n, (D i w-R i w))
    _ = (∫ w, |S w| ∂rootCompleted) +
        ∫ w, |∑ i ∈ Finset.range n, (D i w - R i w)| ∂rootCompleted :=
      integral_add (hSL.integrable one_le_two).abs hInt
    _ ≤ _ := add_le_add hSbound hErr

private def occupationStep (g : Conf → ℝ) (q : ℕ → ℝ≥0) (k : ℕ) (w : JointPath) : ℝ :=
  timeDensity g (q (k+1)) w - timeDensity g (q k) w

private theorem occupationStep_measurable {g : Conf → ℝ} (hg : Measurable g)
    {q : ℕ → ℝ≥0} (hq : Monotone q) (k : ℕ) :
    Measurable[pairPast (q (k+1))] (occupationStep g q k) :=
  (timeDensity_history hg _).sub
    ((timeDensity_history hg _).mono (history.mono (hq (Nat.le_succ k))) le_rfl)

private def keptCross (M N : RealProcess) (q : ℕ → ℝ≥0) (δ : ℝ) (k : ℕ) :=
  (largeCross M N q δ k)ᶜ.indicator (fun w => meshIncrement M q k w * meshIncrement N q k w)

private def keptOccupation (g : Conf → ℝ) (q : ℕ → ℝ≥0) (δ : ℝ) (k : ℕ) :=
  {w | |occupationStep g q k w| ≤ δ}.indicator (occupationStep g q k)

private def keptError (M N : RealProcess) (g : Conf → ℝ) (q : ℕ → ℝ≥0) (δ : ℝ) (k : ℕ) :=
  keptCross M N q δ k - keptOccupation g q δ k

private theorem keptError_measurable {M N : RealProcess} (hM : PairMartingale M)
    (hN : PairMartingale N) {g : Conf → ℝ} (hg : Measurable g)
    {q : ℕ → ℝ≥0} (hq : Monotone q) (δ : ℝ) (k : ℕ) :
    Measurable[pairPast (q (k+1))] (keptError M N g q δ k) := by
  let : MeasurableSpace JointPath := pairPast (q (k+1))
  have ha := occupationStep_measurable hg hq k
  exact (((meshIncrement_measurable hM hq k).mul (meshIncrement_measurable hN hq k)).indicator
    (largeCross_measurable hM hN hq δ k).compl).sub
    (ha.indicator (measurableSet_le ha.abs measurable_const))

private theorem keptError_abs_le (M N : RealProcess) (g : Conf → ℝ) (q : ℕ → ℝ≥0)
    {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) (w : JointPath) :
    |keptError M N g q δ k w| ≤ δ^2 + δ := by
  have hcross : |keptCross M N q δ k w| ≤ δ^2 := by
    unfold keptCross
    by_cases h : w ∈ largeCross M N q δ k
    · simp [h, sq_nonneg]
    · rw [indicator_of_mem (mem_compl h), abs_mul, pow_two]
      have hh : ¬ (δ < |meshIncrement M q k w| ∨ δ < |meshIncrement N q k w|) := h
      exact mul_le_mul (le_of_not_gt (fun hx => hh (Or.inl hx)))
        (le_of_not_gt (fun hx => hh (Or.inr hx))) (abs_nonneg _) hδ
  have hocc : |keptOccupation g q δ k w| ≤ δ := by
    unfold keptOccupation
    by_cases hw : |occupationStep g q k w| ≤ δ
    · simp [hw]
    · simpa [hw] using hδ
  unfold keptError
  simp only [Pi.sub_apply]
  exact (show |keptCross M N q δ k w - keptOccupation g q δ k w| ≤
      |keptCross M N q δ k w| + |keptOccupation g q δ k w| by
    simpa only [sub_eq_add_neg,abs_neg] using
      abs_add_le (keptCross M N q δ k w) (-keptOccupation g q δ k w)).trans
    (add_le_add hcross hocc)

private theorem keptError_memLp {M N : RealProcess} (hM : PairMartingale M)
    (hN : PairMartingale N) {g : Conf → ℝ} (hg : Measurable g)
    {q : ℕ → ℝ≥0} (hq : Monotone q) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    MemLp (keptError M N g q δ k) 2 rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  have hm : Measurable (keptError M N g q δ k) :=
    (keptError_measurable hM hN hg hq δ k).mono (history.le _) le_rfl
  exact MemLp.of_bound hm.aestronglyMeasurable (δ^2+δ)
    (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]
      exact keptError_abs_le M N g q hδ k w)

private theorem keptError_sq_le (M N : RealProcess) (g : Conf → ℝ) (q : ℕ → ℝ≥0)
    {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) (w : JointPath) :
    (keptError M N g q δ k w)^2 ≤
      2*δ^2*(meshIncrement M q k w)^2 + 2*δ*|occupationStep g q k w| := by
  have hcross : (keptCross M N q δ k w)^2 ≤ δ^2*(meshIncrement M q k w)^2 := by
    unfold keptCross
    by_cases h : w ∈ largeCross M N q δ k
    · simp [h]
      positivity
    · rw [indicator_of_mem (mem_compl h), mul_pow, mul_comm]
      have hh : ¬ (δ < |meshIncrement M q k w| ∨ δ < |meshIncrement N q k w|) := h
      have hn : |meshIncrement N q k w| ≤ δ := le_of_not_gt (fun hx => hh (Or.inr hx))
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hn 2
  have hocc : (keptOccupation g q δ k w)^2 ≤ δ*|occupationStep g q k w| := by
    unfold keptOccupation
    by_cases hw : |occupationStep g q k w| ≤ δ
    · have hh := mul_le_mul_of_nonneg_right hw (abs_nonneg (occupationStep g q k w))
      rw [← pow_two, sq_abs] at hh
      simpa [hw] using hh
    · simpa [hw] using mul_nonneg hδ (abs_nonneg (occupationStep g q k w))
  change (keptCross M N q δ k w - keptOccupation g q δ k w)^2 ≤ _
  nlinarith [sq_nonneg (keptCross M N q δ k w + keptOccupation g q δ k w)]

private theorem keptError_approx_le (M N : RealProcess) (g : Conf → ℝ) (q : ℕ → ℝ≥0)
    (δ : ℝ) (k : ℕ) (w : JointPath) :
    |compensatedIncrement M N g (q k) (q (k+1)) w - keptError M N g q δ k w| ≤
      (largeCross M N q δ k).indicator
        (fun z => |meshIncrement M q k z * meshIncrement N q k z|) w +
      (if δ < |occupationStep g q k w| then |occupationStep g q k w| else 0) := by
  classical
  have hC : |meshIncrement M q k w * meshIncrement N q k w - keptCross M N q δ k w| =
      (largeCross M N q δ k).indicator
        (fun z => |meshIncrement M q k z * meshIncrement N q k z|) w := by
    by_cases h : w ∈ largeCross M N q δ k <;> simp [keptCross,h]
  have hA : |occupationStep g q k w - keptOccupation g q δ k w| =
      if δ < |occupationStep g q k w| then |occupationStep g q k w| else 0 := by
    by_cases h : δ < |occupationStep g q k w|
    · simp [keptOccupation,h,not_le_of_gt h]
    · simp [keptOccupation,h,le_of_not_gt h]
  rw [← hC, ← hA]
  have eq : compensatedIncrement M N g (q k) (q (k+1)) w - keptError M N g q δ k w =
      (meshIncrement M q k w * meshIncrement N q k w - keptCross M N q δ k w) -
        (occupationStep g q k w - keptOccupation g q δ k w) := by
    unfold compensatedIncrement keptError meshIncrement occupationStep
    simp only [Pi.sub_apply]
    ring
  rw [eq]
  simpa only [sub_eq_add_neg,abs_neg] using
    abs_add_le (meshIncrement M q k w * meshIncrement N q k w - keptCross M N q δ k w)
      (-(occupationStep g q k w - keptOccupation g q δ k w))

private theorem keptRow_secondMoment {M N : RealProcess} (hM : SquareMartingale M)
    (hN : SquareMartingale N) {g : Conf → ℝ} (hg : Measurable g) (hi : Integrable g palmLaw)
    {q : ℕ → ℝ≥0} (hq : Monotone q) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∑ k ∈ Finset.range n, ∫ w, (keptError M N g q δ k w)^2 ∂rootCompleted) ≤
      2*δ^2*(∫ w, (M (q n) w)^2 ∂rootCompleted) +
        2*δ*(∫ w, timeDensity (fun η => |g η|) (q n) w ∂rootCompleted) := by
  let : MeasurableSpace JointPath := ambient root
  have hL (k : ℕ) : MemLp (keptError M N g q δ k) 2 rootCompleted :=
    keptError_memLp hM.1 hN.1 hg hq hδ k
  let F := quadraticSum M q n
  let G (w : JointPath) := ∑ k ∈ Finset.range n, |occupationStep g q k w|
  let A := timeDensity (fun η => |g η|) (q n)
  have hF := quadraticSum_integrable hM.2.1 q n
  have hA := timeDensity_integrable hg.abs hi.abs (q n)
  have hG : Integrable G rootCompleted := by
    exact integrable_finsetSum _ fun k _ =>
      ((timeDensity_integrable hg hi _).sub (timeDensity_integrable hg hi _)).abs
  have hvar : G ≤ᵐ[rootCompleted] A := by
    filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from timeDensity_variation_ae hg hi] with w hw
    exact hw q hq n
  rw [← integral_finsetSum _ (fun k _ => (hL k).integrable_sq)]
  calc
    _ ≤ ∫ w, 2*δ^2*F w + 2*δ*G w ∂rootCompleted := by
      apply integral_mono (integrable_finsetSum _ fun k _ => (hL k).integrable_sq)
        ((hF.const_mul _).add (hG.const_mul _))
      intro w
      change (∑ k ∈ Finset.range n, (keptError M N g q δ k w)^2) ≤ 2*δ^2*F w + 2*δ*G w
      unfold F G quadraticSum
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => keptError_sq_le M N g q hδ k w
    _ = 2*δ^2*(∫ w, F w ∂rootCompleted) + 2*δ*(∫ w, G w ∂rootCompleted) := by
      rw [integral_add (f := fun w => 2*δ^2*F w) (g := fun w => 2*δ*G w)
        (hF.const_mul _) (hG.const_mul _), integral_const_mul (f := F),
        integral_const_mul (f := G)]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (quadraticSum_mean hM.1 hM.2.1 hq n) (by positivity))
      (mul_le_mul_of_nonneg_left (integral_mono_ae hG hA hvar) (by positivity))

private def occupationTail (g : Conf → ℝ) (q : ℕ → ℝ≥0) (n : ℕ) (δ : ℝ) (w : JointPath) :=
  ∑ k ∈ Finset.range n, if δ < |occupationStep g q k w| then |occupationStep g q k w| else 0

private theorem keptRow_meanApprox {M N : RealProcess} (hM : SquareMartingale M)
    (hN : SquareMartingale N) {g : Conf → ℝ} (hg : Measurable g) (hi : Integrable g palmLaw)
    {q : ℕ → ℝ≥0} (hq : Monotone q) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∑ k ∈ Finset.range n, ∫ w, |compensatedIncrement M N g (q k) (q (k+1)) w -
      keptError M N g q δ k w| ∂rootCompleted) ≤
      (∫ w, crossTail M N q n δ w ∂rootCompleted) +
        ∫ w, occupationTail g q n δ w ∂rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  let A (k : ℕ) (w : JointPath) := if δ < |occupationStep g q k w| then |occupationStep g q k w| else 0
  let B (k : ℕ) := (largeCross M N q δ k).indicator
    (fun z => |meshIncrement M q k z * meshIncrement N q k z|)
  have hA (k : ℕ) : Integrable (A k) rootCompleted := by
    have hI : Integrable (occupationStep g q k) rootCompleted :=
      (timeDensity_integrable hg hi _).sub (timeDensity_integrable hg hi _)
    exact hI.abs.indicator (measurableSet_lt measurable_const
      ((occupationStep_measurable hg hq k).mono (history.le _) le_rfl).abs)
  have hB (k : ℕ) : Integrable (B k) rootCompleted := by
    exact (((hM.2.1 _).sub (hM.2.1 _)).integrable_mul
      ((hN.2.1 _).sub (hN.2.1 _))).abs.indicator
      (history.le _ _ (largeCross_measurable hM.1 hN.1 hq δ k))
  change _ ≤ (∫ w, ∑ k ∈ Finset.range n, B k w ∂rootCompleted) +
    ∫ w, ∑ k ∈ Finset.range n, A k w ∂rootCompleted
  rw [integral_finsetSum _ (fun k _ => hB k), integral_finsetSum _ (fun k _ => hA k),
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have hD : Integrable (compensatedIncrement M N g (q k) (q (k+1))) rootCompleted :=
    (((hM.2.1 _).sub (hM.2.1 _)).integrable_mul ((hN.2.1 _).sub (hN.2.1 _))).sub
    ((timeDensity_integrable hg hi _).sub (timeDensity_integrable hg hi _))
  have hL : MemLp (keptError M N g q δ k) 2 rootCompleted :=
    keptError_memLp hM.1 hN.1 hg hq hδ k
  rw [← integral_add (hB k) (hA k)]
  exact integral_mono (hD.sub (hL.integrable one_le_two)).abs ((hB k).add (hA k))
    (keptError_approx_le M N g q δ k)

set_option maxHeartbeats 800000 in
/-- At every fixed horizon the dyadic covariation converges in mean on
the completed rooted law, with just the frozen compensator and martingale hypotheses. -/
theorem dyadic_covariation_error_mean {M N : RealProcess} {g : Conf → ℝ}
    (hM : SquareMartingale M) (hN : SquareMartingale N) (hg : ProductCompensator M N g)
    (T : ℝ≥0) :
    Tendsto (fun n => ∫ w, |dyadicCovariation M N T n w - timeDensity g T w| ∂rootCompleted)
      atTop (𝓝 0) := by
  let : MeasurableSpace JointPath := ambient root
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (integral_nonneg fun _ => abs_nonneg _)
  · intro a ha
    let r := a/4
    have hr : 0 < r := by dsimp [r]; positivity
    let U := ∫ w, (M T w)^2 ∂rootCompleted
    let V := ∫ w, timeDensity (fun η => |g η|) T w ∂rootCompleted
    have hc : Continuous (fun x : ℝ => (2*x^2*U + 2*x*V)/r) := by fun_prop
    have hcont : Tendsto (fun x : ℝ => (2*x^2*U + 2*x*V)/r) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hgood : ∀ᶠ x : ℝ in 𝓝[>] 0, (2*x^2*U + 2*x*V)/r < a/4 :=
      hcont.eventually (gt_mem_nhds (show 0 < a/4 by positivity))
    obtain ⟨δ,hδ,hδ'⟩ := (eventually_mem_nhdsWithin.and hgood).exists
    change 0 < δ at hδ
    let q (n : ℕ) := dyadicTime T n
    have htail := (dyadic_crossTail_zero hM hN T hδ).add
      (timeDensity_dyadic_tail_zero hg.1 hg.2.1 T hδ)
    have htail' : Tendsto (fun n =>
        (∫ w, crossTail M N (q n) (2^n) δ w ∂rootCompleted) +
          ∫ w, occupationTail g (q n) (2^n) δ w ∂rootCompleted) atTop (𝓝 0) := by
      rw [show (0:ℝ) = 0 + 0 by ring]
      exact htail
    filter_upwards [htail'.eventually (gt_mem_nhds (show 0 < a/8 by positivity))] with n hn
    let D (k : ℕ) := compensatedIncrement M N g (q n k) (q n (k+1))
    let F := keptError M N g (q n) δ
    have hD (k : ℕ) : Integrable (D k) rootCompleted :=
      (((hM.2.1 _).sub (hM.2.1 _)).integrable_mul ((hN.2.1 _).sub (hN.2.1 _))).sub
      ((timeDensity_integrable hg.1 hg.2.1 _).sub (timeDensity_integrable hg.1 hg.2.1 _))
    have hm (k : ℕ) : Measurable[pairPast (q n (k+1))] (F k) :=
      keptError_measurable hM.1 hN.1 hg.1 (dyadicTime_mono T n) δ k
    have hF (k : ℕ) : MemLp (F k) 2 rootCompleted :=
      keptError_memLp hM.1 hN.1 hg.1 (dyadicTime_mono T n) hδ.le k
    have hrow := centered_row_mean_error (dyadicTime_mono T n) (n := 2^n)
      (fun k _ => hD k) (fun k _ C hC =>
        compensatedIncrement_centered hM hN hg (dyadicTime_mono T n (Nat.le_succ k)) hC)
      (fun k _ => hF k) (fun k _ => hm k) hr
    have hvar := keptRow_secondMoment hM hN hg.1 hg.2.1 (dyadicTime_mono T n) (2^n) hδ.le
    have hvar' :
        (∑ k ∈ Finset.range (2^n), ∫ w, (F k w)^2 ∂rootCompleted)/r ≤
          (2*δ^2*U+2*δ*V)/r := by
      simpa only [F, q, U, V, dyadicTime_end] using div_le_div_of_nonneg_right hvar hr.le
    have herr := keptRow_meanApprox hM hN hg.1 hg.2.1 (dyadicTime_mono T n) (2^n) hδ.le
    have he : (∫ w, |dyadicCovariation M N T n w - timeDensity g T w| ∂rootCompleted) =
        ∫ w, |∑ k ∈ Finset.range (2^n), D k w| ∂rootCompleted := by
      simp only [D, q, dyadic_sum_compensated]
    rw [he]
    change (∫ w, _ ∂rootCompleted) < a
    have hve := lt_of_le_of_lt hvar' hδ'
    have hee : (∑ k ∈ Finset.range (2^n), ∫ w, |D k w-F k w| ∂rootCompleted) < a/8 :=
      herr.trans_lt hn
    refine hrow.trans_lt ?_
    calc
      _ ≤ r + a/4 + 2*(a/8) :=
        add_le_add (add_le_add le_rfl hve.le) (mul_le_mul_of_nonneg_left hee.le (by norm_num))
      _ < a := by change a/4 + a/4 + 2*(a/8) < a; linarith

/-- General reconstruction of the literal bracket from a product compensator
on the actual pair filtration. -/
theorem ginInf_bracketRealization : BracketRealization := by
  intro M N g hM hN hg T ε hε
  let : MeasurableSpace JointPath := ambient root
  let F (n : ℕ) (w : JointPath) := |dyadicCovariation M N T n w - timeDensity g T w|
  have hF (n : ℕ) : Integrable (F n) rootCompleted := by
    unfold F dyadicCovariation
    apply Integrable.abs
    refine (integrable_finsetSum _ fun k _ => ?_).sub (timeDensity_integrable hg.1 hg.2.1 T)
    exact ((hM.2.1 _).sub (hM.2.1 _)).integrable_mul ((hN.2.1 _).sub (hN.2.1 _))
  have hb (n : ℕ) : root {w | ε < F n w} ≤
      ENNReal.ofReal ((∫ w, F n w ∂rootCompleted)/ε) := by
    change rootCompleted {w | ε < F n w} ≤ _
    rw [ENNReal.ofReal_div_of_pos hε,
      ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)]
    calc
      _ ≤ ENNReal.ofReal ε *
          rootCompleted {w | ENNReal.ofReal ε ≤ ENNReal.ofReal (F n w)} := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (measure_mono fun w hw =>
          ENNReal.ofReal_le_ofReal (le_of_lt hw)) zero_le
      _ ≤ ∫⁻ w, ENNReal.ofReal (F n w) ∂rootCompleted :=
        mul_meas_ge_le_lintegral₀ (hF n).aestronglyMeasurable.aemeasurable.ennreal_ofReal _
      _ = _ := (ofReal_integral_eq_lintegral_ofReal (hF n)
        (Eventually.of_forall fun _ => abs_nonneg _)).symm
  have hlim := dyadic_covariation_error_mean hM hN hg T
  have hbLim : Tendsto (fun n => ENNReal.ofReal ((∫ w, F n w ∂rootCompleted)/ε))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_div, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp (hlim.div_const ε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbLim
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall hb)

section FormGraph

private def martingaleValue {m : RelDom → RealProcess} (hm : EnvMartsQC m)
    (t : ℝ≥0) (u : RelDom) : @Lp JointPath ℝ (ambient root) _ 2 rootCompleted :=
  ((hm.1 u).2.1 t).toLp (m u t)

private theorem martingaleValue_inner {m : RelDom → RealProcess} (hm : EnvMartsQC m)
    (t : ℝ≥0) (u v : RelDom) :
    inner ℝ (martingaleValue hm t u) (martingaleValue hm t v) =
      2*(t:ℝ)*relativeForm.energy u v := by
  let : MeasurableSpace JointPath := ambient root
  rw [L2.inner_def, ← hm.2.2 u v t]
  apply integral_congr_ae
  filter_upwards [((hm.1 u).2.1 t).coeFn_toLp, ((hm.1 v).2.1 t).coeFn_toLp] with w hu hv
  change inner ℝ (((hm.1 u).2.1 t).toLp (m u t) w)
    (((hm.1 v).2.1 t).toLp (m v t) w) = _
  simp only [hu,hv,Real.inner_apply]

private theorem martingaleValue_norm_le {m : RelDom → RealProcess} (hm : EnvMartsQC m)
    (t : ℝ≥0) (u : RelDom) :
    ‖martingaleValue hm t u‖ ≤ Real.sqrt (2*(t:ℝ))*‖u‖ := by
  have hpos : 0 ≤ 2*(t:ℝ) := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  have hv : ‖martingaleValue hm t u‖^2 = 2*(t:ℝ)*relativeForm.energy u u := by
    rw [← real_inner_self_eq_norm_sq, martingaleValue_inner]
  rw [mul_pow, Real.sq_sqrt hpos, hv, relativeForm.graph_norm_sq]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hpos

/-- The covariance clause fixes the martingale family as a bounded linear
operator from the pinned relative form domain at every deterministic time. -/
def martingaleValueCLM {m : RelDom → RealProcess} (hm : EnvMartsQC m) (t : ℝ≥0) :
    RelDom →L[ℝ] @Lp JointPath ℝ (ambient root) _ 2 rootCompleted := by
  let L : RelDom →ₗ[ℝ] @Lp JointPath ℝ (ambient root) _ 2 rootCompleted := {
    toFun := martingaleValue hm t
    map_add' := by
      intro u v
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        martingaleValue_inner, map_add, LinearMap.add_apply]
      ring
    map_smul' := by
      intro c u
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [← real_inner_self_eq_norm_sq]
      simp only [RingHom.id_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, martingaleValue_inner, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring }
  exact L.mkContinuous _ (martingaleValue_norm_le hm t)

theorem martingaleValueCLM_ae {m : RelDom → RealProcess} (hm : EnvMartsQC m)
    (t : ℝ≥0) (u : RelDom) :
    martingaleValueCLM hm t u =ᵐ[rootCompleted] m u t :=
  ((hm.1 u).2.1 t).coeFn_toLp

private theorem norm_toLp_sq_general {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : Ω → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private theorem integral_mul_norm_le_L2 {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have h2 : Real.HolderConjugate (2:ℝ) 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by norm_num; exact hf
  have hg' : MemLp g (ENNReal.ofReal 2) μ := by norm_num; exact hg
  have h := integral_mul_norm_le_Lp_mul_Lq h2 hf' hg'
  have h' : (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h
  rw [← norm_toLp_sq_general hf, ← norm_toLp_sq_general hg,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h'
  exact h'


private theorem integrable_inner_Lp {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : Lp E 2 μ) :
    Integrable (fun x => inner ℝ (u x) (v x)) μ :=
  ((Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm).mono'
    ((Lp.stronglyMeasurable u).inner (Lp.stronglyMeasurable v)).aestronglyMeasurable
    (Eventually.of_forall fun _ => abs_real_inner_le_norm _ _)

private theorem norm_toL1_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) :
    ‖hf.toL1 f‖ = ∫ w, ‖f w‖ ∂μ := by
  exact (Integrable.norm_toL1_eq_lintegral_norm f hf).trans
    (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
      hf.norm.aestronglyMeasurable).symm

private theorem norm_L1_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (g : Lp ℝ 1 μ) : ‖g‖ = ∫ w, ‖g w‖ ∂μ := by
  simpa only [Integrable.toL1_coeFn] using norm_toL1_integral (L1.integrable_coeFn g)

private theorem l1Inner_toL1_bound {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : Lp E 2 μ) :
    ‖(integrable_inner_Lp u v).toL1 (fun x => inner ℝ (u x) (v x))‖ ≤ ‖u‖*‖v‖ := by
  rw [norm_toL1_integral]
  calc
    _ ≤ ∫ x, ‖u x‖*‖v x‖ ∂μ := by
      apply integral_mono (integrable_inner_Lp u v).norm
        ((Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm)
      exact fun _ => abs_real_inner_le_norm _ _
    _ ≤ ‖(Lp.memLp u).toLp u‖*‖(Lp.memLp v).toLp v‖ :=
      integral_mul_norm_le_L2 (Lp.memLp u) (Lp.memLp v)
    _ = _ := by rw [Lp.toLp_coeFn, Lp.toLp_coeFn]

/-- Left insertion in the real inner product, as a bounded map from L² to L¹. -/
private def l1Inner {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : Lp E 2 μ) : Lp E 2 μ →L[ℝ] Lp ℝ 1 μ := by
  let f (u : Lp E 2 μ) := (integrable_inner_Lp u v).toL1 (fun x => inner ℝ (u x) (v x))
  have hf (u : Lp E 2 μ) : f u =ᵐ[μ] fun x => inner ℝ (u x) (v x) :=
    (integrable_inner_Lp u v).coeFn_toL1
  let L : Lp E 2 μ →ₗ[ℝ] Lp ℝ 1 μ := {
    toFun := f
    map_add' := by
      intro u u'
      apply Lp.ext
      filter_upwards [hf (u+u'),hf u,hf u',Lp.coeFn_add (f u) (f u'),Lp.coeFn_add u u']
        with x h1 h2 h3 h4 h5
      rw [h1,h4]
      simp only [Pi.add_apply] at h5 ⊢
      rw [h5,h2,h3,inner_add_left]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [hf (c • u),hf u,Lp.coeFn_smul c (f u),Lp.coeFn_smul c u]
        with x h1 h2 h3 h4
      rw [RingHom.id_apply, h1,h3]
      simp only [Pi.smul_apply] at h4 ⊢
      rw [h4,h2,real_inner_smul_left]
      rfl }
  exact L.mkContinuous ‖v‖ fun u => (l1Inner_toL1_bound u v).trans_eq (mul_comm _ _)

private theorem l1Inner_ae {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : Lp E 2 μ) :
    l1Inner v u =ᵐ[μ] fun x => inner ℝ (u x) (v x) :=
  (integrable_inner_Lp u v).coeFn_toL1

private def readOccurrence (g : Lp ℝ 1 GinInst.νs) (η : Conf) : ℝ :=
  ∫ z, g (η,z) ∂η.toMeasure

private theorem occurrenceFibres (g : Lp ℝ 1 GinInst.νs) :
    ∀ᵐ η ∂palmLaw, Integrable (fun z => g (η,z)) η.toMeasure :=
  (Measure.integrable_compProd_iff (L1.integrable_coeFn g).aestronglyMeasurable).mp
    (L1.integrable_coeFn g) |>.1

private theorem readOccurrence_integrable (g : Lp ℝ 1 GinInst.νs) :
    Integrable (readOccurrence g) palmLaw :=
  (L1.integrable_coeFn g).integral_compProd

private def readOccurrenceCLM : Lp ℝ 1 GinInst.νs →L[ℝ] Lp ℝ 1 palmLaw := by
  let f (g : Lp ℝ 1 GinInst.νs) := (readOccurrence_integrable g).toL1 (readOccurrence g)
  have hf (g : Lp ℝ 1 GinInst.νs) : f g =ᵐ[palmLaw] readOccurrence g :=
    (readOccurrence_integrable g).coeFn_toL1
  let L : Lp ℝ 1 GinInst.νs →ₗ[ℝ] Lp ℝ 1 palmLaw := {
    toFun := f
    map_add' := by
      intro g h
      apply Lp.ext
      filter_upwards [hf (g+h),hf g,hf h,Lp.coeFn_add (f g) (f h),
        Measure.ae_ae_of_ae_compProd (Lp.coeFn_add g h),occurrenceFibres g,occurrenceFibres h]
        with η he hg hh hadd hFib gi hi
      rw [he,hadd]
      simp only [Pi.add_apply,hg,hh]
      unfold readOccurrence
      exact (integral_congr_ae hFib).trans (integral_add gi hi)
    map_smul' := by
      intro c g
      apply Lp.ext
      filter_upwards [hf (c • g),hf g,Lp.coeFn_smul c (f g),
        Measure.ae_ae_of_ae_compProd (Lp.coeFn_smul c g)] with η he hg hs hFib
      rw [RingHom.id_apply,he,hs]
      simp only [Pi.smul_apply,hg]
      unfold readOccurrence
      exact (integral_congr_ae hFib).trans (integral_smul c _) }
  refine L.mkContinuous 1 (fun g => ?_)
  change ‖(readOccurrence_integrable g).toL1 _‖ ≤ 1 * ‖g‖
  rw [norm_toL1_integral, one_mul]
  have h := (Measure.integrable_compProd_iff (L1.integrable_coeFn g).aestronglyMeasurable).mp
    (L1.integrable_coeFn g)
  calc
    _ ≤ ∫ η, ∫ z, ‖g (η,z)‖ ∂η.toMeasure ∂palmLaw :=
      integral_mono (readOccurrence_integrable g).norm h.2 fun η =>
        norm_integral_le_integral_norm (fun z => g (η,z))
    _ = ∫ z, ‖g z‖ ∂GinInst.νs := (Measure.integral_compProd (L1.integrable_coeFn g).norm).symm
    _ = ‖g‖ := by rw [norm_L1_integral]

private theorem readOccurrenceCLM_ae (g : Lp ℝ 1 GinInst.νs) :
    readOccurrenceCLM g =ᵐ[palmLaw] readOccurrence g :=
  (readOccurrence_integrable g).coeFn_toL1

private def slotLeftCLM (v : RelDom) : RelDom →L[ℝ] Lp ℝ 1 palmLaw :=
  (l1Inner (commonDer v)).comp commonDer +
    (readOccurrenceCLM.comp (l1Inner (occDer v))).comp occDer

private theorem slotLeftCLM_ae (u v : RelDom) :
    slotLeftCLM v u =ᵐ[palmLaw] slotPair 0 0 u v := by
  have ht := l1Inner_ae (commonDer u) (commonDer v)
  have ho := l1Inner_ae (occDer u) (occDer v)
  filter_upwards [ht, readOccurrenceCLM_ae (l1Inner (occDer v) (occDer u)),
    Measure.ae_ae_of_ae_compProd ho,
    Lp.coeFn_add (l1Inner (commonDer v) (commonDer u))
      (readOccurrenceCLM (l1Inner (occDer v) (occDer u)))] with η hT hread hO hAdd
  change ((l1Inner (commonDer v) (commonDer u)) +
      readOccurrenceCLM (l1Inner (occDer v) (occDer u))) η = _
  rw [hAdd]
  simp only [Pi.add_apply, hT, hread, slotPair, readOccurrence, dSlot, zero_sub,
    inner_neg_left, inner_neg_right, neg_neg]
  exact congrArg (inner ℝ (commonDer u η) (commonDer v η) + ·) (integral_congr_ae hO)

private def brownianLeftCLM (a : ℂ) : RelDom →L[ℝ] Lp ℝ 1 palmLaw :=
  - (l1Inner (Lp.const 2 palmLaw a)).comp commonDer

private theorem brownianLeftCLM_ae (a : ℂ) (u : RelDom) :
    brownianLeftCLM a u =ᵐ[palmLaw] fun η => -inner ℝ a (commonDer u η) := by
  filter_upwards [l1Inner_ae (commonDer u) (Lp.const 2 palmLaw a),
    Lp.coeFn_const 2 palmLaw a, Lp.coeFn_neg (l1Inner (Lp.const 2 palmLaw a) (commonDer u))]
    with η h1 h2 h3
  change (-(l1Inner (Lp.const 2 palmLaw a) (commonDer u))) η = _
  rw [h3]
  simp only [Pi.neg_apply, h1, h2, Function.const_apply]
  rw [real_inner_comm]


private def eventL1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Set Ω) :
    Lp ℝ 1 μ →L[ℝ] ℝ := by
  let L : Lp ℝ 1 μ →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ w in A, f w ∂μ
    map_add' := by
      intro f g
      change (∫ w in A, (f+g) w ∂μ) = _
      have he : ⇑(f+g) =ᵐ[μ.restrict A] fun w => f w+g w := ae_restrict_of_ae (Lp.coeFn_add f g)
      rw [integral_congr_ae he, integral_add (L1.integrable_coeFn f).integrableOn
        (L1.integrable_coeFn g).integrableOn]
    map_smul' := by
      intro c f
      change (∫ w in A, (c • f) w ∂μ) = c * ∫ w in A, f w ∂μ
      rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c f))]
      exact integral_const_mul c _ }
  refine L.mkContinuous 1 (fun f => ?_)
  change ‖∫ w in A, f w ∂μ‖ ≤ 1 * ‖f‖
  rw [one_mul]
  calc
    _ ≤ ∫ w in A, ‖f w‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ w, ‖f w‖ ∂μ :=
      setIntegral_le_integral (L1.integrable_coeFn f).norm (Eventually.of_forall fun _ => norm_nonneg _)
    _ = ‖f‖ := by rw [norm_L1_integral]

private theorem lpMeas {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    (f : Lp ℝ p μ) : Measurable f := (Lp.stronglyMeasurable f).measurable

private def occupationEvent (t : ℝ≥0) (A : Set JointPath) :
    Lp ℝ 1 palmLaw →L[ℝ] ℝ := by
  let : MeasurableSpace JointPath := ambient root
  let L : Lp ℝ 1 palmLaw →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ w in A, timeDensity f t w ∂rootCompleted
    map_add' := by
      intro f g
      change (∫ w in A, timeDensity (f+g : Lp ℝ 1 palmLaw) t w ∂rootCompleted) =
        (∫ w in A, timeDensity f t w ∂rootCompleted) + ∫ w in A, timeDensity g t w ∂rootCompleted
      have h := timeDensity_congr_ae_all (lpMeas (f+g)) ((lpMeas f).add (lpMeas g))
        (Lp.coeFn_add f g)
      have hh := timeDensity_add_ae_all (lpMeas f) (lpMeas g) (L1.integrable_coeFn f)
        (L1.integrable_coeFn g)
      have he : timeDensity (f+g : Lp ℝ 1 palmLaw) t =ᵐ[rootCompleted]
          fun w => timeDensity f t w + timeDensity g t w := by
        filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from h,
          show ∀ᵐ w ∂rootCompleted, _ from hh] with w hw h'
        exact (hw t).trans (h' t)
      rw [integral_congr_ae (ae_restrict_of_ae he), integral_add
        (timeDensity_integrable (lpMeas f) (L1.integrable_coeFn f) t).integrableOn
        (timeDensity_integrable (lpMeas g) (L1.integrable_coeFn g) t).integrableOn]
    map_smul' := by
      intro c f
      change (∫ w in A, timeDensity (c • f : Lp ℝ 1 palmLaw) t w ∂rootCompleted) =
        c * ∫ w in A, timeDensity f t w ∂rootCompleted
      have h := timeDensity_congr_ae_all (lpMeas (c • f)) ((lpMeas f).const_smul c) (Lp.coeFn_smul c f)
      have he : timeDensity (c • f : Lp ℝ 1 palmLaw) t =ᵐ[rootCompleted]
          fun w => c * timeDensity f t w := by
        filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from h] with w hw
        rw [hw t]
        exact intervalIntegral.integral_const_mul c _
      rw [integral_congr_ae (ae_restrict_of_ae he), integral_const_mul (f := timeDensity f t)] }
  refine L.mkContinuous (t:ℝ) (fun f => ?_)
  change ‖∫ w in A, timeDensity f t w ∂rootCompleted‖ ≤ (t:ℝ)*‖f‖
  calc
    _ ≤ ∫ w in A, |timeDensity f t w| ∂rootCompleted := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := rootCompleted.restrict A) (timeDensity f t)
    _ ≤ ∫ w, |timeDensity f t w| ∂rootCompleted :=
      setIntegral_le_integral (timeDensity_integrable (lpMeas f) (L1.integrable_coeFn f) t).abs
        (Eventually.of_forall fun _ => abs_nonneg _)
    _ ≤ (t:ℝ) * ∫ η, |f η| ∂palmLaw :=
      integral_abs_timeDensity_le (lpMeas f) (L1.integrable_coeFn f) t
    _ = _ := by simp only [norm_L1_integral, Real.norm_eq_abs]

private theorem occupationEvent_apply {f : Lp ℝ 1 palmLaw} {g : Conf → ℝ}
    (hg : Measurable g) (he : f =ᵐ[palmLaw] g) (t : ℝ≥0) (A : Set JointPath) :
    occupationEvent t A f = ∫ w in A, timeDensity g t w ∂rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  change (∫ w in A, timeDensity f t w ∂rootCompleted) = _
  have h := timeDensity_congr_ae_all (lpMeas f) hg he
  exact integral_congr_ae (ae_restrict_of_ae (show ∀ᵐ w ∂rootCompleted, _ from h.mono fun _ hw => hw t))

private def productEvent {m : RelDom → RealProcess} (hm : EnvMartsQC m)
    {N : RealProcess} (hN : SquareMartingale N) (t : ℝ≥0) (A : Set JointPath) : RelDom →L[ℝ] ℝ := by
  let : MeasurableSpace JointPath := ambient root
  let p : Lp ℝ 2 rootCompleted := (hN.2.1 t).toLp (N t)
  exact ((eventL1 (μ := rootCompleted) A).comp (l1Inner p)).comp (martingaleValueCLM hm t)

private theorem productEvent_apply {m : RelDom → RealProcess} (hm : EnvMartsQC m)
    {N : RealProcess} (hN : SquareMartingale N) (t : ℝ≥0) (A : Set JointPath) (u : RelDom) :
    productEvent hm hN t A u = ∫ w in A, m u t w * N t w ∂rootCompleted := by
  let : MeasurableSpace JointPath := ambient root
  let Nlp := (hN.2.1 t).toLp (N t)
  change (∫ w in A, l1Inner Nlp (martingaleValueCLM hm t u) w ∂rootCompleted) = _
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [l1Inner_ae (martingaleValueCLM hm t u) Nlp, martingaleValueCLM_ae hm t u,
    (hN.2.1 t).coeFn_toLp] with w h1 h2 h3
  rw [h1,h2,show Nlp w = N t w from h3,Real.inner_apply]

private theorem productCompensator_on_dense_span {m : RelDom → RealProcess} (hm : EnvMartsQC m)
    {N : RealProcess} (hN : SquareMartingale N) {D : Set RelDom}
    (hDense : Dense (Submodule.span ℝ D : Set RelDom))
    (G : RelDom →L[ℝ] Lp ℝ 1 palmLaw) (g : RelDom → Conf → ℝ)
    (hg : ∀ u, Measurable (g u)) (hi : ∀ u, Integrable (g u) palmLaw)
    (hG : ∀ u, G u =ᵐ[palmLaw] g u)
    (hCore : ∀ u ∈ D, ProductCompensator (m u) N (g u)) (u : RelDom) :
    ProductCompensator (m u) N (g u) := by
  let : MeasurableSpace JointPath := ambient root
  refine ⟨hg u,hi u,timeDensity_intervalIntegrable (hg u) (hi u),⟨?_,?_⟩⟩
  · intro t
    exact ⟨(((hm.1 u).1.1 t).1.mul (hN.1.1 t).1).sub (timeDensity_history (hg u) t),
      (((hm.1 u).2.1 t).integrable_mul (hN.2.1 t)).sub (timeDensity_integrable (hg u) (hi u) t)⟩
  · intro s t hst A hA
    let L := (productEvent hm hN t A - (occupationEvent t A).comp G) -
      (productEvent hm hN s A - (occupationEvent s A).comp G)
    have he (q : ℝ≥0) (v : RelDom) :
        (productEvent hm hN q A - (occupationEvent q A).comp G) v =
          ∫ w in A, m v q w * N q w - timeDensity (g v) q w ∂rootCompleted := by
      change productEvent hm hN q A v - occupationEvent q A (G v) = _
      rw [productEvent_apply, occupationEvent_apply (hg v) (hG v)]
      exact (integral_sub (f := fun w => m v q w * N q w)
        (((hm.1 v).2.1 q).integrable_mul (hN.2.1 q)).integrableOn
        (timeDensity_integrable (hg v) (hi v) q).integrableOn).symm
    have hZ (v : RelDom) : L v = 0 ↔
        (∫ w in A, m v t w * N t w - timeDensity (g v) t w ∂rootCompleted) =
          ∫ w in A, m v s w * N s w - timeDensity (g v) s w ∂rootCompleted := by
      change ((productEvent hm hN t A - (occupationEvent t A).comp G) v -
        (productEvent hm hN s A - (occupationEvent s A).comp G) v = 0) ↔ _
      rw [he, he, sub_eq_zero]
    have hsubset : D ⊆ LinearMap.ker L.toLinearMap := by
      intro v hv
      exact LinearMap.mem_ker.mpr ((hZ v).mpr ((hCore v hv).2.2.2.2 s t hst A hA))
    have hker : u ∈ (LinearMap.ker L.toLinearMap : Set RelDom) :=
      closure_minimal (Submodule.span_le.mpr hsubset) L.isClosed_ker (hDense u)
    exact (hZ u).mp (LinearMap.mem_ker.mp hker)

private theorem slotPair_symm (u v : RelDom) : slotPair 0 0 u v = slotPair 0 0 v u := by
  funext η
  unfold slotPair
  rw [real_inner_comm (dSlot 0 u η) (dSlot 0 v η)]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)

private theorem mixedBracket_of_compact (h : CompactCoreCompensators) : MixedBracket := by
  obtain ⟨m,hm,hE,hB⟩ := h
  have hd := Palm.compactFactorialDensity
  have extend (v : RelDom)
      (h : ∀ u ∈ Palm.compactFactorialVectors, ProductCompensator (m u) (m v) (slotPair 0 0 u v)) :
      ∀ u, ProductCompensator (m u) (m v) (slotPair 0 0 u v) :=
    productCompensator_on_dense_span hm (hm.1 v) hd (slotLeftCLM v) (fun u => slotPair 0 0 u v)
      (fun u => slotPair_measurable 0 0 u v) (fun u => slotPair_integrable 0 0 u v)
      (fun u => slotLeftCLM_ae u v) h
  have hleft (v : RelDom) (hv : v ∈ Palm.compactFactorialVectors) :=
    extend v (fun u hu => hE u v hu hv)
  have hcomm {u v : RelDom} (h : ProductCompensator (m u) (m v) (slotPair 0 0 u v)) :
      ProductCompensator (m v) (m u) (slotPair 0 0 v u) :=
    slotPair_symm u v ▸ productCompensator_comm h
  refine ⟨m,hm,fun u v => hcomm (extend u (fun j hj => hcomm (hleft j hj u)) v),?_⟩
  intro a u
  have hG (v : RelDom) : brownianLeftCLM a v =ᵐ[palmLaw] fun η => -inner ℝ a (commonDer v η) :=
    brownianLeftCLM_ae a v
  have hg (v : RelDom) : Measurable (fun η => -inner ℝ a (commonDer v η)) :=
    (measurable_const.inner (𝕜 := ℝ) (Lp.stronglyMeasurable (commonDer v)).measurable).neg
  exact productCompensator_comm (productCompensator_on_dense_span hm (bProj_squareMartingale a)
    hd (brownianLeftCLM a) (fun v η => -inner ℝ a (commonDer v η)) hg
    (fun v => (L1.integrable_coeFn (brownianLeftCLM a v)).congr (hG v)) hG
    (fun j hj => productCompensator_comm (hB a j hj)) u)

/-- The full mixed bracket and the compact factorial calculation are
equivalent for the same pinned martingale family. -/
theorem mixedBracket_iff_compactCore : MixedBracket ↔ CompactCoreCompensators :=
  ⟨fun ⟨m,hm,hE,hB⟩ => ⟨m,hm,fun u v _ _ => hE u v,fun a u _ => hB a u⟩,
    mixedBracket_of_compact⟩



def H1CoreRemaining : Prop := CompactCoreCompensators ∧ P7

theorem h1Remaining_iff_core : H1Remaining ↔ H1CoreRemaining :=
  ⟨fun h => ⟨mixedBracket_iff_compactCore.mp h.1,h.2.2⟩,
    fun h => ⟨mixedBracket_iff_compactCore.mpr h.1,ginInf_bracketRealization,h.2⟩⟩

end FormGraph


private theorem indistinguishable_of_residual_paths {M N : RealProcess}
    (hM : SquareMartingale M) (hN : SquareMartingale N) {v z : JointPath → C(ℝ≥0, ℝ)}
    (hvz : ∀ᵐ w ∂root, ∀ t, v w t = z w t)
    (hRM : ZeroEnergyResidual v M) (hRN : ZeroEnergyResidual z N) :
    ∀ᵐ w ∂root, ∀ t, M t w = N t w := by
  let : MeasurableSpace JointPath := ambient root
  let Z : RealProcess := fun t w => M t w - N t w
  have hZ : SquareMartingale Z := RelativeDynkin.SquareMartingale.sub hM hN
  have hmFixed (T : ℝ≥0) : ∀ᵐ w ∂rootCompleted, Z T w = 0 := by
    let q := dyadicTime T
    let Q (n : ℕ) := quadraticSum Z (q n) (2^n)
    have hQI (n : ℕ) : Integrable (Q n) rootCompleted := quadraticSum_integrable hZ.2.1 _ _
    have hQm (n : ℕ) : Measurable (Q n) :=
      Finset.measurable_sum _ fun k _ =>
        ((meshIncrement_measurable hZ.1 (dyadicTime_mono T n) k).mono
          (history.le _) le_rfl).pow_const 2
    have hmesh :
        ∀ n, Monotone (q n) ∧ q n 0 = 0 ∧ q n (2^n) = T ∧
          ∀ k < 2^n, (q n (k+1):ℝ) - (q n k:ℝ) ≤ (T:ℝ)/((2^n:ℕ):ℝ) :=
      fun n => ⟨dyadicTime_mono T n,dyadicTime_zero T n,dyadicTime_end T n,
        fun k _ => (dyadicTime_step T n k).le⟩
    have hR1 := hRM.2.2 T q (fun n => 2^n) _ hmesh (dyadic_mesh_tendsto_zero T)
    have hR2 := hRN.2.2 T q (fun n => 2^n) _ hmesh (dyadic_mesh_tendsto_zero T)
    have hprob (ε : ℝ) (hε : 0 < ε) :
        Tendsto (fun n => rootCompleted {w | ε < Q n w}) atTop (𝓝 0) := by
      let F (n : ℕ) := meshSquare (fun t w => v w t - v w 0 - M t w) (q n) (2^n)
      let G (n : ℕ) := meshSquare (fun t w => z w t - z w 0 - N t w) (q n) (2^n)
      have hf := hR1 (ε/4) (by positivity)
      have hg := hR2 (ε/4) (by positivity)
      have hlim : Tendsto (fun n =>
          root {w | ε/4 < |F n w-0|} + root {w | ε/4 < |G n w-0|}) atTop (𝓝 0) := by
        simpa only [add_zero] using hf.add hg
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ => zero_le)
      refine Eventually.of_forall fun n => ?_
      change root {w | ε < Q n w} ≤ _
      refine (measure_mono_ae (t := {w | ε/4 < |F n w-0|} ∪ {w | ε/4 < |G n w-0|})
        (μ := root) ?_).trans (measure_union_le _ _)
      filter_upwards [hvz] with w heq hw
      by_contra h
      have hf : F n w ≤ ε/4 := (le_abs_self _).trans <| le_of_not_gt fun hh =>
        h (Or.inl (show ε/4 < |F n w-0| by rwa [sub_zero]))
      have hg : G n w ≤ ε/4 := (le_abs_self _).trans <| le_of_not_gt fun hh =>
        h (Or.inr (show ε/4 < |G n w-0| by rwa [sub_zero]))
      have hle : Q n w ≤ 2*F n w + 2*G n w := by
        unfold Q F G quadraticSum meshSquare
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro k _
        unfold meshIncrement Z
        let a := v w (q n (k+1)) - v w 0 - M (q n (k+1)) w - (v w (q n k) - v w 0 - M (q n k) w)
        let b := z w (q n (k+1)) - z w 0 - N (q n (k+1)) w - (z w (q n k) - z w 0 - N (q n k) w)
        have he : ((M (q n (k+1)) w - N (q n (k+1)) w) -
            (M (q n k) w - N (q n k) w)) = b-a := by simp only [a,b,heq]; ring
        change _ ≤ 2*a^2 + 2*b^2
        rw [he]
        nlinarith [sq_nonneg (a+b)]
      exact (not_lt_of_ge (hle.trans (by linarith))) hw
    have hconst (n : ℕ) :
        (∫ w, Q n w ∂rootCompleted) = ∫ w, (Z T w)^2 ∂rootCompleted := by
      unfold Q
      rw [quadraticSum_mean_sub hZ.1 hZ.2.1 (dyadicTime_mono T n),
        dyadicTime_end, dyadicTime_zero]
      have hz : (∫ w, (Z 0 w)^2 ∂rootCompleted) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from hZ.2.2] with w hw
        simp [hw.1]
      rw [hz,sub_zero]
    have hzero : (∫ w, (Z T w)^2 ∂rootCompleted) = 0 := by
      apply le_antisymm _ (integral_nonneg fun _ => sq_nonneg _)
      apply le_of_forall_pos_le_add
      intro ε hε
      let A (n : ℕ) := {w | ε/4 < Q n w}
      have hA (n) : MeasurableSet (A n) := measurableSet_lt measurable_const (hQm n)
      obtain ⟨B,hB,hbound⟩ := quadraticSum_small_event hZ T (show 0 < ε/4 by positivity)
      have hμ : Tendsto (fun n => B * rootCompleted.real (A n)) atTop (𝓝 0) := by
        have hj := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hprob (ε/4) (by positivity))
        simpa only [Function.comp_def, ENNReal.toReal_zero, measureReal_def, mul_zero] using
          hj.const_mul B
      obtain ⟨n,hn⟩ := (hμ.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
      rw [zero_add, ← hconst n, ← integral_add_compl (hA n) (hQI n)]
      have htail := hbound (dyadicTime_mono T n) (2^n) (dyadicTime_end T n) (A n) (hA n)
      have hsmall : (∫ w in (A n)ᶜ, Q n w ∂rootCompleted) ≤ ε/4 := by
        calc
          _ ≤ ∫ _ : JointPath in (A n)ᶜ, ε/4 ∂rootCompleted := by
            apply setIntegral_mono_on (hQI n).integrableOn (integrable_const _)
              (hA n).compl
            exact fun _ hw => le_of_not_gt hw
          _ ≤ ∫ _ : JointPath, ε/4 ∂rootCompleted :=
            setIntegral_le_integral (integrable_const _) (Eventually.of_forall fun _ => by positivity)
          _ = _ := by simp
      change B*rootCompleted.real (A n) < ε/4 at hn
      change (∫ w in A n, Q n w ∂rootCompleted) +
        (∫ w in (A n)ᶜ, Q n w ∂rootCompleted) ≤ ε
      linarith
    have h := (integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg (Z T w))
      (hZ.2.1 T).integrable_sq).mp hzero
    exact h.mono (fun _ hw => sq_eq_zero_iff.mp hw)
  obtain ⟨D,hCount,hDense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let : Countable D := hCount.to_subtype
  have hD : ∀ᵐ w ∂root, ∀ t : D, Z t w = 0 := by
    exact ae_all_iff.mpr fun t => hmFixed t
  filter_upwards [hD,hZ.2.2] with w hw hCont
  have he : EqOn (fun t => Z t w) (fun _ => 0) D := fun t ht => hw ⟨t,ht⟩
  exact fun t => sub_eq_zero.mp ((he.closure hCont.2 continuous_const) (hDense t))


/-- Continuous rooted versions of the same relative form element agree
at every time on a single full-measure event. -/
theorem qcPath_indistinguishable {u : RelDom} {f g : Conf → ℝ}
    {v z : JointPath → C(ℝ≥0, ℝ)} (hv : QCPath u f v) (hz : QCPath u g z) :
    ∀ᵐ w ∂root, ∀ t, v w t = z w t := by
  have he (t : ℝ≥0) : (fun w => v w t) =ᵐ[root] fun w => z w t :=
    (RelativeDynkin.qcPath_eval_eq hv t).trans (RelativeDynkin.qcPath_eval_eq hz t).symm
  obtain ⟨D,hCount,hDense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let : Countable D := hCount.to_subtype
  have hD : ∀ᵐ w ∂root, ∀ t : D, v w t = z w t := ae_all_iff.mpr fun t => he t
  filter_upwards [hD] with w hw
  have hs : EqOn (v w) (z w) D := fun t ht => hw ⟨t,ht⟩
  exact fun t => hs.closure (v w).continuous (z w).continuous (hDense t)

/-- The frozen zero-energy residual identifies the stopped-chart limit
with the form martingale once both use QC paths of the same form element. -/
theorem indistinguishable_of_qc_residuals {M N : RealProcess} {u : RelDom}
    (hM : SquareMartingale M) (hN : SquareMartingale N) {f g : Conf → ℝ}
    {v z : JointPath → C(ℝ≥0, ℝ)} (hv : QCPath u f v) (hz : QCPath u g z)
    (hRM : ZeroEnergyResidual v M) (hRN : ZeroEnergyResidual z N) :
    ∀ᵐ w ∂root, ∀ t, M t w = N t w :=
  indistinguishable_of_residual_paths hM hN (qcPath_indistinguishable hv hz) hRM hRN

/-- A product identity transfers between adapted continuous martingale
representatives of the same rooted processes. -/
theorem productCompensator_congr_process {M N M' N' : RealProcess} {g : Conf → ℝ}
    (hM' : SquareMartingale M') (hN' : SquareMartingale N')
    (hM : ∀ t, M t =ᵐ[root] M' t) (hN : ∀ t, N t =ᵐ[root] N' t)
    (h : ProductCompensator M N g) : ProductCompensator M' N' g := by
  let : MeasurableSpace JointPath := ambient root
  refine ⟨h.1,h.2.1,h.2.2.1,⟨?_,?_⟩⟩
  · intro t
    exact ⟨((hM'.1.1 t).1.mul (hN'.1.1 t).1).sub (timeDensity_history h.1 t),
      ((hM'.2.1 t).integrable_mul (hN'.2.1 t)).sub (timeDensity_integrable h.1 h.2.1 t)⟩
  · intro s t hst A hA
    have he (q : ℝ≥0) :
        (fun w => M' q w * N' q w - timeDensity g q w) =ᵐ[rootCompleted]
          fun w => M q w * N q w - timeDensity g q w := by
      filter_upwards [show M q =ᵐ[rootCompleted] M' q from hM q,
        show N q =ᵐ[rootCompleted] N' q from hN q] with w hm hn
      rw [← hm, ← hn]
    exact (integral_congr_ae (ae_restrict_of_ae (he t))).trans
      ((h.2.2.2.2 s t hst A hA).trans (integral_congr_ae (ae_restrict_of_ae (he s))).symm)


/-- The fixed-time classes and the all-time continuous versions of the
environment martingale family are determined by the frozen Dynkin contract. -/
theorem envMartsQC_indistinguishable {m c : RelDom → RealProcess}
    (hm : EnvMartsQC m) (hc : EnvMartsQC c) (u : RelDom) :
    ∀ᵐ w ∂root, ∀ t, m u t w = c u t w := by
  have hfixed (t : ℝ≥0) : m u t =ᵐ[root] c u t := by
    let L := martingaleValueCLM hm t - martingaleValueCLM hc t
    have hzero (j : RelDom) (hj : ∃ b : V, GeneratorPair relativeForm (relativeForm.incl j) b) :
        j ∈ LinearMap.ker L.toLinearMap := by
      obtain ⟨b,hb⟩ := hj
      obtain ⟨f,v,hv,hM⟩ := hm.2.1 j b hb
      obtain ⟨g,z,hz,hC⟩ := hc.2.1 j b hb
      have he : m j t =ᵐ[rootCompleted] c j t := by
        filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from hM,
          show ∀ᵐ w ∂rootCompleted, _ from hC,
          show ∀ᵐ w ∂rootCompleted, _ from qcPath_indistinguishable hv hz] with w hw h'w hEq
        rw [hw t,h'w t,hEq t,hEq 0]
      have hSame : martingaleValueCLM hm t j = martingaleValueCLM hc t j :=
        Lp.ext ((martingaleValueCLM_ae hm t j).trans (he.trans (martingaleValueCLM_ae hc t j).symm))
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr hSame)
    have hKer : u ∈ LinearMap.ker L.toLinearMap :=
      closure_minimal (fun j hj => hzero j hj) L.isClosed_ker (RelativeDynkin.generator_form_dense u)
    have hSame : martingaleValueCLM hm t u = martingaleValueCLM hc t u :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp hKer)
    exact (martingaleValueCLM_ae hm t u).symm.trans (hSame ▸ martingaleValueCLM_ae hc t u)
  obtain ⟨D,hCount,hDense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let : Countable D := hCount.to_subtype
  have hD : ∀ᵐ w ∂root, ∀ t : D, m u t w = c u t w := ae_all_iff.mpr fun t => hfixed t
  filter_upwards [hD,(hm.1 u).2.2,(hc.1 u).2.2] with w hw hM hC
  have he : EqOn (fun t => m u t w) (fun t => c u t w) D := fun t ht => hw ⟨t,ht⟩
  exact fun t => he.closure hM.2 hC.2 (hDense t)

/-- Local calculation still owed: product compensators for chart martingales
on compact factorial vectors, with the original QC and zero-energy contracts. -/
def CompactChartCompensators : Prop :=
  ∃ c : RelDom → RealProcess,
    (∀ u ∈ Palm.compactFactorialVectors, SquareMartingale (c u) ∧
      ∃ (f : Conf → ℝ) (v : JointPath → C(ℝ≥0, ℝ)), QCPath u f v ∧ ZeroEnergyResidual v (c u)) ∧
    (∀ u v : RelDom, u ∈ Palm.compactFactorialVectors → v ∈ Palm.compactFactorialVectors →
      ProductCompensator (c u) (c v) (slotPair 0 0 u v)) ∧
    ∀ (a : ℂ) (u : RelDom), u ∈ Palm.compactFactorialVectors →
      ProductCompensator (bProj a) (c u) (fun η => -inner ℝ a (commonDer u η))

/-- Identifies the exact compact-core calculation needed from a chart proof. -/
theorem compactCore_iff_chartCompensators : CompactCoreCompensators ↔ CompactChartCompensators := by
  obtain ⟨m,hm,hRes⟩ := RelativeDynkin.ginInf_envMartsQCWithResidual
  constructor
  · rintro ⟨c,hc,hE,hB⟩
    have he (u : RelDom) (t : ℝ≥0) : c u t =ᵐ[root] m u t :=
      (envMartsQC_indistinguishable hc hm u).mono fun _ hw => hw t
    exact ⟨m,fun u _ => ⟨hm.1 u,hRes u⟩,
      fun u v hu hv => productCompensator_congr_process (hm.1 u) (hm.1 v) (he u) (he v) (hE u v hu hv),
      fun a u hu => productCompensator_congr_process (bProj_squareMartingale a) (hm.1 u)
        (fun _ => EventuallyEq.rfl) (he u) (hB a u hu)⟩
  · rintro ⟨c,hChart,hE,hB⟩
    have he (u : RelDom) (hu : u ∈ Palm.compactFactorialVectors) (t : ℝ≥0) : c u t =ᵐ[root] m u t := by
      obtain ⟨hC,f,v,hv,hCR⟩ := hChart u hu
      obtain ⟨g,z,hz,hMR⟩ := hRes u
      exact (indistinguishable_of_qc_residuals hC (hm.1 u) hv hz hCR hMR).mono fun _ hw => hw t
    exact ⟨m,hm,
      fun u v hu hv => productCompensator_congr_process (hm.1 u) (hm.1 v)
        (he u hu) (he v hv) (hE u v hu hv),
      fun a u hu => productCompensator_congr_process (bProj_squareMartingale a) (hm.1 u)
        (fun _ => EventuallyEq.rfl) (he u hu) (hB a u hu)⟩


/-- On a compact time interval of a lawful lifted path, every visitor to
a fixed compact spatial window belongs to one finite initial label prefix. -/
theorem finite_label_prefix_on_compact_window (w : Ginibre.Dyn.PathLift.W)
    (T : ℝ≥0) {K : Set ℂ} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ t ∈ Icc (0:ℝ≥0) T, ∀ i : ℕ, Ginibre.Dyn.PathLift.lpath w t i ∈ K → i < N := by
  classical
  obtain ⟨f,hf,_,hcomp,hnonneg⟩ :=
    exists_continuous_one_zero_of_isCompact hK (isClosed_empty (X := ℂ)) (disjoint_empty K)
  let φ : CompactlySupportedContinuousMap ℂ ℝ := ⟨f,hcomp⟩
  let F (n : ℕ) (t : ℝ≥0) := ∑ i ∈ Finset.range n, φ (Ginibre.Dyn.PathLift.lpath w t i)
  let U (t : ℝ≥0) := (w.val t).stat φ
  have hU : Continuous U := (Ginibre.ConfSpace.continuous_stat φ).comp w.val.continuous
  have hF (n : ℕ) : Continuous (F n) := by
    apply continuous_finsetSum
    intro i _
    exact φ.continuous.comp ((continuous_apply i).comp (Ginibre.Dyn.PathLift.lpath w).continuous)
  have hφ (z : ℂ) : 0 ≤ φ z := (hnonneg z).1
  have hmono (t : ℝ≥0) : Monotone (fun n => F n t) := by
    intro m n hm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun i _ _ => hφ _)
  have hsum (t : ℝ≥0) : HasSum (fun i => φ (Ginibre.Dyn.PathLift.lpath w t i)) (U t) := by
    have hI := (w.val t).integrable φ
    rw [← Ginibre.Dyn.PathLift.lpath_unlabel w t] at hI
    have h := hasSum_integral_measure hI
    simpa only [U, Ginibre.ConfSpace.Conf.stat, Ginibre.Dyn.PathLift.lpath_unlabel,
      integral_dirac] using h
  have hu := Monotone.tendstoUniformlyOn_of_forall_tendsto (s := Icc (0:ℝ≥0) T)
    isCompact_Icc (fun n => (hF n).continuousOn) (fun t _ => hmono t) hU.continuousOn
    (fun t _ => (hsum t).tendsto_sum_nat)
  obtain ⟨N,hN⟩ := ((Metric.tendstoUniformlyOn_iff.mp hu) 1 zero_lt_one).exists
  refine ⟨N, fun t ht i hi => ?_⟩
  by_contra h
  have hN' := hN t ht
  have hOne : φ (Ginibre.Dyn.PathLift.lpath w t i) = 1 := hf hi
  have hNle : N ≤ i := le_of_not_gt h
  have hle : F (i+1) t ≤ U t :=
    (ge_of_tendsto (hsum t).tendsto_sum_nat) (Eventually.mono (eventually_ge_atTop (i+1))
      fun n hn => hmono t hn)
  have hstep : F (i+1) t = F i t + 1 := by unfold F; rw [Finset.sum_range_succ, hOne]
  have hb := hmono t hNle
  rw [Real.dist_eq] at hN'
  exact (not_lt_of_ge (by
    have h' : 1 ≤ U t - F N t := by linarith
    exact h'.trans (le_abs_self _))) hN'


/-- In a fixed window relative to the chosen tag, every visitor over a
bounded horizon belongs to one finite prefix of the same initial labels. -/
theorem finite_label_prefix_on_relative_window (w : Ginibre.Dyn.PathLift.W) (a : ℕ)
    (T : ℝ≥0) {K : Set ℂ} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ t ∈ Icc (0:ℝ≥0) T, ∀ i : ℕ,
      Ginibre.Dyn.PathLift.lpath w t i-Ginibre.Dyn.PathLift.lpath w t a ∈ K → i < N := by
  let z (t : ℝ≥0) := Ginibre.Dyn.PathLift.lpath w t a
  have hz : Continuous z := (continuous_apply a).comp (Ginibre.Dyn.PathLift.lpath w).continuous
  let K' : Set ℂ := (fun p : ℂ × ℂ => p.1+p.2) '' (K ×ˢ (z '' Icc (0:ℝ≥0) T))
  have hk : IsCompact K' := (hK.prod (isCompact_Icc.image hz)).image
    (continuous_fst.add continuous_snd)
  obtain ⟨N,hN⟩ := finite_label_prefix_on_compact_window w T hk
  refine ⟨N, fun t ht i hi => hN t ht i ?_⟩
  exact ⟨(Ginibre.Dyn.PathLift.lpath w t i-z t,z t),⟨hi,⟨t,ht,rfl⟩⟩,sub_add_cancel _ _⟩

end Ginibre.Fluct.RootedMixedBracket
