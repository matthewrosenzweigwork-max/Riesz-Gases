import Ginibre.Fluct.T3Windows

/-! Gaussian limits for deterministically cut martingales at two physical scales. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal Topology RealInnerProductSpace
open Ginibre.Dyn.JointCovariance (JointPath)
open Ginibre.Dirichlet.FiltrationTransportGeneric (ambient)
open Ginibre.ConfSpace (Conf)
open GinibrePalm (palmLaw)

namespace Ginibre.Fluct.T3

open private Ginibre.Fluct.T3.projectedRate Ginibre.Fluct.T3.projected_compensator
  Ginibre.Fluct.T3.projected_nonneg Ginibre.Fluct.T3.projected_mean
  Ginibre.Fluct.T3.clt_continuous_versions Ginibre.Fluct.T3.density_clock_mono_ae
  Ginibre.Fluct.T3.inv_halfPow_sq Ginibre.Fluct.T3.real_tendstoInMeasure_zero_of_L1
  from Ginibre.Fluct.T3ClockCLT

open private Ginibre.Fluct.T3.raw_density_integrable
  Ginibre.Fluct.T3.scaledClockError_integral_shift from Ginibre.Fluct.T3ContinuousArray

open private Ginibre.Fluct.T3.density_window_L1 from Ginibre.Fluct.T3Windows

/-- A stationary bracket average over a moving deterministic interval.
Its length divided by the scale may approach a fixed duration without
being exactly a fixed multiple of the scale. -/
theorem window_bracket_L1 {ι : Type*} {l : Filter ι}
    {f : Conf → ℝ} (hf : Measurable f) (hfi : Integrable f palmLaw)
    (a b L : ι → ℝ≥0) (hab : ∀ n, a n ≤ b n) (hL : Tendsto L l atTop)
    (r : ℝ≥0) (hr : Tendsto (fun n => (b n-a n)/L n) l (𝓝 r)) :
    Tendsto (fun n => ∫ w, |(L n:ℝ)⁻¹ *
      (timeDensity f (b n) w - timeDensity f (a n) w) - (r:ℝ)*(∫ η, f η ∂palmLaw)| ∂root)
      l (𝓝 0) := by
  let D := ∫ η, |f η| ∂palmLaw
  let c := ∫ η, f η ∂palmLaw
  let b' (n : ι) := a n+L n*r
  have hdiff (s t : ℝ≥0) :
      (∫ w, |timeDensity f s w - timeDensity f t w| ∂root) ≤ |(s:ℝ)-(t:ℝ)| * D := by
    rcases le_total t s with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h)), ← NNReal.coe_sub h]
      exact Ginibre.Fluct.T3.density_window_L1 hf hfi h
    · simp_rw [abs_sub_comm (timeDensity f s _) (timeDensity f t _)]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h)), ← NNReal.coe_sub h]
      exact Ginibre.Fluct.T3.density_window_L1 hf hfi h
  have hFixed : Tendsto (fun n => ∫ w, |scaledClockError f (a n) (L n) r w| ∂root) l (𝓝 0) := by
    refine ((tendsto_scaledClockError_L1 hf hfi (fun _ => 0) r).comp hL).congr fun n => ?_
    exact (Ginibre.Fluct.T3.scaledClockError_integral_shift hf hfi 0 (L n) r).trans
      (Ginibre.Fluct.T3.scaledClockError_integral_shift hf hfi (a n) (L n) r).symm
  have hcast : Tendsto (fun n => (((b n-a n)/L n : ℝ≥0):ℝ)) l (𝓝 (r:ℝ)) :=
    NNReal.tendsto_coe.mpr hr
  have hRight := hFixed.add (((hcast.sub_const (r:ℝ)).abs).mul_const D)
  simp only [sub_self, abs_zero, zero_mul, add_zero] at hRight
  refine tendsto_const_nhds.squeeze' hRight (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ≥0))] with n hLn
  let s := (L n:ℝ)⁻¹
  have hs : 0 ≤ s := inv_nonneg.mpr (L n).2
  let m : ℝ := (r:ℝ)*c
  let X (w : JointPath) := s*(timeDensity f (b n) w-timeDensity f (a n) w) - m
  let Y (w : JointPath) := s*(timeDensity f (b' n) w-timeDensity f (a n) w) - m
  let Z (w : JointPath) := timeDensity f (b n) w-timeDensity f (b' n) w
  have hi (t : ℝ≥0) : Integrable (timeDensity f t) root := Ginibre.Fluct.T3.raw_density_integrable hf hfi t
  have hX : Integrable X root := (((hi _).sub (hi _)).const_mul _).sub (integrable_const _)
  have hY : Integrable Y root := (((hi _).sub (hi _)).const_mul _).sub (integrable_const _)
  have hZ : Integrable Z root := (hi _).sub (hi _)
  have htri : (∫ w, |X w| ∂root) ≤ (∫ w, |Y w| ∂root) + s*(∫ w, |Z w| ∂root) := by
    rw [← integral_const_mul s, ← integral_add hY.abs (hZ.abs.const_mul s)]
    apply integral_mono hX.abs (hY.abs.add (hZ.abs.const_mul s))
    intro w
    have he : X w = Y w+s*Z w := by unfold X Y Z; ring
    change |X w| ≤ |Y w|+s*|Z w|
    rw [he]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_of_nonneg hs])
  refine htri.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (hdiff (b n) (b' n)) hs).trans_eq ?_
  have he : (b n:ℝ) - (b' n:ℝ) = (L n:ℝ)*((((b n-a n)/L n : ℝ≥0):ℝ) - (r:ℝ)) := by
    simp only [b',NNReal.coe_add,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_sub (hab n)]
    field_simp [(NNReal.coe_pos.mpr hLn).ne']
    ring
  have hcancel : s*(L n:ℝ) = 1 := inv_mul_cancel₀ (NNReal.coe_pos.mpr hLn).ne'
  have hNonneg : 0 ≤ (L n:ℝ) := (L n).2
  rw [he,abs_mul,abs_of_nonneg hNonneg]
  calc
    _ = (s*(L n:ℝ)) * (|(((b n-a n)/L n : ℝ≥0):ℝ) - (r:ℝ)| * D) := by ring
    _ = _ := by rw [hcancel,one_mul]

/-- Terminal normal limit for disjoint deterministic pieces of the original
two clock martingales. Each piece has its own diverging physical scale and
its own limiting scaled duration. The coefficients can be arbitrary reals. -/
theorem window_disjoint_terminal_CLT {I : Type} [Fintype I] {e : ℂ} {c : ClockData}
    (hc : FormClock e c) (hb : ContinuousBrackets e c)
    (a b scale : ℕ → I → ℝ≥0) (p q : I → ℝ) (r : I → ℝ≥0)
    (hab : ∀ n i, a n i ≤ b n i)
    (hsep : ∀ n i j, i ≠ j → b n i ≤ a n j ∨ b n j ≤ a n i)
    (hscale : ∀ i, Tendsto (fun n => scale n i) atTop atTop)
    (hr : ∀ i, Tendsto (fun n => (b n i-a n i)/scale n i) atTop (𝓝 (r i))) :
    let m : @ProbabilityMeasure JointPath (ambient root) := ⟨rootCompleted,
      ⟨show root univ = 1 from measure_univ⟩⟩
    let v := ∑ i, (r i:ℝ) * ((p i)^2*d + (q i)^2*(8*K c))
    Tendsto (fun n => @ProbabilityMeasure.map JointPath ℝ (ambient root) _ m (fun w => ∑ i, (halfPow (scale n i))⁻¹ *
      (p i*(M c (b n i) w - M c (a n i) w) + q i*(N c (b n i) w - N c (a n i) w))))
      atTop (𝓝 (⟨gaussianReal 0 v.toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  classical
  let : MeasurableSpace JointPath := ambient root
  let : IsProbabilityMeasure rootCompleted := ⟨show root univ = 1 from measure_univ⟩
  let f (i : I) := Ginibre.Fluct.T3.projectedRate e c (p i) (q i)
  let W (i : I) (t : ℝ≥0) (w : JointPath) := p i*M c t w+q i*N c t w
  let v := ∑ i, (r i:ℝ) * ((p i)^2*d + (q i)^2*(8*K c))
  have hP (i : I) := Ginibre.Fluct.T3.projected_compensator hc hb (p i) (q i)
  have hf (i : I) : Measurable (f i) := (hP i).2.1
  have hfi (i : I) : Integrable (f i) palmLaw := (hP i).2.2.1
  have hm (i : I) : (∫ η, f i η ∂palmLaw) = (p i)^2*d + (q i)^2*(8*K c) :=
    Ginibre.Fluct.T3.projected_mean hc hb _ _
  have hv : 0 ≤ v := Finset.sum_nonneg fun i _ => mul_nonneg (r i).2 (by
    rw [← hm]; exact integral_nonneg_of_ae (Ginibre.Fluct.T3.projected_nonneg (p i) (q i)))
  choose Z C h using fun i : I => Ginibre.Fluct.T3.clt_continuous_versions (hP i).1 (hP i).2
    (Ginibre.Fluct.T3.density_clock_mono_ae (hf i) (hfi i)
      (Ginibre.Fluct.T3.projected_nonneg (p i) (q i)))
  have hEq : ∀ᵐ w ∂root, ∀ i t, Z i t w = W i t w ∧ C i t w = timeDensity (f i) t w :=
    ae_all_iff.mpr (fun i => (h i).2.2.1)
  let Xn (n : ℕ) (i : I) : RealProcess := fun t w => (halfPow (scale n i))⁻¹ * Z i t w
  let Cn (n : ℕ) (i : I) : RealProcess := fun t w => (scale n i:ℝ)⁻¹ * C i t w
  let S (n : ℕ) : RealProcess := fun t w => ∑ i, deterministicStep (Xn n i) (a n i) (b n i) t w
  let F (n : ℕ) : RealProcess := fun t w => ∑ i, deterministicStep (Cn n i) (a n i) (b n i) t w
  let H (n : ℕ) := (Finset.univ : Finset I).sup (b n)
  have hH n i : b n i ≤ H n := Finset.le_sup (f := b n) (Finset.mem_univ i)
  have hZ2 n i t : MemLp (Xn n i t) 2 rootCompleted := ((h i).2.2.2.2.1 t).const_mul _
  have hSum n :
      Martingale (S n) RelativeDynkin.history rootCompleted ∧
      Martingale (fun t w => (S n t w)^2-F n t w) RelativeDynkin.history rootCompleted := by
    apply finite_disjoint_step_compensator (a n) (b n) (hab n) (hsep n)
    · intro i
      exact ((h i).2.2.2.1).smul ((halfPow (scale n i))⁻¹)
    · exact hZ2 n
    · intro i
      have he : (fun t w => (Xn n i t w)^2 - Cn n i t w) =
          ((scale n i:ℝ)⁻¹) • (fun t w => (Z i t w)^2 - C i t w) := by
        funext t w
        simp only [Xn,Cn,mul_pow,Ginibre.Fluct.T3.inv_halfPow_sq,Pi.smul_apply,smul_eq_mul,mul_sub]
      exact he.symm ▸ ((h i).2.2.2.2.2.2).smul ((scale n i:ℝ)⁻¹)
  have hS2 n t : MemLp (S n t) 2 rootCompleted := by
    apply memLp_finsetSum
    intro i _
    exact (hZ2 n i _).sub (hZ2 n i _)
  have hSc n w : Continuous (fun t => S n t w) := by
    apply continuous_finsetSum
    intro i _
    exact deterministicStep_continuous (Z := Xn n i) (fun w => continuous_const.mul ((h i).1 w)) _ _ w
  have hFc n w : Continuous (fun t => F n t w) := by
    apply continuous_finsetSum
    intro i _
    exact deterministicStep_continuous (Z := Cn n i)
      (fun w => continuous_const.mul ((h i).2.1 w).1) _ _ w
  have hFm n w : Monotone (fun t => F n t w) := by
    intro s t hst
    apply Finset.sum_le_sum
    intro i _
    exact deterministicStep_monotone (Z := Cn n i) (w := w) (fun r s hrs =>
      mul_le_mul_of_nonneg_left (((h i).2.1 w).2 hrs) (inv_nonneg.mpr (scale n i).2)) (hab n i) hst
  have hFA n t : Measurable[pairPast t] (F n t) := by
    apply Finset.measurable_sum
    intro i _
    have hC := (h i).2.2.2.2.2.1
    exact (((hC (min t (b n i))).1.mono (RelativeDynkin.history.mono (min_le_left _ _)) le_rfl).const_mul _).sub
      (((hC (min t (a n i))).1.mono (RelativeDynkin.history.mono (min_le_left _ _)) le_rfl).const_mul _)
  have hFi n t : Integrable (F n t) rootCompleted := by
    apply integrable_finsetSum
    intro i _
    have hC := (h i).2.2.2.2.2.1
    exact ((hC _).2.const_mul _).sub ((hC _).2.const_mul _)
  let D (n : ℕ) (i : I) (w : JointPath) := (scale n i:ℝ)⁻¹ *
    (timeDensity (f i) (b n i) w-timeDensity (f i) (a n i) w) - (r i:ℝ)*∫ η, f i η ∂palmLaw
  have hD n i : Integrable (D n i) root :=
    (((Ginibre.Fluct.T3.raw_density_integrable (hf i) (hfi i) _).sub
      (Ginibre.Fluct.T3.raw_density_integrable (hf i) (hfi i) _)).const_mul _).sub (integrable_const _)
  have hDlim : Tendsto (fun n => ∫ w, |∑ i, D n i w| ∂root) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset I) (fun i _ =>
      window_bracket_L1 (hf i) (hfi i) (fun n => a n i) (fun n => b n i) (fun n => scale n i)
        (fun n => hab n i) (hscale i) (r i) (hr i))
    simp only [Finset.sum_const_zero] at h
    refine tendsto_const_nhds.squeeze h (fun _ => integral_nonneg fun _ => abs_nonneg _) fun n => ?_
    change (∫ w, |∑ i, D n i w| ∂root) ≤ ∑ i, ∫ w, |D n i w| ∂root
    rw [← integral_finsetSum _ (fun i _ => (hD n i).abs)]
    exact integral_mono (integrable_finsetSum _ (fun i _ => hD n i)).abs
      (integrable_finsetSum _ (fun i _ => (hD n i).abs)) (fun w => Finset.abs_sum_le_sum_abs _ _)
  have hIn : TendstoInMeasure root (fun n w => ∑ i, D n i w) atTop 0 := by
    let : MeasurableSpace JointPath := ContinuousMap.measurableSpace
    exact Ginibre.Fluct.T3.real_tendstoInMeasure_zero_of_L1
      (fun n => integrable_finsetSum _ (fun i _ => hD n i)) hDlim
  have hBr : InProb rootCompleted atTop (fun n w => F n (H n) w - F n 0 w) v := by
    intro ε hε
    rw [tendstoInMeasure_iff_norm] at hIn
    have ht := hIn ε hε
    simp only [Pi.zero_apply,sub_zero,Real.norm_eq_abs] at ht
    refine tendsto_const_nhds.squeeze ht (fun _ => bot_le) fun n => ?_
    change root {w | ε < |F n (H n) w - F n 0 w - v|} ≤ root {w | ε ≤ |∑ i, D n i w|}
    apply measure_mono_ae
    filter_upwards [hEq] with w hw hbad
    have he : F n (H n) w - F n 0 w - v = ∑ i, D n i w := by
      simp only [F,deterministicStep,Pi.sub_apply,min_eq_right (hH n _),
        min_eq_right ((hab n _).trans (hH n _)),zero_min,sub_self,Finset.sum_const_zero,
        sub_zero,v,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [D,Cn,(hw i _).2,hm]
      ring
    exact le_of_lt (he ▸ hbad)
  have ht := continuous_terminal_clt rootCompleted (fun _ => RelativeDynkin.history) S F H hv
    (fun n => (hSum n).1) hS2 hSc (fun n => (hSum n).2) hFA hFi (fun n => .of_forall (hFm n)) hFc hBr
  apply ht.congr
  intro n
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.map_congr
  filter_upwards [show ∀ᵐ w ∂rootCompleted, _ from hEq] with w hw
  simp only [S,deterministicStep,Pi.sub_apply,min_eq_right (hH n _),
    min_eq_right ((hab n _).trans (hH n _)),zero_min,sub_self,Finset.sum_const_zero,sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Xn,(hw i _).1,W]
  ring


open private Ginibre.Fluct.T3.eventually_start_inside Ginibre.Fluct.T3.localTime_window_cast
  Ginibre.Fluct.T3.sqrtNNReal_atTop from Ginibre.Fluct.T3Windows

private theorem halfPow_atTop : Tendsto halfPow atTop atTop := by
  exact Real.tendsto_sqrt_atTop.comp
    (NNReal.tendsto_coe_atTop.mpr (show Tendsto id (atTop : Filter ℝ≥0) atTop from tendsto_id))

/-- At a positive centre the clipping in the physical offset eventually
disappears. At centre zero the offset is restricted to the nonnegative half-line. -/
theorem eventually_unclipped_window (u : ℝ≥0) (x : ℝ) (hx : u = 0 → 0 ≤ x) :
    ∀ᶠ T : ℝ≥0 in atTop, (localTime T u x:ℝ) = ((T*u:ℝ≥0):ℝ) + halfPow T*x := by
  by_cases hu : u = 0
  · exact .of_forall fun T => Real.coe_toNNReal _ (add_nonneg (NNReal.coe_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (hx hu)))
  · have hR : (|x|.toNNReal:ℝ) = |x| := Real.coe_toNNReal _ (abs_nonneg _)
    filter_upwards [Ginibre.Fluct.T3.eventually_start_inside u (pos_iff_ne_zero.mpr hu) (|x|.toNNReal)]
      with T hT
    exact Ginibre.Fluct.T3.localTime_window_cast hT (by rw [hR]; exact neg_abs_le x)

/-- Over finitely many window endpoints, lexicographic order of centre and
offset becomes the order of the actual physical times. -/
theorem eventually_ordered_window_grid {k : ℕ} (u : Fin (k+1) → ℝ≥0)
    (x : Fin (k+1) → ℝ) (hu : Monotone u)
    (hx : ∀ i j, i ≤ j → u i = u j → x i ≤ x j) (h0 : ∀ i, u i = 0 → 0 ≤ x i) :
    ∀ᶠ T : ℝ≥0 in atTop, Monotone (fun i => localTime T (u i) (x i)) := by
  have hMono (i j : Fin (k+1)) : ∀ᶠ T : ℝ≥0 in atTop, i ≤ j →
      localTime T (u i) (x i) ≤ localTime T (u j) (x j) := by
    by_cases hij : i ≤ j
    · rcases (hu hij).eq_or_lt with he | hl
      · filter_upwards [eventually_unclipped_window (u i) (x i) (h0 i),
          eventually_unclipped_window (u j) (x j) (h0 j)] with T h₁ h₂ _
        apply NNReal.coe_le_coe.mp
        rw [h₁,h₂,he]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hx i j hij he) (Real.sqrt_nonneg _)) _
      · let δ := (u j:ℝ)-(u i:ℝ)
        have hδ : 0 < δ := sub_pos.mpr (NNReal.coe_lt_coe.mpr hl)
        filter_upwards [eventually_unclipped_window (u i) (x i) (h0 i),
          eventually_unclipped_window (u j) (x j) (h0 j),
          halfPow_atTop.eventually (eventually_ge_atTop ((x i-x j)/δ))] with T h₁ h₂ hT _
        apply NNReal.coe_le_coe.mp
        rw [h₁,h₂,NNReal.coe_mul,NNReal.coe_mul]
        have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hδ).mp hT) (Real.sqrt_nonneg (T:ℝ))
        have hs : halfPow T * halfPow T = (T:ℝ) := Real.mul_self_sqrt T.2
        change halfPow T * (x i-x j) ≤ halfPow T * (halfPow T*((u j:ℝ)-(u i:ℝ))) at hh
        nlinarith only [hh, congrArg (· * ((u j:ℝ)-(u i:ℝ))) hs]
    · exact .of_forall fun _ h => (hij h).elim
  exact Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hMono i))

/-- The scale of a grid cell is the duration scale when its centres differ,
and the square-root scale when it lies inside one moving window. -/
def windowCellScale {k : ℕ} (u : Fin (k+1) → ℝ≥0) (T : ℝ≥0) (i : Fin k) : ℝ≥0 :=
  if u i.castSucc = u i.succ then NNReal.sqrt T else T

/-- Limiting duration measured on the scale of a grid cell. -/
def windowCellDuration {k : ℕ} (u : Fin (k+1) → ℝ≥0) (x : Fin (k+1) → ℝ) (i : Fin k) : ℝ≥0 :=
  if u i.castSucc = u i.succ then (x i.succ-x i.castSucc).toNNReal else u i.succ-u i.castSucc

private theorem windowCellScale_atTop {k : ℕ} (u : Fin (k+1) → ℝ≥0) (i : Fin k) :
    Tendsto (fun T => windowCellScale u T i) atTop atTop := by
  by_cases h : u i.castSucc = u i.succ
  · simpa only [windowCellScale,ite_eq_left h] using Ginibre.Fluct.T3.sqrtNNReal_atTop
  · simpa only [windowCellScale,ite_eq_right h] using
      (show Tendsto (fun T : ℝ≥0 => T) atTop atTop from tendsto_id)

theorem windowCellDuration_limit {k : ℕ} (u : Fin (k+1) → ℝ≥0) (x : Fin (k+1) → ℝ)
    (hu : Monotone u) (hx : ∀ i j, i ≤ j → u i = u j → x i ≤ x j)
    (h0 : ∀ i, u i = 0 → 0 ≤ x i) (i : Fin k) :
    Tendsto (fun T : ℝ≥0 =>
      (localTime T (u i.succ) (x i.succ)-localTime T (u i.castSucc) (x i.castSucc)) /
        windowCellScale u T i) atTop (𝓝 (windowCellDuration u x i)) := by
  have hOrd := eventually_ordered_window_grid u x hu hx h0
  have hL := eventually_unclipped_window (u i.castSucc) (x i.castSucc) (h0 i.castSucc)
  have hR := eventually_unclipped_window (u i.succ) (x i.succ) (h0 i.succ)
  have hi : i.castSucc ≤ i.succ := Fin.castSucc_le_succ i
  have hTpos := eventually_gt_atTop (0 : ℝ≥0)
  by_cases he : u i.castSucc = u i.succ
  · apply tendsto_const_nhds.congr'
    filter_upwards [hOrd,hL,hR,hTpos] with T hOrd hL hR hT
    apply NNReal.coe_injective
    rw [windowCellScale,ite_eq_left he,windowCellDuration,ite_eq_left he,
      NNReal.coe_div,NNReal.coe_sub (hOrd hi),hR,hL,he,Real.coe_sqrt,
      Real.coe_toNNReal _ (sub_nonneg.mpr (hx _ _ hi he))]
    have hn : halfPow T ≠ 0 := (Real.sqrt_pos_of_pos (NNReal.coe_pos.mpr hT)).ne'
    change _ = (↑(T*u i.succ)+halfPow T*x i.succ-(↑(T*u i.succ)+halfPow T*x i.castSucc))/halfPow T
    field_simp [hn]
    ring
  · let Δ := (x i.succ-x i.castSucc)
    let d₀ : ℝ := (u i.succ:ℝ)-(u i.castSucc:ℝ)
    have ht : Tendsto (fun T : ℝ≥0 => d₀ + (halfPow T)⁻¹*Δ) atTop (𝓝 d₀) := by
      simpa only [Function.comp_def,zero_mul,add_zero] using
        (tendsto_const_nhds (x := d₀)).add ((tendsto_inv_atTop_zero.comp halfPow_atTop).mul_const Δ)
    apply NNReal.tendsto_coe.mp
    have hlim : (windowCellDuration u x i:ℝ) = d₀ := by
      simp only [windowCellDuration,ite_eq_right he, NNReal.coe_sub (hu hi),d₀]
    rw [hlim]
    refine ht.congr' ?_
    filter_upwards [hOrd,hL,hR,hTpos] with T hOrd hL hR hT
    simp only [NNReal.coe_div,NNReal.coe_sub (hOrd hi),hL,hR,windowCellScale,ite_eq_right he,
      NNReal.coe_mul]
    have hs : halfPow T * halfPow T = (T:ℝ) := Real.mul_self_sqrt T.2
    have hn : halfPow T ≠ 0 := (Real.sqrt_pos_of_pos (NNReal.coe_pos.mpr hT)).ne'
    dsimp only [d₀,Δ]
    rw [← hs]
    field_simp [hn]
    ring


set_option maxHeartbeats 1200000 in
/-- Scalar normal limit for the weighted increments on the grid formed by
the two physical scales. Equal centres use the square-root duration scale. -/
theorem window_grid_terminal_CLT {k : ℕ} {e : ℂ} {c : ClockData}
    (hc : FormClock e c) (hb : ContinuousBrackets e c)
    (u : Fin (k+1) → ℝ≥0) (x : Fin (k+1) → ℝ)
    (hu : Monotone u) (hx : ∀ i j, i ≤ j → u i = u j → x i ≤ x j)
    (h0 : ∀ i, u i = 0 → 0 ≤ x i) (p q : Fin k → ℝ)
    {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop) :
    let m : @ProbabilityMeasure JointPath (ambient root) := ⟨rootCompleted,
      ⟨show root univ = 1 from measure_univ⟩⟩
    let v := ∑ i, (windowCellDuration u x i:ℝ) * ((p i)^2*d + (q i)^2*(8*K c))
    Tendsto (fun n => @ProbabilityMeasure.map JointPath ℝ (ambient root) _ m (fun w =>
      ∑ i, (halfPow (windowCellScale u (T n) i))⁻¹ *
        (p i*(M c (localTime (T n) (u i.succ) (x i.succ)) w -
          M c (localTime (T n) (u i.castSucc) (x i.castSucc)) w) +
         q i*(N c (localTime (T n) (u i.succ) (x i.succ)) w -
          N c (localTime (T n) (u i.castSucc) (x i.castSucc)) w))))
      atTop (𝓝 (⟨gaussianReal 0 v.toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  classical
  let A (n : ℕ) (i : Fin (k+1)) := localTime (T n) (u i) (x i)
  let a (n : ℕ) (i : Fin (k+1)) := if Monotone (A n) then A n i else 0
  have hA : ∀ᶠ n in atTop, Monotone (A n) :=
    hT.eventually (eventually_ordered_window_grid u x hu hx h0)
  have ha (n) : Monotone (a n) := by
    by_cases h : Monotone (A n)
    · simpa only [a,ite_eq_left h] using h
    · simpa only [a,ite_eq_right h] using
        (monotone_const : Monotone (fun _ : Fin (k+1) => (0:ℝ≥0)))
  let L (n : ℕ) := windowCellScale u (T n)
  have hDur (i : Fin k) : Tendsto (fun n => (a n i.succ-a n i.castSucc)/L n i)
      atTop (𝓝 (windowCellDuration u x i)) := by
    apply ((windowCellDuration_limit u x hu hx h0 i).comp hT).congr'
    filter_upwards [hA] with n hn
    simp only [Function.comp_apply,a,ite_eq_left hn,A,L]
  let l (n : ℕ) (i : Fin k) := a n i.castSucc
  let r (n : ℕ) (i : Fin k) := a n i.succ
  have hle (n : ℕ) (i : Fin k) : l n i ≤ r n i := ha n (Fin.castSucc_le_succ i)
  have hSep (n : ℕ) (i j : Fin k) (hij : i ≠ j) : r n i ≤ l n j ∨ r n j ≤ l n i := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (ha n (Fin.succ_le_castSucc_iff.mpr h))
    · exact Or.inr (ha n (Fin.succ_le_castSucc_iff.mpr h))
  have hSc (i : Fin k) : Tendsto (fun n => L n i) atTop atTop := (windowCellScale_atTop u i).comp hT
  have h := window_disjoint_terminal_CLT hc hb l r L p q (windowCellDuration u x) hle hSep hSc hDur
  refine h.congr' ?_
  filter_upwards [hA] with n hn
  simp only [l,r,a,ite_eq_left hn,A,L]


/-- The two original martingale increments on every cell, normalized by
that cell's scale. -/
def windowGridArray {k : ℕ} (c : ClockData) (u : Fin (k+1) → ℝ≥0)
    (x : Fin (k+1) → ℝ) (T : ℝ≥0) (w : JointPath) : EuclideanSpace ℝ (Fin k × Fin 2) :=
  WithLp.toLp 2 fun i =>
    let a := localTime T (u i.1.castSucc) (x i.1.castSucc)
    let b := localTime T (u i.1.succ) (x i.1.succ)
    (halfPow (windowCellScale u T i.1))⁻¹ *
      (if i.2 = 0 then M c b w - M c a w else N c b w - N c a w)

/-- Each cell has its own limiting duration. The two diagonal rates are
those of the original physical tag martingale and clock martingale. -/
def windowGridVariance {k : ℕ} (c : ClockData) (u : Fin (k+1) → ℝ≥0)
    (x : Fin (k+1) → ℝ) (i : Fin k × Fin 2) : ℝ≥0 :=
  ((windowCellDuration u x i.1 : ℝ) * (if i.2 = 0 then d else 8*K c)).toNNReal

private theorem inner_windowGridArray {k : ℕ} (c : ClockData) (u : Fin (k+1) → ℝ≥0)
    (x : Fin (k+1) → ℝ) (T : ℝ≥0) (w : JointPath) (v : EuclideanSpace ℝ (Fin k × Fin 2)) :
    inner ℝ (windowGridArray c u x T w) v =
      ∑ i, (halfPow (windowCellScale u T i))⁻¹ *
        (v (i,0)*(M c (localTime T (u i.succ) (x i.succ)) w -
          M c (localTime T (u i.castSucc) (x i.castSucc)) w) +
         v (i,1)*(N c (localTime T (u i.succ) (x i.succ)) w -
          N c (localTime T (u i.castSucc) (x i.castSucc)) w)) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.sum_univ_two,windowGridArray,PiLp.toLp_apply,
    ite_true,show (1:Fin 2) ≠ 0 by decide,ite_false,Real.inner_apply]
  ring

private theorem windowGridArray_measurable {k : ℕ} {e : ℂ} {c : ClockData}
    (hc : FormClock e c) (u : Fin (k+1) → ℝ≥0) (x : Fin (k+1) → ℝ) (T : ℝ≥0) :
    @Measurable JointPath (EuclideanSpace ℝ (Fin k × Fin 2)) (ambient root) _
      (windowGridArray c u x T) := by
  let : MeasurableSpace JointPath := ambient root
  have hm (t : ℝ≥0) : Measurable (M c t) :=
    (hc.2.2.2.2.2.1.1.1 t).1.mono (RelativeDynkin.history.le _) le_rfl
  have hn (t : ℝ≥0) : Measurable (N c t) :=
    ((clock_N_squareMartingale hc).1.1 t).1.mono (RelativeDynkin.history.le _) le_rfl
  apply ((PiLp.continuous_toLp 2 (fun _ : Fin k × Fin 2 => ℝ)).measurable.comp ?_)
  apply Measurable.of_eval
  intro i
  by_cases h : i.2 = 0
  · simpa only [ite_eq_left h,Pi.sub_apply] using ((hm _).sub (hm _)).const_mul ((halfPow (windowCellScale u T i.1))⁻¹)
  · simpa only [ite_eq_right h,Pi.sub_apply] using ((hn _).sub (hn _)).const_mul ((halfPow (windowCellScale u T i.1))⁻¹)

open private Ginibre.Fluct.T3.positive_d from Ginibre.Fluct.T3Windows

private theorem windowGridVariance_projection {k : ℕ} (c : ClockData) (u : Fin (k+1) → ℝ≥0)
    (x : Fin (k+1) → ℝ) (v : EuclideanSpace ℝ (Fin k × Fin 2)) :
    ∑ i, (v i ^ 2).toNNReal * windowGridVariance c u x i =
    (∑ i, (windowCellDuration u x i:ℝ) * ((v (i,0))^2*d + (v (i,1))^2*(8*K c))).toNNReal := by
  apply NNReal.coe_injective
  have hK : 0 ≤ K c := Ginibre.Dyn.RelativeForm.relativeForm.nonneg c.h
  have hv : 0 ≤ ∑ i, (windowCellDuration u x i:ℝ) * ((v (i,0))^2*d + (v (i,1))^2*(8*K c)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (windowCellDuration u x i).2
      (by positivity [Ginibre.Fluct.T3.positive_d])
  rw [Real.coe_toNNReal _ hv]
  simp only [NNReal.coe_sum,Fintype.sum_prod_type,Fin.sum_univ_two,windowGridVariance,
    ite_true,show (1:Fin 2) ≠ 0 by decide,ite_false]
  apply Finset.sum_congr rfl
  intro i _
  simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)]
  rw [Real.coe_toNNReal _ (by positivity [Ginibre.Fluct.T3.positive_d]),
    Real.coe_toNNReal _ (by positivity)]
  ring

/-- Joint limit on a finite grid of points from the two physical scales.
All limiting adjacent-cell increments are independent Gaussian coordinates. -/
theorem window_grid_array_CLT {k : ℕ} {e : ℂ} {c : ClockData}
    (hc : FormClock e c) (hb : ContinuousBrackets e c)
    (u : Fin (k+1) → ℝ≥0) (x : Fin (k+1) → ℝ)
    (hu : Monotone u) (hx : ∀ i j, i ≤ j → u i = u j → x i ≤ x j)
    (h0 : ∀ i, u i = 0 → 0 ≤ x i)
    {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop) :
    let m : @ProbabilityMeasure JointPath (ambient root) := ⟨rootCompleted,
      ⟨show root univ = 1 from measure_univ⟩⟩
    let ν : ProbabilityMeasure ((Fin k × Fin 2) → ℝ) :=
      ⟨Measure.pi (fun i => gaussianReal 0 (windowGridVariance c u x i)),inferInstance⟩
    Tendsto (fun n => @ProbabilityMeasure.map JointPath _ (ambient root) _ m (windowGridArray c u x (T n)))
      atTop (𝓝 (ν.map (WithLp.toLp 2))) := by
  classical
  let : MeasurableSpace JointPath := ambient root
  intro m ν
  apply continuous_array_gaussian_joint m ν (fun n => windowGridArray c u x (T n))
    (WithLp.toLp 2) (fun n => windowGridArray_measurable hc u x (T n))
    (PiLp.continuous_toLp 2 _).measurable
    (fun v => ∑ i, (v i ^ 2).toNNReal * windowGridVariance c u x i)
  · intro v
    have h := window_grid_terminal_CLT hc hb u x hu hx h0 (fun i => v (i,0)) (fun i => v (i,1)) hT
    simpa only [inner_windowGridArray, windowGridVariance_projection] using h
  · intro v
    have he : (fun w : (Fin k × Fin 2) → ℝ => inner ℝ (WithLp.toLp 2 w) v) =
        (fun w => ∑ i, v i * w i) := by
      funext w
      simp only [PiLp.inner_apply,Real.inner_apply,mul_comm]
    rw [he]
    exact FDD.gaussianProduct_map_weightedSum _ _


/-- The scaled physical displacement in the moving window, recentered at
its macroscopic observation time. It is continuous even when a negative
offset is clipped to physical time zero. -/
def movingTagPath (e : ℂ) (T t : ℝ≥0) (w : JointPath) : TwoSidedPath :=
  ⟨fun x => (quarterPow T)⁻¹ * (scalarDisp e (localTime T t x) w - scalarDisp e (T*t) w),
    by unfold scalarDisp X Ginibre.Dyn.RootedSDE.X localTime; fun_prop⟩

theorem movingTagPath_measurable (e : ℂ) (T t : ℝ≥0) :
    Measurable (movingTagPath e T t) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  have hs (s : ℝ≥0) : Measurable (scalarDisp e s) :=
    measurable_const.inner ((ContinuousMap.measurable_eval s).fst.sub (ContinuousMap.measurable_eval 0).fst)
  exact ((hs _).sub (hs _)).const_mul _

private abbrev PositiveWindow (R : ℝ≥0) := C(Icc (0 : ℝ≥0) R,ℝ)

private def directionalWindow (e : ℂ) (R r : ℝ≥0) (w : JointPath) : PositiveWindow R :=
  ⟨fun t => (halfPow r)⁻¹ * scalarDisp e (r*t.val) w,
    by unfold scalarDisp X Ginibre.Dyn.RootedSDE.X; fun_prop⟩

private theorem directionalWindow_measurable (e : ℂ) (R r : ℝ≥0) :
    Measurable (directionalWindow e R r) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (measurable_const.inner (((ContinuousMap.measurable_eval _).fst).sub
    ((ContinuousMap.measurable_eval 0).fst))).const_mul _

private def offsetToPositive (R : ℝ≥0) : C(Icc (-(R:ℝ)) (R:ℝ),Icc (0:ℝ≥0) (R+R)) :=
  ⟨fun x => ⟨(x.val+(R:ℝ)).toNNReal,bot_le,by
      apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ (by linarith [x.2.1]),NNReal.coe_add]
      linarith [x.2.2]⟩, by fun_prop⟩

private def recenterWindow (R : ℝ≥0) (w : PositiveWindow (R+R)) : OffsetPath (-(R:ℝ)) (R:ℝ) :=
  (w.comp (offsetToPositive R)) - ContinuousMap.const _ (w ⟨R,bot_le,le_self_add⟩)

private theorem continuous_recenterWindow (R : ℝ≥0) : Continuous (recenterWindow R) := by
  unfold recenterWindow
  apply (ContinuousMap.continuous_precomp (offsetToPositive R)).sub
  exact ContinuousMap.continuous_of_continuous_uncurry _
    ((continuous_eval_const _).comp continuous_fst)

private theorem scalarDisp_centeredFuture (e : ℂ) (a s : ℝ≥0) (w : JointPath) :
    scalarDisp e s (Ginibre.Dyn.SegmentLaw.centeredFuture a w) =
      scalarDisp e (a+s) w - scalarDisp e a w := by
  simp [scalarDisp, X, Ginibre.Dyn.RootedSDE.X, Ginibre.Dyn.SegmentLaw.centeredFuture,
    Ginibre.Dyn.JointCovariance.rootPath,Ginibre.Dyn.JointCovariance.displacementPath,
    Ginibre.Dirichlet.DiffusionReversal.shift,inner_sub_right]

private theorem movingTag_comp_window (e : ℂ) {t : ℝ≥0} (ht : 0 < t) (R : ℝ≥0) :
    ∀ᶠ T : ℝ≥0 in atTop, ∀ w,
      (movingTagPath e T t w).restrict (Icc (-(R:ℝ)) (R:ℝ)) =
        recenterWindow R (directionalWindow e (R+R) (NNReal.sqrt T)
          (Ginibre.Dyn.SegmentLaw.centeredFuture (T*t-NNReal.sqrt T*R) w)) := by
  filter_upwards [Ginibre.Fluct.T3.eventually_start_inside t ht R] with T hT w
  let r := NNReal.sqrt T
  let a := T*t-r*R
  have hLe : r*R ≤ T*t := NNReal.coe_le_coe.mp (by
    simpa only [r,NNReal.coe_mul,Real.coe_sqrt,halfPow] using hT)
  have hcenter : a+r*R = T*t := tsub_add_cancel_of_le hLe
  ext x
  let y := (offsetToPositive R x).val
  have hy : (y:ℝ) = x.val+(R:ℝ) :=
    Real.coe_toNNReal _ (by linarith [x.2.1])
  have hTime : localTime T t x.val = a+r*y := by
    apply NNReal.coe_injective
    rw [Ginibre.Fluct.T3.localTime_window_cast hT x.2.1,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_mul,hy]
    change _ = ((T*t-r*R:ℝ≥0):ℝ) + (r:ℝ)*(x.val+(R:ℝ))
    simp only [NNReal.coe_sub hLe, NNReal.coe_mul, r, Real.coe_sqrt, halfPow]
    ring
  have hScale : halfPow r = quarterPow T := by simp only [r,halfPow,quarterPow,Real.coe_sqrt]
  change (quarterPow T)⁻¹ * (scalarDisp e (localTime T t x.val) w - scalarDisp e (T*t) w) =
    (halfPow r)⁻¹ * scalarDisp e (r*y) (Ginibre.Dyn.SegmentLaw.centeredFuture a w) -
      (halfPow r)⁻¹ * scalarDisp e (r*R) (Ginibre.Dyn.SegmentLaw.centeredFuture a w)
  rw [hTime,hScale,scalarDisp_centeredFuture,scalarDisp_centeredFuture,hcenter]
  ring

private theorem finite_prefix_tight {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z] [IsCompletelyPseudoMetrizableSpace Z]
    (μ : ℕ → ProbabilityMeasure Z) (n : ℕ) :
    IsTightMeasureSet {m : Measure Z | ∃ k < n, (μ k : Measure Z) = m} := by
  induction n with
  | zero =>
    have h : {m : Measure Z | ∃ k < 0, (μ k : Measure Z) = m} = ∅ := by ext m; simp
    rw [h]
    exact (isTightMeasureSet_singleton (μ := (μ 0 : Measure Z))).subset (Set.empty_subset _)
  | succ n ih =>
    apply (ih.union (isTightMeasureSet_singleton (μ := (μ n : Measure Z)))).subset
    rintro m ⟨k,hk,rfl⟩
    rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with h | rfl
    · exact Or.inl ⟨k,h,rfl⟩
    · exact Or.inr rfl

/-- Local tag path laws are tight on every compact signed offset interval.
Stationary recentering identifies the tail of each scale sequence with a
continuous image of T1's tight family on the genuine rooted path law. -/
theorem movingTagBox_tight (e : ℂ) (he : ‖e‖ = 1) {t : ℝ≥0} (ht : 0 < t) (R : ℝ≥0)
    {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop) :
    IsTightMeasureSet (range fun n =>
      (rootProb.map (fun w => (movingTagPath e (T n) t w).restrict (Icc (-(R:ℝ)) (R:ℝ))) :
        Measure (OffsetPath (-(R:ℝ)) (R:ℝ)))) := by
  let μ (n : ℕ) := rootProb.map (fun w => (movingTagPath e (T n) t w).restrict (Icc (-(R:ℝ)) (R:ℝ)))
  let S := range fun r => (rootProb.map (directionalWindow e (R+R) r) : Measure (PositiveWindow (R+R)))
  have htight : IsTightMeasureSet S := ginInf_directionalTightness e he (R+R)
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp (hT.eventually (movingTag_comp_window e ht R))
  have hSuffix {n : ℕ} (hn' : n₀ ≤ n) : (μ n : Measure (OffsetPath (-(R:ℝ)) (R:ℝ))) ∈
      Measure.map (recenterWindow R) '' S := by
    have hp := DiscreteCorrector.measurePreserving_centeredFuture (T n*t-NNReal.sqrt (T n)*R)
    refine ⟨_,⟨NNReal.sqrt (T n),rfl⟩,?_⟩
    simp only [ProbabilityMeasure.toMeasure_map,μ]
    let f := recenterWindow R ∘ directionalWindow e (R+R) (NNReal.sqrt (T n))
    have hf : Measurable f :=
      (continuous_recenterWindow R).measurable.comp (directionalWindow_measurable e _ _)
    rw [Measure.map_map (continuous_recenterWindow R).measurable (directionalWindow_measurable e _ _)]
    have hShift : root.map f = root.map (f ∘ Ginibre.Dyn.SegmentLaw.centeredFuture
        (T n*t-NNReal.sqrt (T n)*R)) := by
      rw [← Measure.map_map hf hp.measurable, hp.map_eq]
    exact hShift.trans (Measure.map_congr (.of_forall fun w => (hn n hn' w).symm))
  apply ((finite_prefix_tight μ n₀).union (htight.map (continuous_recenterWindow R))).subset
  rintro _ ⟨n,rfl⟩
  rcases le_or_gt n₀ n with h | h
  · exact Or.inr (hSuffix h)
  · exact Or.inl ⟨n,h,rfl⟩


/-- The moving window of the physical-time martingale on the clock coupling. -/
def movingMartingalePath (c : ClockData) (T t : ℝ≥0) (w : JointPath) : TwoSidedPath :=
  ⟨fun x => (quarterPow T)⁻¹ * (M c (localTime T t x) w - M c (T*t) w),
    by unfold M localTime; fun_prop⟩

theorem movingMartingalePath_measurable {e : ℂ} {c : ClockData}
    (hc : FormClock e c) (T t : ℝ≥0) : Measurable (movingMartingalePath c T t) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  have hm (s : ℝ≥0) : Measurable (M c s) :=
    (ContinuousMap.measurable_eval s).comp hc.2.2.2.1
  exact ((hm _).sub (hm _)).const_mul _

theorem localTime_inverseWindowOffset (e : ℂ) (c : ClockData) {T : ℝ≥0}
    (hT : 0 < T) (t : ℝ≥0) (w : JointPath) (x : ℝ) :
    localTime T t (inverseWindowOffset e c T t w x) =
      tau e c (d.toNNReal * localTime T t x) w := by
  have hr : halfPow T ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT))
  unfold inverseWindowOffset
  generalize tau e c (d.toNNReal * localTime T t x) w = v
  unfold localTime
  rw [show ((T*t:ℝ≥0):ℝ) + halfPow T*
      (((v:ℝ)-((T*t:ℝ≥0):ℝ))/halfPow T) = v from by field_simp; ring,
    Real.toNNReal_coe]

/-- The exact same-path relation between the physical error and the
martingale window, before any approximation of the inverse. -/
theorem localError_eq_movingMartingalePath {e : ℂ} {c : ClockData} {B : JointPath → ScalarPath}
    (hc : FormClock e c) (hB : DDS e c B) :
    ∀ᵐ w ∂root, ∀ (T t : ℝ≥0) (a b : ℝ) (x : Icc a b), 0 < T →
      localError e B T t a b w x =
        movingMartingalePath c T t w x.val -
          movingMartingalePath c T t w (inverseWindowOffset e c T t w x.val) -
          (quarterPow T)⁻¹ * (c.uPath w (localTime T t x.val) - c.uPath w 0) := by
  filter_upwards [localError_eq_martingale_window hc hB] with w hw
  intro T t a b x hT
  rw [hw T t a b x]
  change _ = (quarterPow T)⁻¹ * (M c (localTime T t x.val) w - M c (T*t) w) -
    (quarterPow T)⁻¹ * (M c (localTime T t (inverseWindowOffset e c T t w x.val)) w -
      M c (T*t) w) - _
  rw [localTime_inverseWindowOffset e c hT]
  ring

def movingWindowInput {n : ℕ} (e : ℂ) (c : ClockData) (T : ℝ≥0)
    (t : Fin n → ℝ≥0) (w : JointPath) : MacroPath × (Fin n → TwoSidedPath) :=
  (macroPath e c T w, fun j => movingMartingalePath c T (t j) w)

def movingWindowProduct (c : ClockData) (P : ProbabilityMeasure PlanarPath) (n : ℕ) :
    ProbabilityMeasure (MacroPath × (Fin n → TwoSidedPath)) :=
  (productLaw (macroLaw P c) (iidLaw n (twoSided P))).map
    (fun z => (z.1, fun j => Real.sqrt d • z.2 j))

/-- Joint convergence before evaluating any clock inverse. -/
def MovingMartingaleWindowLimit (e : ℂ) (c : ClockData)
    (P : ProbabilityMeasure PlanarPath) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ≥0), Function.Injective t → (∀ j, 0 < t j) →
    Tendsto (fun T : ℝ≥0 => rootProb.map (movingWindowInput e c T t)) atTop
      (𝓝 (movingWindowProduct c P n))

/-- Evaluation at the affine approximation to the inverse clock. The
argument of each local path can move outside the displayed output window. -/
def affineWindowPrediction {n : ℕ} (t : Fin n → ℝ≥0) (a b : ℝ)
    (z : MacroPath × (Fin n → TwoSidedPath)) : MacroPath × (Fin n → OffsetPath a b) :=
  (z.1, fun j => ⟨fun x => z.2 j x.val - z.2 j (x.val - (z.1 (t j)).2/d), by fun_prop⟩)

theorem continuous_affineWindowPrediction {n : ℕ} (t : Fin n → ℝ≥0) (a b : ℝ) :
    Continuous (affineWindowPrediction t a b) := by
  apply continuous_fst.prodMk
  apply continuous_pi
  intro j
  apply ContinuousMap.continuous_of_continuous_uncurry _
  change Continuous (fun z : (MacroPath × (Fin n → TwoSidedPath)) × Icc a b =>
    z.1.2 j z.2.val - z.1.2 j (z.2.val - (z.1.1 (t j)).2/d))
  have hPath : Continuous (fun z : (MacroPath × (Fin n → TwoSidedPath)) × Icc a b => z.1.2 j) :=
    (continuous_apply _).comp (continuous_snd.comp continuous_fst)
  have hx : Continuous (fun z : (MacroPath × (Fin n → TwoSidedPath)) × Icc a b => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hs : Continuous (fun z : (MacroPath × (Fin n → TwoSidedPath)) × Icc a b =>
      (z.1.1 (t j)).2/d) :=
    ((continuous_eval_const _).comp (continuous_fst.comp continuous_fst)).snd.div_const _
  exact (continuous_eval.comp (hPath.prodMk hx)).sub
    (continuous_eval.comp (hPath.prodMk (hx.sub hs)))

/-- The product law under the affine clock evaluation is literally the
reference law specified in W1. -/
theorem movingWindowProduct_map_prediction {n : ℕ} (c : ClockData)
    (P : ProbabilityMeasure PlanarPath) (t : Fin n → ℝ≥0) (a b : ℝ) :
    (movingWindowProduct c P n).map (affineWindowPrediction t a b) =
      windowLimit c P t a b := by
  let f : MacroPath × (Fin n → TwoSidedPath) → MacroPath × (Fin n → TwoSidedPath) :=
    fun z => (z.1, fun j => Real.sqrt d • z.2 j)
  have hf : Continuous f := continuous_fst.prodMk (continuous_pi fun j =>
    (continuous_const (y := Real.sqrt d)).smul
      ((continuous_apply j).comp (continuous_snd : Continuous
        (Prod.snd : MacroPath × (Fin n → TwoSidedPath) → Fin n → TwoSidedPath))))
  apply ProbabilityMeasure.toMeasure_injective
  simp only [movingWindowProduct,windowLimit,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_affineWindowPrediction t a b).measurable hf.measurable]
  congr 1
  funext z
  apply Prod.ext
  · rfl
  · funext j
    ext x
    change Real.sqrt d * z.2 j x.val - Real.sqrt d * z.2 j (x.val - (z.1 (t j)).2/d) =
      Real.sqrt d * (z.2 j x.val - z.2 j (x.val - (z.1 (t j)).2/d))
    rw [mul_sub]

/-- The continuous-map part of the window limit. This step evaluates the
affine inverse on the limiting local paths, with the original macro law. -/
theorem affineWindowPrediction_tendsto {e : ℂ} {c : ClockData}
    {P : ProbabilityMeasure PlanarPath} (hc : FormClock e c)
    (h : MovingMartingaleWindowLimit e c P) {n : ℕ} (t : Fin n → ℝ≥0)
    (ht : Function.Injective t) (ht₀ : ∀ j, 0 < t j) (a b : ℝ) :
    Tendsto (fun T : ℝ≥0 => rootProb.map (affineWindowPrediction t a b ∘ movingWindowInput e c T t))
      atTop (𝓝 (windowLimit c P t a b)) := by
  have hF := continuous_affineWindowPrediction t a b
  have hμ (T : ℝ≥0) : Measurable (movingWindowInput e c T t) :=
    (borelPathMaps.1 e c T hc.2.2.2.2.1).prodMk
      (Measurable.of_eval fun j => movingMartingalePath_measurable hc T (t j))
  have hlim := (ProbabilityMeasure.continuous_map hF).tendsto (movingWindowProduct c P n) |>.comp
    (h n t ht ht₀)
  rw [movingWindowProduct_map_prediction] at hlim
  apply hlim.congr'
  filter_upwards with T
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map,Function.comp_apply]
  exact Measure.map_map hF.measurable (hμ T)


open Ginibre.Fluct.RelativePathVersions (intervalSup_nonneg)
open private Ginibre.Fluct.RelativePathVersions.bdd_intervalValues from Ginibre.Fluct.RelativePathVersions

private theorem value_le_intervalSup (v : JointPath → ScalarPath) (w : JointPath)
    {a b s : ℝ≥0} (hs : s ∈ Icc a b) : |v w s| ≤ IntervalSup v a b w :=
  le_csSup (Ginibre.Fluct.RelativePathVersions.bdd_intervalValues (v w) a b)
    (mem_image_of_mem _ hs)

private theorem localTime_mem_movingBox {T t R : ℝ≥0} (x : Icc (-(R:ℝ)) (R:ℝ)) :
    localTime T t x.val ∈ Icc (T*t-NNReal.sqrt T*R) (T*t+NNReal.sqrt T*R) := by
  change _ ≤ _ ∧ _ ≤ _
  have h₁ := mul_le_mul_of_nonneg_left x.2.1 (Real.sqrt_nonneg (T:ℝ))
  have h₂ := mul_le_mul_of_nonneg_left x.2.2 (Real.sqrt_nonneg (T:ℝ))
  unfold localTime halfPow
  constructor
  · by_cases h : NNReal.sqrt T*R ≤ T*t
    · rw [← Real.toNNReal_coe (r := T*t-NNReal.sqrt T*R), NNReal.coe_sub h]
      simp only [NNReal.coe_mul,Real.coe_sqrt]
      exact Real.toNNReal_mono (by linarith)
    · rw [tsub_eq_zero_of_le (le_of_not_ge h)] 
      exact bot_le
  · rw [← Real.toNNReal_coe (r := T*t+NNReal.sqrt T*R)]
    simp only [NNReal.coe_add,NNReal.coe_mul,Real.coe_sqrt]
    exact Real.toNNReal_mono (by linarith)

private theorem movingCorrector_envelope {e : ℂ} {c : ClockData}
    (hc : FormClock e c) (t R : ℝ≥0) :
    InProb root atTop
      (fun (T : ℝ≥0) w => (quarterPow T)⁻¹ *
        (2 * IntervalSup c.uPath (T*t-NNReal.sqrt T*R) (T*t+NNReal.sqrt T*R) w)) 0 := by
  have h := window_corrector_sup_negligible hc (fun T => T*t-NNReal.sqrt T*R)
    (fun T => T*t+NNReal.sqrt T*R)
    (fun _ => tsub_le_self.trans le_self_add) (by
      refine ⟨R+R, .of_forall fun T => ?_⟩
      rw [add_mul, mul_comm R (NNReal.sqrt T)]
      exact tsub_le_iff_right.mpr (by
        calc T*t + NNReal.sqrt T*R
        _ ≤ ((T*t-NNReal.sqrt T*R) + NNReal.sqrt T*R) + NNReal.sqrt T*R :=
          add_le_add_left le_tsub_add _
        _ = NNReal.sqrt T*R + NNReal.sqrt T*R + (T*t-NNReal.sqrt T*R) := by ac_rfl))
  intro ε hε
  apply (h (ε/2) (by positivity)).congr
  intro T
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq,sub_zero,mul_left_comm _ (2:ℝ),abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  constructor <;> intro hlt <;> linarith only [hlt]

/-- Moving-window correctors disappear in the compact sup norm, so the
window process may use the martingale increments on the original coupling. -/
theorem movingMartingaleTag_difference {e : ℂ} {c : ClockData} (hc : FormClock e c)
    (t R : ℝ≥0) :
    InProb root atTop (fun (T : ℝ≥0) w =>
      ‖(movingMartingalePath c T t w).restrict (Icc (-(R:ℝ)) (R:ℝ)) -
        (movingTagPath e T t w).restrict (Icc (-(R:ℝ)) (R:ℝ))‖) 0 := by
  intro ε hε
  have h := movingCorrector_envelope hc t R ε hε
  refine tendsto_const_nhds.squeeze' h (.of_forall fun _ => bot_le) ?_
  filter_upwards with T
  apply measure_mono_ae
  filter_upwards [hc.2.2.2.2.2.2.1] with w hw hbad
  let a := T*t-NNReal.sqrt T*R
  let b := T*t+NNReal.sqrt T*R
  have hab : a ≤ b := tsub_le_self.trans le_self_add
  let C := IntervalSup c.uPath a b w
  let v := (quarterPow T)⁻¹
  have hv : 0 ≤ v := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hC : 0 ≤ C := intervalSup_nonneg _ hab w
  simp only [sub_zero, abs_of_nonneg (norm_nonneg _)] at hbad
  change ε < |v * (2*C) - 0|
  rw [sub_zero, abs_of_nonneg (by positivity)]
  refine hbad.trans_le ((ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_)
  have ha := value_le_intervalSup c.uPath w (localTime_mem_movingBox (T := T) (t := t) x)
  have hcent := value_le_intervalSup c.uPath w
    (show T*t ∈ Icc a b from ⟨tsub_le_self,le_self_add⟩)
  change ‖v*(M c (localTime T t x.val) w-M c (T*t) w) -
    v*(scalarDisp e (localTime T t x.val) w-scalarDisp e (T*t) w)‖ ≤ _
  rw [show v*(M c (localTime T t x.val) w-M c (T*t) w) -
      v*(scalarDisp e (localTime T t x.val) w-scalarDisp e (T*t) w) =
      v * (c.uPath w (localTime T t x.val) - c.uPath w (T*t)) from by
        rw [(hw (localTime T t x.val)).1,(hw (T*t)).1]; ring,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg hv]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le _ 0 _).trans (by simpa only [sub_zero,zero_sub,abs_neg,two_mul] using add_le_add (show _ ≤ C from ha) (show _ ≤ C from hcent))) hv


/-- Close observables on the same probability space have close laws in
the Lévy–Prokhorov metric. Only measurability of the two observables is needed. -/
private theorem law_distance_le {Ω Z : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : ProbabilityMeasure Ω) {f g : Ω → Z}
    (hf : Measurable f) (hg : Measurable g) {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : (μ : Measure Ω) {w | δ ≤ dist (f w) (g w)} ≤ ENNReal.ofReal δ) :
    levyProkhorovDist (μ.map f : Measure Z) (μ.map g : Measure Z) ≤ δ := by
  apply levyProkhorovDist_le_of_forall_le _ _ hδ
  intro ε B hε hB
  have hU : MeasurableSet (Metric.thickening ε B) := Metric.isOpen_thickening.measurableSet
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hB, Measure.map_apply hg hU]
  refine (measure_mono (show f ⁻¹' B ⊆ (g ⁻¹' Metric.thickening ε B) ∪
      {w | δ ≤ dist (f w) (g w)} from ?_)).trans ((measure_union_le _ _).trans ?_)
  · intro w hw
    by_cases hd : δ ≤ dist (f w) (g w)
    · exact Or.inr hd
    · exact Or.inl (Metric.mem_thickening_iff.mpr
        ⟨f w,hw,by rw [dist_comm]; exact (lt_of_not_ge hd).trans hε⟩)
  · exact add_le_add_right (hclose.trans (ENNReal.ofReal_le_ofReal hε.le)) _

private theorem map_tendsto_of_close {Ω Z ι : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] (μ : ProbabilityMeasure Ω)
    {l : Filter ι} {f g : ι → Ω → Z} (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    {ν : ProbabilityMeasure Z}
    (ht : Tendsto (fun i => μ.map (f i)) l (𝓝 ν))
    (hclose : ∀ δ > 0, Tendsto (fun i => (μ : Measure Ω) {w | δ ≤ dist (f i w) (g i w)}) l
      (𝓝 0)) : Tendsto (fun i => μ.map (g i)) l (𝓝 ν) := by
  let E := LevyProkhorov.probabilityMeasureHomeomorph (Ω := Z)
  have h : Tendsto (fun i => E (μ.map (g i))) l (𝓝 (E ν)) := by
    apply (tendsto_iff_of_dist ?_).mp (E.continuous.tendsto ν |>.comp ht)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hhalf : 0 < ε/2 := by positivity
    filter_upwards [(hclose (ε/2) hhalf).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hhalf))] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    change levyProkhorovDist (μ.map (f i) : Measure Z) (μ.map (g i) : Measure Z) < ε
    exact (law_distance_le μ (hf i) (hg i) hhalf.le hi.le).trans_lt (by linarith)
  simpa only [Homeomorph.symm_apply_apply, Function.comp_def] using
    (E.symm.continuous.tendsto (E ν)).comp h

private theorem tight_laws_of_close {Ω Z : Type*} [MeasurableSpace Ω] [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] [CompleteSpace Z]
    (μ : ProbabilityMeasure Ω) {f g : ℕ → Ω → Z}
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (ht : IsTightMeasureSet (range fun n => (μ.map (f n) : Measure Z)))
    (hclose : ∀ δ > 0, Tendsto (fun n => (μ : Measure Ω) {w | δ ≤ dist (f n w) (g n w)}) atTop
      (𝓝 0)) : IsTightMeasureSet (range fun n => (μ.map (g n) : Measure Z)) := by
  let fμ := fun n => μ.map (f n)
  let gμ := fun n => μ.map (g n)
  have hfK : IsCompact (closure (range fμ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply ht.subset
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨n,rfl⟩
  suffices hK : IsCompact (closure (range gμ)) by
    apply (isTightMeasureSet_of_isCompact_closure hK).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨gμ n,⟨n,rfl⟩,rfl⟩
  let : MetricSpace (ProbabilityMeasure Z) := TopologicalSpace.metrizableSpaceMetric _
  apply IsSeqCompact.isCompact
  intro u hu
  have hApprox (n : ℕ) : ∃ j, dist (gμ j) (u n) < 1 / ((n:ℝ)+1) := by
    have hu' := Metric.mem_closure_iff.mp (hu n) _ (by positivity : 0 < 1/((n:ℝ)+1))
    obtain ⟨v,⟨j,rfl⟩,hv⟩ := hu'
    exact ⟨j,by rwa [dist_comm]⟩
  choose j hj using hApprox
  have hD : Tendsto (fun n => dist (gμ (j n)) (u n)) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze'
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (.of_forall fun _ => dist_nonneg) (.of_forall fun n => (hj n).le)
  by_cases hcof : Tendsto j atTop atTop
  · obtain ⟨ν,_,k,hmono,hν⟩ := hfK.isSeqCompact
      (x := fun n => fμ (j n)) (fun n => subset_closure ⟨j n,rfl⟩)
    have hjk := hcof.comp hmono.tendsto_atTop
    have hG : Tendsto (fun n => gμ (j (k n))) atTop (𝓝 ν) :=
      map_tendsto_of_close μ (fun _ => hf _) (fun _ => hg _) hν
        (fun δ hδ => (hclose δ hδ).comp hjk)
    exact ⟨ν, mem_closure_of_tendsto hG (.of_forall fun n => ⟨j (k n),rfl⟩),
      k,hmono,(tendsto_iff_of_dist (hD.comp hmono.tendsto_atTop)).mp hG⟩
  · obtain ⟨m,hm⟩ : ∃ m, ∃ᶠ n in atTop, j n = m := by
      by_contra! hn
      apply hcof
      refine tendsto_atTop.mpr fun N => ?_
      have hfin : ∀ᶠ n in atTop, ∀ k ∈ Finset.range N, j n ≠ k := by
        rw [Finset.eventually_all]
        exact fun k _ => hn k
      filter_upwards [hfin] with n hn'
      exact le_of_not_gt (fun h => hn' _ (Finset.mem_range.mpr h) rfl)
    obtain ⟨k,hk,hkj⟩ := extraction_of_frequently_atTop hm
    have hG : Tendsto (fun n => gμ (j (k n))) atTop (𝓝 (gμ m)) :=
      tendsto_const_nhds.congr fun n => by rw [hkj n]
    exact ⟨gμ m,subset_closure ⟨m,rfl⟩,k,hk,
      (tendsto_iff_of_dist (hD.comp hk.tendsto_atTop)).mp hG⟩

/-- The compact moving martingale windows are tight for every diverging
sequence of physical scales. -/
theorem movingMartingaleBox_tight {e : ℂ} (he : ‖e‖ = 1) {c : ClockData}
    (hc : FormClock e c) {t : ℝ≥0} (ht : 0 < t) (R : ℝ≥0)
    {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop) :
    IsTightMeasureSet (range fun n =>
      (rootProb.map (fun w => (movingMartingalePath c (T n) t w).restrict (Icc (-(R:ℝ)) (R:ℝ))) :
        Measure (OffsetPath (-(R:ℝ)) (R:ℝ)))) := by
  apply tight_laws_of_close rootProb
    (f := fun n w => (movingTagPath e (T n) t w).restrict (Icc (-(R:ℝ)) (R:ℝ)))
  · exact fun n => (ContinuousMap.continuous_restrict _).measurable.comp (movingTagPath_measurable e _ _)
  · exact fun n => (ContinuousMap.continuous_restrict _).measurable.comp (movingMartingalePath_measurable hc _ _)
  · exact movingTagBox_tight e he ht R hT
  · intro δ hδ
    have h := (movingMartingaleTag_difference hc t R (δ/2) (by positivity)).comp hT
    refine tendsto_const_nhds.squeeze' h (.of_forall fun _ => bot_le) (.of_forall fun _ => ?_)
    apply measure_mono
    intro w hw
    simp only [Set.mem_ofPred_eq,dist_comm,dist_eq_norm_sub] at hw
    simp only [Set.mem_ofPred_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
    linarith only [hw,hδ]


open private Ginibre.Fluct.T3.window_secondMoment_tail Ginibre.Fluct.T3.positive_d
  from Ginibre.Fluct.T3Windows

def oneWindowPrediction (c : ClockData) (T t : ℝ≥0) (a b : ℝ)
    (w : JointPath) : OffsetPath a b :=
  ⟨fun x => movingMartingalePath c T t w x.val -
    movingMartingalePath c T t w (x.val-scaledClockAt c T t w/d), by fun_prop⟩

/-- The strict inverse and the corrector can be removed in probability
in the compact error-path sup norm on this coupling. -/
theorem window_prediction_error_small {e : ℂ} (he : ‖e‖ = 1) {c : ClockData}
    {B : JointPath → ScalarPath} (hc : FormClock e c) (hB : DDS e c B)
    {t : ℝ≥0} (ht : 0 < t) (a b : ℝ) {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => root {w | ε ≤ dist (oneWindowPrediction c (T n) t a b w)
      (localError e B (T n) t a b w)}) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ζ hζ
  obtain ⟨q,hq,hqζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hζ
  let η := (q:ℝ)/8
  have hη : 0 < η := by dsimp [η]; exact div_pos (by exact_mod_cast hq) (by norm_num)
  have hbudget : ENNReal.ofReal η + (ENNReal.ofReal η + (ENNReal.ofReal η +
      (ENNReal.ofReal η + ENNReal.ofReal η))) ≤ ζ := by
    calc
      _ = ENNReal.ofReal (η + (η + (η + (η + η)))) := by
        rw [ENNReal.ofReal_add hη.le (by linarith only [hη]),
          ENNReal.ofReal_add hη.le (by linarith only [hη]),
          ENNReal.ofReal_add hη.le (by linarith only [hη]),
          ENNReal.ofReal_add hη.le hη.le]
      _ ≤ ENNReal.ofReal (q:ℝ) := ENNReal.ofReal_le_ofReal (by dsimp [η]; linarith [q.2])
      _ ≤ ζ := by simpa only [ENNReal.ofReal_coe_nnreal] using hqζ.le
  let C := (4*‖Ginibre.Dyn.RelativeForm.relativeForm.incl c.h‖+2*Real.sqrt (2*(t:ℝ)*K c))^2
  let F := 1+C/η
  have hC : 0 ≤ C := sq_nonneg _
  have hF : 0 < F := by dsimp only [F]; positivity
  have hFt : C/F^2 ≤ η := by
    apply (div_le_iff₀ (pow_pos hF 2)).2
    have h1 : 1 ≤ F := le_add_of_nonneg_right (div_nonneg hC hη.le)
    have h2 : C ≤ η*F := by unfold F; field_simp; nlinarith [sq_nonneg η]
    exact h2.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg hη.le hF.le)])
  let R : ℝ≥0 := (|a|+|b|+F/d+1).toNNReal
  have hRa : (R:ℝ) = |a|+|b|+F/d+1 := Real.coe_toNNReal _ (by positivity [Ginibre.Fluct.T3.positive_d])
  let v (n : ℕ) (w : JointPath) := (movingMartingalePath c (T n) t w).restrict (Icc (-(R:ℝ)) (R:ℝ))
  have hv (n : ℕ) : Measurable (v n) :=
    (ContinuousMap.continuous_restrict _).measurable.comp (movingMartingalePath_measurable hc _ _)
  obtain ⟨Q,hQ,hQt⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (movingMartingaleBox_tight he hc ht R hT)) (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  have hTight (n : ℕ) : root {w | v n w ∉ Q} ≤ ENNReal.ofReal η := by
    have h := hQt (rootProb.map (v n) : Measure _) ⟨n,rfl⟩
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hv n) hQ.isClosed.measurableSet.compl] at h
    exact h
  let J := Icc (-(R:ℝ)) (R:ℝ)
  have hUC : UniformContinuousOn (fun z : OffsetPath (-(R:ℝ)) (R:ℝ) × J => z.1 z.2)
      (Q ×ˢ (univ : Set J)) :=
    (hQ.prod isCompact_univ).uniformContinuousOn_of_continuous continuous_eval.continuousOn
  obtain ⟨δ₀,hδ₀,hEC⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε/4) (by positivity)
  let δ := min (δ₀/2) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hδ₂ : δ < δ₀ := (min_le_left _ _).trans_lt (by linarith)
  let invBad n := {w | ∃ x ∈ Icc a b, δ <
    |inverseWindowOffset e c (T n) t w x - (x-scaledClockAt c (T n) t w/d)|}
  let clkBad n := {w | F < |scaledClockAt c (T n) t w|}
  let boxBad n := {w | v n w ∉ Q}
  let winBad n := {w | ε/4 < |(quarterPow (T n))⁻¹ *
    IntervalSup c.uPath (T n*t-NNReal.sqrt (T n)*R) (T n*t+NNReal.sqrt (T n)*R) w - 0|}
  let startBad n := {w | ε/4 < |(quarterPow (T n))⁻¹ * IntervalSup c.uPath 0 0 w - 0|}
  have hbnd := hT.eventually (Ginibre.Fluct.T3.window_secondMoment_tail hc t hF)
  have hnInv := ((moving_inverse_convergence hc ht a b hδ).comp hT).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  have hnWin := ((window_corrector_sup_negligible hc
    (fun s => s*t-NNReal.sqrt s*R) (fun s => s*t+NNReal.sqrt s*R)
    (fun _ => tsub_le_self.trans le_self_add) (by
      refine ⟨R+R, .of_forall fun s => ?_⟩
      rw [add_mul, mul_comm R (NNReal.sqrt s)]
      exact tsub_le_iff_right.mpr (by
        calc s*t + NNReal.sqrt s*R
        _ ≤ ((s*t-NNReal.sqrt s*R) + NNReal.sqrt s*R) + NNReal.sqrt s*R :=
          add_le_add_left le_tsub_add _
        _ = NNReal.sqrt s*R + NNReal.sqrt s*R + (s*t-NNReal.sqrt s*R) := by ac_rfl)))
    (ε/4) (by positivity) |>.comp hT).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  have hnStart := ((window_corrector_sup_negligible hc (fun _ => 0) (fun _ => 0)
    (fun _ => le_rfl) ⟨0,.of_forall fun s => by simp⟩) (ε/4) (by positivity) |>.comp hT).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  filter_upwards [hbnd, hnInv, hnWin, hnStart, hT.eventually (eventually_gt_atTop (0:ℝ≥0))]
    with n hClk hInv hWin hStart hpos
  have hsub : ∀ᵐ w ∂root,
      ε ≤ dist (oneWindowPrediction c (T n) t a b w) (localError e B (T n) t a b w) →
      w ∈ clkBad n ∪ (invBad n ∪ (boxBad n ∪ (winBad n ∪ startBad n))) := by
    filter_upwards [localError_eq_movingMartingalePath hc hB] with w hw hbad
    by_contra hbad'
    simp only [Set.mem_union, not_or] at hbad'
    obtain ⟨hclock,hinv,hbox,hwin,hstart⟩ := hbad'
    have hbox' : v n w ∈ Q := not_not.mp hbox
    apply (not_le_of_gt (show dist (oneWindowPrediction c (T n) t a b w)
      (localError e B (T n) t a b w) < ε from ?_)) hbad
    rw [dist_eq_norm_sub]
    refine ((ContinuousMap.norm_le _ (show 0 ≤ 3*ε/4 by positivity)).mpr fun x => ?_).trans_lt (by linarith)
    have hxa : |x.val| ≤ |a|+|b| := by
      refine abs_le.mpr ⟨?_,?_⟩
      · linarith [x.2.1,neg_abs_le a,abs_nonneg b]
      · linarith [x.2.2,le_abs_self b,abs_nonneg a]
    let y := x.val-scaledClockAt c (T n) t w/d
    let z := inverseWindowOffset e c (T n) t w x.val
    have hclock' : |scaledClockAt c (T n) t w| ≤ F := le_of_not_gt hclock
    have hy : |y| ≤ |a|+|b|+F/d := by
      apply (abs_sub_le _ 0 _).trans
      simp only [sub_zero,zero_sub,abs_neg,abs_div,abs_of_pos Ginibre.Fluct.T3.positive_d]
      exact add_le_add hxa (div_le_div_of_nonneg_right hclock' Ginibre.Fluct.T3.positive_d.le)
    have hz : |z-y| ≤ δ := le_of_not_gt (fun h => hinv ⟨x.val,x.2,h⟩)
    have hyJ : y ∈ J := abs_le.mp (hy.trans (by rw [hRa]; linarith))
    have hzJ : z ∈ J := by
      apply abs_le.mp
      calc |z| ≤ |z-y|+|y| := by simpa only [sub_zero] using abs_sub_le z y 0
      _ ≤ δ + (|a|+|b|+F/d) := add_le_add hz hy
      _ ≤ R := by rw [hRa]; linarith
    have hEval := hEC (v n w,⟨z,hzJ⟩) ⟨hbox',mem_univ _⟩
      (v n w,⟨y,hyJ⟩) ⟨hbox',mem_univ _⟩ (by
        change max (dist (v n w) (v n w)) (dist z y) < δ₀
        rw [dist_self, max_eq_right dist_nonneg, Real.dist_eq]
        exact hz.trans_lt hδ₂)
    let r := (quarterPow (T n))⁻¹
    have hr : 0 ≤ r := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hxR : x.val ∈ J := abs_le.mp (hxa.trans (by rw [hRa]; linarith [div_nonneg hF.le Ginibre.Fluct.T3.positive_d.le]))
    have hsup := value_le_intervalSup c.uPath w (localTime_mem_movingBox (T := T n) (t := t) ⟨x.val,hxR⟩)
    have hzero := value_le_intervalSup c.uPath w (show (0:ℝ≥0) ∈ Icc 0 0 from ⟨le_rfl,le_rfl⟩)
    have hpart₁ : r*|c.uPath w (localTime (T n) t x.val)| ≤ ε/4 :=
      (mul_le_mul_of_nonneg_left hsup hr).trans ((le_abs_self _).trans (by
        change ¬ ε/4 < |r * IntervalSup c.uPath
          (T n*t-NNReal.sqrt (T n)*R) (T n*t+NNReal.sqrt (T n)*R) w - 0| at hwin
        simpa only [sub_zero] using le_of_not_gt hwin))
    have hpart₂ : r*|c.uPath w 0| ≤ ε/4 :=
      (mul_le_mul_of_nonneg_left hzero hr).trans ((le_abs_self _).trans (by
        change ¬ ε/4 < |r * IntervalSup c.uPath 0 0 w - 0| at hstart
        simpa only [sub_zero] using le_of_not_gt hstart))
    have hdiff : r*|c.uPath w (localTime (T n) t x.val)-c.uPath w 0| ≤ ε/4+ε/4 := by
      apply le_trans (mul_le_mul_of_nonneg_left _ hr) (by rw [mul_add]; exact add_le_add hpart₁ hpart₂)
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (c.uPath w (localTime (T n) t x.val)) 0 (c.uPath w 0)
    change ‖(movingMartingalePath c (T n) t w x.val - movingMartingalePath c (T n) t w y) -
      localError e B (T n) t a b w x‖ ≤ _
    rw [hw (T n) t a b x hpos,Real.norm_eq_abs]
    have hEq : movingMartingalePath c (T n) t w x.val - movingMartingalePath c (T n) t w y -
        (movingMartingalePath c (T n) t w x.val - movingMartingalePath c (T n) t w z -
          r*(c.uPath w (localTime (T n) t x.val)-c.uPath w 0)) =
        movingMartingalePath c (T n) t w z - movingMartingalePath c (T n) t w y +
        r*(c.uPath w (localTime (T n) t x.val)-c.uPath w 0) := by ring
    change |_ - (_ - _ - r * _)| ≤ _
    rw [hEq]
    have heval' : |movingMartingalePath c (T n) t w z-movingMartingalePath c (T n) t w y| < ε/4 := by
      simpa only [Real.dist_eq, v, ContinuousMap.restrict_apply] using hEval
    exact (abs_add_le _ _).trans (by rw [abs_mul,abs_of_nonneg hr]; linarith only [heval',hdiff])
  apply (measure_mono_ae hsub).trans
  refine (measure_union_le _ _).trans ?_
  refine le_trans (add_le_add (hClk.trans (ENNReal.ofReal_le_ofReal hFt)) (measure_union_le _ _)) ?_
  refine le_trans (add_le_add_right (add_le_add hInv.le (measure_union_le _ _)) _) ?_
  refine le_trans (add_le_add_right (add_le_add_right
    (add_le_add (hTight n) (measure_union_le _ _)) _) _) ?_
  exact (add_le_add_right (add_le_add_right (add_le_add_right
    (add_le_add hWin.le hStart.le) _) _) _).trans hbudget


/-- The joint laws before inverse evaluation suffice for the contract's
window convergence on the original DDS coupling. -/
theorem w1_of_movingMartingaleWindowLimit {e : ℂ} (he : ‖e‖ = 1) {c : ClockData}
    {B : JointPath → ScalarPath} {P : ProbabilityMeasure PlanarPath}
    (hc : FormClock e c) (hB : DDS e c B) (h : MovingMartingaleWindowLimit e c P) :
    W1 e c B P := by
  intro n t ht hpos a b _
  rw [Filter.tendsto_iff_seq_tendsto]
  intro T hT
  let : MetricSpace MacroPath := TopologicalSpace.metrizableSpaceMetric _
  let f (k : ℕ) := affineWindowPrediction t a b ∘ movingWindowInput e c (T k) t
  let g (k : ℕ) (w : JointPath) :=
    (macroPath e c (T k) w,fun j => localError e B (T k) (t j) a b w)
  have hμ (S : ℝ≥0) : Measurable (macroPath e c S) := borelPathMaps.1 e c S hc.2.2.2.2.1
  have hf (k : ℕ) : Measurable (f k) :=
    (continuous_affineWindowPrediction t a b).measurable.comp
      ((hμ _).prodMk (Measurable.of_eval fun j => movingMartingalePath_measurable hc _ (t j)))
  have hg (k : ℕ) : Measurable (g k) :=
    (hμ _).prodMk (Measurable.of_eval fun j => borelPathMaps.2.1 e B _ (t j) a b hB.1)
  have hlim : Tendsto (fun k => rootProb.map (f k)) atTop (𝓝 (windowLimit c P t a b)) :=
    (affineWindowPrediction_tendsto hc h t ht hpos a b).comp hT
  apply map_tendsto_of_close rootProb hf hg hlim
  intro δ hδ
  let S (k : ℕ) (j : Fin n) := {w | δ ≤ dist (oneWindowPrediction c (T k) (t j) a b w)
    (localError e B (T k) (t j) a b w)}
  have hS (j : Fin n) : Tendsto (fun k => root (S k j)) atTop (𝓝 0) :=
    window_prediction_error_small he hc hB (hpos j) a b hT hδ
  have hsum : Tendsto (fun k => ∑ j, root (S k j)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hS j)
  refine tendsto_const_nhds.squeeze' hsum (.of_forall fun _ => bot_le) (.of_forall fun k => ?_)
  refine (measure_mono (show {w | δ ≤ dist (f k w) (g k w)} ⊆ ⋃ j, S k j from ?_)).trans
    ((measure_iUnion_le _).trans_eq (tsum_fintype _))
  intro w hw
  by_contra hn
  apply (not_le_of_gt (b := δ) (a := dist (f k w) (g k w)) ?_) hw
  change max (dist (macroPath e c (T k) w) (macroPath e c (T k) w)) _ < δ
  rw [dist_self, max_eq_right dist_nonneg,dist_pi_lt_iff hδ]
  intro j
  apply lt_of_not_ge
  intro hj
  exact hn (mem_iUnion.mpr ⟨j,hj⟩)


private abbrev SymmetricWindow (R : ℕ) := OffsetPath (-(R:ℝ)) (R:ℝ)

private def symmetricRestriction (R : ℕ) (w : TwoSidedPath) : SymmetricWindow R :=
  w.restrict _

private theorem continuous_symmetricRestriction (R : ℕ) : Continuous (symmetricRestriction R) :=
  ContinuousMap.continuous_restrict _

private theorem compact_of_symmetric_boxes (K : (R : ℕ) → Set (SymmetricWindow R))
    (hK : ∀ R, IsCompact (K R)) :
    IsCompact (⋂ R, symmetricRestriction R ⁻¹' K R) := by
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro U hU
  have hc : IsClosed (⋂ R, symmetricRestriction R ⁻¹' K R) := isClosed_iInter
    (fun R => (hK R).isClosed.preimage (continuous_symmetricRestriction R))
  have hin (R : ℕ) :
      (U.map (symmetricRestriction R) : Filter (SymmetricWindow R)) ≤ 𝓟 (K R) := by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
    exact hU (mem_principal.mpr (iInter_subset _ R))
  choose v _ hv using fun R => (hK R).ultrafilter_le_nhds _ (hin R)
  have hex : ∃ w : TwoSidedPath, Tendsto id (U : Filter TwoSidedPath) (𝓝 w) := by
    apply (ContinuousMap.exists_tendsto_compactOpen_iff_forall id).mpr
    intro S hS
    obtain ⟨n,hn⟩ := exists_nat_ge (Metric.isBounded_iff_subset_closedBall 0 |>.mp hS.isBounded).choose
    have hSr (x : S) : |x.val| ≤ n := by
      have hh := (Metric.isBounded_iff_subset_closedBall 0 |>.mp hS.isBounded).choose_spec x.2
      exact (by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hh : _ ≤ _).trans hn
    let inc : C(S,Icc (-(n:ℝ)) (n:ℝ)) := ⟨fun x => ⟨x.val,abs_le.mp (hSr x)⟩,by fun_prop⟩
    let : CompactSpace S := isCompact_iff_compactSpace.mp hS
    exact ⟨(v n).comp inc,
      ((ContinuousMap.continuous_precomp inc).continuousAt.tendsto.comp (hv n)).congr
        fun w => by ext x; rfl⟩
  obtain ⟨w, hw⟩ := hex
  exact ⟨w,hc.mem_of_tendsto hw (hU (mem_principal.mpr subset_rfl)),hw⟩

/-- Compact restrictions exhaust the two-sided path topology and suffice
for tightness of its Borel laws. -/
theorem twoSided_tight_of_boxes {S : Set (Measure TwoSidedPath)}
    (h : ∀ R : ℕ, IsTightMeasureSet (Measure.map (symmetricRestriction R) '' S)) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨a, hap, ha⟩ := ENNReal.exists_pos_sum_of_countable' (ne_of_gt hε) ℕ
  have hbox (R : ℕ) := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h R)) (a R) (hap R)
  choose K hK hk using hbox
  refine ⟨⋂ R, symmetricRestriction R ⁻¹' K R, compact_of_symmetric_boxes K hK, ?_⟩
  intro μ hμ
  simp only [compl_iInter, ← preimage_compl]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun R => ?_).trans ha.le)
  rw [← Measure.map_apply (continuous_symmetricRestriction R).measurable (hK R).isClosed.measurableSet.compl]
  exact hk R _ ⟨μ,hμ,rfl⟩

theorem movingMartingalePath_tight {e : ℂ} (he : ‖e‖ = 1) {c : ClockData}
    (hc : FormClock e c) {t : ℝ≥0} (ht : 0 < t)
    {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop) :
    IsTightMeasureSet (range fun k => (rootProb.map (movingMartingalePath c (T k) t) : Measure TwoSidedPath)) := by
  apply twoSided_tight_of_boxes
  intro R
  apply (movingMartingaleBox_tight he hc ht (R:ℝ≥0) hT).subset
  rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
  refine ⟨k,?_⟩
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_symmetricRestriction R).measurable (movingMartingalePath_measurable hc _ _)]
  rfl

private theorem joint_tight_of_marginals {Ω Z W : Type*} {ι : Type*} [Countable ι]
    [MeasurableSpace Ω] [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
    [TopologicalSpace W] [T2Space W] [MeasurableSpace W] [BorelSpace W]
    (μ : ProbabilityMeasure Ω) {f : ℕ → Ω → Z} {g : ℕ → Ω → ι → W}
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k i, Measurable (fun w => g k w i))
    (htf : IsTightMeasureSet (range fun k => (μ.map (f k) : Measure Z)))
    (htg : ∀ i, IsTightMeasureSet (range fun k => (μ.map (fun w => g k w i) : Measure W))) :
    IsTightMeasureSet (range fun k => (μ.map (fun w => (f k w,g k w)) : Measure (Z × (ι → W)))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨a,hapos,ha⟩ := ENNReal.exists_pos_sum_of_countable' (ne_of_gt hε) (Option ι)
  obtain ⟨K,hK,hKμ⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htf) (a none) (hapos _)
  have h (i : ι) := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (htg i)) (a (some i)) (hapos _)
  choose H hH hHμ using h
  refine ⟨K ×ˢ (Set.pi univ H),hK.prod (isCompact_univ_pi hH),?_⟩
  rintro _ ⟨k,rfl⟩
  have hm : Measurable (fun w => (f k w,g k w)) := (hf k).prodMk (Measurable.of_eval (hg k))
  let bad : Option ι → Set Ω
    | none => f k ⁻¹' Kᶜ
    | some i => (fun w => g k w i) ⁻¹' (H i)ᶜ
  have hc : (fun w => (f k w,g k w)) ⁻¹' (K ×ˢ Set.pi univ H)ᶜ ⊆ ⋃ i, bad i := by
    intro w hw
    by_contra hb
    apply hw
    refine ⟨?_,?_⟩
    · exact not_not.mp (fun hn => hb (mem_iUnion.mpr ⟨none,hn⟩))
    · exact fun i _ => not_not.mp (fun hn => hb (mem_iUnion.mpr ⟨some i,hn⟩))
  change (μ.map (fun w => (f k w,g k w)) : Measure (Z × (ι → W))) (K ×ˢ Set.pi univ H)ᶜ ≤ ε
  have hSet : MeasurableSet (K ×ˢ Set.pi univ H) :=
    hK.isClosed.measurableSet.prod (MeasurableSet.pi (Set.to_countable _) fun i _ =>
      (hH i).isClosed.measurableSet)
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hm hSet.compl]
  refine (measure_mono hc).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun i => ?_).trans ha.le))
  cases i with
  | none =>
    change (μ : Measure Ω) (f k ⁻¹' Kᶜ) ≤ _
    rw [← Measure.map_apply (hf k) hK.isClosed.measurableSet.compl]
    exact hKμ _ ⟨k,rfl⟩
  | some i =>
    change (μ : Measure Ω) ((fun w => g k w i) ⁻¹' (H i)ᶜ) ≤ _
    rw [← Measure.map_apply (hg k i) (hH i).isClosed.measurableSet.compl]
    exact hHμ i _ ⟨k,rfl⟩

open private Ginibre.Fluct.T3.sequenceTightness_of_clockBoxes from Ginibre.Fluct.T3ClockCLT

/-- The mixed macro/local laws are tight on the full product of compact-open
path spaces. This uses tightness of marginals and makes no independence
assumption about the original windows. -/
theorem movingWindowInput_tight {e : ℂ} (he : ‖e‖ = 1) {c : ClockData}
    (hc : FormClock e c) (hb : ContinuousBrackets e c)
    {n : ℕ} (t : Fin n → ℝ≥0) (ht : ∀ j, 0 < t j)
    {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop) :
    IsTightMeasureSet (range fun k => (rootProb.map (movingWindowInput e c (T k) t) :
      Measure (MacroPath × (Fin n → TwoSidedPath)))) := by
  have hmac : IsTightMeasureSet (range fun k => (rootProb.map (macroPath e c (T k)) : Measure MacroPath)) :=
    Ginibre.Fluct.T3.sequenceTightness_of_clockBoxes he hc (ginInf_clockBoxTightness hc hb) T hT
  exact joint_tight_of_marginals rootProb
    (f := fun k => macroPath e c (T k)) (g := fun k w j => movingMartingalePath c (T k) (t j) w)
    (fun k => borelPathMaps.1 e c _ hc.2.2.2.2.1)
    (fun k j => movingMartingalePath_measurable hc _ _)
    hmac (fun j => movingMartingalePath_tight he hc (ht j) hT)


/-- Scalar coordinate times for the macro pair and all the local windows. -/
abbrev WindowObservation (n : ℕ) := (ℝ≥0 × Bool) ⊕ (Fin n × ℝ)

def windowObservation {n : ℕ} (z : MacroPath × (Fin n → TwoSidedPath)) :
    WindowObservation n → ℝ
  | .inl (u,false) => (z.1 u).1
  | .inl (u,true) => (z.1 u).2
  | .inr (j,x) => z.2 j x

private theorem continuous_windowObservation {n : ℕ} (i : WindowObservation n) :
    Continuous (fun z : MacroPath × (Fin n → TwoSidedPath) => windowObservation z i) := by
  rcases i with ⟨u,b⟩ | ⟨j,x⟩
  · cases b
    · exact ((continuous_eval_const u).comp continuous_fst).fst
    · exact ((continuous_eval_const u).comp continuous_fst).snd
  · exact (continuous_eval_const x).comp ((continuous_apply j).comp continuous_snd)

def windowEvaluations {n : ℕ} (s : Finset (WindowObservation n))
    (z : MacroPath × (Fin n → TwoSidedPath)) : s → ℝ :=
  fun i => windowObservation z i.val

private theorem continuous_windowEvaluations {n : ℕ} (s : Finset (WindowObservation n)) :
    Continuous (windowEvaluations s) := continuous_pi fun i => continuous_windowObservation i.val

set_option maxHeartbeats 750000 in
private theorem windowPath_measurableSpace_eq (n : ℕ) :
    (inferInstance : MeasurableSpace (MacroPath × (Fin n → TwoSidedPath))) =
      MeasurableSpace.pi.comap windowObservation := by
  let S := MacroPath × (Fin n → TwoSidedPath)
  let m₀ : MeasurableSpace S := inferInstance
  have hEv' : Measurable[m₀,MeasurableSpace.pi] (windowObservation : S → WindowObservation n → ℝ) :=
    Measurable.of_eval (fun i => (continuous_windowObservation i).measurable)
  let m : MeasurableSpace S := MeasurableSpace.pi.comap windowObservation
  have hEv : Measurable[m,MeasurableSpace.pi] (windowObservation : S → WindowObservation n → ℝ) :=
    Measurable.of_comap_le le_rfl
  have hObs (i : WindowObservation n) : Measurable[m,inferInstance] (fun z => windowObservation z i) :=
    (measurable_pi_apply i).comp hEv
  have hfst : Measurable[m,inferInstance] (Prod.fst : S → MacroPath) :=
    ContinuousMap.measurable_iff_eval.mpr fun u =>
      (hObs (.inl (u,false))).prodMk (hObs (.inl (u,true)))
  have hsnd : Measurable[m,inferInstance] (Prod.snd : S → Fin n → TwoSidedPath) :=
    Measurable.of_eval fun j => ContinuousMap.measurable_iff_eval.mpr fun x => hObs (.inr (j,x))
  exact le_antisymm (sup_le hfst.comap_le hsnd.comap_le) hEv'.comap_le

private theorem window_measures_eq_of_finite_evaluations {n : ℕ}
    (P Q : ProbabilityMeasure (MacroPath × (Fin n → TwoSidedPath)))
    (h : ∀ s : Finset (WindowObservation n), P.map (windowEvaluations s) = Q.map (windowEvaluations s)) :
    P = Q := by
  let S := MacroPath × (Fin n → TwoSidedPath)
  let μ := (P : Measure S)
  let ν := (Q : Measure S)
  let ev : S → WindowObservation n → ℝ := windowObservation
  have hev : Measurable ev := Measurable.of_eval fun i => (continuous_windowObservation i).measurable
  have hμ : IsProbabilityMeasure (μ.map ev) :=
    (Measure.isProbabilityMeasure_map_iff hev.aemeasurable).mpr inferInstance
  have hν : IsProbabilityMeasure (ν.map ev) :=
    (Measure.isProbabilityMeasure_map_iff hev.aemeasurable).mpr inferInstance
  have heq : μ.map ev = ν.map ev := by
    refine Measure.ext_of_generateFrom_of_iUnion (measurableCylinders (fun _ : WindowObservation n => ℝ))
      (fun _ => univ) generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
      (iUnion_const (ι := ℕ) _) (fun _ => univ_mem_measurableCylinders _)
      (fun _ => measure_ne_top _ _) ?_
    intro U hU
    obtain ⟨s, D, hD, rfl⟩ := (mem_measurableCylinders _).mp hU
    rw [Measure.map_apply hev hD.cylinder, Measure.map_apply hev hD.cylinder]
    have hs := (continuous_windowEvaluations s).measurable
    have hEq : μ.map (windowEvaluations s) = ν.map (windowEvaluations s) :=
      congrArg ProbabilityMeasure.toMeasure (h s)
    exact (Measure.map_apply hs hD).symm.trans
      ((congrArg (fun m => m D) hEq).trans (Measure.map_apply hs hD))
  have hspace : (inferInstance : MeasurableSpace S) = MeasurableSpace.pi.comap ev :=
    windowPath_measurableSpace_eq n
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro D hD
  have hs : MeasurableSet[MeasurableSpace.pi.comap ev] D := hspace ▸ hD
  obtain ⟨V,hV,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  exact (Measure.map_apply hev hV).symm.trans
    ((congrArg (fun m => m V) heq).trans (Measure.map_apply hev hV))

/-- The mixed finite-evaluation laws before inverse evaluation. -/
def MovingWindowFiniteEvaluations (e : ℂ) (c : ClockData) (P : ProbabilityMeasure PlanarPath) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ≥0), Function.Injective t → (∀ j, 0 < t j) →
    ∀ s : Finset (WindowObservation n),
      Tendsto (fun T : ℝ≥0 => (rootProb.map (movingWindowInput e c T t)).map (windowEvaluations s))
        atTop (𝓝 ((movingWindowProduct c P n).map (windowEvaluations s)))

set_option maxHeartbeats 750000 in
/-- Under the established marginal tightness, the finite mixed evaluation
laws are equivalent to the joint compact-open law. -/
theorem movingMartingaleWindowLimit_iff_finiteEvaluations {e : ℂ} (he : ‖e‖ = 1)
    {c : ClockData} (hc : FormClock e c) (hb : ContinuousBrackets e c)
    {P : ProbabilityMeasure PlanarPath} :
    MovingMartingaleWindowLimit e c P ↔ MovingWindowFiniteEvaluations e c P := by
  constructor
  · intro h n t ht hpos s
    exact ((ProbabilityMeasure.continuous_map (continuous_windowEvaluations s)).tendsto _).comp
      (h n t ht hpos)
  · intro h n t ht hpos
    rw [Filter.tendsto_iff_seq_tendsto]
    intro T hT
    let μ k := rootProb.map (movingWindowInput e c (T k) t)
    let ν := movingWindowProduct c P n
    have hK : IsCompact (closure (range μ)) := by
      apply isCompact_closure_of_isTightMeasureSet
      apply (movingWindowInput_tight he hc hb t hpos hT).subset
      rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
      exact ⟨k,rfl⟩
    refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
    obtain ⟨ν', -, hν' : Tendsto _ _ _⟩ := hK.ultrafilter_le_nhds (U.map μ)
      ((by simp : (U.map μ : Filter _) ≤ 𝓟 (range μ)).trans (monotone_principal subset_closure))
    have hν'ν : ν' = ν := by
      apply window_measures_eq_of_finite_evaluations
      intro s
      exact tendsto_nhds_unique
        (((ProbabilityMeasure.continuous_map (continuous_windowEvaluations s)).tendsto _).comp hν')
        (((h n t ht hpos s).comp hT).mono_left hU)
    change Tendsto μ (U : Filter ℕ) (𝓝 ν)
    rw [hν'ν] at hν'
    exact hν'

/-- Remaining mixed finite-dimensional law on the established clock
witnesses, expressed without any path-space tightness or inverse clause. -/
def GinibreWindowFiniteEvaluationsOpen : Prop :=
  ∃ (L : T2.ModeData), ∀ e : ℂ, ‖e‖ = 1 →
    ∃ (c : ClockData) (B : JointPath → ScalarPath),
      ClockCorrector L e c ∧ FormClock e c ∧ ContinuousBrackets e c ∧ DDS e c B ∧
      H8 e c planarWiener ∧ MovingWindowFiniteEvaluations e c planarWiener


open private Ginibre.Fluct.T3.prefix_grid_sum from Ginibre.Fluct.T3ClockCLT

/-- Reconstruct either original martingale increment from the exact cells
that partition its interval. With macro normalization the within-centre
cell weights are the ratio of the quarter and half powers. With local
normalization within a centre all the included weights are exactly one. -/
theorem window_grid_reconstruct {k : ℕ} (c : ClockData) (u : Fin (k+1) → ℝ≥0)
    (x : Fin (k+1) → ℝ) {T : ℝ≥0} (hT : 0 < T) (w : JointPath)
    (l r : Fin (k+1)) (hlr : l ≤ r) (j : Fin 2) (p : ℝ) :
    (∑ i : Fin k, if l.val ≤ i.val ∧ i.val < r.val then
      (p * halfPow (windowCellScale u T i)) * (windowGridArray c u x T w (i,j)) else 0) =
    p * (if j = 0 then M c (localTime T (u r) (x r)) w - M c (localTime T (u l) (x l)) w else
      N c (localTime T (u r) (x r)) w - N c (localTime T (u l) (x l)) w) := by
  let f (i : Fin (k+1)) := if j = 0 then M c (localTime T (u i) (x i)) w else
    N c (localTime T (u i) (x i)) w
  have hpos (i : Fin k) : halfPow (windowCellScale u T i) ≠ 0 := by
    apply ne_of_gt
    unfold halfPow windowCellScale
    split <;> positivity
  have hCell (i : Fin k) :
      (p * halfPow (windowCellScale u T i)) * windowGridArray c u x T w (i,j) =
      p * (f i.succ - f i.castSucc) := by
    change (p * halfPow (windowCellScale u T i)) *
      ((halfPow (windowCellScale u T i))⁻¹ * _) = _
    unfold f
    split_ifs <;> field_simp [hpos i]
  simp_rw [hCell]
  have hsum :
      (∑ i : Fin k, if l.val ≤ i.val ∧ i.val < r.val then f i.succ - f i.castSucc else 0) =
        f r - f l := by
    rw [← sub_sub_sub_cancel_right (f r) (f l) (f 0)]
    rw [← Ginibre.Fluct.T3.prefix_grid_sum r f, ← Ginibre.Fluct.T3.prefix_grid_sum l f, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hir : i.val < r.val
    · by_cases hil : i.val < l.val <;> simp [hir,hil,le_of_not_gt]
    · have hil : ¬ i.val < l.val := fun h => hir (h.trans_le hlr)
      simp [hir,hil]
  have hLeft :
      (∑ i : Fin k, if l.val ≤ i.val ∧ i.val < r.val then p * (f i.succ-f i.castSucc) else 0) =
        p * ∑ i : Fin k, if l.val ≤ i.val ∧ i.val < r.val then f i.succ-f i.castSucc else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [hLeft,hsum]
  unfold f
  split_ifs <;> rfl


/-- Finite linear combinations of the mixed cells can use coefficients
that depend on the scale, provided the coefficient vector converges. -/
theorem window_grid_changing_weights {k : ℕ} {e : ℂ} {c : ClockData}
    (hc : FormClock e c) (hb : ContinuousBrackets e c)
    (u : Fin (k+1) → ℝ≥0) (x : Fin (k+1) → ℝ)
    (hu : Monotone u) (hx : ∀ i j, i ≤ j → u i = u j → x i ≤ x j)
    (h0 : ∀ i, u i = 0 → 0 ≤ x i)
    {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop)
    {v : ℕ → EuclideanSpace ℝ (Fin k × Fin 2)} {q : EuclideanSpace ℝ (Fin k × Fin 2)}
    (hv : Tendsto v atTop (𝓝 q)) :
    let m : @ProbabilityMeasure JointPath (ambient root) := ⟨rootCompleted,
      ⟨show root univ = 1 from measure_univ⟩⟩
    Tendsto (fun n => @ProbabilityMeasure.map JointPath ℝ (ambient root) _ m
      (fun w => inner ℝ (windowGridArray c u x (T n) w) (v n))) atTop
      (𝓝 (⟨gaussianReal 0 (∑ i, (q i ^ 2).toNNReal * windowGridVariance c u x i),inferInstance⟩)) := by
  let : MeasurableSpace JointPath := ambient root
  intro m
  let ν : ProbabilityMeasure ((Fin k × Fin 2) → ℝ) :=
    ⟨Measure.pi (fun i => gaussianReal 0 (windowGridVariance c u x i)),inferInstance⟩
  let f n := windowGridArray c u x (T n)
  let g : ((Fin k × Fin 2) → ℝ) → EuclideanSpace ℝ (Fin k × Fin 2) := WithLp.toLp 2
  have hg : Continuous g := PiLp.continuous_toLp 2 _
  have hf (n : ℕ) : Measurable (f n) := windowGridArray_measurable hc u x (T n)
  have hDist : TendstoInDistribution f atTop g (fun _ => (m : Measure JointPath)) (ν : Measure _) :=
    ⟨fun n => (hf n).aemeasurable,hg.measurable.aemeasurable,window_grid_array_CLT hc hb u x hu hx h0 hT⟩
  have hIn : TendstoInMeasure (m : Measure JointPath) (fun n _ => v n) atTop (fun _ => q) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    apply tendsto_const_nhds.congr'
    filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with n hn
    simp [not_le.mpr hn]
  have h := hDist.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : EuclideanSpace ℝ (Fin k × Fin 2) × EuclideanSpace ℝ (Fin k × Fin 2) =>
      inner ℝ z.1 z.2) (by fun_prop) hIn (fun _ => aemeasurable_const)
  have hRef : ν.map (fun z => inner ℝ (g z) q) =
      (⟨gaussianReal 0 (∑ i, (q i ^ 2).toNNReal * windowGridVariance c u x i),inferInstance⟩ :
        ProbabilityMeasure ℝ) := by
    have he : (fun z => inner ℝ (g z) q) = fun z => ∑ i, q i * z i := by
      funext z
      simp only [g,PiLp.inner_apply,Real.inner_apply,mul_comm]
    rw [he]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact FDD.gaussianProduct_map_weightedSum _ _
  have h' := h.tendsto
  change Tendsto (fun n => m.map (fun w => inner ℝ (f n w) (v n))) atTop
    (𝓝 (ν.map (fun z => inner ℝ (g z) q))) at h'
  rw [hRef] at h'
  exact h'

end Ginibre.Fluct.T3
