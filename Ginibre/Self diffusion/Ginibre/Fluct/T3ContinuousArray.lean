import Ginibre.Fluct.T3DDSLevy
import Ginibre.Fluct.PhysicalFDD
import Ginibre.Fluct.MartingaleArray

/-! Clock averages and martingale array tools on the pinned rooted law. -/

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory Function
open scoped ENNReal NNReal Topology RealInnerProductSpace
open Ginibre.ConfSpace (Conf)
open GinibrePalm (palmLaw)
open Ginibre.Dyn.JointCovariance (JointPath)
open Ginibre.Fluct (root rootProb rootCompleted timeDensity Y InProb TightCompact
  BoxPath tagScale)

namespace Ginibre.Fluct.T3

def ClockL1Averages : Prop :=
  ∀ (f : Conf → ℝ), Measurable f → Integrable f palmLaw →
    ∀ (a : ℝ≥0 → ℝ≥0) (R : ℝ≥0),
      InProb root atTop (fun (L : ℝ≥0) w =>
        sSup ((fun t : ℝ≥0 =>
          |(L : ℝ)⁻¹ * (timeDensity f (a L + L*t) w - timeDensity f (a L) w) -
            (t : ℝ) * ∫ η, f η ∂palmLaw|) '' Icc 0 R)) 0

def DirectionalTightness : Prop :=
  ∀ (e : ℂ), ‖e‖ = 1 → ∀ R : ℝ≥0,
    IsTightMeasureSet
      (Set.range (fun T : ℝ≥0 =>
        (rootProb.map (fun w => (⟨fun t : Icc (0 : ℝ≥0) R =>
          (halfPow T)⁻¹ * scalarDisp e (T*t.val) w,
          by unfold scalarDisp X Ginibre.Dyn.RootedSDE.X; fun_prop⟩ : C(Icc (0 : ℝ≥0) R, ℝ))) :
          Measure (C(Icc (0 : ℝ≥0) R, ℝ)))))

/-- Take the continuous image of the shared family of planar laws. -/
def DirectionalTightnessFromT1 : Prop :=
  TightCompact → DirectionalTightness

private def directionProjection (e : ℂ) (R : ℝ≥0) :
    BoxPath R → C(Icc (0 : ℝ≥0) R, ℝ) :=
  (⟨fun z => inner ℝ e z, continuous_const.inner continuous_id⟩ : C(ℂ, ℝ)).comp

theorem directionalTightnessFromT1 : DirectionalTightnessFromT1 := by
  intro h e _he R
  have hcont : Continuous (directionProjection e R) :=
    ContinuousMap.continuous_postcomp _
  apply ((h R).map hcont).subset
  rintro _ ⟨T, rfl⟩
  refine ⟨_, ⟨T, rfl⟩, ?_⟩
  dsimp only
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map
    hcont.measurable (Ginibre.Fluct.measurable_tagScale R T), ProbabilityMeasure.toMeasure_map]
  congr 1
  ext w t
  simp only [Function.comp_apply, directionProjection, ContinuousMap.comp_apply, tagScale,
    scalarDisp, ContinuousMap.coe_mk, real_inner_smul_right, halfPow]

theorem ginInf_directionalTightness : DirectionalTightness :=
  directionalTightnessFromT1 Ginibre.Fluct.tightCompact


section Clock

open Ginibre.Fluct.RootedMixedBracket (timeDensity_intervalIntegrable)
open Ginibre.Fluct.DiscreteCorrector (measurePreserving_centeredFuture measurePreserving_Y)
open Ginibre.Dyn.SegmentLaw (centeredFuture)

private theorem integral_preserving {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {p : Ω → Ξ} (hp : MeasurePreserving p μ ν)
    {h : Ξ → ℝ} (hh : Measurable h) : (∫ w, h (p w) ∂μ) = ∫ x, h x ∂ν := by
  rw [← integral_map hp.measurable.aemeasurable hh.aestronglyMeasurable, hp.map_eq]

private theorem density_eq_setIntegral (f : Conf → ℝ) (t : ℝ≥0) (w : JointPath) :
    timeDensity f t w = ∫ r in Ioc (0 : ℝ) (t : ℝ), f (Y r.toNNReal w) :=
  intervalIntegral.integral_of_le (f := fun r => f (Y r.toNNReal w)) t.2

private theorem raw_density_measurable {f : Conf → ℝ} (hf : Measurable f) (t : ℝ≥0) :
    Measurable (timeDensity f t) := by
  rw [show timeDensity f t = _ from funext (density_eq_setIntegral f t)]
  exact ((hf.comp Ginibre.Fluct.RelativeDynkin.measurable_time_Y).stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ioc (0:ℝ) (t:ℝ)))).measurable

private theorem density_interval_sub {f : Conf → ℝ} (hf : Measurable f)
    (hi : Integrable f palmLaw) :
    ∀ᵐ w ∂root, ∀ s t : ℝ≥0, s ≤ t →
      timeDensity f t w - timeDensity f s w =
        ∫ r in (s : ℝ)..(t : ℝ), f (Y r.toNNReal w) := by
  filter_upwards [timeDensity_intervalIntegrable hf hi] with w hw s t hst
  have hab := hw s
  have hbc := (hw t).mono_set (by
    rw [uIcc_of_le (show (s:ℝ) ≤ (t:ℝ) from NNReal.coe_le_coe.mpr hst)]
    rw [uIcc_of_le (show (0:ℝ) ≤ (t:ℝ) from t.2)]
    exact Icc_subset_Icc_left s.2)
  unfold timeDensity
  rw [ ← intervalIntegral.integral_add_adjacent_intervals hab hbc,
    add_sub_cancel_left]

private theorem density_increment_shift {f : Conf → ℝ} (hf : Measurable f)
    (hi : Integrable f palmLaw) (s h : ℝ≥0) :
    ∀ᵐ w ∂root, timeDensity f (s+h) w - timeDensity f s w =
      timeDensity f h (centeredFuture s w) := by
  filter_upwards [density_interval_sub hf hi] with w hw
  rw [hw _ _ le_self_add]
  let g := fun r : ℝ => f (Y r.toNNReal w)
  change (∫ r in (s:ℝ)..(↑(s+h):ℝ), g r) = _
  have he : (∫ r in (0:ℝ)..(h:ℝ), g (r+(s:ℝ))) = ∫ r in (s:ℝ)..(↑(s+h):ℝ), g r := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, NNReal.coe_add, add_comm]
  rw [← he]
  unfold timeDensity
  apply intervalIntegral.integral_congr
  intro r hr
  have hr0 := (uIcc_of_le h.2 ▸ hr).1
  change f (Y (r+(s:ℝ)).toNNReal w) = f (Y (s+r.toNNReal) w)
  have he' : (r + (s : ℝ)).toNNReal = s + r.toNNReal :=
    (Real.toNNReal_add hr0 s.2).trans (by simp [add_comm])
  exact congrArg (fun q => f (Y q w)) he' 

private theorem raw_time_prod_integrable {f : Conf → ℝ} (hf : Measurable f)
    (hi : Integrable f palmLaw) (a b : ℝ) :
    Integrable (fun p : ℝ × JointPath => f (Y p.1.toNNReal p.2))
      ((volume.restrict (Ioc a b)).prod root) := by
  apply (integrable_prod_iff (hf.comp Ginibre.Fluct.RelativeDynkin.measurable_time_Y).aestronglyMeasurable).2
  refine ⟨.of_forall fun r => (measurePreserving_Y r.toNNReal).integrable_comp_of_integrable hi, ?_⟩
  have he (r : ℝ) : (∫ w, ‖f (Y r.toNNReal w)‖ ∂root) = ∫ η, ‖f η‖ ∂palmLaw :=
    integral_preserving (measurePreserving_Y r.toNNReal) hf.norm
  change Integrable (fun r : ℝ => ∫ w, ‖f (Y r.toNNReal w)‖ ∂root) _
  simp_rw [he]
  exact integrable_const _

private theorem raw_density_integrable {f : Conf → ℝ} (hf : Measurable f)
    (hi : Integrable f palmLaw) (t : ℝ≥0) : Integrable (timeDensity f t) root := by
  rw [show timeDensity f t = _ from funext (density_eq_setIntegral f t)]
  exact (raw_time_prod_integrable hf hi 0 t).integral_prod_right

private theorem abs_density_bound {f : Conf → ℝ} (hf : Measurable f)
    (hi : Integrable f palmLaw) (t : ℝ≥0) :
    (∫ w, |timeDensity f t w| ∂root) ≤ (t:ℝ) * ∫ η, |f η| ∂palmLaw := by
  have hProd := raw_time_prod_integrable hf.abs hi.abs 0 t
  have hI : (∫ w, timeDensity (fun η => |f η|) t w ∂root) =
      (t:ℝ) * ∫ η, |f η| ∂palmLaw := by
    simp_rw [density_eq_setIntegral]
    rw [← integral_integral_swap hProd]
    have he (r : ℝ) : (∫ w, |f (Y r.toNNReal w)| ∂root) = ∫ η, |f η| ∂palmLaw :=
      integral_preserving (measurePreserving_Y r.toNNReal) hf.abs
    simp_rw [he]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (show (0:ℝ) ≤ (t:ℝ) from t.2)]
  rw [← hI]
  apply integral_mono (raw_density_integrable hf hi t).abs
    (raw_density_integrable hf.abs hi.abs t)
  intro w
  exact intervalIntegral.norm_integral_le_integral_norm (f := fun r => f (Y r.toNNReal w)) t.2

private theorem density_integer_average {f : Conf → ℝ} (hf : Measurable f)
    (hi : Integrable f palmLaw) :
    Tendsto (fun n : ℕ => ∫ w, |(n:ℝ)⁻¹ * timeDensity f n w - ∫ η, f η ∂palmLaw| ∂root)
      atTop (𝓝 0) := by
  let S (n : ℕ) (r : ℝ) (w : JointPath) :=
    ∑ k ∈ Finset.range n, f (Y (r + (k:ℝ)).toNNReal w)
  let c := ∫ η, f η ∂palmLaw
  let D (n : ℕ) (r : ℝ) (w : JointPath) := (n:ℝ)⁻¹ * S n r w - c
  let ν : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
  have hMass : ν.real univ = 1 := by simp [ν, Measure.real_def, Real.volume_Ioc]
  have hS (k : ℕ) : Integrable (fun p : ℝ × JointPath => f (Y (p.1+(k:ℝ)).toNNReal p.2))
      (ν.prod root) := by
    apply (integrable_prod_iff (hf.comp (Ginibre.Fluct.RelativeDynkin.measurable_time_Y.comp
      ((measurable_fst.add measurable_const).prodMk measurable_snd))).aestronglyMeasurable).2
    refine ⟨.of_forall fun r => ?_, ?_⟩
    · change Integrable (fun w => f (Y (r+(k:ℝ)).toNNReal w)) root
      exact (measurePreserving_Y (r+(k:ℝ)).toNNReal).integrable_comp_of_integrable hi
    have he (r : ℝ) : (∫ w, ‖f (Y (r+(k:ℝ)).toNNReal w)‖ ∂root) = ∫ η, ‖f η‖ ∂palmLaw :=
      integral_preserving (measurePreserving_Y _) hf.norm
    change Integrable (fun r : ℝ => ∫ w, ‖f (Y (r+(k:ℝ)).toNNReal w)‖ ∂root) _
    simp_rw [he]
    exact integrable_const _
  have hProd (n : ℕ) : Integrable (uncurry (D n)) (ν.prod root) :=
    ((integrable_finsetSum _ (fun k (_ : k ∈ Finset.range n) => hS k)).const_mul
      ((n:ℝ)⁻¹)).sub (integrable_const c)
  have link (n : ℕ) : ∀ᵐ w ∂root,
      (n:ℝ)⁻¹ * timeDensity f n w - c = ∫ r, D n r w ∂ν := by
    filter_upwards [timeDensity_intervalIntegrable hf hi,
      ae_all_iff.mpr (fun k : ℕ => (hS k).prod_left_ae)] with w hw hwk
    have hint (k : ℕ) : IntervalIntegrable (fun r : ℝ => f (Y r.toNNReal w)) volume (k:ℝ) ((k:ℝ)+1) :=
      (hw (k+1)).mono_set (by
        have h0 : (0:ℝ) ≤ ((k+1 : ℝ≥0):ℝ) := NNReal.coe_nonneg _
        rw [uIcc_of_le (show (k:ℝ) ≤ (k:ℝ)+1 by linarith), uIcc_of_le h0]
        push_cast
        exact Icc_subset_Icc_left (Nat.cast_nonneg k))
    have hsum (j : ℕ) : (∫ r, S j r w ∂ν) = timeDensity f j w := by
      induction j with
      | zero => simp [S, timeDensity]
      | succ j ih =>
        simp only [S, Finset.sum_range_succ]
        rw [integral_add (integrable_finsetSum _ fun k _ => hwk k) (hwk j)]
        change (∫ r, S j r w ∂ν) + _ = _
        rw [ih, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
        let g := fun r : ℝ => f (Y r.toNNReal w)
        change timeDensity f j w + (∫ r in (0:ℝ)..1, g (r+(j:ℝ))) = _
        rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1:ℝ)]
        change (∫ r in (0:ℝ)..(j:ℝ), g r) + (∫ r in (j:ℝ)..((j:ℝ)+1), g r) =
          ∫ r in (0:ℝ)..(((j+1 : ℕ):ℝ≥0):ℝ), g r
        have hj : IntervalIntegrable g volume (0:ℝ) (j:ℝ) := by
          simpa only [g, NNReal.coe_natCast] using hw (j:ℝ≥0)
        calc
          _ = ∫ r in (0:ℝ)..((j:ℝ)+1), g r :=
            intervalIntegral.integral_add_adjacent_intervals hj (hint j)
          _ = _ := by push_cast; rfl
    unfold D
    rw [integral_sub ((integrable_finsetSum _ fun k (_ : k ∈ Finset.range n) => hwk k).const_mul _)
      (integrable_const c), integral_const_mul, hsum, integral_const, hMass, one_smul]
  have hconst (n : ℕ) (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) :
      (∫ w, |D n r w| ∂root) =
        ∫ w, |(n:ℝ)⁻¹ * (∑ k ∈ Finset.range n, f (Y (k:ℝ≥0) w)) - c| ∂root := by
    let v := fun w : JointPath =>
      |(n:ℝ)⁻¹ * (∑ k ∈ Finset.range n, f (Y (k:ℝ≥0) w)) - c|
    have hvSum : Measurable (fun w => ∑ k ∈ Finset.range n, f (Y (k:ℝ≥0) w)) :=
      Finset.measurable_sum (Finset.range n) fun k _ => hf.comp (measurePreserving_Y (k:ℝ≥0)).measurable
    have hv : Measurable v := ((hvSum.const_mul (n:ℝ)⁻¹).sub (measurable_const (a := c))).abs
    calc
      _ = ∫ w, v (centeredFuture r.toNNReal w) ∂root := by
        congr 1
        funext w
        simp only [v, D, S]
        congr 3
        apply Finset.sum_congr rfl
        intro k _
        rw [Real.toNNReal_add hr.1.le (Nat.cast_nonneg k), Real.toNNReal_natCast]
        rfl
      _ = _ := integral_preserving (measurePreserving_centeredFuture r.toNNReal) hv
  refine tendsto_const_nhds.squeeze (Ginibre.Fluct.CovAvg.ginInf_l1Averages f hf hi)
    (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_)
  calc
    _ ≤ ∫ w, ∫ r, |D n r w| ∂ν ∂root := by
      apply integral_mono_ae
        (((raw_density_integrable hf hi n).const_mul _).sub (integrable_const c)).abs
        (hProd n).abs.integral_prod_right
      filter_upwards [link n] with w hw
      change |(n:ℝ)⁻¹ * timeDensity f n w - c| ≤ ∫ r, |D n r w| ∂ν
      rw [hw]
      exact abs_integral_le_integral_abs
    _ = _ := by
      rw [← integral_integral_swap (hProd n).abs]
      change (∫ r in Ioc (0:ℝ) 1, (∫ w, |D n r w| ∂root)) = _
      rw [setIntegral_congr_fun measurableSet_Ioc (fun r hr => hconst n r hr),
        setIntegral_const]
      simp [Measure.real_def, Real.volume_Ioc, c]


def scaledClockError (f : Conf → ℝ) (a L t : ℝ≥0) (w : JointPath) : ℝ :=
  (L : ℝ)⁻¹ * (timeDensity f (a + L*t) w - timeDensity f a w) -
    (t : ℝ) * ∫ η, f η ∂palmLaw

private theorem abs_scaledClockError_integrable {f : Conf → ℝ} (hf : Measurable f)
    (hi : Integrable f palmLaw) (a L t : ℝ≥0) :
    Integrable (fun w => |scaledClockError f a L t w|) root :=
  ((((raw_density_integrable hf hi _).sub (raw_density_integrable hf hi _)).const_mul _).sub
    (integrable_const _)).abs

private theorem scaledClockError_integral_shift {f : Conf → ℝ} (hf : Measurable f)
    (hi : Integrable f palmLaw) (a L t : ℝ≥0) :
    (∫ w, |scaledClockError f a L t w| ∂root) =
      ∫ w, |(L:ℝ)⁻¹ * timeDensity f (L*t) w - (t:ℝ) * ∫ η, f η ∂palmLaw| ∂root := by
  let v : JointPath → ℝ := fun w =>
    |(L:ℝ)⁻¹ * timeDensity f (L*t) w - (t:ℝ) * ∫ η, f η ∂palmLaw|
  have hv : Measurable v :=
    (((raw_density_measurable hf _).const_mul _).sub measurable_const).abs
  refine (integral_congr_ae ?_).trans (integral_preserving (measurePreserving_centeredFuture a) hv)
  filter_upwards [density_increment_shift hf hi a (L*t)] with w hw
  simp only [scaledClockError, hw]

set_option maxHeartbeats 500000 in
private theorem scaled_clockError_estimate {f : Conf → ℝ} (hf : Measurable f)
    (hi : Integrable f palmLaw) (a L t : ℝ≥0) (hL : 0 < L)
    (hjL : 0 < Ginibre.Fluct.FDD.floorClock L t) :
    let j := Ginibre.Fluct.FDD.floorClock L t
    let q := (j : ℝ) / (L : ℝ)
    let c := ∫ η, f η ∂palmLaw
    let e (w : JointPath) := (j:ℝ)⁻¹ * timeDensity f j w - c
    let C := ∫ η, |f η| ∂palmLaw
    (∫ w, |scaledClockError f a L t w| ∂root) ≤
      q * (∫ w, |e w| ∂root) + |(q-(t:ℝ))*c| + (L:ℝ)⁻¹*C := by
  dsimp only
  let j := Ginibre.Fluct.FDD.floorClock L t
  let q := (j:ℝ) / (L:ℝ)
  let c := ∫ η, f η ∂palmLaw
  let e (w : JointPath) := (j:ℝ)⁻¹ * timeDensity f j w - c
  let C := ∫ η, |f η| ∂palmLaw
  change (∫ w, |scaledClockError f a L t w| ∂root) ≤
    q * (∫ w, |e w| ∂root) + |(q-(t:ℝ))*c| + (L:ℝ)⁻¹*C
  let n : ℝ≥0 := j
  let u := L*t-n
  have hn : n ≤ L*t := by
    exact_mod_cast (Ginibre.Fluct.FDD.floorClock_le L t).trans_eq (mul_comm _ _)
  have hnu : n+u = L*t := add_tsub_cancel_of_le hn
  have hu : (u : ℝ) ≤ 1 := by
    rw [NNReal.coe_sub hn, NNReal.coe_mul]
    have h := Ginibre.Fluct.FDD.lt_floorClock_add_one L t
    change (t:ℝ) * (L:ℝ) < (j : ℝ)+1 at h
    change (L:ℝ)*(t:ℝ) - (j:ℝ) ≤ 1
    linarith only [h, mul_comm (t:ℝ) (L:ℝ)]
  have eq_shift := density_increment_shift hf hi n u
  rw [hnu] at eq_shift
  let b (w : JointPath) := timeDensity f u (centeredFuture n w)
  have hB : Integrable b root :=
    (measurePreserving_centeredFuture n).integrable_comp_of_integrable (raw_density_integrable hf hi u)
  have hEI : Integrable (e) root :=
    ((raw_density_integrable hf hi n).const_mul ((j : ℝ)⁻¹)).sub (integrable_const c)
  have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
  have hInv : 0 ≤ (L:ℝ)⁻¹ := inv_nonneg.mpr L.2
  calc
    _ = ∫ w, |(L:ℝ)⁻¹ * timeDensity f (L*t) w - (t:ℝ)*c| ∂root :=
      scaledClockError_integral_shift hf hi a L t
    _ ≤ ∫ w, (q * |e w| + |(q - (t:ℝ))*c|) + (L:ℝ)⁻¹ * |b w| ∂root := by
      have hleft : Integrable (fun w => |(L:ℝ)⁻¹ * timeDensity f (L*t) w - (t:ℝ)*c|) root :=
        (((raw_density_integrable hf hi (L*t)).const_mul ((L:ℝ)⁻¹)).sub (integrable_const ((t:ℝ)*c))).abs
      have hright : Integrable (fun w => (q * |e w| + |(q - (t:ℝ))*c|) + (L:ℝ)⁻¹ * |b w|) root :=
        ((hEI.abs.const_mul q).add (integrable_const |(q - (t:ℝ))*c|)).add (hB.abs.const_mul (L:ℝ)⁻¹)
      apply integral_mono_ae hleft hright
      filter_upwards [eq_shift] with w hw
      have hx : (L:ℝ)⁻¹ * timeDensity f (L*t) w - (t:ℝ)*c =
          (q * e w + (q-(t:ℝ))*c) + (L:ℝ)⁻¹ * b w := by
        have hw' : timeDensity f (L*t) w = timeDensity f n w + b w := by dsimp [b]; linarith
        rw [hw']
        change _ = ((j:ℝ)/(L:ℝ) * ((j:ℝ)⁻¹*timeDensity f n w - c) +
          ((j:ℝ)/(L:ℝ)-(t:ℝ))*c) + (L:ℝ)⁻¹*b w
        field_simp [(NNReal.coe_pos.2 hL).ne', (Nat.cast_pos.mpr hjL : (0:ℝ) < j).ne']
        ring
      change |(L:ℝ)⁻¹ * timeDensity f (L*t) w - (t:ℝ)*c| ≤ _
      rw [hx]
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans_eq ?_
      simp only [abs_mul (q), abs_mul (L:ℝ)⁻¹, abs_of_nonneg hq0, abs_of_nonneg hInv]
    _ = (q * (∫ w, |e w| ∂root) + |(q-(t:ℝ))*c|) +
        (L:ℝ)⁻¹ * ∫ w, |b w| ∂root := by
      have hl : Integrable (fun w => q * |e w| + |(q - (t:ℝ))*c|) root :=
        (hEI.abs.const_mul _).add (integrable_const _)
      have hr : Integrable (fun w => (L:ℝ)⁻¹ * |b w|) root := hB.abs.const_mul _
      have h₁ : Integrable (fun w => q * |e w|) root := hEI.abs.const_mul _
      rw [integral_add hl hr, integral_add h₁ (integrable_const _), integral_const_mul,
        integral_const_mul, integral_const]
      simp
    _ ≤ _ := by
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ hInv
      rw [show (∫ w, |b w| ∂root) = ∫ w, |timeDensity f u w| ∂root from
        integral_preserving (measurePreserving_centeredFuture n) (raw_density_measurable hf u).abs]
      exact (abs_density_bound hf hi u).trans (by
        simpa [C] using mul_le_mul_of_nonneg_right hu (integral_nonneg fun _ => abs_nonneg _))

/-- Pointwise-in-scaled-time L¹ convergence of the continuous clock, with the
origin allowed to vary arbitrarily with the scale. -/
theorem tendsto_scaledClockError_L1 {f : Conf → ℝ} (hf : Measurable f) (hi : Integrable f palmLaw)
    (a : ℝ≥0 → ℝ≥0) (t : ℝ≥0) :
    Tendsto (fun L : ℝ≥0 => ∫ w, |scaledClockError f (a L) L t w| ∂root) atTop (𝓝 0) := by
  by_cases ht : t = 0
  · simp [ht, scaledClockError]
  let j (L : ℝ≥0) := Ginibre.Fluct.FDD.floorClock L t
  let q (L : ℝ≥0) : ℝ := (j L : ℝ) / (L : ℝ)
  let c := ∫ η, f η ∂palmLaw
  let e (L : ℝ≥0) (w : JointPath) := (j L : ℝ)⁻¹ * timeDensity f (j L) w - c
  let C := ∫ η, |f η| ∂palmLaw
  have hAt : Tendsto (fun L : ℝ≥0 => (L:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 (show Tendsto id (atTop : Filter ℝ≥0) atTop from tendsto_id)
  have hj : Tendsto j atTop atTop :=
    tendsto_nat_floor_atTop.comp (hAt.const_mul_atTop (NNReal.coe_pos.2 (pos_iff_ne_zero.mpr ht)))
  have hq : Tendsto q atTop (𝓝 (t:ℝ)) :=
    (tendsto_nat_floor_mul_div_atTop t.2).comp hAt
  have he : Tendsto (fun L => ∫ w, |e L w| ∂root) atTop (𝓝 0) :=
    (density_integer_average hf hi).comp hj
  have hUpper : Tendsto (fun L : ℝ≥0 =>
      q L * (∫ w, |e L w| ∂root) + |(q L - (t:ℝ))*c| + (L:ℝ)⁻¹ * C) atTop (𝓝 0) := by
    simpa using ((hq.mul he).add ((hq.sub_const (t:ℝ)).mul_const c).abs).add
      ((tendsto_inv_atTop_zero.comp hAt).mul_const C)
  refine tendsto_const_nhds.squeeze' hUpper
    (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [hj.eventually (eventually_gt_atTop 0), eventually_gt_atTop (0:ℝ≥0)]
    with L hjL hL
  exact scaled_clockError_estimate hf hi (a L) L t hL hjL

private theorem path_density_increment_bound {f : Conf → ℝ} (hf : Measurable f)
    (hi : Integrable f palmLaw) :
    ∀ᵐ w ∂root, ∀ s t : ℝ≥0, s ≤ t →
      |timeDensity f t w - timeDensity f s w| ≤
        timeDensity (fun η => |f η|) t w - timeDensity (fun η => |f η|) s w := by
  filter_upwards [density_interval_sub hf hi, density_interval_sub hf.abs hi.abs] with w hw ha s t hst
  rw [hw s t hst, ha s t hst]
  exact intervalIntegral.norm_integral_le_integral_norm (f := fun r => f (Y r.toNNReal w))
    (NNReal.coe_le_coe.mpr hst)

private theorem scaled_error_pastGrid_bound {f : Conf → ℝ} (a L : ℝ≥0) {s t u : ℝ≥0}
    (hst : s ≤ t) (htu : t ≤ u) (w : JointPath)
    (hinc : ∀ x y : ℝ≥0, x ≤ y →
      |timeDensity f y w - timeDensity f x w| ≤
        timeDensity (fun η => |f η|) y w - timeDensity (fun η => |f η|) x w) :
    |scaledClockError f a L t w| ≤ |scaledClockError f a L s w| +
      |scaledClockError (fun η => |f η|) a L u w| +
      |scaledClockError (fun η => |f η|) a L s w| +
      ((u:ℝ) - (s:ℝ)) * (∫ η, |f η| ∂palmLaw + |∫ η, f η ∂palmLaw|) := by
  let G := fun i : ℝ≥0 => a + L*i
  let F := fun i : ℝ≥0 => (L:ℝ)⁻¹ * timeDensity f (G i) w
  let P := fun i : ℝ≥0 => (L:ℝ)⁻¹ * timeDensity (fun η => |f η|) (G i) w
  let c := ∫ η, f η ∂palmLaw
  let m := ∫ η, |f η| ∂palmLaw
  have hL : 0 ≤ (L:ℝ)⁻¹ := inv_nonneg.mpr L.2
  have hG : Monotone G := fun i j hij => by unfold G; gcongr
  have hFP : |F t - F s| ≤ P t - P s := by
    unfold F P
    rw [← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg hL]
    exact mul_le_mul_of_nonneg_left (hinc _ _ (hG hst)) hL
  have hP : P t ≤ P u := by
    have hp := hinc _ _ (hG htu)
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp ((abs_nonneg _).trans hp)) hL
  have hscast : (s:ℝ) ≤ (t:ℝ) := NNReal.coe_le_coe.mpr hst
  have htcast : (t:ℝ) ≤ (u:ℝ) := NNReal.coe_le_coe.mpr htu
  have hdiff : |(t:ℝ)*c-(s:ℝ)*c| ≤ ((u:ℝ)-(s:ℝ))*|c| := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hscast)]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right htcast _) (abs_nonneg _)
  have he : scaledClockError f a L t w =
      (scaledClockError f a L s w + (F t-F s)) - ((t:ℝ)*c-(s:ℝ)*c) := by
    unfold scaledClockError F G c; ring
  have hp : P u - P s = (scaledClockError (fun η => |f η|) a L u w -
      scaledClockError (fun η => |f η|) a L s w) + ((u:ℝ)-(s:ℝ))*m := by
    unfold scaledClockError P G m; ring
  have htri := (abs_sub _ _).trans
    (add_le_add (abs_add_le (scaledClockError f a L s w) (F t - F s)) hdiff)
  rw [← he] at htri
  linarith only [htri, hFP, hP, hp,
    le_abs_self (scaledClockError (fun η => |f η|) a L u w),
    neg_le_abs (scaledClockError (fun η => |f η|) a L s w),
    mul_add ((u:ℝ)-(s:ℝ)) m |c|]

/-- Uniform in compact scaled time, for any deterministic origin at each scale. -/
theorem ginInf_clockL1Averages : ClockL1Averages := by
  intro f hf hi a R ε hε
  classical
  let C := (∫ η, |f η| ∂palmLaw) + |∫ η, f η ∂palmLaw|
  let δ : ℝ≥0 := (ε / (4 * (C+1))).toNNReal
  have hC : 0 ≤ C := add_nonneg (integral_nonneg fun _ => abs_nonneg _) (abs_nonneg _)
  have hdpos : 0 < ε / (4*(C+1)) := by positivity
  have hδ : 0 < δ := Real.toNNReal_pos.mpr hdpos
  have hδC : (δ:ℝ)*C ≤ ε/4 := by
    change ((ε / (4*(C+1))).toNNReal:ℝ) * C ≤ _
    rw [Real.coe_toNNReal _ hdpos.le]
    have h := mul_le_mul_of_nonneg_left (show C ≤ C+1 by linarith) hdpos.le
    have e : ε / (4*(C+1)) * (C+1) = ε/4 := by field_simp
    exact h.trans_eq e
  let J := Nat.floor (R/δ : ℝ≥0) + 2
  let q (k : ℕ) : ℝ≥0 := δ * k
  let Z (L : ℝ≥0) (w : JointPath) :=
    ∑ k ∈ Finset.range J, (|scaledClockError f (a L) L (q k) w| +
      |scaledClockError (fun η => |f η|) (a L) L (q k) w|)
  have hZ0 (L : ℝ≥0) (w : JointPath) : 0 ≤ Z L w :=
    Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hZI (L : ℝ≥0) : Integrable (Z L) root :=
    integrable_finsetSum _ fun k _ =>
      (abs_scaledClockError_integrable hf hi (a L) L (q k)).add
        (abs_scaledClockError_integrable hf.abs hi.abs (a L) L (q k))
  have hEZ : Tendsto (fun L => ∫ w, Z L w ∂root) atTop (𝓝 0) := by
    have he (L : ℝ≥0) : (∫ w, Z L w ∂root) =
        ∑ k ∈ Finset.range J, ((∫ w, |scaledClockError f (a L) L (q k) w| ∂root) +
          (∫ w, |scaledClockError (fun η => |f η|) (a L) L (q k) w| ∂root)) := by
      unfold Z
      have hZ' (k : ℕ) : Integrable (fun w => |scaledClockError f (a L) L (q k) w| +
          |scaledClockError (fun η => |f η|) (a L) L (q k) w|) root :=
        (abs_scaledClockError_integrable hf hi (a L) L (q k)).add
          (abs_scaledClockError_integrable hf.abs hi.abs (a L) L (q k))
      rw [integral_finsetSum (Finset.range J) (fun k _ => hZ' k)]
      apply Finset.sum_congr rfl
      intro k _
      exact integral_add (abs_scaledClockError_integrable hf hi (a L) L (q k))
        (abs_scaledClockError_integrable hf.abs hi.abs (a L) L (q k))
    simp_rw [he]
    have hh := tendsto_finsetSum (Finset.range J) (fun k _ =>
      (tendsto_scaledClockError_L1 hf hi a (q k)).add
        (tendsto_scaledClockError_L1 hf.abs hi.abs a (q k)))
    simpa only [zero_add, Finset.sum_const_zero] using hh
  have hset (L : ℝ≥0) : root {w | ε < |sSup ((fun t : ℝ≥0 =>
        |scaledClockError f (a L) L t w|) '' Icc 0 R) - 0|} ≤ root {w | ε/2 ≤ Z L w} := by
    apply measure_mono_ae
    filter_upwards [path_density_increment_bound hf hi] with w hw
    intro hp
    by_contra hbad
    have hz : Z L w < ε/2 := lt_of_not_ge hbad
    have hpoint (t : ℝ≥0) (ht : t ∈ Icc 0 R) : |scaledClockError f (a L) L t w| ≤ ε := by
      let k := Nat.floor (t/δ : ℝ≥0)
      have hk : k+1 < J := by
        have hle : k ≤ Nat.floor (R/δ : ℝ≥0) := Nat.floor_mono (div_le_div_of_nonneg_right ht.2 bot_le)
        dsimp [J]; omega
      have hl : q k ≤ t := by
        change δ * (k : ℝ≥0) ≤ t
        rw [mul_comm δ]
        apply (le_div_iff₀ hδ).mp
        exact Nat.floor_le (zero_le : (0:ℝ≥0) ≤ t/δ)
      have hu : t ≤ q (k+1) := by
        change t ≤ δ * ((k+1 : ℕ) : ℝ≥0)
        rw [mul_comm δ]
        apply (div_le_iff₀ hδ).mp
        simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (t/δ : ℝ≥0)).le
      have hs := scaled_error_pastGrid_bound (a L) L hl hu w hw
      have hΔ : (q (k+1):ℝ) - (q k:ℝ) = (δ:ℝ) := by
        simp [q, Nat.cast_add]
        ring
      rw [hΔ] at hs
      let z (i : ℕ) := |scaledClockError f (a L) L (q i) w| +
        |scaledClockError (fun η => |f η|) (a L) L (q i) w|
      have hsum : z k + z (k+1) ≤ Z L w := by
        have hh : ({k, k+1} : Finset ℕ) ⊆ Finset.range J := by
          simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_range, hk, (Nat.lt_succ_self k).trans hk]
        simpa [Z, z] using (Finset.sum_le_sum_of_subset_of_nonneg
          (f := z) hh (fun i _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)))
      have hpos := abs_nonneg (scaledClockError f (a L) L (q (k+1)) w)
      change z k + z (k+1) ≤ Z L w at hsum
      unfold z at hsum
      change _ ≤ _ + (δ:ℝ)*C at hs
      linarith only [hs, hsum, hpos, hz, hδC, hε]
    have hs : 0 ≤ sSup ((fun t : ℝ≥0 => |scaledClockError f (a L) L t w|) '' Icc 0 R) ∧
        sSup ((fun t : ℝ≥0 => |scaledClockError f (a L) L t w|) '' Icc 0 R) ≤ ε := by
      have hb : BddAbove ((fun t : ℝ≥0 => |scaledClockError f (a L) L t w|) '' Icc 0 R) :=
        ⟨ε, fun z ⟨t, ht, h⟩ => h ▸ hpoint t ht⟩
      have h0 : (0:ℝ≥0) ∈ Icc 0 R := ⟨le_rfl, bot_le⟩
      exact ⟨(abs_nonneg _).trans (le_csSup hb (mem_image_of_mem _ h0)),
        csSup_le ⟨_, mem_image_of_mem _ h0⟩ fun z ⟨t, ht, h⟩ => h ▸ hpoint t ht⟩
    exact (not_lt_of_ge hs.2) (by simpa only [mem_ofPred_eq, sub_zero, abs_of_nonneg hs.1] using hp)
  have hCheb (L : ℝ≥0) : root {w | ε/2 ≤ Z L w} ≤
      ENNReal.ofReal ((ε/2)⁻¹ * ∫ w, Z L w ∂root) := by
    rw [← ofReal_measureReal (measure_ne_top root _)]
    apply ENNReal.ofReal_le_ofReal
    have H := mul_meas_ge_le_integral_of_nonneg (.of_forall (hZ0 L)) (hZI L) (ε/2)
    rwa [← div_eq_inv_mul, le_div_iff₀ (half_pos hε), mul_comm]
  change Tendsto (fun L => root {w | ε < |sSup ((fun t : ℝ≥0 =>
    |scaledClockError f (a L) L t w|) '' Icc 0 R) - 0|}) atTop (𝓝 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hEZ.const_mul ((ε/2)⁻¹)))
    (fun _ => bot_le) (fun L => (hset L).trans (hCheb L))

end Clock

open private Ginibre.Fluct.T3.anyLarge Ginibre.Fluct.T3.mem_anyLarge
  Ginibre.Fluct.T3.anyLarge_measurable Ginibre.Fluct.T3.first_large_sum
  Ginibre.Fluct.T3.tendsto_rare_set_integral from Ginibre.Fluct.T3DDSLevy

section TerminalArray

/-- Subdivide a continuous martingale row, extending the grid constantly
once it reaches its deterministic terminal time. -/
def terminalGrid (T : ℝ≥0) (m k : ℕ) : ℝ≥0 :=
  T * ((min k (m+1) : ℕ) / (m+1 : ℝ≥0))

theorem terminalGrid_mono (T : ℝ≥0) (m : ℕ) : Monotone (terminalGrid T m) := by
  intro i j hij
  unfold terminalGrid
  gcongr

@[simp] theorem terminalGrid_zero (T : ℝ≥0) (m : ℕ) : terminalGrid T m 0 = 0 := by
  simp [terminalGrid]

@[simp] theorem terminalGrid_end (T : ℝ≥0) (m : ℕ) : terminalGrid T m (m+1) = T := by
  have h : (m:ℝ≥0) + 1 ≠ 0 := by positivity
  simp [terminalGrid, h]

private theorem terminalGrid_le (T : ℝ≥0) (m k : ℕ) : terminalGrid T m k ≤ T := by
  calc
    terminalGrid T m k = terminalGrid T m (min k (m+1)) := by simp [terminalGrid]
    _ ≤ terminalGrid T m (m+1) := terminalGrid_mono T m (min_le_right _ _)
    _ = T := terminalGrid_end T m

private theorem terminalGrid_gap (T : ℝ≥0) {m k : ℕ} (hk : k < m+1) :
    dist (terminalGrid T m (k+1)) (terminalGrid T m k) = (T:ℝ) / (m+1) := by
  have hm := terminalGrid_mono T m (Nat.le_succ k)
  have h0 : 0 ≤ (terminalGrid T m (k+1) : ℝ) - (terminalGrid T m k : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast hm)
  rw [NNReal.dist_eq, abs_of_nonneg h0]
  simp only [terminalGrid, min_eq_left (Nat.succ_le_of_lt hk), min_eq_left (Nat.le_of_lt hk),
    NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_one, Nat.cast_succ]
  ring

/-- The pathwise modulus estimate for vanishing deterministic meshes. -/
theorem terminalGrid_increments_eventually_small {z : ℝ≥0 → ℝ} (hz : Continuous z)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ k < m+1,
      |z (terminalGrid T m (k+1)) - z (terminalGrid T m k)| ≤ ε := by
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hz.continuousOn : UniformContinuousOn z (Icc 0 T))
    ε hε
  have hmsh : Tendsto (fun m : ℕ => (T:ℝ)/(m+1)) atTop (𝓝 0) := by
    simpa only [one_div, one_mul, div_eq_mul_inv, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T:ℝ)
  filter_upwards [hmsh.eventually (gt_mem_nhds hδ)] with m hm k hk
  have h := hmod _ ⟨bot_le, terminalGrid_le _ _ _⟩ _ ⟨bot_le, terminalGrid_le _ _ _⟩
    ((terminalGrid_gap T hk).trans_lt hm)
  exact le_of_lt (by simpa only [Real.dist_eq] using h)

def gridIncrement {Ω : Type} (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (m k : ℕ) : Ω → ℝ :=
  fun w => Z (terminalGrid T m (k+1)) w - Z (terminalGrid T m k) w

def sampledFiltration {Ω : Type} {m₀ : MeasurableSpace Ω}
    (F : Filtration ℝ≥0 m₀) (T : ℝ≥0) (m : ℕ) : Filtration ℕ m₀ :=
  ⟨fun k => F (terminalGrid T m k), fun _ _ h => F.mono (terminalGrid_mono T m h),
    fun _ => F.le _⟩

private theorem grid_rows_martingale {Ω : Type} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m₀}
    {Z : ℝ≥0 → Ω → ℝ} (hZ : Martingale Z F μ)
    (hI : ∀ r, MemLp (Z r) 2 μ) (T : ℝ≥0) (m k : ℕ) :
    Measurable[sampledFiltration F T m (k+1)] (gridIncrement Z T m k) ∧
    MemLp (gridIncrement Z T m k) 2 μ ∧
    μ[gridIncrement Z T m k | sampledFiltration F T m k] =ᵐ[μ] 0 := by
  let s := terminalGrid T m k
  let t := terminalGrid T m (k+1)
  have hst : s ≤ t := terminalGrid_mono T m (Nat.le_succ k)
  have hs := hZ.stronglyMeasurable s
  refine ⟨(hZ.stronglyMeasurable t).measurable.sub (hs.measurable.mono (F.mono hst) le_rfl),
    (hI t).sub (hI s), ?_⟩
  change μ[Z t - Z s | F s] =ᵐ[μ] 0
  filter_upwards [condExp_sub (hZ.integrable t) (hZ.integrable s) (F s), hZ.condExp_ae_eq hst,
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (F.le s) hs (hZ.integrable s))]
    with w hdiff ht hs'
  simp only [hdiff, Pi.sub_apply, ht, hs', sub_self, Pi.zero_apply]

private theorem gridIncrement_sum {Ω : Type} (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (m : ℕ) (w : Ω) :
    ∑ k ∈ Finset.range (m+1), gridIncrement Z T m k w = Z T w - Z 0 w := by
  have h (n : ℕ) : (∑ k ∈ Finset.range n, gridIncrement Z T m k w) =
      Z (terminalGrid T m n) w - Z (terminalGrid T m 0) w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [gridIncrement]
      ring
  simpa using h (m+1)

private theorem inProb_of_approx {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℕ → Ω → ℝ} {v : ℝ}
    (h : InProb μ atTop g v)
    (he : ∀ n, μ {w | (1 : ℝ)/(n+1) < |f n w - g n w|} ≤
      ENNReal.ofReal (1 / (n+1 : ℝ))) : InProb μ atTop f v := by
  intro ε hε
  have hT := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hu : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n+1:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hT
  have hh := (hu.add (h (ε/2) (half_pos hε)))
  simp only [zero_add] at hh
  apply tendsto_const_nhds.squeeze' hh (.of_forall fun _ => bot_le)
  filter_upwards [hT.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have hsub : {w | ε < |f n w-v|} ⊆
      {w | (1:ℝ)/(n+1) < |f n w-g n w|} ∪ {w | ε/2 < |g n w-v|} := by
    intro w hw
    by_contra hh'
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hh'
    have htri := abs_sub_le (f n w) (g n w) v
    change ε < _ at hw
    linarith only [hw, hh'.1, hh'.2, hn, htri]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (he n) le_rfl))

private theorem tailEnergy_antitone {Ω : Type} (a : Ω → ℝ) {η ε : ℝ} (h : η ≤ ε)
    (w : Ω) : MartingaleArray.tailEnergy ε a w ≤ MartingaleArray.tailEnergy η a w := by
  unfold MartingaleArray.tailEnergy
  by_cases hw : ε < |a w|
  · simp [hw, h.trans_lt hw]
  · by_cases hl : η < |a w| <;> simp [hw, hl, sq_nonneg]

/-- Choose the time grid separately for each continuous martingale. Once
the within-row compensator approximation and Lindeberg limits are verified,
the scalar array CLT gives the terminal limit, including zero variance. -/
theorem continuous_terminal_clt_of_mesh {Ω : Type} {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℕ → Filtration ℝ≥0 m₀) (Z : ℕ → ℝ≥0 → Ω → ℝ) (T : ℕ → ℝ≥0)
    (B : ℕ → Ω → ℝ) (v : ℝ) (hv : 0 ≤ v)
    (hZ : ∀ n, Martingale (Z n) (F n) μ)
    (hI : ∀ n r, MemLp (Z n r) 2 μ)
    (hB : InProb μ atTop B v)
    (hvar : ∀ n, InProb μ atTop (fun m w =>
      (∑ k ∈ Finset.range (m+1),
        (μ[(fun x => (gridIncrement (Z n) (T n) m k x)^2) | sampledFiltration (F n) (T n) m k]) w)
      - B n w) 0)
    (hL : ∀ n ε, 0 < ε → Tendsto (fun m =>
      ∑ k ∈ Finset.range (m+1), ∫ w,
        MartingaleArray.tailEnergy ε (gridIncrement (Z n) (T n) m k) w ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) (fun w => Z n (T n) w-Z n 0 w))
      atTop (𝓝 (⟨gaussianReal 0 v.toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  classical
  let δ (n : ℕ) : ℝ := 1 / (n+1)
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hex (n : ℕ) : ∃ m : ℕ,
      (μ {w | δ n < |(∑ k ∈ Finset.range (m+1),
        (μ[(fun x => (gridIncrement (Z n) (T n) m k x)^2) | sampledFiltration (F n) (T n) m k]) w)
        - B n w|} ≤ ENNReal.ofReal (δ n)) ∧
      (∑ k ∈ Finset.range (m+1), ∫ w,
        MartingaleArray.tailEnergy (δ n) (gridIncrement (Z n) (T n) m k) w ∂μ) ≤ δ n := by
    have hV := (hvar n (δ n) (hδ n)).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (hδ n)))
    have hQ := (hL n (δ n) (hδ n)).eventually (gt_mem_nhds (hδ n))
    obtain ⟨m, hm, hℓ⟩ := (hV.and hQ).exists
    refine ⟨m, ?_, le_of_lt hℓ⟩
    simpa only [sub_zero] using hm.le
  choose j hj using hex
  let G (n : ℕ) := sampledFiltration (F n) (T n) (j n)
  let a (n : ℕ) := gridIncrement (Z n) (T n) (j n)
  have ha (n k : ℕ) : Measurable[G n (k+1)] (a n k) ∧ MemLp (a n k) 2 μ ∧
      μ[a n k | G n k] =ᵐ[μ] 0 :=
    grid_rows_martingale (hZ n) (hI n) (T n) (j n) k
  have hv' : InProb μ atTop (fun n w => ∑ k ∈ Finset.range (j n+1),
      (μ[(fun x => (a n k x)^2) | G n k]) w) v :=
    inProb_of_approx hB (fun n => (hj n).1)
  have hL' (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n =>
      ∑ k ∈ Finset.range (j n+1), ∫ w, MartingaleArray.tailEnergy ε (a n k) w ∂μ) atTop (𝓝 0) := by
    have hh : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_const_nhds.squeeze' hh
      (.of_forall fun _ => Finset.sum_nonneg fun _ _ =>
        integral_nonneg (MartingaleArray.tailEnergy_nonneg ε _)) ?_
    filter_upwards [hh.eventually (gt_mem_nhds hε)] with n hn
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (hj n).2
    have hma := (ha n k).1.mono ((G n).le _) le_rfl
    apply integral_mono (MartingaleArray.tailEnergy_integrable μ hma (ha n k).2.1 ε)
      (MartingaleArray.tailEnergy_integrable μ hma (ha n k).2.1 (δ n))
    exact tailEnergy_antitone _ hn.le
  have h := @Ginibre.Fluct.martingaleArrayCLT Ω m₀ μ inferInstance G (fun n => j n+1) a v hv ha hv' hL'
  refine h.congr fun n => ?_
  exact congrArg (ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω))
    (funext (gridIncrement_sum (Z n) (T n) (j n)))

/-- The compensator determines the integrated second moment on every past event. -/
theorem continuous_compensator_increment {Ω : Type} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m₀}
    {Z C : ℝ≥0 → Ω → ℝ} (hZ : Martingale Z F μ)
    (hZ2 : ∀ u, MemLp (Z u) 2 μ)
    (hComp : Martingale (fun u w => (Z u w)^2 - C u w) F μ)
    (hCi : ∀ u, Integrable (C u) μ) {s t : ℝ≥0} (hst : s ≤ t) {U : Set Ω}
    (hU : MeasurableSet[F s] U) :
    (∫ w in U, (Z t w-Z s w)^2 ∂μ) = ∫ w in U, C t w-C s w ∂μ := by
  have hAmb := F.le s U hU
  have hprod : Integrable (Z s * Z t) μ := (hZ2 s).integrable_mul (hZ2 t)
  have hz := hZ.condExp_ae_eq hst
  have hCross : (∫ w in U, Z s w * Z t w ∂μ) = ∫ w in U, (Z s w)^2 ∂μ := by
    change (∫ w in U, (Z s * Z t) w ∂μ) = _
    rw [← setIntegral_condExp (F.le s) hprod hU]
    apply setIntegral_congr_ae hAmb
    filter_upwards [condExp_mul_of_stronglyMeasurable_left
      (hZ.stronglyMeasurable s) hprod (hZ.integrable t), hz] with w hw hwt _
    rw [hw, Pi.mul_apply, hwt, pow_two]
  have hCompE := (hComp.setIntegral_eq hst hU).symm
  change (∫ w in U, (Z t w)^2-C t w ∂μ) =
    ∫ w in U, (Z s w)^2-C s w ∂μ at hCompE
  have hsi := (hZ2 s).integrable_sq.integrableOn (s := U)
  have hti := (hZ2 t).integrable_sq.integrableOn (s := U)
  rw [integral_sub hti (hCi t).integrableOn, integral_sub hsi (hCi s).integrableOn] at hCompE
  have he : (fun w => (Z t w-Z s w)^2) =
      (fun w => ((Z t w)^2 - 2 * (Z s w * Z t w)) + (Z s w)^2) := by
    funext w
    ring
  have hProd2 : IntegrableOn (fun w => 2 * (Z s w * Z t w)) U μ :=
    hprod.integrableOn.const_mul 2
  have hDiff : IntegrableOn (fun w => (Z t w)^2 - 2 * (Z s w * Z t w)) U μ := hti.sub hProd2
  rw [he, integral_add hDiff hsi,
    integral_sub hti hProd2, integral_const_mul, hCross,
    integral_sub (hCi t).integrableOn (hCi s).integrableOn]
  linarith only [hCompE]



private def clockMass {Ω : Type} (C : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (w : Ω) : ℝ :=
  C T w - C 0 w

/-- Lindeberg at a fine mesh of a fixed continuous row. The first large increment
is dominated by the squared path maximum. Later terms are paid from the
remaining integrable bracket on the past-measurable event of an earlier exceedance. -/
theorem continuous_grid_lindeberg {Ω : Type} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m₀}
    {Z C : ℝ≥0 → Ω → ℝ} (hZ : Martingale Z F μ) (hZ2 : ∀ u, MemLp (Z u) 2 μ)
    (hCont : ∀ w, Continuous (fun u => Z u w))
    (hComp : Martingale (fun u w => (Z u w)^2 - C u w) F μ)
    (hCi : ∀ u, Integrable (C u) μ) (hCm : ∀ᵐ w ∂μ, Monotone (fun u => C u w))
    (T : ℝ≥0) {D : Ω → ℝ} (hD : Integrable D μ)
    (hDom : ∀ᵐ w ∂μ, ∀ s t : ℝ≥0, s ≤ T → t ≤ T → (Z t w - Z s w)^2 ≤ D w)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m => ∑ k ∈ Finset.range (m+1), ∫ w,
      MartingaleArray.tailEnergy ε (gridIncrement Z T m k) w ∂μ) atTop (𝓝 0) := by
  classical
  let a (m : ℕ) := gridIncrement Z T m
  let δ (m : ℕ) := gridIncrement C T m
  let S (m k : ℕ) := Ginibre.Fluct.T3.anyLarge (a m) ε k
  have hRare (w : Ω) : ∀ᶠ m in atTop, w ∉ S m (m+1) := by
    filter_upwards [terminalGrid_increments_eventually_small (hCont w) T hε] with m hm
    intro h
    obtain ⟨k, hk, hw⟩ := Ginibre.Fluct.T3.mem_anyLarge.mp h
    exact (not_lt_of_ge (hm k hk)) hw
  have hPast (m k : ℕ) : MeasurableSet[sampledFiltration F T m k] (S m k) :=
    Ginibre.Fluct.T3.anyLarge_measurable (sampledFiltration F T m)
      (fun l => (grid_rows_martingale hZ hZ2 T m l).1) ε k
  have hMe (m k : ℕ) : MeasurableSet (S m k) := (sampledFiltration F T m).le k _ (hPast m k)
  have hLimit := Ginibre.Fluct.T3.tendsto_rare_set_integral (fun m => S m (m+1)) (fun m => hMe m (m+1))
    hRare (hD.add ((hCi T).sub (hCi 0)))
  refine tendsto_const_nhds.squeeze hLimit
    (fun m => Finset.sum_nonneg fun _ _ =>
      integral_nonneg (MartingaleArray.tailEnergy_nonneg ε _)) ?_
  intro m
  let U (k : ℕ) : Set Ω := {w | ε < |a m k w|}
  let f (k : ℕ) (w : Ω) := (a m k w)^2
  have ha (k : ℕ) := grid_rows_martingale hZ hZ2 T m k
  have hU (k : ℕ) : MeasurableSet (U k) :=
    measurableSet_lt measurable_const (((ha k).1.mono ((sampledFiltration F T m).le _) le_rfl).abs)
  have hi (k : ℕ) : Integrable (f k) μ := (ha k).2.1.integrable_sq
  have hd (k : ℕ) : Integrable (δ m k) μ := (hCi _).sub (hCi _)
  have hA (k : ℕ) : (∫ w in S m k, f k w ∂μ) = ∫ w in S m k, δ m k w ∂μ :=
    continuous_compensator_increment hZ hZ2 hComp hCi
      (terminalGrid_mono T m (Nat.le_succ k)) (hPast m k)
  have hbound (k : ℕ) :
      (∫ w, MartingaleArray.tailEnergy ε (a m k) w ∂μ) ≤
        (∫ w, (U k \ S m k).indicator (f k) w ∂μ) +
          ∫ w, (S m k).indicator (δ m k) w ∂μ := by
    rw [integral_indicator (hMe m k), ← hA k, ← integral_indicator (hMe m k),
      ← integral_add ((hi k).indicator ((hU k).diff (hMe m k)))
        ((hi k).indicator (hMe m k))]
    apply integral_mono ((hi k).indicator (hU k))
      (((hi k).indicator ((hU k).diff (hMe m k))).add ((hi k).indicator (hMe m k)))
    intro w
    change (U k).indicator (f k) w ≤
      (U k \ S m k).indicator (f k) w + (S m k).indicator (f k) w
    by_cases hs : w ∈ S m k <;> by_cases hu : w ∈ U k <;> simp [hs, hu, f, sq_nonneg]
  apply (Finset.sum_le_sum fun k (_ : k ∈ Finset.range (m+1)) => hbound k).trans
  change _ ≤ (∫ w in S m (m+1), D w + clockMass C T w ∂μ)
  rw [← integral_indicator (hMe m (m+1)), Finset.sum_add_distrib,
    ← integral_finsetSum (Finset.range (m+1)) (fun k _ => (hi k).indicator ((hU k).diff (hMe m k))),
    ← integral_finsetSum (Finset.range (m+1)) (fun k _ => (hd k).indicator (hMe m k)),
    ← integral_add
      (integrable_finsetSum _ fun k _ => (hi k).indicator ((hU k).diff (hMe m k)))
      (integrable_finsetSum _ fun k _ => (hd k).indicator (hMe m k))]
  apply integral_mono_ae
    ((integrable_finsetSum _ fun k _ => (hi k).indicator ((hU k).diff (hMe m k))).add
       (integrable_finsetSum _ fun k _ => (hd k).indicator (hMe m k)))
    ((hD.add ((hCi T).sub (hCi 0))).indicator (hMe m (m+1)))
  filter_upwards [hCm, hDom] with w hw hD'
  have hfirst := Ginibre.Fluct.T3.first_large_sum (a m) ε (m+1) w (D w)
    (fun k _ => hD' _ _ (terminalGrid_le _ _ _) (terminalGrid_le _ _ _))
  have hrem : (∑ k ∈ Finset.range (m+1), (S m k).indicator (δ m k) w) ≤
      (S m (m+1)).indicator (clockMass C T) w := by
    by_cases hb : w ∈ S m (m+1)
    · have heq : clockMass C T w = ∑ k ∈ Finset.range (m+1), δ m k w :=
        (gridIncrement_sum C T m w).symm
      rw [indicator_of_mem hb, heq]
      apply Finset.sum_le_sum
      intro k hk
      by_cases h : w ∈ S m k
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]
        exact sub_nonneg.mpr (hw (terminalGrid_mono T m (Nat.le_succ k)))
    · rw [indicator_of_notMem hb, Finset.sum_eq_zero]
      intro k hk
      apply indicator_of_notMem
      intro hs
      obtain ⟨j, hj, he⟩ := Ginibre.Fluct.T3.mem_anyLarge.mp hs
      exact hb (Ginibre.Fluct.T3.mem_anyLarge.mpr ⟨j, hj.trans (Finset.mem_range.mp hk), he⟩)
  have he : (S m (m+1)).indicator (fun w => D w + clockMass C T w) w =
      (S m (m+1)).indicator D w + (S m (m+1)).indicator (clockMass C T) w := by
    by_cases hb : w ∈ S m (m+1) <;> simp [hb]
  change _ ≤ (S m (m+1)).indicator (fun w => D w + clockMass C T w) w
  rw [he]
  exact add_le_add hfirst hrem


private theorem centered_grid_sq_sum {Ω : Type} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : Filtration ℕ m₀)
    {D : ℕ → Ω → ℝ} (hI : ∀ i, MemLp (D i) 2 μ)
    (hM : ∀ i, Measurable[F (i+1)] (D i)) (hZ : ∀ i, μ[D i | F i] =ᵐ[μ] 0)
    (n : ℕ) :
    (∫ w, (∑ i ∈ Finset.range n, D i w)^2 ∂μ) =
      ∑ i ∈ Finset.range n, ∫ w, (D i w)^2 ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let S : Ω → ℝ := fun w => ∑ i ∈ Finset.range n, D i w
    have hS : MemLp S 2 μ := memLp_finsetSum _ fun i _ => hI i
    have hSm : Measurable[F n] S := by
      apply Finset.measurable_sum
      intro i hi
      exact (hM i).mono (F.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) le_rfl
    have hIprod : Integrable (S * D n) μ := hS.integrable_mul (hI n)
    have hzero : ∫ w, S w * D n w ∂μ = 0 := by
      change ∫ w, (S * D n) w ∂μ = _
      rw [← integral_condExp (F.le n)]
      apply integral_eq_zero_of_ae
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hSm.stronglyMeasurable hIprod
        ((hI n).integrable (by norm_num)), hZ n] with w hw hz
      rw [hw, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
    have he : (fun w => (∑ i ∈ Finset.range (n+1), D i w)^2) =
        (fun w => ((S w)^2 + (D n w)^2) + 2*(S w * D n w)) := by
      funext w
      rw [Finset.sum_range_succ]
      change (S w+D n w)^2 = _
      ring
    have hAdd : Integrable (fun w => (S w)^2 + (D n w)^2) μ :=
      hS.integrable_sq.add (hI n).integrable_sq
    have hMul : Integrable (fun w => 2*(S w * D n w)) μ := hIprod.const_mul 2
    rw [he, integral_add hAdd hMul,
      integral_add hS.integrable_sq (hI n).integrable_sq, integral_const_mul, hzero, mul_zero,
      add_zero, Finset.sum_range_succ]
    exact congrArg (· + ∫ w, (D n w)^2 ∂μ) ih

private theorem integral_abs_le_sqrt_sq {Ω : Type} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ w, |f w| ∂μ) ≤ Real.sqrt (∫ w, (f w)^2 ∂μ) := by
  let x := hf.abs.toLp _
  let y : Lp ℝ 2 μ := (memLp_const (p := 2) (μ := μ) (1:ℝ)).toLp _
  have hx : x =ᵐ[μ] (fun w => |f w|) := hf.abs.coeFn_toLp
  have hy : y =ᵐ[μ] (fun _ => (1:ℝ)) := MemLp.coeFn_toLp _
  have hxy : inner ℝ y x = ∫ w, |f w| ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx, hy] with w hw h1
    simp only [Real.inner_apply, hw, h1, one_mul]
  have hy1 : ‖y‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      _ = ∫ _ : Ω, (1:ℝ) ∂μ := integral_congr_ae
        (hy.mono fun _ hw => by simp only [Real.inner_apply, hw, mul_one])
      _ = 1^2 := by simp
  have hxx : ‖x‖^2 = ∫ w, (f w)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hx.mono fun _ hw => by simp only [Real.inner_apply, hw, ← pow_two, sq_abs])
  rw [← hxx, Real.sqrt_sq (norm_nonneg _), ← hxy]
  simpa only [hy1, one_mul] using real_inner_le_norm y x

/-- Conditional time steps approximate a continuous increasing integrable
clock. Per-step clipping produces square-integrable centered differences
and bounds the remaining error by the clock mass on the rare large-step event. -/
theorem predictable_grid_clock_L1 {Ω : Type} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : Filtration ℝ≥0 m₀)
    (C : ℝ≥0 → Ω → ℝ) (hC : ∀ t, Measurable[F t] (C t))
    (hCi : ∀ t, Integrable (C t) μ) (hCm : ∀ᵐ w ∂μ, Monotone (fun t => C t w))
    (hCc : ∀ w, Continuous (fun t => C t w)) (T : ℝ≥0) :
    Tendsto (fun m => ∫ w, |(∑ k ∈ Finset.range (m+1),
      (μ[gridIncrement C T m k | sampledFiltration F T m k]) w) - clockMass C T w| ∂μ)
      atTop (𝓝 0) := by
  classical
  let G := sampledFiltration F T
  let Δ := gridIncrement C T
  let U (w : Ω) := clockMass C T w
  have hU : Integrable U μ := (hCi T).sub (hCi 0)
  have hΔ (m k : ℕ) : Integrable (Δ m k) μ := (hCi _).sub (hCi _)
  have hΔm (m k : ℕ) : Measurable[G m (k+1)] (Δ m k) :=
    (hC _).sub ((hC _).mono (F.mono (terminalGrid_mono T m (Nat.le_succ k))) le_rfl)
  have hΔ0 : ∀ᵐ w ∂μ, ∀ m k, 0 ≤ Δ m k w :=
    hCm.mono fun _ hw m k => sub_nonneg.mpr (hw (terminalGrid_mono T m (Nat.le_succ k)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let b : ℝ := ε^2/(16 * (|∫ w, U w ∂μ|+1))
  have hb : 0 < b := by unfold b; positivity
  let H (m k : ℕ) (w : Ω) := min (Δ m k w) b
  let D (m k : ℕ) : Ω → ℝ := H m k - μ[H m k | G m k]
  let V (m : ℕ) (w : Ω) := ∑ k ∈ Finset.range (m+1), (Δ m k w - H m k w)
  have hH (m k : ℕ) : MemLp (H m k) 2 μ := by
    have hMe : Measurable (H m k) := ((hΔm m k).mono ((G m).le _) le_rfl).min measurable_const
    apply MemLp.of_bound hMe.aestronglyMeasurable b
    filter_upwards [hΔ0] with w hw
    exact (abs_of_nonneg (le_min (hw m k) hb.le)).trans_le (min_le_right _ _)
  have hHi (m k : ℕ) := (hH m k).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hDL (m k : ℕ) : MemLp (D m k) 2 μ := (hH m k).sub ((hH m k).condExp one_le_two)
  have hDi (m k : ℕ) := (hDL m k).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hDm (m k : ℕ) : Measurable[G m (k+1)] (D m k) :=
    ((hΔm m k).min measurable_const).sub (stronglyMeasurable_condExp.measurable.mono
      ((G m).mono (Nat.le_succ k)) le_rfl)
  have hDZ (m k : ℕ) : μ[D m k | G m k] =ᵐ[μ] 0 := by
    unfold D
    filter_upwards [condExp_sub (hHi m k)
      (integrable_condExp (μ := μ) (m := G m k) (f := H m k)) (G m k)]
      with w hw
    rw [hw, condExp_of_stronglyMeasurable ((G m).le k) stronglyMeasurable_condExp integrable_condExp,
      Pi.sub_apply, sub_self, Pi.zero_apply]
  have hDiSq (m k : ℕ) : (∫ w, (D m k w)^2 ∂μ) ≤ ∫ w, (H m k w)^2 ∂μ := by
    let p := μ[H m k | G m k]
    have hP : MemLp p 2 μ := (hH m k).condExp one_le_two
    have hPD : Integrable (p * D m k) μ := hP.integrable_mul (hDL m k)
    have hzero : ∫ w, p w * D m k w ∂μ = 0 := by
      change ∫ w, (p * D m k) w ∂μ = _
      rw [← integral_condExp ((G m).le k)]
      apply integral_eq_zero_of_ae
      filter_upwards [condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
        hPD (hDi m k), hDZ m k] with w h₁ h₂
      rw [h₁, Pi.mul_apply, h₂, Pi.zero_apply, mul_zero]
    have he : (fun w => (H m k w)^2) = (fun w => ((D m k w)^2+(p w)^2)+2*(p w*D m k w)) := by
      funext w
      simp only [D, Pi.sub_apply, p]
      ring
    have hAdd : Integrable (fun w => (D m k w)^2+(p w)^2) μ :=
      (hDL m k).integrable_sq.add hP.integrable_sq
    have hMul : Integrable (fun w => 2*(p w*D m k w)) μ := hPD.const_mul 2
    rw [he, integral_add hAdd hMul,
      integral_add (hDL m k).integrable_sq hP.integrable_sq, integral_const_mul, hzero,
      mul_zero, add_zero]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  have hsq (m : ℕ) : (∫ w, (∑ k ∈ Finset.range (m+1), D m k w)^2 ∂μ) ≤
      b * ∫ w, U w ∂μ := by
    rw [centered_grid_sq_sum (G m) (hDL m) (hDm m) (hDZ m)]
    refine (Finset.sum_le_sum fun k _ => hDiSq m k).trans ?_
    rw [← integral_finsetSum (Finset.range (m+1)) (fun k _ => (hH m k).integrable_sq),
      ← integral_const_mul]
    apply integral_mono_ae (integrable_finsetSum _ fun k _ => (hH m k).integrable_sq)
      (hU.const_mul b)
    filter_upwards [hΔ0] with w hw
    have he : U w = ∑ k ∈ Finset.range (m+1), Δ m k w := (gridIncrement_sum C T m w).symm
    calc
      _ ≤ ∑ k ∈ Finset.range (m+1), b * Δ m k w := by
        apply Finset.sum_le_sum
        intro k _
        have h0 : 0 ≤ H m k w := le_min (hw m k) hb.le
        calc
          _ ≤ b * H m k w := by
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right (min_le_right _ _) h0
          _ ≤ _ := mul_le_mul_of_nonneg_left (min_le_left _ _) hb.le
      _ = _ := by rw [he, Finset.mul_sum]
  have hSmall (m : ℕ) : (∫ w, |∑ k ∈ Finset.range (m+1), D m k w| ∂μ) ≤ ε/4 := by
    have hi : MemLp (fun w => ∑ k ∈ Finset.range (m+1), D m k w) 2 μ :=
      memLp_finsetSum _ fun k _ => hDL m k
    refine (integral_abs_le_sqrt_sq hi).trans ((Real.sqrt_le_sqrt (hsq m)).trans ?_)
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    unfold b
    have hden : 0 < 16*(|∫ w, U w ∂μ|+1) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have hh := mul_le_mul_of_nonneg_left
      (show (∫ w, U w ∂μ) ≤ |∫ w, U w ∂μ|+1 by linarith [le_abs_self (∫ w, U w ∂μ)])
      (sq_nonneg ε)
    nlinarith only [hh]
  have hV (m : ℕ) : Integrable (V m) μ :=
    integrable_finsetSum _ fun k _ => (hΔ m k).sub (hHi m k)
  have hVlim : Tendsto (fun m => ∫ w, V m w ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence U (fun m => (hV m).aestronglyMeasurable)
      hU (fun m => ?_) (.of_forall fun w => ?_)
    · filter_upwards [hΔ0] with w hw
      have heq : U w = ∑ k ∈ Finset.range (m+1), Δ m k w :=
        (gridIncrement_sum C T m w).symm
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => sub_nonneg.mpr (min_le_left _ _)),
        heq]
      exact Finset.sum_le_sum fun k _ => sub_le_self _ (le_min (hw m k) hb.le)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [terminalGrid_increments_eventually_small (hCc w) T hb] with m hm
      have h : V m w = 0 := Finset.sum_eq_zero fun k hk => sub_eq_zero.mpr
        (min_eq_left ((le_abs_self (Δ m k w)).trans (hm k (Finset.mem_range.mp hk)))).symm
      exact h.symm
  filter_upwards [hVlim.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with m hm
  let R (k : ℕ) : Ω → ℝ := Δ m k-H m k
  let p (k : ℕ) := μ[R k | G m k]
  have hR (k : ℕ) : Integrable (R k) μ := (hΔ m k).sub (hHi m k)
  have hp (k : ℕ) : Integrable (p k) μ := integrable_condExp
  have hLp := integrable_finsetSum (Finset.range (m+1)) (fun k _ => hp k)
  let Z (w : Ω) := ∑ k ∈ Finset.range (m+1), D m k w
  have hZ : Integrable Z μ := integrable_finsetSum _ fun k _ => hDi m k
  have hpose : ∀ᵐ w ∂μ, ∀ k, 0 ≤ p k w :=
    ae_all_iff.mpr fun k => condExp_nonneg (.of_forall fun _ => sub_nonneg.mpr (min_le_left _ _))
  have heq (k : ℕ) : μ[Δ m k | G m k] =ᵐ[μ] (fun w => p k w + μ[H m k | G m k] w) :=
    calc
      _ =ᵐ[μ] μ[R k + H m k | G m k] := condExp_congr_ae (.of_forall fun w => by simp [R])
      _ =ᵐ[μ] _ := condExp_add (hR k) (hHi m k) (G m k)
  have hLHS : Integrable (fun w => (∑ k ∈ Finset.range (m+1), (μ[Δ m k | G m k]) w)-U w) μ :=
    (integrable_finsetSum (Finset.range (m+1)) fun k _ =>
      (integrable_condExp (m := G m k) (f := Δ m k))).sub hU
  have hmBound : (∫ w, |(∑ k ∈ Finset.range (m+1), (μ[Δ m k | G m k]) w)-U w| ∂μ) ≤
      (∫ w, |Z w| ∂μ) + 2 * ∫ w, V m w ∂μ := by
    calc
      _ ≤ ∫ w, |Z w| + (∑ k ∈ Finset.range (m+1), p k w) + V m w ∂μ := by
        apply integral_mono_ae hLHS.abs ((hZ.abs.add hLp).add (hV m))
        filter_upwards [ae_all_iff.mpr heq, hpose] with w hw hp'
        have hId : (∑ k ∈ Finset.range (m+1), (μ[Δ m k | G m k]) w)-U w =
            ((∑ k ∈ Finset.range (m+1), p k w)-V m w)-Z w := by
          have heq' : U w = ∑ k ∈ Finset.range (m+1), Δ m k w :=
            (gridIncrement_sum C T m w).symm
          rw [heq']
          simp only [hw, V, Z, D, Pi.sub_apply, Finset.sum_sub_distrib,
            Finset.sum_add_distrib]
          ring
        change |(∑ k ∈ Finset.range (m+1), (μ[Δ m k | G m k]) w)-U w| ≤ _
        rw [hId]
        have hv0 : 0 ≤ V m w := Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (min_le_left _ _)
        have hp0 : 0 ≤ ∑ k ∈ Finset.range (m+1), p k w := Finset.sum_nonneg fun k _ => hp' k
        change _ ≤ |Z w| + (∑ k ∈ Finset.range (m+1), p k w) + V m w
        have hh := abs_sub (∑ k ∈ Finset.range (m+1), p k w) (V m w)
        have ht := abs_sub ((∑ k ∈ Finset.range (m+1), p k w)-V m w) (Z w)
        rw [abs_of_nonneg hp0, abs_of_nonneg hv0] at hh
        linarith only [hh, ht]
      _ = _ := by
        have hs : (∫ w, ∑ k ∈ Finset.range (m+1), p k w ∂μ) = ∫ w, V m w ∂μ := by
          rw [integral_finsetSum (Finset.range (m+1)) (fun k _ => hp k)]
          simp_rw [p, integral_condExp ((G m).le _)]
          exact (integral_finsetSum (Finset.range (m+1)) (fun k _ => hR k)).symm
        have hAdd : Integrable (fun w => |Z w| + ∑ k ∈ Finset.range (m+1), p k w) μ :=
          hZ.abs.add hLp
        rw [integral_add hAdd (hV m), integral_add hZ.abs hLp, hs]
        ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact hmBound.trans_lt (by linarith only [hSmall m, hm, hε])


open private Ginibre.Fluct.RelativePathVersions.intervalPoint
  Ginibre.Fluct.RelativePathVersions.intervalPoint_mem
  Ginibre.Fluct.RelativePathVersions.intervalPoint_dense
  Ginibre.Fluct.RelativePathVersions.peak_nonneg
  Ginibre.Fluct.RelativePathVersions.abs_le_peak Ginibre.Fluct.RelativePathVersions.peak_le
  Ginibre.Fluct.RelativePathVersions.peak_memLp from Ginibre.Fluct.RelativePathVersions

/-- L¹ domination of squared path increments on a fixed compact time interval,
obtained by the discrete L² maximal inequality and dyadic approximation. -/
theorem continuous_row_dominator {Ω : Type} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m₀}
    {Z : ℝ≥0 → Ω → ℝ} (hZ : Martingale Z F μ) (hZ2 : ∀ t, MemLp (Z t) 2 μ)
    (hCont : ∀ w, Continuous (fun t => Z t w)) (T : ℝ≥0) :
    ∃ D : Ω → ℝ, Integrable D μ ∧
      ∀ᵐ w ∂μ, ∀ s t : ℝ≥0, s ≤ T → t ≤ T → (Z t w - Z s w)^2 ≤ D w := by
  let p := Ginibre.Fluct.RelativePathVersions.intervalPoint 0 T
  let q (n k : ℕ) := p n ⟨min k (2^n), Nat.lt_succ_iff.mpr (min_le_right _ _)⟩
  let W (n : ℕ) := fun k => Z (q n k)
  let G (n : ℕ) : Filtration ℕ m₀ :=
    ⟨fun k => F (q n k),
      fun i j hij => F.mono (by
        change 0 + (T-0) * ((min i (2^n) : ℕ) / (2^n:ℕ)) ≤
          0 + (T-0) * ((min j (2^n) : ℕ) / (2^n:ℕ))
        gcongr),
      fun _ => F.le _⟩
  have hQ (n : ℕ) : Monotone (q n) := by
    intro i j hij
    change 0 + (T-0) * ((min i (2^n) : ℕ) / (2^n:ℕ)) ≤
      0 + (T-0) * ((min j (2^n) : ℕ) / (2^n:ℕ))
    gcongr
  have hW (n : ℕ) : Martingale (W n) (G n) μ :=
    ⟨fun k => hZ.stronglyMeasurable (q n k), fun _ _ hij => hZ.condExp_ae_eq (hQ n hij)⟩
  have hqt (n : ℕ) : q n (2^n) = T := by
    simp [q, p, Ginibre.Fluct.RelativePathVersions.intervalPoint]
  let P (n : ℕ) (w : Ω) := ⨆ k : Fin (2^n+1), |Z (p n k) w|
  have hVal (n : ℕ) (k : Fin (2^n+1)) (w : Ω) : |Z (p n k) w| ≤ P n w :=
    le_ciSup (f := fun (j : Fin (2^n+1)) => |Z (p n j) w|) (Set.finite_range _).bddAbove k
  have hP0 (n : ℕ) (w : Ω) : 0 ≤ P n w := (abs_nonneg _).trans (hVal n 0 w)
  have he (n : ℕ) : P n = Ginibre.Fluct.RelativePathVersions.peak (W n) (2^n) := by
    funext w
    refine le_antisymm (ciSup_le fun k => ?_) (Ginibre.Fluct.RelativePathVersions.peak_le _ w ?_)
    · have hqk : q n k.val = p n k :=
        congrArg (p n) (Fin.ext (min_eq_left (Nat.lt_succ_iff.mp k.2)))
      rw [← hqk]
      exact Ginibre.Fluct.RelativePathVersions.abs_le_peak (W n)
        (Nat.lt_succ_iff.mp k.2) w
    · intro k hk
      have hqk : q n k = p n ⟨k, Nat.lt_succ_iff.mpr hk⟩ :=
        congrArg (p n) (Fin.ext (min_eq_left hk))
      change |Z (q n k) w| ≤ _
      rw [hqk]
      exact hVal n _ w
  have hPm (n : ℕ) : Measurable (P n) :=
    Measurable.iSup fun k => ((hZ.stronglyMeasurable _).measurable.mono (F.le _) le_rfl).abs
  have hPi (n : ℕ) : Integrable (fun w => (P n w)^2) μ := by
    rw [he]
    exact (Ginibre.Fluct.RelativePathVersions.peak_memLp (W n) (fun _ => hZ2 _) _).integrable_sq
  have hPmono : Monotone P := by
    apply monotone_nat_of_le_succ
    intro n w
    apply ciSup_le
    intro k
    let l : Fin (2^(n+1)+1) := ⟨k.val*2, by have := k.2; rw [pow_succ]; omega⟩
    have h : p (n+1) l = p n k := by
      simp [p, Ginibre.Fluct.RelativePathVersions.intervalPoint,l,pow_succ,mul_div_mul_right]
    rw [← h]
    exact hVal (n+1) l w
  let S (w : Ω) := ⨆ n, P n w
  have hbdd (w : Ω) : BddAbove (range (fun n => P n w)) := by
    let Q := ((fun t => |Z t w|) '' Icc (0:ℝ≥0) T)
    have hQ : BddAbove Q := (isCompact_Icc.image (hCont w).abs).bddAbove
    refine ⟨sSup Q, fun x ⟨n, hn⟩ => ?_⟩
    rw [← hn]
    apply ciSup_le
    intro k
    exact le_csSup hQ (mem_image_of_mem _
      (Ginibre.Fluct.RelativePathVersions.intervalPoint_mem bot_le n k))
  have hDom (w : Ω) (t : ℝ≥0) (ht : t ≤ T) : |Z t w| ≤ S w := by
    obtain ⟨k,hk⟩ := Ginibre.Fluct.RelativePathVersions.intervalPoint_dense
      (show t ∈ Icc (0:ℝ≥0) T from ⟨bot_le, ht⟩)
    apply le_of_tendsto' ((hCont w).abs.continuousAt.tendsto.comp hk)
    intro n
    exact (hVal n (k n) w).trans (le_ciSup (hbdd w) n)
  have hSm : Measurable S := Measurable.iSup hPm
  have hSqbound (w : Ω) : ENNReal.ofReal (S w ^ 2) =
      ⨆ n, ENNReal.ofReal (P n w ^ 2) :=
    tendsto_nhds_unique
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_atTop_ciSup (fun _ _ h => hPmono h w) (hbdd w)).pow 2))
      (tendsto_atTop_iSup (fun _ _ h =>
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hP0 _ w) (hPmono h w) 2)))
  have hSi : Integrable (fun w => (S w)^2) μ := by
    refine ⟨(hSm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (sq_nonneg _), hSqbound]
    rw [lintegral_iSup (μ := μ) (fun n => ((hPm n).pow_const 2).ennreal_ofReal)
      (fun i j hij w => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hP0 i w) (hPmono hij w) 2))]
    have hbound (n : ℕ) : (∫⁻ w, ENNReal.ofReal (P n w ^ 2) ∂μ) ≤
        ENNReal.ofReal (4 * ∫ w, (Z T w)^2 ∂μ) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hPi n) (.of_forall fun _ => sq_nonneg _), he]
      apply ENNReal.ofReal_le_ofReal
      simpa only [W, hqt] using Ginibre.Fluct.RelativePathVersions.peak_L2 (hW n) (fun _ => hZ2 _) (2^n)
    exact (iSup_le hbound).trans_lt ENNReal.ofReal_lt_top
  refine ⟨fun w => 4*(S w)^2, hSi.const_mul 4, .of_forall fun w s t hs ht => ?_⟩
  have hle : |Z t w-Z s w| ≤ 2 * S w := by
    have h := abs_sub_le (Z t w) (0:ℝ) (Z s w)
    rw [sub_zero, zero_sub, abs_neg] at h
    linarith only [h, hDom w s hs, hDom w t ht]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [sq_abs] at hh
  nlinarith only [hh]

private theorem grid_var_clocks {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m₀} {Z C : ℝ≥0 → Ω → ℝ}
    (hZ : Martingale Z F μ) (hZ2 : ∀ u, MemLp (Z u) 2 μ)
    (hComp : Martingale (fun u w => (Z u w)^2 - C u w) F μ)
    (hCi : ∀ u, Integrable (C u) μ) (T : ℝ≥0) (m k : ℕ) :
    μ[(fun w => (gridIncrement Z T m k w)^2) | sampledFiltration F T m k] =ᵐ[μ]
      μ[gridIncrement C T m k | sampledFiltration F T m k] := by
  let G := sampledFiltration F T m k
  have hG : G ≤ m₀ := (sampledFiltration F T m).le k
  have hi : Integrable (gridIncrement C T m k) μ := (hCi _).sub (hCi _)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hG
    (grid_rows_martingale hZ hZ2 T m k).2.1.integrable_sq
    (fun _ _ _ => integrable_condExp.integrableOn) (fun U hU _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable
  rw [setIntegral_condExp hG hi hU]
  exact (continuous_compensator_increment hZ hZ2 hComp hCi
    (terminalGrid_mono T m (Nat.le_succ k)) hU).symm

/-- Terminal CLT for continuous, square-integrable scalar martingale arrays
with continuous increasing bracket compensators. The predictable-variance and
Lindeberg inputs are obtained by refining each row separately. -/
theorem continuous_terminal_clt {Ω : Type} {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℕ → Filtration ℝ≥0 m₀) (Z C : ℕ → ℝ≥0 → Ω → ℝ) (T : ℕ → ℝ≥0)
    {v : ℝ} (hv : 0 ≤ v)
    (hZ : ∀ n, Martingale (Z n) (F n) μ) (hZ2 : ∀ n u, MemLp (Z n u) 2 μ)
    (hZc : ∀ n w, Continuous (fun u => Z n u w))
    (hComp : ∀ n, Martingale (fun u w => (Z n u w)^2 - C n u w) (F n) μ)
    (hC : ∀ n u, Measurable[F n u] (C n u))
    (hCi : ∀ n u, Integrable (C n u) μ)
    (hCm : ∀ n, ∀ᵐ w ∂μ, Monotone (fun u => C n u w))
    (hCc : ∀ n w, Continuous (fun u => C n u w))
    (hBr : InProb μ atTop (fun n w => C n (T n) w - C n 0 w) v) :
    Tendsto (fun n => ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω)
      (fun w => Z n (T n) w - Z n 0 w)) atTop
      (𝓝 (⟨gaussianReal 0 v.toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  refine continuous_terminal_clt_of_mesh μ F Z T (fun n => clockMass (C n) (T n)) v hv hZ hZ2 hBr ?_ ?_
  · intro n ε hε
    let q (m : ℕ) (w : Ω) := (∑ k ∈ Finset.range (m+1),
        (μ[(fun x => (gridIncrement (Z n) (T n) m k x)^2) | sampledFiltration (F n) (T n) m k]) w)
        - clockMass (C n) (T n) w
    have hpa (m : ℕ) : q m =ᵐ[μ] fun w =>
        (∑ k ∈ Finset.range (m+1),
          (μ[gridIncrement (C n) (T n) m k | sampledFiltration (F n) (T n) m k]) w)
        - clockMass (C n) (T n) w := by
      filter_upwards [ae_all_iff.mpr fun k => grid_var_clocks (hZ n) (hZ2 n) (hComp n) (hCi n) (T n) m k]
        with w hw
      simp [q, hw]
    have h := (predictable_grid_clock_L1 (F n) (C n) (hC n) (hCi n) (hCm n) (hCc n) (T n))
    have hr : Tendsto (fun m => ∫ w, |q m w| ∂μ) atTop (𝓝 0) :=
      h.congr fun m => (integral_congr_ae ((hpa m).mono fun _ hw => congrArg abs hw)).symm
    have hi (m : ℕ) : Integrable (q m) μ :=
      (integrable_finsetSum _ fun _ _ => integrable_condExp).sub ((hCi n _).sub (hCi n _))
    have hCheb (m : ℕ) : μ {w | ε < |q m w|} ≤
        ENNReal.ofReal (ε⁻¹ * ∫ w, |q m w| ∂μ) := by
      refine (measure_mono (show {w | ε < |q m w|} ⊆ {w | ε ≤ |q m w|} from fun w h => (show ε ≤ |q m w| from le_of_lt h))).trans ?_
      rw [← ofReal_measureReal (measure_ne_top μ _)]
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_meas_ge_le_integral_of_nonneg (.of_forall fun w => abs_nonneg (q m w)) (hi m).abs ε
      rwa [← div_eq_inv_mul, le_div_iff₀ hε, mul_comm]
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hr.const_mul ε⁻¹))
      (fun _ => bot_le) hCheb
  · intro n ε hε
    obtain ⟨D, hDi, hD⟩ := continuous_row_dominator (hZ n) (hZ2 n) (hZc n) (T n)
    exact continuous_grid_lindeberg (hZ n) (hZ2 n) (hZc n) (hComp n) (hCi n) (hCm n) (T n) hDi hD ε hε

end TerminalArray


section Joint

/-- The weights of a linear projection of finitely many evaluations are
constant on the subintervals between the evaluation times. This identity
allows repeated and unordered evaluations via a map into a sorted grid. -/
theorem finite_evaluation_step_identity {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) (idx : I → ℕ) (hidx : ∀ i, idx i ≤ n)
    (x : J → ℕ → ℝ) (b : I → J → ℝ) :
    (∑ i, ∑ j, b i j * (x j (idx i) - x j 0)) =
      ∑ k ∈ Finset.range n, ∑ j,
        (∑ i, if k < idx i then b i j else 0) * (x j (k+1) - x j k) := by
  classical
  have hprefix (z : ℕ → ℝ) (m : ℕ) : ∑ k ∈ Finset.range m, (z (k+1)-z k) = z m-z 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hchange (i : I) (j : J) :
      b i j * (x j (idx i)-x j 0) =
        ∑ k ∈ Finset.range n, (if k < idx i then b i j else 0) * (x j (k+1)-x j k) := by
    rw [← hprefix (x j) (idx i), Finset.mul_sum]
    have hs : Finset.range (idx i) ⊆ Finset.range n :=
      Finset.range_subset_range.mpr (hidx i)
    calc
      _ = ∑ k ∈ Finset.range (idx i), (if k < idx i then b i j else 0) *
          (x j (k+1)-x j k) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [ite_eq_left (Finset.mem_range.mp hk)]
      _ = _ := Finset.sum_subset hs (fun k _ hn => by
        have hh : ¬ k < idx i := fun hlt => hn (Finset.mem_range.mpr hlt)
        simp [hh])
  simp_rw [hchange]
  calc
    _ = ∑ k ∈ Finset.range n, ∑ i, ∑ j,
        (if k < idx i then b i j else 0) * (x j (k+1)-x j k) := Finset.sum_comm_cycle
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul]

/-- Conditional cross brackets add bilinearly under deterministic finite
linear combinations of increments. This tests the whole projected bracket
against an arbitrary event of the earlier filtration slice. -/
theorem finite_projected_covariation {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {ι : Type*} [Fintype ι]
    {z : ι → Ω → ℝ} {c : ι → ι → Ω → ℝ}
    (hz : ∀ i, MemLp (z i) 2 μ) (hc : ∀ i j, Integrable (c i j) μ)
    (u : ι → ℝ) (U : Set Ω)
    (h : ∀ i j, (∫ w in U, z i w * z j w ∂μ) = ∫ w in U, c i j w ∂μ) :
    (∫ w in U, (∑ i, u i * z i w)^2 ∂μ) =
      ∫ w in U, ∑ i, ∑ j, (u i * u j) * c i j w ∂μ := by
  classical
  have hp (i j : ι) : Integrable (fun w => (u i * u j) * (z i w * z j w)) (μ.restrict U) :=
    (((hz i).integrable_mul (hz j)).integrableOn.const_mul _)
  have hq (i j : ι) : Integrable (fun w => (u i * u j) * c i j w) (μ.restrict U) :=
    (hc i j).integrableOn.const_mul _
  have he (w : Ω) : (∑ i, u i * z i w)^2 =
      ∑ i, ∑ j, (u i * u j) * (z i w * z j w) := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ fun j _ => hp i j),
    integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ fun j _ => hq i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hp i j), integral_finsetSum _ (fun j _ => hq i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, integral_const_mul, h i j]

/-- Joint Gaussian convergence from the projected terminal laws and a pinned
reference law. The variance test is required at every vector, including the
zero vector and directions with a degenerate Gaussian marginal. -/
theorem continuous_array_gaussian_joint {Ω Ω' V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (μ : ProbabilityMeasure Ω) (ν : ProbabilityMeasure Ω')
    (f : ℕ → Ω → V) (g : Ω' → V)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (v : V → ℝ≥0)
    (h : ∀ u : V, Tendsto (fun n => μ.map (fun w => inner ℝ (f n w) u)) atTop
      (𝓝 (⟨gaussianReal 0 (v u), inferInstance⟩ : ProbabilityMeasure ℝ)))
    (href : ∀ u : V, (ν : Measure Ω').map (fun w => inner ℝ (g w) u) = gaussianReal 0 (v u)) :
    Tendsto (fun n => μ.map (f n)) atTop (𝓝 (ν.map g)) := by
  have h' : TendstoInDistribution f atTop g (fun _ => (μ : Measure Ω)) (ν : Measure Ω') := by
    apply TendstoInDistribution.of_inner hg.aemeasurable (fun n => (hf n).aemeasurable)
    intro u
    have he : ν.map (fun w => inner ℝ (g w) u) =
        (⟨gaussianReal 0 (v u), inferInstance⟩ : ProbabilityMeasure ℝ) :=
      Subtype.ext (href u)
    refine ⟨fun n => ((hf n).inner measurable_const).aemeasurable,
      (hg.inner measurable_const).aemeasurable, ?_⟩
    change Tendsto (fun n => μ.map (fun w => inner ℝ (f n w) u)) atTop
      (𝓝 (ν.map (fun w => inner ℝ (g w) u)))
    rw [he]
    exact h u
  exact h'.tendsto

end Joint


section Modulus

/-- Reusable compact oscillation event in the compact-open path space. -/
def scalarOscillation (R δ : ℝ≥0) (ε : ℝ) : Set ScalarPath :=
  {b | ∃ s ≤ R, ∃ t ≤ R, dist s t ≤ (δ:ℝ) ∧ ε < |b t-b s|}

theorem scalarOscillation_measurable (R δ : ℝ≥0) (ε : ℝ) :
    MeasurableSet (scalarOscillation R δ ε) := by
  apply IsOpen.measurableSet
  have he : scalarOscillation R δ ε =
      ⋃ p : {p : ℝ≥0 × ℝ≥0 // p.1 ≤ R ∧ p.2 ≤ R ∧ dist p.1 p.2 ≤ (δ:ℝ)},
        {b : ScalarPath | ε < |b p.val.2-b p.val.1|} := by
    ext b
    simp only [scalarOscillation, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨s, hs, t, ht, hst, h⟩
      exact ⟨⟨(s,t), hs,ht,hst⟩, h⟩
    · rintro ⟨⟨⟨s,t⟩, hs,ht,hst⟩, h⟩
      exact ⟨s,hs,t,ht,hst,h⟩
  rw [he]
  apply isOpen_iUnion
  intro p
  apply isOpen_lt continuous_const
  fun_prop

/-- Any fixed continuous path law has arbitrarily small compact oscillation
tails as the time increment tends to zero. -/
theorem scalarOscillation_tendsto {ν : Measure ScalarPath} [IsFiniteMeasure ν] (R : ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ν (scalarOscillation R (1/(n+1)) ε)) atTop (𝓝 0) := by
  let S (n : ℕ) := scalarOscillation R (1/(n+1)) ε
  have hr (b : ScalarPath) : ∀ᶠ n in atTop, b ∉ S n := by
    obtain ⟨η, hη, hb⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous b.continuous.continuousOn :
        UniformContinuousOn b (Icc 0 R)) ε hε
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hη)] with n hn
    rintro ⟨s, hs, t, ht, hst, hdist⟩
    have hscale : ((1/(n+1 : ℝ≥0)):ℝ) < η := by exact_mod_cast hn
    have h := hb _ ⟨bot_le, ht⟩ _ ⟨bot_le, hs⟩ ((dist_comm t s).trans_le hst |>.trans_lt hscale)
    exact (not_lt_of_ge hdist.le) (by simpa only [Real.dist_eq] using h)
  have h := Ginibre.Fluct.T3.tendsto_rare_set_integral S
    (fun n => scalarOscillation_measurable _ _ _) hr (integrable_const (μ := ν) (1:ℝ))
  have h₁ : Tendsto (fun n => ν.real (S n)) atTop (𝓝 0) := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using h
  have h₂ := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h₁
  exact (by simpa only [Function.comp_def, ofReal_measureReal (measure_ne_top ν _),
    ENNReal.ofReal_zero] using h₂)

/-- The oscillation of a time-changed path is bounded by the bad clock event
and the oscillation of the comparison law on a deterministic compact box.
The path and clock can be on the same probability space and dependent. -/
theorem clock_change_oscillation_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {B : Ω → ScalarPath} {ν : Measure ScalarPath}
    (hB : Measurable B) (hLaw : μ.map B = ν)
    (C : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ)
    (hpath : ∀ᵐ w ∂μ, ∀ t, Z t w = B w (C t w))
    (R δ r α : ℝ≥0) (ε : ℝ) :
    μ {w | ∃ s ≤ R, ∃ t ≤ R, dist s t ≤ (δ:ℝ) ∧ ε < |Z t w-Z s w|} ≤
      μ {w | ∃ t ≤ R, (r:ℝ) < dist (C t w) (α*t)} +
        ν (scalarOscillation (α*R+r) (α*δ+2*r) ε) := by
  let U : Set Ω := {w | ∃ t ≤ R, (r:ℝ) < dist (C t w) (α*t)}
  let V := scalarOscillation (α*R+r) (α*δ+2*r) ε
  have hSub : ∀ᵐ w ∂μ,
      w ∈ {w | ∃ s ≤ R, ∃ t ≤ R, dist s t ≤ (δ:ℝ) ∧ ε < |Z t w-Z s w|} →
      w ∈ U ∪ B ⁻¹' V := by
    filter_upwards [hpath] with w hw h
    by_cases hu : w ∈ U
    · exact Or.inl hu
    · apply Or.inr
      obtain ⟨s, hs, t, ht, hst, hz⟩ := h
      have hclose (a : ℝ≥0) (ha : a ≤ R) : dist (C a w) (α*a) ≤ (r:ℝ) :=
        le_of_not_gt fun hbad => hu ⟨a,ha,hbad⟩
      have hbound (a : ℝ≥0) (ha : a ≤ R) : C a w ≤ α*R+r := by
        have h₁ := (le_abs_self ((C a w:ℝ)-((α*a : ℝ≥0):ℝ))).trans
          (by simpa only [NNReal.dist_eq] using hclose a ha)
        have h₂ : (α:ℝ)*(a:ℝ) ≤ (α:ℝ)*(R:ℝ) :=
          mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ha) α.2
        exact_mod_cast (show (C a w:ℝ) ≤ (α:ℝ)*(R:ℝ)+(r:ℝ) by
          simp only [NNReal.coe_mul] at h₁
          linarith)
      have hdist : dist (C s w) (C t w) ≤ (α*δ+2*r:ℝ≥0) := by
        have hm : dist (α*s) (α*t) ≤ (α:ℝ)*(δ:ℝ) := by
          simp only [NNReal.dist_eq, NNReal.coe_mul] at hst ⊢
          rw [← mul_sub, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (α:ℝ) from α.2)]
          exact mul_le_mul_of_nonneg_left hst α.2
        have h₁ := dist_triangle (C s w) (α*s) (C t w)
        have h₂ := dist_triangle (α*s) (α*t) (C t w)
        have h₃ := hclose t ht
        rw [dist_comm] at h₃
        push_cast
        linarith only [h₁,h₂,h₃,hclose s hs,hm]
      exact ⟨C s w,hbound s hs,C t w,hbound t ht,hdist,by simpa only [hw s,hw t] using hz⟩
  refine (measure_mono_ae hSub).trans ((measure_union_le U _).trans_eq ?_)
  rw [← Measure.map_apply hB (scalarOscillation_measurable _ _ _), hLaw]

end Modulus


/-- For a deterministic step projection, each step density has its own
duration and deterministic moving origin. The terminal variance is the sum
of the step durations times the Palm means of the projected densities. -/
theorem finite_clockVariance_L1 {I : Type*} [Fintype I]
    (f : I → Conf → ℝ) (hf : ∀ i, Measurable (f i))
    (hi : ∀ i, Integrable (f i) palmLaw) (a : I → ℝ≥0 → ℝ≥0) (r : I → ℝ≥0) :
    Tendsto (fun L : ℝ≥0 => ∫ w, |∑ i, scaledClockError (f i) (a i L) L (r i) w| ∂root)
      atTop (𝓝 0) := by
  have h := tendsto_finsetSum (Finset.univ : Finset I) (fun i _ =>
    tendsto_scaledClockError_L1 (hf i) (hi i) (a i) (r i))
  simp only [Finset.sum_const_zero] at h
  refine tendsto_const_nhds.squeeze h (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro L
  have hI (i : I) := abs_scaledClockError_integrable (hf i) (hi i) (a i L) L (r i)
  change (∫ w, |∑ i, scaledClockError (f i) (a i L) L (r i) w| ∂root) ≤
    ∑ i, ∫ w, |scaledClockError (f i) (a i L) L (r i) w| ∂root
  rw [← integral_finsetSum Finset.univ (fun i _ => hI i)]
  have hE (i : I) : Integrable (scaledClockError (f i) (a i L) L (r i)) root :=
    (((raw_density_integrable (hf i) (hi i) _).sub
      (raw_density_integrable (hf i) (hi i) _)).const_mul _).sub (integrable_const _)
  apply integral_mono (integrable_finsetSum Finset.univ (fun i _ => hE i)).abs
    (integrable_finsetSum Finset.univ (fun i _ => hI i))
  intro w
  exact Finset.abs_sum_le_sum_abs _ _

/-- Every projection of a finite Gaussian increment array has the variance
obtained by squaring the deterministic prefix weights. This also covers
zero step lengths and vanishing coordinate variances. -/
theorem finite_gaussian_step_law {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I]
    [Fintype J] {μ : Measure Ω} {n : ℕ} (x : J → ℕ → Ω → ℝ)
    (hx : ∀ j k, Measurable (x j k)) (idx : I → ℕ) (hidx : ∀ i, idx i ≤ n)
    (b : I → J → ℝ) (v : Fin n × J → ℝ≥0)
    (hlaw : μ.map (fun w (p : Fin n × J) => x p.2 (p.1.val+1) w - x p.2 p.1.val w) =
      Measure.pi (fun p => gaussianReal 0 (v p))) :
    μ.map (fun w => ∑ i, ∑ j, b i j * (x j (idx i) w - x j 0 w)) =
      gaussianReal 0 (∑ p : Fin n × J,
        ((∑ i, if p.1.val < idx i then b i p.2 else 0)^2).toNNReal * v p) := by
  classical
  let y (p : Fin n × J) := ∑ i, if p.1.val < idx i then b i p.2 else 0
  let F := fun w (p : Fin n × J) => x p.2 (p.1.val+1) w - x p.2 p.1.val w
  let G := fun z : (Fin n × J) → ℝ => ∑ p, y p * z p
  have hf : Measurable F := Measurable.of_eval fun p =>
    (hx p.2 (p.1.val+1)).sub (hx p.2 p.1.val)
  have hg : Measurable G := Finset.measurable_sum _ fun p _ => (measurable_pi_apply p).const_mul _
  have he : (fun w => ∑ i, ∑ j, b i j * (x j (idx i) w - x j 0 w)) = G ∘ F := by
    funext w
    rw [finite_evaluation_step_identity n idx hidx (fun j k => x j k w) b]
    simp only [Function.comp_apply, G, F, y]
    rw [Fintype.sum_prod_type]
    exact (Fin.sum_univ_eq_sum_range
      (fun k : ℕ => ∑ j, (∑ i, if k < idx i then b i j else 0) *
        (x j (k+1) w-x j k w)) n).symm
  rw [he, ← Measure.map_map hg hf, hlaw]
  exact Ginibre.Fluct.FDD.gaussianProduct_map_weightedSum v y


section DeterministicSteps

variable {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 m₀}

/-- A deterministic truncation of the observation time preserves a martingale. -/
theorem martingale_time_min {Z : ℝ≥0 → Ω → ℝ} (hm : Martingale Z F μ) (b : ℝ≥0) :
    Martingale (fun t => Z (min t b)) F μ := by
  refine ⟨fun t => (hm.stronglyMeasurable (min t b)).mono (F.mono (min_le_left _ _)), ?_⟩
  intro s t hst
  change μ[Z (min t b) | F s] =ᵐ[μ] Z (min s b)
  by_cases h : s ≤ b
  · rw [min_eq_left h]
    exact hm.condExp_ae_eq (le_min hst h)
  · have hb : b ≤ s := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right hb, min_eq_right (hb.trans hst)]
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (F.le s)
      ((hm.stronglyMeasurable b).mono (F.mono hb)) (hm.integrable b))

/-- Two successive martingale pieces have zero extra compensator for their
cross product. The earlier piece has reached its terminal value before the
later piece starts. -/
theorem martingale_mul_separated {P Q : ℝ≥0 → Ω → ℝ}
    (hP : Martingale P F μ) (hQ : Martingale Q F μ)
    (hP2 : ∀ t, MemLp (P t) 2 μ) (hQ2 : ∀ t, MemLp (Q t) 2 μ) (a : ℝ≥0)
    (hEnd : ∀ t, a ≤ t → P t = P a) (hStart : ∀ t, t ≤ a → Q t = 0) :
    Martingale (fun t => P t * Q t) F μ := by
  refine ⟨fun t => (hP.stronglyMeasurable t).mul (hQ.stronglyMeasurable t), ?_⟩
  intro s t hst
  change μ[P t * Q t | F s] =ᵐ[μ] P s * Q s
  by_cases has : a ≤ s
  · rw [hEnd t (has.trans hst), hEnd s has]
    have hPme := (hP.stronglyMeasurable a).mono (F.mono has)
    exact (condExp_mul_of_stronglyMeasurable_left hPme
      ((hP2 a).integrable_mul (hQ2 t)) (hQ.integrable t)).trans
        (EventuallyEq.rfl.mul (hQ.condExp_ae_eq hst))
  have hsa : s ≤ a := le_of_lt (lt_of_not_ge has)
  by_cases hta : t ≤ a
  · rw [hStart t hta, hStart s hsa, mul_zero, mul_zero, condExp_zero]
  · have hat : a ≤ t := le_of_lt (lt_of_not_ge hta)
    have hcond : μ[P t * Q t | F a] =ᵐ[μ] 0 := by
      rw [hEnd t hat]
      have h := (condExp_mul_of_stronglyMeasurable_left (hP.stronglyMeasurable a)
        ((hP2 a).integrable_mul (hQ2 t)) (hQ.integrable t)).trans
          (EventuallyEq.rfl.mul (hQ.condExp_ae_eq hat))
      simpa only [hStart a le_rfl, mul_zero] using h
    rw [hStart s hsa, mul_zero]
    calc
      _ =ᵐ[μ] μ[μ[P t * Q t | F a] | F s] :=
        (condExp_condExp_of_le (F.mono hsa) (F.le a)).symm
      _ =ᵐ[μ] μ[(0 : Ω → ℝ) | F s] := condExp_congr_ae hcond
      _ =ᵐ[μ] _ := by rw [condExp_zero]

/-- The continuous increment carried by the deterministic interval `[a,b]`,
and its matching compensator obtained by the same time cuts. -/
def deterministicStep (Z : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  fun t => Z (min t b) - Z (min t a)

theorem deterministicStep_continuous {Z : ℝ≥0 → Ω → ℝ}
    (h : ∀ w, Continuous (fun t => Z t w)) (a b : ℝ≥0) (w : Ω) :
    Continuous (fun t => deterministicStep Z a b t w) :=
  ((h w).comp (continuous_id.min continuous_const)).sub
    ((h w).comp (continuous_id.min continuous_const))

theorem deterministicStep_monotone {Z : ℝ≥0 → Ω → ℝ} {w : Ω}
    (h : Monotone (fun t => Z t w)) {a b : ℝ≥0} (hab : a ≤ b) :
    Monotone (fun t => deterministicStep Z a b t w) := by
  intro s t hst
  by_cases hs : a ≤ s
  · simp only [deterministicStep, Pi.sub_apply, min_eq_right hs, min_eq_right (hs.trans hst)]
    exact sub_le_sub_right (h (min_le_min_right b hst)) _
  have hs' : s ≤ a := le_of_lt (lt_of_not_ge hs)
  simp only [deterministicStep, Pi.sub_apply, min_eq_left hs', min_eq_left (hs'.trans hab),
    sub_self]
  exact sub_nonneg.mpr (h (min_le_min_left t hab))

theorem deterministicStep_martingale {Z : ℝ≥0 → Ω → ℝ} (hZ : Martingale Z F μ)
    (a b : ℝ≥0) : Martingale (deterministicStep Z a b) F μ :=
  (martingale_time_min hZ b).sub (martingale_time_min hZ a)

theorem deterministicStep_squareCompensator {Z C : ℝ≥0 → Ω → ℝ}
    (hZ : Martingale Z F μ) (hZ2 : ∀ t, MemLp (Z t) 2 μ)
    (hC : Martingale (fun t w => (Z t w)^2 - C t w) F μ)
    {a b : ℝ≥0} (hab : a ≤ b) :
    Martingale (fun t w => (deterministicStep Z a b t w)^2 - deterministicStep C a b t w) F μ := by
  let P (t : ℝ≥0) := Z (min t a)
  let Q := deterministicStep Z a b
  have hQ2 (t : ℝ≥0) : MemLp (Q t) 2 μ := (hZ2 _).sub (hZ2 _)
  have hEnd (t : ℝ≥0) (ht : a ≤ t) : P t = P a := by
    simp only [P, min_eq_right ht, min_self]
  have hStart (t : ℝ≥0) (ht : t ≤ a) : Q t = 0 := by
    simp only [Q, deterministicStep, min_eq_left ht, min_eq_left (ht.trans hab), sub_self]
  have hpq := martingale_mul_separated (martingale_time_min hZ a)
    (deterministicStep_martingale hZ a b) (fun _ => hZ2 _) hQ2 a hEnd hStart
  let K : ℝ≥0 → Ω → ℝ := (deterministicStep (fun t w => (Z t w)^2 - C t w) a b) -
    (2:ℝ) • (fun t => P t * Q t)
  have hK : Martingale K F μ := (deterministicStep_martingale hC a b).sub (hpq.smul 2)
  convert hK using 1
  funext t w
  simp only [K, P, Q, deterministicStep, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring


omit [IsProbabilityMeasure μ] in
private theorem martingale_finset_sum {I : Type*} (s : Finset I) (Z : I → ℝ≥0 → Ω → ℝ)
    (h : ∀ i ∈ s, Martingale (Z i) F μ) :
    Martingale (fun t w => ∑ i ∈ s, Z i t w) F μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert martingale_zero ℝ F μ using 1
    funext t w
    simp
  | insert i s his ih =>
    have hi := h i (Finset.mem_insert_self i s)
    have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    convert hi.add hs using 1
    funext t w
    exact Finset.sum_insert his

/-- Finite deterministic-step transforms remain continuous martingale
rows. The square compensator is the sum of the interval compensators
because every cross product between disjoint intervals is a martingale. -/
theorem finite_disjoint_step_compensator {I : Type*} [Fintype I]
    (a b : I → ℝ≥0) (hab : ∀ i, a i ≤ b i)
    (hsep : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (Z C : I → ℝ≥0 → Ω → ℝ) (hZ : ∀ i, Martingale (Z i) F μ)
    (hZ2 : ∀ i t, MemLp (Z i t) 2 μ)
    (hC : ∀ i, Martingale (fun t w => (Z i t w)^2 - C i t w) F μ) :
    Martingale (fun t w => ∑ i, deterministicStep (Z i) (a i) (b i) t w) F μ ∧
    Martingale (fun t w =>
      (∑ i, deterministicStep (Z i) (a i) (b i) t w)^2 -
        ∑ i, deterministicStep (C i) (a i) (b i) t w) F μ := by
  classical
  let P (i : I) := deterministicStep (Z i) (a i) (b i)
  let Q (i : I) := deterministicStep (C i) (a i) (b i)
  have hP (i : I) : Martingale (P i) F μ := deterministicStep_martingale (hZ i) (a i) (b i)
  have hPS (i : I) (t : ℝ≥0) : MemLp (P i t) 2 μ := (hZ2 i _).sub (hZ2 i _)
  have hOne (i : I) : Martingale (fun t w => (P i t w)^2 - Q i t w) F μ :=
    deterministicStep_squareCompensator (hZ i) (hZ2 i) (hC i) (hab i)
  have hCross (i j : I) (hij : b i ≤ a j) : Martingale (fun t => P i t * P j t) F μ := by
    refine martingale_mul_separated (hP i) (hP j) (hPS i) (hPS j) (a j) ?_ ?_
    · intro t ht
      have hb : b i ≤ t := hij.trans ht
      simp only [P, deterministicStep, min_eq_right hb, min_eq_right ((hab i).trans hb),
        min_eq_right hij, min_eq_right ((hab i).trans hij)]
    · intro t ht
      simp only [P, deterministicStep, min_eq_left ht, min_eq_left (ht.trans (hab j)), sub_self]
  let G (i j : I) (t : ℝ≥0) (w : Ω) :=
    if i = j then P i t w ^ 2 - Q i t w else P i t w * P j t w
  have hG (i j : I) : Martingale (G i j) F μ := by
    by_cases h : i = j
    · subst j
      have he : G i i = fun t w => P i t w ^ 2 - Q i t w := by
        funext t w
        simp [G]
      rw [he]
      exact hOne i
    · have he : G i j = fun t => P i t * P j t := by
        funext t w
        simp [G, h]
      rw [he]
      rcases hsep i j h with hlt | hlt
      · exact hCross i j hlt
      · have hr : (fun t => P i t * P j t) = fun t => P j t * P i t := by
          funext t
          exact mul_comm _ _
        rw [hr]
        exact hCross j i hlt
  refine ⟨martingale_finset_sum Finset.univ P (fun i _ => hP i), ?_⟩
  have hSum := martingale_finset_sum Finset.univ
    (fun i t w => ∑ j, G i j t w) (fun i _ =>
      martingale_finset_sum Finset.univ (G i) (fun j _ => hG i j))
  convert hSum using 1
  funext t w
  have hEq (i j : I) :
      G i j t w = P i t w * P j t w - (if i = j then Q i t w else 0) := by
    by_cases h : i = j
    · subst j
      simp [G, pow_two]
    · simp [G, h]
  simp_rw [hEq, Finset.sum_sub_distrib]
  rw [pow_two, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
  · apply Finset.sum_congr rfl
    intro i _
    simp [Q, Finset.sum_ite_eq]

end DeterministicSteps

end Ginibre.Fluct.T3
