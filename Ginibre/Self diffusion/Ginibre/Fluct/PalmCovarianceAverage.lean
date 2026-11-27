import Ginibre.Fluct.PalmGapAssembly
import Ginibre.Fluct.DiscreteCorrector
import Ginibre.Fluct.RelativePathVersions
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Stationary covariance averages on the counted rooted Ginibre law. -/

noncomputable section

open Filter Function MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace
open Ginibre.ConfSpace (Conf)
open GinibrePalm (palmLaw)
open Ginibre.Dyn.RelativeForm (V relativeForm)
open Ginibre.Dyn.JointCovariance (JointPath)
open Ginibre.Dyn.EnvironmentRowIdentification (rootLaw_twoTime)
open Ginibre.Fluct (root Y)

namespace Ginibre.Fluct.CovAvg

local notation "S" => relativeForm.semigroup

def L1Averages : Prop :=
  ∀ f : Conf → ℝ, Measurable f → Integrable f palmLaw →
    Tendsto (fun n : ℕ => ∫ w, |(n : ℝ)⁻¹ *
      (∑ k ∈ Finset.range n, f (Y (k : ℝ≥0) w)) - ∫ η, f η ∂palmLaw| ∂root)
      atTop (𝓝 0)

theorem ginInf_fixedSpace : Palm.FixedSpace := Palm.p5Targets_holds.2.2.2

private theorem semigroup_iterate_one (n : ℕ) (f : V) :
    (S 1 : V → V)^[n] f = S (n : ℝ≥0) f := by
  induction n with
  | zero => simp [relativeForm.semigroup_zero]
  | succ n IH =>
    rw [Function.iterate_succ_apply', IH, Nat.cast_succ, add_comm, relativeForm.semigroup_add]
    rfl

private theorem inner_const_of_centered {f : V} (hf : ∫ η, f η ∂palmLaw = 0) (c : ℝ) :
    inner ℝ (Lp.const 2 palmLaw c) f = 0 := by
  rw [L2.inner_def]
  calc
    _ = ∫ η, c * f η ∂palmLaw := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_const 2 palmLaw c] with η hη
      simp [mul_comm]
    _ = 0 := by rw [integral_const_mul, hf, mul_zero]

/-- The Cesàro means of the relative semigroup tend to zero on centered observables. -/
theorem tendsto_semigroup_average {f : V} (hf : ∫ η, f η ∂palmLaw = 0) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, S (k : ℝ≥0) f)
      atTop (𝓝 0) := by
  let F := (S 1).eqLocus (1 : V →L[ℝ] V)
  have hp : F.orthogonalProjectionOnto f = 0 := by
    apply F.orthogonalProjectionOnto_eq_zero_iff.mpr
    rw [Submodule.mem_orthogonal]
    intro g hg
    obtain ⟨c, rfl⟩ := ginInf_fixedSpace g (by simpa [F] using hg)
    exact inner_const_of_centered hf c
  have h := (S 1).tendsto_birkhoffAverage_orthogonalProjection
    (relativeForm.semigroup_opNorm_le 1) f
  change Tendsto _ atTop (𝓝 (F.orthogonalProjectionOnto f : V)) at h
  rw [hp, Submodule.coe_zero] at h
  simpa only [birkhoffAverage, birkhoffSum, id_eq, semigroup_iterate_one] using h

private theorem covariance_eq_norm_sq (f : V) (t : ℝ≥0) :
    inner ℝ f (S t f) = ‖S (t / 2) f‖ ^ 2 := by
  conv_lhs => rw [show t = t / 2 + t / 2 by ring, relativeForm.semigroup_add]
  rw [mul_apply_eq_comp, ← relativeForm.semigroup_symm, real_inner_self_eq_norm_sq]

private theorem covariance_nonneg (f : V) (t : ℝ≥0) : 0 ≤ inner ℝ f (S t f) := by
  rw [covariance_eq_norm_sq]
  positivity

private theorem covariance_antitone (f : V) : Antitone fun t : ℝ≥0 => inner ℝ f (S t f) := by
  intro a b hab
  have h : a / 2 ≤ b / 2 := div_le_div_of_nonneg_right hab (by norm_num)
  change inner ℝ f (S b f) ≤ inner ℝ f (S a f)
  rw [covariance_eq_norm_sq, covariance_eq_norm_sq]
  have he : S (b / 2) f = S (b / 2 - a / 2) (S (a / 2) f) := by
    conv_lhs => rw [← tsub_add_cancel_of_le h, relativeForm.semigroup_add]
    rfl
  rw [he]
  exact pow_le_pow_left₀ (norm_nonneg _) (relativeForm.semigroup_bound _ _) 2

/-- Centered covariances decay for all real nonnegative lags on the pinned semigroup. -/
theorem tendsto_semigroup_covariance {f : V} (hf : ∫ η, f η ∂palmLaw = 0) :
    Tendsto (fun t : ℝ≥0 => inner ℝ f (S t f)) atTop (𝓝 0) := by
  have hm := ((continuous_const.inner continuous_id :
    Continuous (fun x : V => inner ℝ f x)).tendsto 0).comp (tendsto_semigroup_average hf)
  have havg : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, inner ℝ f (S (k : ℝ≥0) f)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inner_zero_right, real_inner_smul_right, inner_sum] using hm
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn : 1 ≤ n, hsmall⟩ := ((eventually_ge_atTop 1).and
    (havg.eventually (gt_mem_nhds hε))).exists
  filter_upwards [eventually_ge_atTop (n : ℝ≥0)] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (covariance_nonneg f t)]
  refine lt_of_le_of_lt ?_ hsmall
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    _ = (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, inner ℝ f (S t f) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hn0.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k hk =>
        covariance_antitone f ((Nat.cast_le.mpr (Finset.mem_range.mp hk).le).trans ht))
      (inv_nonneg.mpr hn0.le)


/-- The lag of two integer observations. -/
private def lag (i j : ℕ) : ℕ := max i j - min i j

private theorem covariance_sum_le (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, c (lag i j) ≤
      2 * n * ∑ k ∈ Finset.range n, c k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (∑ k ∈ Finset.range n, c k) ≤ ∑ k ∈ Finset.range (n + 1), c k := by
      rw [Finset.sum_range_succ]
      linarith [hc n]
    have hr : (∑ j ∈ Finset.range n, c (n-j)) + c 0 =
        ∑ k ∈ Finset.range (n+1), c k := by
      have h := Finset.sum_range_reflect (fun k => c k) (n+1)
      simp only [Nat.add_sub_cancel] at h
      conv at h => lhs; rw [Finset.sum_range_succ]
      simpa using h
    have hl (j : ℕ) (hj : j ∈ Finset.range n) : lag n j = n - j := by
      have h := (Finset.mem_range.mp hj).le
      simp [lag, max_eq_left h, min_eq_right h]
    have hl' (j : ℕ) (hj : j ∈ Finset.range n) : lag j n = n - j := by
      simpa only [lag, max_comm j n, min_comm j n] using hl j hj
    rw [Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ (n := n) (f := fun j => c (lag _ j))]
    rw [Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun j hj => congrArg c (hl j hj)),
      Finset.sum_congr rfl (fun j hj => congrArg c (hl' j hj))]
    rw [show lag n n = 0 by simp [lag], Nat.cast_succ]
    have hprior := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * (n : ℝ) by positivity)
    linarith [ih.trans hprior, hc 0]

private abbrev empiricalMean (f : Conf → ℝ) (n : ℕ) (w : JointPath) :
    ℝ := (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (Y (k : ℝ≥0) w)

private theorem root_covariance (f : V) (i j : ℕ) :
    Integrable (fun w => f (Y (i : ℝ≥0) w) * f (Y (j : ℝ≥0) w)) root ∧
    (∫ w, f (Y (i : ℝ≥0) w) * f (Y (j : ℝ≥0) w) ∂root) =
      inner ℝ f (S (lag i j : ℝ≥0) f) := by
  change Integrable (fun w : JointPath => f (w i).2 * f (w j).2) root ∧
    (∫ w : JointPath, f (w i).2 * f (w j).2 ∂root) = _
  rcases le_total i j with h | h
  · simpa [lag, max_eq_right h, min_eq_left h, Nat.cast_sub h] using
      rootLaw_twoTime f f (Nat.cast_le.mpr h : (i : ℝ≥0) ≤ j)
  · simpa [lag, max_eq_left h, min_eq_right h, Nat.cast_sub h, mul_comm] using
      rootLaw_twoTime f f (Nat.cast_le.mpr h : (j : ℝ≥0) ≤ i)

private theorem empiricalMean_sq_bound (f : V) (n : ℕ) (hn : 0 < n) :
    (∫ w, (empiricalMean f n w)^2 ∂root) ≤
      2 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, inner ℝ f (S (k : ℝ≥0) f)) := by
  have he (w : JointPath) :
      (empiricalMean f n w)^2 = ((n : ℝ)⁻¹)^2 *
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          f (Y (i : ℝ≥0) w) * f (Y (j : ℝ≥0) w) := by
    rw [empiricalMean, mul_pow, pow_two (∑ k ∈ Finset.range n, f (Y (k : ℝ≥0) w)),
      Finset.sum_mul_sum]
  simp_rw [he, integral_const_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    (root_covariance f i j).1))]
  have hr (i : ℕ) :
      (∫ w, ∑ j ∈ Finset.range n, f (Y (i : ℝ≥0) w) * f (Y (j : ℝ≥0) w) ∂root) =
        ∑ j ∈ Finset.range n, inner ℝ f (S (lag i j : ℝ≥0) f) := by
    rw [integral_finsetSum _ (fun j _ => (root_covariance f i j).1)]
    exact Finset.sum_congr rfl fun j _ => (root_covariance f i j).2
  simp_rw [hr]
  have hc := covariance_sum_le (fun k => inner ℝ f (S (k : ℝ≥0) f))
    (fun k => covariance_nonneg f k) n
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans_eq ?_
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

private theorem empiricalMean_memLp {f : Conf → ℝ} (hf : MemLp f 2 palmLaw) (n : ℕ) :
    MemLp (empiricalMean f n) 2 root := by
  have hk (k : ℕ) : MemLp (fun w => f (Y (k : ℝ≥0) w)) 2 root :=
    hf.comp_measurePreserving (DiscreteCorrector.measurePreserving_Y (k : ℝ≥0))
  exact (memLp_finsetSum (Finset.range n) (fun k _ => hk k)).const_mul ((n : ℝ)⁻¹)

private theorem tendsto_integral_abs_of_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : ℕ → Ω → ℝ} (hg : ∀ n, MemLp (g n) 2 μ)
    (h : Tendsto (fun n => ∫ w, (g n w)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, |g n w| ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))] with n hn
  have hb : (∫ w, (2*ε)*|g n w| ∂μ) ≤ ∫ w, (g n w)^2 + ε^2 ∂μ := by
    apply integral_mono (((hg n).integrable (by norm_num)).abs.const_mul _)
      (((hg n).integrable_sq).add (integrable_const _))
    intro w
    change 2 * ε * |g n w| ≤ (g n w)^2 + ε^2
    nlinarith [sq_nonneg (|g n w| - ε), sq_abs (g n w)]
  rw [integral_const_mul, integral_add (hg n).integrable_sq (integrable_const _),
    integral_const] at hb
  simp only [probReal_univ, smul_eq_mul, one_mul] at hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*ε by positivity)
  nlinarith

private theorem centered_L2_average {f : V} (hf : ∫ η, f η ∂palmLaw = 0) :
    Tendsto (fun n : ℕ => ∫ w, |empiricalMean f n w| ∂root) atTop (𝓝 0) := by
  refine tendsto_integral_abs_of_sq (empiricalMean_memLp (Lp.memLp f)) ?_
  have hnat : Tendsto (fun k : ℕ => inner ℝ f (S (k : ℝ≥0) f)) atTop (𝓝 0) :=
    (tendsto_semigroup_covariance hf).comp tendsto_natCast_atTop_atTop
  have havg := hnat.cesaro.const_mul 2
  rw [mul_zero] at havg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds havg
    (Eventually.of_forall fun n => integral_nonneg fun _ => sq_nonneg _)
    ((eventually_gt_atTop 0).mono fun n hn => empiricalMean_sq_bound f n hn)


/-- Square-integrable tests of the stationary environment satisfy the rooted averaging limit. -/
theorem tendsto_root_average_of_memLp {f : Conf → ℝ} (hf : MemLp f 2 palmLaw) :
    Tendsto (fun n : ℕ => ∫ w, |(n : ℝ)⁻¹ *
      (∑ k ∈ Finset.range n, f (Y (k : ℝ≥0) w)) - ∫ η, f η ∂palmLaw| ∂root)
      atTop (𝓝 0) := by
  let c := ∫ η, f η ∂palmLaw
  let g := fun η => f η - c
  have hg : MemLp g 2 palmLaw := hf.sub (memLp_const c)
  let G := hg.toLp g
  have hG : ∫ η, G η ∂palmLaw = 0 := by
    rw [integral_congr_ae hg.coeFn_toLp]
    change (∫ η, f η - c ∂palmLaw) = 0
    rw [integral_sub (hf.integrable (by norm_num)) (integrable_const _), integral_const]
    simp [c]
  have he (n : ℕ) (hn : 0 < n) :
      empiricalMean G n =ᵐ[root] fun w => empiricalMean f n w - c := by
    have h (k : ℕ) : ∀ᵐ w ∂root, G (Y (k : ℝ≥0) w) = f (Y (k : ℝ≥0) w) - c := by
      have hGae : (fun η => G η) =ᵐ[palmLaw] g := hg.coeFn_toLp
      simpa only [Filter.EventuallyEq, Function.comp_def, g] using
        (DiscreteCorrector.measurePreserving_Y (k : ℝ≥0)).quasiMeasurePreserving.ae_eq_comp hGae
    filter_upwards [ae_all_iff.mpr h] with w hw
    change (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, G (Y (k : ℝ≥0) w)) = _
    simp_rw [hw]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
      ← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
  apply (centered_L2_average hG).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact integral_congr_ae ((he n hn).mono fun w hw => congrArg abs hw)

private theorem empiricalMean_integrable {f : Conf → ℝ} (hf : Integrable f palmLaw) (n : ℕ) :
    Integrable (empiricalMean f n) root := by
  have h (k : ℕ) : Integrable (fun w => f (Y (k : ℝ≥0) w)) root :=
    (DiscreteCorrector.measurePreserving_Y (k : ℝ≥0)).integrable_comp_of_integrable hf
  exact (integrable_finsetSum (Finset.range n) (fun k _ => h k)).const_mul ((n : ℝ)⁻¹)

private theorem integral_abs_observation {f : Conf → ℝ} (hf : Integrable f palmLaw) (k : ℕ) :
    (∫ w, |f (Y (k : ℝ≥0) w)| ∂root) = ∫ η, |f η| ∂palmLaw := by
  have h := DiscreteCorrector.measurePreserving_Y (k : ℝ≥0)
  have hm : AEStronglyMeasurable (fun η => |f η|) (root.map (Y (k : ℝ≥0))) := by
    rw [h.map_eq]
    exact hf.abs.aestronglyMeasurable
  have he := integral_map h.measurable.aemeasurable hm
  rw [h.map_eq] at he
  exact he.symm

private theorem integral_abs_scaled_sum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Finset ℕ) {f : ℕ → Ω → ℝ} (hf : ∀ k ∈ I, Integrable (f k) μ)
    {a : ℝ} (ha : 0 ≤ a) :
    (∫ w, |a * ∑ k ∈ I, f k w| ∂μ) ≤ a * ∑ k ∈ I, ∫ w, |f k w| ∂μ := by
  have hsum : Integrable (fun w => ∑ k ∈ I, f k w) μ := integrable_finsetSum I hf
  have hsumAbs : Integrable (fun w => ∑ k ∈ I, |f k w|) μ :=
    integrable_finsetSum I fun k hk => (hf k hk).abs
  calc
    _ ≤ ∫ w, a * ∑ k ∈ I, |f k w| ∂μ := by
      refine integral_mono (hsum.const_mul a).abs (hsumAbs.const_mul a) fun w => ?_
      change |a * ∑ k ∈ I, f k w| ≤ a * ∑ k ∈ I, |f k w|
      rw [abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs (fun k => f k w) I) ha
    _ = _ := by rw [integral_const_mul, integral_finsetSum I (fun k hk => (hf k hk).abs)]

private theorem integral_abs_empiricalMean_le {f : Conf → ℝ} (hf : Integrable f palmLaw)
    (n : ℕ) (hn : 0 < n) :
    (∫ w, |empiricalMean f n w| ∂root) ≤ ∫ η, |f η| ∂palmLaw := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let g (k : ℕ) (w : JointPath) := f (Y (k : ℝ≥0) w)
  have hg (k : ℕ) : Integrable (g k) root :=
    (DiscreteCorrector.measurePreserving_Y (k : ℝ≥0)).integrable_comp_of_integrable hf
  have he (k : ℕ) : (∫ w, |g k w| ∂root) = ∫ η, |f η| ∂palmLaw :=
    integral_abs_observation hf k
  have hs := integral_abs_scaled_sum_le (μ := root) (Finset.range n) (f := g)
    (fun k _ => hg k) (inv_nonneg.mpr hn0.le)
  refine hs.trans_eq ?_
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hn0.ne', one_mul]

private theorem integral_average_error_le {f g : Conf → ℝ}
    (hf : Integrable f palmLaw) (hg : Integrable g palmLaw) (n : ℕ) (hn : 0 < n) :
    (∫ w, |empiricalMean f n w - ∫ η, f η ∂palmLaw| ∂root) ≤
      (∫ w, |empiricalMean g n w - ∫ η, g η ∂palmLaw| ∂root) +
        2 * ∫ η, |f η - g η| ∂palmLaw := by
  let cf := ∫ η, f η ∂palmLaw
  let cg := ∫ η, g η ∂palmLaw
  let h := fun η => f η - g η
  have hi : Integrable h palmLaw := hf.sub hg
  have hmean : |cf-cg| ≤ ∫ η, |h η| ∂palmLaw := by
    rw [show cf-cg = ∫ η, h η ∂palmLaw from (integral_sub hf hg).symm]
    exact abs_integral_le_integral_abs
  have hpt (w : JointPath) :
      empiricalMean f n w - cf =
        (empiricalMean g n w - cg) + (empiricalMean h n w - (cf-cg)) := by
    simp only [empiricalMean, h, Finset.sum_sub_distrib, mul_sub]
    ring
  have hi' := (empiricalMean_integrable hi n).abs
  have hig : Integrable (fun w => |empiricalMean g n w - cg|) root :=
    ((empiricalMean_integrable hg n).sub (integrable_const cg)).abs
  calc
    _ ≤ ∫ w, |empiricalMean g n w-cg| + (|empiricalMean h n w| + |cf-cg|) ∂root := by
      apply integral_mono (((empiricalMean_integrable hf n).sub (integrable_const cf)).abs)
        (hig.add (hi'.add (integrable_const _)))
      intro w
      change |empiricalMean f n w - cf| ≤ |empiricalMean g n w - cg| +
        (|empiricalMean h n w| + |cf-cg|)
      rw [hpt]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
    _ ≤ _ := by
      change _ ≤ (∫ w, |empiricalMean g n w-cg| ∂root) + 2 * ∫ η, |h η| ∂palmLaw
      have hrest : Integrable (fun w => |empiricalMean h n w| + |cf-cg|) root :=
        hi'.add (integrable_const _)
      rw [integral_add hig hrest, integral_add hi' (integrable_const |cf-cg|),
        integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      linarith [integral_abs_empiricalMean_le hi n hn]

private theorem exists_bounded_approx {f : Conf → ℝ} (hf : Measurable f)
    (hfi : Integrable f palmLaw) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : Conf → ℝ) (C : ℝ), Measurable g ∧ (∀ η, ‖g η‖ ≤ C) ∧
      (∫ η, |f η-g η| ∂palmLaw) < ε := by
  let g (n : ℕ) (η : Conf) := if |f η| ≤ (n : ℝ) then f η else 0
  have hm (n : ℕ) : Measurable (g n) :=
    hf.ite (measurableSet_le hf.abs measurable_const) measurable_const
  have hlim : Tendsto (fun n => ∫ η, |f η - g n η| ∂palmLaw) atTop (𝓝 0) := by
    rw [← integral_zero]
    refine tendsto_integral_of_dominated_convergence (fun η => |f η|)
      (fun n => (hf.sub (hm n)).abs.aestronglyMeasurable) hfi.abs ?_ ?_
    · intro n
      exact Eventually.of_forall fun η => by by_cases h : |f η| ≤ (n : ℝ) <;> simp [g, h]
    · exact Eventually.of_forall fun η => by
        obtain ⟨N, hN⟩ := exists_nat_ge |f η|
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop N] with n hn
        simp [g, hN.trans (Nat.cast_le.mpr hn)]
  obtain ⟨n, hsmall⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨g n, n, hm n, ?_, hsmall⟩
  intro η
  by_cases h : |f η| ≤ (n : ℝ) <;> simp [g, h, Real.norm_eq_abs]

/-- Integrable Palm observables average to their Palm expectation under the counted root law. -/
theorem ginInf_l1Averages : L1Averages := by
  intro f hf hfi
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, C, hg, hC, hdist⟩ := exists_bounded_approx hf hfi (show 0 < ε/4 by positivity)
  have hg2 : MemLp g 2 palmLaw :=
    MemLp.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)
  have ht := (tendsto_root_average_of_memLp hg2).eventually
    (gt_mem_nhds (show 0 < ε/2 by positivity))
  filter_upwards [ht, eventually_gt_atTop 0] with n hn hn0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have h := integral_average_error_le hfi (hg2.integrable (by norm_num)) n hn0
  linarith


theorem ginInf_H7_with_averages : Ginibre.Fluct.H7 ∧ Palm.FixedSpace ∧ L1Averages :=
  ⟨Ginibre.Fluct.ginInf_H7, ginInf_fixedSpace, ginInf_l1Averages⟩

end Ginibre.Fluct.CovAvg
