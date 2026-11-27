import Ginibre.Fluct.DiscreteCorrector
import Ginibre.Fluct.MartingaleArray
import Ginibre.Fluct.PalmFactorialCore
import Ginibre.Dyn.DyadicSurvival
import Ginibre.Dirichlet.QCRepresentatives

/-! Relative form estimates and versions for the counted rooted environment. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace BigOperators ProbabilityTheory
open Ginibre.Dyn
open Ginibre.ConfSpace (Conf)
open GinibrePalm (palmLaw)
open Ginibre.Dirichlet (ClosedForm)
open Ginibre.Dirichlet.BoundedResolventSpectrum
  (UnitInterval formCfc heatFunction heatFunction_bounds formCfc_mul formCfc_one formCfc_sub
    semigroup_eq_cfc norm_sq_formCfc integral_scalarMeasure)
open Ginibre.Dyn.RelativeForm (V RelDom relativeForm semigroup)
open JointCovariance (JointPath)
open Ginibre.Fluct.DiscreteCorrector (measurePreserving_Y)

namespace Ginibre.Fluct

local notation "value" => relativeForm.incl
local notation "E" => relativeForm.energy

def QCPath (j : RelDom) (f : Conf → ℝ) (v : JointPath → C(ℝ≥0, ℝ)) : Prop :=
  relativeForm.IsQRep (value j) f ∧ Measurable v ∧
  (∀ᵐ w ∂root, ∀ t : ℝ≥0, v w t = f (Y t w)) ∧
  ∀ t : ℝ≥0, Measurable[pairPast t] (fun w => v w t)

def IntervalSup (v : JointPath → C(ℝ≥0, ℝ)) (a b : ℝ≥0) (w : JointPath) : ℝ :=
  sSup ((fun t : ℝ≥0 => |v w t|) '' Icc a b)

def FiniteMeshMaximal : Prop :=
  ∀ (j : RelDom) (n : ℕ) (a : ℝ≥0),
    let v : JointPath → ℝ := fun w =>
      ⨆ k : Fin (n+1), |value j (Y (a + (k.val : ℝ≥0) / n) w)|
    MemLp v 2 root ∧ (∫ w, (v w)^2 ∂root) ≤ 2 * ‖value j‖^2 + 32 * E j j

def H7Version : Prop :=
  ∀ j : RelDom, ∃ (f : Conf → ℝ) (v : JointPath → C(ℝ≥0, ℝ)),
    QCPath j f v

def H7MaximalEstimate : Prop :=
  ∀ j : RelDom, ∀ (f : Conf → ℝ) (v : JointPath → C(ℝ≥0, ℝ)), QCPath j f v →
    ∀ a : ℝ≥0, MemLp (IntervalSup v a (a + 1)) 2 root ∧
    (∫ w, (IntervalSup v a (a+1) w)^2 ∂root) ≤
      2 * ‖value j‖^2 + 32 * E j j

def H7 : Prop :=
  ∀ j : RelDom, ∃ (f : Conf → ℝ) (v : JointPath → C(ℝ≥0, ℝ)),
    QCPath j f v ∧
    (∀ a : ℝ≥0, MemLp (IntervalSup v a (a+1)) 2 root) ∧
    ∀ a b : ℝ≥0 → ℝ≥0, (∀ L, a L ≤ b L) →
      (∃ c : ℝ≥0, ∀ᶠ L in atTop, b L - a L ≤ c * L) →
      InProb root atTop (fun (L : ℝ≥0) w => (Real.sqrt (L : ℝ))⁻¹ * IntervalSup v (a L) (b L) w) 0

def RelativeMarkovContraction : Prop := relativeForm.IsDirichlet

namespace RelativePathVersions

-- The bounded lifting argument of Dirichlet/SemigroupSmoothing.
section BoundedLift
variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem lift_bounded_limit (i : D →L[ℝ] H) (v : ℕ → D) {R : ℝ} {y : H}
    (hb : ∀ n, ‖v n‖ ≤ R) (hy : Tendsto (fun n => i (v n)) atTop (𝓝 y)) :
    ∃ z : D, i z = y ∧ ‖z‖ ≤ R := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let C (n : ℕ) := Metric.closedBall (0 : D) R ∩ i ⁻¹' Metric.closedBall y (ε n)
  have hclosed n : IsClosed (C n) := Metric.isClosed_closedBall.inter
    (Metric.isClosed_closedBall.preimage i.continuous)
  have hconvex n : Convex ℝ (C n) := (convex_closedBall _ _).inter
    ((convex_closedBall y (ε n)).linear_preimage i.toLinearMap)
  have hne n : (C n).Nonempty := by
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hy (ε n) (by dsimp [ε]; positivity)
    exact ⟨v k, by simpa using hb k, (hk k le_rfl).le⟩
  have hnest {n m : ℕ} (hnm : n ≤ m) : C m ⊆ C n := by
    intro z hz
    refine ⟨hz.1, (show dist (i z) y ≤ ε m from hz.2).trans ?_⟩
    dsimp [ε]
    gcongr
  choose z hz hmin using fun n => exists_norm_eq_iInf_of_complete_convex
    (hne n) (hclosed n).isComplete (hconvex n) (0 : D)
  have hnorm n : ‖z n‖ ≤ R := by simpa using (hz n).1
  let b (n : ℕ) := ‖z n‖ ^ 2
  have hdist {n m : ℕ} (hnm : n ≤ m) : dist (z n) (z m) ^ 2 ≤ b m - b n := by
    have hp := (norm_eq_iInf_iff_real_inner_le_zero (hconvex n) (hz n)).mp
      (hmin n) (z m) (hnest hnm (hz m))
    simp only [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hp
    rw [dist_eq_norm, norm_sub_sq_real]
    dsimp [b]
    linarith
  have hmono : Monotone b := fun n m hnm => by linarith [hdist hnm, sq_nonneg (dist (z n) (z m))]
  have hbounded : BddAbove (range b) :=
    ⟨R ^ 2, forall_mem_range.mpr fun n => by dsimp [b]; gcongr; exact hnorm n⟩
  have hlim := tendsto_atTop_ciSup hmono hbounded
  have hc : CauchySeq z := by
    apply cauchySeq_of_le_tendsto_0' (fun n => Real.sqrt ((⨆ k, b k) - b n))
    · intro n m hnm
      exact Real.le_sqrt_of_sq_le ((hdist hnm).trans
        (sub_le_sub_right (le_ciSup hbounded m) _))
    · simpa using (tendsto_const_nhds (x := ⨆ k, b k) |>.sub hlim).sqrt
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hc
  have hall n : u ∈ C n := (hclosed n).mem_of_tendsto hu
    ((eventually_ge_atTop n).mono fun m hm => hnest hm (hz m))
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd : dist (i u) y ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds he fun n => (hall n).2
  exact ⟨u, dist_le_zero.mp hd, by simpa using (hall 0).1⟩

end BoundedLift

/-- Quadratic loss of the pinned relative semigroup at time t. -/
def loss (t : ℝ≥0) (f : V) : ℝ := inner ℝ f (f - semigroup t f)

private def lossRoot (t : ℝ≥0) : C(UnitInterval, ℝ) :=
  ⟨fun r => Real.sqrt (1 - heatFunction t r), (continuous_const.sub (heatFunction t).continuous).sqrt⟩

private theorem loss_norm (t : ℝ≥0) (f : V) :
    loss t f = ‖formCfc relativeForm (lossRoot t) f‖^2 := by
  rw [norm_sq_formCfc]
  have h : (fun r : UnitInterval => (lossRoot t r)^2) =
      ⇑((1 : C(UnitInterval, ℝ)) - heatFunction t) := by
    funext r
    exact Real.sq_sqrt (sub_nonneg.mpr (heatFunction_bounds t r).2)
  rw [h, integral_scalarMeasure, formCfc_sub, formCfc_one, ← semigroup_eq_cfc]
  rfl

private theorem loss_smoothed_le (s t : ℝ≥0) (f : V) :
    loss t (semigroup s f) ≤ loss t f := by
  rw [loss_norm, loss_norm]
  have commute : formCfc relativeForm (lossRoot t) (semigroup s f) =
      semigroup s (formCfc relativeForm (lossRoot t) f) := by
    change formCfc relativeForm (lossRoot t) (relativeForm.semigroup s f) =
      relativeForm.semigroup s (formCfc relativeForm (lossRoot t) f)
    rw [semigroup_eq_cfc]
    change (formCfc relativeForm (lossRoot t) * formCfc relativeForm (heatFunction s)) f =
      (formCfc relativeForm (heatFunction s) * formCfc relativeForm (lossRoot t)) f
    rw [← formCfc_mul, ← formCfc_mul, mul_comm]
  rw [commute]
  exact pow_le_pow_left₀ (norm_nonneg _) (relativeForm.semigroup_bound _ _) 2

private theorem energy_le_of_loss {f : V} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ t : ℝ≥0, 0 < t → loss t f ≤ (t : ℝ) * B) :
    ∃ j : RelDom, value j = f ∧ E j j ≤ B := by
  let t (n : ℕ) : ℝ≥0 := 1 / (n+1)
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have hlim : Tendsto t atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hright : Tendsto (fun n => (t n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mpr hlim, Eventually.of_forall ht⟩
  choose U hU _ using fun n => relativeForm.semigroup_smoothing (t n) (ht n)
  have he (n : ℕ) : value (U n f) = semigroup (t n) f := DFunLike.congr_fun (hU n) f
  have henergy (n : ℕ) : E (U n f) (U n f) ≤ B := by
    apply le_of_tendsto' ((Ginibre.Dirichlet.LocalHuntContinuity.bilinear_secant
      relativeForm (U n f) (U n f)).comp hright)
    intro m
    simp only [Function.comp_apply, Real.toNNReal_coe, he]
    rw [real_inner_comm]
    have hh := (loss_smoothed_le (t n) (t m) f).trans (hb (t m) (ht m))
    change (t m : ℝ)⁻¹ * loss (t m) (semigroup (t n) f) ≤ B
    exact (inv_mul_le_iff₀ (show (0 : ℝ) < t m from ht m)).2 (by simpa [mul_comm] using hh)
  have hvalue : Tendsto (fun n => value (U n f)) atTop (𝓝 f) := by
    simpa only [he, relativeForm.semigroup_zero, one_apply_eq_self, Function.comp_def] using
      (relativeForm.semigroup_continuous f).continuousAt.tendsto.comp hlim
  have hnorm (n : ℕ) : ‖U n f‖ ≤ Real.sqrt (‖f‖^2 + B) := by
    apply Real.le_sqrt_of_sq_le
    rw [relativeForm.graph_norm_sq, he]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (relativeForm.semigroup_bound _ _) _)
      (henergy n)
  obtain ⟨j,hj,hgraph⟩ := lift_bounded_limit value (fun n => U n f) hnorm hvalue
  refine ⟨j, hj, ?_⟩
  have hsq := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hgraph
  rwa [relativeForm.graph_norm_sq, hj, Real.sq_sqrt (by positivity), add_le_add_iff_left] at hsq

private theorem eval_memLp (f : V) (t : ℝ≥0) :
    MemLp (fun w => f (Y t w)) 2 root :=
  (Lp.memLp f).comp_measurePreserving (measurePreserving_Y t)

private theorem eval_integral_sq (f : V) (t : ℝ≥0) :
    (∫ w, (f (Y t w))^2 ∂root) = ‖f‖^2 := by
  have h := (L2.inner_def (𝕜 := ℝ) f f)
  rw [real_inner_self_eq_norm_sq] at h
  change (∫ w, (f (Y t w))^2 ∂root) = _
  rw [← integral_map (measurePreserving_Y t).measurable.aemeasurable
    ((Lp.stronglyMeasurable f).measurable.pow_const 2).aestronglyMeasurable, (measurePreserving_Y t).map_eq]
  simpa [Real.inner_apply, pow_two] using h.symm

/-- The closed two-time identity gives the secant of the pinned relative
form as half the rooted squared difference. -/
theorem square_increment (f : V) (s t : ℝ≥0) (hst : s ≤ t) :
    (∫ w, (f (Y t w) - f (Y s w))^2 ∂root) = 2 * loss (t-s) f := by
  have ht := eval_memLp f t
  have hs := eval_memLp f s
  have h1 : Integrable (fun w => (f (Y t w))^2) root := ht.integrable_sq
  have h2 : Integrable (fun w => (f (Y s w))^2) root := hs.integrable_sq
  have h3 : Integrable (fun w => f (Y s w) * f (Y t w)) root := hs.integrable_mul ht
  have hc := (EnvironmentRowIdentification.ginInf_twoTimeIdentification.2.2.2 f f s t hst).2
  have hexpand (w : JointPath) : (f (Y t w) - f (Y s w))^2 =
      (f (Y t w))^2 + (f (Y s w))^2 - 2 * (f (Y s w) * f (Y t w)) := by ring
  simp_rw [hexpand]
  calc
    _ = ((∫ w, (f (Y t w))^2 ∂root) + (∫ w, (f (Y s w))^2 ∂root)) -
        2 * (∫ w, f (Y s w) * f (Y t w) ∂root) := by
      exact (integral_sub (h1.add h2) (h3.const_mul 2)).trans
        (by simp only [Pi.add_apply]; rw [integral_add h1 h2, integral_const_mul])
    _ = _ := by
      change (∫ w, f (Y s w) * f (Y t w) ∂root) = _ at hc
      rw [eval_integral_sq, eval_integral_sq, hc, loss, inner_sub_right,
        real_inner_self_eq_norm_sq]
      ring

private theorem ae_eval {f g : Conf → ℝ} (h : f =ᵐ[palmLaw] g) (t : ℝ≥0) :
    ∀ᵐ w ∂root, f (Y t w) = g (Y t w) :=
  (measurePreserving_Y t).quasiMeasurePreserving.ae h

private theorem loss_comp_le (f g : V) (c : ℝ → ℝ) (hc : LipschitzWith 1 c)
    (hfg : ⇑g =ᵐ[palmLaw] c ∘ f) (t : ℝ≥0) : loss t g ≤ loss t f := by
  have ha (r : ℝ≥0) : ∀ᵐ w ∂root, g (Y r w) = c (f (Y r w)) := ae_eval hfg r
  have hi : Integrable (fun w => (f (Y t w) - f (Y 0 w))^2) root :=
    ((eval_memLp f t).sub (eval_memLp f 0)).integrable_sq
  have h : (∫ w, (g (Y t w) - g (Y 0 w))^2 ∂root) ≤
      ∫ w, (f (Y t w) - f (Y 0 w))^2 ∂root := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi
    filter_upwards [ha t, ha 0] with w h₁ h₂
    rw [h₁, h₂, ← sq_abs (c _ - c _), ← sq_abs (f _ - f _)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        hc.dist_le_mul (f (Y t w)) (f (Y 0 w))) 2
  rw [square_increment _ _ _ zero_le, square_increment _ _ _ zero_le, tsub_zero] at h
  linarith

/-- A normal contraction acts on the pinned relative form. This follows from
pointwise contraction of the actual two-time increments and graph closedness. -/
theorem normalContraction (j : RelDom) (c : ℝ → ℝ) (hc : LipschitzWith 1 c) (h0 : c 0 = 0) :
    ∃ k : RelDom, (∀ᵐ η ∂palmLaw, value k η = c (value j η)) ∧ E k k ≤ E j j := by
  let f : V := value j
  have hmem : MemLp (c ∘ f) 2 palmLaw := hc.comp_memLp h0 (Lp.memLp f)
  let g : V := hmem.toLp (c ∘ f)
  have hbound (t : ℝ≥0) (_ : 0 < t) : loss t g ≤ (t : ℝ) * E j j :=
    (loss_comp_le f g c hc hmem.coeFn_toLp t).trans (DyadicSurvival.semigroup_loss_le relativeForm t j)
  obtain ⟨k,hk,henergy⟩ := energy_le_of_loss (relativeForm.nonneg j) hbound
  exact ⟨k, hk ▸ hmem.coeFn_toLp, henergy⟩

end RelativePathVersions

theorem ginInf_relativeMarkovContraction : RelativeMarkovContraction :=
  relativeForm.isDirichlet_of_normalContractions RelativePathVersions.normalContraction


/-- The open bad set of a continuous difference has a clipped, nonnegative
admissible majorant, with the sharp graph-norm cost. -/
theorem cap_abs_gt_le_clipped (j : RelDom) (g : C(Conf, ℝ))
    (hg : value j =ᵐ[palmLaw] g) {a : ℝ} (ha : 0 < a) :
    relativeForm.cap {η | a < |g η|} ≤ ENNReal.ofReal ((‖j‖ / a)^2) := by
  let c : ℝ → ℝ := fun x => min 1 |x|
  have habs : LipschitzWith 1 (abs : ℝ → ℝ) := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x y
  have hc : LipschitzWith 1 c := habs.const_min 1
  have h0 : c 0 = 0 := by simp [c]
  obtain ⟨u,hu,hE⟩ := RelativePathVersions.normalContraction (a⁻¹ • j) c hc h0
  have hsmul : value (a⁻¹ • j) =ᵐ[palmLaw] fun x => a⁻¹ * g x := by
    rw [map_smul]
    exact (Lp.coeFn_smul _ _).trans (hg.mono fun x hx => by
      rw [Pi.smul_apply, smul_eq_mul,hx])
  have had : u ∈ relativeForm.admissible {η | a < |g η|} := by
    filter_upwards [hu,hsmul] with x hv hx hgt
    change a < |g x| at hgt
    rw [hv,hx,show c (a⁻¹ * g x) = min 1 (|g x| / a) by
      simp [c,abs_mul,abs_of_pos ha,div_eq_inv_mul]]
    exact le_min le_rfl ((one_le_div ha).mpr hgt.le)
  have hval : ‖value u‖ ≤ ‖value (a⁻¹ • j)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hu] with x hx
    simp only [Real.norm_eq_abs,hx,c]
    rw [abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
    exact min_le_right _ _
  have hn : ‖u‖^2 ≤ ‖a⁻¹ • j‖^2 := by
    rw [relativeForm.graph_norm_sq, relativeForm.graph_norm_sq]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hval 2) hE
  rw [relativeForm.cap_eq_capOpen (isOpen_lt continuous_const g.continuous.abs)]
  refine (relativeForm.capOpen_le had).trans (ENNReal.ofReal_le_ofReal ?_)
  simpa only [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),div_eq_inv_mul] using hn

/-- A Borel quasi-continuous state representative of every vector in the
literal relative graph closure. -/
theorem exists_relative_qrep (j : RelDom) : ∃ f : Conf → ℝ, relativeForm.IsQRep (value j) f := by
  refine relativeForm.exists_qrep ginInf_relativeMarkovContraction ?_ j
  apply Palm.continuousFormCore.mono
  rintro u ⟨f,hf,hu⟩
  exact ⟨⟨f,hf⟩,hu⟩

namespace RelativePathVersions

private def symmetrizedMultiplier (h : ℝ≥0) : C(UnitInterval, ℝ) :=
  ⟨fun r => 2 / (1 + heatFunction h r),
    continuous_const.div (continuous_const.add (heatFunction h).continuous)
      (fun r => by linarith [(heatFunction_bounds h r).1])⟩

/-- Resolvent at minus one of the one-step heat operator, normalized by two. -/
def meshPotential (h : ℝ≥0) (f : V) : V :=
  formCfc relativeForm (symmetrizedMultiplier h) f

theorem meshPotential_spec (h : ℝ≥0) (f : V) :
    meshPotential h f + semigroup h (meshPotential h f) = (2:ℝ) • f := by
  have hf : ((1 : C(UnitInterval, ℝ)) + heatFunction h) * symmetrizedMultiplier h =
      (2 : ℝ) • (1 : C(UnitInterval, ℝ)) := by
    ext r
    change (1 + heatFunction h r) * (2 / (1 + heatFunction h r)) = 2 * 1
    field_simp [(show 1 + heatFunction h r ≠ 0 by linarith [(heatFunction_bounds h r).1])]
  have H := congrArg (fun p : C(UnitInterval, ℝ) => formCfc relativeForm p f) hf
  simp only [formCfc_mul, formCfc_one,
    Ginibre.Dirichlet.BoundedResolventSpectrum.formCfc_add,
    Ginibre.Dirichlet.BoundedResolventSpectrum.formCfc_smul,
    mul_apply_eq_comp, add_apply,
    smul_apply, one_apply_eq_self] at H
  change meshPotential h f + relativeForm.semigroup h (meshPotential h f) = _
  rw [semigroup_eq_cfc]
  exact H

private theorem tanh_le_self (x : ℝ) (hx : 0 ≤ x) :
    2 * (1 - Real.exp (-x)) / (1 + Real.exp (-x)) ≤ x := by
  let g := fun x : ℝ => x - 2 * (1 - Real.exp (-x)) / (1 + Real.exp (-x))
  have hd (y : ℝ) : HasDerivAt g (1 - 4 * Real.exp (-y) / (1 + Real.exp (-y))^2) y := by
    have he := (hasDerivAt_neg y).exp
    have h1 := (hasDerivAt_const y (1:ℝ)).sub he
    have h2 := (hasDerivAt_const y (1:ℝ)).add he
    have hn : 1 + Real.exp (-y) ≠ 0 := by positivity
    convert (hasDerivAt_id y).sub (((h1.const_mul 2).div h2 hn)) using 1
    · rfl
    · simp only [Pi.add_apply, Pi.sub_apply, mul_neg_one, sub_neg_eq_add, zero_add]
      field_simp [hn]
      ring
  have hm : Monotone g := monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => by
    rw [(hd t).deriv]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (1 - Real.exp (-t))]
  have hh := hm hx
  change g 0 ≤ g x at hh
  have h0 : g 0 = 0 := by norm_num [g]
  linarith [hh, show g x = x - 2 * (1 - Real.exp (-x)) / (1 + Real.exp (-x)) from rfl]


section Doob

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Running absolute maximum over times 0 through n. -/
def peak (M : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun w => |M 0 w|
  | k+1 => fun w => max (peak M k w) |M (k+1) w|

private def peakGain (M : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => peak M 0
  | k+1 => peak M (k+1) - peak M k

omit mΩ in
private theorem peak_nonneg (M : ℕ → Ω → ℝ) (k : ℕ) (w : Ω) :
    0 ≤ peak M k w := by
  induction k with
  | zero => exact abs_nonneg _
  | succ k ih => exact ih.trans (le_max_left _ _)

omit mΩ in
private theorem abs_le_peak (M : ℕ → Ω → ℝ) {k n : ℕ} (h : k ≤ n) (w : Ω) :
    |M k w| ≤ peak M n w := by
  induction n with
  | zero => cases Nat.eq_zero_of_le_zero h; rfl
  | succ n ih =>
    by_cases e : k = n+1
    · subst k
      exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

omit mΩ in
private theorem peak_le (M : ℕ → Ω → ℝ) {n : ℕ} (w : Ω) {C : ℝ}
    (h : ∀ k ≤ n, |M k w| ≤ C) : peak M n w ≤ C := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    exact max_le (ih fun k hk => h k (hk.trans (Nat.le_succ n))) (h _ le_rfl)

omit [IsFiniteMeasure μ] in
private theorem peak_memLp (M : ℕ → Ω → ℝ) (hM : ∀ n, MemLp (M n) 2 μ) (n : ℕ) :
    MemLp (peak M n) 2 μ := by
  induction n with
  | zero => exact (hM 0).abs
  | succ n ih => exact ih.sup ((hM (n+1)).abs)

omit [IsFiniteMeasure μ] in
private theorem peak_measurable {F : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M F μ) (n : ℕ) : Measurable[F n] (peak M n) := by
  induction n with
  | zero =>
    have h : Measurable[F 0] (M 0) := (hM.stronglyMeasurable 0).measurable
    exact @Measurable.abs ℝ Ω _ _ (F 0) (M 0) _ _ _ h
  | succ n ih =>
    have h : Measurable[F (n+1)] (M (n+1)) := (hM.stronglyMeasurable (n+1)).measurable
    have ha : Measurable[F (n+1)] (fun w => |M (n+1) w|) :=
      @Measurable.abs ℝ Ω _ _ (F (n+1)) (M (n+1)) _ _ _ h
    exact (ih.mono (F.mono (Nat.le_succ n)) le_rfl).max ha

omit [IsFiniteMeasure μ] in
private theorem peakGain_memLp (M : ℕ → Ω → ℝ) (hM : ∀ n, MemLp (M n) 2 μ) (n : ℕ) :
    MemLp (peakGain M n) 2 μ := by
  cases n with
  | zero => exact peak_memLp M hM 0
  | succ n => exact (peak_memLp M hM (n+1)).sub (peak_memLp M hM n)

omit [IsFiniteMeasure μ] in
private theorem peakGain_measurable {F : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M F μ) (n : ℕ) : Measurable[F n] (peakGain M n) := by
  cases n with
  | zero => exact peak_measurable hM 0
  | succ n =>
    exact (peak_measurable hM (n+1)).sub
      ((peak_measurable hM n).mono (F.mono (Nat.le_succ n)) le_rfl)

omit mΩ in
private theorem peakGain_nonneg (M : ℕ → Ω → ℝ) (k : ℕ) (w : Ω) :
    0 ≤ peakGain M k w := by
  cases k with
  | zero => exact peak_nonneg M 0 w
  | succ k => exact sub_nonneg.mpr (le_max_left _ _)

omit mΩ in
private theorem peakGain_sum (M : ℕ → Ω → ℝ) (n : ℕ) (w : Ω) :
    ∑ k ∈ Finset.range (n+1), peakGain M k w = peak M n w := by
  induction n with
  | zero => simp [peakGain]
  | succ n ih => rw [Finset.sum_range_succ, ih]; simp [peakGain]

omit mΩ in
private theorem peak_sq_le (M : ℕ → Ω → ℝ) (n : ℕ) (w : Ω) :
    (peak M n w)^2 ≤ 2 * ∑ k ∈ Finset.range (n+1), peakGain M k w * |M k w| := by
  induction n with
  | zero =>
    change |M 0 w|^2 ≤ 2 * (∑ k ∈ Finset.range 1, peakGain M k w * |M k w|)
    rw [Finset.sum_range_one]
    change |M 0 w|^2 ≤ 2 * (|M 0 w| * |M 0 w|)
    nlinarith [sq_nonneg |M 0 w|]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    change (peak M (n+1) w)^2 ≤ 2 * ((∑ k ∈ Finset.range (n+1),
      peakGain M k w * |M k w|) + (peak M (n+1) w - peak M n w) * |M (n+1) w|)
    cases le_total (peak M n w) |M (n+1) w| with
    | inl h =>
      rw [show peak M (n+1) w = |M (n+1) w| from max_eq_right h]
      nlinarith [sq_nonneg (|M (n+1) w| - peak M n w)]
    | inr h =>
      rw [show peak M (n+1) w = peak M n w from max_eq_left h]
      linarith

private theorem integral_gain_abs_le {F : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hm : Martingale M F μ) (hM : ∀ n, MemLp (M n) 2 μ)
    {k n : ℕ} (hkn : k ≤ n) :
    (∫ w, peakGain M k w * |M k w| ∂μ) ≤ ∫ w, peakGain M k w * |M n w| ∂μ := by
  have hg := peakGain_memLp M hM k
  have hi := hg.integrable_mul (hM n).abs
  have hpull := condExp_mul_of_stronglyMeasurable_left (peakGain_measurable hm k).stronglyMeasurable
    hi ((hM n).abs.integrable (by norm_num))
  have hbound : (fun w => peakGain M k w * |M k w|) ≤ᵐ[μ]
      μ[(fun w => peakGain M k w * |M n w|) | F k] := by
    filter_upwards [hm.condExp_ae_eq hkn, abs_condExp_ae_le_condExp_abs
        (μ := μ) (m := F k) (M n), hpull] with w h1 h2 h3
    change |μ[M n|F k] w| ≤ μ[(fun w => |M n w|)|F k] w at h2
    rw [h1] at h2
    change μ[(fun w => peakGain M k w * |M n w|) | F k] w =
      peakGain M k w * μ[(fun w => |M n w|) | F k] w at h3
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2 (peakGain_nonneg M k w)
  exact (integral_mono_ae (hg.integrable_mul (hM k).abs) integrable_condExp hbound).trans_eq
    (integral_condExp (F.le k))

/-- Discrete Doob L² inequality, obtained by weighting the terminal absolute
value by successive gains of the running maximum. -/
theorem peak_L2 {F : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hm : Martingale M F μ) (hM : ∀ n, MemLp (M n) 2 μ) (n : ℕ) :
    (∫ w, (peak M n w)^2 ∂μ) ≤ 4 * ∫ w, (M n w)^2 ∂μ := by
  have hP := peak_memLp M hM n
  have hgain (k j : ℕ) : Integrable (fun w => peakGain M k w * |M j w|) μ :=
    (peakGain_memLp M hM k).integrable_mul (hM j).abs
  have hT : (∫ w, (peak M n w)^2 ∂μ) ≤ 2 * ∫ w, peak M n w * |M n w| ∂μ := by
    calc
      _ ≤ ∫ w, 2 * ∑ k ∈ Finset.range (n+1), peakGain M k w * |M k w| ∂μ :=
        integral_mono (hP.integrable_sq) ((integrable_finsetSum _ fun k _ => hgain k k).const_mul 2)
          (peak_sq_le M n)
      _ = 2 * ∑ k ∈ Finset.range (n+1), ∫ w, peakGain M k w * |M k w| ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ => hgain k k]
      _ ≤ 2 * ∑ k ∈ Finset.range (n+1), ∫ w, peakGain M k w * |M n w| ∂μ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
          integral_gain_abs_le hm hM (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (by norm_num)
      _ = _ := by
        rw [← integral_finsetSum _ (fun k _ => hgain k n)]
        simp_rw [← Finset.sum_mul, peakGain_sum]
  have hB : (∫ w, 2 * (peak M n w * |M n w|) ∂μ) ≤
      ∫ w, (peak M n w)^2/2 + 2*(M n w)^2 ∂μ := by
    apply integral_mono ((hP.integrable_mul (hM n).abs).const_mul 2)
      ((hP.integrable_sq.div_const 2).add ((hM n).integrable_sq.const_mul 2))
    intro w
    change 2 * (peak M n w * |M n w|) ≤ (peak M n w)^2/2 + 2*(M n w)^2
    rw [← sq_abs (M n w)]
    nlinarith [sq_nonneg (peak M n w - 2*|M n w|)]
  rw [integral_const_mul, integral_add (hP.integrable_sq.div_const 2)
    ((hM n).integrable_sq.const_mul 2), integral_div, integral_const_mul] at hB
  linarith

end Doob


open Ginibre.Dirichlet.BoundedResolventSpectrum
  (decay decay_nonneg heatFunction_posCoord scalarMeasure scalarMeasure_zero
    spectralMeasure measurable_decay energy_eq_spectral_integral)

private theorem innovation_loss (f : V) (h : ℝ≥0) :
    ‖f‖^2 - ‖semigroup h f‖^2 = loss (h+h) f := by
  unfold loss
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  change _ = ‖f‖^2 - inner ℝ f (relativeForm.semigroup (h+h) f)
  rw [relativeForm.semigroup_add]
  change _ = ‖f‖^2 - inner ℝ f (semigroup h (semigroup h f))
  rw [← relativeForm.semigroup_symm, real_inner_self_eq_norm_sq]

private theorem mesh_multiplier_bound (h : ℝ≥0) (r : UnitInterval) (hr : 0 < (r : ℝ)) :
    (lossRoot (h+h) r * symmetrizedMultiplier h r)^2 ≤ (2 * (h : ℝ)) * decay r := by
  let x := (h : ℝ) * decay r
  let p := Real.exp (-x)
  have hp : 0 < p := Real.exp_pos _
  have hx : 0 ≤ x := mul_nonneg h.coe_nonneg (decay_nonneg r)
  have hp2 : heatFunction (h+h) r = p^2 := by
    rw [heatFunction_posCoord _ _ hr, pow_two, ← Real.exp_add, NNReal.coe_add]
    dsimp [x,p]
    congr 1
    ring
  have hp1 : heatFunction h r = p := by
    rw [heatFunction_posCoord _ _ hr, neg_mul]
  change (Real.sqrt (1 - heatFunction (h+h) r) * (2 / (1 + heatFunction h r)))^2 ≤ _
  have hnn := sub_nonneg.mpr (heatFunction_bounds (h+h) r).2
  rw [mul_pow, Real.sq_sqrt hnn, hp1, hp2]
  have he : (1-p^2) * (2/(1+p))^2 = 2 * (2 * (1-p)/(1+p)) := by
    field_simp [(show 1+p ≠ 0 by positivity)]
    ring
  rw [he, mul_assoc]
  exact mul_le_mul_of_nonneg_left (tanh_le_self x hx) (by norm_num)

/-- The one-step innovation of the symmetrized mesh potential has variance
at most twice the physical mesh length times the original form energy. -/
theorem meshPotential_innovation_bound (h : ℝ≥0) (j : RelDom) :
    let f := meshPotential h (value j)
    ‖f‖^2 - ‖semigroup h f‖^2 ≤ (2 * (h : ℝ)) * E j j := by
  intro f
  rw [innovation_loss, loss_norm, show f = formCfc relativeForm (symmetrizedMultiplier h) (value j) from rfl]
  change ‖(formCfc relativeForm (lossRoot (h+h)) *
    formCfc relativeForm (symmetrizedMultiplier h)) (value j)‖^2 ≤ _
  rw [← formCfc_mul, norm_sq_formCfc]
  have hE := energy_eq_spectral_integral relativeForm j
  have hi : Integrable decay (scalarMeasure relativeForm (value j)) := by
    apply (integrable_map_measure measurable_id.aestronglyMeasurable measurable_decay.aemeasurable).mp
    exact hE.1
  rw [hE.2]
  unfold spectralMeasure
  have hmap := integral_map (μ := scalarMeasure relativeForm (value j))
    measurable_decay.aemeasurable (f := id) measurable_id.aestronglyMeasurable
  simp only [id_eq] at hmap
  rw [hmap, ← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (hi.const_mul _)
  have hz : ∀ᵐ (r : UnitInterval) ∂(scalarMeasure relativeForm (value j)), 0 < (r : ℝ) := by
    rw [ae_iff]
    rw [show {r : UnitInterval | ¬0 < (r : ℝ)} = {r : UnitInterval | (r : ℝ) = 0} by
      ext r
      exact not_lt.trans ⟨fun hr => le_antisymm hr r.2.1, fun hr => hr.le⟩]
    exact scalarMeasure_zero relativeForm (value j)
  filter_upwards [hz] with r hr
  exact mesh_multiplier_bound h r hr


open Ginibre.Dirichlet.DiffusionUniqueness (ev past)
open Ginibre.Dirichlet.FiltrationTransportGeneric (ambient history_eval)
open Ginibre.Fluct.DiscreteCorrector (environment_conditional)

private theorem past_le {s : ℝ≥0} : past (X := TaggedCore.Lab) s ≤ ContinuousMap.measurableSpace :=
  iSup_le fun r : Iic s => (ContinuousMap.measurable_eval r.val).comap_le

private theorem past_mono {s t : ℝ≥0} (h : s ≤ t) :
    past (X := TaggedCore.Lab) s ≤ past (X := TaggedCore.Lab) t :=
  iSup_le fun r : Iic s => le_iSup_of_le ⟨r.val, r.property.trans h⟩ le_rfl

private theorem raw_eval_measurable {s t : ℝ≥0} (h : s ≤ t) :
    Measurable[past (X := TaggedCore.Lab) t] (Y s) :=
  (history_eval (ev (X := TaggedCore.Lab)) h).snd

private theorem trim_root :
    rootCompleted.trim (le_eventuallyMeasurableSpace :
      ContinuousMap.measurableSpace ≤ ambient root) = root := by
  ext A hA
  rw [trim_measurableSet_eq _ hA]
  exact Measure.completion_apply root A

private theorem raw_setIntegral {g : JointPath → ℝ} (hg : StronglyMeasurable g)
    {A : Set JointPath} (hA : MeasurableSet A) :
    (∫ w in A, g w ∂rootCompleted) = ∫ w in A, g w ∂root :=
  (setIntegral_trim le_eventuallyMeasurableSpace hg hA).trans
    (congrArg (fun μ : Measure JointPath => ∫ w in A, g w ∂μ) trim_root)

private theorem environment_raw_conditional (s t : ℝ≥0) (f : V) (A : Set JointPath)
    (hA : MeasurableSet[past (X := TaggedCore.Lab) s] A) :
    (∫ w in A, f (Y (s+t) w) ∂root) = ∫ w in A, semigroup t f (Y s w) ∂root := by
  have h := environment_conditional s t f A (le_eventuallyMeasurableSpace A hA)
  have h₁ : StronglyMeasurable (fun w => f (Y (s+t) w)) :=
    (Lp.stronglyMeasurable f).comp_measurable (measurePreserving_Y (s+t)).measurable
  have h₂ : StronglyMeasurable (fun w => semigroup t f (Y s w)) :=
    (Lp.stronglyMeasurable (semigroup t f)).comp_measurable (measurePreserving_Y s).measurable
  exact ((raw_setIntegral h₁ (past_le A hA)).symm.trans h).trans (raw_setIntegral h₂ (past_le A hA))

private def meshTime (h : ℝ≥0) (k : ℕ) : ℝ≥0 := (k : ℝ≥0) * h

private theorem meshTime_mono (h : ℝ≥0) : Monotone (meshTime h) :=
  fun _ _ hk => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) bot_le

private theorem meshTime_succ (h : ℝ≥0) (k : ℕ) :
    meshTime h (k+1) = meshTime h k + h := by simp [meshTime, Nat.cast_succ, add_mul]

private def meshFiltration (h : ℝ≥0) : Filtration ℕ (ContinuousMap.measurableSpace
    (X := ℝ≥0) (Y := TaggedCore.Lab)) where
  seq k := past (X := TaggedCore.Lab) (meshTime h k)
  mono' _ _ hk := past_mono (meshTime_mono h hk)
  le' _ := past_le

private def meshDiff (h : ℝ≥0) (f : V) (k : ℕ) (w : JointPath) : ℝ :=
  f (Y (meshTime h (k+1)) w) - semigroup h f (Y (meshTime h k) w)

private def meshMart (h : ℝ≥0) (f : V) (n : ℕ) (w : JointPath) : ℝ :=
  ∑ k ∈ Finset.range n, meshDiff h f k w

private theorem meshDiff_memLp (h : ℝ≥0) (f : V) (k : ℕ) :
    MemLp (meshDiff h f k) 2 root :=
  (eval_memLp _ _).sub (eval_memLp _ _)

private theorem meshMart_memLp (h : ℝ≥0) (f : V) (n : ℕ) :
    MemLp (meshMart h f n) 2 root :=
  memLp_finsetSum (Finset.range n) fun k _ => meshDiff_memLp h f k

private theorem meshMart_succ (h : ℝ≥0) (f : V) (n : ℕ) :
    meshMart h f (n+1) = meshMart h f n + meshDiff h f n := by
  funext w
  exact Finset.sum_range_succ _ _

private theorem meshMart_adapted (h : ℝ≥0) (f : V) (n : ℕ) :
    StronglyMeasurable[meshFiltration h n] (meshMart h f n) := by
  apply Measurable.stronglyMeasurable
  change Measurable[past (X := TaggedCore.Lab) (meshTime h n)] (meshMart h f n)
  unfold meshMart
  apply Finset.measurable_sum
  intro k hk
  have hk' : k + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  have hk'' : k ≤ n := le_trans (Nat.le_succ _) hk'
  have h₁ := (Lp.stronglyMeasurable f).measurable.comp
    (raw_eval_measurable (meshTime_mono h hk'))
  have h₂ := (Lp.stronglyMeasurable (semigroup h f)).measurable.comp
    (raw_eval_measurable (meshTime_mono h hk''))
  exact h₁.sub h₂

private theorem mesh_martingale (h : ℝ≥0) (f : V) :
    Martingale (meshMart h f) (meshFiltration h) root := by
  apply martingale_of_setIntegral_eq_succ (meshMart_adapted h f)
    (fun n => (meshMart_memLp h f n).integrable (by norm_num))
  intro n A hA
  have ht : MeasurableSet[past (X := TaggedCore.Lab) (meshTime h n)] A := hA
  have hpred := environment_raw_conditional (meshTime h n) h f A ht
  have h₁ := ((eval_memLp f (meshTime h (n+1))).integrable (by norm_num)).integrableOn (s := A)
  have h₂ := ((eval_memLp (semigroup h f) (meshTime h n)).integrable (by norm_num)).integrableOn (s := A)
  have hdiff : (∫ w in A, meshDiff h f n w ∂root) = 0 := by
    simp only [meshDiff, meshTime_succ] at *
    exact (integral_sub h₁ h₂).trans (sub_eq_zero.mpr hpred)
  rw [meshMart_succ]
  simp only [Pi.add_apply]
  rw [integral_add ((meshMart_memLp h f n).integrable (by norm_num)).integrableOn
    ((meshDiff_memLp h f n).integrable (by norm_num)).integrableOn, hdiff, add_zero]

private theorem meshDiff_variance (h : ℝ≥0) (f : V) (k : ℕ) :
    (∫ w, (meshDiff h f k w)^2 ∂root) = ‖f‖^2 - ‖semigroup h f‖^2 := by
  let p := semigroup h f
  let u := fun w => f (Y (meshTime h (k+1)) w)
  let v := fun w => p (Y (meshTime h k) w)
  have ht : meshTime h k ≤ meshTime h (k+1) := meshTime_mono h (Nat.le_succ k)
  have hh : meshTime h (k+1) - meshTime h k = h := by rw [meshTime_succ, add_tsub_cancel_left]
  have hc := (EnvironmentRowIdentification.rootLaw_twoTime p f ht).2
  change (∫ w, v w * u w ∂root) = _ at hc
  rw [hh, real_inner_self_eq_norm_sq] at hc
  have hu : Integrable (fun w => (u w)^2) root := (eval_memLp f _).integrable_sq
  have hv : Integrable (fun w => (v w)^2) root := (eval_memLp p _).integrable_sq
  have hu' : Integrable (fun w => v w * u w) root := (eval_memLp p _).integrable_mul (eval_memLp f _)
  change (∫ w, (u w - v w)^2 ∂root) = _
  calc
    _ = ∫ w, (u w)^2 + (v w)^2 - 2 * (v w * u w) ∂root :=
      integral_congr_ae (Eventually.of_forall fun _ => by ring)
    _ = _ := by
      have hsum := integral_sub (hu.add hv) (hu'.const_mul 2)
      simp only [Pi.add_apply] at hsum
      rw [hsum, integral_add hu hv, integral_const_mul,hc]
      dsimp only [u,v]
      rw [eval_integral_sq, eval_integral_sq]
      ring

private theorem meshMart_cross_zero (h : ℝ≥0) (f : V) (n : ℕ) :
    (∫ w, meshMart h f n w * meshDiff h f n w ∂root) = 0 := by
  let F := meshFiltration h
  have hm := mesh_martingale h f
  have hM (n : ℕ) := (meshMart_memLp h f n).integrable (by norm_num)
  have hd : root[meshDiff h f n | F n] =ᵐ[root] 0 := by
    have hs := condExp_sub (hM (n+1)) (hM n) (F n)
    have he : meshDiff h f n = meshMart h f (n+1) - meshMart h f n := by rw [meshMart_succ, add_sub_cancel_left]
    rw [he]
    refine hs.trans ?_
    filter_upwards [hm.condExp_ae_eq (Nat.le_succ n),hm.condExp_ae_eq (le_refl n)] with w h1 h2
    change root[meshMart h f (n+1) | meshFiltration h n] w -
      root[meshMart h f n | meshFiltration h n] w = 0
    rw [h1,h2,sub_self]
  have hi := (meshMart_memLp h f n).integrable_mul (meshDiff_memLp h f n)
  have hc := condExp_mul_of_stronglyMeasurable_left (meshMart_adapted h f n) hi
    ((meshDiff_memLp h f n).integrable (by norm_num))
  rw [← integral_condExp (F.le n)]
  apply integral_eq_zero_of_ae
  filter_upwards [hc,hd] with w h1 h2
  change root[meshMart h f n * meshDiff h f n | F n] w = 0
  rw [h1,Pi.mul_apply,h2,Pi.zero_apply,mul_zero]

private theorem meshMart_variance (h : ℝ≥0) (f : V) (n : ℕ) :
    (∫ w, (meshMart h f n w)^2 ∂root) = n * (‖f‖^2 - ‖semigroup h f‖^2) := by
  induction n with
  | zero => simp [meshMart]
  | succ n ih =>
    let u := meshMart h f n
    let v := meshDiff h f n
    have h1 : Integrable (fun w => (u w)^2) root := (meshMart_memLp h f n).integrable_sq
    have h2 : Integrable (fun w => (v w)^2) root := (meshDiff_memLp h f n).integrable_sq
    have h3 : Integrable (fun w => u w * v w) root :=
      (meshMart_memLp h f n).integrable_mul (meshDiff_memLp h f n)
    rw [meshMart_succ]
    calc
      _ = ∫ w, (u w)^2 + (v w)^2 + 2 * (u w * v w) ∂root :=
        integral_congr_ae (Eventually.of_forall fun _ => by simp only [Pi.add_apply]; ring)
      _ = _ := by
        have hsum := integral_add (h1.add h2) (h3.const_mul 2)
        simp only [Pi.add_apply] at hsum
        rw [hsum, integral_add h1 h2, integral_const_mul]
        change (∫ w, (meshMart h f n w)^2 ∂root) + (∫ w, (meshDiff h f n w)^2 ∂root) +
          2 * (∫ w, meshMart h f n w * meshDiff h f n w ∂root) = _
        rw [ih, meshDiff_variance, meshMart_cross_zero, Nat.cast_succ]
        ring



open Ginibre.Dirichlet.DiffusionReversal (seg revSeg measurable_seg measurable_revSeg)
open RelativeDomainProjection (envPath measurable_envPath)

private def reverseMart (n : ℕ) (h : ℝ≥0) (f : V) (k : ℕ) (w : JointPath) : ℝ :=
  ∑ i ∈ Finset.range k, (f (Y (meshTime h (n-(i+1))) w) -
    semigroup h f (Y (meshTime h (n-i)) w))

private theorem reverseMart_memLp (n : ℕ) (h : ℝ≥0) (f : V) (k : ℕ) :
    MemLp (reverseMart n h f k) 2 root :=
  memLp_finsetSum (Finset.range k) fun _ _ => (eval_memLp _ _).sub (eval_memLp _ _)

private theorem reverse_tail_sum (n : ℕ) (D : ℕ → ℝ) {k : ℕ} (hk : k ≤ n) :
    (∑ i ∈ Finset.range n, D (n-(i+1))) -
      (∑ i ∈ Finset.range (n-k), D (n-(i+1))) = ∑ i ∈ Finset.range k, D i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ n := (Nat.le_succ k).trans hk
    have hsub : n-k = (n-(k+1))+1 := by omega
    have hidx : n-((n-(k+1))+1) = k := by omega
    specialize ih hk'
    rw [hsub] at ih
    rw [Finset.sum_range_succ, hidx] at ih
    rw [Finset.sum_range_succ]
    linarith

private theorem reverseMart_tail (n : ℕ) (h : ℝ≥0) (f : V)
    {k : ℕ} (hk : k ≤ n) (w : JointPath) :
    reverseMart n h f n w - reverseMart n h f (n-k) w =
      ∑ i ∈ Finset.range k,
        (f (Y (meshTime h i) w) - semigroup h f (Y (meshTime h (i+1)) w)) := by
  let D := fun i => f (Y (meshTime h i) w) - semigroup h f (Y (meshTime h (i+1)) w)
  have H := reverse_tail_sum n D hk
  have he (i : ℕ) (hi : i < n) : n-(i+1)+1 = n-i := by omega
  unfold reverseMart
  rw [← H]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    dsimp [D]
    rw [he i (Finset.mem_range.mp hi)]
  · apply Finset.sum_congr rfl
    intro i hi
    dsimp [D]
    rw [he i (by have := Finset.mem_range.mp hi; omega)]

private abbrev EnvSegment (T : ℝ≥0) := C(Icc (0 : ℝ≥0) T, Conf)

private def boundedMesh (n : ℕ) (h : ℝ≥0) (k : ℕ) : Icc (0 : ℝ≥0) (meshTime h n) :=
  ⟨meshTime h (min k n), zero_le, meshTime_mono h (min_le_right _ _)⟩

private def forwardSegmentMart (n : ℕ) (h : ℝ≥0) (f : V) (k : ℕ)
    (w : EnvSegment (meshTime h n)) : ℝ :=
  ∑ i ∈ Finset.range k, (f (w (boundedMesh n h (i+1))) - semigroup h f (w (boundedMesh n h i)))

private theorem forwardSegmentMart_measurable (n : ℕ) (h : ℝ≥0) (f : V) (k : ℕ) :
    Measurable (forwardSegmentMart n h f k) := by
  unfold forwardSegmentMart
  exact Finset.measurable_sum _ fun i _ =>
    ((Lp.stronglyMeasurable f).measurable.comp (ContinuousMap.measurable_eval _)).sub
      ((Lp.stronglyMeasurable (semigroup h f)).measurable.comp (ContinuousMap.measurable_eval _))

private theorem seg_eq_forward (n : ℕ) (h : ℝ≥0) (f : V) {k : ℕ} (hk : k ≤ n) (w : JointPath) :
    forwardSegmentMart n h f k (seg (meshTime h n) (envPath w)) = meshMart h f k w := by
  unfold forwardSegmentMart meshMart meshDiff seg
  apply Finset.sum_congr rfl
  intro i hi
  have h₁ : i+1 ≤ n := (Nat.succ_le_of_lt (Finset.mem_range.mp hi)).trans hk
  have h₂ := (Nat.le_succ i).trans h₁
  simp [boundedMesh,min_eq_left h₁,min_eq_left h₂,Y,RootedSDE.Y,envPath]

private theorem meshTime_tsub (h : ℝ≥0) (n i : ℕ) :
    meshTime h n - meshTime h i = meshTime h (n-i) := by
  simp only [meshTime]
  by_cases hh : i ≤ n
  · have hh' : ((n-i : ℕ) : ℝ≥0) = (n:ℝ≥0) - i := by
      apply NNReal.eq
      rw [NNReal.coe_sub (Nat.cast_le.mpr hh)]
      simp only [NNReal.coe_natCast, Nat.cast_sub (R := ℝ) hh]
    rw [hh',tsub_mul]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hh), Nat.cast_zero, zero_mul,
      tsub_eq_zero_of_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge hh)) bot_le)]

private theorem rev_eq_reverse (n : ℕ) (h : ℝ≥0) (f : V) {k : ℕ} (hk : k ≤ n) (w : JointPath) :
    forwardSegmentMart n h f k (revSeg (meshTime h n) (envPath w)) = reverseMart n h f k w := by
  unfold forwardSegmentMart reverseMart revSeg
  apply Finset.sum_congr rfl
  intro i hi
  have h₁ : i+1 ≤ n := (Nat.succ_le_of_lt (Finset.mem_range.mp hi)).trans hk
  have h₂ := (Nat.le_succ i).trans h₁
  simp [boundedMesh,min_eq_left h₁,min_eq_left h₂,meshTime_tsub,Y,RootedSDE.Y,envPath]

private theorem peak_congr {Ω : Type*} {M N : ℕ → Ω → ℝ} {k : ℕ} {w : Ω}
    (h : ∀ i ≤ k, M i w = N i w) : peak M k w = peak N k w := by
  induction k with
  | zero => simp [peak,h 0 le_rfl]
  | succ k ih =>
    change max (peak M k w) |M (k+1) w| = max (peak N k w) |N (k+1) w|
    rw [ih (fun i hi => h i (hi.trans (Nat.le_succ k))), h _ le_rfl]

private theorem generic_peak_measurable {Ω : Type*} [MeasurableSpace Ω] {M : ℕ → Ω → ℝ}
    (hM : ∀ n, Measurable (M n)) (n : ℕ) : Measurable (peak M n) := by
  induction n with
  | zero => exact (hM 0).abs
  | succ n ih => exact ih.max (hM (n+1)).abs

private theorem integral_segment_reversal (T : ℝ≥0) (g : EnvSegment T → ℝ) (hg : Measurable g) :
    (∫ w, g (revSeg T (envPath w)) ∂root) = ∫ w, g (seg T (envPath w)) ∂root := by
  have hr := FullEnvironmentIdentification.envLaw_segment_reversal T
  unfold FullEnvironmentIdentification.envLaw at hr
  rw [Measure.map_map (measurable_revSeg T) measurable_envPath,
    Measure.map_map (measurable_seg T) measurable_envPath] at hr
  change (∫ w, g ((revSeg T ∘ envPath) w) ∂root) = ∫ w, g ((seg T ∘ envPath) w) ∂root
  rw [← integral_map ((measurable_revSeg T).comp measurable_envPath).aemeasurable hg.aestronglyMeasurable,
    ← integral_map ((measurable_seg T).comp measurable_envPath).aemeasurable hg.aestronglyMeasurable, hr]

private theorem reverseMart_sq (n : ℕ) (h : ℝ≥0) (f : V) :
    (∫ w, (reverseMart n h f n w)^2 ∂root) = ∫ w, (meshMart h f n w)^2 ∂root := by
  have he := integral_segment_reversal (meshTime h n)
    (fun w => (forwardSegmentMart n h f n w)^2)
    ((forwardSegmentMart_measurable n h f n).pow_const 2)
  simpa only [rev_eq_reverse n h f le_rfl, seg_eq_forward n h f le_rfl] using he

private theorem peak_comp {Ω Ξ : Type*} (M : ℕ → Ξ → ℝ) (g : Ω → Ξ) (k : ℕ) (w : Ω) :
    peak M k (g w) = peak (fun i v => M i (g v)) k w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change max (peak M k (g w)) |M (k+1) (g w)| = _
    rw [ih]
    rfl

private theorem reversePeak_sq (n : ℕ) (h : ℝ≥0) (f : V) :
    (∫ w, (peak (reverseMart n h f) n w)^2 ∂root) =
      ∫ w, (peak (meshMart h f) n w)^2 ∂root := by
  have he := integral_segment_reversal (meshTime h n)
    (fun w => (peak (forwardSegmentMart n h f) n w)^2)
    ((generic_peak_measurable (forwardSegmentMart_measurable n h f) n).pow_const 2)
  have h1 (w : JointPath) : peak (forwardSegmentMart n h f) n (revSeg (meshTime h n) (envPath w)) =
      peak (reverseMart n h f) n w := by
    change peak (forwardSegmentMart n h f) n ((revSeg (meshTime h n) ∘ envPath) w) = _
    rw [peak_comp]
    exact peak_congr (w := w) (N := reverseMart n h f) (fun _ hi => rev_eq_reverse n h f hi w)
  have h2 (w : JointPath) : peak (forwardSegmentMart n h f) n (seg (meshTime h n) (envPath w)) =
      peak (meshMart h f) n w := by
    change peak (forwardSegmentMart n h f) n ((seg (meshTime h n) ∘ envPath) w) = _
    rw [peak_comp]
    exact peak_congr (w := w) (N := meshMart h f) (fun _ hi => seg_eq_forward n h f hi w)
  simpa only [h1,h2] using he



private theorem signed_mesh_sum (f p g : ℕ → ℝ) (k : ℕ) (hg : ∀ i, f i + p i = 2*g i) :
    (∑ i ∈ Finset.range k, (f (i+1) - p i)) - (∑ i ∈ Finset.range k, (f i - p (i+1))) =
      2 * (g k - g 0) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ Finset.range k, (2*g (i+1) - 2*g i) :=
      Finset.sum_congr rfl fun i _ => by linarith [hg i,hg (i+1)]
    _ = _ := by rw [Finset.sum_range_sub (fun i => 2*g i)]; ring

private theorem meshPotential_value (h : ℝ≥0) (x : V) :
    ∀ᵐ η ∂palmLaw, meshPotential h x η + semigroup h (meshPotential h x) η = 2 * x η := by
  let f : V := meshPotential h x
  let p : V := semigroup h f
  have he : f+p = (2:ℝ) • x := meshPotential_spec h x
  filter_upwards [Lp.coeFn_add f p,Lp.coeFn_smul (2:ℝ) x] with η h₁ h₂
  change f η + p η = 2 * x η
  rw [← Pi.add_apply, ← h₁, he,h₂,Pi.smul_apply,smul_eq_mul]

private theorem mesh_difference (n : ℕ) (h : ℝ≥0) (j : RelDom) {k : ℕ} (hk : k ≤ n) :
    ∀ᵐ w ∂root, 2 * (value j (Y (meshTime h k) w) - value j (Y 0 w)) =
      meshMart h (meshPotential h (value j)) k w -
        (reverseMart n h (meshPotential h (value j)) n w -
          reverseMart n h (meshPotential h (value j)) (n-k) w) := by
  let f : V := meshPotential h (value j)
  let p : V := semigroup h f
  have hval : (fun η => f η + p η) =ᵐ[palmLaw] fun η => 2 * value j η :=
    meshPotential_value h (value j)
  have hall : ∀ᵐ w ∂root, ∀ i : ℕ, f (Y (meshTime h i) w) + p (Y (meshTime h i) w) =
      2 * value j (Y (meshTime h i) w) :=
    ae_all_iff.mpr fun i => ae_eval hval (meshTime h i)
  filter_upwards [hall] with w hw
  let A := fun i => f (Y (meshTime h i) w)
  let B := fun i => p (Y (meshTime h i) w)
  let C := fun i => value j (Y (meshTime h i) w)
  have Z : C 0 = value j (Y 0 w) := by
    have hzero : meshTime h 0 = 0 := by simp [meshTime]
    exact congrArg (fun t => value j (Y t w)) hzero
  have tail := reverseMart_tail n h f hk w
  have algebra := (signed_mesh_sum A B C k hw).symm
  exact (congrArg (fun c => 2*(C k-c)) Z.symm).trans
    (algebra.trans (congrArg (fun x => meshMart h f k w - x) tail.symm))

private theorem finPeak_eq (v : ℕ → JointPath → ℝ) (n : ℕ) (w : JointPath) :
    (⨆ k : Fin (n+1), |v k.val w|) = peak v n w := by
  have hb : BddAbove (range (fun k : Fin (n+1) => |v k.val w|)) := (Set.finite_range _).bddAbove
  apply le_antisymm
  · exact ciSup_le fun k => abs_le_peak v (Nat.lt_succ_iff.mp k.2) w
  · apply peak_le
    intro k hk
    exact le_ciSup hb ⟨k,Nat.lt_succ_iff.mpr hk⟩

private theorem mesh_peak_bound (j : RelDom) (n : ℕ) (h : ℝ≥0) (hnh : (n:ℝ≥0)*h ≤ 1) :
    let v := fun w : JointPath => (⨆ k : Fin (n+1), |value j (Y (meshTime h k.val) w)|)
    MemLp v 2 root ∧ (∫ w, (v w)^2 ∂root) ≤ 2 * ‖value j‖^2 + 32 * E j j := by
  intro v
  let f := meshPotential h (value j)
  let g := fun k w => value j (Y (meshTime h k) w)
  let m := meshMart h f
  let r := reverseMart n h f
  have hvm : MemLp v 2 root := by
    have he : v = peak g n := funext (finPeak_eq g n)
    rw [he]
    exact peak_memLp g (fun i => eval_memLp (value j) (meshTime h i)) n
  refine ⟨hvm,?_⟩
  have ham : ∀ᵐ w ∂root, ∀ k : Fin (n+1),
      2 * (g k.val w - value j (Y 0 w)) = m k.val w - (r n w - r (n-k.val) w) :=
    ae_all_iff.mpr fun k => mesh_difference n h j (Nat.lt_succ_iff.mp k.2)
  have hpoint : ∀ᵐ w ∂root, (v w)^2 ≤
      2 * (value j (Y 0 w))^2 + (3/2) * ((peak m n w)^2 + (r n w)^2 + (peak r n w)^2) := by
    filter_upwards [ham] with w hw
    let a := |value j (Y 0 w)|
    let b := peak m n w
    let c := |r n w|
    let d := peak r n w
    have hv0 : 0 ≤ v w := by
      change 0 ≤ ⨆ k : Fin (n+1), |g k.val w|
      rw [finPeak_eq g n w]
      exact peak_nonneg g n w
    have hb (k : Fin (n+1)) : |g k.val w| ≤ a + (b+c+d)/2 := by
      have h := abs_add_le (value j (Y 0 w))
        ((m k.val w - (r n w - r (n-k.val) w))/2)
      have h' : g k.val w = value j (Y 0 w) +
          (m k.val w - (r n w - r (n-k.val) w))/2 := by linarith [hw k]
      rw [h']
      refine h.trans ?_
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      gcongr
      calc
        _ ≤ |m k.val w| + |r n w - r (n-k.val) w| := abs_sub _ _
        _ ≤ b + (c+d) := add_le_add (abs_le_peak m (Nat.lt_succ_iff.mp k.2) w)
          ((abs_sub _ _).trans (add_le_add_right (abs_le_peak r (Nat.sub_le _ _) w) _))
        _ = _ := by ring
    have hB : v w ≤ a + (b+c+d)/2 := ciSup_le hb
    have hs := pow_le_pow_left₀ hv0 hB 2
    rw [← sq_abs (value j (Y 0 w)), ← sq_abs (r n w)]
    change (v w)^2 ≤ 2*a^2 + (3/2)*(b^2+c^2+d^2)
    nlinarith [sq_nonneg (a-(b+c+d)/2), sq_nonneg (b-c), sq_nonneg (b-d),sq_nonneg (c-d)]
  have hM : Integrable (fun w => (peak m n w)^2) root :=
    (peak_memLp m (meshMart_memLp h f) n).integrable_sq
  have hR : Integrable (fun w => (r n w)^2) root := (reverseMart_memLp n h f n).integrable_sq
  have hP : Integrable (fun w => (peak r n w)^2) root :=
    (peak_memLp r (reverseMart_memLp n h f) n).integrable_sq
  have hbase : Integrable (fun w => (value j (Y 0 w))^2) root :=
    (eval_memLp (value j) 0).integrable_sq
  let A := fun w => (value j (Y 0 w))^2
  let B := fun w => (peak m n w)^2
  let C := fun w => (r n w)^2
  let D := fun w => (peak r n w)^2
  have hi := integral_mono_ae hvm.integrable_sq
    ((hbase.const_mul 2).add (((hM.add hR).add hP).const_mul (3/2))) hpoint
  have hg1 : (∫ w, (2*A w + (3/2)*((B w+C w)+D w)) ∂root) =
      2*(∫ w,A w ∂root) + (3/2)*((∫ w,B w ∂root)+(∫ w,C w ∂root)+(∫ w,D w ∂root)) := by
    calc
      _ = (∫ w, 2*A w ∂root) + (∫ w, (3/2)*((B w+C w)+D w) ∂root) :=
        integral_add (hbase.const_mul 2) (((hM.add hR).add hP).const_mul (3/2))
      _ = _ := by
        rw [integral_const_mul, integral_const_mul]
        congr 1
        congr 1
        exact (integral_add (hM.add hR) hP).trans
          (by simp only [Pi.add_apply]; rw [integral_add hM hR])
  change _ ≤ (∫ w, (2*A w + (3/2)*((B w+C w)+D w)) ∂root) at hi
  rw [hg1] at hi
  have hmax := peak_L2 (mesh_martingale h f) (meshMart_memLp h f) n
  have hz := meshMart_variance h f n
  have hvar := meshPotential_innovation_bound h j
  have hb : (n:ℝ) * (‖f‖^2 - ‖semigroup h f‖^2) ≤ 2 * E j j := by
    have hh : (n:ℝ)* (h:ℝ) ≤ 1 := by exact_mod_cast hnh
    refine (mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg _)).trans ?_
    have h := mul_le_mul_of_nonneg_right hh (relativeForm.nonneg j)
    nlinarith
  dsimp only [A,B,C,D,m,r] at hi hmax
  rw [eval_integral_sq, reverseMart_sq, reversePeak_sq, hz] at hi
  rw [hz] at hmax
  linarith [relativeForm.nonneg j]

end RelativePathVersions

theorem ginInf_finiteMeshMaximal : FiniteMeshMaximal := by
  intro j n a
  let h : ℝ≥0 := 1 / n
  have hh : (n:ℝ≥0)*h ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn,h]
    · dsimp [h]
      rw [mul_one_div,div_self (by exact_mod_cast hn : (n:ℝ≥0) ≠ 0)]
  obtain ⟨hL,hE⟩ := RelativePathVersions.mesh_peak_bound j n h hh
  let g := fun w : JointPath => (⨆ k : Fin (n+1), |value j (Y ((k.val : ℝ≥0)*h) w)|)
  have hm : MemLp g 2 root := hL
  have he (w : JointPath) : (⨆ k : Fin (n+1), |value j (Y (a+(k.val:ℝ≥0)/n) w)|) =
      g (SegmentLaw.centeredFuture a w) := by
    simp only [g,div_eq_mul_inv,h,one_mul]
    rfl
  simp_rw [he]
  refine ⟨hm.comp_measurePreserving (DiscreteCorrector.measurePreserving_centeredFuture a),?_⟩
  have hmap := DiscreteCorrector.measurePreserving_centeredFuture a
  have hint : AEStronglyMeasurable (fun w => (g w)^2) root := hm.integrable_sq.aestronglyMeasurable
  have hi := integral_map hmap.measurable.aemeasurable (hmap.map_eq.symm ▸ hint)
  rw [hmap.map_eq] at hi
  exact hi.symm.le.trans hE


namespace RelativePathVersions

open Ginibre.Dirichlet.AugmentedFiltration (upperDyadic upperDyadic_tendsto)

private def intervalPoint (a b : ℝ≥0) (n : ℕ) (k : Fin (2^n+1)) : ℝ≥0 :=
  a + (b-a) * ((k.val : ℝ≥0) / (2^n : ℕ))

private theorem intervalPoint_mem {a b : ℝ≥0} (hab : a ≤ b)
    (n : ℕ) (k : Fin (2^n+1)) : intervalPoint a b n k ∈ Icc a b := by
  have hn : 0 < ((2^n : ℕ) : ℝ≥0) := by positivity
  have hk : (k.val : ℝ≥0) / ((2^n : ℕ) : ℝ≥0) ≤ 1 := by
    rw [div_le_iff₀ hn, one_mul]
    exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)
  exact ⟨le_self_add, (add_le_add_right (mul_le_of_le_one_right bot_le hk) a).trans_eq
    (add_tsub_cancel_of_le hab)⟩

private theorem intervalPoint_dense {a b t : ℝ≥0} (ht : t ∈ Icc a b) :
    ∃ k : ∀ n : ℕ, Fin (2^n+1), Tendsto (fun n => intervalPoint a b n (k n)) atTop (𝓝 t) := by
  by_cases hab : a = b
  · have ha : t = a := le_antisymm (hab ▸ ht.2) ht.1
    subst b
    subst t
    exact ⟨fun _ => 0, by simp [intervalPoint]⟩
  have hab' : a < b := lt_of_le_of_ne (ht.1.trans ht.2) hab
  let u : ℝ≥0 := (t-a)/(b-a)
  have hba : 0 < b-a := tsub_pos_of_lt hab'
  have hu : u ≤ 1 := by
    change (t-a)/(b-a) ≤ 1
    rw [div_le_iff₀ hba,one_mul]
    exact tsub_le_tsub_right ht.2 _
  let k (n : ℕ) : Fin (2^n+1) :=
    ⟨min (⌊(2:ℝ≥0)^n * u⌋₊+1) (2^n), Nat.lt_succ_iff.mpr (min_le_right _ _)⟩
  refine ⟨k,?_⟩
  have he (n : ℕ) : intervalPoint a b n (k n) = a + (b-a) * min (upperDyadic n u) 1 := by
    have hn : (2:ℝ≥0)^n ≠ 0 := by positivity
    simp only [intervalPoint,k, Nat.cast_min, Nat.cast_pow, Nat.cast_ofNat]
    rw [← min_div_div_right (show 0 ≤ (2:ℝ≥0)^n from bot_le), div_self hn]
    rfl
  simp_rw [he]
  have hh : a+(b-a)*u = t := by
    dsimp [u]
    rw [mul_comm (b-a), div_mul_cancel₀ _ hba.ne', add_tsub_cancel_of_le ht.1]
  have H := (tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := b-a)).mul
    ((upperDyadic_tendsto u).min (tendsto_const_nhds (x := (1:ℝ≥0)))))
  simpa only [min_eq_left hu,hh] using H

private def intervalGridMax (v : JointPath → C(ℝ≥0,ℝ)) (a b : ℝ≥0) (n : ℕ) (w : JointPath) : ℝ :=
  ⨆ k : Fin (2^n+1), |v w (intervalPoint a b n k)|

private theorem gridMax_measurable {v : JointPath → C(ℝ≥0,ℝ)} (hv : Measurable v)
    (a b : ℝ≥0) (n : ℕ) : Measurable (intervalGridMax v a b n) :=
  Measurable.iSup fun k => ((ContinuousMap.measurable_eval (intervalPoint a b n k)).comp hv).abs

private theorem bdd_intervalValues (v : C(ℝ≥0,ℝ)) (a b : ℝ≥0) :
    BddAbove ((fun t : ℝ≥0 => |v t|) '' Icc a b) :=
  (isCompact_Icc.image v.continuous.abs).bddAbove

private theorem gridMax_le {v : JointPath → C(ℝ≥0,ℝ)} {a b : ℝ≥0} (hab : a ≤ b)
    (n : ℕ) (w : JointPath) : intervalGridMax v a b n w ≤ IntervalSup v a b w := by
  apply ciSup_le
  intro k
  exact le_csSup (bdd_intervalValues (v w) a b) (mem_image_of_mem _ (intervalPoint_mem hab n k))

private theorem gridValue_le_max (v : JointPath → C(ℝ≥0,ℝ)) (a b : ℝ≥0) (n : ℕ)
    (w : JointPath) (k : Fin (2^n+1)) : |v w (intervalPoint a b n k)| ≤ intervalGridMax v a b n w :=
  le_ciSup (f := fun k : Fin (2^n+1) => |v w (intervalPoint a b n k)|)
    (Set.finite_range _).bddAbove k

private theorem gridMax_nonneg (v : JointPath → C(ℝ≥0,ℝ)) (a b : ℝ≥0) (n : ℕ) (w : JointPath) :
    0 ≤ intervalGridMax v a b n w :=
  (abs_nonneg _).trans (gridValue_le_max v a b n w 0)

private theorem gridMax_mono (v : JointPath → C(ℝ≥0,ℝ)) (a b : ℝ≥0) (w : JointPath) :
    Monotone (fun n => intervalGridMax v a b n w) := by
  apply monotone_nat_of_le_succ
  intro n
  apply ciSup_le
  intro k
  let l : Fin (2^(n+1)+1) := ⟨k.val*2, by have := k.2; rw [pow_succ]; omega⟩
  refine le_trans ?_ (gridValue_le_max v a b (n+1) w l)
  have h : intervalPoint a b (n+1) l = intervalPoint a b n k := by
    simp [intervalPoint,l,pow_succ,mul_div_mul_right]
  rw [h]

private theorem intervalSup_eq_iSup {v : JointPath → C(ℝ≥0,ℝ)} {a b : ℝ≥0}
    (hab : a ≤ b) (w : JointPath) :
    IntervalSup v a b w = ⨆ n, intervalGridMax v a b n w := by
  apply le_antisymm _ (ciSup_le fun n => gridMax_le hab n w)
  apply csSup_le ((nonempty_Icc.mpr hab).image _)
  intro x hx
  obtain ⟨t,ht,he⟩ := hx
  rw [← he]
  obtain ⟨k,hk⟩ := intervalPoint_dense ht
  apply le_of_tendsto' ((v w).continuous.abs.continuousAt.tendsto.comp hk)
  intro n
  have hb : BddAbove (range (fun n => intervalGridMax v a b n w)) :=
    ⟨_, by
      rintro x ⟨n,he⟩
      rw [← he]
      exact gridMax_le hab n w⟩
  exact (gridValue_le_max v a b n w (k n)).trans (le_ciSup hb n)

/-- The closed-interval absolute supremum is Borel as a function of the path. -/
theorem measurable_intervalSup {v : JointPath → C(ℝ≥0,ℝ)} (hv : Measurable v)
    (a b : ℝ≥0) : Measurable (IntervalSup v a b) := by
  by_cases hab : a ≤ b
  · have he : IntervalSup v a b = fun w => ⨆ n, intervalGridMax v a b n w :=
      funext (intervalSup_eq_iSup hab)
    rw [he]
    exact Measurable.iSup fun n => gridMax_measurable hv a b n
  · have h : Icc a b = ∅ := Icc_eq_empty hab
    have he : IntervalSup v a b = fun _ => 0 := by
      funext w
      simp [IntervalSup,h]
    rw [he]
    exact measurable_const

theorem intervalSup_nonneg (v : JointPath → C(ℝ≥0,ℝ)) {a b : ℝ≥0}
    (hab : a ≤ b) (w : JointPath) : 0 ≤ IntervalSup v a b w :=
  (abs_nonneg _).trans (le_csSup (bdd_intervalValues (v w) a b) (mem_image_of_mem _ ⟨le_rfl,hab⟩))

private theorem lintegral_sq_eq_iSup {v : JointPath → C(ℝ≥0,ℝ)} (hv : Measurable v)
    {a b : ℝ≥0} (hab : a ≤ b) :
    (∫⁻ w, ENNReal.ofReal ((IntervalSup v a b w)^2) ∂root) =
      ⨆ n, ∫⁻ w, ENNReal.ofReal ((intervalGridMax v a b n w)^2) ∂root := by
  let g (n : ℕ) (w : JointPath) := ENNReal.ofReal ((intervalGridMax v a b n w)^2)
  have hg (n : ℕ) : Measurable (g n) :=
    ((gridMax_measurable hv a b n).pow_const 2).ennreal_ofReal
  have hm : Monotone g := fun n m hnm w =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (gridMax_nonneg v a b n w)
      (gridMax_mono v a b w hnm) 2)
  rw [← lintegral_iSup hg hm]
  apply lintegral_congr
  intro w
  have hb : BddAbove (range (fun n => intervalGridMax v a b n w)) :=
    ⟨_, by
      rintro x ⟨n,he⟩
      rw [← he]
      exact gridMax_le hab n w⟩
  have ht := tendsto_atTop_ciSup (gridMax_mono v a b w) hb
  have hs : Tendsto (fun n => g n w) atTop (𝓝 (ENNReal.ofReal ((IntervalSup v a b w)^2))) := by
    rw [intervalSup_eq_iSup hab w]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.pow 2)
  exact tendsto_nhds_unique hs (tendsto_atTop_iSup (fun _ _ h => hm h w))

/-- The finite mesh bound lifts to every continuous path version agreeing with
the form value at each deterministic time. -/
theorem intervalSup_L2 {j : RelDom} {v : JointPath → C(ℝ≥0,ℝ)} (hv : Measurable v)
    (hrep : ∀ t : ℝ≥0, (fun w => v w t) =ᵐ[root] fun w => value j (Y t w))
    (a : ℝ≥0) :
    MemLp (IntervalSup v a (a+1)) 2 root ∧
      (∫ w, (IntervalSup v a (a+1) w)^2 ∂root) ≤ 2 * ‖value j‖^2 + 32 * E j j := by
  let B := 2 * ‖value j‖^2 + 32 * E j j
  have hB : 0 ≤ B := by dsimp [B]; positivity [relativeForm.nonneg j]
  have hgrid (n : ℕ) : (∫⁻ w, ENNReal.ofReal ((intervalGridMax v a (a+1) n w)^2) ∂root) ≤
      ENNReal.ofReal B := by
    let u := fun w : JointPath => (⨆ k : Fin (2^n+1),
      |value j (Y (a + (k.val : ℝ≥0) / (2^n : ℕ)) w)|)
    obtain ⟨hm,he⟩ := ginInf_finiteMeshMaximal j (2^n) a
    have h : intervalGridMax v a (a+1) n =ᵐ[root] u := by
      filter_upwards [ae_all_iff.mpr fun k : Fin (2^n+1) => hrep (intervalPoint a (a+1) n k)] with w hw
      unfold intervalGridMax u
      congr 1
      funext k
      rw [hw k]
      simp [intervalPoint]
    rw [lintegral_congr_ae (h.mono fun w hw => by rw [hw])]
    exact (ofReal_integral_eq_lintegral_ofReal hm.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)).symm ▸ ENNReal.ofReal_le_ofReal he
  have hbound : (∫⁻ w, ENNReal.ofReal ((IntervalSup v a (a+1) w)^2) ∂root) ≤ ENNReal.ofReal B := by
    rw [lintegral_sq_eq_iSup hv le_self_add]
    exact iSup_le hgrid
  have hms := measurable_intervalSup hv a (a+1)
  have hin : Integrable (fun w => (IntervalSup v a (a+1) w)^2) root := by
    refine ⟨(hms.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨?_,?_⟩
  · apply (memLp_two_iff_integrable_sq_norm hms.aestronglyMeasurable).mpr
    simpa only [Real.norm_eq_abs,sq_abs] using hin
  · rw [← ofReal_integral_eq_lintegral_ofReal hin (Eventually.of_forall fun _ => sq_nonneg _)] at hbound
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp hbound

end RelativePathVersions

theorem ginInf_H7MaximalEstimate : H7MaximalEstimate := by
  intro j f v h a
  apply RelativePathVersions.intervalSup_L2 h.2.1 _ a
  intro t
  filter_upwards [h.2.2.1,(measurePreserving_Y t).quasiMeasurePreserving.ae h.1.2.2]
    with w h1 h2
  exact (h1 t).trans h2.symm


namespace RelativePathVersions

/-- The same continuous approximants determine the Borel state value and
its quasi-continuity. The squared geometric graph errors also control
the continuous path differences. -/
theorem rapid_relative_qrep (j : RelDom) :
    ∃ (u : ℕ → RelDom) (f : ℕ → C(Conf,ℝ)),
      (∀ n, value (u n) =ᵐ[palmLaw] f n) ∧
      (∀ n, ‖u (n+1) - u n‖ ≤ 2*((1/2:ℝ)^n)^2) ∧
      relativeForm.IsQRep (value j) (fun x => f 0 x + ∑' n, (f (n+1) x - f n x)) := by
  let r := fun n : ℕ => (1/2:ℝ)^n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hrs : Summable r := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hraw := Metric.dense_iff.mp Palm.continuousFormCore j
  choose w hw hwr using fun n => hraw ((r n)^2) (sq_pos_of_pos (hr n))
  choose f hf hfr using hwr
  let g (n : ℕ) : C(Conf,ℝ) := ⟨f n,hf n⟩
  have hg (n : ℕ) : value (w n) =ᵐ[palmLaw] g n := hfr n
  have hw' (n : ℕ) : ‖w n - j‖ ≤ (r n)^2 := (by
    simpa only [Metric.mem_ball,dist_eq_norm] using hw n : ‖w n-j‖ < _).le
  have hdiff (n : ℕ) : ‖w (n+1)-w n‖ ≤ 2*(r n)^2 := by
    have h := norm_sub_le (w (n+1)-j) (w n-j)
    rw [sub_sub_sub_cancel_right] at h
    have hn : r (n+1) = r n / 2 := by simp only [r,pow_succ,div_eq_mul_inv,one_mul]
    have hs := hw' (n+1)
    rw [hn] at hs
    nlinarith [h,hw' n,hs,sq_nonneg (r n)]
  have hwlim : Tendsto w atTop (𝓝 j) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hw' (by simpa using hrs.tendsto_atTop_zero.pow 2)
  let d := fun n => g (n+1) - g n
  let O := fun n => {x : Conf | r n < |d n x|}
  have ho (n : ℕ) : IsOpen (O n) := isOpen_lt continuous_const (d n).continuous.abs
  have step (n : ℕ) : relativeForm.cap (O n) ≤ ENNReal.ofReal (4*(r n)^2) := by
    have h : value (w (n+1) - w n) =ᵐ[palmLaw] d n := by
      rw [map_sub]
      exact (Lp.coeFn_sub _ _).trans ((hg (n+1)).sub (hg n))
    refine (cap_abs_gt_le_clipped _ _ h (hr n)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hd : ‖w (n+1)-w n‖ / r n ≤ 2*r n :=
      (div_le_iff₀ (hr n)).mpr (by simpa only [pow_two,mul_assoc] using hdiff n)
    nlinarith [pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hr n).le) hd 2]
  have hr2 : Summable (fun n => (r n)^2) := by
    convert (summable_geometric_of_lt_one (show 0 ≤ (1/2:ℝ)^2 by positivity)
      (show (1/2:ℝ)^2 < 1 by norm_num)) using 1
    funext n
    rw [show r n = (1/2:ℝ)^n from rfl, ← pow_mul, ← pow_mul, Nat.mul_comm]
  let K := fun m : ℕ => (⋃ n : ℕ, O (n+m))ᶜ
  have hK : relativeForm.IsCapNest K := by
    refine ⟨fun m n hmn => compl_subset_compl.mpr (iUnion_mono' fun l => ⟨l+n-m, by
      rw [Nat.sub_add_cancel (by omega)]⟩),fun m => (isOpen_iUnion fun _ => ho _).isClosed_compl,?_⟩
    have hl : (∑' n, ENNReal.ofReal (4*(r n)^2)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hr2.mul_left 4)]
      exact ENNReal.ofReal_ne_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_sum_nat_add _ hl) (fun _ => bot_le) (fun m => ?_)
    change relativeForm.cap (⋃ n : ℕ, O (n+m))ᶜᶜ ≤ _
    rw [compl_compl]
    exact (relativeForm.cap_iUnion_le ginInf_relativeMarkovContraction _).trans
      (ENNReal.tsum_le_tsum fun n => step (n+m))
  let out := fun x => g 0 x + ∑' n, d n x
  have hm : Measurable out := (g 0).continuous.measurable.add
    (Measurable.tsum fun n => (d n).continuous.measurable)
  have hb (m n : ℕ) {x : Conf} (hx : x ∈ K m) : ‖d (n+m) x‖ ≤ r (n+m) := by
    rw [Real.norm_eq_abs]
    exact le_of_not_gt fun hn => hx (mem_iUnion.mpr ⟨n,hn⟩)
  have hsum (m : ℕ) {x : Conf} (hx : x ∈ K m) : Summable (fun n => d n x) :=
    (summable_nat_add_iff m).mp <| Summable.of_norm_bounded
      ((summable_nat_add_iff m).mpr hrs) (fun n => hb m n hx)
  have htel (x : Conf) (n : ℕ) : (∑ k ∈ Finset.range n, d k x) = g n x - g 0 x :=
    Finset.sum_range_sub (fun n => g n x) n
  refine ⟨w,g,hg,hdiff,hm,⟨K,hK,fun m => ?_⟩,?_⟩
  · have hc := continuousOn_tsum (fun n => (d (n+m)).continuous.continuousOn)
      ((summable_nat_add_iff m).mpr hrs) (fun n _ hx => hb m n hx)
    apply ((g m).continuous.continuousOn.add hc).congr
    intro x hx
    change g 0 x + (∑' n, d n x) = g m x + (∑' n, d (n+m) x)
    rw [← (hsum m hx).sum_add_tsum_nat_add m,htel]
    ring
  · obtain ⟨k,hk,hkl⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((relativeForm.incl.continuous.tendsto j).comp hwlim)).exists_seq_tendsto_ae
    have hnull : palmLaw (⋃ n, K n)ᶜ = 0 := le_antisymm
      ((relativeForm.measure_le_cap _).trans (relativeForm.cap_compl_iUnion_eq_zero hK).le) bot_le
    filter_upwards [ae_iff.mpr hnull,hkl,ae_all_iff.mpr hg] with x hx hlim hag
    obtain ⟨m,hm⟩ := mem_iUnion.mp hx
    have hlim' : Tendsto (fun n => g n x) atTop (𝓝 (out x)) := by
      have hh := (hsum m hm).hasSum.tendsto_sum_nat
      simpa [out,htel] using (tendsto_const_nhds (x := g 0 x)).add hh
    exact tendsto_nhds_unique (hlim.congr (fun n => hag (k n))) (hlim'.comp hk.tendsto_atTop)

end RelativePathVersions

namespace RelativePathVersions

open Ginibre.Dirichlet.DiffusionUniqueness (past)

private def tracePath (g : C(Conf,ℝ)) (w : JointPath) : C(ℝ≥0,ℝ) :=
  ⟨fun t => g (Y t w), g.continuous.comp (continuous_snd.comp w.continuous)⟩

private theorem tracePath_measurable (g : C(Conf,ℝ)) : Measurable (tracePath g) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    g.continuous.measurable.comp (measurePreserving_Y t).measurable

private theorem sqGraph_bound (j : RelDom) :
    2 * ‖value j‖^2 + 32 * E j j ≤ 32 * ‖j‖^2 := by
  rw [relativeForm.graph_norm_sq]
  linarith [sq_nonneg ‖value j‖]

private theorem unit_bad_bound (j : RelDom) (g : C(Conf,ℝ)) (hg : value j =ᵐ[palmLaw] g)
    (a : ℝ≥0) {r : ℝ} (hr : 0 < r) (hn : ‖j‖ ≤ 2*r^2) :
    root {w | r < IntervalSup (tracePath g) a (a+1) w} ≤ ENNReal.ofReal (128*r^2) := by
  let J := IntervalSup (tracePath g) a (a+1)
  have hm : Measurable J := measurable_intervalSup (tracePath_measurable g) _ _
  have h := intervalSup_L2 (j := j) (tracePath_measurable g)
    (fun t => (show (fun w => value j (Y t w)) =ᵐ[root] (fun w => (tracePath g w) t)
      from ae_eval hg t).symm) a
  have hj : Integrable (fun w => (J w)^2) root := h.1.integrable_sq
  have hR : (∫ w, (J w)^2 ∂root) ≤ 128*r^4 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [h.2.trans (sqGraph_bound j)]
  have he : ENNReal.ofReal (128*r^4) / ENNReal.ofReal (r^2) = ENNReal.ofReal (128*r^2) := by
    rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hr)]
    congr 1
    field_simp
  rw [← he, ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)]
  have hsub : {w | r < J w} ⊆ {w | ENNReal.ofReal (r^2) ≤ ENNReal.ofReal ((J w)^2)} :=
    fun w hw => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le hw.le _)
  have hmono : root {w | r < J w} ≤ root {w | ENNReal.ofReal (r^2) ≤ ENNReal.ofReal ((J w)^2)} :=
    measure_mono hsub
  calc
    _ = ENNReal.ofReal (r^2) * root {w | r < J w} := mul_comm _ _
    _ ≤ ENNReal.ofReal (r^2) * root {w | ENNReal.ofReal (r^2) ≤ ENNReal.ofReal ((J w)^2)} := by
       gcongr
    _ ≤ _ := (mul_meas_ge_le_lintegral ((hm.pow_const 2).ennreal_ofReal) _).trans
      (by rw [← ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall fun _ => sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hR)

private theorem all_unit_good (u : ℕ → RelDom) (f : ℕ → C(Conf,ℝ))
    (hf : ∀ n, value (u n) =ᵐ[palmLaw] f n)
    (hu : ∀ n, ‖u (n+1) - u n‖ ≤ 2*((1/2:ℝ)^n)^2) :
    ∀ᵐ w ∂root, ∀ a : ℕ, ∀ᶠ n in atTop,
      IntervalSup (tracePath (f (n+1)-f n)) a ((a:ℝ≥0)+1) w ≤ (1/2:ℝ)^n := by
  apply ae_all_iff.mpr
  intro a
  let bad := fun n => {w | (1/2:ℝ)^n < IntervalSup (tracePath (f (n+1)-f n)) a ((a:ℝ≥0)+1) w}
  have hb (n : ℕ) : root (bad n) ≤ ENNReal.ofReal (128*((1/2:ℝ)^n)^2) := by
    apply unit_bad_bound (u (n+1)-u n) (f (n+1)-f n) _ a (by positivity) (hu n)
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans ((hf (n+1)).sub (hf n))
  have hs : Summable (fun n : ℕ => 128*((1/2:ℝ)^n)^2) := by
    simp_rw [← pow_mul, Nat.mul_comm _ 2, pow_mul]
    exact (summable_geometric_of_lt_one (show 0 ≤ (1/2:ℝ)^2 by positivity)
      (show (1/2:ℝ)^2 < 1 by norm_num)).mul_left 128
  have hsum : (∑' n, root (bad n)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hb)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  exact (ae_eventually_notMem hsum).mono fun _ hw => hw.mono fun _ hn => le_of_not_gt hn

private theorem full_unit_event_measurable (f : ℕ → C(Conf,ℝ)) :
    MeasurableSet {w : JointPath | ∀ a : ℕ, ∀ᶠ n in atTop,
      IntervalSup (tracePath (f (n+1)-f n)) a ((a:ℝ≥0)+1) w ≤ (1/2:ℝ)^n} := by
  simp_rw [eventually_atTop]
  have he : {w : JointPath | ∀ a : ℕ, ∃ N, ∀ n ≥ N,
      IntervalSup (tracePath (f (n+1)-f n)) a ((a:ℝ≥0)+1) w ≤ (1/2:ℝ)^n} =
      ⋂ a : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        {w | IntervalSup (tracePath (f (n+1)-f n)) a ((a:ℝ≥0)+1) w ≤ (1/2:ℝ)^n} := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [he]
  exact MeasurableSet.iInter fun a => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => measurableSet_le
      (measurable_intervalSup (tracePath_measurable _) _ _) measurable_const

private theorem continuous_sum_on_good (f : ℕ → C(Conf,ℝ)) (w : JointPath)
    (hgood : ∀ a : ℕ, ∀ᶠ n in atTop,
      IntervalSup (tracePath (f (n+1)-f n)) a ((a:ℝ≥0)+1) w ≤ (1/2:ℝ)^n) :
    Continuous (fun t => f 0 (Y t w) + ∑' n, (f (n+1) (Y t w) - f n (Y t w))) := by
  let d (n : ℕ) (t : ℝ≥0) := tracePath (f (n+1)-f n) w t
  have hrs : Summable (fun n : ℕ => (1/2:ℝ)^n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply Continuous.add (tracePath (f 0) w).continuous
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨a : ℕ, ha⟩ := exists_nat_gt t
  let U : Set ℝ≥0 := Iic (a:ℝ≥0)
  have H : ∀ᶠ n in atTop, ∀ s ∈ U, ‖d n s‖ ≤ (1/2:ℝ)^n := by
    filter_upwards [(eventually_all_finite (finite_le_nat a)).mpr (fun i _ => hgood i)]
      with n hn
    intro s hs
    let i := ⌊s⌋₊
    have hi : i ≤ a := Nat.cast_le.mp ((Nat.floor_le bot_le).trans hs)
    have h1 : (i : ℝ≥0) ≤ s := Nat.floor_le bot_le
    have h2 : s ≤ (i:ℝ≥0)+1 := by exact_mod_cast (Nat.lt_floor_add_one s).le
    have hval := le_csSup (bdd_intervalValues (tracePath (f (n+1)-f n) w) i ((i:ℝ≥0)+1))
      (mem_image_of_mem (fun r : ℝ≥0 => |tracePath (f (n+1)-f n) w r|) ⟨h1,h2⟩)
    exact (by simpa [d, Real.norm_eq_abs] using hval.trans (hn i hi))
  have hc := (tendstoUniformlyOn_tsum_nat_eventually hrs H).continuousOn
    (Frequently.of_forall fun n => (continuous_finsetSum _ fun i _ =>
      (tracePath (f (i+1)-f i) w).continuous).continuousOn)
  exact hc.continuousAt (Iic_mem_nhds ha)

end RelativePathVersions

open Ginibre.Dirichlet.DiffusionUniqueness (past) in
theorem ginInf_H7Version : H7Version := by
  classical
  intro j
  obtain ⟨u,g,hg,hu,hq⟩ := RelativePathVersions.rapid_relative_qrep j
  let f : Conf → ℝ := fun x => g 0 x + ∑' n, (g (n+1) x - g n x)
  let Good : Set JointPath := {w | ∀ a : ℕ, ∀ᶠ n in atTop,
    IntervalSup (RelativePathVersions.tracePath (g (n+1)-g n)) a ((a:ℝ≥0)+1) w ≤ (1/2:ℝ)^n}
  have hG : MeasurableSet Good := RelativePathVersions.full_unit_event_measurable g
  have hfull : ∀ᵐ w ∂root, w ∈ Good := RelativePathVersions.all_unit_good u g hg hu
  let v (w : JointPath) : C(ℝ≥0,ℝ) := if h : w ∈ Good then
    ⟨fun t => f (Y t w), RelativePathVersions.continuous_sum_on_good g w h⟩ else 0
  have he (t : ℝ≥0) : (fun w => v w t) = Good.indicator (fun w => f (Y t w)) := by
    ext w
    by_cases h : w ∈ Good <;> simp [v,h]
  refine ⟨f,v,hq,ContinuousMap.measurable_iff_eval.mpr (fun t => ?_),?_,fun t => ?_⟩
  · rw [he t]
    exact (hq.1.comp (measurePreserving_Y t).measurable).indicator hG
  · exact hfull.mono fun w hw t => by simp [v,hw]
  · rw [he t]
    have hraw : Measurable[past (X := TaggedCore.Lab) t] (fun w => f (Y t w)) :=
      hq.1.comp (RelativePathVersions.raw_eval_measurable (le_rfl : t ≤ t))
    have hCG : MeasurableSet[pairPast t] Good := ⟨univ, MeasurableSet.univ,
      hfull.mono fun _ hw => by simp [hw]⟩
    exact (hraw.mono le_eventuallyMeasurableSpace le_rfl).indicator hCG


namespace RelativePathVersions

private theorem sup_translate {v : JointPath → C(ℝ≥0,ℝ)} (a : ℝ≥0)
    (w z : JointPath) (he : ∀ t : ℝ≥0, v z t = v w (a+t)) :
    IntervalSup v a (a+1) w = IntervalSup v 0 1 z := by
  unfold IntervalSup
  congr 1
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    have h : a + (t-a) = t := add_tsub_cancel_of_le ht.1
    refine ⟨t-a,⟨zero_le, (tsub_le_iff_right).2 (by simpa [add_comm] using ht.2)⟩, ?_⟩
    change |v z (t-a)| = |v w t|
    rw [he,h]
  · rintro ⟨t,ht,rfl⟩
    refine ⟨a+t,⟨le_self_add,add_le_add_right ht.2 a⟩,?_⟩
    change |v w (a+t)| = |v z t|
    rw [he]

/-- The law of the unit supremum is stationary for each qualifying all-time
version. The co-null set is pulled back by the measure-preserving shift. -/
theorem unitSup_stationary {j : RelDom} {f : Conf → ℝ} {v : JointPath → C(ℝ≥0,ℝ)}
    (hv : QCPath j f v) (a : ℝ≥0) (x : ℝ) :
    root {w | x < IntervalSup v a (a+1) w} = root {w | x < IntervalSup v 0 1 w} := by
  let g := SegmentLaw.centeredFuture a
  have hg := DiscreteCorrector.measurePreserving_centeredFuture a
  have hrep := hv.2.2.1
  have hp : ∀ᵐ w ∂root, ∀ t : ℝ≥0, v (g w) t = f (Y t (g w)) := hg.quasiMeasurePreserving.ae hrep
  have he : IntervalSup v a (a+1) =ᵐ[root] fun w => IntervalSup v 0 1 (g w) := by
    filter_upwards [hp,hrep] with w hw₁ hw₂
    apply sup_translate a w (g w)
    intro t
    exact (hw₁ t).trans (hw₂ (a+t)).symm
  have hm : MeasurableSet {w | x < IntervalSup v 0 1 w} :=
    measurableSet_lt measurable_const (measurable_intervalSup hv.2.1 0 1)
  calc
    _ = root (g ⁻¹' {w | x < IntervalSup v 0 1 w}) :=
      measure_congr (he.mono fun _ hw => by simp only [mem_ofPred_eq,mem_preimage,hw])
    _ = _ := hg.measure_preimage hm.nullMeasurableSet

private theorem squareTail_tendsto {J : JointPath → ℝ} (hm : Measurable J)
    (hint : Integrable (fun w => (J w)^2) root) :
    Tendsto (fun x : ℝ => ∫⁻ w in {w | x < J w}, ENNReal.ofReal ((J w)^2) ∂root) atTop (𝓝 0) := by
  let ν := root.withDensity (fun w => ENNReal.ofReal ((J w)^2))
  let A := fun x : ℝ => {w | x < J w}
  have ha (x : ℝ) : MeasurableSet (A x) := measurableSet_lt measurable_const hm
  have he (x : ℝ) : ν (A x) = ∫⁻ w in A x, ENNReal.ofReal ((J w)^2) ∂root :=
    withDensity_apply _ (ha x)
  have hfin : ν univ ≠ ⊤ := by
    dsimp [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hlim := tendsto_measure_iInter_atTop (μ := ν) (s := A)
    (fun x => (ha x).nullMeasurableSet) (fun _ _ h _ hw => lt_of_le_of_lt h hw)
    ⟨(0:ℝ), ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))⟩
  have hzero : (⋂ x : ℝ, A x) = ∅ := by
    ext w
    simp only [mem_iInter,mem_empty_iff_false,iff_false]
    exact fun hw => (lt_irrefl (J w)) (hw (J w))
  simpa only [Function.comp_def,he,hzero,measure_empty] using hlim

private theorem squareTail_markov {J : JointPath → ℝ} (hm : Measurable J)
    {x : ℝ} (hx : 0 < x) :
    root {w | x < J w} ≤
      (∫⁻ w in {w | x < J w}, ENNReal.ofReal ((J w)^2) ∂root) / ENNReal.ofReal (x^2) := by
  let A : Set JointPath := {w | x < J w}
  have ha : MeasurableSet A := measurableSet_lt measurable_const hm
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)]
  calc
    root A * ENNReal.ofReal (x^2) = ∫⁻ _ in A, ENNReal.ofReal (x^2) ∂root := by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,mul_comm]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem ha] with w hw
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx.le hw.le 2)

private theorem cover_bound {j : RelDom} {f : Conf → ℝ} {v : JointPath → C(ℝ≥0,ℝ)}
    (hv : QCPath j f v) {a b : ℝ≥0} (hab : a ≤ b) (x : ℝ) :
    root {w | x < IntervalSup v a b w} ≤
      ((⌊b-a⌋₊ + 1 : ℕ) : ℝ≥0∞) * root {w | x < IntervalSup v 0 1 w} := by
  let n := ⌊b-a⌋₊ + 1
  let D := fun k : ℕ => {w | x < IntervalSup v (a+k) ((a+k)+1) w}
  have hcover : {w | x < IntervalSup v a b w} ⊆ ⋃ k ∈ Finset.range n, D k := by
    intro w hw
    by_contra! hnot
    have hle : IntervalSup v a b w ≤ x := by
      unfold IntervalSup
      apply csSup_le ((nonempty_Icc.mpr hab).image _)
      intro y hy
      obtain ⟨t,ht,hy⟩ := hy
      let k := ⌊t-a⌋₊
      have hk : k ∈ Finset.range n := Finset.mem_range.mpr
        (Nat.lt_succ_iff.mpr (Nat.floor_mono (tsub_le_tsub_right ht.2 _)))
      have ht₁ : a + (k:ℝ≥0) ≤ t := by
        have h := add_le_add_right (Nat.floor_le (a := t-a) bot_le) a
        rwa [add_tsub_cancel_of_le ht.1] at h
      have ht₂ : t ≤ (a + (k:ℝ≥0)) + 1 := by
        have h := add_le_add_right (Nat.lt_floor_add_one (t-a)).le a
        rwa [add_tsub_cancel_of_le ht.1, ← add_assoc] at h
      have hy' := le_csSup (bdd_intervalValues (v w) (a+k) ((a+k)+1))
        (mem_image_of_mem (fun t => |v w t|) ⟨ht₁,ht₂⟩)
      have hn : w ∉ D k := fun hd => hnot (mem_iUnion₂.mpr ⟨k,hk,hd⟩)
      rw [← hy]
      exact hy'.trans (le_of_not_gt hn)
    exact (not_lt_of_ge hle) hw
  calc
    _ ≤ root (⋃ k ∈ Finset.range n, D k) := measure_mono hcover
    _ ≤ ∑ k ∈ Finset.range n, root (D k) := measure_biUnion_finset_le _ _
    _ = _ := by
      simp only [D,unitSup_stationary hv,Finset.sum_const,Finset.card_range,nsmul_eq_mul,n]

private theorem interval_scaled_event {v : JointPath → C(ℝ≥0,ℝ)} {a b L : ℝ≥0}
    (hab : a ≤ b) (hL : 0 < L) (ε : ℝ) :
    {w | ε < |(Real.sqrt (L:ℝ))⁻¹ * IntervalSup v a b w - 0|} =
      {w | ε * Real.sqrt (L:ℝ) < IntervalSup v a b w} := by
  ext w
  have hs : 0 < Real.sqrt (L:ℝ) := Real.sqrt_pos_of_pos (NNReal.coe_pos.mpr hL)
  simp only [mem_ofPred_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (inv_nonneg.mpr hs.le) (intervalSup_nonneg v hab w))]
  rw [← div_eq_inv_mul, lt_div_iff₀ hs]

/-- Linear-length intervals, including moving starting times, have a negligible
corrector supremum at the square-root scale. -/
theorem intervalSup_negligible {j : RelDom} {f : Conf → ℝ} {v : JointPath → C(ℝ≥0,ℝ)}
    (hv : QCPath j f v) (hL2 : MemLp (IntervalSup v 0 1) 2 root)
    (a b : ℝ≥0 → ℝ≥0) (hab : ∀ L, a L ≤ b L)
    (hlen : ∃ c : ℝ≥0, ∀ᶠ L in atTop, b L-a L ≤ c*L) :
    InProb root atTop (fun (L : ℝ≥0) w => (Real.sqrt (L:ℝ))⁻¹ * IntervalSup v (a L) (b L) w) 0 := by
  intro ε hε
  obtain ⟨c,hc⟩ := hlen
  let J := IntervalSup v 0 1
  let Tail (x : ℝ) := ∫⁻ w in {w | x < J w}, ENNReal.ofReal ((J w)^2) ∂root
  have hJ : Measurable J := measurable_intervalSup hv.2.1 0 1
  have htail : Tendsto Tail atTop (𝓝 0) := squareTail_tendsto hJ hL2.integrable_sq
  have hscale : Tendsto (fun L : ℝ≥0 => ε * Real.sqrt (L:ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hε).mpr (Real.tendsto_sqrt_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id))
  have hdom : Tendsto (fun L : ℝ≥0 =>
      ENNReal.ofReal (((c:ℝ)+1)/ε^2) * Tail (ε * Real.sqrt (L:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      ENNReal.Tendsto.const_mul (htail.comp hscale)
        (a := ENNReal.ofReal (((c:ℝ)+1)/ε^2)) (Or.inr ENNReal.ofReal_ne_top)
  refine (tendsto_const_nhds (x := (0:ℝ≥0∞))).squeeze' hdom
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hc,eventually_ge_atTop (1:ℝ≥0)] with L hL h1
  have hpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (zero_lt_one.trans_le h1)
  let x := ε * Real.sqrt (L:ℝ)
  let n := ⌊b L - a L⌋₊ + 1
  have hx : 0 < x := mul_pos hε (Real.sqrt_pos_of_pos hpos)
  have hn : (n:ℝ) ≤ ((c:ℝ)+1) * (L:ℝ) := by
    have hb : (⌊b L - a L⌋₊ : ℝ≥0) ≤ c*L := (Nat.floor_le bot_le).trans hL
    have hb' : (⌊b L - a L⌋₊ : ℝ) ≤ (c:ℝ)*(L:ℝ) := by exact_mod_cast hb
    dsimp [n]
    push_cast
    linarith [(show (1:ℝ) ≤ (L:ℝ) by exact_mod_cast h1)]
  have hx2 : x^2 = ε^2 * (L:ℝ) := by
    dsimp [x]
    rw [mul_pow,Real.sq_sqrt hpos.le]
  rw [interval_scaled_event (hab L) (NNReal.coe_pos.mp hpos) ε]
  change root {w | x < IntervalSup v (a L) (b L) w} ≤ ENNReal.ofReal (((c:ℝ)+1)/ε^2) * Tail x
  calc
    _ ≤ (n:ℝ≥0∞) * root {w | x < J w} := cover_bound hv (hab L) x
    _ ≤ ENNReal.ofReal (((c:ℝ)+1)*(L:ℝ)) * (Tail x / ENNReal.ofReal (x^2)) := by
      apply mul_le_mul'
      · exact (ENNReal.ofReal_natCast n) ▸ ENNReal.ofReal_le_ofReal hn
      · exact squareTail_markov hJ hx
    _ = (ENNReal.ofReal (((c:ℝ)+1)*(L:ℝ)) / ENNReal.ofReal (x^2)) * Tail x := by
      simp only [div_eq_mul_inv]
      ac_rfl
    _ = _ := by
      have hr : ENNReal.ofReal (((c:ℝ)+1)*(L:ℝ)) / ENNReal.ofReal (x^2) =
          ENNReal.ofReal (((c:ℝ)+1)/ε^2) := by
        rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hx),hx2]
        congr 1
        field_simp
      rw [hr]

end RelativePathVersions

theorem ginInf_H7 : H7 := by
  intro j
  obtain ⟨f,v,hv⟩ := ginInf_H7Version j
  have hL2 (a : ℝ≥0) := (ginInf_H7MaximalEstimate j f v hv a).1
  exact ⟨f,v,hv,hL2,
    RelativePathVersions.intervalSup_negligible hv (by simpa using hL2 0)⟩

end Ginibre.Fluct
