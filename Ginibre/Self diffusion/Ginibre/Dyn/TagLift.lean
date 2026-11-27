import Ginibre.Dyn.UnmarkedCore
import Ginibre.Dyn.IBPCore
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The localized count-cutoff lift from the relative graph to the unmarked graph. -/

namespace Ginibre.Dyn.TagLift

open Filter MeasureTheory ProbabilityTheory Set Function
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core Ginibre.Static
open GinibreLimit GinibreLimit.Simple GinibrePalm
open scoped ContDiff ENNReal Topology CompactlySupported BigOperators NNReal

noncomputable section

abbrev μ : Measure Conf := (ginInf : Measure Conf)
abbrev μs := UnmarkedCore.particleMeasure μ
abbrev R3 := H3 palmLaw GinInst.νs
abbrev U2 := Lp ℝ 2 μ × Lp ℂ 2 μs

/-- The two spatial bumps, and the scalar cutoff of the weighted local count. -/
structure LiftCutoff (ε : ℝ) where
  φ : ℂ → ℝ
  ϑ : ℂ → ℝ
  θ : ℝ → ℝ
  smoothφ : ContDiff ℝ ∞ φ
  smoothϑ : ContDiff ℝ ∞ ϑ
  smoothθ : ContDiff ℝ ∞ θ
  compactφ : HasCompactSupport φ
  compactϑ : HasCompactSupport ϑ
  supportφ : tsupport φ ⊆ Metric.ball 0 ε
  supportϑ : tsupport ϑ ⊆ Metric.ball 0 (2 * ε)
  φ_zero : φ 0 = 1
  plateauϑ : ∀ z ∈ tsupport φ, ϑ z = 1
  nonnegϑ : ∀ z, 0 ≤ ϑ z
  le_oneϑ : ∀ z, ϑ z ≤ 1
  nonnegθ : ∀ c, 0 ≤ θ c
  le_oneθ : ∀ c, θ c ≤ 1
  plateauθ : ∀ c ≤ (6 / 5 : ℝ), θ c = 1
  zeroθ : ∀ c ≥ (3 / 2 : ℝ), θ c = 0

theorem exists_liftCutoff (ε : ℝ) (hε : 0 < ε) : Nonempty (LiftCutoff ε) := by
  let φ : ContDiffBump (0 : ℂ) := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  let ϑ : ContDiffBump (0 : ℂ) := ⟨ε, 3 * ε / 2, hε, by linarith⟩
  let a (c : ℝ) := (c - 6 / 5) / (3 / 10)
  let θ (c : ℝ) := 1 - Real.smoothTransition (a c)
  have ha : ContDiff ℝ ∞ a :=
    (contDiff_id.sub contDiff_const).div_const _
  have hp : tsupport (φ : ℂ → ℝ) ⊆ Metric.ball 0 ε := by
    rw [φ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by dsimp [φ]; linarith)
  have ht : tsupport (ϑ : ℂ → ℝ) ⊆ Metric.ball 0 (2 * ε) := by
    rw [ϑ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by dsimp [ϑ]; linarith)
  refine ⟨⟨φ, ϑ, θ, φ.contDiff, ϑ.contDiff,
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ha),
    φ.hasCompactSupport, ϑ.hasCompactSupport, hp, ht,
    φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le), ?_,
    fun _ => ϑ.nonneg, fun _ => ϑ.le_one,
    fun c => sub_nonneg.2 (Real.smoothTransition.le_one (a c)),
    fun c => sub_le_self _ (Real.smoothTransition.nonneg (a c)), ?_, ?_⟩⟩
  · exact fun z hz => ϑ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hp hz))
  · intro c hc
    simp [θ, Real.smoothTransition.zero_of_nonpos (show a c ≤ 0 by dsimp [a]; linarith)]
  · intro c hc
    simp [θ, Real.smoothTransition.one_of_one_le (show 1 ≤ a c by dsimp [a]; linarith)]

variable {ε : ℝ}

def LiftCutoff.χ (d : LiftCutoff ε) (z : ℂ) : ℝ := (d.ϑ z)^2

theorem LiftCutoff.smoothχ (d : LiftCutoff ε) : ContDiff ℝ ∞ d.χ := d.smoothϑ.pow 2

theorem LiftCutoff.compactχ (d : LiftCutoff ε) : HasCompactSupport d.χ :=
  HasCompactSupport.intro d.compactϑ fun z hz => by
    simp [LiftCutoff.χ, image_eq_zero_of_notMem_tsupport hz]

def LiftCutoff.χTest (d : LiftCutoff ε) : C_c(ℂ, ℝ) :=
  ⟨⟨d.χ, d.smoothχ.continuous⟩, d.compactχ⟩

def countWeight (d : LiftCutoff ε) (ξ : Conf) : ℝ := ξ.stat d.χTest

def centredRemainder (ξ : Conf) (x : ℂ) : Conf := shift (-x) (eraseAt ξ x)

theorem measurable_centredRemainder : Measurable (fun p : Conf × ℂ => centredRemainder p.1 p.2) :=
  measurable_shiftPair.comp (measurable_snd.neg.prodMk
    (measurable_eraseAt.comp (measurable_snd.prodMk measurable_fst)))

def tagSum (d : LiftCutoff ε) (u : Conf → ℝ) (ξ : Conf) : ℝ :=
  ∫ x, d.φ x * u (centredRemainder ξ x) ∂ξ.toMeasure

def liftValue (d : LiftCutoff ε) (u : Conf → ℝ) (ξ : Conf) : ℝ :=
  d.θ (countWeight d ξ) * tagSum d u ξ

def tagField (d : LiftCutoff ε) (u : Conf → ℝ) (p : Conf × ℂ) : ℂ :=
  d.θ (countWeight d p.1) • ∫ x, if x = p.2 then
    u (centredRemainder p.1 x) • gradient d.φ x else 0 ∂p.1.toMeasure

def derivativeField (d : LiftCutoff ε) (G : Conf → ℂ) (H : Conf × ℂ → ℂ) (p : Conf × ℂ) : ℂ :=
  d.θ (countWeight d p.1) • ∫ x, d.φ x •
    (if x = p.2 then -G (centredRemainder p.1 x)
     else H (centredRemainder p.1 x, p.2 - x)) ∂p.1.toMeasure

def countField (d : LiftCutoff ε) (u : Conf → ℝ) (p : Conf × ℂ) : ℂ :=
  (deriv d.θ (countWeight d p.1) * tagSum d u p.1) • gradient d.χ p.2

def liftField (d : LiftCutoff ε) (u : Conf → ℝ) (G : Conf → ℂ) (H : Conf × ℂ → ℂ)
    (p : Conf × ℂ) : ℂ :=
  tagField d u p + derivativeField d G H p + countField d u p

theorem measurable_countWeight (d : LiftCutoff ε) : Measurable (countWeight d) :=
  measurable_stat d.χTest

private theorem measurable_tagIntegrand (d : LiftCutoff ε) {u : Conf → ℝ} (hu : Measurable u) :
    Measurable (fun p : Conf × ℂ => d.φ p.2 * u (centredRemainder p.1 p.2)) :=
  (d.smoothφ.continuous.measurable.comp measurable_snd).mul (hu.comp measurable_centredRemainder)

theorem measurable_tagSum (d : LiftCutoff ε) {u : Conf → ℝ} (hu : Measurable u) :
    Measurable (tagSum d u) :=
  ((measurable_tagIntegrand d hu).stronglyMeasurable.integral_kernel_prod_right'
    (κ := confKernel)).measurable

theorem measurable_liftValue (d : LiftCutoff ε) {u : Conf → ℝ} (hu : Measurable u) :
    Measurable (liftValue d u) :=
  (d.smoothθ.continuous.measurable.comp (measurable_countWeight d)).mul (measurable_tagSum d hu)

private theorem continuous_gradient {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp (hf.continuous_fderiv (by simp))

private theorem measurable_tagField (d : LiftCutoff ε) {u : Conf → ℝ} (hu : Measurable u) :
    Measurable (tagField d u) := by
  let κ : Kernel (Conf × ℂ) ℂ := confKernel.comap Prod.fst measurable_fst
  have hr : Measurable (fun q : (Conf × ℂ) × ℂ => centredRemainder q.1.1 q.2) :=
    measurable_centredRemainder.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have he : MeasurableSet {q : (Conf × ℂ) × ℂ | q.2 = q.1.2} :=
    measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst)
  have ht : Measurable (fun q : (Conf × ℂ) × ℂ => if q.2 = q.1.2 then
      u (centredRemainder q.1.1 q.2) • gradient d.φ q.2 else 0) :=
    ((hu.comp hr).smul ((continuous_gradient d.smoothφ).measurable.comp measurable_snd)).ite
      he measurable_const
  exact (d.smoothθ.continuous.measurable.comp ((measurable_countWeight d).comp measurable_fst)).smul
    (ht.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

private theorem measurable_derivativeField (d : LiftCutoff ε) {G : Conf → ℂ} {H : Conf × ℂ → ℂ}
    (hG : Measurable G) (hH : Measurable H) : Measurable (derivativeField d G H) := by
  let κ : Kernel (Conf × ℂ) ℂ := confKernel.comap Prod.fst measurable_fst
  let F := fun q : (Conf × ℂ) × ℂ => centredRemainder q.1.1 q.2
  have hF : Measurable F := measurable_centredRemainder.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have he : MeasurableSet {q : (Conf × ℂ) × ℂ | q.2 = q.1.2} :=
    measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst)
  have hθ : Measurable (fun p : Conf × ℂ => d.θ (countWeight d p.1)) :=
    d.smoothθ.continuous.measurable.comp ((measurable_countWeight d).comp measurable_fst)
  have h : Measurable (fun q : (Conf × ℂ) × ℂ => d.φ q.2 •
      (if q.2 = q.1.2 then -G (F q) else H (F q, q.1.2 - q.2))) :=
    (d.smoothφ.continuous.measurable.comp measurable_snd).smul
      ((hG.comp hF).neg.ite he (hH.comp (hF.prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd))))
  exact hθ.smul (h.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

private theorem measurable_countField (d : LiftCutoff ε) {u : Conf → ℝ} (hu : Measurable u) :
    Measurable (countField d u) :=
  ((((d.smoothθ.continuous_deriv (by simp)).measurable.comp (measurable_countWeight d)).mul
    (measurable_tagSum d hu)).comp measurable_fst).smul
      ((continuous_gradient d.smoothχ).measurable.comp measurable_snd)

theorem measurable_liftField (d : LiftCutoff ε) {u : Conf → ℝ} {G : Conf → ℂ}
    {H : Conf × ℂ → ℂ} (hu : Measurable u) (hG : Measurable G) (hH : Measurable H) :
    Measurable (liftField d u G H) :=
  ((measurable_tagField d hu).add (measurable_derivativeField d hG hH)).add
    (measurable_countField d hu)

private theorem phi_zero_outside (d : LiftCutoff ε) {x : ℂ} (hx : x ∉ Metric.ball 0 ε) :
    d.φ x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hh => hx (d.supportφ hh))

theorem chi_zero_outside (d : LiftCutoff ε) {x : ℂ} (hx : x ∉ Metric.ball 0 (2 * ε)) :
    d.χ x = 0 := by
  have hz := image_eq_zero_of_notMem_tsupport (f := d.ϑ) (fun hh => hx (d.supportϑ hh))
  simp [LiftCutoff.χ, hz]

private theorem gradient_eq_zero_outside {f : ℂ → ℝ} {x : ℂ} (hx : x ∉ tsupport f) :
    gradient f x = 0 := by
  have hd : fderiv ℝ f x = 0 := notMem_support.1 (fun h => hx (support_fderiv_subset ℝ h))
  simp [gradient, hd]

private theorem integral_ofTuple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℂ → E) {n : ℕ} (w : Fin n → ℂ) :
    ∫ x, f x ∂(ofTuple w).toMeasure = ∑ i, f (w i) := by
  rw [ofTuple_toMeasure, Ginibre.Finite.conf,
    integral_finsetSum_measure (fun i _ => integrable_dirac enorm_lt_top)]
  simp [integral_dirac]

private theorem integrable_conf_of_bounded_support {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ξ : Conf) (f : ℂ → E) (r : ℝ)
    (hz : ∀ x ∉ Metric.ball (0 : ℂ) r, f x = 0) : Integrable f ξ.toMeasure := by
  obtain ⟨n, w, hw⟩ := exists_tuple_restrict ξ 0 r
  have hw' : IntegrableOn f (Metric.ball 0 r) ξ.toMeasure := by
    unfold IntegrableOn
    rw [hw, Ginibre.Finite.conf, integrable_finsetSum_measure]
    exact fun _ _ => integrable_dirac enorm_lt_top
  exact ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 hw').congr
    (Eventually.of_forall fun x => by
      by_cases hx : x ∈ Metric.ball (0 : ℂ) r
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, hz x hx])

private theorem erase_addDirac_self (ξ : Conf) (x : ℂ) : eraseAt (GinInst.addDirac ξ x) x = ξ := by
  have hx : 1 ≤ (GinInst.addDirac ξ x).toMeasure {x} := by
    change 1 ≤ (ξ.toMeasure + Measure.dirac x) {x}
    simp [Measure.add_apply]
  refine Conf.ext ?_
  have he := congrArg (fun m : Measure ℂ => m - Measure.dirac x) (eraseAt_add _ _ hx)
  simpa only [GinInst.addDirac, Measure.add_sub_cancel] using he.symm

private theorem ofTuple_eq_addDirac {n : ℕ} (w : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ofTuple w = GinInst.addDirac (ofTuple (w ∘ i.succAbove)) (w i) := by
  apply Conf.ext
  change (ofTuple w).toMeasure = (ofTuple (w ∘ i.succAbove)).toMeasure + Measure.dirac (w i)
  simp only [ofTuple_toMeasure, Ginibre.Finite.conf, Function.comp_apply]
  rw [Fin.sum_univ_succAbove (fun j => Measure.dirac (w j)) i, add_comm]

private theorem centredRemainder_ofTuple {n : ℕ} (w : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    centredRemainder (ofTuple w) (w i) =
      ofTuple (fun j => w (i.succAbove j) - w i) := by
  unfold centredRemainder
  rw [show eraseAt (ofTuple w) (w i) = ofTuple (w ∘ i.succAbove) by
    rw [ofTuple_eq_addDirac w i, erase_addDirac_self], shift_ofTuple]
  rfl

theorem liftValue_ofTuple_succ (d : LiftCutoff ε) (u : Conf → ℝ) {n : ℕ} (w : Fin (n + 1) → ℂ) :
    liftValue d u (ofTuple w) = d.θ (∑ j, d.χ (w j)) *
      ∑ i, d.φ (w i) * u (ofTuple (fun j => w (i.succAbove j) - w i)) := by
  unfold liftValue countWeight tagSum
  rw [stat_ofTuple, integral_ofTuple]
  simp_rw [centredRemainder_ofTuple]
  rfl

theorem liftValue_ofTuple_zero (d : LiftCutoff ε) (u : Conf → ℝ) (w : Fin 0 → ℂ) :
    liftValue d u (ofTuple w) = 0 := by
  unfold liftValue tagSum
  rw [integral_ofTuple]
  simp

private theorem restriction_centredRemainder {ξ ξ' : Conf} {S R : ℝ} (x : ℂ)
    (hr : ξ.toMeasure.restrict (Metric.ball 0 S) = ξ'.toMeasure.restrict (Metric.ball 0 S))
    (hx : x ∈ Metric.ball 0 S)
    (hsub : (fun z : ℂ => z + -x) ⁻¹' Metric.ball 0 R ⊆ Metric.ball 0 S) :
    (centredRemainder ξ x).toMeasure.restrict (Metric.ball 0 R) =
      (centredRemainder ξ' x).toMeasure.restrict (Metric.ball 0 R) := by
  let B := Metric.ball (0 : ℂ) R
  let U := (fun z : ℂ => z + -x) ⁻¹' B
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hU : MeasurableSet U := (measurable_add_const (-x)) hB
  have htop : ξ.toMeasure {x} = ξ'.toMeasure {x} := by
    have he := congrArg (fun m : Measure ℂ => m {x}) hr
    simpa [Measure.restrict_apply (measurableSet_singleton x),
      Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hx)] using he
  have hrest (t : Set ℂ) (ht : MeasurableSet t) (hts : t ⊆ Metric.ball 0 S) :
      ξ.toMeasure t = ξ'.toMeasure t := by
    have he := congrArg (fun m : Measure ℂ => m t) hr
    simpa [Measure.restrict_apply ht, Set.inter_eq_left.2 hts] using he
  have h : (eraseAt ξ x).toMeasure.restrict U = (eraseAt ξ' x).toMeasure.restrict U := by
    apply Measure.ext
    intro t ht
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
      eraseAt_apply _ _ (ht.inter hU), eraseAt_apply _ _ (ht.inter hU),
      hrest _ (ht.inter hU) (inter_subset_right.trans hsub), htop]
  unfold centredRemainder
  rw [shift_toMeasure, shift_toMeasure, Measure.restrict_map (measurable_add_const _) hB,
    Measure.restrict_map (measurable_add_const _) hB, h]

theorem liftValue_mem_Csector (d : LiftCutoff ε) {u : Conf → ℝ} (hu : u ∈ Csector) :
    liftValue d u ∈ Csector := by
  refine ⟨measurable_liftValue d hu.1, ?_, ?_⟩
  · obtain ⟨R, hR⟩ := hu.2.1
    let S := |R| + 2 * |ε| + 1
    have hsubφ : Metric.ball (0 : ℂ) ε ⊆ Metric.ball 0 S :=
      Metric.ball_subset_ball (by dsimp [S]; linarith [le_abs_self ε, abs_nonneg R, abs_nonneg ε])
    have hsubχ : Metric.ball (0 : ℂ) (2 * ε) ⊆ Metric.ball 0 S :=
      Metric.ball_subset_ball (by dsimp [S]; linarith [le_abs_self ε, abs_nonneg R])
    refine ⟨S, fun ξ ξ' hr => ?_⟩
    have hc : countWeight d ξ = countWeight d ξ' := by
      unfold countWeight Conf.stat
      have hz μ : ∀ᵐ x ∂(μ : Measure ℂ), x ∉ Metric.ball (0 : ℂ) S → d.χ x = 0 :=
        Eventually.of_forall fun _ hx => chi_zero_outside d (fun hh => hx (hsubχ hh))
      change (∫ x, d.χ x ∂ξ.toMeasure) = ∫ x, d.χ x ∂ξ'.toMeasure
      rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (hz ξ.toMeasure),
        ← setIntegral_eq_integral_of_ae_compl_eq_zero (hz ξ'.toMeasure), hr]
    have hs : tagSum d u ξ = tagSum d u ξ' := by
      unfold tagSum
      have hz (η : Conf) : ∀ᵐ x ∂η.toMeasure, x ∉ Metric.ball (0 : ℂ) S →
          d.φ x * u (centredRemainder η x) = 0 :=
        Eventually.of_forall fun _ hx => by
          rw [phi_zero_outside d (fun hh => hx (hsubφ hh)), zero_mul]
      rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (hz ξ),
        ← setIntegral_eq_integral_of_ae_compl_eq_zero (hz ξ'), hr]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      by_cases h : x ∈ Metric.ball (0 : ℂ) ε
      · apply congrArg (d.φ x * ·)
        apply hR
        refine restriction_centredRemainder x hr hx fun z hz => ?_
        have hz' : ‖z - x‖ < R := by
          change z + -x ∈ Metric.ball 0 R at hz
          simpa only [sub_eq_add_neg, Metric.mem_ball, dist_zero_right] using hz
        have hx' : ‖x‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using h
        rw [Metric.mem_ball, dist_zero_right]
        calc
          ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
          _ < S := by dsimp [S]; linarith [le_abs_self R, le_abs_self ε, abs_nonneg ε]
      · simp [phi_zero_outside d h]
    rw [liftValue, liftValue, hc, hs]
  · intro n
    cases n with
    | zero =>
      simpa only [liftValue_ofTuple_zero] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin 0 → ℂ => (0 : ℝ)))
    | succ n =>
      simp_rw [liftValue_ofTuple_succ]
      refine (d.smoothθ.comp (ContDiff.sum fun j _ =>
        d.smoothχ.comp (contDiff_apply ℝ ℂ j))).mul ?_
      exact ContDiff.sum fun i _ => (d.smoothφ.comp (contDiff_apply ℝ ℂ i)).mul
        ((hu.2.2 n).comp (contDiff_pi.2 fun j =>
          (contDiff_apply ℝ ℂ (i.succAbove j)).sub (contDiff_apply ℝ ℂ i)))

private theorem ae_atom (ξ : Conf) : ∀ᵐ x ∂ξ.toMeasure, 1 ≤ ξ.toMeasure {x} := by
  have h : ∀ᵐ x ∂ξ.toMeasure, 0 < ξ.toMeasure {x} := ae_iff.2 (measure_compl_atoms ξ)
  filter_upwards [h] with x hx
  obtain ⟨n, hn⟩ := singleton_count ξ x
  rw [hn] at hx ⊢
  have hn' : 1 ≤ n := by exact_mod_cast (show (0 : ℝ≥0∞) < n from hx)
  exact_mod_cast hn'

private theorem erase_addDirac_atom (ξ : Conf) (x z : ℂ) (hx : 1 ≤ ξ.toMeasure {x}) :
    eraseAt (GinInst.addDirac ξ z) x = GinInst.addDirac (eraseAt ξ x) z := by
  have hxx : 1 ≤ (GinInst.addDirac ξ z).toMeasure {x} := by
    change 1 ≤ (ξ.toMeasure + Measure.dirac z) {x}
    exact hx.trans (Measure.le_add_right le_rfl _)
  apply Conf.ext
  have he := (eraseAt_add (GinInst.addDirac ξ z) x hxx).symm
  change (eraseAt (GinInst.addDirac ξ z) x).toMeasure + Measure.dirac x =
    ξ.toMeasure + Measure.dirac z at he
  rw [eraseAt_add ξ x hx, add_right_comm] at he
  have ht := congrArg (fun m : Measure ℂ => m - Measure.dirac x) he
  simpa only [GinInst.addDirac, Measure.add_sub_cancel] using ht

theorem reinsert_centredRemainder (ξ : Conf) (x : ℂ) (hx : 1 ≤ ξ.toMeasure {x}) :
    GinInst.addDirac (shift x (centredRemainder ξ x)) x = ξ := by
  unfold centredRemainder
  rw [shift_shift_neg]
  exact Conf.ext (eraseAt_add ξ x hx).symm

private theorem eraseAt_singleton_zero {ξ : Conf} (hξ : simple ξ) (y : ℂ)
    (hy : 1 ≤ ξ.toMeasure {y}) : (eraseAt ξ y).toMeasure {y} = 0 := by
  have hle : ξ.toMeasure {y} ≤ 1 := by
    rw [← mult_cast]
    exact_mod_cast hξ y
  rw [eraseAt_apply _ _ (measurableSet_singleton y), ite_eq_left hy, indicator_of_mem (mem_singleton y),
    Pi.one_apply, tsub_eq_zero_of_le hle]

private theorem ae_ne_eraseAt {ξ : Conf} (hξ : simple ξ) (y : ℂ) (hy : 1 ≤ ξ.toMeasure {y}) :
    ∀ᵐ x ∂(eraseAt ξ y).toMeasure, x ≠ y := by
  apply ae_iff.2
  simpa using eraseAt_singleton_zero hξ y hy

private theorem gradient_translate {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℂ) :
    HasGradientAt (fun h : ℂ => f (x + h)) (gradient f x) 0 := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : HasFDerivAt f (fderiv ℝ f x) (x + 0) := by
    simpa using (hf.differentiable (by simp) x).hasFDerivAt
  simpa [Function.comp_def, gradient] using h.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).const_add x)

private theorem gradient_mul {f g : ℂ → ℝ} {a b : ℂ}
    (hf : HasGradientAt f a 0) (hg : HasGradientAt g b 0) :
    HasGradientAt (fun h => f h * g h) (g 0 • a + f 0 • b) 0 := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa only [Pi.mul_apply, map_add, map_smul, add_comm] using hf.hasFDerivAt.fun_mul hg.hasFDerivAt

private theorem gradient_comp_real {f : ℂ → ℝ} {a : ℂ} {θ : ℝ → ℝ}
    (hf : HasGradientAt f a 0) (hθ : DifferentiableAt ℝ θ (f 0)) :
    HasGradientAt (θ ∘ f) (deriv θ (f 0) • a) 0 := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hθ.hasDerivAt.comp_hasFDerivAt 0 hf.hasFDerivAt

private theorem tag_derivative {u : Conf → ℝ} (hu : u ∈ Csector) (η : Conf) :
    HasGradientAt (fun h : ℂ => u (shift (-h) η)) (-GinInst.kin.D u η) 0 := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]
  have hn := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).fun_neg
  have h : HasFDerivAt (fun a => u (GinInst.kin.shift a η))
      ((InnerProductSpace.toDual ℝ ℂ) (GinInst.kin.D u η)) ((fun h : ℂ => -id h) 0) := by
    simpa only [id_eq, neg_zero] using
      (Kinematics.hasGradientAt_D (guard_kin_Csector hu) η).hasFDerivAt
  have hc := h.comp (0 : ℂ) hn
  rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] at hc
  exact hc

private theorem tagSum_move {u : Conf → ℝ} (d : LiftCutoff ε) (ξ : Conf) (y h : ℂ)
    (hy : 1 ≤ ξ.toMeasure {y}) :
    tagSum d u (GinInst.kin.move (ξ, y) h) =
      (∫ x, d.φ x * u (GinInst.kin.move (centredRemainder ξ x, y - x) h)
        ∂(eraseAt ξ y).toMeasure) +
        d.φ (y + h) * u (shift (-h) (centredRemainder ξ y)) := by
  let ζ := eraseAt ξ y
  let ξh := GinInst.addDirac ζ (y + h)
  change tagSum d u ξh = _
  unfold tagSum
  change (∫ x, d.φ x * u (centredRemainder ξh x) ∂(ζ.toMeasure + Measure.dirac (y + h))) = _
  rw [integral_add_measure
    (integrable_conf_of_bounded_support ζ _ ε fun x hx => by rw [phi_zero_outside d hx, zero_mul])
    (integrable_dirac enorm_lt_top), integral_dirac]
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_atom ζ] with x hx
    congr 1
    have hrem : eraseAt ζ x = eraseAt (eraseAt ξ x) y := by
      have hξ' : ξ = GinInst.addDirac ζ y := Conf.ext (eraseAt_add ξ y hy)
      rw [show eraseAt ξ x = GinInst.addDirac (eraseAt ζ x) y by
        rw [hξ', erase_addDirac_atom _ _ _ hx], erase_addDirac_self]
    unfold centredRemainder
    rw [show eraseAt ξh x = GinInst.addDirac (eraseAt ζ x) (y+h) from
      erase_addDirac_atom _ _ _ hx, GinInst.shift_addDirac]
    apply congrArg u
    change GinInst.addDirac (shift (-x) (eraseAt ζ x)) (y + h + -x) =
      GinInst.addDirac (eraseAt (shift (-x) (eraseAt ξ x)) (y - x)) (y - x + h)
    rw [show y - x = y + -x by simp [sub_eq_add_neg],
      ← shift_eraseAt (-x) y (eraseAt ξ x), hrem]
    congr 1
    abel
  · unfold centredRemainder
    rw [show eraseAt ξh (y + h) = ζ from erase_addDirac_self _ _, shift_shift]
    congr 3
    abel

private theorem countWeight_addDirac (d : LiftCutoff ε) (ξ : Conf) (y : ℂ) :
    countWeight d (GinInst.addDirac ξ y) = countWeight d ξ + d.χ y := by
  unfold countWeight Conf.stat
  change (∫ z, d.χTest z ∂(ξ.toMeasure + Measure.dirac y)) =
    (∫ z, d.χTest z ∂ξ.toMeasure) + d.χTest y
  rw [integral_add_measure (ξ.integrable d.χTest) (integrable_dirac enorm_lt_top), integral_dirac]

private theorem hasGradientAt_count_move (d : LiftCutoff ε) (ξ : Conf) (y : ℂ) :
    HasGradientAt (fun h => countWeight d (GinInst.kin.move (ξ, y) h)) (gradient d.χ y) 0 := by
  simp only [GinInst.kin, countWeight_addDirac]
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (gradient_translate d.smoothχ y).hasFDerivAt.const_add _

private theorem hasGradientAt_tagSum_move (d : LiftCutoff ε) {u : Conf → ℝ} (hu : u ∈ Csector)
    (ξ : Conf) (y : ℂ) (hy : 1 ≤ ξ.toMeasure {y}) :
    HasGradientAt (fun h => tagSum d u (GinInst.kin.move (ξ, y) h))
      ((∫ x, d.φ x • GinInst.kin.grad u (centredRemainder ξ x, y - x)
          ∂(eraseAt ξ y).toMeasure) +
        (u (centredRemainder ξ y) • gradient d.φ y +
          d.φ y • -GinInst.kin.D u (centredRemainder ξ y))) 0 := by
  let ζ := eraseAt ξ y
  let f (x h : ℂ) := d.φ x * u (GinInst.kin.move (centredRemainder ξ x, y - x) h)
  let g (x : ℂ) := d.φ x • GinInst.kin.grad u (centredRemainder ξ x, y - x)
  obtain ⟨n, w, hw⟩ := exists_tuple_restrict ζ 0 ε
  have hfin (h : ℂ) : (∫ x, f x h ∂ζ.toMeasure) = ∑ i, f (w i) h := by
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero
      (Eventually.of_forall (fun x hx => show f x h = 0 by simp [f, phi_zero_outside d hx])),
      hw, ← ofTuple_toMeasure, integral_ofTuple]
  have hfin' : (∫ x, g x ∂ζ.toMeasure) = ∑ i, g (w i) := by
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero
      (Eventually.of_forall (fun x hx => show g x = 0 by simp [g, phi_zero_outside d hx])),
      hw, ← ofTuple_toMeasure, integral_ofTuple]
  have hterm (x : ℂ) : HasGradientAt (f x) (g x) 0 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [f, g, map_smul, smul_eq_mul] using
      ((Kinematics.hasGradientAt_grad (guard_kin_Csector hu)
        (centredRemainder ξ x, y - x)).hasFDerivAt.const_mul (d.φ x))
  have hs : HasGradientAt (fun h => ∫ x, f x h ∂ζ.toMeasure) (∫ x, g x ∂ζ.toMeasure) 0 := by
    simp_rw [hfin, hfin', hasGradientAt_iff_hasFDerivAt, map_sum]
    exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hterm (w i)).hasFDerivAt
  have ht := gradient_mul (gradient_translate d.smoothφ y) (tag_derivative hu (centredRemainder ξ y))
  have ht' : HasGradientAt (fun h => d.φ (y + h) * u (shift (-h) (centredRemainder ξ y)))
      (u (centredRemainder ξ y) • gradient d.φ y +
        d.φ y • -GinInst.kin.D u (centredRemainder ξ y)) 0 := by
    simpa only [add_zero, neg_zero, shift_zero] using ht
  simp_rw [tagSum_move d ξ y _ hy, hasGradientAt_iff_hasFDerivAt, map_add]
  simpa only [map_add] using hs.hasFDerivAt.fun_add ht'.hasFDerivAt

private theorem tagField_at_atom (d : LiftCutoff ε) (u : Conf → ℝ) {ξ : Conf}
    (hξ : simple ξ) (y : ℂ) (hy : 1 ≤ ξ.toMeasure {y}) :
    tagField d u (ξ, y) = d.θ (countWeight d ξ) •
      (u (centredRemainder ξ y) • gradient d.φ y) := by
  classical
  unfold tagField
  change d.θ (countWeight d ξ) • (∫ x, (if x = y then
    u (centredRemainder ξ x) • gradient d.φ x else 0) ∂ξ.toMeasure) = _
  congr 1
  rw [eraseAt_add ξ y hy, integral_add_measure _ (integrable_dirac enorm_lt_top), integral_dirac]
  · simp only [ite_true]
    have h : (∫ x, (if x = y then u (centredRemainder ξ x) • gradient d.φ x else 0)
        ∂(eraseAt ξ y).toMeasure) = 0 := by
      calc
        _ = ∫ _ : ℂ, (0 : ℂ) ∂(eraseAt ξ y).toMeasure :=
          integral_congr_ae ((ae_ne_eraseAt hξ y hy).mono fun x hx => ite_eq_right hx)
        _ = 0 := integral_zero _ _
    rw [h, zero_add]
  · exact (integrable_zero ℂ ℂ (eraseAt ξ y).toMeasure).congr
      ((ae_ne_eraseAt hξ y hy).mono fun x hx => (ite_eq_right hx).symm)

private theorem derivativeField_at_atom (d : LiftCutoff ε) (G : Conf → ℂ) (H : Conf × ℂ → ℂ)
    {ξ : Conf} (hξ : simple ξ) (y : ℂ) (hy : 1 ≤ ξ.toMeasure {y}) :
    derivativeField d G H (ξ, y) = d.θ (countWeight d ξ) •
      ((∫ x, d.φ x • H (centredRemainder ξ x, y - x) ∂(eraseAt ξ y).toMeasure) +
        d.φ y • -G (centredRemainder ξ y)) := by
  classical
  unfold derivativeField
  change d.θ (countWeight d ξ) • (∫ x, d.φ x •
    (if x = y then -G (centredRemainder ξ x) else H (centredRemainder ξ x, y - x))
      ∂ξ.toMeasure) = _
  congr 1
  rw [eraseAt_add ξ y hy,
    integral_add_measure
      (integrable_conf_of_bounded_support _ _ ε fun x hx => by simp [phi_zero_outside d hx])
      (integrable_dirac enorm_lt_top), integral_dirac, ite_eq_left rfl]
  congr 1
  exact integral_congr_ae ((ae_ne_eraseAt hξ y hy).mono fun x hx => by simp [hx])

theorem particleGrad_liftValue (d : LiftCutoff ε) {u : Conf → ℝ} (hu : u ∈ Csector) :
    UnmarkedCore.particleGrad (liftValue d u) =ᵐ[μs]
      liftField d u (GinInst.kin.D u) (GinInst.kin.grad u) := by
  have hmeq : MeasurableSet {p : Conf × ℂ | simple p.1 ∧ 1 ≤ p.1.toMeasure {p.2}} :=
    (measurable_fst measurableSet_simple).inter
      ((measurable_snd.prodMk measurable_fst) measurableSet_atomSet)
  have hae : ∀ᵐ p ∂μs, simple p.1 ∧ 1 ≤ p.1.toMeasure {p.2} := by
    apply (Measure.ae_compProd_iff hmeq).2
    filter_upwards [ginibre_simple] with ξ hξ
    exact (ae_atom ξ).mono fun _ hy => ⟨hξ, hy⟩
  filter_upwards [hae] with p hp
  rcases p with ⟨ξ, y⟩
  obtain ⟨hξ, hy⟩ := hp
  have hzero : GinInst.kin.move (ξ, y) 0 = ξ := by
    change GinInst.addDirac (eraseAt ξ y) (y + 0) = ξ
    rw [add_zero]
    exact Conf.ext (eraseAt_add ξ y hy).symm
  have ht := gradient_comp_real (hasGradientAt_count_move d ξ y)
    (d.smoothθ.differentiable (by simp) _)
  have hs := gradient_mul ht (hasGradientAt_tagSum_move d hu ξ y hy)
  change gradient (fun h => liftValue d u (GinInst.kin.move (ξ, y) h)) 0 = _
  rw [liftField, tagField_at_atom d u hξ y hy, derivativeField_at_atom d _ _ hξ y hy]
  simp only [Function.comp_def, hzero] at hs
  refine hs.gradient.trans ?_
  simp only [countField, smul_smul, smul_add, mul_comm (tagSum d u ξ)]
  abel

/-- Squared norm as an extended nonnegative real, for use under counting integrals. -/
def sq {E : Type*} [NormedAddCommGroup E] (x : E) : ℝ≥0∞ := ‖x‖ₑ ^ (2 : ℕ)

@[simp] theorem sq_zero {E : Type*} [NormedAddCommGroup E] : sq (0 : E) = 0 := by simp [sq]

theorem sq_eq_ofReal {E : Type*} [NormedAddCommGroup E] (x : E) :
    sq x = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [sq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem sq_mul (x y : ℝ) : sq (x * y) = sq x * sq y := by
  simp [sq, mul_pow]

private theorem sq_smul (x : ℝ) (y : ℂ) : sq (x • y) = sq x * sq y := by
  rw [sq_eq_ofReal, sq_eq_ofReal x, sq_eq_ofReal y, norm_smul, mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _)]

theorem measurable_sq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] :
    Measurable (sq : E → ℝ≥0∞) := continuous_enorm.measurable.pow_const _

private theorem countWeight_ge (d : LiftCutoff ε) (ξ : Conf) :
    (ξ.toMeasure (tsupport d.φ)).toReal ≤ countWeight d ξ := by
  let S := tsupport d.φ
  have hS : MeasurableSet S := (isClosed_tsupport _).measurableSet
  change ξ.toMeasure.real S ≤ ∫ z, d.χTest z ∂ξ.toMeasure
  rw [← integral_indicator_one hS]
  have hi : Integrable (S.indicator (1 : ℂ → ℝ)) ξ.toMeasure := by
    apply (integrable_indicator_iff hS).2
    obtain ⟨n, hn⟩ := ξ.count_nat S hS d.compactφ.isBounded
    exact integrableOn_const (by simp [hn])
  apply integral_mono hi (ξ.integrable d.χTest)
  intro x
  change S.indicator (1 : ℂ → ℝ) x ≤ d.χ x
  by_cases hx : x ∈ S
  · simp [indicator_of_mem hx, LiftCutoff.χ, d.plateauϑ x hx]
  · rw [indicator_of_notMem hx]
    exact sq_nonneg _

private theorem restrict_tsupport_eq_small_tuple (d : LiftCutoff ε) (ξ : Conf)
    (hc : countWeight d ξ < 2) :
    ∃ n : ℕ, n ≤ 1 ∧ ∃ w : Fin n → ℂ,
      ξ.toMeasure.restrict (tsupport d.φ) = (ofTuple w).toMeasure := by
  let S := tsupport d.φ
  have hS : MeasurableSet S := (isClosed_tsupport _).measurableSet
  obtain ⟨n, hn⟩ := ξ.count_nat S hS d.compactφ.isBounded
  have hle : (n : ℝ) < 2 := by
    have h := (countWeight_ge d ξ).trans_lt hc
    simpa only [S, hn, ENNReal.toReal_natCast] using h
  let ζ : Conf := ⟨ξ.toMeasure.restrict S, fun s hs hb => by
    rw [Measure.restrict_apply hs]
    exact ξ.count_nat (s ∩ S) (hs.inter hS) (hb.subset inter_subset_left)⟩
  have hm : ζ.toMeasure univ = n := by simpa [ζ, Measure.restrict_apply MeasurableSet.univ] using hn
  obtain ⟨w, hw⟩ := Ginibre.ConfSpace.CompactCaps.exists_tuple_of_mass ζ n hm
  have hn' : n < 2 := by exact_mod_cast hle
  exact ⟨n, by omega, w, congrArg Conf.toMeasure hw.symm⟩

private theorem sq_integral_tag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (d : LiftCutoff ε) (ξ : Conf) (hc : countWeight d ξ < 2)
    (f : ℂ → E) (hz : ∀ x ∉ tsupport d.φ, f x = 0) :
    sq (∫ x, f x ∂ξ.toMeasure) = ∫⁻ x, sq (f x) ∂ξ.toMeasure := by
  have hs : MeasurableSet (tsupport d.φ) := (isClosed_tsupport _).measurableSet
  obtain ⟨n, hn, w, hw⟩ := restrict_tsupport_eq_small_tuple d ξ hc
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (Eventually.of_forall hz)]
  have he : (∫⁻ x in tsupport d.φ, sq (f x) ∂ξ.toMeasure) =
      ∫⁻ x, sq (f x) ∂ξ.toMeasure := by
    rw [← lintegral_indicator hs]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ tsupport d.φ
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hz x hx, sq_zero]
  rw [← he, hw, integral_ofTuple, ofTuple_toMeasure, Ginibre.Finite.conf, lintegral_finsetSum_measure]
  interval_cases n <;> simp [lintegral_dirac]

private theorem sq_tag_active (d : LiftCutoff ε) (ξ : Conf) :
    d.θ (countWeight d ξ) ≠ 0 → countWeight d ξ < 2 := by
  intro h
  by_contra! hc
  exact h (d.zeroθ _ (by linarith))

private theorem theta_deriv_zero (d : LiftCutoff ε) {c : ℝ} (hc : (3 / 2 : ℝ) < c) :
    deriv d.θ c = 0 := by
  have he : d.θ =ᶠ[𝓝 c] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hc] with x hx
    exact d.zeroθ _ (le_of_lt hx)
  rw [he.deriv_eq, deriv_const]

private theorem theta_deriv_bounded (d : LiftCutoff ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ c, ‖deriv d.θ c‖ ≤ M := by
  have hs : HasCompactSupport (deriv d.θ) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (6 / 5 : ℝ)) (b := (3 / 2 : ℝ)))
    intro c hc
    have he : c < 6 / 5 ∨ 3 / 2 < c := by
      by_contra! hh
      exact hc hh
    rcases he with hl | hr
    · have hh : d.θ =ᶠ[𝓝 c] (fun _ => (1 : ℝ)) := by
        filter_upwards [Iio_mem_nhds hl] with x hx
        exact d.plateauθ _ (le_of_lt hx)
      rw [hh.deriv_eq, deriv_const]
    · exact theta_deriv_zero d hr
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous (d.smoothθ.continuous_deriv (by simp))
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

private theorem chi_gradient_bound (d : LiftCutoff ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖gradient d.χ z‖ ^ 2 ≤ C * d.χ z := by
  have hs : HasCompactSupport (gradient d.ϑ) :=
    HasCompactSupport.intro d.compactϑ fun z hz => gradient_eq_zero_outside hz
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous (continuous_gradient d.smoothϑ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨4 * M^2, by positivity, fun z => ?_⟩
  have h := gradient_mul (gradient_translate d.smoothϑ z) (gradient_translate d.smoothϑ z)
  have he : gradient d.χ z = (2 * d.ϑ z) • gradient d.ϑ z := by
    have hat : HasGradientAt (fun t => d.χ (z + t))
        (d.ϑ z • gradient d.ϑ z + d.ϑ z • gradient d.ϑ z) 0 := by
      simpa only [LiftCutoff.χ, pow_two, add_zero] using h
    rw [← (gradient_translate d.smoothχ z).gradient, hat.gradient, ← add_smul, two_mul]
  rw [he, norm_smul, LiftCutoff.χ, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (d.nonnegϑ z))]
  calc
    _ = (4 * ‖gradient d.ϑ z‖ ^ 2) * (d.ϑ z)^2 := by ring
    _ ≤ _ := by gcongr; exact hM z

/-- Exact Campbell identity with a full configuration in the integrand. -/
theorem lintegral_tag_reinsert {F : Conf × ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ξ, ∫⁻ x, F (ξ, x) ∂ξ.toMeasure ∂μ) =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ x, ∫⁻ η, F (GinInst.addDirac (shift x η) x, x)
        ∂palmLaw ∂(volume : Measure ℂ) := by
  let G (p : ℂ × Conf) := F (GinInst.addDirac (shift p.1 p.2) p.1, p.1)
  have hG : Measurable G := hF.comp ((measurable_addDirac.comp
    (measurable_shiftPair.prodMk measurable_fst)).prodMk measurable_fst)
  rw [← lintegral_palm_atoms hG]
  apply lintegral_congr
  intro ξ
  apply lintegral_congr_ae
  filter_upwards [ae_atom ξ] with x hx
  change F (ξ, x) = F (GinInst.addDirac (shift x (centredRemainder ξ x)) x, x)
  rw [reinsert_centredRemainder ξ x hx]

theorem centredRemainder_reinsert (x : ℂ) (η : Conf) :
    centredRemainder (GinInst.addDirac (shift x η) x) x = η := by
  unfold centredRemainder
  rw [erase_addDirac_self, shift_shift, add_neg_cancel, shift_zero]

private theorem sq_le_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : sq t ≤ 1 := by
  rw [sq_eq_ofReal, Real.norm_eq_abs, abs_of_nonneg h0]
  exact ENNReal.ofReal_le_one.2 (by nlinarith)

theorem sq_ne_top {E : Type*} [NormedAddCommGroup E] (x : E) : sq x ≠ ⊤ :=
  (ENNReal.pow_lt_top enorm_lt_top).ne

private theorem sq_tag_scaled (d : LiftCutoff ε) (ξ : Conf) (a : ℝ)
    (f : ℂ → ℂ) (ha : a ≠ 0 → countWeight d ξ < 2)
    (hz : ∀ x ∉ tsupport d.φ, f x = 0) :
    sq (a • ∫ x, f x ∂ξ.toMeasure) = ∫⁻ x, sq a * sq (f x) ∂ξ.toMeasure := by
  rw [sq_smul, lintegral_const_mul' _ _ (sq_ne_top _)]
  by_cases h : a = 0
  · simp [h]
  · rw [sq_integral_tag d ξ (ha h) f hz]

private theorem sq_tagSum (d : LiftCutoff ε) (ξ : Conf) (u : Conf → ℝ)
    (hc : countWeight d ξ < 2) :
    sq (tagSum d u ξ) = ∫⁻ x, sq (d.φ x) * sq (u (centredRemainder ξ x)) ∂ξ.toMeasure := by
  unfold tagSum
  rw [sq_integral_tag d ξ hc _ (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])]
  simp_rw [sq_mul]

def tagMass (d : LiftCutoff ε) : ℝ≥0∞ :=
  ENNReal.ofReal Real.pi⁻¹ * ∫⁻ x, sq (d.φ x) ∂(volume : Measure ℂ)

def tagGradMass (d : LiftCutoff ε) : ℝ≥0∞ :=
  ENNReal.ofReal Real.pi⁻¹ * ∫⁻ x, sq (gradient d.φ x) ∂(volume : Measure ℂ)

theorem lintegral_sq_particleMeasure {P : Measure Conf} [SFinite P] {f : Conf × ℂ → ℂ}
    (hf : Measurable f) :
    (∫⁻ p, sq (f p) ∂UnmarkedCore.particleMeasure P) =
      ∫⁻ ξ, ∫⁻ x, sq (f (ξ, x)) ∂ξ.toMeasure ∂P :=
  Measure.lintegral_compProd (f := fun p => sq (f p)) (measurable_sq.comp hf)

private theorem lintegral_factor_tag {F : ℂ → ℝ≥0∞} (hF : Measurable F)
    {U : Conf → ℝ≥0∞} (hU : Measurable U) :
    (∫⁻ ξ, ∫⁻ x, F x * U (centredRemainder ξ x) ∂ξ.toMeasure ∂μ) =
      (ENNReal.ofReal Real.pi⁻¹ * ∫⁻ x, F x ∂(volume : Measure ℂ)) * ∫⁻ η, U η ∂palmLaw := by
  have h : Measurable (fun p : ℂ × Conf => F p.1 * U p.2) :=
    (hF.comp measurable_fst).mul (hU.comp measurable_snd)
  calc
    _ = ENNReal.ofReal Real.pi⁻¹ * ∫⁻ x, ∫⁻ η, F x * U η ∂palmLaw ∂(volume : Measure ℂ) :=
      lintegral_palm_atoms h
    _ = _ := by
      simp_rw [lintegral_const_mul _ hU]
      rw [lintegral_mul_const _ hF, mul_assoc]

theorem liftValue_sq_bound (d : LiftCutoff ε) {u : Conf → ℝ} (hu : Measurable u) :
    (∫⁻ ξ, sq (liftValue d u ξ) ∂μ) ≤ tagMass d * ∫⁻ η, sq (u η) ∂palmLaw := by
  rw [tagMass, ← lintegral_factor_tag (F := fun x => sq (d.φ x)) (U := fun η => sq (u η))
    (measurable_sq.comp d.smoothφ.continuous.measurable)
    (measurable_sq.comp hu)]
  apply lintegral_mono
  intro ξ
  by_cases h : d.θ (countWeight d ξ) = 0
  · simp [liftValue, h]
  change sq (d.θ (countWeight d ξ) * tagSum d u ξ) ≤ _
  rw [sq_mul, sq_tagSum d ξ u (sq_tag_active d ξ h)]
  exact mul_le_of_le_one_left' (sq_le_one (d.nonnegθ _) (d.le_oneθ _))

theorem tagField_sq_bound (d : LiftCutoff ε) {u : Conf → ℝ} (hu : Measurable u) :
    (∫⁻ p, sq (tagField d u p) ∂μs) ≤ tagGradMass d * ∫⁻ η, sq (u η) ∂palmLaw := by
  have hm := measurable_tagField d hu
  rw [tagGradMass, ← lintegral_factor_tag (F := fun x => sq (gradient d.φ x))
    (U := fun η => sq (u η))
    (measurable_sq.comp (continuous_gradient d.smoothφ).measurable) (measurable_sq.comp hu),
    lintegral_sq_particleMeasure hm]
  apply lintegral_mono_ae
  filter_upwards [ginibre_simple] with ξ hξ
  apply lintegral_mono_ae
  filter_upwards [ae_atom ξ] with x hx
  rw [tagField_at_atom d u hξ x hx, sq_smul, sq_smul]
  rw [mul_comm (sq (gradient d.φ x))]
  exact mul_le_of_le_one_left' (sq_le_one (d.nonnegθ _) (d.le_oneθ _))

def relativeDensity (G : Conf → ℂ) (H : Conf × ℂ → ℂ) (η : Conf) : ℝ≥0∞ :=
  sq (G η) + ∫⁻ z, sq (H (η, z)) ∂η.toMeasure

theorem measurable_relativeDensity {G : Conf → ℂ} {H : Conf × ℂ → ℂ}
    (hG : Measurable G) (hH : Measurable H) : Measurable (relativeDensity G H) :=
  (measurable_sq.comp hG).add ((measurable_sq.comp hH).lintegral_kernel_prod_right' (κ := confKernel))

private theorem lintegral_derivative_branch (ξ : Conf) (x : ℂ) (hξ : simple ξ)
    (hx : 1 ≤ ξ.toMeasure {x}) {G : Conf → ℂ} {H : Conf × ℂ → ℂ} (hH : Measurable H) :
    (∫⁻ y, sq (if x = y then -G (centredRemainder ξ x)
      else H (centredRemainder ξ x, y - x)) ∂ξ.toMeasure) =
        relativeDensity G H (centredRemainder ξ x) := by
  conv_lhs => rw [eraseAt_add ξ x hx]
  rw [lintegral_add_measure, lintegral_dirac]
  simp only [ite_true, sq, enorm_neg]
  rw [add_comm]
  congr 1
  change _ = ∫⁻ z, sq (H (centredRemainder ξ x, z)) ∂(shift (-x) (eraseAt ξ x)).toMeasure
  have h : Measurable (fun z => sq (H (centredRemainder ξ x, z))) :=
    measurable_sq.comp (hH.comp (measurable_const.prodMk measurable_id))
  rw [shift_toMeasure, lintegral_map h (measurable_add_const (-x))]
  apply lintegral_congr_ae
  filter_upwards [ae_ne_eraseAt hξ x hx] with y hy
  simp [Ne.symm hy, sub_eq_add_neg, sq]

/-- The exact squared norm of the derivative-only field, before removing the count cutoff. -/
theorem derivativeField_sq_eq (d : LiftCutoff ε) {G : Conf → ℂ} {H : Conf × ℂ → ℂ}
    (hG : Measurable G) (hH : Measurable H) :
    (∫⁻ p, sq (derivativeField d G H p) ∂μs) =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ x, ∫⁻ η,
        (sq (d.φ x) * sq (d.θ (countWeight d (GinInst.addDirac (shift x η) x)))) *
          relativeDensity G H η ∂palmLaw ∂(volume : Measure ℂ) := by
  classical
  let f (ξ : Conf) (x y : ℂ) := if x = y then -G (centredRemainder ξ x)
    else H (centredRemainder ξ x, y - x)
  let q (ξ : Conf) (x : ℂ) := sq (d.φ x) * sq (d.θ (countWeight d ξ))
  have hq : Measurable (fun p : Conf × ℂ => q p.1 p.2) :=
    (measurable_sq.comp (d.smoothφ.continuous.measurable.comp measurable_snd)).mul
      (measurable_sq.comp (d.smoothθ.continuous.measurable.comp
        ((measurable_countWeight d).comp measurable_fst)))
  have hm := measurable_derivativeField d hG hH
  rw [lintegral_sq_particleMeasure hm]
  calc
    _ = ∫⁻ ξ, ∫⁻ x, q ξ x * relativeDensity G H (centredRemainder ξ x)
        ∂ξ.toMeasure ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ginibre_simple] with ξ hξ
      change (∫⁻ y, sq (derivativeField d G H (ξ, y)) ∂ξ.toMeasure) = _
      have hpoint (y : ℂ) : sq (derivativeField d G H (ξ, y)) =
          ∫⁻ x, q ξ x * sq (f ξ x y) ∂ξ.toMeasure := by
        unfold derivativeField
        rw [sq_tag_scaled d ξ _ _ (sq_tag_active d ξ) (fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport hx])]
        simp_rw [sq_smul]
        apply lintegral_congr
        intro x
        change _ = (_ * _) * _
        ac_rfl
      simp_rw [hpoint]
      have hF : Measurable (fun p : ℂ × ℂ => q ξ p.2 * sq (f ξ p.2 p.1)) := by
        have hr : Measurable (fun p : ℂ × ℂ => centredRemainder ξ p.2) :=
          measurable_centredRemainder.comp (measurable_const.prodMk measurable_snd)
        exact (hq.comp (measurable_const.prodMk measurable_snd)).mul
          (measurable_sq.comp ((hG.comp hr).neg.ite
            (measurableSet_eq_fun measurable_snd measurable_fst)
            (hH.comp (hr.prodMk (measurable_fst.sub measurable_snd)))))
      rw [lintegral_lintegral_swap hF.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [ae_atom ξ] with x hx
      rw [lintegral_const_mul' _ _ ((ENNReal.mul_lt_top (sq_ne_top _).lt_top (sq_ne_top _).lt_top).ne)]
      exact congrArg (q ξ x * ·) (lintegral_derivative_branch ξ x hξ hx hH)
    _ = _ := by
      rw [lintegral_tag_reinsert (F := fun p => q p.1 p.2 * relativeDensity G H (centredRemainder p.1 p.2))
        (hq.mul ((measurable_relativeDensity hG hH).comp
        measurable_centredRemainder))]
      simp only [centredRemainder_reinsert, q]

theorem derivativeField_sq_bound (d : LiftCutoff ε) {G : Conf → ℂ} {H : Conf × ℂ → ℂ}
    (hG : Measurable G) (hH : Measurable H) :
    (∫⁻ p, sq (derivativeField d G H p) ∂μs) ≤ tagMass d *
      ((∫⁻ η, sq (G η) ∂palmLaw) + ∫⁻ p, sq (H p) ∂GinInst.νs) := by
  have hhp : (∫⁻ p, sq (H p) ∂GinInst.νs) =
      ∫⁻ ξ, ∫⁻ x, sq (H (ξ, x)) ∂ξ.toMeasure ∂palmLaw := lintegral_sq_particleMeasure hH
  rw [derivativeField_sq_eq d hG hH, tagMass, hhp,
    ← lintegral_add_left (f := fun η => sq (G η)) (measurable_sq.comp hG)]
  have hr := measurable_relativeDensity hG hH
  rw [mul_assoc, ← lintegral_mul_const _ (f := fun x => sq (d.φ x)) (measurable_sq.comp d.smoothφ.continuous.measurable)]
  gcongr with x
  change _ ≤ sq (d.φ x) * ∫⁻ η, relativeDensity G H η ∂palmLaw
  rw [← lintegral_const_mul _ hr]
  apply lintegral_mono
  intro η
  exact mul_le_mul_left (mul_le_of_le_one_right' (sq_le_one (d.nonnegθ _) (d.le_oneθ _))) _

private theorem integral_sq_gradient_chi (d : LiftCutoff ε) (ξ : Conf) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ z, ‖gradient d.χ z‖ ^ 2 ≤ C * d.χ z) :
    (∫⁻ y, sq (gradient d.χ y) ∂ξ.toMeasure) ≤ ENNReal.ofReal (C * countWeight d ξ) := by
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (C * d.χ y) ∂ξ.toMeasure :=
      lintegral_mono fun y => (sq_eq_ofReal (gradient d.χ y)).le.trans (ENNReal.ofReal_le_ofReal (hb y))
    _ = _ := by
      have hi : Integrable (fun y => C * d.χ y) ξ.toMeasure := (ξ.integrable d.χTest).const_mul C
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun y => mul_nonneg hC (sq_nonneg _))]
      rw [integral_const_mul]
      rfl

theorem countField_sq_bound (d : LiftCutoff ε) {u : Conf → ℝ} (hu : Measurable u)
    {C M : ℝ} (hC : 0 ≤ C) (_hM : 0 ≤ M)
    (hc : ∀ z, ‖gradient d.χ z‖ ^ 2 ≤ C * d.χ z)
    (hm : ∀ t, ‖deriv d.θ t‖ ≤ M) :
    (∫⁻ p, sq (countField d u p) ∂μs) ≤
      ENNReal.ofReal ((3 / 2 : ℝ) * C * M^2) * tagMass d * ∫⁻ η, sq (u η) ∂palmLaw := by
  let D := ENNReal.ofReal ((3 / 2 : ℝ) * C * M^2)
  have hF : Measurable (fun p : Conf × ℂ => sq (d.φ p.2) * sq (u (centredRemainder p.1 p.2))) :=
    (measurable_sq.comp (d.smoothφ.continuous.measurable.comp measurable_snd)).mul
      (measurable_sq.comp (hu.comp measurable_centredRemainder))
  have hmF : Measurable (fun ξ => ∫⁻ x, sq (d.φ x) * sq (u (centredRemainder ξ x)) ∂ξ.toMeasure) :=
    hF.lintegral_kernel_prod_right' (κ := confKernel)
  change _ ≤ D * tagMass d * _
  rw [mul_assoc, tagMass, ← lintegral_factor_tag (F := fun x => sq (d.φ x)) (U := fun η => sq (u η))
    (measurable_sq.comp d.smoothφ.continuous.measurable)
    (measurable_sq.comp hu), ← lintegral_const_mul _ hmF,
    lintegral_sq_particleMeasure (measurable_countField d hu)]
  apply lintegral_mono
  intro ξ
  change (∫⁻ y, sq (countField d u (ξ, y)) ∂ξ.toMeasure) ≤ _
  by_cases hb : (3 / 2 : ℝ) < countWeight d ξ
  · simp [countField, theta_deriv_zero d hb]
  have hct : countWeight d ξ ≤ 3 / 2 := le_of_not_gt hb
  have hs : sq (deriv d.θ (countWeight d ξ)) ≤ ENNReal.ofReal (M^2) := by
    rw [sq_eq_ofReal]
    exact ENNReal.ofReal_le_ofReal (by gcongr; exact hm _)
  simp_rw [countField, sq_smul, sq_mul]
  rw [lintegral_const_mul' _ _ ((ENNReal.mul_lt_top (sq_ne_top _).lt_top (sq_ne_top _).lt_top).ne),
    sq_tagSum d ξ u (by linarith)]
  calc
    _ ≤ (ENNReal.ofReal (M^2) * _) * ENNReal.ofReal (C * (3 / 2)) := by
      gcongr
      exact (integral_sq_gradient_chi d ξ hC hc).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hct hC))
    _ = _ := by
      unfold D
      rw [mul_right_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
      have h : M^2 * (C * (3/2)) = (3/2 : ℝ) * C * M^2 := by ring
      rw [h]

private theorem sq_add_three_le (a b c : ℂ) : sq (a + b + c) ≤ 3 * (sq a + sq b + sq c) := by
  simp only [sq_eq_ofReal]
  have h1 := norm_add_le (a + b) c
  have h2 := norm_add_le a b
  have hbound : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    linarith
  have hab : 0 ≤ (‖a‖ - ‖b‖)^2 := sq_nonneg _
  have hac : 0 ≤ (‖a‖ - ‖c‖)^2 := sq_nonneg _
  have hbc : 0 ≤ (‖b‖ - ‖c‖)^2 := sq_nonneg _
  have h : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) :=
    hbound.trans (by nlinarith [hab, hac, hbc])
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (3 : ℝ)),
    ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at he
  simpa using he

theorem liftField_sq_bound (d : LiftCutoff ε) {u : Conf → ℝ} {G : Conf → ℂ} {H : Conf × ℂ → ℂ}
    (hu : Measurable u) (hG : Measurable G) (hH : Measurable H)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hc : ∀ z, ‖gradient d.χ z‖ ^ 2 ≤ C * d.χ z)
    (hm : ∀ t, ‖deriv d.θ t‖ ≤ M) :
    (∫⁻ p, sq (liftField d u G H p) ∂μs) ≤
      3 * ((tagGradMass d + ENNReal.ofReal ((3 / 2 : ℝ) * C * M^2) * tagMass d) *
        (∫⁻ η, sq (u η) ∂palmLaw) + tagMass d *
        ((∫⁻ η, sq (G η) ∂palmLaw) + ∫⁻ p, sq (H p) ∂GinInst.νs)) := by
  calc
    _ ≤ ∫⁻ p, 3 * ((sq (tagField d u p) + sq (derivativeField d G H p)) +
      sq (countField d u p)) ∂μs := lintegral_mono fun p => sq_add_three_le _ _ _
    _ = 3 * (((∫⁻ p, sq (tagField d u p) ∂μs) + (∫⁻ p, sq (derivativeField d G H p) ∂μs)) +
        ∫⁻ p, sq (countField d u p) ∂μs) := by
      rw [lintegral_const_mul' _ _ (by simp),
        lintegral_add_right _ (g := fun p => sq (countField d u p))
          (measurable_sq.comp (measurable_countField d hu)),
        lintegral_add_left (f := fun p => sq (tagField d u p))
          (measurable_sq.comp (measurable_tagField d hu))]
    _ ≤ _ := by
      rw [add_mul, add_right_comm]
      exact mul_le_mul_right (add_le_add (add_le_add (tagField_sq_bound d hu)
        (countField_sq_bound d hu hC hM hc hm)) (derivativeField_sq_bound d hG hH)) _

theorem eLpNorm_sq_integral {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {P : Measure X} {f : X → E} (hf : AEStronglyMeasurable f P) :
    eLpNorm f 2 P ^ (2 : ℕ) = ∫⁻ x, sq (f x) ∂P := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hf
  simpa only [sq, NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] using h

theorem norm_Lp_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {P : Measure X} (f : Lp E 2 P) :
    ‖f‖ ^ 2 = (∫⁻ x, sq (f x) ∂P).toReal := by
  rw [← eLpNorm_sq_integral (Lp.aestronglyMeasurable f), ENNReal.toReal_pow, Lp.norm_def]

private theorem integral_sq_lt_top {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {P : Measure X} {f : X → E} (hf : MemLp f 2 P) :
    (∫⁻ x, sq (f x) ∂P) < ⊤ := by
  rw [← eLpNorm_sq_integral hf.aestronglyMeasurable]
  exact ENNReal.pow_lt_top hf.eLpNorm_lt_top

private theorem memLp_of_integral_sq_lt_top {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {P : Measure X} {f : X → E} (hf : AEStronglyMeasurable f P)
    (h : (∫⁻ x, sq (f x) ∂P) < ⊤) : MemLp f 2 P := by
  rw [← eLpNorm_sq_integral hf] at h
  have ht : eLpNorm f 2 P ≠ ⊤ := by
    intro he
    simp [he] at h
  exact ht.lt_top

private theorem tagMass_lt_top (d : LiftCutoff ε) : tagMass d < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integral_sq_lt_top
    (d.smoothφ.continuous.memLp_of_hasCompactSupport d.compactφ))

private theorem tagGradMass_lt_top (d : LiftCutoff ε) : tagGradMass d < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integral_sq_lt_top
    ((continuous_gradient d.smoothφ).memLp_of_hasCompactSupport
      (HasCompactSupport.intro d.compactφ fun _ hx => gradient_eq_zero_outside hx)))

theorem liftValue_memLp (d : LiftCutoff ε) {u : Conf → ℝ} (hu : Measurable u)
    (hLp : MemLp u 2 palmLaw) : MemLp (liftValue d u) 2 μ :=
  memLp_of_integral_sq_lt_top (measurable_liftValue d hu).aestronglyMeasurable
    ((liftValue_sq_bound d hu).trans_lt (ENNReal.mul_lt_top (tagMass_lt_top d)
      (integral_sq_lt_top hLp)))

theorem liftField_memLp (d : LiftCutoff ε) {u : Conf → ℝ} {G : Conf → ℂ} {H : Conf × ℂ → ℂ}
    (hu : Measurable u) (hG : Measurable G) (hH : Measurable H)
    (huL : MemLp u 2 palmLaw) (hGL : MemLp G 2 palmLaw) (hHL : MemLp H 2 GinInst.νs) :
    MemLp (liftField d u G H) 2 μs := by
  obtain ⟨C, hC, hc⟩ := chi_gradient_bound d
  obtain ⟨M, hM, hm⟩ := theta_deriv_bounded d
  refine memLp_of_integral_sq_lt_top (measurable_liftField d hu hG hH).aestronglyMeasurable
    ((liftField_sq_bound d hu hG hH hC hM hc hm).trans_lt ?_)
  exact ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨tagGradMass_lt_top d,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tagMass_lt_top d)⟩) (integral_sq_lt_top huL),
      ENNReal.mul_lt_top (tagMass_lt_top d)
        (ENNReal.add_lt_top.2 ⟨integral_sq_lt_top hGL, integral_sq_lt_top hHL⟩)⟩)

private def blend {X E : Type*} [Add E] [SMul ℝ E] (a b : ℝ) (f g : X → E) : X → E :=
  fun x => a • f x + b • g x

private theorem integral_blend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℂ} (a b : ℝ) {f g : ℂ → E} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, blend a b f g x ∂μ) = a • (∫ x, f x ∂μ) + b • (∫ x, g x ∂μ) := by
  change (∫ x, (a • f) x + (b • g) x ∂μ) = _
  rw [integral_add (hf.smul a) (hg.smul b)]
  change (∫ x, a • f x ∂μ) + (∫ x, b • g x ∂μ) = _
  rw [integral_smul, integral_smul]

private theorem tagSum_blend (d : LiftCutoff ε) (a b : ℝ) (u v : Conf → ℝ) (ξ : Conf) :
    tagSum d (blend a b u v) ξ = a * tagSum d u ξ + b * tagSum d v ξ := by
  unfold tagSum
  simp only [← smul_eq_mul a, ← smul_eq_mul b]
  rw [← integral_blend a b
    (integrable_conf_of_bounded_support ξ _ ε fun x hx => by simp [phi_zero_outside d hx])
    (integrable_conf_of_bounded_support ξ _ ε fun x hx => by simp [phi_zero_outside d hx])]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [blend, smul_eq_mul]; ring

private theorem liftValue_blend (d : LiftCutoff ε) (a b : ℝ) (u v : Conf → ℝ) :
    liftValue d (blend a b u v) = blend a b (liftValue d u) (liftValue d v) := by
  funext ξ
  simp only [liftValue, tagSum_blend, blend, smul_eq_mul]
  ring

private theorem tagField_blend (d : LiftCutoff ε) (a b : ℝ) (u v : Conf → ℝ) (p : Conf × ℂ) :
    tagField d (blend a b u v) p = a • tagField d u p + b • tagField d v p := by
  classical
  let f (w : Conf → ℝ) (x : ℂ) :=
    if x = p.2 then w (centredRemainder p.1 x) • gradient d.φ x else 0
  have hi (w : Conf → ℝ) : Integrable (f w) p.1.toMeasure :=
    integrable_conf_of_bounded_support p.1 _ ε fun x hx => by
      have hz := gradient_eq_zero_outside (f := d.φ) (fun hh => hx (d.supportφ hh))
      simp [f, hz]
  have he : f (blend a b u v) = blend a b (f u) (f v) := by
    funext x
    by_cases hx : x = p.2
    · simp [f, hx, blend]; ring
    · simp [f, hx, blend]
  change _ • (∫ x, f (blend a b u v) x ∂p.1.toMeasure) =
    a • (_ • (∫ x, f u x ∂p.1.toMeasure)) + b • (_ • (∫ x, f v x ∂p.1.toMeasure))
  rw [he, integral_blend a b (hi u) (hi v), smul_add]
  congr 1 <;> exact smul_comm _ _ _

private theorem derivativeField_blend (d : LiftCutoff ε) (a b : ℝ) (G J : Conf → ℂ)
    (H K : Conf × ℂ → ℂ) (p : Conf × ℂ) :
    derivativeField d (blend a b G J) (blend a b H K) p =
      a • derivativeField d G H p + b • derivativeField d J K p := by
  classical
  let f (U : Conf → ℂ) (V : Conf × ℂ → ℂ) (x : ℂ) :=
    d.φ x • (if x = p.2 then -U (centredRemainder p.1 x)
      else V (centredRemainder p.1 x, p.2 - x))
  have hi (U : Conf → ℂ) (V : Conf × ℂ → ℂ) : Integrable (f U V) p.1.toMeasure :=
    integrable_conf_of_bounded_support p.1 _ ε fun x hx => by simp [f, phi_zero_outside d hx]
  have he : f (blend a b G J) (blend a b H K) = blend a b (f G H) (f J K) := by
    funext x
    by_cases hx : x = p.2
    all_goals simp [f, hx, blend]; ring
  change _ • (∫ x, f (blend a b G J) (blend a b H K) x ∂p.1.toMeasure) =
    a • (_ • (∫ x, f G H x ∂p.1.toMeasure)) + b • (_ • (∫ x, f J K x ∂p.1.toMeasure))
  rw [he, integral_blend a b (hi G H) (hi J K), smul_add]
  congr 1 <;> exact smul_comm _ _ _

private theorem liftField_blend (d : LiftCutoff ε) (a b : ℝ) (u v : Conf → ℝ) (G J : Conf → ℂ)
    (H K : Conf × ℂ → ℂ) :
    liftField d (blend a b u v) (blend a b G J) (blend a b H K) =
      blend a b (liftField d u G H) (liftField d v J K) := by
  funext p
  simp only [liftField, blend, tagField_blend, derivativeField_blend]
  have h : countField d (blend a b u v) p =
      a • countField d u p + b • countField d v p := by
    simp only [countField, tagSum_blend, smul_smul, ← add_smul]
    congr 1
    ring
  rw [h, smul_add, smul_add, smul_add, smul_add]
  abel

private theorem sq_ae_zero_of_integral {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure X} {f : X → E} (hf : Measurable f)
    (h : (∫⁻ x, sq (f x) ∂P) = 0) : f =ᵐ[P] 0 := by
  filter_upwards [(lintegral_eq_zero_iff (f := fun x => sq (f x)) (measurable_sq.comp hf)).1 h]
    with x hx
  simpa [sq] using hx

private theorem liftValue_congr (d : LiftCutoff ε) {u v : Conf → ℝ}
    (hu : Measurable u) (hv : Measurable v) (h : u =ᵐ[palmLaw] v) :
    liftValue d u =ᵐ[μ] liftValue d v := by
  have he : blend 1 (-1) u v =ᵐ[palmLaw] 0 := h.mono fun _ hx => by simp [blend, hx]
  have hz : (∫⁻ η, sq (blend 1 (-1) u v η) ∂palmLaw) = 0 :=
    lintegral_eq_zero_of_ae_eq_zero (he.mono fun x hx => by
      change sq (blend 1 (-1) u v x) = 0
      rw [show blend 1 (-1) u v x = 0 from hx, sq_zero])
  have hm : Measurable (blend 1 (-1) u v) := (hu.const_smul (1 : ℝ)).add (hv.const_smul (-1 : ℝ))
  have hb := liftValue_sq_bound d hm
  rw [hz, mul_zero, nonpos_iff_eq_zero] at hb
  have hh := sq_ae_zero_of_integral (measurable_liftValue d hm) hb
  rw [liftValue_blend] at hh
  exact hh.mono fun x hx => by
    have hx' : liftValue d u x - liftValue d v x = 0 := by
      simpa only [blend, one_smul, neg_smul, sub_eq_add_neg, Pi.zero_apply] using hx
    exact sub_eq_zero.mp hx'

private theorem blend_sq_zero {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure X} {f g : X → E} (h : f =ᵐ[P] g) :
    (∫⁻ η, sq (blend 1 (-1) f g η) ∂P) = 0 :=
  lintegral_eq_zero_of_ae_eq_zero (h.mono fun _ hx => by simp [blend, hx])

private theorem liftField_congr (d : LiftCutoff ε) {u v : Conf → ℝ} {G J : Conf → ℂ}
    {H K : Conf × ℂ → ℂ} (hu : Measurable u) (hv : Measurable v) (hG : Measurable G)
    (hJ : Measurable J) (hH : Measurable H) (hK : Measurable K)
    (huv : u =ᵐ[palmLaw] v) (hGJ : G =ᵐ[palmLaw] J) (hHK : H =ᵐ[GinInst.νs] K) :
    liftField d u G H =ᵐ[μs] liftField d v J K := by
  have hum : Measurable (blend 1 (-1) u v) := (hu.const_smul (1 : ℝ)).add (hv.const_smul (-1 : ℝ))
  have hGm : Measurable (blend 1 (-1) G J) := (hG.const_smul (1 : ℝ)).add (hJ.const_smul (-1 : ℝ))
  have hHm : Measurable (blend 1 (-1) H K) := (hH.const_smul (1 : ℝ)).add (hK.const_smul (-1 : ℝ))
  obtain ⟨C, hC, hc⟩ := chi_gradient_bound d
  obtain ⟨M, hM, hm⟩ := theta_deriv_bounded d
  have hb := liftField_sq_bound d hum hGm hHm hC hM hc hm
  rw [blend_sq_zero huv, blend_sq_zero hGJ, blend_sq_zero hHK, add_zero, mul_zero, mul_zero, add_zero, mul_zero, nonpos_iff_eq_zero] at hb
  have hh := sq_ae_zero_of_integral (measurable_liftField d hum hGm hHm) hb
  rw [liftField_blend] at hh
  exact hh.mono fun x hx => by
    have hh' : liftField d u G H x - liftField d v J K x = (0 : ℂ) := by
      simpa only [blend, one_smul, neg_smul, sub_eq_add_neg, Pi.zero_apply] using hx
    exact sub_eq_zero.mp hh'

private def tagLiftFun (d : LiftCutoff ε) (t : R3) : U2 :=
  let hu := (Lp.stronglyMeasurable t.1).measurable
  let hG := (Lp.stronglyMeasurable t.2.1).measurable
  let hH := (Lp.stronglyMeasurable t.2.2).measurable
  ((liftValue_memLp d hu (Lp.memLp t.1)).toLp _, (liftField_memLp d hu hG hH
    (Lp.memLp t.1) (Lp.memLp t.2.1) (Lp.memLp t.2.2)).toLp _)

private theorem tagLiftFun_value (d : LiftCutoff ε) (t : R3) :
    ((tagLiftFun d t).1 : Conf → ℝ) =ᵐ[μ] liftValue d t.1 :=
  MemLp.coeFn_toLp (liftValue_memLp d (Lp.stronglyMeasurable t.1).measurable (Lp.memLp t.1))

private theorem tagLiftFun_field (d : LiftCutoff ε) (t : R3) :
    ((tagLiftFun d t).2 : Conf × ℂ → ℂ) =ᵐ[μs] liftField d t.1 t.2.1 t.2.2 :=
  MemLp.coeFn_toLp (liftField_memLp d (Lp.stronglyMeasurable t.1).measurable
    (Lp.stronglyMeasurable t.2.1).measurable (Lp.stronglyMeasurable t.2.2).measurable
    (Lp.memLp t.1) (Lp.memLp t.2.1) (Lp.memLp t.2.2))

private theorem coeFn_blend {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure X} (a b : ℝ) (f g : Lp E 2 P) :
    ((a • f + b • g : Lp E 2 P) : X → E) =ᵐ[P] blend a b f g :=
  (Lp.coeFn_add _ _).trans ((Lp.coeFn_smul a f).add (Lp.coeFn_smul b g))

private theorem measurable_lp_blend {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E] {P : Measure X}
    (a b : ℝ) (f g : Lp E 2 P) : Measurable (blend a b f g) :=
  ((Lp.stronglyMeasurable f).measurable.const_smul a).add ((Lp.stronglyMeasurable g).measurable.const_smul b)

private theorem tagLiftFun_blend (d : LiftCutoff ε) (a b : ℝ) (s t : R3) :
    tagLiftFun d (a • s + b • t) = a • tagLiftFun d s + b • tagLiftFun d t := by
  let r := a • s + b • t
  have hv : (r.1 : Conf → ℝ) =ᵐ[palmLaw] blend a b s.1 t.1 := coeFn_blend a b s.1 t.1
  have hd : (r.2.1 : Conf → ℂ) =ᵐ[palmLaw] blend a b s.2.1 t.2.1 := coeFn_blend a b s.2.1 t.2.1
  have hg : (r.2.2 : Conf × ℂ → ℂ) =ᵐ[GinInst.νs] blend a b s.2.2 t.2.2 := coeFn_blend a b s.2.2 t.2.2
  apply Prod.ext <;> apply Lp.ext
  · refine (tagLiftFun_value d r).trans ((liftValue_congr d (Lp.stronglyMeasurable r.1).measurable
      (measurable_lp_blend a b s.1 t.1) hv).trans ?_)
    rw [liftValue_blend]
    exact (((coeFn_blend a b (tagLiftFun d s).1 (tagLiftFun d t).1).trans
      (((tagLiftFun_value d s).const_smul a).add ((tagLiftFun_value d t).const_smul b)))).symm
  · refine (tagLiftFun_field d r).trans ((liftField_congr d (Lp.stronglyMeasurable r.1).measurable
      (measurable_lp_blend a b s.1 t.1) (Lp.stronglyMeasurable r.2.1).measurable
      (measurable_lp_blend a b s.2.1 t.2.1)
      (Lp.stronglyMeasurable r.2.2).measurable (measurable_lp_blend a b s.2.2 t.2.2) hv hd hg).trans ?_)
    rw [liftField_blend]
    exact (((coeFn_blend a b (tagLiftFun d s).2 (tagLiftFun d t).2).trans
      (((tagLiftFun_field d s).const_smul a).add ((tagLiftFun_field d t).const_smul b)))).symm

private def tagLiftLinear (d : LiftCutoff ε) : R3 →ₗ[ℝ] U2 where
  toFun := tagLiftFun d
  map_add' s t := by simpa only [one_smul] using tagLiftFun_blend d 1 1 s t
  map_smul' a s := by simpa only [zero_smul, add_zero, RingHom.id_apply] using tagLiftFun_blend d a 0 s s

private theorem sq_integral_toReal {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {P : Measure X} {f : X → E} (hf : MemLp f 2 P) :
    ‖hf.toLp f‖ ^ 2 = (∫⁻ x, sq (f x) ∂P).toReal := by
  rw [norm_Lp_sq]
  congr 1
  exact lintegral_congr_ae ((MemLp.coeFn_toLp hf).mono fun _ hx => congrArg sq hx)

private theorem tagLiftLinear_bound (d : LiftCutoff ε) :
    ∃ K : ℝ, ∀ t : R3, ‖tagLiftLinear d t‖ ≤ K * ‖t‖ := by
  obtain ⟨C, hC, hc⟩ := chi_gradient_bound d
  obtain ⟨M, hM, hm⟩ := theta_deriv_bounded d
  let a := (tagMass d).toReal
  let b := (tagGradMass d).toReal
  let D := (3 / 2 : ℝ) * C * M^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  let K := a + 3 * (b + D * a + a * 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨Real.sqrt K, fun t => ?_⟩
  have hu := (Lp.stronglyMeasurable t.1).measurable
  have hG := (Lp.stronglyMeasurable t.2.1).measurable
  have hH := (Lp.stronglyMeasurable t.2.2).measurable
  have hval := liftValue_memLp d hu (Lp.memLp t.1)
  have hfield := liftField_memLp d hu hG hH (Lp.memLp t.1) (Lp.memLp t.2.1) (Lp.memLp t.2.2)
  have hv : ‖(tagLiftFun d t).1‖^2 ≤ a * ‖t.1‖^2 := by
    change ‖hval.toLp _‖^2 ≤ _
    rw [sq_integral_toReal, norm_Lp_sq t.1, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_lt_top (tagMass_lt_top d) (integral_sq_lt_top (Lp.memLp t.1))).ne
      (liftValue_sq_bound d hu)
  have hf : ‖(tagLiftFun d t).2‖^2 ≤
      3 * ((b + D * a) * ‖t.1‖^2 + a * (‖t.2.1‖^2 + ‖t.2.2‖^2)) := by
    change ‖hfield.toLp _‖^2 ≤ _
    rw [sq_integral_toReal, norm_Lp_sq t.1, norm_Lp_sq t.2.1, norm_Lp_sq t.2.2]
    have hu' := integral_sq_lt_top (Lp.memLp t.1)
    have hG' := integral_sq_lt_top (Lp.memLp t.2.1)
    have hH' := integral_sq_lt_top (Lp.memLp t.2.2)
    have hab := ENNReal.add_lt_top.2
      ⟨tagGradMass_lt_top d, ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := D)) (tagMass_lt_top d)⟩
    have h₁ := ENNReal.mul_lt_top hab hu'
    have h₂ := ENNReal.mul_lt_top (tagMass_lt_top d) (ENNReal.add_lt_top.2 ⟨hG', hH'⟩)
    have ht := ENNReal.mul_lt_top (by simp : (3 : ℝ≥0∞) < ⊤) (ENNReal.add_lt_top.2 ⟨h₁, h₂⟩)
    have h := ENNReal.toReal_mono ht.ne (liftField_sq_bound d hu hG hH hC hM hc hm)
    rw [ENNReal.toReal_mul, ENNReal.toReal_add h₁.ne h₂.ne,
      ENNReal.toReal_mul, ENNReal.toReal_add (tagGradMass_lt_top d).ne
        (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := D)) (tagMass_lt_top d)).ne,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add hG'.ne hH'.ne,
      ENNReal.toReal_ofReal hD] at h
    simpa only [a, b, ENNReal.toReal_ofNat] using h
  have h₁ : ‖t.1‖^2 ≤ ‖t‖^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le t) _
  have h₂ : ‖t.2.1‖^2 ≤ ‖t‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le t.2).trans (norm_snd_le t)) _
  have h₃ : ‖t.2.2‖^2 ≤ ‖t‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le t.2).trans (norm_snd_le t)) _
  have hv' : ‖(tagLiftFun d t).1‖^2 ≤ K * ‖t‖^2 :=
    (hv.trans (mul_le_mul_of_nonneg_left h₁ ha)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [mul_nonneg hD ha]) (sq_nonneg _))
  have hf' : ‖(tagLiftFun d t).2‖^2 ≤ K * ‖t‖^2 := by
    refine hf.trans ?_
    calc
      _ ≤ 3 * ((b + D * a) * ‖t‖^2 + a * (‖t‖^2 + ‖t‖^2)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left h₁ (by positivity))
          (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) ha)) (by norm_num)
      _ ≤ _ := by dsimp [K]; nlinarith [mul_nonneg ha (sq_nonneg ‖t‖)]
  change max ‖(tagLiftFun d t).1‖ ‖(tagLiftFun d t).2‖ ≤ Real.sqrt K * ‖t‖
  have hprod : (Real.sqrt K * ‖t‖)^2 = K * ‖t‖^2 := by rw [mul_pow, Real.sq_sqrt hK]
  exact max_le (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hprod ▸ hv'))
    (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hprod ▸ hf'))

/-- The bounded real-linear lift of the three relative (L^2) coordinates. -/
def tagLiftCLM (d : LiftCutoff ε) : R3 →L[ℝ] U2 :=
  (tagLiftLinear d).mkContinuous (Classical.choose (tagLiftLinear_bound d))
    (Classical.choose_spec (tagLiftLinear_bound d))

theorem tagLiftCLM_value (d : LiftCutoff ε) (t : R3) {u : Conf → ℝ}
    (hm : Measurable u) (hu : (t.1 : Conf → ℝ) =ᵐ[palmLaw] u) :
    ((tagLiftCLM d t).1 : Conf → ℝ) =ᵐ[μ] liftValue d u :=
  (tagLiftFun_value d t).trans (liftValue_congr d (Lp.stronglyMeasurable t.1).measurable hm hu)

theorem tagLiftCLM_field (d : LiftCutoff ε) (t : R3) {u : Conf → ℝ} {G : Conf → ℂ}
    {H : Conf × ℂ → ℂ} (hum : Measurable u) (hGm : Measurable G) (hHm : Measurable H)
    (hu : (t.1 : Conf → ℝ) =ᵐ[palmLaw] u) (hG : (t.2.1 : Conf → ℂ) =ᵐ[palmLaw] G)
    (hH : (t.2.2 : Conf × ℂ → ℂ) =ᵐ[GinInst.νs] H) :
    ((tagLiftCLM d t).2 : Conf × ℂ → ℂ) =ᵐ[μs] liftField d u G H :=
  (tagLiftFun_field d t).trans (liftField_congr d (Lp.stronglyMeasurable t.1).measurable hum
    (Lp.stronglyMeasurable t.2.1).measurable hGm (Lp.stronglyMeasurable t.2.2).measurable hHm hu hG hH)

open private measurable_gradient_family from Ginibre.Core.Guard

private theorem measurable_physical_D {u : Conf → ℝ} (hu : u ∈ Csector) :
    Measurable (GinInst.kin.D u) :=
  measurable_gradient_family (f := fun η h => u (shift h η))
    (fun h => hu.1.comp (measurable_shift h))
    ((Kinematics.hasGradientAt_D (guard_kin_Csector hu)))

theorem tagLift_core (d : LiftCutoff ε) {t : R3}
    (ht : t ∈ coreGraph palmLaw GinInst.νs kinD Csector) :
    tagLiftCLM d t ∈ UnmarkedCore.coreGraph μ := by
  have hp : t ∈ coreGraph palmLaw GinInst.νs GinInst.kin Csector := by
    rw [coreGraph, ← trialGraph_kinD_eq]
    exact ht
  obtain ⟨_, ⟨u, hu, rfl⟩, hv, hD, hgrad⟩ := hp
  have hDm := measurable_physical_D hu
  have hgm := UnmarkedCore.particleGrad_measurable hu
  have hL := liftValue_memLp d hu.1 ((Lp.memLp t.1).ae_eq hv)
  have hW := liftField_memLp d hu.1 hDm hgm
    ((Lp.memLp t.1).ae_eq hv) ((Lp.memLp t.2.1).ae_eq hD) ((Lp.memLp t.2.2).ae_eq hgrad)
  let F : UnmarkedCore.D0Subtype μ := ⟨liftValue d u, liftValue_mem_Csector d hu, hL,
    hW.ae_eq (particleGrad_liftValue d hu).symm⟩
  refine ⟨F, Prod.ext (Lp.ext ?_) (Lp.ext ?_)⟩
  · exact (MemLp.coeFn_toLp hL).trans (tagLiftCLM_value d t hu.1 hv).symm
  · exact (MemLp.coeFn_toLp (hW.ae_eq (particleGrad_liftValue d hu).symm)).trans
      ((particleGrad_liftValue d hu).trans (tagLiftCLM_field d t hu.1 hDm hgm hv hD hgrad).symm)

theorem tagLift_closure (d : LiftCutoff ε) {t : R3} (ht : t ∈ IBPCore.relativeSectorGraph) :
    tagLiftCLM d t ∈ (UnmarkedCore.coreGraph μ).topologicalClosure := by
  let A := (UnmarkedCore.coreGraph μ).topologicalClosure
  have hc : IsClosed ((tagLiftCLM d) ⁻¹' (A : Set U2)) :=
    isClosed_closure.preimage (tagLiftCLM d).continuous
  have hs : (↑(Submodule.span ℝ (coreGraph palmLaw GinInst.νs kinD Csector)) : Set R3) ⊆
      (tagLiftCLM d) ⁻¹' (A : Set U2) :=
    show Submodule.span ℝ (coreGraph palmLaw GinInst.νs kinD Csector) ≤
        A.comap (tagLiftCLM d).toLinearMap from
      Submodule.span_le.2 fun _ hy => subset_closure (tagLift_core d hy)
  exact closure_minimal hs hc ht

end

end Ginibre.Dyn.TagLift
