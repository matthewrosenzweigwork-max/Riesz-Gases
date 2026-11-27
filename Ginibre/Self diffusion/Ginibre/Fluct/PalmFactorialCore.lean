import Ginibre.Dyn.RelativeForm
import Ginibre.Dyn.ConfQuasiRegular
import Ginibre.Limit.ExpBound
import Ginibre.Static.DS0Node
import Ginibre.Limit.Invariance
import Ginibre.Limit.JointWeight
import Mathlib.MeasureTheory.Integral.Pi

/-! Graph-norm approximation for the pinned relative Palm form. -/

namespace Ginibre.Fluct.Palm

open Filter Function Set MeasureTheory
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology
open Ginibre.ConfSpace (Conf ofTuple)
open Ginibre.ConfSpace.Campbell (tuple Occ mult mult_cast)
open GinibrePalm (palmLaw embOneEquiv)
open Metric (ball isBounded_ball ball_subset_ball)
open Ginibre.Dyn
open RelativeForm (RelDom relativeForm commonDer occDer)
open Ginibre.Core (Csector kinD guard_kin_Csector kinD_trial_ae_eq tanhClip_clip_mem_Csector)
open Ginibre.Static (coreGraph IsL2 isL2_clip tanhClip tendsto_clip)

noncomputable section

/-! ## Continuous representatives and the relative graph norm -/

local notation "value" => relativeForm.incl

/-- The graph-norm density target of the FL2-T1 contract. -/
def ContinuousFormCore : Prop :=
  Dense {j : RelDom | ∃ f : Conf → ℝ, Continuous f ∧ value j =ᵐ[palmLaw] f}

/-- A raw graph vector has a continuous sector representative for the vague topology. -/
theorem continuous_coreEmbed (x : RelClosable.rawRelativeSectorGraph) :
    ∃ f : Conf → ℝ, f ∈ Csector ∧ Continuous f ∧ value (RelativeForm.coreEmbed x) =ᵐ[palmLaw] f := by
  have hx : x.val ∈ coreGraph palmLaw GinInst.νs kinD Csector := x.property
  obtain ⟨_, ⟨f, hf, rfl⟩, hval, _, _⟩ := hx
  refine ⟨f, hf, ConfQuasiRegular.continuous_of_mem_Csector hf, ?_⟩
  have heq : value (RelativeForm.coreEmbed x) = x.val.1 :=
    congrArg Prod.fst (RelativeForm.triple_coreEmbed x)
  rw [heq]
  exact hval

theorem continuousFormCore : ContinuousFormCore := by
  apply RelativeForm.denseRange_coreEmbed.mono
  rintro _ ⟨x, rfl⟩
  obtain ⟨f, _, hf, hval⟩ := continuous_coreEmbed x
  exact ⟨f, hf, hval⟩

/-- Both derivative coordinates contribute to the norm used in the density statements. -/
theorem graph_norm_sq (u : RelDom) :
    ‖u‖ ^ 2 = ‖value u‖ ^ 2 + (‖commonDer u‖ ^ 2 + ‖occDer u‖ ^ 2) / 2 := by
  rw [← real_inner_self_eq_norm_sq, RelativeForm.graph_inner]
  change _ = ‖RelativeForm.incl u‖ ^ 2 + (‖commonDer u‖ ^ 2 + ‖occDer u‖ ^ 2) / 2
  simp only [RelativeForm.energy, LinearMap.mk₂_apply, real_inner_self_eq_norm_sq]
  ring

/-! ## Palm count and factorial estimates -/

open GinibreLimit.Moments (facCount facCount_eq measurable_facCount)
open private exp_count_series from Ginibre.Limit.ExpBound

/-- The bound (4.1) of the graduate manuscript for the reduced Palm law, from its
ordered factorial moments. The parameter here is the logarithm of the base in (4.1). -/
theorem lintegral_exp_palm_count_le {B : Set ℂ} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ η, ENNReal.ofReal (Real.exp (t * (η.toMeasure B).toReal)) ∂palmLaw) ≤
      ENNReal.ofReal (Real.exp (Real.pi⁻¹ * (volume B).toReal * (Real.exp t - 1))) := by
  let u := ENNReal.ofReal (Real.exp t - 1)
  let b := ENNReal.ofReal Real.pi⁻¹ * volume B
  let a := Real.pi⁻¹ * (volume B).toReal * (Real.exp t - 1)
  have hpt (η : Conf) :
      ENNReal.ofReal (Real.exp (t * (η.toMeasure B).toReal)) =
        ∑' k : ℕ, ((k.factorial : ℝ≥0∞)⁻¹ * u ^ k) * facCount k B η := by
    obtain ⟨n, hn⟩ := η.count_nat B hB hb
    simp_rw [hn, ENNReal.toReal_natCast, facCount_eq (k := _) hn]
    exact exp_count_series t ht n
  have hfac (k : ℕ) : (∫⁻ η, facCount k B η ∂palmLaw) ≤ b ^ k := by
    simp_rw [facCount_eq (Ginibre.Limit.Determine.countNat_cast hB hb _).symm]
    rw [mul_pow, ← ENNReal.ofReal_pow (by positivity)]
    exact RelDense.lintegral_palmLaw_descFactorial_le k hB hb
  have hm (k : ℕ) : Measurable (fun η => ((k.factorial : ℝ≥0∞)⁻¹ * u ^ k) * facCount k B η) :=
    measurable_const.mul (measurable_facCount k hB)
  have hu : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
  have ha : 0 ≤ a := mul_nonneg (by positivity) hu
  have hab : u * b = ENNReal.ofReal a := by
    change ENNReal.ofReal (Real.exp t - 1) * (ENNReal.ofReal Real.pi⁻¹ * volume B) = _
    rw [← ENNReal.ofReal_toReal hb.measure_lt_top.ne, ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi⁻¹),
      ← ENNReal.ofReal_mul hu]
    congr 1
    ring
  calc
    _ = ∑' k : ℕ, ((k.factorial : ℝ≥0∞)⁻¹ * u ^ k) *
        ∫⁻ η, facCount k B η ∂palmLaw := by
      rw [lintegral_congr hpt, lintegral_tsum (fun k => (hm k).aemeasurable)]
      simp_rw [lintegral_const_mul _ (measurable_facCount _ hB)]
    _ ≤ ∑' k : ℕ, ((k.factorial : ℝ≥0∞)⁻¹ * u ^ k) * b ^ k :=
      ENNReal.tsum_le_tsum fun k => by gcongr; exact hfac k
    _ = ∑' k : ℕ, ENNReal.ofReal (a ^ k / (k.factorial : ℝ)) := by
      refine tsum_congr fun k => ?_
      rw [mul_assoc, ← mul_pow, hab, Ginibre.Finite.factorial_inv_eq, ← ENNReal.ofReal_pow ha,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ = ENNReal.ofReal (Real.exp a) := by
      have hs : HasSum (fun k : ℕ => a ^ k / (k.factorial : ℝ)) (Real.exp a) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp a
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable, hs.tsum_eq]


/-! ## Three-slot convergence and bounded smooth tests -/

open private unweight from Ginibre.Dyn.RelativeForm

/-- Convergence in all three slots implies convergence in the pinned form norm. -/
theorem tendsto_of_triple_tendsto {u : ℕ → RelDom} {v : RelDom}
    (h : Tendsto (fun n => RelativeForm.tripleCLM (u n)) atTop
      (𝓝 (RelativeForm.tripleCLM v))) : Tendsto u atTop (𝓝 v) := by
  apply tendsto_subtype_rng.mpr
  have he (j : RelDom) : unweight.symm (RelativeForm.tripleCLM j) = j.val :=
    unweight.symm_apply_apply j.val
  simpa only [Function.comp_def, he] using
    (unweight.symm.continuous.tendsto (RelativeForm.tripleCLM v)).comp h

/-- Embed a smooth physical sector test with all three slots in their actual L² spaces. -/
def sectorVector {f : Conf → ℝ} (hf : f ∈ Csector)
    (h : IsL2 palmLaw GinInst.νs (GinInst.kin.trialOf f)) : RelDom :=
  RelativeForm.coreEmbed ⟨(GinInst.kin.trialOf f).toH3 h, by
    obtain ⟨hv, hd, hz⟩ := kinD_trial_ae_eq f
    exact ⟨kinD.trialOf f, ⟨f, hf, rfl⟩, h.1.coeFn_toLp.trans hv.symm,
      h.2.1.coeFn_toLp.trans hd.symm, h.2.2.coeFn_toLp.trans hz.symm⟩⟩

@[simp] theorem triple_sectorVector {f : Conf → ℝ} (hf : f ∈ Csector)
    (h : IsL2 palmLaw GinInst.νs (GinInst.kin.trialOf f)) :
    RelativeForm.tripleCLM (sectorVector hf h) = (GinInst.kin.trialOf f).toH3 h :=
  RelativeForm.triple_coreEmbed _

theorem value_sectorVector_ae {f : Conf → ℝ} (hf : f ∈ Csector)
    (h : IsL2 palmLaw GinInst.νs (GinInst.kin.trialOf f)) :
    value (sectorVector hf h) =ᵐ[palmLaw] f := by
  have he : value (sectorVector hf h) = h.1.toLp f :=
    congrArg Prod.fst (triple_sectorVector hf h)
  rw [he]
  exact h.1.coeFn_toLp

open private measurable_move_at from Ginibre.Dyn.UnmarkedCore
/-- The smooth bounded local reduction used before the source's thinning argument. -/
theorem dense_bounded_sector :
    Dense {j : RelDom | ∃ f : Conf → ℝ, f ∈ Csector ∧
      (∃ M : ℝ, ∀ η, |f η| ≤ M) ∧ value j =ᵐ[palmLaw] f} := by
  let S : Set RelDom := {j : RelDom | ∃ f : Conf → ℝ, f ∈ Csector ∧
      (∃ M : ℝ, ∀ η, |f η| ≤ M) ∧ value j =ᵐ[palmLaw] f}
  change Dense S
  apply dense_closure.mp
  apply RelativeForm.denseRange_coreEmbed.mono
  rintro _ ⟨x, rfl⟩
  have hx : x.val ∈ coreGraph palmLaw GinInst.νs kinD Csector := x.property
  obtain ⟨_, ⟨f, hf, rfl⟩, hval, hd, hz⟩ := hx
  obtain ⟨hv', hd', hz'⟩ := kinD_trial_ae_eq f
  have hval := hval.trans hv'
  have hd := hd.trans hd'
  have hz := hz.trans hz'
  have hf2 : IsL2 palmLaw GinInst.νs (GinInst.kin.trialOf f) :=
    ⟨(Lp.memLp x.val.1).ae_eq hval, (Lp.memLp x.val.2.1).ae_eq hd,
      (Lp.memLp x.val.2.2).ae_eq hz⟩
  have hmD : AEStronglyMeasurable (fun η => f (GinInst.kin.shift 0 η)) palmLaw := by
    simpa only [show GinInst.kin.shift = GinibrePalm.shift from rfl, GinibrePalm.shift_zero] using
      hf.1.aestronglyMeasurable
  have hmG : AEStronglyMeasurable (fun p => f (GinInst.kin.move p 0)) GinInst.νs :=
    (hf.1.comp (measurable_move_at 0)).aestronglyMeasurable
  let hclip := isL2_clip GinInst.kin tanhClip (guard_kin_Csector hf) hmD hmG hf2
  let u (n : ℕ) := sectorVector (tanhClip_clip_mem_Csector hf n) (hclip n)
  refine mem_closure_iff_seq_limit.mpr ⟨u, ?_, tendsto_of_triple_tendsto ?_⟩
  · intro n
    exact ⟨tanhClip.clip n f, tanhClip_clip_mem_Csector hf n,
      (tanhClip.bounded n).imp fun _ hM η => hM (f η), value_sectorVector_ae _ _⟩
  have htriple : (GinInst.kin.trialOf f).toH3 hf2 = x.val := by
    apply Prod.ext
    · exact Lp.ext (hf2.1.coeFn_toLp.trans hval.symm)
    · apply Prod.ext
      · exact Lp.ext (hf2.2.1.coeFn_toLp.trans hd.symm)
      · exact Lp.ext (hf2.2.2.coeFn_toLp.trans hz.symm)
  simpa only [u, triple_sectorVector, RelativeForm.triple_coreEmbed, htriple] using
    tendsto_clip GinInst.kin tanhClip (guard_kin_Csector hf) hmD hmG hf2

/-! ## Ordered factorial statistics and density targets -/

/-- Ordered factorial sums are bounded in L¹ by the homogeneous density envelope. -/
theorem lintegral_ordered_palm_le (k : ℕ) {g : (Fin k → ℂ) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ η, ∑' i : Fin k ↪ Occ η, g (tuple η i) ∂palmLaw) ≤
      (ENNReal.ofReal Real.pi⁻¹) ^ k * ∫⁻ z, g z := by
  open GinibrePalm.PalmCorollary in
  rw [lintegral_palmLaw_ordered k hg, ← lintegral_const_mul _ hg]
  apply lintegral_mono
  intro z
  change g z * rootedDensity k z ≤ ENNReal.ofReal Real.pi⁻¹ ^ k * g z
  rw [mul_comm (g z), ← ENNReal.ofReal_pow (inv_nonneg.mpr Real.pi_pos.le)]
  gcongr
  exact rootedDensity_le k z

/-- An integrable tuple kernel has an absolutely convergent factorial sum at almost every
Palm configuration. -/
theorem ae_summable_ordered {k : ℕ} {g : (Fin k → ℂ) → ℂ}
    (hg : Measurable g) (hi : Integrable g) :
    ∀ᵐ η ∂palmLaw, Summable (fun i : Fin k ↪ Occ η => g (tuple η i)) := by
  have hfinite : (∫⁻ η, ∑' i : Fin k ↪ Occ η, ‖g (tuple η i)‖ₑ ∂palmLaw) ≠ ⊤ :=
    ((lintegral_ordered_palm_le k hg.enorm).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hi.2)).ne
  have hm : Measurable (fun η => ∑' i : Fin k ↪ Occ η, ‖g (tuple η i)‖ₑ) :=
    ConfSpace.Campbell.measurable_occSum k (hg.enorm.comp measurable_fst)
  filter_upwards [ae_lt_top' hm.aemeasurable hfinite] with η hη
  exact summable_norm_iff.mp (tsum_enorm_ne_top_iff_summable_norm.mp hη.ne)

/-- Ordered distinct-occurrence statistic of a compact tuple kernel. -/
def compactFactorialStatistic {k : ℕ} (f : (Fin k → ℂ) → ℝ) (η : Conf) : ℝ :=
  ∑' i : Fin k ↪ Occ η, f (tuple η i)

def compactFactorialVectors : Set RelDom :=
  {u | ∃ (k : ℕ) (f : (Fin k → ℂ) → ℝ),
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ value u =ᵐ[palmLaw] compactFactorialStatistic f}

/-- The first conclusion of the graduate manuscript's Lemma 4.1. -/
def CompactFactorialDensity : Prop :=
  Dense (Submodule.span ℝ compactFactorialVectors : Set RelDom)

/-- Separate raw-core membership gate for each compact kernel in Lemma 4.1. -/
def CompactFactorialMembership : Prop :=
  ∀ (k : ℕ) (f : (Fin k → ℂ) → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
    RelDense.RelativeD0 (compactFactorialStatistic f)

/-- Parameters of one leg of the graduate manuscript's Gaussian trial (4.2). -/
structure Leg where
  p : ℕ
  q : ℕ
  num : ℕ
  den : ℕ
deriving DecidableEq

def validTrial (l : List Leg) : Prop :=
  l ≠ [] ∧ (∀ i ∈ l, 0 < i.num ∧ 0 < i.den ∧ Nat.Coprime i.num i.den) ∧
  (l.map (fun i => (i.p : ℤ) - i.q)).sum = 1

def trialTerm (l : List Leg) (η : Conf) (i : Fin l.length ↪ Occ η) : ℂ :=
  ∏ j : Fin l.length,
    let a := l.get j
    let z : ℂ := (i j).1
    z ^ a.p * (star z) ^ a.q *
      (Real.exp (-((a.num : ℝ) / a.den) * ‖z‖ ^ 2) : ℂ)

/-- The real first angular harmonic in the T2 contract. -/
def FirstHarmonic (u : RelDom) : Prop :=
  ∀ a : Circle, ∀ᵐ η ∂palmLaw,
    value u (GinibrePalmRot.rotConf a η) +
      value u (GinibrePalmRot.rotConf a⁻¹ η) =
        2 * (a : ℂ).re * value u η

def ReflectionEven (u : RelDom) : Prop :=
  ∀ᵐ η ∂palmLaw, value u (GinibreLimit.Invariance.mapConf Complex.conjLIE.toIsometryEquiv η) = value u η

def gaussianFactorialVectors : Set RelDom :=
  {u | ∃ l : List Leg, validTrial l ∧
    ∀ᵐ η ∂palmLaw, Summable (trialTerm l η) ∧ value u η = (∑' i, trialTerm l η i).re}

/-- The all-harmonic Gaussian-polynomial step in the P2 obligations graph. -/
def AllHarmonicGaussianDensity : Prop :=
  Dense (Submodule.span ℝ {u : RelDom | ∃ l : List Leg,
    (∀ i ∈ l, 0 < i.num ∧ 0 < i.den ∧ Nat.Coprime i.num i.den) ∧
    ∃ π : ℂ → ℝ, (π = Complex.re ∨ π = Complex.im) ∧
      ∀ᵐ η ∂palmLaw, Summable (trialTerm l η) ∧ value u η = π (∑' i, trialTerm l η i)}
    : Set RelDom)

/-- Separate membership gate for all Gaussian trials in (4.2), with summability. -/
def GaussianFactorialMembership : Prop :=
  ∀ l : List Leg, validTrial l → ∃ u : RelDom,
    ∀ᵐ η ∂palmLaw, Summable (trialTerm l η) ∧ value u η = (∑' i, trialTerm l η i).re

/-- The second conclusion of Lemma 4.1, in the form norm. -/
def GaussianReflectionDensity : Prop :=
  closure (Submodule.span ℝ gaussianFactorialVectors : Set RelDom) =
    {u | FirstHarmonic u ∧ ReflectionEven u}

set_option maxHeartbeats 600000 in
/-- Every valid Gaussian trial has an absolutely convergent ordered sum under the Palm law. -/
theorem ae_summable_gaussian_trial {l : List Leg} (hl : validTrial l) :
    ∀ᵐ η ∂palmLaw, Summable (trialTerm l η) := by
  let leg (a : Leg) (z : ℂ) : ℂ :=
    z ^ a.p * (star z) ^ a.q * (Real.exp (-((a.num : ℝ) / a.den) * ‖z‖ ^ 2) : ℂ)
  have hc (a : Leg) : Continuous (leg a) := by
    unfold leg
    fun_prop
  have hi (a : Leg) (ha : a ∈ l) : Integrable (leg a) := by
    obtain ⟨hn, hd, _⟩ := hl.2.1 a ha
    let b : ℝ := (a.num : ℝ) / a.den
    have hb : 0 < b := by dsimp [b]; positivity
    let d := a.p + a.q
    refine ((Ginibre.Static.DS0.integrable_radial 0 hb).add
      (Ginibre.Static.DS0.integrable_radial d hb)).mono' (hc a).aestronglyMeasurable ?_
    refine ae_of_all _ fun z => ?_
    have hp : ‖z‖ ^ d ≤ 1 + ‖z‖ ^ (2 * d) := by
      by_cases hz : ‖z‖ ≤ 1
      · exact (pow_le_one₀ (norm_nonneg _) hz).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_right₀ (le_of_not_ge hz) (by omega : d ≤ 2 * d)).trans
          (le_add_of_nonneg_left zero_le_one)
    simp only [leg, norm_mul, norm_pow, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), ← pow_add]
    simpa only [Pi.add_apply, Nat.mul_zero, pow_zero, one_mul, add_mul] using
      mul_le_mul_of_nonneg_right hp (Real.exp_nonneg (-b * ‖z‖ ^ 2))
  let f (x : Fin l.length → ℂ) := ∏ j, leg (l.get j) (x j)
  have hfm : Measurable f :=
    Finset.measurable_prod _ fun j _ => (hc _).measurable.comp (measurable_pi_apply j)
  have hfi : Integrable f := by
    change Integrable f (Measure.pi (fun _ : Fin l.length => (volume : Measure ℂ)))
    exact Integrable.fintype_prod (fun j => hi _ (List.get_mem l j))
  exact ae_summable_ordered (g := f) hfm hfi

/-! ## Compact kernel values and count envelopes -/

/-- The degree-one compact factorial statistic is precisely the ordinary counting integral. -/
theorem compactFactorialStatistic_one (f : ℂ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (η : Conf) :
    compactFactorialStatistic (fun v : Fin 1 → ℂ => f (v 0)) η = ∫ z, f z ∂η.toMeasure := by
  open ConfSpace.Campbell in
  have hi : Integrable f η.toMeasure := hf.integrable_of_hasCompactSupport hc
  calc
    compactFactorialStatistic (fun v : Fin 1 → ℂ => f (v 0)) η =
        ∑' u : Occ η, f u.1 :=
      (embOneEquiv η).tsum_eq (fun u => f u.1)
    _ = _ := by
      rw [toMeasure_eq_sum] at hi ⊢
      rw [integral_sum_measure hi]
      simp [integral_dirac' _ _ hf.stronglyMeasurable]

/-- The zero-th factorial statistic is the constant term and is a raw relative form test. -/
theorem compact_factorial_order_zero (f : (Fin 0 → ℂ) → ℝ) :
    RelDense.RelativeD0 (compactFactorialStatistic f) := by
  have he : compactFactorialStatistic f = fun _ => f 0 := by
    funext η
    unfold compactFactorialStatistic
    classical
    let : Unique (Fin 0 ↪ Occ η) :=
      ⟨⟨⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩⟩,
        fun i => Function.Embedding.ext fun j => Fin.elim0 j⟩
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    congr 1
    funext i
    exact Fin.elim0 i
  rw [he]
  exact RelDense.relativeD0_cylinder (k := 0) (fun i => Fin.elim0 i)
    (fun _ => f 0) contDiff_const ⟨‖f 0‖, fun _ => le_rfl⟩
    ⟨0, fun _ => by simp⟩


/-- Exponential integrability of the count, in the real integral form used by dominated convergence. -/
theorem integrable_exp_palm_count {B : Set ℂ} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun η : Conf => Real.exp (t * (η.toMeasure B).toReal)) palmLaw := by
  have hm := (Ginibre.ConfSpace.measurable_count hB).ennreal_toReal
  exact ⟨(Real.continuous_exp.measurable.comp (measurable_const.mul hm)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => Real.exp_nonneg _)).2
      ((lintegral_exp_palm_count_le hB hb ht).trans_lt ENNReal.ofReal_lt_top)⟩

/-- The majorant in the thinning expansion, with any nonnegative exponential rate, is in L². -/
theorem memLp_count_exp_envelope (p : ℕ) {B : Set ℂ} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun η : Conf => (1 + (η.toMeasure B).toReal) ^ p *
      Real.exp (t * (η.toMeasure B).toReal)) 2 palmLaw := by
  have hm := (Ginibre.ConfSpace.measurable_count hB).ennreal_toReal
  have hmeas : Measurable (fun η : Conf => (1 + (η.toMeasure B).toReal) ^ p *
      Real.exp (t * (η.toMeasure B).toReal)) :=
    ((measurable_const.add hm).pow_const p).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul hm))
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  let c : ℝ := ((p * 2).factorial : ℝ) * Real.exp 1
  apply ((integrable_exp_palm_count hB hb (t := 2 * t + 1) (by positivity)).const_mul c).mono'
    (hmeas.norm.pow_const 2).aestronglyMeasurable
  refine ae_of_all _ fun η => ?_
  let n := (η.toMeasure B).toReal
  change ‖‖(1 + n) ^ p * Real.exp (t * n)‖ ^ 2‖ ≤ c * Real.exp ((2 * t + 1) * n)
  have hn : 0 ≤ n := ENNReal.toReal_nonneg
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity),
    mul_pow, ← pow_mul, pow_two (Real.exp (t * n)), ← Real.exp_add]
  have hp := (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos (p * 2))).mp
    (Real.pow_div_factorial_le_exp (1 + n) (by positivity) (p * 2))
  calc
    _ ≤ (Real.exp (1 + n) * ((p * 2).factorial : ℝ)) * Real.exp (t * n + t * n) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
    _ = _ := by
      unfold c
      rw [Real.exp_add 1 n, show (2 * t + 1) * n = n + (t * n + t * n) by ring, Real.exp_add n (t * n + t * n)]
      ring

/-- All powers of a count in a bounded Borel window are integrable for the Palm law. -/
theorem integrable_palm_count_pow (p : ℕ) {B : Set ℂ} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) :
    Integrable (fun η : Conf => (η.toMeasure B).toReal ^ p) palmLaw := by
  have hm : Measurable (fun η : Conf => (η.toMeasure B).toReal) :=
    (Ginibre.ConfSpace.measurable_count hB).ennreal_toReal
  have hExp := integrable_exp_palm_count hB hb (t := 1) zero_le_one
  apply (hExp.const_mul (p.factorial : ℝ)).mono' (hm.pow_const p).aestronglyMeasurable
  refine ae_of_all _ fun η => ?_
  rw [Real.norm_of_nonneg (by positivity), one_mul, mul_comm]
  exact (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos p)).mp
    (Real.pow_div_factorial_le_exp _ ENNReal.toReal_nonneg p)

private theorem factorial_enorm_bound {k : ℕ} {f : (Fin k → ℂ) → ℝ} {B : Set ℂ}
    (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    (hs : ∀ x, (∃ j, x j ∉ B) → f x = 0)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (η : Conf) :
    (∑' i : Fin k ↪ Occ η, ‖f (tuple η i)‖ₑ) ≤
      ENNReal.ofReal C * (η.toMeasure B) ^ k := by
  classical
  let S := univ.pi (fun _ : Fin k => B)
  calc
    _ ≤ ∑' i : Fin k ↪ Occ η, ENNReal.ofReal C * S.indicator 1 (tuple η i) := by
      refine ENNReal.tsum_le_tsum fun i => ?_
      by_cases hi : tuple η i ∈ S
      · rw [indicator_of_mem hi, Pi.one_apply, mul_one, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hC _)
      · have hnot : ∃ j, tuple η i j ∉ B := by
          simpa only [S, mem_univ_pi, not_forall] using hi
        simp [hs _ hnot, indicator_of_notMem hi]
    _ = ENNReal.ofReal C * ((Ginibre.Limit.Determine.countNat B η).descFactorial k : ℝ≥0∞) := by
      rw [ENNReal.tsum_mul_left, RelDense.occSum_pi_indicator η k hB hb]
    _ ≤ _ := by
      rw [← Ginibre.Limit.Determine.countNat_cast hB hb η, ← Nat.cast_pow]
      gcongr
      exact Nat.descFactorial_le_pow _ _

private theorem exists_factorial_window {k : ℕ} {f : (Fin k → ℂ) → ℝ} (hc : HasCompactSupport f) :
    ∃ R : ℝ, ∀ x, (∃ j, x j ∉ Metric.ball (0 : ℂ) R) → f x = 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball (0 : Fin k → ℂ)
  refine ⟨R, fun x ⟨j, hj⟩ => ?_⟩
  apply notMem_support.mp
  intro hx
  have h1 := Metric.mem_ball.mp (hR (subset_tsupport _ hx))
  exact hj (Metric.mem_ball.mpr (by
    rw [dist_zero_right] at h1 ⊢
    exact (norm_le_pi_norm x j).trans_lt h1))

private theorem compactFactorial_measurable_memLp {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Measurable (compactFactorialStatistic f) ∧ MemLp (compactFactorialStatistic f) 2 palmLaw := by
  classical
  obtain ⟨R, hs⟩ := exists_factorial_window hc
  let B := Metric.ball (0 : ℂ) R
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hb : Bornology.IsBounded B := Metric.isBounded_ball
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
  have hC₀ := (norm_nonneg _).trans (hC 0)
  have hbd := factorial_enorm_bound hB hb hs hC
  have hsummable (η : Conf) : Summable (fun i : Fin k ↪ Occ η => ‖f (tuple η i)‖) :=
    tsum_enorm_ne_top_iff_summable_norm.mp ((hbd η).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top (η.lt_top_of_bounded hb)))).ne
  let pos (x : Fin k → ℂ) := max (f x) 0
  let neg (x : Fin k → ℂ) := max (-f x) 0
  have mp : Measurable (fun η => (∑' i : Fin k ↪ Occ η, ENNReal.ofReal (pos (tuple η i))).toReal) :=
    (Ginibre.ConfSpace.Campbell.measurable_occSum k
      (((hf.measurable.max measurable_const).ennreal_ofReal).comp measurable_fst)).ennreal_toReal
  have mn : Measurable (fun η => (∑' i : Fin k ↪ Occ η, ENNReal.ofReal (neg (tuple η i))).toReal) :=
    (Ginibre.ConfSpace.Campbell.measurable_occSum k
      (((hf.measurable.neg.max measurable_const).ennreal_ofReal).comp measurable_fst)).ennreal_toReal
  have hmeas : Measurable (compactFactorialStatistic f) := by
    convert mp.sub mn using 1
    funext η
    have hp : Summable (fun i : Fin k ↪ Occ η => pos (tuple η i)) :=
      (hsummable η).of_nonneg_of_le (fun _ => le_max_right _ _) (fun _ => max_le
        (Real.le_norm_self _) (norm_nonneg _))
    have hn : Summable (fun i : Fin k ↪ Occ η => neg (tuple η i)) :=
      (hsummable η).of_nonneg_of_le (fun _ => le_max_right _ _) (fun _ => max_le
        (by rw [← norm_neg]; exact Real.le_norm_self _) (norm_nonneg _))
    change _ = (∑' i : Fin k ↪ Occ η, ENNReal.ofReal (pos (tuple η i))).toReal -
      (∑' i : Fin k ↪ Occ η, ENNReal.ofReal (neg (tuple η i))).toReal
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => le_max_right _ _) hp,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ => le_max_right _ _) hn]
    rw [ENNReal.toReal_ofReal (tsum_nonneg fun _ => le_max_right _ _),
      ENNReal.toReal_ofReal (tsum_nonneg fun _ => le_max_right _ _), ← hp.tsum_sub hn]
    apply tsum_congr
    intro i
    dsimp [pos, neg]
    rw [max_zero_sub_max_neg_zero_eq_self]
  refine ⟨hmeas, ?_⟩
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  apply ((integrable_palm_count_pow (2 * k) hB hb).const_mul (C ^ 2)).mono'
    (hmeas.norm.pow_const 2).aestronglyMeasurable
  refine ae_of_all _ fun η => ?_
  have hb₁ : ‖compactFactorialStatistic f η‖ ≤ C * (η.toMeasure B).toReal ^ k := by
    apply le_trans (norm_tsum_le_tsum_norm (hsummable η))
    have he : (∑' i : Fin k ↪ Occ η, ‖f (tuple η i)‖ₑ) =
        ENNReal.ofReal (∑' i : Fin k ↪ Occ η, ‖f (tuple η i)‖) := by
      simp_rw [← ofReal_norm]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hsummable η)).symm
    have H := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (η.lt_top_of_bounded hb).ne))
      (hbd η)
    rwa [he, ENNReal.toReal_ofReal (tsum_nonneg fun _ => norm_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hC₀, ENNReal.toReal_pow] at H
  have hh := pow_le_pow_left₀ (norm_nonneg _) hb₁ 2
  simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← pow_mul, mul_comm k 2]
    using hh

/-- An ordered compact kernel statistic has an L² value for every tuple order. -/
theorem memLp_compact_factorial {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp (compactFactorialStatistic f) 2 palmLaw :=
  (compactFactorial_measurable_memLp hf hc).2

/-! ## The first Gaussian seed and the symmetry locus -/

open Ginibre.Static.DS0 (gaussTrial gaussF gaussTrial_val_memLp gaussTrial_D_memLp gauss_grad_memLp)

/-- The first trial in the source's enumeration, realized in the literal relative form. -/
def gaussianSeedVector : RelDom :=
  RelativeForm.ofGraph
    (gaussTrial.toH3 ⟨gaussTrial_val_memLp, gaussTrial_D_memLp, gauss_grad_memLp⟩)
    (RelativeForm.relativeSectorGraph_eq_ordinary.symm ▸
      Ginibre.Static.GaussMem.gaussTrial_mem_relaxedGraph gaussTrial_val_memLp gaussTrial_D_memLp)

@[simp] theorem triple_gaussianSeedVector :
    RelativeForm.tripleCLM gaussianSeedVector =
      gaussTrial.toH3 ⟨gaussTrial_val_memLp, gaussTrial_D_memLp, gauss_grad_memLp⟩ :=
  RelativeForm.triple_ofGraph _ _

set_option maxHeartbeats 650000 in
theorem gaussianSeedVector_mem : gaussianSeedVector ∈ gaussianFactorialVectors := by
  let l : List Leg := [⟨1, 0, 1, 1⟩]
  let h (z : ℂ) := z * (Real.exp (-‖z‖ ^ 2) : ℂ)
  have hvalid : validTrial l := by simp [l, validTrial]
  have he (η : Conf) (i : Fin l.length ↪ Occ η) : trialTerm l η i = h (i 0).1 := by
    simp [l, h, trialTerm]
  have hv : value gaussianSeedVector =ᵐ[palmLaw] gaussTrial.val := by
    have hx : value gaussianSeedVector = gaussTrial_val_memLp.toLp gaussTrial.val :=
      congrArg Prod.fst triple_gaussianSeedVector
    rw [hx]
    exact gaussTrial_val_memLp.coeFn_toLp
  refine ⟨l, hvalid, ?_⟩
  filter_upwards [ae_summable_gaussian_trial hvalid, hv] with η hs hη
  refine ⟨hs, hη.trans ?_⟩
  have hcomp : trialTerm l η = (fun u : Occ η => h u.1) ∘ embOneEquiv η :=
    funext (he η)
  have ht : Summable (fun u : Occ η => h u.1) :=
    (embOneEquiv η).summable_iff.mp (hcomp ▸ hs)
  have hcont : Continuous h := by unfold h; fun_prop
  have hi : Integrable h η.toMeasure := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, ConfSpace.Campbell.lintegral_eq_tsum_occ]
    exact (tsum_enorm_ne_top_iff_summable_norm.mpr (summable_norm_iff.mpr ht)).lt_top
  have hsum : (∑' i, trialTerm l η i) = ∫ z, h z ∂η.toMeasure := by
    simp_rw [he]
    calc
      _ = ∑' u : Occ η, h u.1 := (embOneEquiv η).tsum_eq (fun u => h u.1)
      _ = _ := by
        rw [ConfSpace.Campbell.toMeasure_eq_sum] at hi ⊢
        rw [integral_sum_measure hi]
        simp [integral_dirac' _ _ hcont.stronglyMeasurable]
  have hre : (∫ z, (h z).re ∂η.toMeasure) = (∫ z, h z ∂η.toMeasure).re := integral_re hi
  rw [hsum, ← hre]
  change (∫ z, gaussF z ∂η.toMeasure) = _
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [gaussF, h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- The symmetry conditions of the source define a closed subspace condition on the form
domain. The proof only needs continuity into L² and invariance of the Palm law. -/
theorem isClosed_firstHarmonic_reflectionEven :
    IsClosed {u : RelDom | FirstHarmonic u ∧ ReflectionEven u} := by
  let R (a : Circle) := Lp.compMeasurePreserving (GinibrePalmRot.rotConf a)
    (GinibrePalmRot.measurePreserving_rotConf_palmLaw a) (E := ℝ) (p := 2)
  let c := GinibreLimit.Invariance.mapConf Complex.conjLIE.toIsometryEquiv
  have hc : MeasurePreserving c palmLaw palmLaw :=
    GinibrePalmRot.measurePreserving_mapConf_palmLaw _ (by simp)
  let C := Lp.compMeasurePreserving c hc (E := ℝ) (p := 2)
  have hR (a : Circle) : Continuous (R a) :=
    (Lp.isometry_compMeasurePreserving (GinibrePalmRot.measurePreserving_rotConf_palmLaw a)).continuous
  have hC : Continuous C := (Lp.isometry_compMeasurePreserving hc).continuous
  have hrEq (u : RelDom) (a : Circle) :
      R a (value u) + R a⁻¹ (value u) =ᵐ[palmLaw]
        fun η => value u (GinibrePalmRot.rotConf a η) +
          value u (GinibrePalmRot.rotConf a⁻¹ η) :=
    (Lp.coeFn_add _ _).trans ((Lp.coeFn_compMeasurePreserving _ _).add
      (Lp.coeFn_compMeasurePreserving _ _))
  have he : {u : RelDom | FirstHarmonic u ∧ ReflectionEven u} =
      (⋂ a : Circle, {u | R a (value u) + R a⁻¹ (value u) = (2 * (a : ℂ).re) • value u}) ∩
        {u | C (value u) = value u} := by
    ext u
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hr, hc'⟩
      constructor
      · intro a
        apply Lp.ext
        filter_upwards [hrEq u a, hr a, Lp.coeFn_smul (2 * (a : ℂ).re) (value u)]
          with η h1 h2 h3
        exact h1.trans (h2.trans h3.symm)
      · exact Lp.ext ((Lp.coeFn_compMeasurePreserving _ _).trans hc')
    · rintro ⟨hr, hc'⟩
      constructor
      · intro a
        have hh : R a (value u) + R a⁻¹ (value u) =ᵐ[palmLaw]
            fun η => (2 * (a : ℂ).re) * value u η := by
          rw [hr a]
          exact Lp.coeFn_smul _ _
        exact (hrEq u a).symm.trans hh
      · exact (Lp.coeFn_compMeasurePreserving _ _).symm.trans (by rw [hc'])
  rw [he]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro a
    have hsmul : Continuous ((2 * (a : ℂ).re) • (fun u : RelDom => value u)) :=
      relativeForm.incl.continuous.const_smul (2 * (a : ℂ).re)
    exact isClosed_eq (((hR a).comp relativeForm.incl.continuous).add
      ((hR a⁻¹).comp relativeForm.incl.continuous)) hsmul
  · exact isClosed_eq (hC.comp relativeForm.incl.continuous) relativeForm.incl.continuous

/-! ## Compact factorial kernels in the raw relative graph -/

open private tupleOccEquiv from Ginibre.Limit.JointWeight

/-- Finite sector evaluation uses injections of slots, so this also holds at collisions. -/
theorem compactFactorial_ofTuple {k n : ℕ} (f : (Fin k → ℂ) → ℝ) (x : Fin n → ℂ) :
    compactFactorialStatistic f (Ginibre.ConfSpace.ofTuple x) =
      ∑ i : Fin k ↪ Fin n, f (x ∘ i) := by
  classical
  let e := Equiv.embeddingCongr (Equiv.refl (Fin k)) (tupleOccEquiv x)
  unfold compactFactorialStatistic
  rw [← e.tsum_eq, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rfl

theorem compactFactorial_fullSmooth {k : ℕ} {f : (Fin k → ℂ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    Ginibre.Core.FullSmooth (compactFactorialStatistic f) := by
  classical
  intro n
  simp_rw [compactFactorial_ofTuple]
  exact ContDiff.sum fun i _ => hf.comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℂ (i j))

open private winEmb' from Ginibre.Dyn.RelDense

private def windowOccEquiv {ξ η : Conf} {B : Set ℂ} (h : ξ.toMeasure.restrict B = η.toMeasure.restrict B) :
    {u : Occ ξ // u.1 ∈ B} ≃ {u : Occ η // u.1 ∈ B} := by
  have hm (z : ℂ) (hz : z ∈ B) :
      ConfSpace.Campbell.mult ξ z = ConfSpace.Campbell.mult η z := by
    have h' := congrArg (fun m : Measure ℂ => m {z}) h
    rw [Measure.restrict_apply (measurableSet_singleton z), Measure.restrict_apply (measurableSet_singleton z),
      inter_eq_left.2 (singleton_subset_iff.mpr hz), ← ConfSpace.Campbell.mult_cast,
      ← ConfSpace.Campbell.mult_cast] at h'
    exact_mod_cast h'
  exact ⟨fun u => ⟨⟨u.1.1, Fin.cast (hm _ u.2) u.1.2⟩, u.2⟩,
    fun u => ⟨⟨u.1.1, Fin.cast (hm _ u.2).symm u.1.2⟩, u.2⟩,
    by rintro ⟨⟨z, i⟩, hz⟩; simp,
    by rintro ⟨⟨z, i⟩, hz⟩; simp⟩

private theorem compactFactorial_onWindow {B : Set ℂ} {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ∀ x, (∃ j, x j ∉ B) → f x = 0) (ξ : Conf) :
    compactFactorialStatistic f ξ =
      ∑' i : Fin k ↪ {u : Occ ξ // u.1 ∈ B}, f (fun j => (i j).1.1) := by
  classical
  let T : Set (Fin k ↪ Occ ξ) := {i | ∀ j, tuple ξ i j ∈ B}
  let h (i : Fin k ↪ Occ ξ) := f (tuple ξ i)
  calc
    _ = ∑' i : Fin k ↪ Occ ξ, T.indicator h i := by
      apply tsum_congr
      intro i
      by_cases hi : i ∈ T
      · rw [indicator_of_mem hi]
      · rw [indicator_of_notMem hi]
        exact hf _ (not_forall.mp hi)
    _ = ∑' i : T, h i := (tsum_subtype T h).symm
    _ = _ := (winEmb' ξ B k).tsum_eq (fun i => f (fun j => (i j).1.1))

/-- The compact statistic depends only on the counting measure inside any window
containing all coordinates of its support. -/
theorem compactFactorial_eq_of_restrict {B : Set ℂ} {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ∀ x, (∃ j, x j ∉ B) → f x = 0)
    {ξ η : Conf} (h : ξ.toMeasure.restrict B = η.toMeasure.restrict B) :
    compactFactorialStatistic f ξ = compactFactorialStatistic f η := by
  rw [compactFactorial_onWindow hf ξ, compactFactorial_onWindow hf η]
  let e := Equiv.embeddingCongr (Equiv.refl (Fin k)) (windowOccEquiv h)
  exact e.tsum_eq (fun i => f (fun j => (i j).1.1))

/-- All smooth compact factorial values lie in the full sector core. -/
theorem compactFactorial_mem_Csector {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : compactFactorialStatistic f ∈ Csector := by
  obtain ⟨R, hR⟩ := exists_factorial_window hc
  exact ⟨(compactFactorial_measurable_memLp hf.continuous hc).1,
    ⟨R, fun _ _ h => compactFactorial_eq_of_restrict hR h⟩, compactFactorial_fullSmooth hf⟩

/-- The finite tuple differential is bounded by the number of ordered slot choices
times a uniform bound for the kernel differential. -/
theorem norm_fderiv_compactFactorial_chart_le {k n : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : Differentiable ℝ f) {C : ℝ} (hC : ∀ x, ‖fderiv ℝ f x‖ ≤ C)
    (x : Fin n → ℂ) :
    ‖fderiv ℝ (fun y : Fin n → ℂ => compactFactorialStatistic f (ofTuple y)) x‖ ≤ C * (n : ℝ)^k := by
  classical
  let L (i : Fin k ↪ Fin n) : (Fin n → ℂ) →L[ℝ] (Fin k → ℂ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (i j)
  have hL (i : Fin k ↪ Fin n) : ‖L i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm y (i j)
  simp_rw [compactFactorial_ofTuple]
  change ‖fderiv ℝ (fun y : Fin n → ℂ => ∑ i : Fin k ↪ Fin n, f (L i y)) x‖ ≤ _
  have hd (i : Fin k ↪ Fin n) :
      HasFDerivAt (fun y => f (L i y)) ((fderiv ℝ f (L i x)).comp (L i)) x :=
    ((hf (L i x)).hasFDerivAt).comp x (L i).hasFDerivAt
  rw [(HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hd i).fderiv]
  calc
    _ ≤ ∑ i : Fin k ↪ Fin n, ‖(fderiv ℝ f (L i x)).comp (L i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin k ↪ Fin n, C :=
      Finset.sum_le_sum fun i _ => (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hL i) |>.trans (hC _))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, mul_comm _ C]
      gcongr
      · exact (norm_nonneg _).trans (hC 0)
      · exact_mod_cast Nat.descFactorial_le_pow n k

open private move_restrict_eq_tuple grad_eq_zero_outside D_eq_sum_grad_of_tuple windowFiberEquiv
  from Ginibre.Core.CoreSum

/-- A polynomial bound for full-sector differentials controls both physical derivatives
on a buffered window, with one extra factor of the count for common translation. -/
theorem sector_derivative_bounds_of_chart_bound {g : Conf → ℝ} (hg : g ∈ Csector)
    {R : ℝ} (hl : Ginibre.Core.IsLocal R g) {C : ℝ} {k : ℕ}
    (hC : ∀ (n : ℕ) (x : Fin n → ℂ),
      ‖fderiv ℝ (fun y : Fin n → ℂ => g (ofTuple y)) x‖ ≤ C * (n : ℝ)^k) :
    (∀ η : Conf, ‖GinInst.kin.D g η‖ ≤ C * (η.toMeasure (ball 0 (R+1))).toReal ^ (k+1)) ∧
      (∀ (η : Conf) (z : ℂ), 1 ≤ η.toMeasure {z} →
        ‖GinInst.kin.grad g (η, z)‖ ≤
          (ball 0 (R+1)).indicator (fun _ => C * (η.toMeasure (ball 0 (R+1))).toReal ^ k) z) := by
  classical
  let B := ball (0 : ℂ) (R+1)
  have hchart (η : Conf) {n : ℕ} {x : Fin n → ℂ} (hx : η.toMeasure.restrict B = Ginibre.Finite.conf x) (j : Fin n) :
      ‖GinInst.kin.grad g (η, x j)‖ ≤ C * (n : ℝ)^k := by
    let Φ := fun y : Fin n → ℂ => g (ofTuple y)
    let S : ℂ →L[ℝ] (Fin n → ℂ) := ContinuousLinearMap.single ℝ (fun _ : Fin n => ℂ) j
    have hS : ‖S‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro a
      simp [S, Pi.norm_single]
    have hΦ : HasFDerivAt Φ (fderiv ℝ Φ x) (x + S 0) := by
      simpa using ((hg.2.2 n).differentiable (by simp) x).hasFDerivAt
    have he : (fun h : ℂ => g (GinInst.kin.move (η, x j) h)) = fun h => Φ (x + S h) := by
      funext h
      apply hl
      have hr := congrArg (fun μ : Measure ℂ => μ.restrict (ball 0 R)) (move_restrict_eq_tuple hx j h)
      have hsub : ball (0 : ℂ) R ⊆ B := ball_subset_ball (by linarith)
      simpa only [S, ContinuousLinearMap.single_apply, Measure.restrict_restrict_of_subset hsub] using hr
    have hd : HasFDerivAt (fun h : ℂ => Φ (x + S h)) ((fderiv ℝ Φ x).comp S) 0 := by
      simpa only [Function.comp_def] using (hΦ.comp (0 : ℂ) (S.hasFDerivAt.const_add x))
    rw [Ginibre.Static.Kinematics.grad, he, gradient, hd.fderiv]
    simp only [LinearIsometryEquiv.norm_map]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hS).trans (hC n x))
  have hcount (η : Conf) {n : ℕ} {x : Fin n → ℂ}
      (hx : η.toMeasure.restrict B = Ginibre.Finite.conf x) : (η.toMeasure B).toReal = n := by
    have h := congrArg (fun μ : Measure ℂ => μ univ) hx
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Ginibre.ConfSpace.conf_apply_eq_card x MeasurableSet.univ] at h
    simp at h
    rw [h, ENNReal.toReal_natCast]
  constructor
  · intro η
    obtain ⟨n, x, hx, _⟩ := Ginibre.ConfSpace.exists_tuple_restrict η measurableSet_ball isBounded_ball
      (S := B)
    rw [D_eq_sum_grad_of_tuple hl η hx ((hg.2.2 n).differentiable (by simp) x)]
    change _ ≤ C * (η.toMeasure B).toReal ^ (k+1)
    rw [hcount η hx]
    calc
      _ ≤ ∑ j : Fin n, ‖GinInst.kin.grad g (η, x j)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, C * (n : ℝ)^k := Finset.sum_le_sum fun j _ => hchart η hx j
      _ = _ := by simp [pow_succ]; ring
  · intro η z hz
    change _ ≤ B.indicator _ z
    by_cases hzB : z ∈ B
    · rw [indicator_of_mem hzB]
      obtain ⟨n, x, hx, _⟩ := Ginibre.ConfSpace.exists_tuple_restrict η measurableSet_ball isBounded_ball
        (S := B)
      let E : Fin n ≃ {u : Occ η // u.1 ∈ B} :=
        Equiv.ofFiberEquiv (windowFiberEquiv measurableSet_ball hx)
      have hm : 0 < mult η z := by
        have hz' := zero_lt_one.trans_le hz
        rw [← mult_cast] at hz'
        exact_mod_cast hz'
      let o : {u : Occ η // u.1 ∈ B} := ⟨⟨z, ⟨0, hm⟩⟩, hzB⟩
      let j := E.symm o
      have he : z = x j := by
        have hh := Equiv.ofFiberEquiv_map (windowFiberEquiv measurableSet_ball hx) j
        change (E j).1.1 = x j at hh
        rw [E.apply_symm_apply] at hh
        exact hh
      rw [hcount η hx, he]
      exact hchart η hx j
    · rw [indicator_of_notMem hzB, grad_eq_zero_outside hl η hz hzB, norm_zero]

private theorem memLp_count_window_occ (k : ℕ) {B : Set ℂ} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) :
    MemLp (fun p : Conf × ℂ => B.indicator (fun _ => (p.1.toMeasure B).toReal ^ k) p.2) 2
      (UnmarkedCore.particleMeasure palmLaw) := by
  let F (p : Conf × ℂ) :=
    (univ ×ˢ B).indicator (fun q : Conf × ℂ => (q.1.toMeasure B).toReal ^ k) p
  have hF : Measurable F :=
    (((Ginibre.ConfSpace.measurable_count hB).comp measurable_fst).ennreal_toReal.pow_const k).indicator
      (MeasurableSet.univ.prod hB)
  have he (p : Conf × ℂ) :
      F p = B.indicator (fun _ => (p.1.toMeasure B).toReal ^ k) p.2 := by
    by_cases hp : p.2 ∈ B <;> simp [F, hp]
  simp_rw [← he]
  rw [memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable]
  refine ⟨(hF.norm.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).2 ?_⟩
  rw [UnmarkedCore.particleMeasure,
    Measure.lintegral_compProd (f := fun q => ENNReal.ofReal (‖F q‖ ^ 2)) (hF.norm.pow_const 2).ennreal_ofReal]
  have h_int := (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun η : Conf =>
    pow_nonneg (ENNReal.toReal_nonneg (a := η.toMeasure B)) (k*2+1))).1
    (integrable_palm_count_pow (k*2+1) hB hb).2
  refine lt_of_le_of_lt (lintegral_mono fun η => ?_) h_int
  have he' (z : ℂ) :
      ENNReal.ofReal (‖F (η,z)‖ ^ 2) =
        B.indicator (fun _ => ENNReal.ofReal ((η.toMeasure B).toReal ^ (k*2))) z := by
    by_cases hz : z ∈ B <;>
      simp [F, hz, Real.norm_of_nonneg (pow_nonneg ENNReal.toReal_nonneg _), pow_mul]
  simp_rw [he', ConfSpace.Campbell.confKernel_apply]
  rw [lintegral_indicator_const hB, pow_succ, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal (η.lt_top_of_bounded hb).ne]

/-- Every compact smooth ordered kernel represents a test in the finite-energy relative sector core. -/
theorem compactFactorialMembership : CompactFactorialMembership := by
  intro k f hf hc
  let g := compactFactorialStatistic f
  have hg : g ∈ Csector := compactFactorial_mem_Csector hf hc
  obtain ⟨R, hl⟩ := hg.2.1
  let B := ball (0 : ℂ) (R+1)
  have hB : MeasurableSet B := measurableSet_ball
  have hb : Bornology.IsBounded B := isBounded_ball
  have hcd : HasCompactSupport (fderiv ℝ f) := hc.fderiv ℝ
  obtain ⟨C, hC⟩ := hcd.exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨hD, hgrad⟩ := sector_derivative_bounds_of_chart_bound hg hl
    (fun _ x => norm_fderiv_compactFactorial_chart_le (hf.differentiable (by simp)) hC x)
  have hGMeas : Measurable (UnmarkedCore.particleGrad g) := UnmarkedCore.particleGrad_measurable hg
  have hAEMeas : AEStronglyMeasurable (GinInst.kin.D g) palmLaw :=
    (Ginibre.Core.measurable_D_kinD (Ginibre.Core.Csector_subset_Cdist hg)).aestronglyMeasurable.congr
      (Ginibre.Core.kinD_trial_ae_eq g).2.1
  have hνatom : ∀ᵐ q ∂UnmarkedCore.particleMeasure palmLaw, 1 ≤ q.1.toMeasure {q.2} := by
    apply (Measure.ae_compProd_iff (measurable_swap ConfSpace.Campbell.measurableSet_atomSet)).2
    exact ae_of_all _ fun ξ => by
      have hs : ∀ᵐ z ∂ξ.toMeasure, 0 < ξ.toMeasure {z} :=
        ae_iff.2 (ConfSpace.Campbell.measure_compl_atoms ξ)
      filter_upwards [hs] with z hz
      obtain ⟨m, hm⟩ := ξ.count_nat {z} (measurableSet_singleton z) Bornology.isBounded_singleton
      change 1 ≤ ξ.toMeasure {z}
      rw [hm] at hz ⊢
      exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hz : 0 < m)
  refine ⟨⟨hg, memLp_compact_factorial hf.continuous hc, ?_⟩, ?_⟩
  · apply ((memLp_count_window_occ k hB hb).const_mul C).of_le hGMeas.aestronglyMeasurable
    filter_upwards [hνatom] with q hq
    refine (hgrad q.1 q.2 hq).trans ?_
    by_cases hqB : q.2 ∈ B <;> simp [show ball (0 : ℂ) (R+1) = B from rfl, hqB,
      abs_of_nonneg hC0]
  · have hm := (Ginibre.ConfSpace.measurable_count hB).ennreal_toReal.pow_const (k+1)
    have hpow := (memLp_two_iff_integrable_sq_norm (μ := palmLaw) hm.aestronglyMeasurable).2
      (by simpa only [Real.norm_of_nonneg (pow_nonneg ENNReal.toReal_nonneg _), ← pow_mul] using
        integrable_palm_count_pow ((k+1)*2) hB hb)
    apply (hpow.const_mul C).of_le hAEMeas
    exact ae_of_all _ fun η => (hD η).trans (Real.le_norm_self _)

/-- The canonical raw-graph realization of a smooth compact ordered kernel. -/
def compactFactorialVector {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : RelDom :=
  let h := compactFactorialMembership k f hf hc
  sectorVector h.1.1 ⟨h.1.2.1, h.2, h.1.2.2⟩

theorem compactFactorialVector_mem {k : ℕ} {f : (Fin k → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    compactFactorialVector hf hc ∈ compactFactorialVectors := by
  let h := compactFactorialMembership k f hf hc
  exact ⟨k, f, hf, hc, value_sectorVector_ae h.1.1 ⟨h.1.2.1, h.2, h.1.2.2⟩⟩

end

end Ginibre.Fluct.Palm
