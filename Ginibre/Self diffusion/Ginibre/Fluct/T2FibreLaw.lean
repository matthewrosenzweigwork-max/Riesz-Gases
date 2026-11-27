import Ginibre.Fluct.T2CorePins
import Ginibre.Fluct.T2FibreOperator
import Ginibre.Fluct.PalmReflectionDensity
import Ginibre.Dirichlet.ScalarLaplaceUniqueness
import Ginibre.Dyn.RootedCondKernel
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The Fourier--Laplace pairings of the rooted path law and the variational fibres. -/

noncomputable section

namespace Ginibre.Fluct.T2

open Ginibre.Fluct.T2.Core
open Ginibre.ConfSpace
open Ginibre.Dirichlet (ClosedForm)
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ComplexInnerProductSpace RealInnerProductSpace FourierTransform ContDiff

def F1EveryFrequency (A : FibreData) : Prop :=
  (∀ t, A.semigroup 0 t = complexify ν (RF.semigroup t)) ∧
  (∀ (k : ℂ) (t : ℝ≥0) (j : Conf → ℂ) (hj : MemLp j 2 ν),
    Measurable j → (∃ C : ℝ, ∀ η, ‖j η‖ ≤ C) →
    ∀ᵐ η ∂ν, A.semigroup k t (hj.toLp j) η =
      ∫ w, phase k (disp t w) * j (Y t w) ∂rootKernel η) ∧
  ∀ (k : ℂ) (t : ℝ≥0) (f j : Conf → ℂ)
      (hf : MemLp f 2 ν) (hj : MemLp j 2 ν),
    Measurable f → Measurable j → (∃ C : ℝ, ∀ η, ‖f η‖ ≤ C ∧ ‖j η‖ ≤ C) →
    (∫ w, star (f (Y 0 w)) * phase k (disp t w) * j (Y t w) ∂baseLaw) =
      inner ℂ (hf.toLp f) (A.semigroup k t (hj.toLp j))

def F1Radial : Prop :=
  ∀ (a : Circle) (t : ℝ≥0),
    (baseLaw.map (disp t)).map (fun x => (a : ℂ)*x) = baseLaw.map (disp t)

private local instance : IsProbabilityMeasure baseLaw :=
  Ginibre.Dyn.RootedEndpoints.ginInf_rootLaw.1

private theorem measurable_X (t : ℝ≥0) : Measurable (X t) :=
  (ContinuousMap.measurable_eval t).fst

private theorem measurable_Y (t : ℝ≥0) : Measurable (Y t) :=
  (ContinuousMap.measurable_eval t).snd

private theorem measurable_X_joint : Measurable (fun p : ℝ≥0 × JP => X p.1 p.2) :=
  ((continuous_snd.eval continuous_fst).fst).measurable

private theorem measurable_Y_joint : Measurable (fun p : ℝ≥0 × JP => Y p.1 p.2) :=
  ((continuous_snd.eval continuous_fst).snd).measurable

private theorem measurable_disp (t : ℝ≥0) : Measurable (disp t) :=
  (measurable_X t).sub (measurable_X 0)

private theorem continuous_disp (w : JP) : Continuous (fun t => disp t w) :=
  w.continuous.fst.sub continuous_const

private theorem measurable_disp_joint : Measurable (fun p : ℝ≥0 × JP => disp p.1 p.2) :=
  measurable_X_joint.sub ((measurable_X 0).comp measurable_snd)

private theorem continuous_phase_left (z : ℂ) : Continuous (fun k => phase k z) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp ((continuous_id : Continuous (id : ℂ → ℂ)).inner
      (𝕜 := ℝ) continuous_const)).mul continuous_const)

private theorem continuous_phase_right (k : ℂ) : Continuous (phase k) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp ((continuous_const : Continuous (fun _ : ℂ => k)).inner
      (𝕜 := ℝ) continuous_id)).mul continuous_const)

private theorem phase_norm (k z : ℂ) : ‖phase k z‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private def pathIntegrand (f j : Conf → ℂ) (k : ℂ) (t : ℝ≥0) (w : JP) : ℂ :=
  star (f (Y 0 w)) * phase k (disp t w) * j (Y t w)

/-- The physical pairing uses the stationary, counted reduced-Palm initial law. -/
def fibrePathPairing (f j : Conf → ℂ) (k : ℂ) (t : ℝ≥0) : ℂ :=
  ∫ w, pathIntegrand f j k t w ∂baseLaw

private theorem pathIntegrand_measurable {f j : Conf → ℂ} (hf : Measurable f)
    (hj : Measurable j) (k : ℂ) (t : ℝ≥0) : Measurable (pathIntegrand f j k t) :=
  ((Complex.continuous_conj.measurable.comp (hf.comp (measurable_Y 0))).mul
    ((continuous_phase_right k).measurable.comp (measurable_disp t))).mul
    (hj.comp (measurable_Y t))

private theorem pathIntegrand_joint {f j : Conf → ℂ} (hf : Measurable f)
    (hj : Measurable j) (k : ℂ) : Measurable (fun p : ℝ≥0 × JP =>
      pathIntegrand f j k p.1 p.2) :=
  ((Complex.continuous_conj.measurable.comp ((hf.comp (measurable_Y 0)).comp measurable_snd)).mul
    ((continuous_phase_right k).measurable.comp measurable_disp_joint)).mul
    (hj.comp measurable_Y_joint)

private theorem pathIntegrand_bound {f j : Conf → ℂ} {C B : ℝ}
    (hC : 0 ≤ C) (hf : ∀ η, ‖f η‖ ≤ C) (hj : ∀ η, ‖j η‖ ≤ B)
    (k : ℂ) (t : ℝ≥0) (w : JP) : ‖pathIntegrand f j k t w‖ ≤ C * B := by
  simp only [pathIntegrand, norm_mul, norm_star, phase_norm, mul_one]
  exact mul_le_mul (hf _) (hj _) (norm_nonneg _) hC

private theorem norm_pathPairing_le {f j : Conf → ℂ} {C B : ℝ} (hC : 0 ≤ C)
    (hf : ∀ η, ‖f η‖ ≤ C) (hj : ∀ η, ‖j η‖ ≤ B) (k : ℂ) (t : ℝ≥0) :
    ‖fibrePathPairing f j k t‖ ≤ C * B :=
  by
    simpa only [fibrePathPairing, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := baseLaw)
        (Eventually.of_forall (pathIntegrand_bound hC hf hj k t)))

private theorem pathPairing_measurable_time {f j : Conf → ℂ} (hf : Measurable f)
    (hj : Measurable j) (k : ℂ) : Measurable (fibrePathPairing f j k) :=
  (pathIntegrand_joint hf hj k).stronglyMeasurable.integral_prod_right.measurable

private theorem continuous_pathPairing_freq {f j : Conf → ℂ} (hf : Measurable f) (hj : Measurable j)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ η, ‖f η‖ ≤ C ∧ ‖j η‖ ≤ C) (t : ℝ≥0) :
    Continuous (fun k => fibrePathPairing f j k t) := by
  refine continuous_iff_continuousAt.mpr fun k => ?_
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C * C)
  · exact Eventually.of_forall fun q => (pathIntegrand_measurable hf hj q t).aestronglyMeasurable
  · exact Eventually.of_forall fun q =>
      Eventually.of_forall (pathIntegrand_bound hC (fun η => (h η).1) (fun η => (h η).2) q t)
  · exact integrable_const _
  · exact Eventually.of_forall fun w =>
      ((continuous_const.mul (continuous_phase_left (disp t w))).mul continuous_const).continuousAt

/-- Continuity of the rooted Fourier--Laplace pairing at every vector frequency. -/
theorem continuous_fibrePathLaplace (r : ℝ) (f j : Conf → ℂ) (hr : 0 < r)
    (hf : Measurable f) (hj : Measurable j) (hb : ∃ C : ℝ, ∀ η, ‖f η‖ ≤ C ∧ ‖j η‖ ≤ C) :
    Continuous (fun k => ∫ t in Ioi (0 : ℝ), Real.exp (-r*t) •
      fibrePathPairing f j k t.toNNReal) := by
  obtain ⟨C, h⟩ := hb
  let η : Conf := Y 0 (Classical.choice (nonempty_of_isProbabilityMeasure baseLaw) : JP)
  have hC : 0 ≤ C := (norm_nonneg (f η)).trans (h η).1
  refine continuous_iff_continuousAt.mpr fun k => ?_
  apply tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-r*t) * (C * C))
  · exact Eventually.of_forall fun q =>
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).aestronglyMeasurable.smul
        (((pathPairing_measurable_time hf hj q).comp continuous_real_toNNReal.measurable).aestronglyMeasurable)
  · refine Eventually.of_forall fun q => Eventually.of_forall fun t => ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left
      (norm_pathPairing_le hC (fun η => (h η).1) (fun η => (h η).2) q t.toNNReal) (Real.exp_pos _).le
  · exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).mul_const _
  · exact Eventually.of_forall fun t =>
      ((continuous_const : Continuous (fun _ : ℂ => Real.exp (-r*t))).smul
        (continuous_pathPairing_freq hf hj hC h t.toNNReal)).continuousAt

theorem ginInf_f1FrequencyContinuity : F1FrequencyContinuity fibreData :=
  ⟨ginInf_fibreFrequencyContinuity, continuous_fibrePathLaplace⟩


private theorem eq_by_complex_laplace {h g : ℝ≥0 → ℂ} (hh : Continuous h) (hg : Continuous g)
    {C : ℝ} (hC : ∀ t, ‖h t‖ ≤ C ∧ ‖g t‖ ≤ C)
    (he : ∀ n : ℕ, (∫ t in Ioi (0 : ℝ), Real.exp (-((2 : ℝ) + n) * t) • h t.toNNReal) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-((2 : ℝ) + n) * t) • g t.toNNReal) (t : ℝ≥0) :
    h t = g t := by
  let L (n : ℕ) (s : ℝ) := Real.exp (-((2 : ℝ) + n) * s)
  have hint (n : ℕ) (u : ℝ≥0 → ℂ) (hu : Continuous u) (hbd : ∀ t, ‖u t‖ ≤ C) :
      IntegrableOn (fun s : ℝ => L n s • u s.toNNReal) (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (show 0 < (2 : ℝ) + n by positivity)) 0).mul_const C).mono'
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        (hu.comp continuous_real_toNNReal)).aestronglyMeasurable
    · exact Eventually.of_forall fun s => by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hbd _) (Real.exp_pos _).le
  have hc (l : ℂ →L[ℝ] ℝ) (hl : ∀ z, ‖l z‖ ≤ ‖z‖) : l (h t) = l (g t) := by
    have hEq (n : ℕ) :
        (∫ s in Ioi (0 : ℝ), L n s * l (h s.toNNReal)) =
          ∫ s in Ioi (0 : ℝ), L n s * l (g s.toNNReal) := by
      have he' := congrArg l (he n)
      change l (∫ s in Ioi (0 : ℝ), L n s • h s.toNNReal) =
        l (∫ s in Ioi (0 : ℝ), L n s • g s.toNNReal) at he'
      rw [← l.integral_comp_comm (hint n h hh (fun s => (hC s).1)),
        ← l.integral_comp_comm (hint n g hg (fun s => (hC s).2))] at he'
      simpa only [map_smul, smul_eq_mul, L] using he'
    have h₁ : ContinuousOn (fun s : ℝ => l (h s.toNNReal)) (Ici 0) :=
      (l.continuous.comp (hh.comp continuous_real_toNNReal)).continuousOn
    have h₂ : ContinuousOn (fun s : ℝ => l (g s.toNNReal)) (Ici 0) :=
      (l.continuous.comp (hg.comp continuous_real_toNNReal)).continuousOn
    have heq := Ginibre.Dirichlet.ScalarLaplaceUniqueness.eqOn_of_laplace_eq_at_nat_add_two h₁ h₂
      (fun s _ => ⟨(hl _).trans (hC s.toNNReal).1, (hl _).trans (hC s.toNNReal).2⟩) hEq
    simpa using heq (show (t : ℝ) ∈ Ici (0 : ℝ) from t.2)
  exact Complex.ext (hc Complex.reCLM Complex.abs_re_le_norm) (hc Complex.imCLM Complex.abs_im_le_norm)

open private occLp commonLp tagLp tagLp_ae packLp packLp_ae inclC_ae splitInclC from Ginibre.Fluct.T2PartialFourierGraph
open private fibreEnergy_slots fibreTag tag_eq fibreSolve_unique from Ginibre.Fluct.T2FibreOperator
open private rePart imPart embed_parts inner_parts parts_complexify complexifyReal complexifyReal_apply
  from Ginibre.Dirichlet.BoundedResolventSpectrum

private theorem packGrad_inner (a b c d : ℂ) :
    inner ℂ (packGrad a b) (packGrad c d) =
      (inner ℝ a c + inner ℝ b d : ℝ) + Complex.I * (inner ℝ a d - inner ℝ b c : ℝ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Complex.inner, Complex.inner, Complex.inner, Complex.inner]
  apply Complex.ext <;>
    simp [packGrad, RCLike.inner_apply, Complex.mul_re, Complex.mul_im] <;> ring

private theorem packLp_inner {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (a b c d : Lp ℂ 2 m) :
    inner ℂ (packLp m (a,b)) (packLp m (c,d)) =
      (inner ℝ a c + inner ℝ b d : ℝ) + Complex.I * (inner ℝ a d - inner ℝ b c : ℝ) := by
  simp only [L2.inner_def]
  let ia := fun x => inner ℝ (a x) (c x)
  let ib := fun x => inner ℝ (b x) (d x)
  let ic := fun x => inner ℝ (a x) (d x)
  let id' := fun x => inner ℝ (b x) (c x)
  have hai : Integrable ia m := L2.integrable_inner _ _
  have hbi : Integrable ib m := L2.integrable_inner _ _
  have hci : Integrable ic m := L2.integrable_inner _ _
  have hdi : Integrable id' m := L2.integrable_inner _ _
  change _ = (((∫ x, ia x ∂m) + (∫ x, ib x ∂m) : ℝ) : ℂ) +
    Complex.I * (((∫ x, ic x ∂m) - (∫ x, id' x ∂m) : ℝ) : ℂ)
  rw [← integral_add hai hbi, ← integral_sub hci hdi]
  change _ = Complex.ofRealCLM (∫ x, (ia + ib) x ∂m) +
    Complex.I • Complex.ofRealCLM (∫ x, (ic - id') x ∂m)
  rw [← Complex.ofRealCLM.integral_comp_comm (hai.add hbi),
    ← Complex.ofRealCLM.integral_comp_comm (hci.sub hdi)]
  simp only [← integral_smul]
  have hs : Integrable (fun x => Complex.I • Complex.ofRealCLM ((ic - id') x)) m :=
    (Complex.ofRealCLM.integrable_comp (hci.sub hdi)).const_mul Complex.I
  rw [← integral_add (Complex.ofRealCLM.integrable_comp (hai.add hbi)) hs]
  apply integral_congr_ae
  filter_upwards [packLp_ae m a b, packLp_ae m c d] with x h₁ h₂
  rw [h₁, h₂, packGrad_inner]
  rfl

private theorem fibreIncl_inner (v u : CD) :
    inner ℂ (inclC v) (inclC u) =
      (inner ℝ (RF.incl v.ofLp.1) (RF.incl u.ofLp.1) +
        inner ℝ (RF.incl v.ofLp.2) (RF.incl u.ofLp.2) : ℝ) +
      Complex.I * (inner ℝ (RF.incl v.ofLp.1) (RF.incl u.ofLp.2) -
        inner ℝ (RF.incl v.ofLp.2) (RF.incl u.ofLp.1) : ℝ) := by
  rw [inner_parts]
  simp only [rePart, imPart, (splitInclC v).1, (splitInclC v).2, (splitInclC u).1, (splitInclC u).2]

private theorem fibreEnergy_zero (v u : CD) :
    fibreEnergy 0 v u = (RF.energy v.ofLp.1 u.ofLp.1 + RF.energy v.ofLp.2 u.ofLp.2 : ℝ) +
      Complex.I * (RF.energy v.ofLp.1 u.ofLp.2 - RF.energy v.ofLp.2 u.ofLp.1 : ℝ) := by
  have htag (w : CD) : fibreTag 0 w = -commonLp w := by
    rw [tag_eq]
    apply Lp.ext
    filter_upwards [tagLp_ae 0 w, packLp_ae ν (common w.ofLp.1) (common w.ofLp.2),
      Lp.coeFn_neg (commonLp w)] with η ht hc hn
    change (-commonLp w) η = _ at hn
    change commonLp w η = _ at hc
    rw [ht, hn, Pi.neg_apply, hc]
    have hs : freqShift 0 (valueC w η) = 0 := by ext i; fin_cases i <;> simp [freqShift]
    simp [tagC, hs]
  rw [fibreEnergy_slots, htag v, htag u, inner_neg_left, inner_neg_right, neg_neg]
  change (1 / 2 : ℂ) * (inner ℂ (packLp ν (common v.ofLp.1, common v.ofLp.2))
    (packLp ν (common u.ofLp.1, common u.ofLp.2)) +
    inner ℂ (packLp νs (occ v.ofLp.1, occ v.ofLp.2))
      (packLp νs (occ u.ofLp.1, occ u.ofLp.2))) = _
  rw [packLp_inner, packLp_inner]
  change _ = (Ginibre.Dyn.RelativeForm.energy v.ofLp.1 u.ofLp.1 +
    Ginibre.Dyn.RelativeForm.energy v.ofLp.2 u.ofLp.2 : ℝ) + Complex.I *
      (Ginibre.Dyn.RelativeForm.energy v.ofLp.1 u.ofLp.2 -
        Ginibre.Dyn.RelativeForm.energy v.ofLp.2 u.ofLp.1 : ℝ)
  simp only [Ginibre.Dyn.RelativeForm.energy, LinearMap.mk₂_apply, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_sub]
  push_cast
  ring

private theorem real_variational_flip {V D' : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [CompleteSpace D']
    (F : Ginibre.Dirichlet.ClosedForm V D') (r : ℝ) (hr : 0 < r) (f : V) (v : D') :
    r * inner ℝ (F.incl v) (F.incl (F.solve r hr f)) + F.energy v (F.solve r hr f) =
      inner ℝ (F.incl v) f := by
  rw [real_inner_comm (F.incl (F.solve r hr f)) (F.incl v),
    F.energy_symm v (F.solve r hr f), real_inner_comm f (F.incl v), add_comm]
  exact F.solve_spec r hr f v

/-- The resolvent at angular frequency zero is the complexification of the
literal ordinary relative resolvent used in D2c. -/
theorem fibreResolvent_zero (r : ℝ) (hr : 0 < r) :
    fibreData.resolvent 0 r hr = complexify ν (RF.resolvent r hr) := by
  ext1 f
  let x := RF.solve r hr (rePart ν f)
  let y := RF.solve r hr (imPart ν f)
  let u : CD := WithLp.toLp 2 (x,y)
  have h₁ (a : D) := real_variational_flip RF r hr (rePart ν f) a
  have h₂ (a : D) := real_variational_flip RF r hr (imPart ν f) a
  obtain ⟨v, ⟨hv, hvar⟩, huniq⟩ := fibreData_resolvent_spec 0 r hr f
  have he (a : CD) : (r : ℂ) * inner ℂ (inclC a) (inclC u) + fibreEnergy 0 a u =
      inner ℂ (inclC a) f := by
    rw [fibreIncl_inner, fibreEnergy_zero, inner_parts (m := ν) (inclC a) f]
    simp only [rePart, imPart, (splitInclC a).1, (splitInclC a).2, u]
    have hp₁ := h₁ a.ofLp.1
    have hp₂ := h₂ a.ofLp.2
    have hp₃ := h₂ a.ofLp.1
    have hp₄ := h₁ a.ofLp.2
    apply Complex.ext
    · simp [Complex.mul_re]
      simp only [rePart, imPart, WithLp.ofLp_fst, WithLp.ofLp_snd] at hp₁ hp₂
      dsimp only [x,y,rePart,imPart]
      linear_combination hp₁ + hp₂
    · simp [Complex.mul_im, Complex.mul_re]
      simp only [rePart, imPart, WithLp.ofLp_fst, WithLp.ofLp_snd] at hp₃ hp₄
      dsimp only [x,y,rePart,imPart]
      linear_combination hp₃ - hp₄
  have huv := (fibreSolve_unique 0 r hr f he).trans (fibreSolve_unique 0 r hr f hvar).symm
  rw [hv, ← huv]
  change inclC u = complexifyReal ν (RF.resolvent r hr) f
  rw [complexifyReal_apply]
  rfl


private theorem weighted_orbit_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℝ≥0 → V} (hp : Continuous p) {C : ℝ} (hb : ∀ t, ‖p t‖ ≤ C)
    (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => Real.exp (-r*t) • p t.toNNReal) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).mul_const C).mono'
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (hp.comp continuous_real_toNNReal)).aestronglyMeasurable
  · exact Eventually.of_forall fun t => by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le

private theorem laplace_fibre_inner (k : ℂ) (r : ℝ) (hr : 0 < r) (f j : CV) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-r*t) • inner ℂ f (fibreData.semigroup k t.toNNReal j)) =
      inner ℂ f (fibreData.resolvent k r hr j) := by
  let l : CV →L[ℝ] ℂ := (innerSL ℂ f).restrictScalars ℝ
  have hcont := ginInf_fibrePin.2.2.2.2.1 k j
  have hnorm := fun t => ginInf_fibrePin.2.2.2.1 k t j
  have hi := weighted_orbit_integrable hcont hnorm r hr
  rw [ginInf_fibrePin.2.2.2.2.2 k r hr j]
  change _ = l (∫ t in Ioi (0 : ℝ), Real.exp (-r*t) • fibreData.semigroup k t.toNNReal j)
  rw [← l.integral_comp_comm hi]
  simp only [map_smul]
  rfl

section ComplexOrbit
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] (m : Measure Ω) (F : ClosedForm (Lp ℝ 2 m) H)

private theorem ordinaryComplexOrbit (t : ℝ≥0) (j : (Lp ℂ 2 m)) :
    complexify m (F.semigroup t) j =
      embed m (F.semigroup t (rePart m j)) +
        Complex.I • embed m (F.semigroup t (imPart m j)) := rfl

private theorem continuous_ordinaryComplexOrbit (j : (Lp ℂ 2 m)) :
    Continuous (fun t => complexify m (F.semigroup t) j) := by
  simp only [ordinaryComplexOrbit m F]
  exact ((embed m).continuous.comp (F.semigroup_continuous _)).add
    ((continuous_const : Continuous (fun _ : ℝ≥0 => Complex.I)).smul
      ((embed m).continuous.comp (F.semigroup_continuous _)))

private theorem norm_ordinaryComplexOrbit (j : (Lp ℂ 2 m)) (t : ℝ≥0) :
    ‖complexify m (F.semigroup t) j‖ ≤ ‖j‖ :=
  ((complexify m (F.semigroup t)).le_opNorm j).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Ginibre.Dirichlet.BoundedResolventSpectrum.norm_complexify_le
      m (F.semigroup t) (F.semigroup_opNorm_le t)))

private theorem laplace_ordinaryComplex (r : ℝ) (hr : 0 < r) (j : (Lp ℂ 2 m)) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-r*t) • complexify m (F.semigroup t.toNNReal) j) =
      complexify m (F.resolvent r hr) j := by
  let A : Lp ℝ 2 m →L[ℝ] (Lp ℂ 2 m) := embed m
  let B : Lp ℝ 2 m →L[ℝ] (Lp ℂ 2 m) := Complex.I • A
  let s (g : Lp ℝ 2 m) (t : ℝ) := Real.exp (-r*t) • F.semigroup t.toNNReal g
  have h₁ := F.integrableOn_laplace_semigroup hr (rePart m j)
  have h₂ := F.integrableOn_laplace_semigroup hr (imPart m j)
  have he (t : ℝ) :
      Real.exp (-r*t) • complexify m (F.semigroup t.toNNReal) j =
        A (s (rePart m j) t) + B (s (imPart m j) t) := by
    rw [ordinaryComplexOrbit m F, smul_add]
    change Real.exp (-r*t) • A (F.semigroup t.toNNReal (rePart m j)) +
      Real.exp (-r*t) • B (F.semigroup t.toNNReal (imPart m j)) = _
    rw [← A.map_smul, ← B.map_smul]
  simp_rw [he]
  rw [integral_add (A.integrable_comp h₁) (B.integrable_comp h₂),
    A.integral_comp_comm h₁, B.integral_comp_comm h₂]
  change A _ + B _ = complexifyReal m (F.resolvent r hr) j
  simp only [F.laplace_semigroup hr, complexifyReal_apply]
  rfl

end ComplexOrbit

/-- The zero-frequency semigroup is exactly the ordinary D2c semigroup. -/
theorem fibreSemigroup_zero (t : ℝ≥0) :
    fibreData.semigroup 0 t = complexify ν (RF.semigroup t) := by
  ext1 j
  apply ext_inner_left ℂ
  intro f
  let h (s : ℝ≥0) := inner ℂ f (fibreData.semigroup 0 s j)
  let g (s : ℝ≥0) := inner ℂ f (complexify ν (RF.semigroup s) j)
  have hc : Continuous g := continuous_const.inner (continuous_ordinaryComplexOrbit ν RF j)
  have hb s : ‖h s‖ ≤ ‖f‖ * ‖j‖ ∧ ‖g s‖ ≤ ‖f‖ * ‖j‖ :=
    ⟨(norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (ginInf_fibrePin.2.2.2.1 0 s j) (norm_nonneg _)),
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_ordinaryComplexOrbit ν RF j s)
        (norm_nonneg _))⟩
  have he (r : ℝ) (hr : 0 < r) :
      (∫ s in Ioi (0 : ℝ), Real.exp (-r*s) • h s.toNNReal) =
        ∫ s in Ioi (0 : ℝ), Real.exp (-r*s) • g s.toNNReal := by
    let l : CV →L[ℝ] ℂ := (innerSL ℂ f).restrictScalars ℝ
    have hi := weighted_orbit_integrable (continuous_ordinaryComplexOrbit ν RF j)
      (norm_ordinaryComplexOrbit ν RF j) r hr
    have ho := congrArg l (laplace_ordinaryComplex ν RF r hr j)
    rw [← l.integral_comp_comm hi] at ho
    simp only [map_smul] at ho
    change _ = _ at ho
    rw [show _ = inner ℂ f (fibreData.resolvent 0 r hr j) from laplace_fibre_inner 0 r hr f j,
      fibreResolvent_zero]
    exact ho.symm
  exact eq_by_complex_laplace (continuous_const.inner (ginInf_fibrePin.2.2.2.2.1 0 j))
    hc hb (fun n => he (2+n) (by positivity)) t


private theorem pathIntegrand_integrable {f j : Conf → ℂ} (hf : Measurable f) (hj : Measurable j)
    {C B : ℝ} (hC : 0 ≤ C) (hfC : ∀ η, ‖f η‖ ≤ C) (hjB : ∀ η, ‖j η‖ ≤ B)
    (k : ℂ) (t : ℝ≥0) :
    Integrable (pathIntegrand f j k t) baseLaw :=
  (integrable_const (C * B)).mono' (pathIntegrand_measurable hf hj k t).aestronglyMeasurable
    (.of_forall (pathIntegrand_bound hC hfC hjB k t))

private theorem continuous_pathPairing_bcontinuous {f : Conf → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ η, ‖f η‖ ≤ C) (j : BoundedContinuousFunction Conf ℂ) (k : ℂ) :
    Continuous (fibrePathPairing f j k) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C * ‖j‖)
  · exact .of_forall fun s =>
      (pathIntegrand_measurable hf j.continuous.measurable k s).aestronglyMeasurable
  · exact .of_forall fun s =>
      .of_forall (pathIntegrand_bound hC hfC j.norm_coe_le_norm k s)
  · exact integrable_const _
  · exact .of_forall fun w => ((continuous_const.mul
      ((continuous_phase_right k).comp (continuous_disp w))).mul
        (j.continuous.comp w.continuous.snd)).continuousAt

/-- On real inputs the zero-frequency fibre has the very rows named by dD2c. -/
theorem fibreSemigroup_zero_environmentRows (t : ℝ≥0) (j : Lp ℝ 2 ν) :
    ∀ᵐ η ∂ν, fibreData.semigroup 0 t (embed ν j) η =
      (ClosedForm.act (Ginibre.Dyn.RelativeDomainProjection.K t) j η : ℂ) := by
  rw [fibreSemigroup_zero, Ginibre.Dirichlet.BoundedResolventSpectrum.complexify_embed]
  have h := Ginibre.Dyn.EnvironmentRowIdentification.kernelRepresents t j
  filter_upwards [h, Complex.ofRealCLM.coeFn_compLpL (RF.semigroup t j)] with η hη he
  change (embed ν (RF.semigroup t j)) η = Complex.ofRealCLM (ClosedForm.act _ j η)
  exact he.trans (congrArg Complex.ofRealCLM hη)


private theorem Y_measurePreserving (t : ℝ≥0) : MeasurePreserving (Y t) baseLaw ν :=
  ⟨measurable_Y t, Ginibre.Dyn.RootedEndpoints.ginInf_rootLaw.2.2.1 t⟩

private theorem pathPairing_dist_le {f j g : Conf → ℂ} (hf : Measurable f) (hj : Measurable j)
    (hg : Measurable g) {C B G : ℝ} (hC : 0 ≤ C) (hfC : ∀ η, ‖f η‖ ≤ C)
    (hjB : ∀ η, ‖j η‖ ≤ B) (hgG : ∀ η, ‖g η‖ ≤ G) (k : ℂ) (t : ℝ≥0) :
    dist (fibrePathPairing f j k t) (fibrePathPairing f g k t) ≤
      C * ∫ η, ‖j η - g η‖ ∂ν := by
  have hi : Integrable (fun η => ‖j η - g η‖) ν :=
    (integrable_const (B + G)).mono' (hj.sub hg).norm.aestronglyMeasurable
      (.of_forall fun η => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
          (norm_sub_le (j η) (g η)).trans (add_le_add (hjB η) (hgG η)))
  have hY := Y_measurePreserving t
  have hnorm : Integrable (fun w => ‖j (Y t w) - g (Y t w)‖) baseLaw :=
    hY.integrable_comp hi.aestronglyMeasurable |>.mpr hi
  rw [dist_eq_norm, fibrePathPairing, fibrePathPairing,
    ← integral_sub (pathIntegrand_integrable hf hj hC hfC hjB k t)
      (pathIntegrand_integrable hf hg hC hfC hgG k t)]
  calc
    _ ≤ ∫ w, C * ‖j (Y t w) - g (Y t w)‖ ∂baseLaw :=
      norm_integral_le_of_norm_le (hnorm.const_mul C) (.of_forall fun w => by
        rw [pathIntegrand, pathIntegrand, ← mul_sub]
        simp only [norm_mul, norm_star, phase_norm, mul_one]
        exact mul_le_mul_of_nonneg_right (hfC _) (norm_nonneg _))
    _ = _ := by
      rw [integral_const_mul]
      have hInt : (∫ w : JP, ‖j (Y t w) - g (Y t w)‖ ∂baseLaw) =
          ∫ η, ‖j η - g η‖ ∂ν :=
        by rw [← hY.map_eq, integral_map hY.measurable.aemeasurable
          (show Measurable (fun η => ‖j η - g η‖) from (hj.sub hg).norm).aestronglyMeasurable]
      exact congrArg (fun z : ℝ => C*z) hInt

/-- The rooted pairing remains continuous in time for bounded Borel tests.
Approximation in Palm (L^1) transfers uniformly by the exact time marginals. -/
theorem continuous_fibrePathPairing_time (f j : Conf → ℂ) (hf : Measurable f) (hj : Measurable j)
    (hb : ∃ C : ℝ, ∀ η, ‖f η‖ ≤ C ∧ ‖j η‖ ≤ C) (k : ℂ) :
    Continuous (fibrePathPairing f j k) := by
  obtain ⟨C, h⟩ := hb
  let η : Conf := Classical.choice (nonempty_of_isProbabilityMeasure ν)
  have hC : 0 ≤ C := (norm_nonneg (f η)).trans (h η).1
  have hint : Integrable j ν :=
    (integrable_const C).mono' hj.aestronglyMeasurable (.of_forall fun η => (h η).2)
  apply continuous_of_uniform_approx_of_continuous
  intro U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hU
  have hc : 0 < C + 1 := by linarith
  obtain ⟨g, hg, _⟩ := hint.exists_boundedContinuous_integral_sub_le (div_pos hε hc)
  refine ⟨fibrePathPairing f g k, continuous_pathPairing_bcontinuous hf hC (fun η => (h η).1) g k,
    fun t => hsub ?_⟩
  refine (pathPairing_dist_le hf hj g.continuous.measurable hC (fun η => (h η).1)
    (fun η => (h η).2) g.norm_coe_le_norm k t).trans_lt ?_
  exact (mul_le_mul_of_nonneg_left hg hC).trans_lt (by
    rw [← mul_div_assoc, div_lt_iff₀ hc]
    nlinarith)


/-- The physical and variational Laplace pairings at rates sufficient for the
time identification. -/
private def PhysicalLaplaceComparison : Prop :=
  ∀ (n : ℕ) (f j : Conf → ℂ) (hf : MemLp f 2 ν) (hj : MemLp j 2 ν),
    Measurable f → Measurable j → (∃ C : ℝ, ∀ η, ‖f η‖ ≤ C ∧ ‖j η‖ ≤ C) →
    ∀ ξ : ℂ,
      (∫ t in Ioi (0 : ℝ), Real.exp (-((2 : ℝ) + n)*t) • fibrePathPairing f j (angular ξ) t.toNNReal) =
        inner ℂ (hf.toLp f) (fibreData.resolvent (angular ξ) ((2 : ℝ) + n)
          (by positivity) (hj.toLp j))

private local instance : tag.IsAddHaarMeasure :=
  Measure.IsAddHaarMeasure.smul volume
    (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 / Real.pi)))
    ENNReal.ofReal_ne_top

private theorem angular_right_inv (k : ℂ) : angular ((2 * Real.pi)⁻¹ • k) = k := by
  rw [angular, smul_smul, mul_inv_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_smul]

private theorem pairing_of_laplace (hcmp : PhysicalLaplaceComparison)
    (k : ℂ) (t : ℝ≥0) (f j : Conf → ℂ) (hf : MemLp f 2 ν) (hj : MemLp j 2 ν)
    (hfM : Measurable f) (hjM : Measurable j)
    (hbd : ∃ C : ℝ, ∀ η, ‖f η‖ ≤ C ∧ ‖j η‖ ≤ C) :
    fibrePathPairing f j k t = inner ℂ (hf.toLp f) (fibreData.semigroup k t (hj.toLp j)) := by
  let h := fibrePathPairing f j k
  let g := fun s => inner ℂ (hf.toLp f) (fibreData.semigroup k s (hj.toLp j))
  have htc := continuous_fibrePathPairing_time f j hfM hjM hbd k
  have hgc : Continuous g := continuous_const.inner (ginInf_fibrePin.2.2.2.2.1 k _)
  obtain ⟨C, hC⟩ := hbd
  let η : Conf := Classical.choice (nonempty_of_isProbabilityMeasure ν)
  have hn : 0 ≤ C := (norm_nonneg (f η)).trans (hC η).1
  have hconst (s : ℝ≥0) : ‖h s‖ ≤ max (C*C) (‖hf.toLp f‖*‖hj.toLp j‖) ∧
      ‖g s‖ ≤ max (C*C) (‖hf.toLp f‖*‖hj.toLp j‖) := by
    refine ⟨(norm_pathPairing_le hn (fun η => (hC η).1) (fun η => (hC η).2) k s).trans
      (le_max_left _ _), ?_⟩
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (ginInf_fibrePin.2.2.2.1 k s _) (norm_nonneg _)).trans
        (le_max_right _ _))
  apply eq_by_complex_laplace htc hgc hconst _ t
  intro n
  let r : ℝ := 2 + n
  have hr : 0 < r := by dsimp [r]; positivity
  have hk := hcmp n f j hf hj hfM hjM ⟨C,hC⟩ ((2 * Real.pi)⁻¹ • k)
  change (∫ s in Ioi (0 : ℝ), Real.exp (-r*s) •
      fibrePathPairing f j (angular ((2 * Real.pi)⁻¹ • k)) s.toNNReal) = _ at hk
  rw [angular_right_inv] at hk
  exact hk.trans (laplace_fibre_inner k r hr (hf.toLp f) (hj.toLp j)).symm


open Ginibre.Fluct.Palm (orthogonalPullback orthogonalPullback_value
  orthogonalPullback_commonDer orthogonalPullback_occDer)
open private orthogonalPullback_inverse markedPreserving from Ginibre.Fluct.PalmReflectionDensity
open GinibreLimit.Invariance (mapConf)
open GinibrePalmRot (confIsoEquiv markedIsoEquiv measurePreserving_mapConf_palmLaw)

private theorem palmPreserving (L : ℂ ≃ₗᵢ[ℝ] ℂ) :
    MeasurePreserving (confIsoEquiv L.toIsometryEquiv) ν ν :=
  measurePreserving_mapConf_palmLaw L.toIsometryEquiv L.map_zero

private def pullbackCD (L : ℂ ≃ₗᵢ[ℝ] ℂ) (u : CD) : CD :=
  WithLp.toLp 2 (orthogonalPullback L u.ofLp.1, orthogonalPullback L u.ofLp.2)

private theorem pullbackCD_surjective (L : ℂ ≃ₗᵢ[ℝ] ℂ) : Function.Surjective (pullbackCD L) := by
  intro u
  refine ⟨pullbackCD L.symm u, ?_⟩
  apply (WithLp.equiv 2 (D × D)).injective
  exact Prod.ext (orthogonalPullback_inverse L u.ofLp.1)
    (orthogonalPullback_inverse L u.ofLp.2)

private theorem pullbackValue_ae (L : ℂ ≃ₗᵢ[ℝ] ℂ) (u : CD) :
    valueC (pullbackCD L u) =ᵐ[ν] fun η => valueC u (mapConf L.toIsometryEquiv η) := by
  filter_upwards [orthogonalPullback_value L u.ofLp.1, orthogonalPullback_value L u.ofLp.2]
    with η h₁ h₂
  change RF.incl (orthogonalPullback L u.ofLp.1) η = _ at h₁
  change RF.incl (orthogonalPullback L u.ofLp.2) η = _ at h₂
  unfold valueC pullbackCD
  simp only [h₁, h₂]

private theorem tagC_parts (k : ℂ) (u : CD) (η : Conf) :
    tagC k u η =
      packGrad ((-RF.incl u.ofLp.2 η) • k - common u.ofLp.1 η)
        ((RF.incl u.ofLp.1 η) • k - common u.ofLp.2 η) := by
  ext i
  fin_cases i <;> apply Complex.ext <;>
    simp [tagC, valueC, packGrad, freqShift, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im] <;> ring

private theorem inner_packGrad_pullback (L : ℂ ≃ₗᵢ[ℝ] ℂ) (a b c d : ℂ) :
    inner ℂ (packGrad (L a) (L b)) (packGrad (L c) (L d)) =
      inner ℂ (packGrad a b) (packGrad c d) := by
  rw [packGrad_inner, packGrad_inner]
  simp only [L.inner_map_map]

set_option maxHeartbeats 1000000 in
private theorem fibreTag_pullback_inner (L : ℂ ≃ₗᵢ[ℝ] ℂ) (k : ℂ) (v u : CD) :
    (fun η => inner ℂ (tagC (L.symm k) (pullbackCD L v) η) (tagC (L.symm k) (pullbackCD L u) η))
      =ᵐ[ν] fun η => inner ℂ (tagC k v (mapConf L.toIsometryEquiv η))
        (tagC k u (mapConf L.toIsometryEquiv η)) := by
  filter_upwards [orthogonalPullback_value L v.ofLp.1, orthogonalPullback_value L v.ofLp.2,
    orthogonalPullback_commonDer L v.ofLp.1, orthogonalPullback_commonDer L v.ofLp.2,
    orthogonalPullback_value L u.ofLp.1, orthogonalPullback_value L u.ofLp.2,
    orthogonalPullback_commonDer L u.ofLp.1, orthogonalPullback_commonDer L u.ofLp.2]
    with η hv₁ hv₂ hdv₁ hdv₂ hu₁ hu₂ hdu₁ hdu₂
  change RF.incl (orthogonalPullback L v.ofLp.1) η = _ at hv₁
  change RF.incl (orthogonalPullback L v.ofLp.2) η = _ at hv₂
  change RF.incl (orthogonalPullback L u.ofLp.1) η = _ at hu₁
  change RF.incl (orthogonalPullback L u.ofLp.2) η = _ at hu₂
  simp only [tagC_parts, pullbackCD, hv₁, hv₂, hu₁, hu₂, hdv₁, hdv₂, hdu₁, hdu₂,
    ← map_smul, ← map_sub]
  apply inner_packGrad_pullback

private theorem fibreOccurrence_pullback_inner (L : ℂ ≃ₗᵢ[ℝ] ℂ) (v u : CD) :
    (fun p => inner ℂ (occC (pullbackCD L v) p) (occC (pullbackCD L u) p))
      =ᵐ[νs] fun p => inner ℂ (occC v (markedIsoEquiv L.toIsometryEquiv p))
        (occC u (markedIsoEquiv L.toIsometryEquiv p)) := by
  filter_upwards [orthogonalPullback_occDer L v.ofLp.1, orthogonalPullback_occDer L v.ofLp.2,
    orthogonalPullback_occDer L u.ofLp.1, orthogonalPullback_occDer L u.ofLp.2]
    with p hv₁ hv₂ hu₁ hu₂
  simp only [occC, pullbackCD, WithLp.ofLp_toLp, hv₁, hv₂, hu₁, hu₂, inner_packGrad_pullback]

private theorem fibreEnergy_pullback (L : ℂ ≃ₗᵢ[ℝ] ℂ) (k : ℂ) (v u : CD) :
    fibreEnergy (L.symm k) (pullbackCD L v) (pullbackCD L u) = fibreEnergy k v u := by
  unfold fibreEnergy
  have ht := (integral_congr_ae (fibreTag_pullback_inner L k v u)).trans
    ((palmPreserving L).integral_comp' (fun η => inner ℂ (tagC k v η) (tagC k u η)))
  have ho := (integral_congr_ae (fibreOccurrence_pullback_inner L v u)).trans
    ((markedPreserving L).integral_comp' (fun p => inner ℂ (occC v p) (occC u p)))
  rw [ht, ho]

private theorem pullbackIncl_ae (L : ℂ ≃ₗᵢ[ℝ] ℂ) (u : CD) :
    ⇑(inclC (pullbackCD L u)) =ᵐ[ν] fun η => inclC u (mapConf L.toIsometryEquiv η) := by
  let h := measurePreserving_mapConf_palmLaw L.toIsometryEquiv L.map_zero
  exact (inclC_ae _).trans ((pullbackValue_ae L u).trans
    (h.quasiMeasurePreserving.ae_eq_comp (inclC_ae u).symm))

private theorem incl_inner_pullback (L : ℂ ≃ₗᵢ[ℝ] ℂ) (v u : CD) :
    inner ℂ (inclC (pullbackCD L v)) (inclC (pullbackCD L u)) = inner ℂ (inclC v) (inclC u) := by
  simp only [L2.inner_def]
  refine (integral_congr_ae ?_).trans
    ((palmPreserving L).integral_comp' (fun η => inner ℂ (inclC v η) (inclC u η)))
  filter_upwards [pullbackIncl_ae L v, pullbackIncl_ae L u] with η h₁ h₂
  rw [h₁, h₂, GinibrePalmRot.confIsoEquiv_apply]

private theorem incl_inner_one_pullback (L : ℂ ≃ₗᵢ[ℝ] ℂ) (v : CD) :
    inner ℂ (inclC (pullbackCD L v)) oneC = inner ℂ (inclC v) oneC := by
  simp only [L2.inner_def]
  let h := palmPreserving L
  refine (integral_congr_ae ?_).trans (h.integral_comp' (fun η => inner ℂ (inclC v η) (oneC η)))
  have hone : ⇑oneC =ᵐ[ν] (fun _ : Conf => (1 : ℂ)) := Lp.coeFn_const 2 ν 1
  filter_upwards [pullbackIncl_ae L v, hone, h.quasiMeasurePreserving.ae_eq_comp hone] with η h₁ h₂ h₃
  change oneC (confIsoEquiv L.toIsometryEquiv η) = 1 at h₃
  rw [h₁, h₂, h₃, GinibrePalmRot.confIsoEquiv_apply]

private theorem fibreResolvent_one_pullback (L : ℂ ≃ₗᵢ[ℝ] ℂ) (k : ℂ) (r : ℝ) (hr : 0 < r) :
    inner ℂ oneC (fibreData.resolvent (L.symm k) r hr oneC) =
      inner ℂ oneC (fibreData.resolvent k r hr oneC) := by
  obtain ⟨u, ⟨hu, hvar⟩, _⟩ := fibreData_resolvent_spec k r hr oneC
  obtain ⟨u', ⟨hu', hvar'⟩, _⟩ := fibreData_resolvent_spec (L.symm k) r hr oneC
  have hp (v' : CD) :
      (r : ℂ) * inner ℂ (inclC v') (inclC (pullbackCD L u)) +
        fibreEnergy (L.symm k) v' (pullbackCD L u) = inner ℂ (inclC v') oneC := by
    obtain ⟨v, rfl⟩ := pullbackCD_surjective L v'
    rw [incl_inner_pullback, fibreEnergy_pullback, incl_inner_one_pullback]
    exact hvar v
  have huv := (fibreSolve_unique _ _ hr oneC hvar').trans (fibreSolve_unique _ _ hr oneC hp).symm
  rw [hu, hu', huv]
  rw [← inner_conj_symm oneC (inclC (pullbackCD L u)),
    ← inner_conj_symm oneC (inclC u), incl_inner_one_pullback]

/-- Rotating the frequency preserves the scalar semigroup pairing at the
constant function. This is the analytic rotation identity on the actual fibres. -/
theorem fibreSemigroup_one_pullback (L : ℂ ≃ₗᵢ[ℝ] ℂ) (k : ℂ) (t : ℝ≥0) :
    inner ℂ oneC (fibreData.semigroup (L.symm k) t oneC) =
      inner ℂ oneC (fibreData.semigroup k t oneC) := by
  let h (s : ℝ≥0) := inner ℂ oneC (fibreData.semigroup (L.symm k) s oneC)
  let g (s : ℝ≥0) := inner ℂ oneC (fibreData.semigroup k s oneC)
  have hh : Continuous h := continuous_const.inner (ginInf_fibrePin.2.2.2.2.1 _ _)
  have hg : Continuous g := continuous_const.inner (ginInf_fibrePin.2.2.2.2.1 _ _)
  have hb s : ‖h s‖ ≤ ‖oneC‖ * ‖oneC‖ ∧ ‖g s‖ ≤ ‖oneC‖ * ‖oneC‖ :=
    ⟨(norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (ginInf_fibrePin.2.2.2.1 _ s _) (norm_nonneg _)),
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (ginInf_fibrePin.2.2.2.1 _ s _) (norm_nonneg _))⟩
  apply eq_by_complex_laplace hh hg hb _ t
  intro n
  let r : ℝ := 2 + n
  have hr : 0 < r := by dsimp [r]; positivity
  exact (laplace_fibre_inner _ r hr oneC oneC).trans
    ((fibreResolvent_one_pullback L k r hr).trans (laplace_fibre_inner _ r hr oneC oneC).symm)


private def tiltedRow (k : ℂ) (t : ℝ≥0) (j : Conf → ℂ) (η : Conf) : ℂ :=
  ∫ w, phase k (disp t w) * j (Y t w) ∂rootKernel η

private theorem tiltedRow_integrand_measurable (k : ℂ) (t : ℝ≥0) {j : Conf → ℂ} (hj : Measurable j) :
    Measurable (fun w => phase k (disp t w) * j (Y t w)) :=
  ((continuous_phase_right k).measurable.comp (measurable_disp t)).mul (hj.comp (measurable_Y t))

private theorem tiltedRow_measurable (k : ℂ) (t : ℝ≥0) {j : Conf → ℂ} (hj : Measurable j) :
    Measurable (tiltedRow k t j) :=
  (tiltedRow_integrand_measurable k t hj).stronglyMeasurable.integral_kernel.measurable

private theorem tiltedRow_bound (k : ℂ) (t : ℝ≥0) {j : Conf → ℂ} {C : ℝ}
    (hC : ∀ η, ‖j η‖ ≤ C) (η : Conf) : ‖tiltedRow k t j η‖ ≤ C := by
  unfold tiltedRow
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := rootKernel η)
      (.of_forall fun w => by simpa only [norm_mul, phase_norm, one_mul] using hC (Y t w)))

private theorem fibreRow_disintegrate (k : ℂ) (t : ℝ≥0) {f j : Conf → ℂ} (hf : Measurable f)
    (hj : Measurable j) (hb : ∃ C : ℝ, ∀ η, ‖f η‖ ≤ C ∧ ‖j η‖ ≤ C) :
    fibrePathPairing f j k t = ∫ η, star (f η) * tiltedRow k t j η ∂ν := by
  let g (p : Conf × JP) := star (f p.1) * (phase k (disp t p.2) * j (Y t p.2))
  have hg : Measurable g := (Complex.continuous_conj.measurable.comp (hf.comp measurable_fst)).mul
    ((tiltedRow_integrand_measurable k t hj).comp measurable_snd)
  have hmap := Ginibre.Dyn.RootedCondKernel.map_Y0_id_eq_compProd
    Ginibre.Dyn.RootedCondKernel.ginInf_rootedCondKernel
  change baseLaw.map (fun w => (Y 0 w, w)) = ν ⊗ₘ rootKernel at hmap
  obtain ⟨C, hC⟩ := hb
  let η : Conf := Classical.choice (nonempty_of_isProbabilityMeasure ν)
  have hn : 0 ≤ C := (norm_nonneg (f η)).trans (hC η).1
  have hi : Integrable g (ν ⊗ₘ rootKernel) :=
    (integrable_const (C * C)).mono' hg.aestronglyMeasurable (.of_forall fun p => by
      simp only [g, norm_mul, norm_star, phase_norm, one_mul]
      exact mul_le_mul (hC p.1).1 (hC (Y t p.2)).2 (norm_nonneg _) hn)
  calc
    fibrePathPairing f j k t = ∫ w, g (Y 0 w,w) ∂baseLaw := by
      apply integral_congr_ae
      exact .of_forall fun _ => mul_assoc _ _ _
    _ = ∫ p, g p ∂(ν ⊗ₘ rootKernel) := by
      have hm : Measurable (fun w : JP => (Y 0 w, w)) :=
        (measurable_Y 0).prodMk measurable_id
      rw [← hmap, integral_map hm.aemeasurable hg.aestronglyMeasurable]
    _ = _ := by
      rw [Measure.integral_compProd hi]
      apply integral_congr_ae
      exact .of_forall fun η => (integral_const_mul (star (f η)) _).trans rfl

private theorem row_of_pairings (k : ℂ) (t : ℝ≥0) (j : Conf → ℂ) (hj : MemLp j 2 ν)
    (hjM : Measurable j) (hjb : ∃ C : ℝ, ∀ η, ‖j η‖ ≤ C)
    (h : ∀ (f : Conf → ℂ) (hf : MemLp f 2 ν), Measurable f →
      (∃ C : ℝ, ∀ η, ‖f η‖ ≤ C ∧ ‖j η‖ ≤ C) →
      fibrePathPairing f j k t = inner ℂ (hf.toLp f) (fibreData.semigroup k t (hj.toLp j))) :
    ∀ᵐ η ∂ν, fibreData.semigroup k t (hj.toLp j) η = tiltedRow k t j η := by
  let y := fibreData.semigroup k t (hj.toLp j)
  obtain ⟨C, hC⟩ := hjb
  let η : Conf := Classical.choice (nonempty_of_isProbabilityMeasure ν)
  have hCn : 0 ≤ C := (norm_nonneg (j η)).trans (hC η)
  have hi : Integrable (tiltedRow k t j) ν :=
    (integrable_const C).mono' (tiltedRow_measurable k t hjM).aestronglyMeasurable
      (.of_forall (tiltedRow_bound k t hC))
  have hy : Integrable (⇑y) ν := (Lp.memLp y).integrable (by norm_num)
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hy hi
  intro s hs _
  let f : Conf → ℂ := s.indicator 1
  have hfM : Measurable f := measurable_const.indicator hs
  have hf : MemLp f 2 ν := (memLp_const (1 : ℂ)).indicator hs
  have hfbd η : ‖f η‖ ≤ (1 : ℝ) := by
    by_cases he : η ∈ s
    · simp [f, indicator_of_mem he]
    · simp [f, indicator_of_notMem he]
  have hb : ∃ B : ℝ, ∀ η, ‖f η‖ ≤ B ∧ ‖j η‖ ≤ B :=
    ⟨max 1 C, fun η => ⟨(hfbd η).trans (le_max_left _ _), (hC η).trans (le_max_right _ _)⟩⟩
  have hpair := (h f hf hfM hb).symm.trans (fibreRow_disintegrate k t hfM hjM hb)
  rw [L2.inner_def] at hpair
  change (∫ η, inner ℂ (hf.toLp f η) (y η) ∂ν) =
    ∫ η, star (f η) * tiltedRow k t j η ∂ν at hpair
  have hLeft : (fun η => inner ℂ (hf.toLp f η) (y η)) =ᵐ[ν] s.indicator y := by
    filter_upwards [hf.coeFn_toLp] with η he
    rw [he, RCLike.inner_apply]
    by_cases hη : η ∈ s
    · simp [f, indicator_of_mem hη]
    · simp [f, indicator_of_notMem hη]
  have hRight : (fun η => star (f η) * tiltedRow k t j η) =ᵐ[ν] s.indicator (tiltedRow k t j) := by
    exact .of_forall fun η => by
      by_cases hη : η ∈ s
      · simp [f, indicator_of_mem hη]
      · simp [f, indicator_of_notMem hη]
  rw [integral_congr_ae hLeft, integral_congr_ae hRight, integral_indicator hs, integral_indicator hs] at hpair
  exact hpair

private theorem everyFrequency_of_laplace (hcmp : PhysicalLaplaceComparison) :
    F1EveryFrequency fibreData := by
  refine ⟨fibreSemigroup_zero, ?_, ?_⟩
  · intro k t j hj hjM hjB
    exact row_of_pairings k t j hj hjM hjB
      (fun f hf hfM hb => pairing_of_laplace hcmp k t f j hf hj hfM hjM hb)
  · exact pairing_of_laplace hcmp


private theorem radial_of_laplace (hcmp : PhysicalLaplaceComparison) : F1Radial := by
  intro a t
  let L := rotation a
  let μ := baseLaw.map (disp t)
  let n : Measure ℂ := μ.map L
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (measurable_disp t).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure n := (Measure.isProbabilityMeasure_map_iff L.continuous.measurable.aemeasurable).2 inferInstance
  change n = μ
  apply Measure.ext_of_charFun
  funext k
  have hmeas (b : ℂ) : Continuous (fun z : ℂ => Complex.exp ((inner ℝ z b : ℝ) * Complex.I)) :=
    (continuous_phase_right b).congr fun z => by
      rw [phase, real_inner_comm z b]
  have hchar (b : ℂ) :
      MeasureTheory.charFun μ b = fibrePathPairing (fun _ => 1) (fun _ => 1) b t := by
    rw [MeasureTheory.charFun_apply, integral_map (measurable_disp t).aemeasurable
      (hmeas b).aestronglyMeasurable]
    apply integral_congr_ae
    exact .of_forall fun w => by
      change Complex.exp ((inner ℝ (disp t w) b : ℝ) * Complex.I) = pathIntegrand _ _ _ _ _
      simp [pathIntegrand, phase, real_inner_comm b (disp t w)]
  have hrot : MeasureTheory.charFun n k = MeasureTheory.charFun μ (L.symm k) := by
    rw [MeasureTheory.charFun_apply, MeasureTheory.charFun_apply,
      integral_map L.continuous.measurable.aemeasurable (hmeas k).aestronglyMeasurable]
    apply integral_congr_ae
    exact .of_forall fun z => by
      change Complex.exp ((inner ℝ (L z) k : ℝ) * Complex.I) =
        Complex.exp ((inner ℝ z (L.symm k) : ℝ) * Complex.I)
      have he : inner ℝ (L z) k = inner ℝ z (L.symm k) :=
        (congrArg (inner ℝ (L z)) (L.apply_symm_apply k).symm).trans (L.inner_map_map _ _)
      rw [he]
  have h (b : ℂ) :
      fibrePathPairing (fun _ => 1) (fun _ => 1) b t =
        inner ℂ oneC (fibreData.semigroup b t oneC) := by
    let hone : MemLp (fun _ : Conf => (1 : ℂ)) 2 ν := memLp_const _
    have he : hone.toLp _ = oneC := Lp.ext
      (hone.coeFn_toLp.trans (Lp.coeFn_const 2 ν (1 : ℂ)).symm)
    rw [← he]
    exact pairing_of_laplace hcmp b t _ _ hone hone measurable_const measurable_const
      ⟨1, by simp⟩
  rw [hrot, hchar, hchar, h, h, fibreSemigroup_one_pullback]

private def tagTranslate (z : ℂ) (b : SchwartzMap ℂ ℂ) : SchwartzMap ℂ ℂ :=
  b.compSubConstCLM ℂ (-z)

private theorem tagTranslate_apply (z : ℂ) (b : SchwartzMap ℂ ℂ) (x : ℂ) :
    tagTranslate z b x = b (x+z) := by simp [tagTranslate]

private theorem negFourier_translate (z : ℂ) (b : SchwartzMap ℂ ℂ) (ξ : ℂ) :
    negFourier (tagTranslate z b) ξ = phase (angular ξ) z * negFourier b ξ := by
  rw [negFourier_eq_fourier, negFourier_eq_fourier, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℂ)
      (⇑(tagTranslate z b)) ξ = _
  have hfun : ⇑(tagTranslate z b) = (⇑b) ∘ (fun x => x+z) :=
    funext (tagTranslate_apply z b)
  rw [hfun, VectorFourier.fourierIntegral_comp_add_right]
  simp only [Circle.smul_def, Real.fourierChar_apply, innerₗ, phase, angular,
    real_inner_smul_left, real_inner_comm z ξ, smul_eq_mul]
  rfl

/-- The scalar tag Plancherel formula with the positive displacement phase
and the angular multiplier fixed by the actual core convention. -/
theorem tagCorrelation_fourier (a b : SchwartzMap ℂ ℂ) (z : ℂ) :
    (∫ x, star (a x) * b (x+z) ∂tag) =
      ∫ ξ, star (negFourier a ξ) * phase (angular ξ) z * negFourier b ξ ∂tag := by
  have hinner := (tagPlancherel ℂ).inner_map_map (a.toLp 2 tag) ((tagTranslate z b).toLp 2 tag)
  rw [tagPlancherel_toLp, tagPlancherel_toLp] at hinner
  have hip (f g : SchwartzMap ℂ ℂ) :
      inner ℂ (f.toLp 2 tag) (g.toLp 2 tag) = ∫ x, star (f x) * g x ∂tag := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [f.coeFn_toLp (p := 2) (μ := tag), g.coeFn_toLp (p := 2) (μ := tag)]
      with x hf hg
    rw [hf, hg, RCLike.inner_apply']
    rfl
  rw [hip, hip] at hinner
  calc
    _ = ∫ x, star (a x) * tagTranslate z b x ∂tag :=
      integral_congr_ae (.of_forall fun x =>
        congrArg (fun c => star (a x) * c) (tagTranslate_apply z b x).symm)
    _ = _ := by
      rw [← hinner]
      apply integral_congr_ae
      exact .of_forall fun ξ => by
        change star ((𝓕 a) ξ) * (𝓕 (tagTranslate z b)) ξ =
          star (negFourier a ξ) * phase (angular ξ) z * negFourier b ξ
        rw [← negFourier_eq_fourier, ← negFourier_eq_fourier, negFourier_translate, mul_assoc]

open Ginibre.Dyn.JointCovariance (rootPath measurable_rootPath centerKernel centerKernel_apply)

def rootWithTag (p : (ℂ × Conf) × JP) : ℂ × JP :=
  (p.1.1, rootPath p.2)

private theorem measurable_rootWithTag : Measurable rootWithTag :=
  measurable_fst.fst.prodMk (measurable_rootPath.comp measurable_snd)

private theorem jointRoot_lintegral (g : ℂ × JP → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p, g (rootWithTag p) ∂(M ⊗ₘ Pxy)) = ∫⁻ p, g p ∂(tag.prod baseLaw) := by
  have hcomp : Measurable (fun p : (ℂ × Conf) × JP => g (rootWithTag p)) :=
    hg.comp measurable_rootWithTag
  rw [Measure.lintegral_compProd hcomp, lintegral_prod _ hg.aemeasurable]
  have hrow := Ginibre.Dyn.RootedEndpoints.ginInf_jointTranslationCovariance.2.2.1
  calc
    _ = ∫⁻ q : ℂ × Conf, ∫⁻ u, g (q.1, u) ∂rootKernel q.2 ∂M := by
      apply lintegral_congr_ae
      filter_upwards [hrow] with q hq
      change (∫⁻ w, g (q.1, rootPath w) ∂Pxy q) = _
      have hgq : Measurable (fun u : JP => g (q.1, u)) := hg.comp measurable_prodMk_left
      calc
        _ = ∫⁻ u, g (q.1, u) ∂((Pxy q).map rootPath) :=
          (lintegral_map hgq measurable_rootPath).symm
        _ = _ := by rw [← centerKernel_apply, hq]
    _ = ∫⁻ x, ∫⁻ u, g (x, u) ∂baseLaw ∂tag := by
      change (∫⁻ q : ℂ × Conf, ∫⁻ u, g (q.1, u) ∂rootKernel q.2 ∂(tag.prod ν)) = _
      have hproj : Measurable (fun p : (ℂ × Conf) × JP => (p.1.1,p.2)) :=
        measurable_fst.fst.prodMk measurable_snd
      have hF : Measurable (fun q : ℂ × Conf => ∫⁻ u, g (q.1, u) ∂rootKernel q.2) :=
        (hg.comp hproj).lintegral_kernel_prod_right'
          (κ := rootKernel.comap Prod.snd measurable_snd)
      rw [lintegral_prod _ hF.aemeasurable]
      apply lintegral_congr
      intro x
      have hgx : Measurable (fun u : JP => g (x,u)) := hg.comp measurable_prodMk_left
      exact (Measure.lintegral_bind rootKernel.aemeasurable hgx.aemeasurable).symm

/-- Centering the actual joint Campbell path at its initial tag leaves the tag
coordinate with its original intensity, independently of the counted root law. -/
theorem jointRoot_measure :
    (M ⊗ₘ Pxy).map rootWithTag = tag.prod baseLaw := by
  ext s hs
  let g : ℂ × JP → ℝ≥0∞ := s.indicator 1
  have hg : Measurable g := measurable_const.indicator hs
  have he := jointRoot_lintegral g hg
  rw [← lintegral_map hg measurable_rootWithTag] at he
  simpa only [g, lintegral_indicator hs, Pi.one_apply, lintegral_const,
    one_mul, Measure.restrict_apply_univ] using he

private theorem jointRoot_normal :
    ∀ᵐ p ∂(M ⊗ₘ Pxy), p.2 0 = p.1 :=
  Measure.ae_compProd_of_ae_ae
    ((isClosed_eq ((continuous_eval_const 0).comp continuous_snd)
      continuous_fst).measurableSet)
    (Ginibre.Dyn.CoupledInvariance.ae_Pxy_normal
      Ginibre.Dyn.MarkedIdentity.ginInf_marked_competitor)

/-- On the actual joint path measure the tagged position is the starting tag
plus the counted rooted displacement. -/
theorem jointRoot_eval (t : ℝ≥0) :
    ∀ᵐ p ∂(M ⊗ₘ Pxy),
      p.2 t = (p.1.1 + disp t (rootWithTag p).2, Y t (rootWithTag p).2) := by
  filter_upwards [jointRoot_normal] with p hp
  change p.2 t = (p.1.1 + ((p.2 t).1 - (p.2 0).1 - ((p.2 0).1 - (p.2 0).1)), (p.2 t).2)
  rw [hp, sub_self, sub_zero, add_sub_cancel]

private theorem integrable_rootProduct {g : ℂ × JP → ℂ} {a : SchwartzMap ℂ ℂ}
    (hg : Measurable g) (C : ℝ) (hC : ∀ p, ‖g p‖ ≤ C * ‖a p.1‖) :
    Integrable g (tag.prod baseLaw) := by
  apply ((a.integrable (μ := tag)).norm.const_mul C |>.comp_fst baseLaw).mono'
    hg.aestronglyMeasurable
  exact .of_forall hC

private theorem rootProduct_pairing (a b : SchwartzMap ℂ ℂ) (t : ℝ≥0) (f j : Conf → ℂ)
    (hfM : Measurable f) (hjM : Measurable j)
    (hb : ∃ C : ℝ, ∀ η, ‖f η‖ ≤ C ∧ ‖j η‖ ≤ C) :
    (∫ p : ℂ × JP, (star (a p.1) * b (p.1 + disp t p.2)) *
      (star (f (Y 0 p.2)) * j (Y t p.2)) ∂(tag.prod baseLaw)) =
    ∫ ξ, (star (negFourier a ξ) * negFourier b ξ) *
      fibrePathPairing f j (angular ξ) t ∂tag := by
  obtain ⟨C, hC⟩ := hb
  let η : Conf := Classical.choice (nonempty_of_isProbabilityMeasure ν)
  have hCn := (norm_nonneg (f η)).trans (hC η).1
  let a' := (𝓕 a : SchwartzMap ℂ ℂ)
  let b' := (𝓕 b : SchwartzMap ℂ ℂ)
  let g (p : ℂ × JP) := (star (a p.1) * b (p.1 + disp t p.2)) *
    (star (f (Y 0 p.2)) * j (Y t p.2))
  let g' (p : ℂ × JP) := (star (a' p.1) * b' p.1) *
    pathIntegrand f j (angular p.1) t p.2
  have hf : Measurable (fun p : ℂ × JP => f (Y 0 p.2)) :=
    hfM.comp ((measurable_Y 0).comp measurable_snd)
  have hj : Measurable (fun p : ℂ × JP => j (Y t p.2)) :=
    hjM.comp ((measurable_Y t).comp measurable_snd)
  have hB (b : SchwartzMap ℂ ℂ) (z : ℂ) :=
    b.norm_le_seminorm (𝕜 := ℂ) z
  have hmul (p : ℂ × JP) :
      ‖star (f (Y 0 p.2)) * j (Y t p.2)‖ ≤ C * C := by
    rw [norm_mul, norm_star]
    exact mul_le_mul (hC _).1 (hC _).2 (norm_nonneg _) hCn
  have hg : Measurable g := ((Complex.continuous_conj.measurable.comp
    (a.continuous.measurable.comp measurable_fst)).mul
      (b.continuous.measurable.comp (measurable_fst.add ((measurable_disp t).comp measurable_snd)))).mul
    ((Complex.continuous_conj.measurable.comp hf).mul hj)
  have hg' : Measurable g' := by
    have hp : Measurable (fun p : ℂ × JP => phase (angular p.1) (disp t p.2)) :=
      Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
        ((continuous_const_smul (2 * Real.pi) |>.measurable.comp measurable_fst).inner
          ((measurable_disp t).comp measurable_snd))).mul measurable_const)
    exact ((Complex.continuous_conj.measurable.comp (a'.continuous.measurable.comp measurable_fst)).mul
      (b'.continuous.measurable.comp measurable_fst)).mul
      (((Complex.continuous_conj.measurable.comp hf).mul hp).mul hj)
  have hi : Integrable g (tag.prod baseLaw) := integrable_rootProduct (a := a) hg
    ((SchwartzMap.seminorm ℂ 0 0) b * (C*C)) fun p => by
      dsimp only [g]
      rw [norm_mul, norm_mul, norm_star]
      calc
        _ = (‖b (p.1 + disp t p.2)‖ * ‖star (f (Y 0 p.2)) * j (Y t p.2)‖) * ‖a p.1‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul (hB _ _) (hmul p) (norm_nonneg _)
            (le_trans (norm_nonneg _) (hB b (p.1 + disp t p.2)))) (norm_nonneg _)
  have hi' : Integrable g' (tag.prod baseLaw) := integrable_rootProduct (a := a') hg'
    ((SchwartzMap.seminorm ℂ 0 0) b' * (C*C)) fun p => by
      have hpath := pathIntegrand_bound hCn
        (fun η => (hC η).1) (fun η => (hC η).2) (angular p.1) t p.2
      dsimp only [g']
      rw [norm_mul, norm_mul, norm_star]
      calc
        _ = (‖b' p.1‖ * ‖pathIntegrand f j (angular p.1) t p.2‖) * ‖a' p.1‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul (hB b' p.1) hpath (norm_nonneg _)
            (le_trans (norm_nonneg _) (hB b' p.1))) (norm_nonneg _)
  calc
    _ = ∫ w, ∫ x, g (x,w) ∂tag ∂baseLaw := integral_prod_symm g hi
    _ = ∫ w, ∫ ξ, g' (ξ,w) ∂tag ∂baseLaw := by
      apply integral_congr_ae
      exact .of_forall fun w => by
        simp only [g, integral_mul_const]
        rw [tagCorrelation_fourier]
        rw [← integral_mul_const]
        apply integral_congr_ae
        exact .of_forall fun ξ => by
          simp only [g', pathIntegrand, a', b', negFourier_eq_fourier]
          ring
    _ = ∫ p, g' p ∂(tag.prod baseLaw) := (integral_prod_symm g' hi').symm
    _ = _ := by
      rw [integral_prod g' hi']
      apply integral_congr_ae
      exact .of_forall fun ξ => by
        simp only [g', fibrePathPairing, integral_const_mul, a', b', negFourier_eq_fourier]

/-- Schwartz-tag tests of the actual joint kernel have the displacement
phase on the Fourier side, under the counted Palm law. -/
theorem jointPathTensor_fourier (a b : SchwartzMap ℂ ℂ) (t : ℝ≥0) (f j : Conf → ℂ)
    (hf : Measurable f) (hj : Measurable j)
    (hb : ∃ C : ℝ, ∀ η, ‖f η‖ ≤ C ∧ ‖j η‖ ≤ C) :
    (∫ p : (ℂ × Conf) × JP, star (a p.1.1 * f p.1.2) *
      (b (p.2 t).1 * j (p.2 t).2) ∂(M ⊗ₘ Pxy)) =
    ∫ ξ, (star (negFourier a ξ) * negFourier b ξ) *
      fibrePathPairing f j (angular ξ) t ∂tag := by
  let g (p : ℂ × JP) := (star (a p.1) * b (p.1 + disp t p.2)) *
    (star (f (Y 0 p.2)) * j (Y t p.2))
  have hg : Measurable g := by
    dsimp only [g]
    exact ((Complex.continuous_conj.measurable.comp (a.continuous.measurable.comp measurable_fst)).mul
      (b.continuous.measurable.comp (measurable_fst.add ((measurable_disp t).comp measurable_snd)))).mul
      ((Complex.continuous_conj.measurable.comp (hf.comp ((measurable_Y 0).comp measurable_snd))).mul
        (hj.comp ((measurable_Y t).comp measurable_snd)))
  calc
    _ = ∫ p, g (rootWithTag p) ∂(M ⊗ₘ Pxy) := by
      apply integral_congr_ae
      filter_upwards [jointRoot_normal, jointRoot_eval t] with p hp ht
      rw [ht]
      have he : Y 0 (rootPath p.2) = p.1.2 := by
        change (p.2 0).2 = p.1.2
        rw [hp]
      simp only [g, rootWithTag, he, star_mul]
      ring
    _ = ∫ p, g p ∂(tag.prod baseLaw) := by
      rw [← jointRoot_measure, integral_map measurable_rootWithTag.aemeasurable hg.aestronglyMeasurable]
    _ = _ := rootProduct_pairing a b t f j hf hj hb

open Ginibre.Dirichlet.DiffusionUniqueness (pt)

private theorem jointRow_complex (t : ℝ≥0) (ht : 0 < t) {g : (ℂ × Conf) → ℂ}
    (hg : MemLp g 2 M) (hgm : Measurable g) {B : ℝ} (hgB : ∀ q, ‖g q‖ ≤ B) :
    ∀ᵐ q ∂M, complexify M (JF.semigroup t) (hg.toLp g) q =
      ∫ w, g (w t) ∂Pxy q := by
  obtain ⟨_, _, _, hrep, _⟩ := Ginibre.Dyn.RootedEndpoints.ginInf_coupled_path.1
  have h₁ : MemLp (fun q => (g q).re) 2 M := hg.re
  have h₂ : MemLp (fun q => (g q).im) 2 M := hg.im
  have hb₁ : ∀ q, |(g q).re| ≤ B := fun q => (Complex.abs_re_le_norm _).trans (hgB q)
  have hb₂ : ∀ q, |(g q).im| ≤ B := fun q => (Complex.abs_im_le_norm _).trans (hgB q)
  have hr := (hrep t ht _ (Complex.continuous_re.measurable.comp hgm) ⟨B, hb₁⟩ h₁).2.2.symm
  have hi := (hrep t ht _ (Complex.continuous_im.measurable.comp hgm) ⟨B, hb₂⟩ h₂).2.2.symm
  let y := complexify M (JF.semigroup t) (hg.toLp g)
  have hy := parts_complexify M (JF.semigroup t) (hg.toLp g)
  have eqRe : rePart M (hg.toLp g) = h₁.toLp _ := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLpL (hg.toLp g), hg.coeFn_toLp, h₁.coeFn_toLp]
      with q hq hq' hq''
    rw [show rePart M (hg.toLp g) q = ((hg.toLp g) q).re from hq, hq', hq'']
  have eqIm : imPart M (hg.toLp g) = h₂.toLp _ := by
    apply Lp.ext
    filter_upwards [Complex.imCLM.coeFn_compLpL (hg.toLp g), hg.coeFn_toLp, h₂.coeFn_toLp]
      with q hq hq' hq''
    rw [show imPart M (hg.toLp g) q = ((hg.toLp g) q).im from hq, hq', hq'']
  rw [eqRe, eqIm] at hy
  change rePart M y = _ ∧ imPart M y = _ at hy
  filter_upwards [hr, hi, Complex.reCLM.coeFn_compLpL y, Complex.imCLM.coeFn_compLpL y]
    with q hqr hqi hqRe hqIm
  have hgi : Integrable (fun w : JP => g (w t)) (Pxy q) :=
    (integrable_const B).mono' (hgm.comp (ContinuousMap.measurable_eval t)).aestronglyMeasurable
      (.of_forall fun w => hgB (w t))
  have he (l : ℂ →L[ℝ] ℝ) :
      (∫ z, l (g z) ∂pt Pxy t q) = l (∫ w, g (w t) ∂Pxy q) := by
    rw [← l.integral_comp_comm hgi]
    change (∫ z, l (g z) ∂(Pxy.map (fun w : JP => w t)) q) = _
    rw [Kernel.map_apply _ (ContinuousMap.measurable_eval t)]
    exact integral_map (ContinuousMap.measurable_eval t).aemeasurable
      (l.continuous.measurable.comp hgm).aestronglyMeasurable
  apply Complex.ext
  · change Complex.reCLM (y q) = Complex.reCLM (∫ w, g (w t) ∂Pxy q)
    change rePart M y q = Complex.reCLM (y q) at hqRe
    rw [← hqRe, hy.1, ← he Complex.reCLM]
    exact hqr.symm
  · change Complex.imCLM (y q) = Complex.imCLM (∫ w, g (w t) ∂Pxy q)
    change imPart M y q = Complex.imCLM (y q) at hqIm
    rw [← hqIm, hy.2, ← he Complex.imCLM]
    exact hqi.symm

private theorem jointMarginal_eval (t : ℝ≥0) :
    MeasurePreserving (fun p : (ℂ × Conf) × JP => p.2 t) (M ⊗ₘ Pxy) M := by
  have ht : Measurable (fun p : (ℂ × Conf) × JP => p.2 t) :=
    (ContinuousMap.measurable_eval t).comp measurable_snd
  refine ⟨ht, ?_⟩
  have he : M.bind (pt Pxy t) = M := Ginibre.Dyn.CoupledInvariance.Pxy_stationary
    Ginibre.Dyn.MarkedIdentity.ginInf_marked_competitor t
  refine Eq.trans ?_ he
  ext s hs
  rw [Measure.map_apply ht hs, Measure.compProd_apply (ht hs),
    Measure.bind_apply hs (pt Pxy t).aemeasurable]
  apply lintegral_congr
  intro q
  change _ = (Pxy.map (fun w : JP => w t)) q s
  rw [Kernel.map_apply _ (ContinuousMap.measurable_eval t),
    Measure.map_apply (ContinuousMap.measurable_eval t) hs]
  rfl

private theorem jointAssoc_pairing (t : ℝ≥0) (ht : 0 < t) {f g : (ℂ × Conf) → ℂ}
    (hf : MemLp f 2 M) (hg : MemLp g 2 M) (hgm : Measurable g) {B : ℝ}
    (hgB : ∀ q, ‖g q‖ ≤ B) :
    inner ℂ (hf.toLp f) (complexify M (JF.semigroup t) (hg.toLp g)) =
      ∫ p : (ℂ × Conf) × JP, star (f p.1) * g (p.2 t) ∂(M ⊗ₘ Pxy) := by
  have hfst : MeasurePreserving (Prod.fst : (ℂ × Conf) × JP → ℂ × Conf) (M ⊗ₘ Pxy) M :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hF := hf.comp_measurePreserving hfst
  have hG := hg.comp_measurePreserving (jointMarginal_eval t)
  have hI : Integrable (fun p : (ℂ × Conf) × JP => star (f p.1) * g (p.2 t)) (M ⊗ₘ Pxy) := by
    have hp := L2.integrable_inner (𝕜 := ℂ) (hF.toLp _) (hG.toLp _)
    apply hp.congr
    filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with q hq hq'
    rw [hq, hq', RCLike.inner_apply']
    rfl
  rw [L2.inner_def, Measure.integral_compProd hI]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, jointRow_complex t ht hg hgm hgB] with q hq hq'
  rw [hq, hq', integral_const_mul, RCLike.inner_apply']
  rfl

private theorem tensor_memLp (a : SchwartzMap ℂ ℂ) {f : Conf → ℂ} (hf : MemLp f 2 ν) :
    MemLp (fun q : ℂ × Conf => a q.1 * f q.2) 2 M := by
  have ha : MemLp (⇑a) 2 tag := a.memLp 2 tag
  apply (memLp_two_iff_integrable_sq_norm
    (a.continuous.measurable.aestronglyMeasurable.comp_fst.mul hf.aestronglyMeasurable.comp_snd)).mpr
  change Integrable (fun q : ℂ × Conf => ‖a q.1 * f q.2‖ ^ 2) (tag.prod ν)
  simp only [norm_mul, mul_pow]
  exact ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha).mul_prod
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)

private def labelTensor (a : SchwartzMap ℂ ℂ) (f : Conf → ℂ) (hf : MemLp f 2 ν) :
    Lp ℂ 2 M := (tensor_memLp a hf).toLp _

private theorem fourier_labelTensor (a : SchwartzMap ℂ ℂ) {f : Conf → ℂ} (hf : MemLp f 2 ν) :
    ∀ᵐ ξ ∂tag, fourierData.value (labelTensor a f hf) ξ = negFourier a ξ • hf.toLp f := by
  have he : (fun q : ℂ × Conf => a q.1 * f q.2) =ᵐ[M]
      fun q => a q.1 • hf.toLp f q.2 :=
    ((Measure.quasiMeasurePreserving_snd (μ := tag) (ν := ν)).ae_eq_comp hf.coeFn_toLp.symm).mono fun q hq => by
      change a q.1 * f q.2 = a q.1 * hf.toLp f q.2
      exact congrArg (fun z => a q.1 * z) hq
  have h := (tensor_memLp a hf).ae_eq he
  have hEq : labelTensor a f hf = h.toLp _ := by
    apply Lp.ext
    exact ((tensor_memLp a hf).coeFn_toLp.trans (he.trans h.coeFn_toLp.symm))
  rw [hEq]
  exact fourierData_pinned.2.1 a _ h

private theorem jointTensor_laplace_inner (r : ℝ) (hr : 0 < r) (f j : Lp ℂ 2 M) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-r*t) •
      inner ℂ f (complexify M (JF.semigroup t.toNNReal) j)) =
      inner ℂ f (complexify M (JF.resolvent r hr) j) := by
  let l := (innerSL ℂ f).restrictScalars ℝ
  have hi := weighted_orbit_integrable (continuous_ordinaryComplexOrbit M JF j)
    (norm_ordinaryComplexOrbit M JF j) r hr
  have he := congrArg l (laplace_ordinaryComplex M JF r hr j)
  rw [← l.integral_comp_comm hi] at he
  simp only [map_smul] at he
  change (∫ t in Ioi (0 : ℝ), Real.exp (-r*t) • l (complexify M (JF.semigroup t.toNNReal) j)) =
    l (complexify M (JF.resolvent r hr) j)
  exact he

private theorem fourierJointResolvent_pairing (r : ℝ) (hr : 0 < r)
    (a b : SchwartzMap ℂ ℂ) {f j : Conf → ℂ} (hf : MemLp f 2 ν) (hj : MemLp j 2 ν) :
    inner ℂ (labelTensor a f hf) (complexify M (JF.resolvent r hr) (labelTensor b j hj)) =
      ∫ ξ, (star (negFourier a ξ) * negFourier b ξ) *
        inner ℂ (hf.toLp f) (fibreData.resolvent (angular ξ) r hr (hj.toLp j)) ∂tag := by
  have he := fourierData.value.inner_map_map (labelTensor a f hf)
    (complexify M (JF.resolvent r hr) (labelTensor b j hj))
  refine he.symm.trans ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fourier_labelTensor a hf, fourier_labelTensor b hj,
    ginInf_f1JointResolvent r hr (labelTensor b j hj)] with ξ h₁ h₂ h₃
  change inner ℂ (fourierData.value (labelTensor a f hf) ξ)
      (fourierData.value (complexify M (JF.resolvent r hr) (labelTensor b j hj)) ξ) = _
  rw [h₁, h₃, h₂, map_smul, inner_smul_left, inner_smul_right]
  exact (mul_assoc _ _ _).symm

private theorem jointTensorSemigroup_pairing (a b : SchwartzMap ℂ ℂ) (t : ℝ≥0) (ht : 0 < t)
    (f j : Conf → ℂ) (hf : MemLp f 2 ν) (hj : MemLp j 2 ν) (hfM : Measurable f) (hjM : Measurable j)
    (hb : ∃ C : ℝ, ∀ η, ‖f η‖ ≤ C ∧ ‖j η‖ ≤ C) :
    inner ℂ (labelTensor a f hf) (complexify M (JF.semigroup t) (labelTensor b j hj)) =
      ∫ ξ, (star (negFourier a ξ) * negFourier b ξ) * fibrePathPairing f j (angular ξ) t ∂tag := by
  obtain ⟨C, hC⟩ := hb
  have hm : Measurable (fun q : ℂ × Conf => b q.1 * j q.2) :=
    (b.continuous.measurable.comp measurable_fst).mul (hjM.comp measurable_snd)
  unfold labelTensor
  rw [jointAssoc_pairing t ht _ _ hm (B := ((SchwartzMap.seminorm ℂ 0 0) b) * C)]
  · exact jointPathTensor_fourier a b t f j hfM hjM ⟨C, hC⟩
  · intro q
    rw [norm_mul]
    exact mul_le_mul (b.norm_le_seminorm (𝕜 := ℂ) q.1) (hC q.2).2 (norm_nonneg _)
      ((norm_nonneg (b q.1)).trans (b.norm_le_seminorm (𝕜 := ℂ) q.1))

private theorem fibrePathPairing_joint {f j : Conf → ℂ} (hf : Measurable f) (hj : Measurable j) :
    Measurable (fun p : ℂ × ℝ≥0 => fibrePathPairing f j (angular p.1) p.2) := by
  let tw (p : (ℂ × ℝ≥0) × JP) : ℝ≥0 × JP := (p.1.2,p.2)
  have htw : Measurable tw := measurable_fst.snd.prodMk measurable_snd
  have hp : Measurable (fun p : (ℂ × ℝ≥0) × JP => phase (angular p.1.1) (disp p.1.2 p.2)) :=
    Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
      ((continuous_const_smul (2 * Real.pi) |>.measurable.comp measurable_fst.fst).inner
        (measurable_disp_joint.comp htw))).mul measurable_const)
  have hg : Measurable (fun p : (ℂ × ℝ≥0) × JP => pathIntegrand f j (angular p.1.1) p.1.2 p.2) :=
    ((Complex.continuous_conj.measurable.comp (hf.comp ((measurable_Y 0).comp measurable_snd))).mul hp).mul
      (hj.comp (measurable_Y_joint.comp htw))
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

private def tagPairWeight (a b : SchwartzMap ℂ ℂ) (ξ : ℂ) : ℂ :=
  star (negFourier a ξ) * negFourier b ξ

private theorem continuous_tagPairWeight (a b : SchwartzMap ℂ ℂ) :
    Continuous (tagPairWeight a b) := by
  change Continuous (fun ξ : ℂ => star (negFourier a ξ) * negFourier b ξ)
  simp only [negFourier_eq_fourier]
  exact (Complex.continuous_conj.comp (SchwartzMap.continuous (𝓕 a))).mul (SchwartzMap.continuous (𝓕 b))

private theorem weight_integrable (a b : SchwartzMap ℂ ℂ) :
    Integrable (tagPairWeight a b) tag := by
  let A : SchwartzMap ℂ ℂ := 𝓕 a
  let B : SchwartzMap ℂ ℂ := 𝓕 b
  refine ((A.integrable (μ := tag)).norm.const_mul ((SchwartzMap.seminorm ℂ 0 0) B)).mono'
    (continuous_tagPairWeight a b).aestronglyMeasurable ?_
  exact .of_forall fun ξ => by
    simp only [tagPairWeight, negFourier_eq_fourier, norm_mul, norm_star]
    exact (mul_le_mul_of_nonneg_left (B.norm_le_seminorm (𝕜 := ℂ) ξ)
      (norm_nonneg (A ξ))).trans_eq (mul_comm _ _)

private theorem measurable_frequencyTime :
    Measurable (fun p : ℂ × ℝ => (p.1, p.2.toNNReal)) := by
  exact measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd)

private theorem measurable_complexTimeWeight (r : ℝ) :
    Measurable (fun p : ℂ × ℝ => (Real.exp (-r * p.2) : ℂ)) := by
  have h : Continuous (fun t : ℝ => (Real.exp (-r * t) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  exact h.measurable.comp measurable_snd

private theorem measurable_realTimePairing {f j : Conf → ℂ} (hf : Measurable f) (hj : Measurable j) :
    Measurable (fun p : ℂ × ℝ => fibrePathPairing f j (angular p.1) p.2.toNNReal) := by
  let a (p : ℂ × ℝ≥0) := fibrePathPairing f j (angular p.1) p.2
  let b (p : ℂ × ℝ) := (p.1, p.2.toNNReal)
  have ha : Measurable a := fibrePathPairing_joint hf hj
  have hb : Measurable b := measurable_frequencyTime
  change Measurable (a ∘ b)
  exact Measurable.comp (g := a) (f := b) ha hb

private def weightedRootIntegrand (a b : SchwartzMap ℂ ℂ) (r : ℝ)
    (f j : Conf → ℂ) (p : ℂ × ℝ) : ℂ :=
  tagPairWeight a b p.1 *
    ((Real.exp (-r*p.2) : ℂ) * fibrePathPairing f j (angular p.1) p.2.toNNReal)

private theorem weightedRootIntegrand_measurable (a b : SchwartzMap ℂ ℂ) (r : ℝ)
    {f j : Conf → ℂ} (hf : Measurable f) (hj : Measurable j) :
    Measurable (weightedRootIntegrand a b r f j) :=
  ((continuous_tagPairWeight a b).measurable.comp measurable_fst).mul
    ((measurable_complexTimeWeight r).mul (measurable_realTimePairing hf hj))

private theorem weightedRootIntegrand_integrable (a b : SchwartzMap ℂ ℂ) (r : ℝ) (hr : 0 < r)
    {f j : Conf → ℂ} (hf : Measurable f) (hj : Measurable j)
    (hb : ∃ C : ℝ, ∀ η, ‖f η‖ ≤ C ∧ ‖j η‖ ≤ C) :
    Integrable (weightedRootIntegrand a b r f j) (tag.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  obtain ⟨C, hC⟩ := hb
  let η : Conf := Classical.choice (nonempty_of_isProbabilityMeasure ν)
  have hCn := (norm_nonneg (f η)).trans (hC η).1
  have he : Integrable (fun t : ℝ => Real.exp (-r*t) * (C*C)) (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).mul_const _
  have hd := (weight_integrable a b).norm.mul_prod he
  refine hd.mono' (weightedRootIntegrand_measurable a b r hf hj).aestronglyMeasurable ?_
  exact .of_forall fun p => by
    change ‖tagPairWeight a b p.1 * ((Real.exp (-r*p.2) : ℂ) *
      fibrePathPairing f j (angular p.1) p.2.toNNReal)‖ ≤
      ‖tagPairWeight a b p.1‖ * (Real.exp (-r*p.2) * (C*C))
    rw [← Complex.real_smul, norm_mul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (norm_pathPairing_le hCn (fun η => (hC η).1) (fun η => (hC η).2) _ _)
      (Real.exp_pos _).le) (norm_nonneg _)

private theorem integral_weighted_rootPairing (a b : SchwartzMap ℂ ℂ) (r : ℝ) (hr : 0 < r)
    {f j : Conf → ℂ} (hf : Measurable f) (hj : Measurable j)
    (hb : ∃ C : ℝ, ∀ η, ‖f η‖ ≤ C ∧ ‖j η‖ ≤ C) :
    (∫ ξ, tagPairWeight a b ξ *
      (∫ t in Ioi (0 : ℝ), Real.exp (-r*t) • fibrePathPairing f j (angular ξ) t.toNNReal) ∂tag) =
    ∫ t in Ioi (0 : ℝ), Real.exp (-r*t) •
      (∫ ξ, tagPairWeight a b ξ * fibrePathPairing f j (angular ξ) t.toNNReal ∂tag) := by
  let g := weightedRootIntegrand a b r f j
  have hi : Integrable g (tag.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    weightedRootIntegrand_integrable a b r hr hf hj hb
  calc
    _ = ∫ ξ, (∫ t in Ioi (0 : ℝ), g (ξ,t)) ∂tag := by
      apply integral_congr_ae
      exact .of_forall fun ξ => by
        change tagPairWeight a b ξ *
            (∫ t in Ioi (0 : ℝ), Real.exp (-r*t) • fibrePathPairing f j (angular ξ) t.toNNReal) =
          ∫ t in Ioi (0 : ℝ), tagPairWeight a b ξ *
            ((Real.exp (-r*t) : ℂ) * fibrePathPairing f j (angular ξ) t.toNNReal)
        simp only [Complex.real_smul, integral_const_mul]
    _ = ∫ p, g p ∂(tag.prod (volume.restrict (Ioi (0 : ℝ)))) := (integral_prod g hi).symm
    _ = ∫ t in Ioi (0 : ℝ), ∫ ξ, g (ξ,t) ∂tag := integral_prod_symm g hi
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      refine Eq.trans ?_ (integral_smul (Real.exp (-r*t))
        (fun ξ => tagPairWeight a b ξ * fibrePathPairing f j (angular ξ) t.toNNReal))
      exact integral_congr_ae (.of_forall fun ξ => by
        change tagPairWeight a b ξ * ((Real.exp (-r*t) : ℂ) *
          fibrePathPairing f j (angular ξ) t.toNNReal) =
          Real.exp (-r*t) • (tagPairWeight a b ξ * fibrePathPairing f j (angular ξ) t.toNNReal)
        simp only [Complex.real_smul]
        ring)

private theorem weakLaplace_pairing (r : ℝ) (hr : 0 < r)
    (a b : SchwartzMap ℂ ℂ) (f j : Conf → ℂ) (hf : MemLp f 2 ν) (hj : MemLp j 2 ν)
    (hfM : Measurable f) (hjM : Measurable j)
    (hb : ∃ C : ℝ, ∀ η, ‖f η‖ ≤ C ∧ ‖j η‖ ≤ C) :
    (∫ ξ, (star (negFourier a ξ) * negFourier b ξ) *
      (∫ t in Ioi (0 : ℝ), Real.exp (-r*t) • fibrePathPairing f j (angular ξ) t.toNNReal) ∂tag) =
    ∫ ξ, (star (negFourier a ξ) * negFourier b ξ) *
      inner ℂ (hf.toLp f) (fibreData.resolvent (angular ξ) r hr (hj.toLp j)) ∂tag := by
  refine (integral_weighted_rootPairing a b r hr hfM hjM hb).trans ?_
  refine Eq.trans ?_ ((jointTensor_laplace_inner r hr (labelTensor a f hf) (labelTensor b j hj)).trans
    (fourierJointResolvent_pairing r hr a b hf hj))
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hp : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  exact congrArg (fun z : ℂ => Real.exp (-r*t) • z)
    (jointTensorSemigroup_pairing a b _ hp f j hf hj hfM hjM hb).symm

private theorem continuous_eq_of_schwartz_pairings {g h : ℂ → ℂ} (hg : Continuous g)
    (hh : Continuous h)
    (he : ∀ a b : SchwartzMap ℂ ℂ,
      (∫ ξ, (star (negFourier a ξ) * negFourier b ξ) * g ξ ∂tag) =
        ∫ ξ, (star (negFourier a ξ) * negFourier b ξ) * h ξ ∂tag) :
    g = h := by
  funext x
  by_contra hne
  let v := g x - h x
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  let l : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
    (((ContinuousLinearMap.mul ℂ ℂ) (star v)).restrictScalars ℝ)
  have hvpos : 0 < l v := by
    change 0 < (star v * v).re
    change 0 < ((starRingEnd ℂ) v * v).re
    rw [Complex.conj_mul']
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
  let F (ξ : ℂ) := l (g ξ - h ξ)
  have hF : Continuous F := l.continuous.comp (hg.sub hh)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hF.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hvpos))
  let bump : ContDiffBump x := ⟨δ/2, δ, by positivity, by linarith⟩
  have hbcs : HasCompactSupport (fun ξ : ℂ => (bump ξ : ℂ)) :=
    bump.hasCompactSupport.comp_left Complex.ofReal_zero
  let b : SchwartzMap ℂ ℂ := hbcs.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)
  let a : SchwartzMap ℂ ℂ := 𝓕⁻ b
  have ha (ξ : ℂ) : negFourier a ξ = (bump ξ : ℂ) := by
    rw [negFourier_eq_fourier, FourierTransform.fourier_fourierInv_eq]
    rfl
  have hw (ξ : ℂ) : star (negFourier a ξ) * negFourier a ξ = ((bump ξ)^2 : ℝ) := by
    rw [ha]
    simp [pow_two]
  have hs (p : ℂ → ℂ) (hp : Continuous p) : Integrable (fun ξ => ((bump ξ)^2 : ℝ) • p ξ) tag := by
    apply (bump.continuous.pow 2 |>.smul hp).integrable_of_hasCompactSupport
    have hc : HasCompactSupport (fun ξ => (bump ξ)^2) :=
      by simpa only [pow_two, Pi.mul_def] using
        (bump.hasCompactSupport.mul_right (f' := (⇑bump : ℂ → ℝ)))
    exact hc.smul_right
  have hI : Integrable (fun ξ => ((bump ξ)^2 : ℝ) • (g ξ - h ξ)) tag := hs _ (hg.sub hh)
  have hz := he a a
  simp_rw [hw, ← Complex.real_smul] at hz
  have hz' : (∫ ξ, ((bump ξ)^2 : ℝ) • (g ξ - h ξ) ∂tag) = 0 := by
    simp_rw [smul_sub]
    rw [integral_sub (hs _ hg) (hs _ hh), hz, sub_self]
  have hzero : (∫ ξ, ((bump ξ)^2 : ℝ) * F ξ ∂tag) = 0 := by
    have hL := congrArg l hz'
    rw [← l.integral_comp_comm hI] at hL
    simpa only [map_smul, map_zero, smul_eq_mul] using hL
  have hn (ξ : ℂ) : 0 ≤ ((bump ξ)^2 : ℝ) * F ξ := by
    by_cases hi : ξ ∈ Metric.ball x δ
    · exact mul_nonneg (sq_nonneg _) (hball hi).le
    · rw [bump.zero_of_le_dist (le_of_not_gt hi), zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul]
  have hx : 0 < ((bump x)^2 : ℝ) * F x := by
    rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le), one_pow, one_mul]
    exact hvpos
  have hcont : Continuous (fun ξ => ((bump ξ)^2 : ℝ) * F ξ) :=
    (bump.continuous.pow 2).mul hF
  have hi := l.integrable_comp hI
  have hi' : Integrable (fun ξ => ((bump ξ)^2 : ℝ) * F ξ) tag := by
    simpa only [Function.comp_def, map_smul, smul_eq_mul, F] using hi
  have hpos := (integral_pos_iff_support_of_nonneg hn hi').2
    ((hcont.isOpen_support).measure_pos tag ⟨x, ne_of_gt hx⟩)
  exact hpos.ne' hzero

private theorem physicalLaplaceComparison : PhysicalLaplaceComparison := by
  intro n f j hf hj hfM hjM hb
  let r : ℝ := 2 + n
  have hr : 0 < r := by dsimp [r]; positivity
  have hAngular : Continuous angular := continuous_const_smul (2 * Real.pi)
  have he := continuous_eq_of_schwartz_pairings
    ((continuous_fibrePathLaplace r f j hr hfM hjM hb).comp hAngular)
    ((ginInf_fibreFrequencyContinuity r hr (hf.toLp f) (hj.toLp j)).comp hAngular)
    (fun a b => weakLaplace_pairing r hr a b f j hf hj hfM hjM hb)
  exact congrFun he

/-- Bounded Borel root rows and matrix elements identify the tilted fibre at every
real vector frequency, including the ordinary environment semigroup at zero. -/
theorem ginInf_f1EveryFrequency : F1EveryFrequency fibreData :=
  everyFrequency_of_laplace physicalLaplaceComparison

/-- The counted Ginibre displacement law is invariant under all planar rotations. -/
theorem ginInf_f1Radial : F1Radial :=
  radial_of_laplace physicalLaplaceComparison

end Ginibre.Fluct.T2
