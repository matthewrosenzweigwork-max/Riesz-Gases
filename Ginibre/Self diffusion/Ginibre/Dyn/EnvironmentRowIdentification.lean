import Ginibre.Dyn.RelativeDomainProjection
import Ginibre.Dyn.WeightedCoupledSolve
import Ginibre.Dyn.RootedEndpoints
import Ginibre.Dirichlet.ScalarLaplaceUniqueness
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Identification of the projected physical rows with the pinned relative form. -/

noncomputable section

namespace Ginibre.Dyn.EnvironmentRowIdentification

open MeasureTheory ProbabilityTheory Filter Set Function
open Ginibre.ConfSpace (Conf)
open GinibrePalm (palmLaw)
open Ginibre.Dirichlet
open DiffusionUniqueness (Path pt)
open ClosedForm (act)
open TaggedCore (Lab PointedLab)
open CoupledCoordinates (M Ms XH tagMeasure)
open JointCoupledIdentification (Pxy)
open CoupledForm (coupledForm coupledTriple)
open RelativeForm WeightedCoupledGraph RelativeDomainProjection
open scoped ENNReal NNReal RealInnerProductSpace Topology

open private tagCut tagCut_smooth tagCut_compact tagCut_tendsto tagBump tagRadiusInv
  from Ginibre.Dyn.RelativeDomainProjection
open private tendsto_toLp_of_real_dominated from Ginibre.Dyn.CoupledCoreDensity

instance envKernel_markov : IsMarkovKernel envKernel :=
  Kernel.IsMarkovKernel.map JointCovariance.rootKernel measurable_envPath

instance K_markov (t : ℝ≥0) : IsMarkovKernel (K t) :=
  Kernel.IsMarkovKernel.map envKernel (ContinuousMap.measurable_eval t)

theorem ae_projected_row :
    ∀ᵐ q ∂M, (Pxy q).map envPath = envKernel q.2 := by
  filter_upwards [RootedEndpoints.ginInf_jointTranslationCovariance.2.2.1] with q hq
  rw [envKernel, Kernel.map_apply _ measurable_envPath]
  rw [← hq, JointCovariance.centerKernel_apply,
    Measure.map_map measurable_envPath JointCovariance.measurable_rootPath]
  rw [show envPath ∘ JointCovariance.rootPath = envPath from funext envPath_rootPath]

/-- The projected one-time rows preserve the reduced Palm law, by the rooted marginal. -/
theorem K_stationary (t : ℝ≥0) : palmLaw.bind (K t) = palmLaw := by
  have h : K t = JointCovariance.rootKernel.map (fun w : JointCovariance.JointPath => (w t).2) := by
    unfold K pt envKernel
    exact (Kernel.map_comp_right _ measurable_envPath
      (show Measurable (DiffusionUniqueness.ev t) from ContinuousMap.measurable_eval t)).symm
  rw [h, ← Measure.map_comp _ _ (ContinuousMap.measurable_eval (Y := Lab) t).snd]
  exact RootedEndpoints.ginInf_rootLaw.2.2.1 t

private theorem pathAct_eq {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Kernel X (Path X)) {f : X → ℝ} (hf : Measurable f) (t : ℝ≥0) (x : X) :
    act (pt P t) f x = ∫ w, f (w t) ∂P x := by
  unfold act pt DiffusionUniqueness.ev
  rw [Kernel.map_apply P (ContinuousMap.measurable_eval t),
    integral_map (ContinuousMap.measurable_eval t).aemeasurable hf.aestronglyMeasurable]

private theorem measurable_pathAct {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (P : Kernel X (Path X)) [IsMarkovKernel P]
    {f : X → ℝ} (hf : Measurable f) :
    Measurable (fun p : ℝ × X => act (pt P p.1.toNNReal) f p.2) := by
  simp_rw [pathAct_eq P hf]
  let L : Kernel (ℝ × X) (Path X) := P.comap Prod.snd measurable_snd
  let : IsMarkovKernel L := Kernel.IsMarkovKernel.comap P measurable_snd
  have hev : Measurable (fun p : Path X × ℝ≥0 => p.1 p.2) :=
    (show Continuous (fun p : Path X × ℝ≥0 => p.1 p.2) from continuous_eval).measurable
  have hf' : Measurable (fun p : (ℝ × X) × Path X => f (p.2 p.1.1.toNNReal)) :=
    hf.comp (hev.comp
      (measurable_snd.prodMk (continuous_real_toNNReal.measurable.comp measurable_fst.fst)))
  exact (hf'.stronglyMeasurable.integral_kernel_prod_right' (κ := L)).measurable

private theorem norm_act_le {X : Type*} [MeasurableSpace X]
    (P : Kernel X X) [IsMarkovKernel P] {f : X → ℝ} {C : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ C) (x : X) : ‖act P f x‖ ≤ C := by
  simpa only [act, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := P x) (Eventually.of_forall hf)

private abbrev timeMeasure : Measure ℝ := volume.restrict (Ioi 0)

private theorem integrable_discount {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => Real.exp (-a * t)) timeMeasure :=
  integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0

private def rowLaplace {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (P : Kernel X (Path X)) (a : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∫ t, Real.exp (-a * t) * act (pt P t.toNNReal) f x ∂timeMeasure

private theorem measurable_rowLaplace {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (P : Kernel X (Path X)) [IsMarkovKernel P] (a : ℝ)
    {f : X → ℝ} (hf : Measurable f) : Measurable (rowLaplace P a f) := by
  have h : Measurable (fun p : ℝ × X =>
      Real.exp (-a * p.1) * act (pt P p.1.toNNReal) f p.2) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul
      (measurable_pathAct P hf)
  exact (h.stronglyMeasurable.integral_prod_left').measurable

private theorem norm_rowLaplace_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (P : Kernel X (Path X)) [IsMarkovKernel P] {a : ℝ} (ha : 0 < a)
    {f : X → ℝ} {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (x : X) :
    ‖rowLaplace P a f x‖ ≤ ∫ t, Real.exp (-a * t) * C ∂timeMeasure := by
  unfold rowLaplace
  refine norm_integral_le_of_norm_le ((integrable_discount ha).mul_const C) (.of_forall fun t => ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  let : IsMarkovKernel (pt P t.toNNReal) :=
    Kernel.IsMarkovKernel.map P (ContinuousMap.measurable_eval t.toNNReal)
  exact mul_le_mul_of_nonneg_left (norm_act_le _ hC x) (Real.exp_pos _).le

private theorem rowLaplace_memLp {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    (P : Kernel X (Path X)) [IsMarkovKernel P] (μ : Measure X) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0 < a) {f : X → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : MemLp (rowLaplace P a f) 2 μ :=
  MemLp.of_bound (measurable_rowLaplace P a hf).aestronglyMeasurable _
    (.of_forall (norm_rowLaplace_le P ha hC))

private theorem lp_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (g : Lp ℝ 2 μ) : Integrable g μ :=
  ((Lp.memLp g).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl

/-- Moving the scalar discount integral through an L² pairing requires only fixed-time
representatives. The time-space product is integrated against the finite value measure. -/
private theorem pair_integral_row {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (g : Lp ℝ 2 μ)
    {a : ℝ} (ha : 0 < a) {r : ℝ → X → ℝ} {C : ℝ}
    (hC : ∀ t x, ‖r t x‖ ≤ C) (hr : Measurable (uncurry r))
    (U : ℝ → Lp ℝ 2 μ) (hU : Integrable U timeMeasure)
    (hrep : ∀ᵐ t ∂timeMeasure, ⇑(U t) =ᵐ[μ] fun x => Real.exp (-a * t) * r t x) :
    inner ℝ g (∫ t, U t ∂timeMeasure) =
      ∫ x, g x * (∫ t, Real.exp (-a * t) * r t x ∂timeMeasure) ∂μ := by
  let Q (p : ℝ × X) := g p.2 * (Real.exp (-a * p.1) * r p.1 p.2)
  have hg := lp_integrable g
  have hQi : Integrable Q (timeMeasure.prod μ) := by
    have hd := ((integrable_discount ha).mul_const C).mul_prod hg.norm
    refine hd.mono' ?_ ?_
    · exact ((Lp.stronglyMeasurable g).measurable.comp measurable_snd).mul
        ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul hr)
          |>.aestronglyMeasurable
    · refine .of_forall fun p => ?_
      change ‖g p.2 * (Real.exp (-a * p.1) * r p.1 p.2)‖ ≤
        (Real.exp (-a * p.1) * C) * ‖g p.2‖
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm ‖g p.2‖]
      gcongr
      exact hC _ _
  let l : Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ g
  change l (∫ t, U t ∂timeMeasure) = _
  rw [← l.integral_comp_comm hU]
  calc
    _ = ∫ t, ∫ x, Q (t,x) ∂μ ∂timeMeasure := by
      apply integral_congr_ae
      filter_upwards [hrep] with t ht
      change inner ℝ g (U t) = _
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      simp [Q, hx, mul_comm]
    _ = ∫ x, ∫ t, Q (t,x) ∂timeMeasure ∂μ := integral_integral_swap hQi
    _ = _ := by simp only [Q, integral_const_mul]

private instance Mw_probability : IsProbabilityMeasure Mw := Mw_eq_prod ▸ inferInstance

private theorem Mw_ac : Mw ≪ M := Measure.absolutelyContinuous_of_le_smul Mw_le

private abbrev pullBase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Lp E 2 palmLaw →ₗᵢ[ℝ] Lp E 2 Mw :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.snd
    (by rw [Mw_eq_prod]; exact measurePreserving_snd)

private theorem pullBase_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Lp E 2 palmLaw) : (pullBase g : Lab → E) =ᵐ[Mw] fun q => g q.2 :=
  Lp.coeFn_compMeasurePreserving g _

private theorem act_projected {f : Conf → ℝ} (hf : Measurable f) (q : Lab)
    (hq : (Pxy q).map envPath = envKernel q.2) (t : ℝ≥0) :
    act (pt Pxy t) (f ∘ Prod.snd) q = act (K t) f q.2 := by
  rw [pathAct_eq Pxy (hf.comp measurable_snd), K, pathAct_eq envKernel hf, ← hq]
  exact (integral_map (f := fun y : EnvPath => f (y t)) measurable_envPath.aemeasurable
    (hf.comp (ContinuousMap.measurable_eval t)).aestronglyMeasurable).symm

private theorem restrict_resolvent_row {a : ℝ} (ha : 0 < a)
    {f : Lab → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ q, ‖f q‖ ≤ C) (hf₂ : MemLp f 2 M) :
    ⇑(restrictValue (coupledForm.resolvent a ha (hf₂.toLp f))) =ᵐ[Mw] rowLaplace Pxy a f := by
  let v := hf₂.toLp f
  let u := rowLaplace_memLp Pxy Mw ha hf hC
  have he : restrictValue (coupledForm.resolvent a ha v) = u.toLp (rowLaplace Pxy a f) := by
    apply ext_inner_left ℝ
    intro g
    let U (t : ℝ) := restrictValue (Real.exp (-a*t) • coupledForm.semigroup t.toNNReal v)
    have hI := coupledForm.integrableOn_laplace_semigroup ha v
    have hrep : ∀ᵐ t ∂timeMeasure, ⇑(U t) =ᵐ[Mw]
        fun q => Real.exp (-a * t) * act (pt Pxy t.toNNReal) f q := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := 0))] with t ht
      have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
      obtain ⟨_, Y, hY, hQC, hWhole⟩ := RootedEndpoints.ginInf_coupled_path.1
      have hrow := Mw_ac.ae_eq ((hQC t.toNNReal ht' f hf
        ⟨C, fun q => by simpa only [Real.norm_eq_abs] using hC q⟩ hf₂).2.2)
      have href := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top Mw_le
        (Real.exp (-a*t) • coupledForm.semigroup t.toNNReal v)
      filter_upwards [href, hrow,
        Mw_ac.ae_eq (Lp.coeFn_smul (Real.exp (-a*t)) (coupledForm.semigroup t.toNNReal v))]
        with q hq hr hs
      exact hq.trans (hs.trans (congrArg (fun y : ℝ => Real.exp (-a*t) * y) hr))
    have hh := pair_integral_row g ha
      (fun t q => norm_act_le (pt Pxy t.toNNReal) hC q) (measurable_pathAct Pxy hf)
      U (restrictValue.integrable_comp hI) hrep
    have hU : (∫ t, U t ∂timeMeasure) = restrictValue (coupledForm.resolvent a ha v) := by
      rw [restrictValue.integral_comp_comm hI]
      exact congrArg restrictValue (coupledForm.laplace_semigroup ha v)
    rw [hU] at hh
    rw [hh, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [u.coeFn_toLp] with q hq
    simp [rowLaplace, hq, mul_comm]
  rw [he]
  exact u.coeFn_toLp

open private memLp_scaled_product from Ginibre.Dyn.CoupledCore

private theorem cut_bound (n : ℕ) (z : ℂ) : 0 ≤ tagCut n z ∧ tagCut n z ≤ 1 :=
  ⟨tagBump.nonneg, tagBump.le_one⟩

private def cutTest (f : BoundedContinuousFunction Conf ℝ) (n : ℕ) (q : Lab) : ℝ :=
  tagCut n q.1 * f q.2

private theorem cutTest_continuous (f : BoundedContinuousFunction Conf ℝ) (n : ℕ) :
    Continuous (cutTest f n) :=
  ((tagCut_smooth n).continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)

private theorem cutTest_bound (f : BoundedContinuousFunction Conf ℝ) (n : ℕ) (q : Lab) :
    ‖cutTest f n q‖ ≤ ‖f‖ := by
  rw [cutTest, norm_mul, Real.norm_of_nonneg (cut_bound n q.1).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (cut_bound n q.1).2).trans
    (f.norm_coe_le_norm _)

private theorem cutTest_memLp (f : BoundedContinuousFunction Conf ℝ) (n : ℕ) :
    MemLp (cutTest f n) 2 M := by
  let : IsFiniteMeasureOnCompacts tagMeasure :=
    IsFiniteMeasureOnCompacts.smul volume ENNReal.ofReal_ne_top
  have htag := (tagCut_smooth n).continuous.memLp_of_hasCompactSupport
    (μ := tagMeasure) (p := 2) (tagCut_compact n)
  have henv : MemLp (f : Conf → ℝ) 2 palmLaw :=
    MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖ (.of_forall f.norm_coe_le_norm)
  exact memLp_scaled_product htag henv

private def cutValue (f : BoundedContinuousFunction Conf ℝ) (n : ℕ) : XH :=
  (cutTest_memLp f n).toLp (cutTest f n)

private abbrev palmTest (f : BoundedContinuousFunction Conf ℝ) : V :=
  BoundedContinuousFunction.toLp 2 palmLaw ℝ f

private theorem cutValue_tendsto (f : BoundedContinuousFunction Conf ℝ) :
    Tendsto (fun n => restrictValue (cutValue f n)) atTop
      (𝓝 (pullBase (palmTest f))) := by
  let v (n : ℕ) := (cutTest_memLp f n).of_measure_le_smul ENNReal.ofReal_ne_top Mw_le
  have hfp : MemLp (fun q : Lab => f q.2) 2 Mw :=
    MemLp.of_bound (f.continuous.comp continuous_snd).aestronglyMeasurable ‖f‖
      (.of_forall fun _ => f.norm_coe_le_norm _)
  have he' : pullBase (palmTest f) = hfp.toLp (fun q => f q.2) := by
    apply Lp.ext
    refine (pullBase_ae (palmTest f)).trans ?_
    have hs : MeasurePreserving (Prod.snd : Lab → Conf) Mw palmLaw := by
      rw [Mw_eq_prod]; exact measurePreserving_snd
    exact (hs.quasiMeasurePreserving.ae_eq_comp
      (BoundedContinuousFunction.coeFn_toLp 2 palmLaw ℝ f)).trans hfp.coeFn_toLp.symm
  have he (n : ℕ) : restrictValue (cutValue f n) = (v n).toLp (cutTest f n) := by
    apply Lp.ext
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top Mw_le (cutValue f n)).trans
      ((Mw_ac.ae_eq (cutTest_memLp f n).coeFn_toLp).trans (v n).coeFn_toLp.symm)
  simp_rw [he, he']
  apply tendsto_toLp_of_real_dominated v hfp (memLp_const (2 * ‖f‖))
  · intro n
    refine .of_forall fun q => (norm_sub_le _ _).trans ?_
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ‖f‖), two_mul]
    exact add_le_add (cutTest_bound f n q) (f.norm_coe_le_norm q.2)
  · exact .of_forall fun q => by
      simpa only [cutTest, one_mul] using (tagCut_tendsto q.1).mul_const (f q.2)

private theorem rowLaplace_cut_tendsto (f : BoundedContinuousFunction Conf ℝ) {a : ℝ}
    (ha : 0 < a) (q : Lab) :
    Tendsto (fun n => rowLaplace Pxy a (cutTest f n) q) atTop
      (𝓝 (rowLaplace Pxy a (f ∘ Prod.snd) q)) := by
  unfold rowLaplace
  apply tendsto_integral_of_dominated_convergence (fun t => Real.exp (-a*t) * ‖f‖)
  · intro n
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      ((measurable_pathAct Pxy (cutTest_continuous f n).measurable).comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  · exact (integrable_discount ha).mul_const ‖f‖
  · intro n
    refine .of_forall fun t => ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (norm_act_le _ (cutTest_bound f n) q) (Real.exp_pos _).le
  · refine .of_forall fun t => Tendsto.const_mul _ ?_
    unfold act
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · exact fun n => (cutTest_continuous f n).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => .of_forall (cutTest_bound f n)
    · exact .of_forall fun x => by
        simpa only [cutTest, one_mul, Function.comp_apply] using (tagCut_tendsto x.1).mul_const (f x.2)

private theorem lifted_resolvent_tendsto (f : BoundedContinuousFunction Conf ℝ) {a : ℝ}
    (ha : 0 < a) :
    let b := rowLaplace_memLp envKernel palmLaw ha f.continuous.measurable f.norm_coe_le_norm
    Tendsto (fun n => restrictValue (coupledForm.resolvent a ha (cutValue f n))) atTop
      (𝓝 (pullBase (b.toLp (rowLaplace envKernel a f)))) := by
  dsimp only
  let B := ∫ t, Real.exp (-a*t) * ‖f‖ ∂timeMeasure
  have hB : 0 ≤ B := integral_nonneg fun _ => by positivity
  let u (n : ℕ) := rowLaplace_memLp Pxy Mw ha (cutTest_continuous f n).measurable (cutTest_bound f n)
  let u' := rowLaplace_memLp envKernel palmLaw ha f.continuous.measurable f.norm_coe_le_norm
  let target : Lab → ℝ := fun q => rowLaplace envKernel a f q.2
  have htarget : MemLp target 2 Mw :=
    MemLp.of_bound ((measurable_rowLaplace envKernel a f.continuous.measurable).comp
      measurable_snd).aestronglyMeasurable B
      (.of_forall fun q => norm_rowLaplace_le envKernel ha f.norm_coe_le_norm q.2)
  have he' : pullBase (u'.toLp (rowLaplace envKernel a f)) = htarget.toLp target := by
    apply Lp.ext
    refine (pullBase_ae _).trans ?_
    have hs : MeasurePreserving (Prod.snd : Lab → Conf) Mw palmLaw := by
      rw [Mw_eq_prod]; exact measurePreserving_snd
    exact (hs.quasiMeasurePreserving.ae_eq_comp u'.coeFn_toLp).trans htarget.coeFn_toLp.symm
  have he (n : ℕ) : restrictValue (coupledForm.resolvent a ha (cutValue f n)) =
      (u n).toLp (rowLaplace Pxy a (cutTest f n)) := by
    apply Lp.ext
    exact (restrict_resolvent_row ha (cutTest_continuous f n).measurable
      (cutTest_bound f n) (cutTest_memLp f n)).trans (u n).coeFn_toLp.symm
  simp_rw [he, he']
  apply tendsto_toLp_of_real_dominated u htarget (memLp_const (2 * B))
  · intro n
    refine .of_forall fun q => (norm_sub_le _ _).trans ?_
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2*B), two_mul]
    exact add_le_add (norm_rowLaplace_le Pxy ha (cutTest_bound f n) q)
      (norm_rowLaplace_le envKernel ha f.norm_coe_le_norm q.2)
  · filter_upwards [Mw_ac.ae_le ae_projected_row] with q hq
    convert rowLaplace_cut_tendsto f ha q using 2
    unfold target rowLaplace
    congr 1
    funext t
    rw [act_projected f.continuous.measurable q hq]
    rfl

private def weightSolve (a : ℝ) (ha : 0 < a) : XH →L[ℝ] Triplew :=
  restrictTriple.comp ((coupledForm.incl.prod (CoupledForm.tagDer.prod CoupledForm.otherDer)).comp
    (coupledForm.solve a ha))

private theorem weightSolve_norm (a : ℝ) (ha : 2 ≤ a) (h : XH) :
    ‖weightSolve a (lt_of_lt_of_le (by norm_num) ha) h‖ ≤ 4 * ‖restrictValue h‖ := by
  let z := weightSolve a (lt_of_lt_of_le (by norm_num) ha) h
  let S := ‖z.1‖ ^ 2 + ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hbound : Real.sqrt S ≤ 4 * ‖restrictValue h‖ :=
    WeightedCoupledSolve.weighted_solve_norm_le a ha h
  refine le_trans ?_ hbound
  change ‖z‖ ≤ Real.sqrt S
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
  constructor
  · exact (Real.le_sqrt (norm_nonneg _) hS).mpr
      (by dsimp [S]; nlinarith [sq_nonneg ‖z.2.1‖,sq_nonneg ‖z.2.2‖])
  · constructor
    · exact (Real.le_sqrt (norm_nonneg _) hS).mpr
        (by dsimp [S]; nlinarith [sq_nonneg ‖z.1‖,sq_nonneg ‖z.2.2‖])
    · exact (Real.le_sqrt (norm_nonneg _) hS).mpr
        (by dsimp [S]; nlinarith [sq_nonneg ‖z.1‖,sq_nonneg ‖z.2.1‖])

set_option maxHeartbeats 900000 in
private theorem weighted_limit (a : ℝ) (ha : 2 ≤ a) (f : BoundedContinuousFunction Conf ℝ) :
    let ha' : 0 < a := lt_of_lt_of_le (by norm_num) ha
    let b := rowLaplace_memLp envKernel palmLaw ha' f.continuous.measurable f.norm_coe_le_norm
    ∃ z ∈ weightedGraph, hasIndependentValue (b.toLp (rowLaplace envKernel a f)) z ∧
      ∀ v ∈ weightedGraph, weightedBilinear a z v = inner ℝ (pullBase (palmTest f)) v.1 := by
  let ha' : 0 < a := lt_of_lt_of_le (by norm_num) ha
  let b := rowLaplace_memLp envKernel palmLaw ha' f.continuous.measurable f.norm_coe_le_norm
  let z (n : ℕ) := weightSolve a ha' (cutValue f n)
  have hcut := cutValue_tendsto f
  have hc : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hcut.cauchySeq (ε/4) (by positivity)
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    have h := hN m hm n hn
    rw [dist_eq_norm, ← map_sub] at h
    exact (weightSolve_norm a ha _).trans_lt (by linarith)
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hc
  have hz (n : ℕ) : z n ∈ weightedGraph := (WeightedCoupledSolve.weightedSolveTarget a ha _).1
  have huw : u ∈ weightedGraph :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hu (.of_forall hz)
  refine ⟨u,huw,?_,?_⟩
  · have hval : u.1 = pullBase (b.toLp (rowLaplace envKernel a f)) :=
      tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hu)
        (lifted_resolvent_tendsto f ha')
    rw [show hasIndependentValue _ u ↔ _ =ᵐ[Mw] _ from Iff.rfl, hval]
    exact pullBase_ae _
  · intro v hv
    have hR : Tendsto (fun n => inner ℝ (restrictValue (cutValue f n)) v.1)
        atTop (𝓝 (inner ℝ (pullBase (palmTest f)) v.1)) :=
      hcut.inner (𝕜 := ℝ) tendsto_const_nhds
    have hL : Tendsto (fun n => weightedBilinear a (z n) v) atTop (𝓝 (weightedBilinear a u v)) :=
      ((WeightedCoupledSolve.continuous_weightedBilinear a).comp
        (continuous_id.prodMk (continuous_const (y := v)))).continuousAt.tendsto.comp hu
    have hr (n : ℕ) : weightedBilinear a (z n) v =
        inner ℝ (restrictValue (cutValue f n)) v.1 :=
      (WeightedCoupledSolve.weightedSolveTarget a ha _).2.1 v hv
    exact tendsto_nhds_unique hL (hR.congr (fun n => (hr n).symm))

private abbrev pullPointed :
    ZSlot →ₗᵢ[ℝ] Zw :=
  Lp.compMeasurePreservingₗᵢ ℝ
    (fun p : PointedLab => (p.1.2,p.2))
    (by
      let : SFinite GinInst.νs := CoupledCoordinates.sFinite_palm_pointed
      exact (measurePreserving_snd (μ := tagMeasureW) (ν := GinInst.νs)).comp
        measurePreserving_weighted_pointed_assoc)

private theorem pullPointed_ae (z : ZSlot) :
    (pullPointed z : PointedLab → ℂ) =ᵐ[Msw] fun p => z (p.1.2,p.2) :=
  Lp.coeFn_compMeasurePreserving z _

private theorem independent_coordinates (u : RelDom) :
    independentLift u = (pullBase (relativeForm.incl u), -pullBase (commonDer u),
      pullPointed (occDer u)) := by
  obtain ⟨h₀,h₁,h₂⟩ := independentLift_representatives u
  refine Prod.ext (Lp.ext (h₀.trans (pullBase_ae _).symm)) (Prod.ext ?_
    (Lp.ext (h₂.trans (pullPointed_ae _).symm)))
  apply Lp.ext
  exact h₁.trans (((Lp.coeFn_neg _).trans ((pullBase_ae (commonDer u)).neg)).symm)

private theorem weightedBilinear_independent (a : ℝ) (u v : RelDom) :
    weightedBilinear a (independentLift u) (independentLift v) =
      relativeForm.energy u v + a * inner ℝ (relativeForm.incl u) (relativeForm.incl v) := by
  have hm : (∫ q : Lab, inner ℝ ((independentLift u).2.1 q)
      ((independentLift v).1 q • logGrad q.1) ∂Mw) = 0 := by
    have he : (∫ q : Lab, inner ℝ ((independentLift u).2.1 q)
        ((independentLift v).1 q • logGrad q.1) ∂Mw) =
      ∫ q : Lab, inner ℝ (-(commonDer u q.2)) ((relativeForm.incl v q.2) • logGrad q.1) ∂Mw := by
      apply integral_congr_ae
      filter_upwards [(independentLift_representatives u).2.1,
        (independentLift_representatives v).1] with q hu hv
      rw [hu,hv]
    rw [he]
    have hw : Measurable (fun q : Lab => ENNReal.ofReal (weight q.1)) :=
      (weight_contDiff.continuous.measurable.comp measurable_fst).ennreal_ofReal
    rw [Mw, integral_withDensity_eq_integral_toReal_smul hw
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    let g (η : Conf) := (relativeForm.incl v η) • (-(commonDer u η))
    have hgi : Integrable g palmLaw :=
      ((Lp.memLp (relativeForm.incl v)).smul (Lp.memLp (commonDer u)).neg :
        MemLp g 1 palmLaw).integrable le_rfl
    have hE : (∫ q : Lab, (ENNReal.ofReal (weight q.1)).toReal •
          inner ℝ (-(commonDer u q.2)) ((relativeForm.incl v q.2) • logGrad q.1) ∂M) =
        ∫ q : Lab, inner ℝ (gradient weight q.1) (g q.2) ∂M := by
      apply integral_congr_ae
      refine .of_forall fun q => ?_
      change (ENNReal.ofReal (weight q.1)).toReal •
        inner ℝ (-(commonDer u q.2)) ((relativeForm.incl v q.2) • logGrad q.1) =
          inner ℝ (gradient weight q.1) ((relativeForm.incl v q.2) • (-(commonDer u q.2)))
      rw [gradient_weight, ENNReal.toReal_ofReal (weight_pos q.1).le, smul_eq_mul,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (logGrad q.1)]
    rw [hE]
    change (∫ q : ℂ × Conf, innerSL ℝ (gradient weight q.1) (g q.2)
      ∂(tagMeasure.prod (palmLaw : Measure Conf))) = 0
    rw [integral_prod_bilin (innerSL ℝ) integrable_gradient_weight hgi, integral_gradient_weight]
    simp
  unfold weightedBilinear
  rw [hm, add_zero, independent_coordinates u, independent_coordinates v]
  change a * inner ℝ (pullBase (relativeForm.incl u)) (pullBase (relativeForm.incl v)) +
    (1/2 : ℝ) * (inner ℝ (-pullBase (commonDer u)) (-pullBase (commonDer v)) +
      inner ℝ (pullPointed (occDer u)) (pullPointed (occDer v))) = _
  rw [inner_neg_neg, LinearIsometry.inner_map_map, LinearIsometry.inner_map_map,
    LinearIsometry.inner_map_map]
  linarith [relativePin.2 u v]

/-- A.5 at the actual rooted environment rows and the pinned relative resolvent. -/
theorem projectedResolventTarget : ProjectedResolventTarget := by
  intro f a ha
  let ha' : 0 < a := lt_of_lt_of_le (by norm_num) ha
  let b := rowLaplace_memLp envKernel palmLaw ha' f.continuous.measurable f.norm_coe_le_norm
  obtain ⟨z,hz,hv,he⟩ := weighted_limit a ha f
  obtain ⟨u,hu,hrep,henergy⟩ := weightedIndependent_eq_pinned_energy
    (b.toLp (rowLaplace envKernel a f)) hz hv
  have hLift := independentTriple_unique (u := u) hz (hu ▸ hv)
  have hsolve : u = relativeForm.solve a ha' (palmTest f) := by
    apply relativeForm.solve_unique ha'
    intro v
    have h := he (independentLift v) (independentLift_mem_weighted v)
    rw [hLift, weightedBilinear_independent, independent_coordinates] at h
    change _ = inner ℝ (pullBase (palmTest f)) (pullBase (relativeForm.incl v)) at h
    rwa [LinearIsometry.inner_map_map] at h
  change rowLaplace envKernel a f =ᵐ[palmLaw] ⇑(relativeForm.resolvent a ha' (palmTest f))
  have hval : relativeForm.resolvent a ha' (palmTest f) = b.toLp (rowLaplace envKernel a f) := by
    change relativeForm.incl (relativeForm.solve a ha' (palmTest f)) = _
    rw [← hsolve]
    exact hu
  rw [hval]
  exact b.coeFn_toLp.symm

open scoped ProbabilityTheory

private abbrev twoPoint (t : ℝ≥0) : Measure (Conf × Conf) :=
  (palmLaw : Measure Conf) ⊗ₘ K t

private theorem twoPoint_fst (t : ℝ≥0) :
    MeasurePreserving Prod.fst (twoPoint t) palmLaw :=
  ⟨measurable_fst, Measure.fst_compProd _ _⟩

private theorem twoPoint_snd (t : ℝ≥0) :
    MeasurePreserving Prod.snd (twoPoint t) palmLaw :=
  ⟨measurable_snd, (Measure.snd_compProd _ _).trans (K_stationary t)⟩

private theorem row_integrable (t : ℝ≥0) (f : V) :
    ∀ᵐ η ∂palmLaw, Integrable f (K t η) :=
  Measure.ae_integrable_of_integrable_comp (κ := K t) (μ := palmLaw)
    (by rw [show (K t) ∘ₘ (palmLaw : Measure Conf) = palmLaw from K_stationary t]; exact lp_integrable f)

private theorem row_congr (t : ℝ≥0) {f g : Conf → ℝ} (h : f =ᵐ[palmLaw] g) :
    ∀ᵐ η ∂palmLaw, f =ᵐ[K t η] g :=
  Measure.ae_ae_of_ae_comp (κ := K t) (μ := palmLaw)
    (by rw [show (K t) ∘ₘ (palmLaw : Measure Conf) = palmLaw from K_stationary t]; exact h)

private theorem lintegral_sq_le (t : ℝ≥0) (η : Conf) {f : Conf → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂K t η)^2 ≤ ∫⁻ y, f y ^ 2 ∂K t η := by
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (K t η)
    (Real.holderConjugate_iff.mpr (by norm_num : (1 : ℝ) < 2 ∧ 2⁻¹ + 2⁻¹ = (1 : ℝ)))
    hf.aemeasurable (g := fun _ => 1) measurable_const.aemeasurable
  have h : (∫⁻ y, f y ∂K t η) ≤ (∫⁻ y, f y ^ 2 ∂K t η) ^ (1 / (2 : ℝ)) := by
    simpa [ENNReal.rpow_two] using hh
  refine (pow_le_pow_left' h 2).trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem row_norm (t : ℝ≥0) (f : V) :
    eLpNorm (act (K t) f) 2 palmLaw ≤ eLpNorm f 2 palmLaw := by
  have hf := (Lp.stronglyMeasurable f).measurable
  have hm := ClosedForm.measurable_act (K t) hf
  have h : (∫⁻ η, ‖act (K t) f η‖ₑ ^ 2 ∂palmLaw) ≤ ∫⁻ y, ‖f y‖ₑ ^ 2 ∂palmLaw := by
    calc
      _ ≤ ∫⁻ η, ∫⁻ y, ‖f y‖ₑ ^ 2 ∂K t η ∂palmLaw :=
        lintegral_mono fun η =>
          (pow_le_pow_left' (enorm_integral_le_lintegral_enorm (μ := K t η) f) 2).trans
            (lintegral_sq_le t η hf.enorm)
      _ = _ := by
        rw [← Measure.lintegral_bind (K t).aemeasurable (hf.enorm.pow_const 2).aemeasurable,
          K_stationary]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  simpa [ENNReal.rpow_two] using h

private theorem row_memLp (t : ℝ≥0) (f : V) : MemLp (act (K t) f) 2 palmLaw :=
  (row_norm t f).trans_lt (Lp.memLp f)

private def kernelLinear (t : ℝ≥0) : V →ₗ[ℝ] V where
  toFun f := (row_memLp t f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(row_memLp t (f+g)).coeFn_toLp,
      Lp.coeFn_add ((row_memLp t f).toLp _) ((row_memLp t g).toLp _),
      (row_memLp t f).coeFn_toLp, (row_memLp t g).coeFn_toLp, row_congr t (Lp.coeFn_add f g),
      row_integrable t f, row_integrable t g] with η h₁ h₂ h₃ h₄ h₅ h₆ h₇
    simp only [h₁,h₂,Pi.add_apply,h₃,h₄,act]
    exact (integral_congr_ae h₅).trans (integral_add h₆ h₇)
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(row_memLp t (c • f)).coeFn_toLp, Lp.coeFn_smul c ((row_memLp t f).toLp _),
      (row_memLp t f).coeFn_toLp,row_congr t (Lp.coeFn_smul c f)] with η h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply,h₁,h₂,Pi.smul_apply,h₃,act]
    exact (integral_congr_ae h₄).trans (integral_smul c _)

/-- Cauchy–Schwarz on the rows and Palm invariance give the L² contraction. -/
private def kernelL2 (t : ℝ≥0) : V →L[ℝ] V :=
  (kernelLinear t).mkContinuous 1 fun f => by
    change ‖(row_memLp t f).toLp _‖ ≤ 1 * ‖f‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp f).ne (row_norm t f)

private theorem kernelL2_ae (t : ℝ≥0) (f : V) :
    ⇑(kernelL2 t f) =ᵐ[palmLaw] act (K t) f := (row_memLp t f).coeFn_toLp

private theorem kernelL2_bounded_ae (t : ℝ≥0) (f : BoundedContinuousFunction Conf ℝ) :
    ⇑(kernelL2 t (palmTest f)) =ᵐ[palmLaw] act (K t) f := by
  have h : (palmTest f : Conf → ℝ) =ᵐ[palmLaw] f :=
    BoundedContinuousFunction.coeFn_toLp 2 palmLaw ℝ f
  have h' : ∀ᵐ η ∂palmLaw, ⇑(palmTest f) =ᵐ[K t η] f :=
    Measure.ae_ae_of_ae_comp (κ := K t) (μ := palmLaw) (by rw [K_stationary]; exact h)
  filter_upwards [kernelL2_ae t (palmTest f), h'] with η hη hf
  exact hη.trans (integral_congr_ae hf)

private theorem row_continuous (f : BoundedContinuousFunction Conf ℝ) (η : Conf) :
    Continuous (fun t : ℝ≥0 => act (K t) f η) := by
  apply continuous_iff_seqContinuous.mpr
  intro s t hs
  simp_rw [K, pathAct_eq envKernel f.continuous.measurable]
  exact tendsto_integral_of_dominated_convergence (μ := envKernel η) (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp (ContinuousMap.measurable_eval (s n))).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun w => f.norm_coe_le_norm (w (s n)))
    (.of_forall fun w => (f.continuous.comp w.continuous).continuousAt.tendsto.comp hs)

private theorem kernelL2_bounded_continuous (f : BoundedContinuousFunction Conf ℝ) :
    Continuous (fun t => kernelL2 t (palmTest f)) := by
  apply continuous_iff_seqContinuous.mpr
  intro s t hs
  let b (r : ℝ≥0) : MemLp (act (K r) f) 2 palmLaw :=
    MemLp.of_bound (ClosedForm.measurable_act _ f.continuous.measurable).aestronglyMeasurable
      ‖f‖ (.of_forall (norm_act_le _ f.norm_coe_le_norm))
  have he (r : ℝ≥0) : kernelL2 r (palmTest f) = (b r).toLp (act (K r) f) :=
    Lp.ext ((kernelL2_bounded_ae r f).trans (b r).coeFn_toLp.symm)
  simp_rw [he]
  apply tendsto_toLp_of_real_dominated (fun n => b (s n)) (b t) (memLp_const (2 * ‖f‖))
  · intro n
    refine .of_forall fun η => (norm_sub_le _ _).trans ?_
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ‖f‖), two_mul]
    exact add_le_add (norm_act_le _ f.norm_coe_le_norm η) (norm_act_le _ f.norm_coe_le_norm η)
  · exact .of_forall fun η => (row_continuous f η).continuousAt.tendsto.comp hs

private theorem kernelL2_bounded_bound (f : BoundedContinuousFunction Conf ℝ) (t : ℝ≥0) :
    ‖kernelL2 t (palmTest f)‖ ≤ ‖f‖ := by
  have h := (kernelL2_bounded_ae t f).mono fun η hη => hη ▸ norm_act_le _ f.norm_coe_le_norm η
  have hm : measureUnivNNReal (palmLaw : Measure Conf) = 1 :=
    ENNReal.coe_injective (by rw [coe_measureUnivNNReal, measure_univ, ENNReal.coe_one])
  simpa only [hm, NNReal.coe_one, Real.one_rpow, one_mul] using
    Lp.norm_le_of_ae_bound (norm_nonneg f) h

private theorem kernelL2_laplace (f : BoundedContinuousFunction Conf ℝ) {a : ℝ} (ha : 2 ≤ a) :
    (∫ t, Real.exp (-a * t) • kernelL2 t.toNNReal (palmTest f) ∂timeMeasure) =
      relativeForm.resolvent a (lt_of_lt_of_le (by norm_num) ha) (palmTest f) := by
  let ha' : 0 < a := lt_of_lt_of_le (by norm_num) ha
  let U (t : ℝ) := Real.exp (-a * t) • kernelL2 t.toNNReal (palmTest f)
  have hU : Integrable U timeMeasure := by
    refine ((integrable_discount ha').mul_const ‖f‖).mono' ?_ (.of_forall fun t => ?_)
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        ((kernelL2_bounded_continuous f).comp continuous_real_toNNReal)).aestronglyMeasurable
    · dsimp [U]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      gcongr
      exact kernelL2_bounded_bound f _
  apply ext_inner_left ℝ
  intro g
  have he : ∀ᵐ t ∂timeMeasure, ⇑(U t) =ᵐ[palmLaw]
      fun η => Real.exp (-a * t) * act (K t.toNNReal) f η := by
    refine .of_forall fun t => ?_
    filter_upwards [Lp.coeFn_smul (Real.exp (-a * t)) (kernelL2 t.toNNReal (palmTest f)),
      kernelL2_bounded_ae t.toNNReal f] with η hη hf
    exact hη.trans (congrArg (fun x : ℝ => Real.exp (-a * t) * x) hf)
  rw [pair_integral_row g ha' (fun t => norm_act_le (K t.toNNReal) f.norm_coe_le_norm)
    (measurable_pathAct envKernel f.continuous.measurable) U hU he, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [projectedResolventTarget f a ha] with η hη
  change rowLaplace envKernel a f η = _ at hη
  change g η * rowLaplace envKernel a f η = relativeForm.resolvent a ha' (palmTest f) η * g η
  rw [hη, mul_comm]

private theorem kernelL2_eq_bounded (f : BoundedContinuousFunction Conf ℝ) (t : ℝ≥0) :
    kernelL2 t (palmTest f) = relativeForm.semigroup t (palmTest f) := by
  apply ext_inner_left ℝ
  intro g
  let p : ℝ → ℝ := fun r => inner ℝ g (kernelL2 r.toNNReal (palmTest f))
  let s : ℝ → ℝ := fun r => inner ℝ g (relativeForm.semigroup r.toNNReal (palmTest f))
  have hp : Continuous p := continuous_const.inner
    ((kernelL2_bounded_continuous f).comp continuous_real_toNNReal)
  have hs : Continuous s := continuous_const.inner
    ((relativeForm.semigroup_continuous _).comp continuous_real_toNNReal)
  have hbd (r : ℝ) (_ : 0 ≤ r) :
      ‖p r‖ ≤ max (‖g‖ * ‖f‖) (‖g‖ * ‖palmTest f‖) ∧
      ‖s r‖ ≤ max (‖g‖ * ‖f‖) (‖g‖ * ‖palmTest f‖) := by
    constructor
    · exact (norm_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_left (kernelL2_bounded_bound f _) (norm_nonneg _)).trans (le_max_left _ _)
    · exact (norm_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_left (relativeForm.semigroup_bound _ _) (norm_nonneg _)).trans
          (le_max_right _ _)
  have h := ScalarLaplaceUniqueness.eqOn_of_laplace_eq_at_nat_add_two
    hp.continuousOn hs.continuousOn hbd (fun n => by
      let a : ℝ := 2 + (n : ℝ)
      have ha : 2 ≤ a := le_add_of_nonneg_right (Nat.cast_nonneg n)
      let ha' : 0 < a := lt_of_lt_of_le (by norm_num) ha
      let U (t : ℝ) := Real.exp (-a*t) • kernelL2 t.toNNReal (palmTest f)
      have hU : Integrable U timeMeasure := by
        refine ((integrable_discount ha').mul_const ‖f‖).mono' ?_ (.of_forall fun t => ?_)
        · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
            ((kernelL2_bounded_continuous f).comp continuous_real_toNNReal)).aestronglyMeasurable
        · exact (norm_smul _ _).trans_le <| by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            gcongr
            exact kernelL2_bounded_bound f _
      let l : V →L[ℝ] ℝ := innerSL ℝ g
      calc
        _ = l (∫ t, U t ∂timeMeasure) := by
          rw [← l.integral_comp_comm hU]
          simp only [U, p, l, innerSL_apply_apply, real_inner_smul_right]
          rfl
        _ = l (relativeForm.resolvent a ha' (palmTest f)) :=
          congrArg l (kernelL2_laplace f ha)
        _ = _ := by
          rw [← relativeForm.laplace_semigroup ha' (palmTest f),
            ← l.integral_comp_comm (relativeForm.integrableOn_laplace_semigroup ha' _)]
          simp only [s, l, innerSL_apply_apply, real_inner_smul_right]
          rfl)
  simpa [p,s] using h (show (t : ℝ) ∈ Ici 0 from t.2)

/-- A.6. The actual pinned environment rows represent the dD2a semigroup on all of L². -/
theorem kernelRepresents (t : ℝ≥0) (f : V) :
    ⇑(relativeForm.semigroup t f) =ᵐ[palmLaw] act (K t) f := by
  have he : kernelL2 t f = relativeForm.semigroup t f := by
    have hd := BoundedContinuousFunction.toLp_denseRange ℝ (palmLaw : Measure Conf) ℝ
      (p := 2) (by norm_num)
    exact hd.induction_on f (isClosed_eq (kernelL2 t).continuous (relativeForm.semigroup t).continuous)
      (kernelL2_eq_bounded · t)
  rw [← he]
  exact kernelL2_ae t f

private abbrev weightedPaths : Measure JointCovariance.JointPath := Mw.bind Pxy

private theorem weightedPaths_root : weightedPaths.map JointCovariance.rootPath = RootLaw.rootLaw := by
  let h (x : ℂ) := ENNReal.ofReal (weight x)
  have hh : Measurable h := weight_contDiff.continuous.measurable.ennreal_ofReal
  have hn : ∫⁻ x, h x ∂tagMeasure = 1 := by
    change (∫⁻ x, ENNReal.ofReal (weight x) ∂tagMeasure) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal weight_integrable (.of_forall fun x => (weight_pos x).le),
      integral_weight, ENNReal.ofReal_one]
  have H := MarkedIdentity.ginInf_marked_competitor
  change (RootLaw.weightedJoint h).map JointCovariance.rootPath = _
  rw [← RootLaw.initial_weightedJoint H hh]
  exact RootLaw.endpoint_weight_removal H 0 hh hn

private theorem weightedPaths_eval_ac (s : ℝ≥0) :
    weightedPaths.map (fun w => w s) ≪ M := by
  let h (x : ℂ) := ENNReal.ofReal (weight x)
  change (RootLaw.weightedJoint h).map (fun w => w s) ≪ M
  exact Measure.absolutelyContinuous_of_le_smul
    (RootLaw.weightedJoint_eval_le MarkedIdentity.ginInf_marked_competitor
      (fun x => ENNReal.ofReal_le_ofReal (weight_le x)) s)

/-- Under the count-rooted law, the two-time environment law is the Palm law
followed by the actual environment row at the elapsed time. -/
theorem rootLaw_twoPoint {s t : ℝ≥0} (hst : s ≤ t) :
    RootLaw.rootLaw.map (fun w => ((w s).2, (w t).2)) =
      (palmLaw : Measure Conf) ⊗ₘ K (t - s) := by
  apply Measure.ext_prod
  intro A B hA hB
  let r := t - s
  have hsr : s + r = t := add_tsub_cancel_of_le hst
  let e (j : ℝ≥0) (w : JointCovariance.JointPath) := (w j).2
  have he (j : ℝ≥0) : Measurable (e j) := (ContinuousMap.measurable_eval j).snd
  let As := e s ⁻¹' A
  let Br := e r ⁻¹' B
  have hmAs : MeasurableSet As := he s hA
  have hmBr : MeasurableSet Br := he r hB
  have hpast : MeasurableSet[DiffusionUniqueness.past s] As := by
    have hm : Measurable[DiffusionUniqueness.past s] (DiffusionUniqueness.ev (X := Lab) s) :=
      Measurable.of_comap_le (le_iSup
        (fun j : Iic s => MeasurableSpace.comap (DiffusionUniqueness.ev (X := Lab) j.val)
          inferInstance) ⟨s, mem_Iic.mpr le_rfl⟩)
    exact hm (measurable_snd hA)
  have hpre : (fun w : JointCovariance.JointPath => ((w s).2, (w t).2)) ⁻¹' (A ×ˢ B) =
      As ∩ DiffusionUniqueness.shift s ⁻¹' Br := by
    ext w
    change ((w s).2 ∈ A ∧ (w t).2 ∈ B) ↔ ((w s).2 ∈ A ∧ (w (s + r)).2 ∈ B)
    rw [hsr]
  have hsmap : weightedPaths.map (e s) = palmLaw := by
    have hp : e s ∘ JointCovariance.rootPath = e s := rfl
    rw [← hp, ← Measure.map_map (he s) JointCovariance.measurable_rootPath, weightedPaths_root]
    exact RootedEndpoints.ginInf_rootLaw.2.2.1 s
  have hmap : RootLaw.rootLaw.map (fun w => ((w s).2, (w t).2)) =
      weightedPaths.map (fun w => ((w s).2, (w t).2)) := by
    rw [← weightedPaths_root, Measure.map_map ((he s).prodMk (he t))
      JointCovariance.measurable_rootPath]
    rfl
  have hwhole : weightedPaths ((fun w : JointCovariance.JointPath => ((w s).2, (w t).2)) ⁻¹' (A ×ˢ B)) =
      ∫⁻ w in As, Pxy (w s) Br ∂weightedPaths := by
    have hme : Measurable (fun w : JointCovariance.JointPath => Pxy (w s) Br) :=
      (Pxy.measurable_coe hmBr).comp (ContinuousMap.measurable_eval s)
    have hmp := ((he s).prodMk (he t)) (hA.prod hB)
    rw [show weightedPaths = Mw.bind Pxy from rfl, Measure.bind_apply hmp Pxy.aemeasurable,
      ← lintegral_indicator hmAs, Measure.lintegral_bind Pxy.aemeasurable
        (hme.indicator hmAs).aemeasurable]
    obtain ⟨_, Y, hY, _, hw⟩ := RootedEndpoints.ginInf_coupled_path.1
    have hgood : ∀ᵐ q ∂M, q ∈ Y := ae_iff.mpr
      (DiffusionUniqueness.measure_zero_of_polar coupledForm hY.2.1)
    apply lintegral_congr_ae
    filter_upwards [Mw_ac.ae_le hgood] with q hq
    rw [hpre, lintegral_indicator hmAs]
    exact hw q hq s As hpast Br hmBr
  have hrow : ∀ᵐ q ∂M, Pxy q Br = K r q.2 B := by
    filter_upwards [ae_projected_row] with q hq
    unfold K pt DiffusionUniqueness.ev
    rw [Kernel.map_apply _ (ContinuousMap.measurable_eval r), ← hq,
      Measure.map_apply (ContinuousMap.measurable_eval r) hB,
      Measure.map_apply measurable_envPath ((ContinuousMap.measurable_eval r) hB)]
    rfl
  have hrow' : ∀ᵐ w ∂weightedPaths, Pxy (w s) Br = K r (w s).2 B := by
    have hm : MeasurableSet {q : Lab | Pxy q Br = K r q.2 B} :=
      measurableSet_eq_fun (Pxy.measurable_coe hmBr)
        (((K r).measurable_coe hB).comp measurable_snd)
    exact (ae_map_iff (ContinuousMap.measurable_eval s).aemeasurable hm).mp
      ((weightedPaths_eval_ac s).ae_le hrow)
  rw [hmap, Measure.map_apply ((he s).prodMk (he t)) (hA.prod hB), hwhole,
    Measure.compProd_apply_prod hA hB]
  calc
    _ = ∫⁻ w in As, K r (e s w) B ∂weightedPaths :=
      lintegral_congr_ae (ae_restrict_of_ae hrow')
    _ = _ := by
      rw [← lintegral_indicator hmAs, ← lintegral_indicator hA, ← hsmap,
        lintegral_map (((K r).measurable_coe hB).indicator hA) (he s)]
      rfl

set_option maxHeartbeats 900000 in
/-- The L² two-time identity, including integrability, at the pinned count-rooted law. -/
theorem rootLaw_twoTime (f g : V) {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (fun w : JointCovariance.JointPath => f (w s).2 * g (w t).2) RootLaw.rootLaw ∧
    (∫ w : JointCovariance.JointPath, f (w s).2 * g (w t).2 ∂(RootLaw.rootLaw)) =
      inner ℝ f (relativeForm.semigroup (t-s) g) := by
  let evPair (w : JointCovariance.JointPath) := ((w s).2, (w t).2)
  have hm : Measurable evPair :=
    (ContinuousMap.measurable_eval s).snd.prodMk (ContinuousMap.measurable_eval t).snd
  have hp : MeasurePreserving evPair RootLaw.rootLaw (twoPoint (t-s)) :=
    ⟨hm, rootLaw_twoPoint hst⟩
  have hi : Integrable (fun p : Conf × Conf => f p.1 * g p.2) (twoPoint (t-s)) :=
    ((Lp.memLp f).comp_measurePreserving (twoPoint_fst (t-s))).integrable_mul
      ((Lp.memLp g).comp_measurePreserving (twoPoint_snd (t-s)))
  refine ⟨hp.integrable_comp_of_integrable hi, ?_⟩
  let F (p : Conf × Conf) := f p.1 * g p.2
  have he : (∫ w, F (evPair w) ∂(RootLaw.rootLaw)) =
      ∫ p, F p ∂twoPoint (t-s) := by
    have hmap : AEStronglyMeasurable F (RootLaw.rootLaw.map evPair) :=
      hp.map_eq.symm ▸ hi.aestronglyMeasurable
    exact (integral_map hm.aemeasurable hmap).symm.trans
      (congrArg (fun m : Measure (Conf × Conf) => ∫ p, F p ∂m) hp.map_eq)
  change (∫ w, F (evPair w) ∂(RootLaw.rootLaw)) = _
  rw [he]
  change (∫ p : Conf × Conf, f p.1 * g p.2 ∂twoPoint (t-s)) = _
  rw [Measure.integral_compProd hi]
  simp_rw [integral_const_mul]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [kernelRepresents (t-s) g] with η hη
  change f η * act (K (t-s)) g η = _
  rw [← hη]
  simp [mul_comm]

/-- The same two-time identity on bounded Borel representatives. -/
theorem rootLaw_twoTime_bounded {f g : Conf → ℝ} (hf : Measurable f) (hg : Measurable g)
    {Cf Cg : ℝ} (hCf : ∀ η, ‖f η‖ ≤ Cf) (hCg : ∀ η, ‖g η‖ ≤ Cg)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let f₂ := MemLp.of_bound (μ := palmLaw) (p := 2) hf.aestronglyMeasurable Cf (.of_forall hCf)
    let g₂ := MemLp.of_bound (μ := palmLaw) (p := 2) hg.aestronglyMeasurable Cg (.of_forall hCg)
    Integrable (fun w : JointCovariance.JointPath => f (w s).2 * g (w t).2) RootLaw.rootLaw ∧
    (∫ w : JointCovariance.JointPath, f (w s).2 * g (w t).2 ∂(RootLaw.rootLaw)) =
      inner ℝ (f₂.toLp f) (relativeForm.semigroup (t-s) (g₂.toLp g)) := by
  dsimp only
  let f₂ : MemLp f 2 palmLaw := MemLp.of_bound hf.aestronglyMeasurable Cf (.of_forall hCf)
  let g₂ : MemLp g 2 palmLaw := MemLp.of_bound hg.aestronglyMeasurable Cg (.of_forall hCg)
  have pull (r : ℝ≥0) : Measure.QuasiMeasurePreserving
      (fun w : JointCovariance.JointPath => (w r).2) RootLaw.rootLaw palmLaw :=
    (show MeasurePreserving _ _ _ from
      ⟨(ContinuousMap.measurable_eval r).snd, RootedEndpoints.ginInf_rootLaw.2.2.1 r⟩
      : MeasurePreserving (fun w : JointCovariance.JointPath => (w r).2)
          RootLaw.rootLaw palmLaw).quasiMeasurePreserving
  have hfg := ((pull s).ae_eq_comp f₂.coeFn_toLp).mul ((pull t).ae_eq_comp g₂.coeFn_toLp)
  obtain ⟨hi,he⟩ := rootLaw_twoTime (f₂.toLp f) (g₂.toLp g) hst
  exact ⟨hi.congr hfg, (integral_congr_ae hfg.symm).trans he⟩

/-- D2-B on the pinned count-rooted law and the literal dD2a form of RelativeForm. -/
def TwoTimeStatement : Prop :=
  RootLaw.countedWindow (Metric.ball (0 : ℂ) 1) = RootLaw.rootLaw ∧
  IsProbabilityMeasure RootLaw.rootLaw ∧
  (∀ s : ℝ≥0, RootLaw.rootLaw.map (fun w => (w s).2) = palmLaw) ∧
  ∀ (f g : V) (s t : ℝ≥0), s ≤ t →
    Integrable (fun w : JointCovariance.JointPath => f (w s).2 * g (w t).2) RootLaw.rootLaw ∧
    (∫ w : JointCovariance.JointPath, f (w s).2 * g (w t).2 ∂(RootLaw.rootLaw)) =
      inner ℝ f (relativeForm.semigroup (t-s) g)

/-- Hypothesis-free dD2b. The three upstream node projections of the paper
contract are already closed for these physical kernels. -/
theorem ginInf_twoTimeIdentification : TwoTimeStatement :=
  ⟨(RootedEndpoints.ginInf_rootLaw.2.1 0 1 zero_lt_one).1,
    RootedEndpoints.ginInf_rootLaw.1, RootedEndpoints.ginInf_rootLaw.2.2.1,
    fun f g _ _ h => rootLaw_twoTime f g h⟩

end Ginibre.Dyn.EnvironmentRowIdentification
