import Ginibre.Dyn.FormCalculus
import Ginibre.Dyn.UnmarkedFormAux
import Ginibre.Conf.Matching
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Support

/-! Nest-independent analytic data for the unmarked Ginibre form. -/

namespace Ginibre.Dyn.ConfQuasiRegular

open Filter Function MeasureTheory Set Topology
open Ginibre.ConfSpace Ginibre.Core Ginibre.Dyn.UnmarkedCore
open Ginibre.Dyn.UnmarkedForm Ginibre.Dyn.UnmarkedFormAux Ginibre.Static
open scoped ContDiff ENNReal

noncomputable section

private theorem exists_larger_null_window (ξ : Conf) (R : ℝ) :
    ∃ r : ℝ, R < r ∧ 0 < r ∧ ξ.toMeasure (frontier (Metric.closedBall 0 r)) = 0 := by
  let A := max R 0
  obtain ⟨n, w, hw⟩ := exists_tuple_restrict ξ 0 (A + 2)
  let F : Set ℝ := range (fun j : Fin n => ‖w j‖)
  have hF : F.Finite := finite_range _
  obtain ⟨r, hr, hnot⟩ := ((Set.Ioo_infinite (by linarith : A < A + 2)).sdiff hF).nonempty
  have hr₀ : 0 < r := (le_max_right R 0).trans_lt hr.1
  refine ⟨r, (le_max_left R 0).trans_lt hr.1, hr₀, ?_⟩
  rw [frontier_closedBall 0 hr₀.ne']
  have hB : Metric.sphere (0 : ℂ) r ⊆ Metric.ball 0 (A + 2) := by
    intro x hx
    exact (Metric.mem_sphere.1 hx).trans_lt hr.2
  have h := congrArg (fun μ : Measure ℂ => μ (Metric.sphere 0 r)) hw
  rw [Measure.restrict_apply Metric.isClosed_sphere.measurableSet,
    inter_eq_left.2 hB, conf_apply_eq_card _ Metric.isClosed_sphere.measurableSet] at h
  rw [h]
  have hnone (j : Fin n) : ‖w j‖ ≠ r := fun hj => hnot ⟨j, hj⟩
  classical
  simp [hnone]

/-- A local, full-sector-smooth function is continuous for the vague topology. -/
theorem continuous_of_mem_Csector {f : Conf → ℝ} (hf : f ∈ Csector) : Continuous f := by
  obtain ⟨_, ⟨R, hR⟩, hsmooth⟩ := hf
  refine continuous_iff_continuousAt.2 fun ξ => ?_
  obtain ⟨r, hRr, hr, hnull⟩ := exists_larger_null_window ξ R
  obtain ⟨n, w, hw, _, hm⟩ := window_matching
    (ξs := id) (ξ := ξ) tendsto_id (0 : ℂ) hr.ne' hnull
  have heq (η : Conf) (x : Fin n → ℂ)
      (hx : η.toMeasure.restrict (Metric.closedBall 0 r) = Ginibre.Finite.conf x) :
      f η = f (ofTuple x) := by
    apply hR
    rw [ofTuple_toMeasure, ← hx, Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
      inter_eq_left.2 (Metric.ball_subset_ball hRr.le |>.trans Metric.ball_subset_closedBall)]
  have he := heq ξ w hw
  have hclose := eventually_exists_close_value
    (P := fun (η : Conf) x => η.toMeasure.restrict (Metric.closedBall 0 r) = Ginibre.Finite.conf x)
    (fun ε hε => (hm ε hε).mono fun η ⟨x, hx, _, hdist⟩ => ⟨x, hx, hdist⟩)
    (fun x => f (ofTuple x)) (hsmooth n).continuous.continuousAt
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hclose ε hε] with η ⟨x, hx, hd⟩
  simpa only [heq η x hx, he, Real.dist_eq] using hd

/-- Products retain a common locality window and full-sector smoothness. -/
theorem mul_mem_Csector {f g : Conf → ℝ} (hf : f ∈ Csector) (hg : g ∈ Csector) :
    f * g ∈ Csector := by
  obtain ⟨R, hR⟩ := hf.2.1
  obtain ⟨S, hS⟩ := hg.2.1
  refine ⟨hf.1.mul hg.1, ⟨max R S, ?_⟩, fun n => (hf.2.2 n).mul (hg.2.2 n)⟩
  intro ξ η h
  exact congrArg₂ (· * ·) (hR.mono (le_max_left _ _) ξ η h) (hS.mono (le_max_right _ _) ξ η h)

open private Ginibre.Dyn.UnmarkedDense.particleGrad_mul
  Ginibre.Dyn.UnmarkedDense.stat_mem_core Ginibre.Dyn.UnmarkedDense.memLp_particleGrad_stat
  from Ginibre.Dyn.UnmarkedDense

/-- Pointwise bounded ordinary core functions of finite energy are closed under products. -/
theorem mul_mem_D0_of_bounded {f g : Conf → ℝ} (hf : f ∈ D0 mu) (hg : g ∈ D0 mu)
    {M N : ℝ} (hM : ∀ ξ, ‖f ξ‖ ≤ M) (hN : ∀ ξ, ‖g ξ‖ ≤ N) : f * g ∈ D0 mu := by
  have hC := mul_mem_Csector hf.1 hg.1
  let empty := ofTuple (fun j : Fin 0 => j.elim0)
  have hM0 := (norm_nonneg _).trans (hM empty)
  have hN0 := (norm_nonneg _).trans (hN empty)
  refine ⟨hC, (memLp_const (M * N)).of_le hC.1.aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_), ?_⟩
  · rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (mul_nonneg hM0 hN0)]
    exact mul_le_mul (hM ξ) (hN ξ) (norm_nonneg _) hM0
  refine ((hf.2.2.norm.const_smul N).add (hg.2.2.norm.const_smul M)).of_le
    (particleGrad_measurable hC).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [Ginibre.Dyn.UnmarkedDense.particleGrad_mul hf.1 hg.1]
  change ‖g (GinInst.kin.move q 0) • particleGrad f q + f (GinInst.kin.move q 0) • particleGrad g q‖
    ≤ ‖N * ‖particleGrad f q‖ + M * ‖particleGrad g q‖‖
  rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg hN0 (norm_nonneg _))
    (mul_nonneg hM0 (norm_nonneg _)))]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_right (hN _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))

/-- The real algebra of bounded, finite-energy sector core functions. -/
def boundedCore : Subalgebra ℝ (Conf → ℝ) where
  carrier := {f | f ∈ D0 mu ∧ ∃ M : ℝ, ∀ ξ, ‖f ξ‖ ≤ M}
  add_mem' := by
    rintro f g ⟨hf, M, hM⟩ ⟨hg, N, hN⟩
    exact ⟨(D0Submodule mu).add_mem hf hg, M + N,
      fun ξ => (norm_add_le _ _).trans (add_le_add (hM ξ) (hN ξ))⟩
  mul_mem' := by
    rintro f g ⟨hf, M, hM⟩ ⟨hg, N, hN⟩
    exact ⟨mul_mem_D0_of_bounded hf hg hM hN, M * N, fun ξ => by
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul (hM ξ) (hN ξ) (norm_nonneg _) ((norm_nonneg _).trans (hM ξ))⟩
  zero_mem' := ⟨(D0Submodule mu).zero_mem, 0, fun _ => by simp⟩
  one_mem' := ⟨one_mem_D0, 1, fun _ => by simp⟩
  algebraMap_mem' := by
    intro r
    have heq : algebraMap ℝ (Conf → ℝ) r = r • (1 : Conf → ℝ) := by
      funext ξ
      simp
    have hm : (algebraMap ℝ (Conf → ℝ) r) ∈ D0 mu := by
      rw [heq]
      exact (D0Submodule mu).smul_mem r one_mem_D0
    exact ⟨hm, ‖r‖, fun ξ => by simp⟩

theorem continuous_of_mem_boundedCore {f : Conf → ℝ} (hf : f ∈ boundedCore) : Continuous f :=
  continuous_of_mem_Csector hf.1.1

/-- Arctan of a smooth compactly supported linear statistic belongs to the bounded core. -/
theorem arctan_stat_mem_boundedCore (h : UnmarkedDense.Test) :
    (fun ξ : Conf => Real.arctan (ξ.stat h.1)) ∈ boundedCore := by
  have hbase := Ginibre.Dyn.UnmarkedDense.stat_mem_core h
  have hc := comp_mem_Csector Real.contDiff_arctan hbase
  have hbd (x : ℝ) : ‖Real.arctan x‖ ≤ Real.pi / 2 :=
    abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
  refine ⟨⟨hc, (memLp_const (Real.pi / 2)).of_le hc.1.aestronglyMeasurable
    (Eventually.of_forall fun ξ => (hbd _).trans (le_abs_self _)), ?_⟩, Real.pi / 2, fun ξ => hbd _⟩
  refine (Ginibre.Dyn.UnmarkedDense.memLp_particleGrad_stat h).of_le
    (particleGrad_measurable hc).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  have hg := gradient_comp_hasDerivAt ((guard_kin_Csector hbase).2 q)
    (Real.hasDerivAt_arctan ((GinInst.kin.move q 0).stat h.1))
  change particleGrad (fun ξ => Real.arctan (ξ.stat h.1)) q = _ at hg
  rw [hg, norm_smul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Real.norm_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).2 (le_add_of_nonneg_right (sq_nonneg _))

theorem formSpace_secondCountable : SecondCountableTopology FormSpace := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : SFinite (particleMeasure mu) := by unfold particleMeasure; infer_instance
  have : SecondCountableTopology V := inferInstanceAs (SecondCountableTopology (Lp ℝ 2 mu))
  have : SecondCountableTopology H :=
    inferInstanceAs (SecondCountableTopology (Lp ℂ 2 (particleMeasure mu)))
  have : SecondCountableTopology (WithLp 2 (V × H)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V H).toHomeomorph.isEmbedding.secondCountableTopology
  infer_instance

/-- Separability refers to the P1 Hilbert space, whose norm is the exact E₁ norm. -/
theorem formSpace_separable : TopologicalSpace.SeparableSpace FormSpace := by
  let := formSpace_secondCountable
  infer_instance

/-- Embed a bounded finite-energy core representative into the form space. -/
def boundedEmbed (f : boundedCore) : FormSpace := coreEmbed ⟨f.1, f.2.1⟩

theorem boundedEmbed_value_ae (f : boundedCore) :
    (⇑(i (boundedEmbed f))) =ᵐ[mu] f.1 := by
  rw [boundedEmbed, i_coreEmbed]
  exact MemLp.coeFn_toLp f.2.1.2.1

open private Ginibre.Dyn.UnmarkedForm.unweight Ginibre.Dyn.UnmarkedForm.weight
  Ginibre.Dyn.UnmarkedForm.weight_unweight from Ginibre.Dyn.UnmarkedForm

theorem denseRange_boundedEmbed : DenseRange boundedEmbed := by
  intro u
  have hu : Ginibre.Dyn.UnmarkedForm.unweight u.val ∈
      closure (graphMap mu '' {f : D0Subtype mu | f.1 ∈ OsadaSource.osadaBoundedCore}) := by
    rw [closure_boundedCoreGraph_eq]
    exact u.property
  obtain ⟨s, hs, hsLim⟩ := mem_closure_iff_seq_limit.1 hu
  choose f hf hfs using hs
  let v (n : ℕ) : boundedCore := ⟨(f n).1, (f n).2, by
    obtain ⟨M, hM⟩ := (hf n).2
    exact ⟨M, fun ξ => hM ξ⟩⟩
  refine mem_closure_iff_seq_limit.2 ⟨fun n => boundedEmbed (v n),
    fun n => mem_range_self (v n), ?_⟩
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n => Ginibre.Dyn.UnmarkedForm.weight (graphMap mu (f n))) atTop (𝓝 u.val)
  simpa only [Function.comp_def, hfs, Ginibre.Dyn.UnmarkedForm.weight_unweight] using
    (Ginibre.Dyn.UnmarkedForm.weight.continuous.tendsto _).comp hsLim

/-- A countable family of bounded core representatives is form-dense and separates configurations. -/
theorem exists_core_generators :
    ∃ s : Set boundedCore, s.Countable ∧ Dense (boundedEmbed '' s) ∧
      ∀ ξ η : Conf, ξ ≠ η → ∃ f ∈ s, f.1 ξ ≠ f.1 η := by
  classical
  let := formSpace_secondCountable
  obtain ⟨d, hd, hdcount, hddense⟩ := denseRange_boundedEmbed.exists_countable_dense_subset
  choose f hf using fun u : d => hd u.2
  obtain ⟨T, hT, hSep⟩ := UnmarkedDense.exists_countable_smooth_tests
  let g (t : T) : boundedCore := ⟨fun ξ => Real.arctan (ξ.stat t.1.1),
    arctan_stat_mem_boundedCore t.1⟩
  let s := range f ∪ range g
  have : Countable d := hdcount.to_subtype
  have : Countable T := hT.to_subtype
  refine ⟨s, (countable_range f).union (countable_range g), hddense.mono ?_, ?_⟩
  · intro u hu
    exact ⟨f ⟨u, hu⟩, Or.inl (mem_range_self _), hf ⟨u, hu⟩⟩
  · intro ξ η hne
    by_contra H
    apply hne
    apply hSep
    funext t
    apply Real.arctan_injective
    by_contra h
    exact H ⟨g t, Or.inr (mem_range_self _), h⟩

/-- The generated algebra retains the bounded core, including finite energy. -/
theorem adjoin_core_le (s : Set boundedCore) :
    Algebra.adjoin ℝ ((fun f : boundedCore => f.1) '' s) ≤ boundedCore :=
  Algebra.adjoin_le fun _ ⟨f, _, hf⟩ => hf ▸ f.2

/-- Use the actual closed support of the probability law as the state space. -/
abbrev GinSupport := ↥mu.support

theorem support_closed : IsClosed mu.support := Measure.isClosed_support

theorem support_polish : PolishSpace GinSupport := support_closed.polishSpace

theorem support_compl_null : mu mu.supportᶜ = 0 := Measure.measure_compl_support

def supportMeasure : Measure GinSupport := mu.comap Subtype.val

theorem support_measurePreserving :
    MeasurePreserving (Subtype.val : GinSupport → Conf) supportMeasure mu :=
  ⟨measurable_subtype_coe, (map_comap_subtype_coe support_closed.measurableSet mu).trans
    (Measure.restrict_eq_self_of_ae_mem Measure.support_mem_ae)⟩

instance supportMeasure_probability : IsProbabilityMeasure supportMeasure :=
  ⟨(support_measurePreserving.measure_preimage MeasurableSet.univ.nullMeasurableSet).trans
    (measure_univ : mu univ = 1)⟩

theorem supportMeasure_open_pos : supportMeasure.IsOpenPosMeasure := by
  constructor
  intro U hU hne
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x, hx⟩ := hne
  rw [support_measurePreserving.measure_preimage hO.measurableSet.nullMeasurableSet]
  exact (((Measure.mem_support_iff_forall x.1).mp x.property) O (hO.mem_nhds hx)).ne'

theorem supportMeasure_support : supportMeasure.support = univ := by
  let := supportMeasure_open_pos
  exact Measure.support_eq_univ

abbrev SupportV := Lp ℝ 2 supportMeasure

/-- Restriction to the support is a surjective linear isometry of the value spaces. -/
def restrictValue : V ≃ₗᵢ[ℝ] SupportV :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℝ (Subtype.val : GinSupport → Conf) support_measurePreserving)
    (by
      intro u
      let f : Conf → ℝ := Function.extend (Subtype.val : GinSupport → Conf) (⇑u) (fun _ => 0)
      have hf : f ∘ (Subtype.val : GinSupport → Conf) = ⇑u :=
        Function.extend_comp Subtype.val_injective _ _
      have hMem : MemLp f 2 mu := by
        rw [← support_measurePreserving.map_eq]
        exact (MeasurableEmbedding.subtype_coe support_closed.measurableSet).memLp_map_measure_iff.2
          (by rw [hf]; exact Lp.memLp u)
      refine ⟨hMem.toLp f, Lp.ext ?_⟩
      have hcomp := Lp.coeFn_compMeasurePreserving (hMem.toLp f) support_measurePreserving
      have hcoe := support_measurePreserving.quasiMeasurePreserving.ae (MemLp.coeFn_toLp hMem)
      filter_upwards [hcomp, hcoe] with x hcomp hcoe
      exact hcomp.trans (hcoe.trans (congrFun hf x)))

theorem restrictValue_ae (u : V) :
    (⇑(restrictValue u)) =ᵐ[supportMeasure] (fun x => u x.1) :=
  Lp.coeFn_compMeasurePreserving u support_measurePreserving

/-- The restricted form uses the original domain with its value coordinate on the support. -/
def supportValue : FormSpace →L[ℝ] SupportV :=
  restrictValue.toContinuousLinearEquiv.toContinuousLinearMap.comp i

def restrictFormToSupport : FormSpace →ₗ[ℝ] FormSpace →ₗ[ℝ] ℝ := E

def supportE1 (u v : FormSpace) : ℝ :=
  inner ℝ (supportValue u) (supportValue v) + restrictFormToSupport u v

theorem supportE1_eq (u v : FormSpace) : supportE1 u v = E1 u v := by
  change inner ℝ (restrictValue (i u)) (restrictValue (i v)) + E u v = _
  rw [restrictValue.inner_map_map]
  rfl

theorem support_norm_sq_eq_E1 (u : FormSpace) : ‖u‖ ^ 2 = supportE1 u u := by
  rw [supportE1_eq, norm_sq_eq_E1]

theorem supportValue_injective : Function.Injective supportValue :=
  restrictValue.injective.comp i_injective

theorem denseRange_supportValue : DenseRange supportValue :=
  restrictValue.surjective.denseRange.comp denseRange_i restrictValue.continuous

theorem support_normalContraction_operates (u : FormSpace) {c : ℝ → ℝ}
    (hc : LipschitzWith 1 c) (hc₀ : c 0 = 0) :
    ∃ v : FormSpace, (⇑(supportValue v)) =ᵐ[supportMeasure] (fun x => c (supportValue u x)) ∧
      restrictFormToSupport v v ≤ restrictFormToSupport u u := by
  obtain ⟨v, hv, he⟩ := FormCalculus.normalContraction_operates u hc hc₀
  refine ⟨v, ?_, he⟩
  filter_upwards [restrictValue_ae (i v), restrictValue_ae (i u),
    support_measurePreserving.quasiMeasurePreserving.ae hv] with x hv hu hx
  exact hv.trans (hx.trans (congrArg c hu.symm))

theorem support_energy_eq_zero_of_ae_level_or_zero (u v : FormSpace) (c : ℝ)
    (h : ∀ᵐ x ∂supportMeasure, supportValue u x = c ∨ supportValue v x = 0) :
    restrictFormToSupport u v = 0 := by
  apply FormCalculus.energy_eq_zero_of_ae_level_or_zero u v c
  let a : Conf → ℝ := i u
  let b : Conf → ℝ := i v
  have hmap : ∀ᵐ ξ ∂supportMeasure.map (Subtype.val : GinSupport → Conf), a ξ = c ∨ b ξ = 0 := by
    apply (MeasurableEmbedding.subtype_coe support_closed.measurableSet).ae_map_iff.2
    filter_upwards [restrictValue_ae (i u), restrictValue_ae (i v), h] with x hu hv hx
    exact hx.imp hu.symm.trans hv.symm.trans
  exact (congrArg (fun m : Measure Conf => ∀ᵐ ξ ∂m, a ξ = c ∨ b ξ = 0)
    support_measurePreserving.map_eq).mp hmap

theorem isClosed_supportGraph : IsClosed (range fun u : FormSpace => (supportValue u, grad u)) := by
  let F : SupportV × H → V × H := fun z => (restrictValue.symm z.1, z.2)
  have heq : (range fun u : FormSpace => (supportValue u, grad u)) =
      F ⁻¹' (G.topologicalClosure : Set (V × H)) := by
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      have hu := pair_mem_graph u
      rw [graph_grad] at hu
      have he : restrictValue.symm (supportValue u) = i u :=
        restrictValue.symm_apply_apply _
      change (restrictValue.symm (supportValue u), grad u) ∈ G.topologicalClosure
      rw [he]
      exact hu
    · intro hz
      have hz' : F z ∈ G.topologicalClosure := hz
      refine ⟨ofGraph (F z) hz', Prod.ext ?_ (grad_ofGraph (F z) hz')⟩
      change restrictValue (i (ofGraph (F z) hz')) = z.1
      rw [i_ofGraph]
      exact restrictValue.apply_symm_apply _
  rw [heq]
  exact G.isClosed_topologicalClosure.preimage
    ((restrictValue.symm.continuous.comp continuous_fst).prodMk continuous_snd)

theorem supportValue_core_ae (f : boundedCore) :
    (⇑(supportValue (boundedEmbed f))) =ᵐ[supportMeasure] (fun x => f.1 x.1) :=
  (restrictValue_ae (i (boundedEmbed f))).trans
    (support_measurePreserving.quasiMeasurePreserving.ae (boundedEmbed_value_ae f))

/-- Restrict real-valued functions to the support, with their pointwise algebra operations. -/
def restrictFunctions : (Conf → ℝ) →ₐ[ℝ] (GinSupport → ℝ) where
  toFun f x := f x.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem mem_restricted_boundedCore {f : GinSupport → ℝ}
    (hf : f ∈ boundedCore.map restrictFunctions) :
    Continuous f ∧ (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) ∧
      ∃ u : FormSpace, (⇑(supportValue u)) =ᵐ[supportMeasure] f := by
  obtain ⟨g, hg, rfl⟩ := hf
  exact ⟨(continuous_of_mem_boundedCore hg).comp continuous_subtype_val,
    ⟨hg.2.choose, fun x => hg.2.choose_spec x.1⟩,
    boundedEmbed ⟨g, hg⟩, supportValue_core_ae ⟨g, hg⟩⟩

/-- The support algebra data for (C.1)–(C.3), with the restricted form norm and value map. -/
theorem exists_support_generators :
    ∃ S : Set (GinSupport → ℝ), S.Countable ∧
      Algebra.adjoin ℝ S ≤ boundedCore.map restrictFunctions ∧
      Dense {u : FormSpace | ∃ f ∈ Algebra.adjoin ℝ S,
        (⇑(supportValue u)) =ᵐ[supportMeasure] f} ∧
      (∀ x y : GinSupport, x ≠ y → ∃ f ∈ S, f x ≠ f y) ∧
      ∀ x : GinSupport, ∃ f ∈ Algebra.adjoin ℝ S, f x ≠ 0 := by
  obtain ⟨s, hcount, hdense, hsep⟩ := exists_core_generators
  let S := (fun f : boundedCore => restrictFunctions f.1) '' s
  refine ⟨S, hcount.image _, Algebra.adjoin_le ?_, hdense.mono ?_, ?_, ?_⟩
  · rintro _ ⟨g, _, rfl⟩
    exact ⟨g.1, g.2, rfl⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨restrictFunctions g.1, Algebra.subset_adjoin ⟨g, hg, rfl⟩, supportValue_core_ae g⟩
  · intro x y hne
    obtain ⟨g, hg, hxy⟩ := hsep x.1 y.1 (fun h => hne (Subtype.ext h))
    exact ⟨restrictFunctions g.1, ⟨g, hg, rfl⟩, hxy⟩
  · intro x
    exact ⟨1, (Algebra.adjoin ℝ S).one_mem, by simp⟩

/-- The three algebra clauses of FOT condition (C) on the restricted form. -/
theorem fotConditionC_on_support :
    ∃ S : Set (GinSupport → ℝ), S.Countable ∧
      (∀ f ∈ Algebra.adjoin ℝ S, Continuous f ∧ (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) ∧
        ∃ u : FormSpace, (⇑(supportValue u)) =ᵐ[supportMeasure] f) ∧
      Dense {u : FormSpace | ∃ f ∈ Algebra.adjoin ℝ S,
        (⇑(supportValue u)) =ᵐ[supportMeasure] f} ∧
      (∀ x y : GinSupport, x ≠ y → ∃ f ∈ Algebra.adjoin ℝ S, f x ≠ f y) ∧
      ∀ x : GinSupport, ∃ f ∈ Algebra.adjoin ℝ S, f x ≠ 0 := by
  obtain ⟨S, hcount, hcore, hdense, hsep, hne⟩ := exists_support_generators
  refine ⟨S, hcount, fun _ hf => mem_restricted_boundedCore (hcore hf), hdense, ?_, hne⟩
  intro x y hxy
  obtain ⟨f, hf, hne⟩ := hsep x y hxy
  exact ⟨f, Algebra.subset_adjoin hf, hne⟩

end

end Ginibre.Dyn.ConfQuasiRegular
