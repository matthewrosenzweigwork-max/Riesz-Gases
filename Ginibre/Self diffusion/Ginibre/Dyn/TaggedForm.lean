import Ginibre.Dyn.TaggedClosable
import Ginibre.Dyn.ConfFormNest
import Ginibre.Dirichlet.FormSemigroup
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The graph-norm realization of the one-mark form on the residual Campbell space. -/

namespace Ginibre.Dyn.TaggedForm

open Filter MeasureTheory Set Topology
open TaggedCore
open Ginibre.Dirichlet (ClosedForm)

noncomputable section

/-- The closure operator pinned by the one-mark closability endpoint. -/
def T : LabH →ₗ.[ℝ] LabK := labGraph.topologicalClosure.toLinearPMap

theorem T_graph : T.graph = labGraph.topologicalClosure :=
  TaggedClosable.ginInf_tagged_closure_graph.1

theorem T_eq_closure : T = labGraph.toLinearPMap.closure :=
  LinearPMap.eq_of_eq_graph (T_graph.trans TaggedClosable.ginInf_tagged_closure_graph.2.symm)

private abbrev WeightedTriples := WithLp 2 (LabH × WithLp 2 LabK)

/-- The two stored Hilbert gradient coordinates are divided by `√2`. -/
private def unweight : WeightedTriples ≃L[ℝ] LabH × LabK :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ LabH (WithLp 2 LabK)).trans
    ((ContinuousLinearEquiv.refl ℝ LabH).prodCongr
      (Units.mk0 (Real.sqrt 2) (by positivity) • WithLp.prodContinuousLinearEquiv 2 ℝ _ _))

/-- Pull back the closed dC1 graph to the Hilbert space with the energy weight. -/
def formSubspace : Submodule ℝ (WithLp 2 (LabH × WithLp 2 LabK)) :=
  labGraph.topologicalClosure.comap unweight.toLinearEquiv.toLinearMap

/-- The complete form domain with its exact `E₁` inner product. -/
abbrev FormSpace := ↥formSubspace

instance formSpace_complete : CompleteSpace FormSpace :=
  (labGraph.isClosed_topologicalClosure.preimage unweight.continuous).completeSpace_coe

private def tripleCLM : FormSpace →L[ℝ] LabH × LabK :=
  unweight.toContinuousLinearMap.comp formSubspace.subtypeL

/-- The value class on the one-Campbell measure. -/
def i : FormSpace →L[ℝ] LabH :=
  (ContinuousLinearMap.fst ℝ LabH LabK).comp tripleCLM

/-- The unscaled laboratory tag gradient. -/
def tagDer : FormSpace →L[ℝ] Lp ℂ 2 Γ :=
  (ContinuousLinearMap.fst ℝ (Lp ℂ 2 Γ) (Lp ℂ 2 Γsharp)).comp
    ((ContinuousLinearMap.snd ℝ LabH LabK).comp tripleCLM)

/-- The unscaled residual particle gradient on the pointed Campbell measure. -/
def otherDer : FormSpace →L[ℝ] Lp ℂ 2 Γsharp :=
  (ContinuousLinearMap.snd ℝ (Lp ℂ 2 Γ) (Lp ℂ 2 Γsharp)).comp
    ((ContinuousLinearMap.snd ℝ LabH LabK).comp tripleCLM)

theorem triple_mem_graph (u : FormSpace) : (i u, tagDer u, otherDer u) ∈ T.graph := by
  rw [T_graph]
  exact u.property

/-- Realize a point of the dC1 graph in the form norm. -/
def ofGraph (z : LabH × LabK) (hz : z ∈ labGraph.topologicalClosure) : FormSpace :=
  ⟨unweight.symm z, by
    change unweight (unweight.symm z) ∈ labGraph.topologicalClosure
    simpa only [unweight.apply_symm_apply] using hz⟩

@[simp] theorem i_ofGraph (z : LabH × LabK) (hz : z ∈ labGraph.topologicalClosure) :
    i (ofGraph z hz) = z.1 :=
  congrArg Prod.fst (unweight.apply_symm_apply z)

@[simp] theorem tagDer_ofGraph (z : LabH × LabK) (hz : z ∈ labGraph.topologicalClosure) :
    tagDer (ofGraph z hz) = z.2.1 :=
  congrArg (fun p : LabH × LabK => p.2.1) (unweight.apply_symm_apply z)

@[simp] theorem otherDer_ofGraph (z : LabH × LabK) (hz : z ∈ labGraph.topologicalClosure) :
    otherDer (ofGraph z hz) = z.2.2 :=
  congrArg (fun p : LabH × LabK => p.2.2) (unweight.apply_symm_apply z)

theorem i_injective : Function.Injective i := by
  intro u v huv
  have hder : (tagDer u, otherDer u) = (tagDer v, otherDer v) :=
    T.mem_graph_snd_inj (triple_mem_graph u) (triple_mem_graph v) huv
  exact Subtype.ext (unweight.injective (Prod.ext huv hder))

/-- The raw trial embedded by all three of its dC1 graph coordinates. -/
def coreEmbed (f : LabD0) : FormSpace :=
  ofGraph (graphMap f) (labGraph.le_topologicalClosure ⟨f, rfl⟩)

@[simp] theorem i_coreEmbed (f : LabD0) : i (coreEmbed f) = value f :=
  i_ofGraph _ _

@[simp] theorem tagDer_coreEmbed (f : LabD0) : tagDer (coreEmbed f) = tagClass f :=
  tagDer_ofGraph _ _

@[simp] theorem otherDer_coreEmbed (f : LabD0) : otherDer (coreEmbed f) = otherClass f :=
  otherDer_ofGraph _ _

/-- The original tensor core is dense in the full closed form norm. -/
theorem denseRange_coreEmbed : DenseRange coreEmbed := by
  intro u
  have hu : unweight u.val ∈ closure (range graphMap) := u.property
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hu
  choose f hf using hs
  refine mem_closure_iff_seq_limit.mpr ⟨fun n => coreEmbed (f n),
    fun n => mem_range_self (f n), tendsto_subtype_rng.mpr ?_⟩
  change Tendsto (fun n => unweight.symm (graphMap (f n))) atTop (𝓝 u.val)
  simpa only [Function.comp_def, hf, unweight.symm_apply_apply] using
    (unweight.symm.continuous.tendsto (unweight u.val)).comp hlim

theorem denseRange_i : DenseRange i := by
  apply TaggedClosable.tagged_closed_domain_dense.mono
  intro v hv
  change v ∈ T.domain at hv
  let w : T.domain := ⟨v, hv⟩
  exact ⟨ofGraph (v, T w) (T_graph ▸ T.mem_graph w), i_ofGraph _ _⟩

/-- The bilinear energy of the two laboratory gradients with Brownian factor `1/2`. -/
def E : FormSpace →ₗ[ℝ] FormSpace →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v => (1 / 2 : ℝ) *
      (inner ℝ (tagDer u) (tagDer v) + inner ℝ (otherDer u) (otherDer v)))
    (by intros; simp only [map_add, inner_add_left]; ring)
    (by intros; simp only [map_smul, real_inner_smul_left, smul_eq_mul]; ring)
    (by intros; simp only [map_add, inner_add_right]; ring)
    (by intros; simp only [map_smul, real_inner_smul_right, smul_eq_mul]; ring)

theorem E_apply (u v : FormSpace) :
    E u v = (1 / 2 : ℝ) *
      (inner ℝ (tagDer u) (tagDer v) + inner ℝ (otherDer u) (otherDer v)) := rfl

theorem E_nonneg (u : FormSpace) : 0 ≤ E u u := by
  rw [E_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  positivity

theorem graph_inner (u v : FormSpace) : inner ℝ u v = inner ℝ (i u) (i v) + E u v := by
  rw [E_apply]
  change inner ℝ u.val v.val = inner ℝ (WithLp.ofLp u.val).1 (WithLp.ofLp v.val).1 +
    (1 / 2 : ℝ) *
      (inner ℝ (Real.sqrt 2 • (WithLp.ofLp (WithLp.ofLp u.val).2).1)
          (Real.sqrt 2 • (WithLp.ofLp (WithLp.ofLp v.val).2).1) +
        inner ℝ (Real.sqrt 2 • (WithLp.ofLp (WithLp.ofLp u.val).2).2)
          (Real.sqrt 2 • (WithLp.ofLp (WithLp.ofLp v.val).2).2))
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [real_inner_smul_left, real_inner_smul_right, ← mul_assoc (Real.sqrt 2),
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The closed one-mark Ginibre form on the residual Campbell space. -/
def markedForm : ClosedForm LabH FormSpace where
  incl := i
  injective := i_injective
  dense := denseRange_i
  energy := E
  nonneg := E_nonneg
  graph_inner := graph_inner

theorem markedForm_graph :
    range (fun u : FormSpace => (markedForm.incl u, tagDer u, otherDer u)) =
      (labGraph.topologicalClosure : Set (LabH × LabK)) := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    exact u.property
  · intro hz
    refine ⟨ofGraph z hz, ?_⟩
    change (i (ofGraph z hz), tagDer (ofGraph z hz), otherDer (ofGraph z hz)) = z
    rw [i_ofGraph, tagDer_ofGraph, otherDer_ofGraph]

@[simp] theorem markedForm_incl_coreEmbed (f : LabD0) :
    markedForm.incl (coreEmbed f) = value f :=
  i_coreEmbed f

theorem markedForm_core_energy (f g : LabD0) :
    markedForm.energy (coreEmbed f) (coreEmbed g) = labEnergy f g := by
  change E (coreEmbed f) (coreEmbed g) = labEnergy f g
  simp only [E_apply, tagDer_coreEmbed, otherDer_coreEmbed, labEnergy]

section ResidualCore

open Ginibre.ConfSpace Ginibre.Core
open scoped ContDiff CompactlySupported

/-- Constant residual factor for the tensor core. -/
theorem one_mem_Csector : (1 : Conf → ℝ) ∈ Csector :=
  ⟨measurable_const, ⟨1, fun _ _ _ => rfl⟩, fun _ => contDiff_const⟩

/-- Smooth compactly supported additive statistics belong to the sector core. -/
theorem stat_mem_Csector (h : C_c(ℂ, ℝ)) (hsmooth : ContDiff ℝ ∞ (h : ℂ → ℝ)) :
    (fun ξ : Conf => ξ.stat h) ∈ Csector := by
  obtain ⟨R, hR⟩ := h.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℂ)
  refine ⟨measurable_stat h, ⟨R, ?_⟩, ?_⟩
  · intro η ξ he
    have hz : ∀ z ∉ Metric.ball (0 : ℂ) R, h z = 0 :=
      fun z hz => Function.notMem_support.mp fun hs => hz (hR (subset_tsupport _ hs))
    change (∫ z, h z ∂η.toMeasure) = ∫ z, h z ∂ξ.toMeasure
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz (μ := η.toMeasure),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hz (μ := ξ.toMeasure), he]
  · intro n
    simp_rw [stat_ofTuple]
    exact ContDiff.sum fun j _ => hsmooth.comp (contDiff_apply ℝ ℂ j)

theorem nestCutoff_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) : ConfFormNest.nestCutoff s = 0 := by
  apply Function.notMem_support.mp
  rw [ConfFormNest.nestCutoff.support_eq, Metric.mem_ball, dist_zero_right]
  change ¬ ‖s‖ < 1
  rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hs)]
  exact not_lt.mpr hs

theorem nestCutoff_zero_value : ConfFormNest.nestCutoff 0 = 1 :=
  ConfFormNest.nestCutoff.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_self]
    change (0 : ℝ) ≤ 1 / 2
    norm_num)

/-- Sector smoothness after applying a scaled cutoff to a residual statistic. -/
theorem scaled_cutoff_mem_Csector {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {g : Conf → ℝ} (hg : g ∈ Csector) (r : ℝ) :
    (fun ξ => χ (g ξ / r)) ∈ Csector :=
  comp_mem_Csector (hχ.comp (contDiff_id.div_const r)) hg

end ResidualCore

end

end Ginibre.Dyn.TaggedForm
