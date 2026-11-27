import Ginibre.Dyn.UnmarkedClosableGin
import Ginibre.Dyn.UnmarkedDense
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The Hilbert form domain of the ordinary unmarked Ginibre gradient. -/

namespace Ginibre.Dyn.UnmarkedForm

open Filter MeasureTheory Set Topology
open Ginibre.ConfSpace Ginibre.Dyn.UnmarkedCore
open scoped ENNReal

noncomputable section

open private one_mem_D0 from Ginibre.Dyn.UnmarkedDense

abbrev V := Lp ℝ 2 mu
abbrev H := Lp ℂ 2 (particleMeasure mu)
abbrev G := coreGraph mu

/-- The same closed partial operator as in the pinned dB2 endpoint. -/
def T : V →ₗ.[ℝ] H := G.topologicalClosure.toLinearPMap

theorem graph_grad : T.graph = G.topologicalClosure :=
  UnmarkedClosableGin.ginInf_unmarked_closure_graph.1

theorem T_isClosed : T.IsClosed := by
  rw [LinearPMap.IsClosed, graph_grad]
  exact G.isClosed_topologicalClosure

abbrev D := ↥T.domain

private abbrev WeightedPairs := WithLp 2 (V × H)

-- The second Hilbert coordinate stores the gradient divided by √2.
private def unweight : WeightedPairs →L[ℝ] (V × H) :=
  ((ContinuousLinearMap.fst ℝ V H).prod
    (Real.sqrt 2 • ContinuousLinearMap.snd ℝ V H)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ V H).toContinuousLinearMap

private theorem unweight_apply (z : WeightedPairs) :
    unweight z = ((WithLp.ofLp z).1, Real.sqrt 2 • (WithLp.ofLp z).2) := rfl

private def weight : (V × H) →L[ℝ] WeightedPairs :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V H).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ V H).prod
      ((Real.sqrt 2)⁻¹ • ContinuousLinearMap.snd ℝ V H))

private theorem weight_unweight (z : WeightedPairs) : weight (unweight z) = z := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ V H).injective
  change ((WithLp.ofLp z).1, (Real.sqrt 2)⁻¹ • (Real.sqrt 2 • (WithLp.ofLp z).2)) =
    WithLp.ofLp z
  rw [smul_smul, inv_mul_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_smul]

/-- Pull back the pinned graph to the Hilbert product with the energy weight. -/
def formSubspace : Submodule ℝ WeightedPairs :=
  G.topologicalClosure.comap unweight.toLinearMap

/-- The Hilbert realization of D, carrying the exact E₁ norm. -/
abbrev FormSpace := ↥formSubspace

private theorem closed_formSubspace : IsClosed (formSubspace : Set WeightedPairs) :=
  G.isClosed_topologicalClosure.preimage unweight.continuous

instance formSpace_complete : CompleteSpace FormSpace :=
  closed_formSubspace.completeSpace_coe

private def pairCLM : FormSpace →L[ℝ] (V × H) :=
  unweight.comp formSubspace.subtypeL

/-- Inclusion of the form domain in the value space. -/
def i : FormSpace →L[ℝ] V := (ContinuousLinearMap.fst ℝ V H).comp pairCLM

/-- The unscaled particle gradient on the Hilbert realization of the domain. -/
def grad : FormSpace →L[ℝ] H := (ContinuousLinearMap.snd ℝ V H).comp pairCLM

theorem pair_mem_graph (u : FormSpace) : (i u, grad u) ∈ T.graph := by
  rw [graph_grad]
  exact u.property

/-- Read a point of the unscaled graph as a point in the form space. -/
def ofGraph (z : V × H) (hz : z ∈ G.topologicalClosure) : FormSpace :=
  ⟨weight z, by
    change unweight (weight z) ∈ G.topologicalClosure
    rw [unweight_apply]
    change (z.1, Real.sqrt 2 • ((Real.sqrt 2)⁻¹ • z.2)) ∈ G.topologicalClosure
    rw [smul_smul, mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_smul]
    exact hz⟩

@[simp] theorem i_ofGraph (z : V × H) (hz : z ∈ G.topologicalClosure) :
    i (ofGraph z hz) = z.1 := rfl

@[simp] theorem grad_ofGraph (z : V × H) (hz : z ∈ G.topologicalClosure) :
    grad (ofGraph z hz) = z.2 := by
  change Real.sqrt 2 • ((Real.sqrt 2)⁻¹ • z.2) = z.2
  rw [smul_smul, mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_smul]

/-- Forget the stronger form norm and retain the element of the partial domain. -/
def toDomain (u : FormSpace) : D :=
  ⟨i u, LinearPMap.mem_domain_of_mem_graph (pair_mem_graph u)⟩

@[simp] theorem coe_toDomain (u : FormSpace) : (toDomain u : V) = i u := rfl

@[simp] theorem T_toDomain (u : FormSpace) : T (toDomain u) = grad u :=
  ((LinearPMap.image_iff (toDomain u).property).2 (pair_mem_graph u)).symm

def ofDomain (u : D) : FormSpace :=
  ofGraph (u, T u) (graph_grad ▸ T.mem_graph u)

@[simp] theorem i_ofDomain (u : D) : i (ofDomain u) = u := i_ofGraph _ _
@[simp] theorem grad_ofDomain (u : D) : grad (ofDomain u) = T u := grad_ofGraph _ _

theorem form_ext {u v : FormSpace} (hi : i u = i v) (hg : grad u = grad v) : u = v := by
  have h : unweight u.val = unweight v.val := Prod.ext hi hg
  exact Subtype.ext (by simpa only [weight_unweight] using congrArg weight h)

@[simp] theorem toDomain_ofDomain (u : D) : toDomain (ofDomain u) = u :=
  Subtype.ext (i_ofDomain u)

@[simp] theorem ofDomain_toDomain (u : FormSpace) : ofDomain (toDomain u) = u :=
  form_ext (i_ofDomain _) ((grad_ofDomain _).trans (T_toDomain u))

theorem i_injective : Function.Injective i := by
  intro u v h
  have hd : toDomain u = toDomain v := Subtype.ext h
  simpa only [ofDomain_toDomain] using congrArg ofDomain hd

/-- The symmetric energy, including the Brownian factor of one half. -/
def E : FormSpace →ₗ[ℝ] FormSpace →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => (1 / 2 : ℝ) * inner ℝ (grad u) (grad v))
    (by intros; simp [inner_add_left, mul_add])
    (by intros; simp [real_inner_smul_left, mul_left_comm])
    (by intros; simp [inner_add_right, mul_add])
    (by intros; simp [real_inner_smul_right, mul_left_comm])

theorem E_apply (u v : FormSpace) : E u v = (1 / 2 : ℝ) * inner ℝ (grad u) (grad v) :=
  rfl

theorem E_ofDomain (u v : D) :
    E (ofDomain u) (ofDomain v) = (1 / 2 : ℝ) * inner ℝ (T u) (T v) := by
  simp only [E_apply, grad_ofDomain]

def E1 (u v : FormSpace) : ℝ := inner ℝ (i u) (i v) + E u v

theorem E1_eq_inner (u v : FormSpace) : E1 u v = inner ℝ u v := by
  rw [E1, E_apply]
  change inner ℝ (WithLp.ofLp u.val).1 (WithLp.ofLp v.val).1 +
    (1 / 2 : ℝ) * inner ℝ (Real.sqrt 2 • (WithLp.ofLp u.val).2)
      (Real.sqrt 2 • (WithLp.ofLp v.val).2) = inner ℝ u.val v.val
  rw [WithLp.prod_inner_apply, real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc (Real.sqrt 2), Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem norm_sq_eq_E1 (u : FormSpace) : ‖u‖ ^ 2 = E1 u u := by
  rw [E1_eq_inner, real_inner_self_eq_norm_sq]

theorem core_pair_mem_graph (f : D0Subtype mu) :
    (value f, gradClass f) ∈ G := by
  exact ⟨f, rfl⟩

def coreEmbed (f : D0Subtype mu) : FormSpace :=
  ofGraph (value f, gradClass f) (G.le_topologicalClosure (core_pair_mem_graph f))

@[simp] theorem i_coreEmbed (f : D0Subtype mu) : i (coreEmbed f) = value f :=
  i_ofGraph _ _

@[simp] theorem grad_coreEmbed (f : D0Subtype mu) : grad (coreEmbed f) = gradClass f :=
  grad_ofGraph _ _

theorem core_embed (f : D0Subtype mu) :
    ∃ u : FormSpace, i u = value f ∧ grad u = gradClass f :=
  ⟨coreEmbed f, i_coreEmbed f, grad_coreEmbed f⟩

theorem core_embed_domain (f : D0Subtype mu) :
    ∃ u : D, (u : V) = value f ∧ T u = gradClass f :=
  ⟨toDomain (coreEmbed f), i_coreEmbed f, (T_toDomain _).trans (grad_coreEmbed f)⟩

theorem E_coreEmbed (f g : D0Subtype mu) : E (coreEmbed f) (coreEmbed g) = E0 mu f.1 g.1 := by
  rw [E_apply, grad_coreEmbed, grad_coreEmbed, E0_eq_inner]

/-- The raw core is dense in the form norm itself. -/
theorem denseRange_coreEmbed : DenseRange coreEmbed := by
  intro u
  have hu : unweight u.val ∈ closure (range (graphMap mu)) := u.property
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hu
  choose f hf using hs
  refine mem_closure_iff_seq_limit.mpr ⟨fun n => coreEmbed (f n),
    fun n => mem_range_self (f n), ?_⟩
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n => weight (graphMap mu (f n))) atTop (𝓝 u.val)
  simpa only [Function.comp_def, hf, weight_unweight] using
    (weight.continuous.tendsto (unweight u.val)).comp hlim

theorem denseRange_i : DenseRange i := by
  apply UnmarkedDense.denseRange_value_mu.mono
  rintro v ⟨f, rfl⟩
  exact ⟨coreEmbed f, i_coreEmbed f⟩

/-- The value-space class of the constant function one. -/
def oneV : V := (memLp_const (1 : ℝ)).toLp (1 : Conf → ℝ)

theorem one_mem_graph : (oneV, (0 : H)) ∈ G := by
  let f : D0Subtype mu := ⟨1, one_mem_D0⟩
  have hzero : particleGrad (1 : Conf → ℝ) = 0 := by
    funext p
    exact gradient_fun_const _ _
  have hg : gradClass f = 0 := by
    have hz : particleGrad f.1 = 0 := hzero
    have he := (MemLp.coeFn_toLp f.2.2.2)
    apply Lp.ext
    exact he.trans ((Filter.EventuallyEq.of_eq hz).trans (Lp.coeFn_zero _ _ _).symm)
  have h := core_pair_mem_graph f
  change (oneV, gradClass f) ∈ G at h
  simpa only [hg] using h

theorem exists_form_one : ∃ u : FormSpace, i u = oneV ∧ grad u = 0 := by
  let hz := G.le_topologicalClosure one_mem_graph
  exact ⟨ofGraph (oneV, 0) hz, i_ofGraph _ _, grad_ofGraph _ _⟩

theorem oneV_ae : (⇑oneV) =ᵐ[mu] (1 : Conf → ℝ) :=
  MemLp.coeFn_toLp (memLp_const (1 : ℝ))

theorem exists_oneD : ∃ u : D, (u : V) = oneV ∧ T u = 0 := by
  obtain ⟨u, hu, hg⟩ := exists_form_one
  exact ⟨toDomain u, hu, (T_toDomain u).trans hg⟩

end
end Ginibre.Dyn.UnmarkedForm
