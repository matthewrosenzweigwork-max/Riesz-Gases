import Ginibre.Dyn.RelClosable
import Ginibre.Dirichlet.FormSemigroup

/-! The pinned ordinary Palm form shared by the environment and variance
identifications. The form is realized from the dD2a derivative graph. -/

noncomputable section

namespace Ginibre.Dyn.RelativeForm

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace
open Ginibre.ConfSpace (Conf)
open GinibrePalm (palmLaw)
open Ginibre.Core Ginibre.Static
open Ginibre.Dirichlet (ClosedForm)
open Ginibre.Dyn.IBPCore (relativeSectorGraph integral_transDir_eq_force_on_relaxedGraph)

abbrev V := Lp ℝ 2 palmLaw
abbrev DSlot := Lp ℂ 2 palmLaw
abbrev ZSlot := Lp ℂ 2 GinInst.νs
abbrev Der := DSlot × ZSlot
abbrev Weighted := WithLp 2 (V × WithLp 2 Der)

private def unweight : Weighted ≃L[ℝ] V × Der :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V (WithLp 2 Der)).trans
    ((ContinuousLinearEquiv.refl ℝ V).prodCongr
      (Units.mk0 (Real.sqrt 2) (by positivity) • WithLp.prodContinuousLinearEquiv 2 ℝ _ _))

def relSubspace : Submodule ℝ Weighted :=
  relativeSectorGraph.comap unweight.toLinearEquiv.toLinearMap

abbrev RelDom := ↥relSubspace

private theorem relGraph_closed : IsClosed (relativeSectorGraph : Set (V × Der)) := by
  have h := RelClosable.ginInf_relative_closable_pinned.2.2
  have hc := h.2.1
  rwa [LinearPMap.IsClosed, h.1] at hc

instance relDom_complete : CompleteSpace RelDom :=
  (relGraph_closed.preimage unweight.continuous).completeSpace_coe

/-- The value and both unscaled physical derivatives. -/
def tripleCLM : RelDom →L[ℝ] V × Der := unweight.toContinuousLinearMap.comp relSubspace.subtypeL
def incl : RelDom →L[ℝ] V := (ContinuousLinearMap.fst ℝ V Der).comp tripleCLM
def commonDer : RelDom →L[ℝ] DSlot :=
  (ContinuousLinearMap.fst ℝ DSlot ZSlot).comp
    ((ContinuousLinearMap.snd ℝ V Der).comp tripleCLM)
def occDer : RelDom →L[ℝ] ZSlot :=
  (ContinuousLinearMap.snd ℝ DSlot ZSlot).comp
    ((ContinuousLinearMap.snd ℝ V Der).comp tripleCLM)

theorem triple_mem_graph (u : RelDom) : (incl u, commonDer u, occDer u) ∈ relativeSectorGraph :=
  u.property

def ofGraph (z : V × Der) (hz : z ∈ relativeSectorGraph) : RelDom :=
  ⟨unweight.symm z, by
    change unweight (unweight.symm z) ∈ relativeSectorGraph
    simpa only [unweight.apply_symm_apply] using hz⟩

@[simp] theorem triple_ofGraph (z : V × Der) (hz : z ∈ relativeSectorGraph) :
    tripleCLM (ofGraph z hz) = z := unweight.apply_symm_apply z

theorem incl_injective : Function.Injective incl := by
  let T := relativeSectorGraph.toLinearPMap
  have h := RelClosable.ginInf_relative_closable_pinned.2.2
  intro u v huv
  have hu : (incl u, commonDer u, occDer u) ∈ T.graph := h.1.symm ▸ triple_mem_graph u
  have hv : (incl v, commonDer v, occDer v) ∈ T.graph := h.1.symm ▸ triple_mem_graph v
  have he := T.mem_graph_snd_inj hu hv huv
  exact Subtype.ext (unweight.injective (Prod.ext huv he))

theorem incl_dense : DenseRange incl := by
  let T := relativeSectorGraph.toLinearPMap
  have h := RelClosable.ginInf_relative_closable_pinned.2.2
  apply h.2.2.mono
  intro v hv
  change v ∈ T.domain at hv
  let u : T.domain := ⟨v, hv⟩
  let p : V × Der := (v, T u)
  have hp : p ∈ relativeSectorGraph := h.1 ▸ T.mem_graph u
  exact ⟨ofGraph p hp, congrArg Prod.fst (triple_ofGraph p hp)⟩

def energy : RelDom →ₗ[ℝ] RelDom →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v => (1 / 2 : ℝ) *
      (inner ℝ (commonDer u) (commonDer v) + inner ℝ (occDer u) (occDer v)))
    (by intros; simp only [map_add, inner_add_left]; ring)
    (by intros; simp only [map_smul, real_inner_smul_left, smul_eq_mul]; ring)
    (by intros; simp only [map_add, inner_add_right]; ring)
    (by intros; simp only [map_smul, real_inner_smul_right, smul_eq_mul]; ring)

theorem energy_nonneg (u : RelDom) : 0 ≤ energy u u := by
  change 0 ≤ (1 / 2 : ℝ) *
    (inner ℝ (commonDer u) (commonDer u) + inner ℝ (occDer u) (occDer u))
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  positivity

theorem graph_inner (u v : RelDom) :
    inner ℝ u v = inner ℝ (incl u) (incl v) + energy u v := by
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

/-- The closed ordinary environment form determined by the dD2a graph. -/
def relativeForm : ClosedForm V RelDom where
  incl := incl
  injective := incl_injective
  dense := incl_dense
  energy := energy
  nonneg := energy_nonneg
  graph_inner := graph_inner

/-- Graph and energy contract for the ordinary relative form. -/
def RelativePin {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (F : ClosedForm V D) (d : D →L[ℝ] DSlot) (z : D →L[ℝ] ZSlot) : Prop :=
  Set.range (fun u : D => (F.incl u, d u, z u)) =
      (relativeSectorGraph : Set (V × Der)) ∧
  ∀ u v : D, 2 * F.energy u v = inner ℝ (d u) (d v) + inner ℝ (z u) (z v)

/-- The ordinary form realizes the closed derivative graph and its factor of one half. -/
theorem relativePin : RelativePin relativeForm commonDer occDer := by
  refine ⟨?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact triple_mem_graph u
    · intro hz
      exact ⟨ofGraph z hz, triple_ofGraph z hz⟩
  · intro u v
    change 2 * ((1/2 : ℝ) * (inner ℝ (commonDer u) (commonDer v) +
      inner ℝ (occDer u) (occDer v))) = _
    ring

/-- The physical sectors give the same measured closed graph as the kinematic
representatives used by the relative closability endpoint. -/
theorem relativeSectorGraph_eq_ordinary :
    relativeSectorGraph =
      relaxedGraph palmLaw GinInst.νs (coreGraph palmLaw GinInst.νs GinInst.kin Csector) :=
  relaxedGraph_kinD_eq Csector

/-- Pin the graph to the actual closure of the finite-energy sector operator. -/
theorem relativeForm_graph :
    Set.range (fun u : RelDom => (relativeForm.incl u, commonDer u, occDer u)) =
      (RelClosable.rawRelativeSectorGraph.toLinearPMap.closure.graph : Set (V × Der)) := by
  rw [RelClosable.ginInf_relative_closable_pinned.raw_closure_pinned.2.2]
  exact relativePin.1

private theorem rawGraph_closure :
    RelClosable.rawRelativeSectorGraph.topologicalClosure = relativeSectorGraph := by
  obtain ⟨hraw, hclosable, hclosed⟩ := RelClosable.ginInf_relative_closable_pinned.raw_closure_pinned
  rw [← hraw, ← hclosed]
  exact hclosable.graph_closure_eq_closure_graph

/-- Embed a finite-energy sector triple in the completed form norm. -/
def coreEmbed (x : RelClosable.rawRelativeSectorGraph) : RelDom :=
  ofGraph x.val (rawGraph_closure ▸ RelClosable.rawRelativeSectorGraph.le_topologicalClosure x.property)

@[simp] theorem triple_coreEmbed (x : RelClosable.rawRelativeSectorGraph) :
    tripleCLM (coreEmbed x) = x.val :=
  triple_ofGraph x.val _

/-- The dD2a raw graph is dense in the full form norm. -/
theorem denseRange_coreEmbed : DenseRange coreEmbed := by
  intro u
  have hu : tripleCLM u ∈ closure (RelClosable.rawRelativeSectorGraph : Set (V × Der)) := by
    change tripleCLM u ∈ RelClosable.rawRelativeSectorGraph.topologicalClosure
    rw [rawGraph_closure]
    exact u.property
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hu
  let x (n : ℕ) : RelClosable.rawRelativeSectorGraph := ⟨s n, hs n⟩
  refine mem_closure_iff_seq_limit.mpr ⟨fun n => coreEmbed (x n), fun n => mem_range_self (x n), ?_⟩
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n => unweight.symm (s n)) atTop (𝓝 u.val)
  simpa only [Function.comp_def, show tripleCLM u = unweight u.val from rfl,
    unweight.symm_apply_apply] using (unweight.symm.continuous.tendsto (tripleCLM u)).comp hlim

/-- The ordinary analytic semigroup shared by dD2b and dE4. -/
abbrev semigroup (t : ℝ≥0) : V →L[ℝ] V := relativeForm.semigroup t

/-- The real cell action on the full domain of the pinned form. -/
def cellAction (a : ℂ) (u : RelDom) : ℝ :=
  ‖Lp.const 2 palmLaw a - commonDer u‖ ^ 2 + ‖occDer u‖ ^ 2

theorem action_eq_ofReal_cellAction (a : ℂ) (u : RelDom) :
    action palmLaw GinInst.νs a (H3.toTrial (ν := palmLaw) (νs := GinInst.νs) (tripleCLM u)) = ENNReal.ofReal (cellAction a u) := by
  rw [action_toTrial_eq_enorm]
  change ‖Lp.const 2 palmLaw a - commonDer u‖ₑ ^ 2 + ‖occDer u‖ₑ ^ 2 = _
  rw [cellAction, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, ofReal_norm]

theorem q_eq_iInf_cellAction (a : ℂ) :
    DS0.q a = ⨅ u : RelDom, ENNReal.ofReal (cellAction a u) := by
  change coeff palmLaw GinInst.νs
    (H3.toTrial '' (relaxedGraph palmLaw GinInst.νs
      (coreGraph palmLaw GinInst.νs GinInst.kin Csector) : Set (V × Der))) a = _
  rw [← relativeSectorGraph_eq_ordinary]
  apply le_antisymm
  · refine le_iInf fun u => ?_
    rw [← action_eq_ofReal_cellAction]
    have hu : H3.toTrial (ν := palmLaw) (νs := GinInst.νs) (tripleCLM u) ∈
        H3.toTrial '' (relativeSectorGraph : Set (V × Der)) :=
      ⟨tripleCLM u, triple_mem_graph u, rfl⟩
    exact coeff_le_action hu a
  · refine le_coeff_iff.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    let u := ofGraph x hx
    have hu : tripleCLM u = x := triple_ofGraph x hx
    rw [← hu, action_eq_ofReal_cellAction]
    exact iInf_le _ u

theorem q_toReal_eq_iInf_cellAction (a : ℂ) :
    (DS0.q a).toReal = ⨅ u : RelDom, cellAction a u := by
  rw [q_eq_iInf_cellAction, ENNReal.toReal_iInf (fun _ => ENNReal.ofReal_ne_top)]
  have h (u : RelDom) : 0 ≤ cellAction a u := by unfold cellAction; positivity
  simp only [ENNReal.toReal_ofReal (h _)]

/-- The directional Palm force as the same real L² vector used by the E4 contract. -/
def forceLp (e : ℂ) : V := (Force2.bDir_memLp e).toLp (Force2.bDir e)

theorem norm_direction_const (e : ℂ) : ‖Lp.const 2 palmLaw e‖ = ‖e‖ := by
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one] using
    (Lp.norm_const' (μ := palmLaw) (p := 2) (c := e) (by norm_num) (by norm_num))

theorem integral_commonDer_eq_force (e : ℂ) (u : RelDom) :
    (∫ η, inner ℝ e (commonDer u η) ∂palmLaw) =
      2 * ∫ η, Force2.bDir e η * relativeForm.incl u η ∂palmLaw :=
  integral_transDir_eq_force_on_relaxedGraph e (triple_mem_graph u)

theorem force_pairing (e : ℂ) (u : RelDom) :
    inner ℝ (forceLp e) (relativeForm.incl u) =
      (1/2 : ℝ) * inner ℝ (Lp.const 2 palmLaw e) (commonDer u) := by
  have hb : inner ℝ (forceLp e) (relativeForm.incl u) =
      ∫ η, Force2.bDir e η * relativeForm.incl u η ∂palmLaw := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(Force2.bDir_memLp e).coeFn_toLp] with η hη
    change forceLp e η = Force2.bDir e η at hη
    simp [hη, RCLike.inner_apply, mul_comm]
  have hd : inner ℝ (Lp.const 2 palmLaw e) (commonDer u) =
      ∫ η, inner ℝ e (commonDer u η) ∂palmLaw := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 palmLaw e] with η hη
    simp only [hη, Function.const_apply]
  rw [hb, hd, integral_commonDer_eq_force]
  ring

theorem cellAction_eq_energy (a : ℂ) (u : RelDom) :
    cellAction a u =
      ‖a‖ ^ 2 - 4 * inner ℝ (forceLp a) (relativeForm.incl u) + 2 * relativeForm.energy u u := by
  rw [cellAction, norm_sub_sq_real, norm_direction_const, force_pairing,
    relativePin.2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

theorem q_toReal_eq_iInf_energy (a : ℂ) :
    (DS0.q a).toReal = ⨅ u : RelDom,
      ‖a‖ ^ 2 - 4 * inner ℝ (forceLp a) (relativeForm.incl u) + 2 * relativeForm.energy u u := by
  rw [q_toReal_eq_iInf_cellAction]
  simp_rw [cellAction_eq_energy]

/-- Energy-only force bound for the Riesz step on the square-root range. -/
theorem force_pairing_sq_le (e : ℂ) (u : RelDom) :
    (inner ℝ (forceLp e) (relativeForm.incl u)) ^ 2 ≤
      ‖e‖ ^ 2 * relativeForm.energy u u / 2 := by
  have h := abs_real_inner_le_norm (Lp.const 2 palmLaw e) (commonDer u)
  rw [norm_direction_const] at h
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at hsq
  have hE := relativePin.2 u u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hE
  rw [force_pairing, mul_pow]
  calc
    _ ≤ (1/2 : ℝ)^2 * (‖e‖^2 * ‖commonDer u‖^2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ ‖e‖ ^ 2 * relativeForm.energy u u / 2 := by
      have hg : ‖commonDer u‖^2 ≤ 2 * relativeForm.energy u u := by
        linarith [sq_nonneg ‖occDer u‖]
      have hm := mul_le_mul_of_nonneg_left hg (sq_nonneg ‖e‖)
      linarith

end Ginibre.Dyn.RelativeForm
