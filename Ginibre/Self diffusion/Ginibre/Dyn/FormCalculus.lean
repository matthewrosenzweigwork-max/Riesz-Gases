import Ginibre.Dyn.UnmarkedForm
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Normed.Module.WeakDual

/-! Composition and locality of the closed unmarked Ginibre form. -/

namespace Ginibre.Dyn.FormCalculus

open Filter Function MeasureTheory Set Topology
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core
open Ginibre.Dyn.UnmarkedCore Ginibre.Dyn.UnmarkedForm Ginibre.Static
open scoped ContDiff ENNReal NNReal

noncomputable section

local notation "particleLaw" => particleMeasure mu

private theorem ae_lift_fst {P : Conf → Prop} (hP : MeasurableSet {ξ | P ξ})
    (h : ∀ᵐ ξ ∂mu, P ξ) : ∀ᵐ q ∂particleLaw, P q.1 := by
  apply (Measure.ae_compProd_iff (measurable_fst hP)).2
  exact h.mono fun _ hx => Eventually.of_forall fun _ => hx

private theorem move_zero_ae : ∀ᵐ q ∂particleLaw, GinInst.kin.move q 0 = q.1 := by
  have h : ∀ᵐ q ∂particleLaw, 1 ≤ q.1.toMeasure {q.2} := by
    apply (Measure.ae_compProd_iff (measurable_swap measurableSet_atomSet)).2
    exact Eventually.of_forall fun ξ => by
      have hs : ∀ᵐ z ∂ξ.toMeasure, 0 < ξ.toMeasure {z} := ae_iff.2 (measure_compl_atoms ξ)
      filter_upwards [hs] with z hz
      obtain ⟨k, hk⟩ := ξ.count_nat {z} (measurableSet_singleton z) Bornology.isBounded_singleton
      change 1 ≤ ξ.toMeasure {z}
      rw [hk] at hz ⊢
      exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hz : 0 < k)
  filter_upwards [h] with q hq
  apply Conf.ext
  simpa only [GinInst.kin, add_zero, GinInst.addDirac] using (eraseAt_add q.1 q.2 hq).symm

private theorem comp_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : MemLp f 2 μ) {φ : ℝ → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) :
    MemLp (fun x => φ (f x)) 2 μ := by
  refine ((hf.norm.const_smul (C : ℝ)).add (memLp_const ‖φ 0‖)).of_le
    (hφ.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  have h₁ : ‖φ (f x) - φ 0‖ ≤ (C : ℝ) * ‖f x‖ := by
    simpa using hφ.norm_sub_le (f x) 0
  have h₂ := norm_add_le (φ (f x) - φ 0) (φ 0)
  rw [sub_add_cancel] at h₂
  change ‖φ (f x)‖ ≤ ‖(C : ℝ) * ‖f x‖ + ‖φ 0‖‖
  rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg C.coe_nonneg (norm_nonneg _)) (norm_nonneg _))]
  exact h₂.trans (add_le_add h₁ le_rfl)

private theorem smul_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : α → ℝ} {g : α → ℂ} (ha : Measurable a) (hg : MemLp g 2 μ)
    {C : ℝ} (hC : ∀ x, ‖a x‖ ≤ C) : MemLp (fun x => a x • g x) 2 μ := by
  apply hg.of_le_mul (c := C) (ha.aestronglyMeasurable.smul hg.aestronglyMeasurable)
  exact Eventually.of_forall fun x => by
    change ‖a x • g x‖ ≤ C * ‖g x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

private theorem lp_dist_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {a b c d : Lp E 2 μ} {C : ℝ}
    (h : ∀ᵐ x ∂μ, ‖a x - b x‖ ≤ C * ‖c x - d x‖) :
    dist a b ≤ C * dist c d := by
  rw [dist_eq_norm_sub, dist_eq_norm_sub]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h, Lp.coeFn_sub a b, Lp.coeFn_sub c d] with x hx hab hcd
  rwa [hab, hcd]

private theorem core_chain {f : D0Subtype mu} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    particleGrad (fun ξ => φ (f.1 ξ)) =ᵐ[particleLaw]
      fun q => deriv φ (f.1 q.1) • particleGrad f.1 q := by
  filter_upwards [move_zero_ae] with q hq
  have h : DifferentiableAt ℝ φ (f.1 (GinInst.kin.move q 0)) :=
    hφ.differentiable (by simp) _
  change gradient (fun y : ℂ => φ (f.1 (GinInst.kin.move q y))) 0 = _
  rw [gradient_comp_hasDerivAt ((guard_kin_Csector f.2.1).2 q) h.hasDerivAt, hq]
  rfl

private def coreComp (f : D0Subtype mu) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {C : ℝ≥0} (hbd : ∀ s, ‖deriv φ s‖ ≤ C) : D0Subtype mu := by
  have hder : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hlip := lipschitzWith_of_nnnorm_deriv_le (C := C) (hφ.differentiable (by simp)) hbd
  refine ⟨fun ξ => φ (f.1 ξ), comp_mem_Csector hφ f.2.1, comp_memLp f.2.2.1 hlip, ?_⟩
  exact (smul_memLp (hder.measurable.comp (f.2.1.1.comp measurable_fst)) f.2.2.2
    (fun q : Conf × ℂ => hbd (f.1 q.1))).ae_eq (core_chain hφ).symm

/-- Smooth composition on the closed graph, with the particle-space chain rule. -/
theorem smooth_chain_rule (u : FormSpace) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {C : ℝ≥0} (hbd : ∀ s, ‖deriv φ s‖ ≤ C) :
    ∃ v : FormSpace, (⇑(i v)) =ᵐ[mu] (fun ξ => φ (i u ξ)) ∧
      (⇑(grad v)) =ᵐ[particleLaw] (fun q => deriv φ (i u q.1) • grad u q) := by
  have hder : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hlip := lipschitzWith_of_nnnorm_deriv_le (C := C) (hφ.differentiable (by simp)) hbd
  have hu : (i u, grad u) ∈ G.topologicalClosure := graph_grad ▸ pair_mem_graph u
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 hu
  choose f hf using fun n => LinearMap.mem_range.1 (hs n)
  have hpair : Tendsto (fun n => (value (f n), gradClass (f n))) atTop (𝓝 (i u, grad u)) := by
    change Tendsto (graphMap mu ∘ f) atTop (𝓝 (i u, grad u))
    rwa [show graphMap mu ∘ f = s from funext hf]
  have hv : Tendsto (fun n => value (f n)) atTop (𝓝 (i u)) := hpair.fst_nhds
  have hg : Tendsto (fun n => gradClass (f n)) atTop (𝓝 (grad u)) := hpair.snd_nhds
  obtain ⟨k, hk, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  let g (n : ℕ) := f (k n)
  have hga : ∀ᵐ ξ ∂mu, Tendsto (fun n => (g n).1 ξ) atTop (𝓝 (i u ξ)) := by
    filter_upwards [hae, ae_all_iff.2 (fun n => MemLp.coeFn_toLp (g n).2.2.1)] with ξ hx he
    simpa only [← he, g, value] using hx
  have hgap : ∀ᵐ q ∂particleLaw, Tendsto (fun n => (g n).1 q.1) atTop (𝓝 (i u q.1)) := by
    apply ae_lift_fst _ hga
    simpa only [tendsto_sub_nhds_zero_iff] using
      (measurableSet_tendsto (l := atTop) (𝓝 (0 : ℝ))
        (f := fun n ξ => (g n).1 ξ - i u ξ)
        (fun n => (g n).2.1.1.sub (Lp.stronglyMeasurable (i u)).measurable))
  let w := (comp_memLp (Lp.memLp (i u)) hlip).toLp (fun ξ => φ (i u ξ))
  let a (n : ℕ) (q : Conf × ℂ) := deriv φ ((g n).1 q.1)
  let aLimit (q : Conf × ℂ) := deriv φ (i u q.1)
  have ma (n : ℕ) : Measurable (a n) := hder.measurable.comp ((g n).2.1.1.comp measurable_fst)
  have maLimit : Measurable aLimit :=
    hder.measurable.comp ((Lp.stronglyMeasurable (i u)).measurable.comp measurable_fst)
  have hm (n : ℕ) := smul_memLp (ma n) (Lp.memLp (grad u)) (fun q => hbd ((g n).1 q.1))
  have hmLimit := smul_memLp maLimit (Lp.memLp (grad u)) (fun q => hbd (i u q.1))
  let z (n : ℕ) := (hm n).toLp (fun q => a n q • grad u q)
  let zLimit := hmLimit.toLp (fun q => aLimit q • grad u q)
  have hz : Tendsto z atTop (𝓝 zLimit) := by
    refine tendsto_toLp_of_dominated hm hmLimit ((Lp.memLp (grad u)).const_smul (2 * (C : ℝ))) ?_ ?_
    · intro n
      exact Eventually.of_forall fun q => by
        change ‖a n q • grad u q - aLimit q • grad u q‖ ≤ ‖(2 * (C : ℝ)) • grad u q‖
        rw [norm_smul]
        have h := norm_sub_le (a n q • grad u q) (aLimit q • grad u q)
        simp only [norm_smul] at h
        refine h.trans ?_
        rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) C.coe_nonneg)]
        calc
          _ ≤ (C : ℝ) * ‖grad u q‖ + (C : ℝ) * ‖grad u q‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (hbd ((g n).1 q.1)) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hbd (i u q.1)) (norm_nonneg _))
          _ = _ := by ring
    · exact hgap.mono fun q hq => ((hder.tendsto _).comp hq).smul_const _
  have hw : Tendsto (fun n => value (coreComp (g n) hφ hbd)) atTop (𝓝 w) := by
    apply tendsto_iff_dist_tendsto_zero.2
    refine squeeze_zero (g := fun n => (C : ℝ) * dist (value (g n)) (i u))
      (fun _ => dist_nonneg) (fun n => ?_) ?_
    · apply lp_dist_le (c := value (g n)) (d := i u)
      filter_upwards [MemLp.coeFn_toLp (coreComp (g n) hφ hbd).2.2.1,
        MemLp.coeFn_toLp (comp_memLp (Lp.memLp (i u)) hlip), MemLp.coeFn_toLp (g n).2.2.1]
        with ξ h₁ h₂ h₃
      change value (coreComp (g n) hφ hbd) ξ = φ ((g n).1 ξ) at h₁
      change value (g n) ξ = (g n).1 ξ at h₃
      rw [h₁, h₂, h₃]
      exact hlip.norm_sub_le _ _
    · simpa using (tendsto_iff_dist_tendsto_zero.1 (hv.comp hk.tendsto_atTop)).const_mul (C : ℝ)
  have hz' : Tendsto (fun n => gradClass (coreComp (g n) hφ hbd)) atTop (𝓝 zLimit) := by
    apply tendsto_iff_dist_tendsto_zero.2
    refine squeeze_zero (fun _ => dist_nonneg)
      (fun n => dist_triangle _ (z n) _) ?_
    have hsmall : Tendsto (fun n => dist (gradClass (coreComp (g n) hφ hbd)) (z n)) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n => (C : ℝ) * dist (gradClass (g n)) (grad u))
        (fun _ => dist_nonneg) (fun n => ?_) ?_
      · apply lp_dist_le (c := gradClass (g n)) (d := grad u)
        filter_upwards [MemLp.coeFn_toLp (coreComp (g n) hφ hbd).2.2.2,
          MemLp.coeFn_toLp (hm n), core_chain (f := g n) hφ, MemLp.coeFn_toLp (g n).2.2.2]
          with q h₁ h₂ h₃ h₄
        change gradClass (coreComp (g n) hφ hbd) q =
          particleGrad (fun ξ => φ ((g n).1 ξ)) q at h₁
        change gradClass (g n) q = particleGrad (g n).1 q at h₄
        rw [h₁, h₂, h₃, h₄]
        change ‖a n q • particleGrad (g n).1 q - a n q • grad u q‖ ≤ _
        rw [← smul_sub, norm_smul]
        exact mul_le_mul_of_nonneg_right (hbd _) (norm_nonneg _)
      · simpa using (tendsto_iff_dist_tendsto_zero.1 (hg.comp hk.tendsto_atTop)).const_mul (C : ℝ)
    simpa using hsmall.add (tendsto_iff_dist_tendsto_zero.1 hz)
  have hclosed : (w, zLimit) ∈ G.topologicalClosure :=
    G.isClosed_topologicalClosure.mem_of_tendsto (hw.prodMk_nhds hz')
      (Eventually.of_forall fun n => G.le_topologicalClosure (core_pair_mem_graph _))
  let v := ofGraph (w, zLimit) hclosed
  refine ⟨v, ?_, ?_⟩
  · change (⇑w) =ᵐ[mu] _
    exact MemLp.coeFn_toLp _
  · have hv : grad v = zLimit := grad_ofGraph _ _
    rw [hv]
    exact MemLp.coeFn_toLp _

/-- The chain rule written in the original partial-operator domain. -/
theorem smooth_chain_rule_domain (u : D) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {C : ℝ≥0} (hbd : ∀ s, ‖deriv φ s‖ ≤ C) :
    ∃ v : D, (⇑(v : V)) =ᵐ[mu] (fun ξ => φ ((u : V) ξ)) ∧
      (⇑(T v)) =ᵐ[particleLaw] (fun q => deriv φ ((u : V) q.1) • T u q) := by
  obtain ⟨v, hv, hg⟩ := smooth_chain_rule (ofDomain u) hφ hbd
  exact ⟨toDomain v, by simpa only [coe_toDomain, i_ofDomain] using hv,
    by simpa only [T_toDomain, i_ofDomain, grad_ofDomain] using hg⟩

open scoped Convolution in
private theorem smooth_normal_approx {c : ℝ → ℝ} (hc : LipschitzWith 1 c) (hc₀ : c 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ LipschitzWith 1 φ ∧ φ 0 = 0 ∧
      ∀ x, ‖φ x - c x‖ ≤ 2 * ε := by
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  let ρ := b.normed (volume : Measure ℝ)
  let F : ℝ → ℝ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] c
  have hρ : Continuous ρ := (b.contDiff_normed (n := 0)).continuous
  have hmass : ∫ t, ρ t = 1 := b.integral_normed
  have hpos (t : ℝ) : 0 ≤ ρ t := b.nonneg_normed t
  have hF : ContDiff ℝ ∞ F :=
    b.hasCompactSupport_normed.contDiff_convolution_left _
      b.contDiff_normed hc.continuous.locallyIntegrable
  have hInt (x : ℝ) : Integrable (fun t : ℝ => ρ t * c (x - t)) := by
    have hcont : Continuous (fun t : ℝ => ρ t * c (x - t)) :=
      hρ.mul (hc.continuous.comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport b.hasCompactSupport_normed.mul_right
  have hLip (x y : ℝ) : ‖F x - F y‖ ≤ ‖x - y‖ := by
    simp only [F, convolution_lsmul, smul_eq_mul]
    rw [← integral_sub (hInt x) (hInt y)]
    calc
      _ ≤ ∫ t, ρ t * ‖x - y‖ := by
        apply norm_integral_le_of_norm_le
          ((hρ.integrable_of_hasCompactSupport b.hasCompactSupport_normed).mul_const _)
        exact Eventually.of_forall fun t => by
          rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hpos t)]
          apply mul_le_mul_of_nonneg_left _ (hpos t)
          simpa only [NNReal.coe_one, one_mul, sub_sub_sub_cancel_right]
            using hc.norm_sub_le (x - t) (y - t)
      _ = ‖x - y‖ := by rw [integral_mul_const, hmass, one_mul]
  have hnear (x : ℝ) : ‖F x - c x‖ ≤ ε := by
    rw [← dist_eq_norm]
    apply b.dist_normed_convolution_le hc.continuous.aestronglyMeasurable
    intro y hy
    exact (by simpa using hc.dist_le_mul y x : dist (c y) (c x) ≤ dist y x).trans hy.le
  refine ⟨fun x => F x - F 0, hF.sub contDiff_const, ?_, sub_self _, fun x => ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul] using hLip x y
  · have hx := norm_sub_le (F x - c x) (F 0)
    have h0 : ‖F 0‖ ≤ ε := by simpa [hc₀] using hnear 0
    rw [show F x - F 0 - c x = (F x - c x) - F 0 by ring]
    exact hx.trans (by linarith [hnear x])

private theorem bounded_weak_limit {F : ℕ → FormSpace} {M : ℝ}
    (hM : ∀ n, ‖F n‖ ≤ M) :
    ∃ (U : Ultrafilter ℕ) (v : FormSpace), (U : Filter ℕ) ≤ atTop ∧
      ∀ L : FormSpace →L[ℝ] ℝ, Tendsto (fun n => L (F n)) (U : Filter ℕ) (𝓝 (L v)) := by
  let W (n : ℕ) : WeakDual ℝ FormSpace :=
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ FormSpace (F n))
  let B : Set (WeakDual ℝ FormSpace) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 M
  have hB : IsCompact B := WeakDual.isCompact_closedBall 0 M
  obtain ⟨U, hU⟩ := Filter.exists_ultrafilter_le (atTop : Filter ℕ)
  have hWB : B ∈ U.map W := by
    change B ∈ Filter.map W (U : Filter ℕ)
    apply Filter.mem_map.2
    exact Eventually.of_forall fun n => by
      change InnerProductSpace.toDual ℝ FormSpace (F n) ∈
        Metric.closedBall (0 : StrongDual ℝ FormSpace) M
      have hmem : ‖InnerProductSpace.toDual ℝ FormSpace (F n)‖ ≤ M :=
        ((InnerProductSpace.toDual ℝ FormSpace).norm_map (F n)).trans_le (hM n)
      rw [mem_closedBall_zero_iff (E := StrongDual ℝ FormSpace)]
      exact hmem
  obtain ⟨w, _, hw⟩ := hB.ultrafilter_le_nhds' (U.map W) hWB
  have hw' : Tendsto W (U : Filter ℕ) (𝓝 w) := hw
  let v : FormSpace := (InnerProductSpace.toDual ℝ FormSpace).symm (WeakDual.toStrongDual w)
  refine ⟨U, v, hU, fun L => ?_⟩
  let s : FormSpace := (InnerProductSpace.toDual ℝ FormSpace).symm L
  have h := (tendsto_iff_forall_eval_tendsto_topDualPairing.1 hw') s
  have h₁ (n : ℕ) : topDualPairing ℝ FormSpace (W n) s = L (F n) := by
    change inner ℝ (F n) s = _
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have h₂ : topDualPairing ℝ FormSpace w s = L v := by
    change WeakDual.toStrongDual w s = _
    calc
      _ = inner ℝ v s := InnerProductSpace.toDual_symm_apply.symm
      _ = inner ℝ s v := real_inner_comm _ _
      _ = _ := InnerProductSpace.toDual_symm_apply
  simpa only [h₁, h₂] using h

/-- Every real normal contraction operates on the closed Ginibre form. -/
theorem normalContraction_operates (u : FormSpace) {c : ℝ → ℝ}
    (hc : LipschitzWith 1 c) (hc₀ : c 0 = 0) :
    ∃ v : FormSpace, (⇑(i v)) =ᵐ[mu] (fun ξ => c (i u ξ)) ∧ E v v ≤ E u u := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose φ hφ hLip h0 hErr using fun n => smooth_normal_approx hc hc₀ (hε n)
  have hder (n : ℕ) (x : ℝ) : ‖deriv (φ n) x‖ ≤ (1 : ℝ≥0) :=
    norm_deriv_le_of_lipschitz (hLip n)
  choose v hv hg using fun n => smooth_chain_rule u (hφ n) (hder n)
  have hV (n : ℕ) : ‖i (v n)‖ ≤ ‖i u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hv n] with ξ hξ
    rw [hξ]
    simpa only [h0 n, sub_zero, NNReal.coe_one, one_mul] using (hLip n).norm_sub_le (i u ξ) 0
  have hG (n : ℕ) : ‖grad (v n)‖ ≤ ‖grad u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hg n] with q hq
    rw [hq, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hder n _)
  have hB (n : ℕ) : ‖v n‖ ≤ ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    simp only [norm_sq_eq_E1, E1, E_apply, real_inner_self_eq_norm_sq]
    gcongr
    · exact hV n
    · exact hG n
  let k (n : ℕ) := comp_memLp (Lp.memLp (i u)) (hLip n)
  let k0 := comp_memLp (Lp.memLp (i u)) hc
  let w := k0.toLp (fun ξ => c (i u ξ))
  have hw : Tendsto (fun n => i (v n)) atTop (𝓝 w) := by
    have he (n : ℕ) : i (v n) = (k n).toLp (fun ξ => φ n (i u ξ)) :=
      Lp.ext ((hv n).trans (MemLp.coeFn_toLp (k n)).symm)
    simp only [he]
    apply tendsto_toLp_of_dominated k k0 (memLp_const (2 : ℝ))
    · intro n
      exact Eventually.of_forall fun ξ => (hErr n _).trans (by
        dsimp [ε]
        norm_num only [Real.norm_eq_abs, abs_two]
        have h : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
        linarith)
    · exact Eventually.of_forall fun ξ => tendsto_iff_dist_tendsto_zero.2
        (squeeze_zero (g := fun n => 2 * ε n) (fun _ => dist_nonneg)
          (fun n => by simpa only [dist_eq_norm] using hErr n (i u ξ))
          (by simpa using hεt.const_mul (2 : ℝ)))
  obtain ⟨U, vLimit, hU, hWeak⟩ := bounded_weak_limit hB
  have hvLimit : i vLimit = w := by
    let L := (innerSL ℝ (i vLimit - w)).comp i
    have h₁ := hWeak L
    have h₂ := ((innerSL ℝ (i vLimit - w)).continuous.tendsto w).comp (hw.mono_left hU)
    have he := tendsto_nhds_unique h₁ h₂
    change inner ℝ (i vLimit - w) (i vLimit) = inner ℝ (i vLimit - w) w at he
    have hzero : ‖i vLimit - w‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right, he, sub_self]
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hzero))
  have hgLimit : ‖grad vLimit‖ ≤ ‖grad u‖ := by
    let L := (innerSL ℝ (grad vLimit)).comp grad
    have ht := hWeak L
    have hb : ∀ n, L (v n) ≤ ‖grad vLimit‖ * ‖grad u‖ := fun n =>
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hG n) (norm_nonneg _))
    have h := le_of_tendsto ht (Eventually.of_forall hb)
    change inner ℝ (grad vLimit) (grad vLimit) ≤ ‖grad vLimit‖ * ‖grad u‖ at h
    rw [real_inner_self_eq_norm_sq, pow_two] at h
    by_cases hz : ‖grad vLimit‖ = 0
    · simp [hz]
    · exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).1 h
  refine ⟨vLimit, by rw [hvLimit]; exact MemLp.coeFn_toLp k0, ?_⟩
  simp only [E_apply, real_inner_self_eq_norm_sq]
  gcongr


private theorem form_level_grad_zero (u : FormSpace) (c : ℝ) :
    ∀ᵐ q ∂particleLaw, i u q.1 = c → grad u q = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let ψ (s : ℝ) := b s * s
  have hψ : ContDiff ℝ ∞ ψ := b.contDiff.mul contDiff_id
  have hψs : HasCompactSupport ψ := b.hasCompactSupport.mul_right
  have hψder : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hψs
  obtain ⟨K, hK⟩ := hψder.bounded_above_of_compact_support hψs.deriv
  let A : ℝ≥0 := ⟨K, (norm_nonneg _).trans (hK 0)⟩
  have hψ₀ : deriv ψ 0 = 1 := by
    have hb : b 0 = 1 := b.one_of_mem_closedBall (by norm_num [b])
    have hd := ((b.contDiff (n := 1)).differentiable (by norm_num) (0 : ℝ)).hasDerivAt
    have hm := hd.mul (hasDerivAt_id (0 : ℝ))
    have hdψ := hm.deriv
    change deriv ψ 0 = _ at hdψ
    simpa [hb] using hdψ
  have hψext {s : ℝ} (hs : 2 < ‖s‖) : deriv ψ s = 0 := by
    apply deriv_of_notMem_tsupport
    have hsub : tsupport ψ ⊆ tsupport b := by
      apply closure_mono
      intro x hx
      by_contra hn
      exact hx (by simp [ψ, Function.notMem_support.mp hn])
    intro hh
    have hi := hsub hh
    rw [b.tsupport_eq] at hi
    exact (not_le_of_gt hs) (by simpa [b, Metric.mem_closedBall, dist_zero_right] using hi)
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let φ (n : ℕ) (s : ℝ) := ε n * ψ ((s - c) / ε n)
  have hφ (n : ℕ) : ContDiff ℝ ∞ (φ n) :=
    contDiff_const.mul (hψ.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hder (n : ℕ) (s : ℝ) : deriv (φ n) s = deriv ψ ((s - c) / ε n) := by
    have hd := (hψ.differentiable (by simp) ((s - c) / ε n)).hasDerivAt
    have hh := (hd.comp s (((hasDerivAt_id s).sub_const c).div_const (ε n))).const_mul (ε n)
    rw [show deriv (φ n) s = ε n * (deriv ψ ((s - c) / ε n) * (1 / ε n)) from hh.deriv]
    field_simp [(hε n).ne']
  have hb (n : ℕ) (s : ℝ) : ‖deriv (φ n) s‖ ≤ A := hder n s ▸ hK _
  choose v hv hg using fun n => smooth_chain_rule u (hφ n) (hb n)
  have hlimV : Tendsto (fun n => i (v n)) atTop (𝓝 0) := by
    let hM0 := (norm_nonneg _).trans (hM 0)
    let k (n : ℕ) := comp_memLp (Lp.memLp (i u))
      (lipschitzWith_of_nnnorm_deriv_le (C := A) ((hφ n).differentiable (by simp)) (hb n))
    have he (n : ℕ) : i (v n) = (k n).toLp (fun ξ => φ n (i u ξ)) :=
      Lp.ext ((hv n).trans (MemLp.coeFn_toLp (k n)).symm)
    have hbd (n : ℕ) (s : ℝ) : ‖φ n s‖ ≤ ε n * M := by
      change ‖ε n * ψ ((s - c) / ε n)‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (hε n).le]
      exact mul_le_mul_of_nonneg_left (hM _) (hε n).le
    rw [show (0 : V) = (MemLp.zero : MemLp (0 : Conf → ℝ) 2 mu).toLp 0 from (MemLp.toLp_zero _).symm]
    simp only [he]
    apply tendsto_toLp_of_dominated k MemLp.zero (memLp_const M)
    · intro n
      refine Eventually.of_forall fun ξ => ?_
      simp only [Pi.zero_apply, sub_zero]
      rw [Real.norm_of_nonneg hM0]
      have hε1 : ε n ≤ 1 := (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
      exact (hbd n _).trans (mul_le_of_le_one_left hM0 hε1)
    · refine Eventually.of_forall fun ξ => ?_
      apply tendsto_iff_norm_sub_tendsto_zero.2
      simp only [Pi.zero_apply, sub_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hbd n _)
        (by simpa using hεt.mul_const M)
  let a (q : Conf × ℂ) : ℝ := if i u q.1 = c then 1 else 0
  let aN (n : ℕ) (q : Conf × ℂ) := deriv (φ n) (i u q.1)
  have ha : Measurable a := measurable_const.ite
    (measurableSet_eq_fun ((Lp.stronglyMeasurable (i u)).measurable.comp measurable_fst)
      measurable_const) measurable_const
  have haN (n : ℕ) : Measurable (aN n) := ((hφ n).continuous_deriv (by simp)).measurable.comp
    ((Lp.stronglyMeasurable (i u)).measurable.comp measurable_fst)
  have hma := smul_memLp ha (Lp.memLp (grad u)) (C := 1) (fun q => by simp [a]; split <;> norm_num)
  have hman (n : ℕ) := smul_memLp (haN n) (Lp.memLp (grad u)) (fun q => hb n (i u q.1))
  let w := hma.toLp (fun q => a q • grad u q)
  have hlimH : Tendsto (fun n => grad (v n)) atTop (𝓝 w) := by
    have he (n : ℕ) : grad (v n) = (hman n).toLp (fun q => aN n q • grad u q) :=
      Lp.ext ((hg n).trans (MemLp.coeFn_toLp (hman n)).symm)
    simp only [he]
    apply tendsto_toLp_of_dominated hman hma ((Lp.memLp (grad u)).const_smul ((A : ℝ) + 1))
    · intro n
      refine Eventually.of_forall fun q => ?_
      change ‖aN n q • grad u q - a q • grad u q‖ ≤ ‖((A : ℝ) + 1) • grad u q‖
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, add_mul]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (hb n _) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_right (by simp [a]; split <;> norm_num) (norm_nonneg _)
    · refine Eventually.of_forall fun q => ?_
      have hpt : Tendsto (fun n => aN n q) atTop (𝓝 (a q)) := by
        by_cases he : i u q.1 = c
        · have hx (n : ℕ) : aN n q = 1 := by simp [aN, hder, he, hψ₀]
          simp only [hx, a, he, ite_true]
          exact tendsto_const_nhds
        · have hpos : 0 < |i u q.1 - c| := abs_pos.2 (sub_ne_zero.2 he)
          have hh0 : Tendsto (fun n => ε n * 2) atTop (𝓝 0) := by
            simpa using hεt.mul_const 2
          have hh : ∀ᶠ n in atTop, ε n * 2 < |i u q.1 - c| := hh0.eventually_lt_const hpos
          have hEventually : (fun n => aN n q) =ᶠ[atTop] fun _ => (0 : ℝ) := hh.mono fun n hn => by
            change deriv (φ n) (i u q.1) = 0
            rw [hder]
            apply hψext
            rw [Real.norm_eq_abs, abs_div, abs_of_pos (hε n)]
            exact (lt_div_iff₀ (hε n)).2 (by simpa only [mul_comm] using hn)
          rw [show a q = 0 by simp [a, he]]
          exact tendsto_const_nhds.congr' hEventually.symm
      exact hpt.smul_const _
  have hclosed : ((0 : V), w) ∈ T.graph :=
    T_isClosed.mem_of_tendsto (hlimV.prodMk_nhds hlimH)
      (Eventually.of_forall fun n => pair_mem_graph (v n))
  have hw : w = 0 :=
    UnmarkedClosableGin.ginInf_unmarked_closable.2.2 w (graph_grad ▸ hclosed)
  have hw' : (⇑w) =ᵐ[particleLaw] (0 : Conf × ℂ → ℂ) := by
    rw [hw]
    exact Lp.coeFn_zero _ _ _
  have heq : (fun q => a q • grad u q) =ᵐ[particleLaw] (0 : Conf × ℂ → ℂ) :=
    (MemLp.coeFn_toLp hma).symm.trans hw'
  filter_upwards [heq] with q hq hlevel
  simpa [a, hlevel] using hq

/-- The closed particle gradient vanishes almost everywhere on any level set of the value. -/
theorem level_grad_zero (u : D) (c : ℝ) :
    ∀ᵐ q ∂particleLaw, (u : V) q.1 = c → T u q = 0 := by
  simpa only [i_ofDomain, grad_ofDomain] using form_level_grad_zero (ofDomain u) c

/-- Measurable locality, which in particular applies when one value is constant near the support
of the other. -/
theorem energy_eq_zero_of_ae_level_or_zero (u v : FormSpace) (c : ℝ)
    (h : ∀ᵐ ξ ∂mu, i u ξ = c ∨ i v ξ = 0) : E u v = 0 := by
  have hu := (Lp.stronglyMeasurable (i u)).measurable
  have hv := (Lp.stronglyMeasurable (i v)).measurable
  have hl := ae_lift_fst ((measurableSet_eq_fun hu measurable_const).union
    (measurableSet_eq_fun hv measurable_const)) h
  rw [E_apply, L2.inner_def]
  have hint : (fun q => inner ℝ (grad u q) (grad v q)) =ᵐ[particleLaw] (0 : Conf × ℂ → ℝ) := by
    filter_upwards [hl, form_level_grad_zero u c, form_level_grad_zero v 0] with q hq h₀ h₁
    rcases hq with hc | hz
    · simp [h₀ hc]
    · simp [h₁ hz]
  rw [integral_congr_ae hint]
  simp

/-- Vanishing pairing for functions with disjoint compact essential supports. -/
def Local (form : FormSpace →ₗ[ℝ] FormSpace →ₗ[ℝ] ℝ) : Prop :=
  ∀ (u v : FormSpace) (K L : Set Conf), IsCompact K → IsCompact L → Disjoint K L →
    (∀ᵐ ξ ∂mu, ξ ∉ K → i u ξ = 0) → (∀ᵐ ξ ∂mu, ξ ∉ L → i v ξ = 0) → form u v = 0

theorem local_E : Local E := by
  intro u v K L _ _ hKL hu hv
  apply energy_eq_zero_of_ae_level_or_zero u v 0
  filter_upwards [hu, hv] with ξ hξ hξ'
  by_cases hK : ξ ∈ K
  · exact Or.inr (hξ' (Set.disjoint_left.1 hKL hK))
  · exact Or.inl (hξ hK)

theorem energy_eq_zero_of_constant_near_support (u v : FormSpace) (c : ℝ)
    {O K : Set Conf} (hKO : K ⊆ O)
    (hu : ∀ᵐ ξ ∂mu, ξ ∈ O → i u ξ = c)
    (hv : ∀ᵐ ξ ∂mu, ξ ∉ K → i v ξ = 0) : E u v = 0 := by
  apply energy_eq_zero_of_ae_level_or_zero u v c
  filter_upwards [hu, hv] with ξ hξ hξ'
  by_cases hK : ξ ∈ K
  · exact Or.inl (hξ (hKO hK))
  · exact Or.inr (hξ' hK)

end

end Ginibre.Dyn.FormCalculus
