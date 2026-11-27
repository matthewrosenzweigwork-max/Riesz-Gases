import Ginibre.Dyn.GinConfKernel
import Ginibre.Dirichlet.DiffusionReversal

/-! Proper association and reversibility for the transported Ginibre configuration kernel. -/

noncomputable section

namespace Ginibre.Dyn.GinConfAssociation

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open Ginibre.Dirichlet Ginibre.Dirichlet.ClosedForm Ginibre.Dirichlet.FormTransport
open Ginibre.Dirichlet.DiffusionUniqueness (Path ev pt past competitor)
open Ginibre.Dyn.GinConfKernel
open Ginibre.ConfSpace (Conf)
open Ginibre.Dyn.ConfQuasiRegular (GinSupport supportMeasure restrictValue restrictValue_ae
  support_measurePreserving)
open Ginibre.Dyn.ConfQRAssembly (ginSupportForm)
open Ginibre.Dyn.GinForm (ginForm ginForm_isDirichlet)
open Ginibre.Dyn.UnmarkedCore (mu)

private abbrev witness := ginCompactWitness
private abbrev q := witness.c.embed
private abbrev R := witness.R
private abbrev G := ginCompactForm witness.c
private abbrev mZ : Measure CompactState := supportMeasure.map q

private def decodeState : CompactState → Conf :=
  inclusion ∘ NestTransport.inverse q NestTransport.ginSupportFallback

private theorem measurable_decodeState : Measurable decodeState :=
  inclusion.continuous.measurable.comp
    (NestTransport.measurable_inverse q witness.c.measurableEmbedding_embed _)

private theorem decodeState_embed (x : GinSupport) : decodeState (q x) = inclusion x := by
  change inclusion (NestTransport.inverse q NestTransport.ginSupportFallback (q x)) = inclusion x
  rw [NestTransport.inverse_apply q witness.c.measurableEmbedding_embed]

private theorem measurable_ev (t : ℝ≥0) : Measurable (ev (X := Conf) t) :=
  ContinuousMap.measurable_eval t

private theorem row_apply (t : ℝ≥0) (x : Conf) :
    pt P t x = (P x).map (ev t) :=
  Kernel.map_apply _ (measurable_ev t) x

private theorem row_transport {x : GinSupport} (hx : x ∈ supportGood) (t : ℝ≥0) :
    pt P t (inclusion x) = (R.transition t (q x)).map decodeState := by
  rw [row_apply, P_apply_compact hx, Measure.map_map (measurable_ev t) measurable_decodeConf,
    R.transition_apply, Measure.map_map measurable_decodeState (OrdinaryMarkov.measurable_eval t)]
  apply Measure.map_congr
  filter_upwards [ae_compact_carrier hx] with w hw
  exact congrArg GinConfKernel.inclusion (decode_eval hw.1 t)

private theorem ae_row_range {x : GinSupport} (hx : x ∈ supportGood) (t : ℝ≥0) :
    ∀ᵐ z ∂(R.transition t (q x)), z ∈ range q := by
  rw [R.transition_apply]
  apply (ae_map_iff (OrdinaryMarkov.measurable_eval t).aemeasurable
    (p := fun z => z ∈ range q) witness.c.measurableEmbedding_embed.measurableSet_range).mpr
  filter_upwards [ae_compact_carrier hx] with w hw
  obtain ⟨_, s, -, hs⟩ := mem_iUnion.mp (Y_subset (hw.2 t)).2
  exact ⟨s, hs⟩

private def compactTest (f : Conf → ℝ) : CompactState → ℝ :=
  Function.extend q (f ∘ inclusion) (fun _ => 0)

private theorem compactTest_embed (f : Conf → ℝ) (x : GinSupport) :
    compactTest f (q x) = f (inclusion x) :=
  witness.c.injective_embed.extend_apply _ _ _

private theorem measurable_compactTest {f : Conf → ℝ} (hf : Measurable f) :
    Measurable (compactTest f) :=
  witness.c.measurableEmbedding_embed.measurable_extend
    (hf.comp inclusion.continuous.measurable) measurable_const

private theorem compactTest_of_range {f : Conf → ℝ} {z : CompactState} (hz : z ∈ range q) :
    compactTest f z = f (decodeState z) := by
  obtain ⟨x, rfl⟩ := hz
  rw [decodeState_embed, compactTest_embed]

private theorem compactTest_nonneg {f : Conf → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∀ z, 0 ≤ compactTest f z := by
  intro z
  by_cases hz : z ∈ range q
  · rw [compactTest_of_range hz]
    exact hf _
  · rw [compactTest, Function.extend_apply' _ _ _ hz]

private theorem compactTest_bound {f : Conf → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∀ z, |compactTest f z| ≤ C := by
  intro z
  by_cases hz : z ∈ range q
  · rw [compactTest_of_range hz]
    exact hC _
  · rw [compactTest, Function.extend_apply' _ _ _ hz, abs_zero]
    exact (abs_nonneg _).trans (hC (inclusion NestTransport.ginSupportFallback))

private theorem compactTest_comp (f : Conf → ℝ) :
    compactTest f ∘ q = f ∘ (Subtype.val : GinSupport → Conf) :=
  funext (compactTest_embed f)

private theorem memLp_compactTest {f : Conf → ℝ} (hf : MemLp f 2 mu) :
    MemLp (compactTest f) 2 mZ := by
  apply witness.c.measurableEmbedding_embed.memLp_map_measure_iff.mpr
  rw [compactTest_comp]
  exact hf.comp_measurePreserving support_measurePreserving

private abbrev pullValue (v : Lp ℝ 2 mZ) : Lp ℝ 2 mu :=
  restrictValue.symm (pullLp supportMeasure witness.c.measurableEmbedding_embed v)

private theorem pullValue_compactTest {f : Conf → ℝ} (hf : MemLp f 2 mu)
    (h : MemLp (compactTest f) 2 mZ) : pullValue (h.toLp (compactTest f)) = hf.toLp f := by
  apply restrictValue.injective
  simp only [pullValue, restrictValue.apply_symm_apply]
  apply Lp.ext
  have hp : MeasurePreserving q supportMeasure mZ := ⟨q.continuous.measurable, rfl⟩
  calc
    _ =ᵐ[supportMeasure] (h.toLp (compactTest f)) ∘ q :=
      pullLp_ae witness.c.measurableEmbedding_embed _
    _ =ᵐ[supportMeasure] compactTest f ∘ q := hp.quasiMeasurePreserving.ae h.coeFn_toLp
    _ =ᵐ[supportMeasure] f ∘ Subtype.val := EventuallyEq.of_eq (compactTest_comp f)
    _ =ᵐ[supportMeasure] (hf.toLp f) ∘ Subtype.val :=
      (show (hf.toLp f) ∘ Subtype.val =ᵐ[supportMeasure] f ∘ Subtype.val from
        support_measurePreserving.quasiMeasurePreserving.ae hf.coeFn_toLp).symm
    _ =ᵐ[supportMeasure] restrictValue (hf.toLp f) := (restrictValue_ae _).symm

private def confVersion (g : CompactState → ℝ) : Conf → ℝ :=
  Function.extend (Subtype.val : GinSupport → Conf) (g ∘ q) (fun _ => 0)

private theorem isQRep_confVersion {v : Lp ℝ 2 mZ} {g : CompactState → ℝ}
    (hg : G.IsQRep v g) : ginForm.IsQRep (pullValue v) (confVersion g) := by
  apply ginSupport_isQRep_extend
  change ginSupportForm.IsQRep (restrictValue (restrictValue.symm _)) (g ∘ q)
  rw [restrictValue.apply_symm_apply]
  exact (ginCompact_isQRep_iff witness.c witness.hrep v hg.1).mp hg

private theorem confVersion_embed (g : CompactState → ℝ) (x : GinSupport) :
    confVersion g (inclusion x) = g (q x) :=
  Subtype.val_injective.extend_apply _ _ _

private theorem act_row_transport {f : Conf → ℝ} (hf : Measurable f)
    {x : GinSupport} (hx : x ∈ supportGood) (t : ℝ≥0) :
    act (pt P t) f (inclusion x) = act (R.transition t) (compactTest f) (q x) := by
  rw [act, row_transport hx, integral_map measurable_decodeState.aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_row_range hx t] with z hz
  exact (compactTest_of_range hz).symm

private theorem lintegral_row_transport {f : Conf → ℝ} (hf : Measurable f)
    {x : GinSupport} (hx : x ∈ supportGood) (t : ℝ≥0) :
    (∫⁻ y, ENNReal.ofReal (f y) ∂(pt P t (inclusion x))) =
      ∫⁻ z, ENNReal.ofReal (compactTest f z) ∂(R.transition t (q x)) := by
  rw [row_transport hx, lintegral_map hf.ennreal_ofReal measurable_decodeState]
  apply lintegral_congr_ae
  filter_upwards [ae_row_range hx t] with z hz
  exact congrArg ENNReal.ofReal (compactTest_of_range hz).symm

private theorem transport_rep {f : Conf → ℝ} (hf : MemLp f 2 mu)
    (hfZ : MemLp (compactTest f) 2 mZ) (t : ℝ≥0)
    {g : CompactState → ℝ} {b : Conf → ℝ} (hb : Measurable b)
    (hQ : G.IsQRep (G.semigroup t (hfZ.toLp (compactTest f))) g)
    (hEq : ∀ x ∈ supportGood, g (q x) = b (inclusion x)) :
    ginForm.IsQRep (ginForm.semigroup t (hf.toLp f)) b := by
  have hrep := isQRep_confVersion hQ
  change ginForm.IsQRep (restrictValue.symm
    (pullLp supportMeasure witness.c.measurableEmbedding_embed (G.semigroup t _))) _ at hrep
  rw [ginCompact_semigroup_ambient] at hrep
  change ginForm.IsQRep (ginForm.semigroup t (pullValue (hfZ.toLp (compactTest f)))) _ at hrep
  rw [pullValue_compactTest hf hfZ] at hrep
  apply IsQRep.congr_of_cap_eq_zero _ ginForm_isDirichlet confGood_borel_cap.2 hrep hb
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (show y ∈ confGood from by simpa only [compl_compl] using hy)
  rw [confVersion_embed]
  exact hEq x hx

/-- Bounded Borel tests of the actual Conf evaluation rows are QC versions of the
unmarked form's semigroup. -/
theorem P_representsQC (t : ℝ≥0) (ht : 0 < t) :
    ginForm.RepresentsQC (ginForm.semigroup t) (pt P t) := by
  intro f hf hfbd hfLp
  obtain ⟨C, hC⟩ := hfbd
  let hm := memLp_compactTest hfLp
  have hQ := witness.hunt.representsQC t ht (compactTest f) (measurable_compactTest hf)
    ⟨C, compactTest_bound hC⟩ hm
  apply transport_rep hfLp hm t (measurable_act _ hf) hQ
  intro x hx
  exact (act_row_transport hf hx t).symm

/-- For each nonnegative L² test the actual row integral is finite q.e. and its
real value represents the corresponding semigroup output. -/
theorem P_posRows (t : ℝ≥0) (ht : 0 < t) (f : Conf → ℝ)
    (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) (h : MemLp f 2 mu) :
    let I := fun x => ∫⁻ y, ENNReal.ofReal (f y) ∂(pt P t x)
    ginForm.cap {x | I x = ⊤} = 0 ∧
      ginForm.IsQRep (ginForm.semigroup t (h.toLp f)) (fun x => (I x).toReal) := by
  let hrep := witness.hrep
  obtain ⟨hc, _, _, _, _, _, _, _, _, _, hfin, hD, hreg, _⟩ := hrep
  let := hc
  let := hfin
  let hm := memLp_compactTest h
  obtain ⟨hcap, hQ⟩ := DiffusionReversal.posRows G hD hreg t ht (R.transition t)
    (witness.hunt.representsQC t ht) (compactTest f) (measurable_compactTest hf)
    (compactTest_nonneg hf₀) hm
  let I := fun x => ∫⁻ y, ENNReal.ofReal (f y) ∂(pt P t x)
  let IZ := fun z => ∫⁻ z', ENNReal.ofReal (compactTest f z') ∂(R.transition t z)
  change ginForm.cap {x | I x = ⊤} = 0 ∧
    ginForm.IsQRep (ginForm.semigroup t (h.toLp f)) (fun x => (I x).toReal)
  let A : Set Conf := inclusion '' (q ⁻¹' {z | IZ z = ⊤})
  have hA : ginForm.cap A = 0 := (ginCompact_cap_ambient witness.c witness.hrep _).symm.trans hcap
  have hcover : {x | I x = ⊤} ⊆ confGoodᶜ ∪ A := by
    intro x hx
    by_cases xgood : x ∈ confGood
    · obtain ⟨s, hs, rfl⟩ := xgood
      refine Or.inr ⟨s, ?_, rfl⟩
      exact (lintegral_row_transport hf hs t).symm.trans hx
    · exact Or.inl xgood
  have hcap_union := ginForm.cap_union_le ginForm_isDirichlet confGoodᶜ A
  rw [confGood_borel_cap.2, hA, add_zero] at hcap_union
  refine ⟨le_antisymm ((ginForm.cap_mono hcover).trans hcap_union) bot_le, ?_⟩
  apply transport_rep h hm t (hf.ennreal_ofReal.lintegral_kernel.ennreal_toReal) hQ
  intro x hx
  exact congrArg ENNReal.toReal (lintegral_row_transport hf hx t).symm

private theorem pair_transport (t : ℝ≥0) :
    (mZ ⊗ₘ R.transition t).map (Prod.map decodeState decodeState) = mu ⊗ₘ pt P t := by
  have : IsMarkovKernel (pt P t) := Kernel.IsMarkovKernel.map P (measurable_ev t)
  have hm : ∀ᵐ x ∂supportMeasure, x ∈ supportGood :=
    ae_iff.mpr (DiffusionUniqueness.measure_zero_of_polar ginSupportForm
      supportGood_borel_cap.2)
  let d := Prod.map decodeState decodeState
  have hd : Measurable d := measurable_decodeState.prodMap measurable_decodeState
  ext B hB
  have hzB := hd hB
  rw [Measure.map_apply hd hB, Measure.compProd_apply hzB, Measure.compProd_apply hB]
  change (∫⁻ z, R.transition t z (Prod.mk z ⁻¹' (d ⁻¹' B)) ∂(supportMeasure.map q)) = _
  rw [lintegral_map (Kernel.measurable_kernel_prodMk_left hzB) q.continuous.measurable]
  calc
    _ = ∫⁻ x, pt P t (GinConfKernel.inclusion x) (Prod.mk (GinConfKernel.inclusion x) ⁻¹' B)
        ∂supportMeasure := by
      apply lintegral_congr_ae
      filter_upwards [hm] with x hx
      rw [row_transport hx, Measure.map_apply measurable_decodeState (measurable_prodMk_left hB)]
      congr 1
      ext y
      simp only [mem_preimage]
      change (decodeState (q x), decodeState y) ∈ B ↔
        (GinConfKernel.inclusion x, decodeState y) ∈ B
      rw [decodeState_embed]
    _ = _ := by
      rw [← lintegral_map (Kernel.measurable_kernel_prodMk_left hB)
        GinConfKernel.inclusion.continuous.measurable]
      exact congrArg (fun ν : Measure Conf => ∫⁻ x, pt P t x (Prod.mk x ⁻¹' B) ∂ν)
        support_measurePreserving.map_eq

/-- Detailed balance for the actual Conf evaluation rows, at every lag. -/
theorem P_swap_symmetric (t : ℝ≥0) : (mu ⊗ₘ pt P t).map Prod.swap = mu ⊗ₘ pt P t := by
  let d := Prod.map decodeState decodeState
  have hd : Measurable d := measurable_decodeState.prodMap measurable_decodeState
  rw [← pair_transport t]
  change ((mZ ⊗ₘ R.transition t).map d).map Prod.swap = (mZ ⊗ₘ R.transition t).map d
  rw [Measure.map_map measurable_swap hd]
  have hc : Prod.swap ∘ d = d ∘ Prod.swap := rfl
  rw [hc, ← Measure.map_map hd measurable_swap, witness.hunt.symmetric]

/-- Normality gives the identity evaluation kernel at time zero. -/
theorem P_transition_zero : pt P 0 = Kernel.id := by
  ext x B hB
  have h : (P x).map (ev 0) = (P x).map (fun _ => x) := Measure.map_congr (P_normal x)
  rw [row_apply, h, Measure.map_const, measure_univ, one_smul, Kernel.id_apply]

/-- The unrestricted deterministic whole-future identity required by the
finite-segment reversal theorem. -/
theorem P_shiftLaw : DiffusionReversal.ShiftLaw P mu := by
  intro t B hB
  apply Eventually.of_forall
  intro x
  have hshift : DiffusionReversal.shift (X := Conf) t = DiffusionUniqueness.shift t := rfl
  rw [hshift]
  simpa only [univ_inter, Measure.restrict_univ, ev] using
    (P_markov x t (@MeasurableSet.univ _ (past t)) hB)

/-- The continuous Conf law supplies every hypothesis of generic segment reversal. -/
theorem P_reversal_inputs :
    (∀ᵐ x ∂mu, ∀ᵐ w ∂(P x), w 0 = x) ∧
      DiffusionReversal.ShiftLaw P mu ∧
      (∀ t : ℝ≥0, (mu ⊗ₘ pt P t).map Prod.swap = mu ⊗ₘ pt P t) :=
  ⟨Eventually.of_forall P_normal, P_shiftLaw, P_swap_symmetric⟩

/-- Equality of the forward and reversed continuous-segment laws under equilibrium,
as measures on the continuous paths on the entire closed interval. -/
theorem P_segment_reversal (T : ℝ≥0) :
    (mu.bind P).map (DiffusionReversal.revSeg T) = (mu.bind P).map (DiffusionReversal.seg T) :=
  DiffusionReversal.segment_reversal P P_reversal_inputs.1 P_reversal_inputs.2.1
    P_reversal_inputs.2.2 T

/-- The constructed diffusion is a competitor for Conf-level diffusion uniqueness. -/
theorem P_competitor : competitor ginForm P :=
  ⟨inferInstance, confGood, P_good, P_representsQC,
    fun x _ t _ hA _ hB => P_markov x t hA hB⟩

end Ginibre.Dyn.GinConfAssociation
