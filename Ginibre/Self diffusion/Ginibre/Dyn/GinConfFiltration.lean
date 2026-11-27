import Ginibre.Dyn.GinConfKernel
import Ginibre.Dirichlet.FiltrationTransportGeneric

/-! Completed natural filtrations of the transported Ginibre path kernels. -/

noncomputable section
namespace Ginibre.Dyn.GinConfFiltration

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal NNReal
open Ginibre.Dirichlet
open FiltrationTransportGeneric
open FormTransport (ginCompactWitness)
open CadlagExtension (Paths)
open DiffusionUniqueness (Path ev shift past pt)
open Ginibre.ConfSpace (Conf)
open Ginibre.Dyn.ConfQuasiRegular (GinSupport support_closed)
open Ginibre.Dyn.GinConfKernel (CompactState P P_S confGood supportGood)

private abbrev R := ginCompactWitness.R
private abbrev q := ginCompactWitness.c.embed

open private Ginibre.Dyn.GinConfKernel.localization
  Ginibre.Dyn.GinConfKernel.inclusion_paths_closedEmbedding from Ginibre.Dyn.GinConfKernel

private theorem compactFullEvent :
    ∃ A : Set (Paths CompactState), MeasurableSet A ∧
      (∀ z ∈ GinConfKernel.Y, ∀ᵐ w ∂(R.law z), w ∈ A) ∧
      ∀ w ∈ A, w ∈ GinConfKernel.carrier ∧ ∀ t, OrdinaryMarkov.eval t w ∈ GinConfKernel.Y := by
  let A := (Ginibre.Dyn.GinConfKernel.localization).choose_spec.choose
  obtain ⟨_, _, _, hA, _, hfull, hstay⟩ := (Ginibre.Dyn.GinConfKernel.localization).choose_spec.choose_spec
  change MeasurableSet A at hA
  let B := A ∩ GinConfKernel.carrier
  refine ⟨B, hA.inter GinConfKernel.measurableSet_carrier, ?_, fun w hw => ⟨hw.2, (hstay w hw.1).1⟩⟩
  intro z hz
  exact (hfull z hz).and ((GinConfKernel.ae_compact_carrier hz).mono fun _ h => h.1)

private theorem ae_compact_mixture (v : Measure CompactState)
    (hv : ∀ᵐ z ∂v, z ∈ GinConfKernel.Y) :
    ∀ᵐ w ∂(v.bind R.law), w ∈ GinConfKernel.carrier ∧
      ∀ t, OrdinaryMarkov.eval t w ∈ GinConfKernel.Y := by
  obtain ⟨A, hA, hfull, hstay⟩ := compactFullEvent
  have hz : (v.bind R.law) Aᶜ = 0 := by
    rw [Measure.bind_apply hA.compl R.law.aemeasurable]
    apply lintegral_eq_zero_of_ae_eq_zero
    refine hv.mono fun z h => measure_eq_zero_iff_ae_notMem.mpr ?_
    simpa only [mem_compl_iff, not_not] using hfull z h
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with w hw
  exact hstay w (by simpa only [mem_compl_iff, not_not] using hw)

section ContinuousPaths
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem measurable_ev (t : ℝ≥0) : Measurable (ev (X := X) t) :=
  ContinuousMap.measurable_eval t

private theorem measurable_joint_eval : Measurable (Function.uncurry (ev (X := X))) := by
  have hc : Continuous (fun p : ℝ≥0 × Path X => p.2 p.1) :=
    continuous_snd.eval continuous_fst
  exact hc.measurable

private theorem measurable_joint_shift [SecondCountableTopology X] [RegularSpace X] :
    Measurable (Function.uncurry (shift (X := X))) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  exact measurable_joint_eval.comp ((measurable_fst.add_const s).prodMk measurable_snd)

private theorem measurable_const_path [SecondCountableTopology X] [RegularSpace X] :
    Measurable (ContinuousMap.const ℝ≥0 : X → Path X) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => measurable_id

/-- The canonical filtration for one initial distribution, completed using the full path law. -/
abbrev fixed (M : Measure (Path X)) := fixedHistory M ev (measurable_ev (X := X))

/-- The common filtration for all probabilities on the state space. -/
abbrev universal (L : Kernel X (Path X)) :=
  universalHistory (fun v : ProbabilityMeasure X => (v : Measure X).bind L) ev
    (measurable_ev (X := X))

/-- The P8 canonical Hunt filtration contract with the CA-P8-1 raw Borel future binder. -/
def CanonicalHunt (L : Kernel X (Path X)) : Prop :=
  (∀ v : ProbabilityMeasure X,
    let M := (v : Measure X).bind L
    ∃ F : Filtration ℝ≥0 (ambient M),
      (∀ t, F t = completeAt M (past t)) ∧ F.IsRightContinuous ∧ Whole M L ev shift F) ∧
  (∃ F : Filtration ℝ≥0 (⨅ v : ProbabilityMeasure X, ambient ((v : Measure X).bind L)),
    (∀ t, F t = ⨅ v : ProbabilityMeasure X, completeAt ((v : Measure X).bind L) (past t)) ∧
      F.IsRightContinuous ∧ ∀ v : ProbabilityMeasure X,
        Whole ((v : Measure X).bind L) L ev shift F)

/-- The restarted path-kernel integrand is measurable in the chosen mixture's completion. -/
theorem stopped_integrand_measurable {M : Measure (Path X)} {L : Kernel X (Path X)}
    {a : MeasurableSpace (Path X)} {F : Filtration ℝ≥0 a} (ha : a ≤ ambient M)
    {τ : Path X → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    {B : Set (Path X)} (hB : MeasurableSet[ContinuousMap.measurableSpace] B) :
    Measurable[ambient M] (fun w => L (ev ((τ w).untopD 0) w) B) := by
  let _ : MeasurableSpace (Path X) := ContinuousMap.measurableSpace
  exact stopped_row_measurable ha hτ measurable_joint_eval L hB

omit [MeasurableSpace X] [BorelSpace X] in
/-- Quasi-left-continuity on continuous paths holds pathwise at each finite limiting stop. -/
theorem qlc_pathwise (w : Path X) (σ : ℕ → Path X → WithTop ℝ≥0)
    (τ : Path X → WithTop ℝ≥0) (hσ : Monotone σ) (hτ : τ = ⨆ n, σ n)
    (hfin : τ w < ⊤) :
    Tendsto (fun n => ev ((σ n w).untopD 0) w) atTop (𝓝 (ev ((τ w).untopD 0) w)) := by
  have hm : Monotone (fun n => σ n w) := fun _ _ h => hσ h w
  have ht : Tendsto (fun n => σ n w) atTop (𝓝 (τ w)) := by
    rw [hτ, iSup_apply]
    exact tendsto_atTop_iSup hm
  exact w.continuous.continuousAt.tendsto.comp ((WithTop.tendsto_untopD 0 hfin.ne).comp ht)

end ContinuousPaths

private abbrev fixedCompact (M : Measure (Paths CompactState)) :=
  fixedHistory M OrdinaryMarkov.eval OrdinaryMarkov.measurable_eval

private theorem measurable_compact_eval :
    Measurable (Function.uncurry (OrdinaryMarkov.eval (Z := CompactState))) := by
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Paths CompactState)) :=
    ⟨OrdinaryMarkov.past, AugmentedFiltration.past_mono, OrdinaryMarkov.past_le⟩
  exact AugmentedFiltration.measurable_uncurry_of_progressive
    (AugmentedFiltration.progressive_eval (F := F) (fun _ => le_rfl))

private theorem compactWhole_iff (M : Measure (Paths CompactState))
    (F : Filtration ℝ≥0 (AugmentedFiltration.fixedAmbient M)) :
    StrongMarkov.WholeAt M R.law ShiftMarkov.shift F ↔
      Whole M R.law OrdinaryMarkov.eval ShiftMarkov.shift F := by
  simp only [StrongMarkov.WholeAt, Whole, AugmentedFiltration.atStop,
    AugmentedFiltration.valueAtStop, add_zero]
  rfl

private theorem compact_laws (v : Measure CompactState) [IsFiniteMeasure v] :
    (fixedCompact (v.bind R.law)).IsRightContinuous ∧
      Whole (v.bind R.law) R.law OrdinaryMarkov.eval ShiftMarkov.shift
        (fixedCompact (v.bind R.law)) := by
  by_cases hv : v = 0
  · subst v
    rw [Measure.bind_zero_left]
    constructor
    · refine ⟨fun t A _ => ?_⟩
      refine ⟨∅, @MeasurableSet.empty _ (history OrdinaryMarkov.eval t), ?_⟩
      rw [ae_zero]
      exact Filter.eventually_bot
    · intro τ _ A _ B _
      have h0 : completedLaw (0 : Measure (Paths CompactState)) = 0 := by
        let _ := ambient (0 : Measure (Paths CompactState))
        ext
        rfl
      rw [h0]
      simp
  let a := v univ
  have ha : a ≠ 0 := fun h => hv (Measure.measure_univ_eq_zero.mp h)
  have hat : a ≠ ⊤ := measure_ne_top v univ
  let p : ProbabilityMeasure CompactState := ⟨a⁻¹ • v, ⟨by
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel ha hat]⟩⟩
  have hvp : v = a • (p : Measure CompactState) := by
    change v = a • (a⁻¹ • v)
    rw [smul_smul, ENNReal.mul_inv_cancel ha hat, one_smul]
  let M := (p : Measure CompactState).bind R.law
  have hM : v.bind R.law = a • M := by
    rw [show a • M = (a • (p : Measure CompactState)).bind R.law from
        (Measure.bind_smul a _ R.law.aemeasurable).symm, ← hvp]
  have hright : (fixedCompact M).IsRightContinuous := (ginCompactWitness.hunt.mix p).2.1
  have hwhole : Whole M R.law OrdinaryMarkov.eval ShiftMarkov.shift (fixedCompact M) := by
    exact (compactWhole_iff M (fixedCompact M)).mp (ginCompactWitness.hunt.mix p).2.2.2.2
  rw [hM]
  refine ⟨?_, whole_fixedHistory_smul M a R.law OrdinaryMarkov.eval
    OrdinaryMarkov.measurable_eval ShiftMarkov.shift measurable_compact_eval (fun _ => hwhole)⟩
  apply rightContinuous_of_preimage id ?_ hright
  intro t A
  exact ⟨completeAt_le_of_ac (Measure.AbsolutelyContinuous.rfl.smul_left a) _ _,
    completeAt_le_of_ac (Measure.absolutelyContinuous_smul (μ := M) ha) _ _⟩


section Transport

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MetrizableSpace X]

/-- The coordinate correspondence on a good-start mixture, in both completed pasts
and in both completed ambient measures. -/
structure CompletedTransport (M : Measure (Paths CompactState)) (N : Measure (Path X))
    (d : Paths CompactState → Path X) (e : Path X → Paths CompactState) : Prop where
  decode_measure : @MeasurePreserving _ _ (ambient M) (ambient N) d
    (completedLaw M) (completedLaw N)
  forward_measure : @MeasurePreserving _ _ (ambient N) (ambient M) e
    (completedLaw N) (completedLaw M)
  decode_past : ∀ t, @Measurable _ _ (fixedCompact M t) (fixed N t) d
  forward_past : ∀ t, @Measurable _ _ (fixed N t) (fixedCompact M t) e
  preimage_iff : ∀ t (A : Set (Path X)),
    MeasurableSet[fixedCompact M t] (d ⁻¹' A) ↔ MeasurableSet[fixed N t] A

private structure TransportData (L : Kernel X (Path X)) (U : Set X) where
  measurable_good : MeasurableSet U
  encodeState : X → CompactState
  decodeState : CompactState → X
  encodePath : Path X → Paths CompactState
  decodePath : Paths CompactState → Path X
  encodeState_measurable : Measurable encodeState
  decodeState_measurable : Measurable decodeState
  encodePath_measurable : Measurable encodePath
  decodePath_measurable : Measurable decodePath
  good_start : ∀ x ∈ U, encodeState x ∈ GinConfKernel.Y
  row : ∀ x ∈ U, L x = (R.law (encodeState x)).map decodePath
  decode_coord : ∀ w ∈ GinConfKernel.carrier, ∀ t,
    ev t (decodePath w) = decodeState (OrdinaryMarkov.eval t w)
  encode_coord : ∀ w ∈ GinConfKernel.carrier, ∀ t,
    encodeState (ev t (decodePath w)) = OrdinaryMarkov.eval t w
  inverse : ∀ w ∈ GinConfKernel.carrier, encodePath (decodePath w) = w
  decode_shift : ∀ w ∈ GinConfKernel.carrier, ∀ t,
    decodePath (ShiftMarkov.shift t w) = shift t (decodePath w)
  stays : ∀ w ∈ GinConfKernel.carrier, ∀ t, OrdinaryMarkov.eval t w ∈ GinConfKernel.Y →
    ev t (decodePath w) ∈ U

private theorem transport_good {L : Kernel X (Path X)} {U : Set X}
    (T : TransportData L U) (v : Measure X) [IsFiniteMeasure v] :
    let M := ((v.restrict U).map T.encodeState).bind R.law
    let N := (v.restrict U).bind L
    CompletedTransport M N T.decodePath T.encodePath ∧ (fixed N).IsRightContinuous ∧
      Whole N L ev shift (fixed N) := by
  dsimp only
  let ν := (v.restrict U).map T.encodeState
  let M := ν.bind R.law
  let N := (v.restrict U).bind L
  let d := T.decodePath
  let e := T.encodePath
  have hgood : ∀ᵐ x ∂(v.restrict U), T.encodeState x ∈ GinConfKernel.Y :=
    (ae_restrict_mem T.measurable_good).mono T.good_start
  have hν : ∀ᵐ z ∂ν, z ∈ GinConfKernel.Y :=
    (ae_map_iff T.encodeState_measurable.aemeasurable GinConfKernel.measurableSet_Y).mpr hgood
  have hw := ae_compact_mixture ν hν
  have hm : MeasurePreserving d M N := by
    refine ⟨T.decodePath_measurable, ?_⟩
    ext B hB
    rw [Measure.map_apply T.decodePath_measurable hB,
      Measure.bind_apply (T.decodePath_measurable hB) R.law.aemeasurable,
      Measure.bind_apply hB L.aemeasurable,
      lintegral_map (R.law.measurable_coe (T.decodePath_measurable hB)) T.encodeState_measurable]
    exact lintegral_congr_ae ((ae_restrict_mem T.measurable_good).mono fun x hx =>
      (Measure.map_apply T.decodePath_measurable hB).symm.trans
        (congrArg (fun μ : Measure (Path X) => μ B) (T.row x hx).symm))
  have hed : e ∘ d =ᵐ[M] id := hw.mono fun w h => T.inverse w h.1
  have he : MeasurePreserving e N M := by
    refine ⟨T.encodePath_measurable, ?_⟩
    rw [← hm.map_eq, Measure.map_map T.encodePath_measurable T.decodePath_measurable,
      Measure.map_congr hed, Measure.map_id]
  have hde : d ∘ e =ᵐ[N] id := by
    rw [← hm.map_eq]
    apply (ae_map_iff hm.measurable.aemeasurable
      (measurableSet_eq_fun (T.decodePath_measurable.comp T.encodePath_measurable) measurable_id)).mpr
    exact hed.mono fun w h => congrArg d h
  have hdc (s : ℝ≥0) :
      ev s ∘ d =ᵐ[M] T.decodeState ∘ OrdinaryMarkov.eval s :=
    hw.mono fun w h => T.decode_coord w h.1 s
  have hec (s : ℝ≥0) :
      OrdinaryMarkov.eval s ∘ e =ᵐ[N] T.encodeState ∘ ev s := by
    rw [← hm.map_eq]
    apply (ae_map_iff hm.measurable.aemeasurable
      (measurableSet_eq_fun ((OrdinaryMarkov.measurable_eval s).comp T.encodePath_measurable)
        (T.encodeState_measurable.comp (measurable_ev s)))).mpr
    filter_upwards [hw, hed] with w hw hi
    change OrdinaryMarkov.eval s (e (d w)) = _
    change e (d w) = w at hi
    rw [hi]
    exact (T.encode_coord w hw.1 s).symm
  have hdp (t : ℝ≥0) : @Measurable _ _ (fixedCompact M t) (fixed N t) d :=
    completed_history_pullback hm OrdinaryMarkov.eval ev T.decodeState_measurable hdc t
  have hep (t : ℝ≥0) : @Measurable _ _ (fixed N t) (fixedCompact M t) e :=
    completed_history_pullback he ev OrdinaryMarkov.eval T.encodeState_measurable hec t
  have hiff (t : ℝ≥0) (A : Set (Path X)) :
      MeasurableSet[fixedCompact M t] (d ⁻¹' A) ↔ MeasurableSet[fixed N t] A :=
    completed_preimage_iff (hdp t) (hep t) hde A
  refine ⟨⟨preserving_completion hm, preserving_completion he, hdp, hep, hiff⟩, ?_, ?_⟩
  · exact rightContinuous_of_preimage d hiff (compact_laws ν).1
  · apply whole_fixedHistory_map hm R.law L OrdinaryMarkov.eval OrdinaryMarkov.measurable_eval
      ev measurable_joint_eval ShiftMarkov.shift shift measurable_joint_shift
      T.decodeState_measurable hdc
    · exact hw.mono fun w h => T.decode_shift w h.1
    · filter_upwards [hw] with w hw t
      change (R.law (OrdinaryMarkov.eval t w)).map d = L (ev t (d w))
      rw [T.row _ (T.stays w hw.1 t (hw.2 t)), T.encode_coord w hw.1 t]
    · exact (compact_laws ν).2

end Transport

private abbrev invCompact := NestTransport.inverse q NestTransport.ginSupportFallback

private theorem measurable_invCompact : Measurable invCompact :=
  NestTransport.measurable_inverse q ginCompactWitness.c.measurableEmbedding_embed _

private theorem inclusion_embedding : MeasurableEmbedding GinConfKernel.inclusion :=
  support_closed.isClosedEmbedding_subtypeVal.measurableEmbedding

private abbrev invSupport := NestTransport.inverse GinConfKernel.inclusion NestTransport.ginSupportFallback

private theorem measurable_invSupport : Measurable invSupport :=
  NestTransport.measurable_inverse GinConfKernel.inclusion inclusion_embedding _

private theorem invSupport_inclusion (x : GinSupport) :
    invSupport (GinConfKernel.inclusion x) = x :=
  NestTransport.inverse_apply GinConfKernel.inclusion inclusion_embedding _ x

/-- Encode full configuration paths on the image of the support paths.
A Borel fallback outside that image makes the encoder total. -/
def forwardConf : Path Conf → Paths CompactState :=
  Function.extend (GinConfKernel.inclusion.comp : Path GinSupport → Path Conf)
    GinConfKernel.forward (fun _ =>
      GinConfKernel.forward (ContinuousMap.const _ NestTransport.ginSupportFallback))

private theorem measurable_forwardConf : Measurable forwardConf :=
  (Ginibre.Dyn.GinConfKernel.inclusion_paths_closedEmbedding).measurableEmbedding.measurable_extend
    GinConfKernel.measurable_forward measurable_const

private theorem forwardConf_inclusion (w : Path GinSupport) :
    forwardConf (GinConfKernel.inclusion.comp w) = GinConfKernel.forward w :=
  congrFun (Function.extend_comp
    (Ginibre.Dyn.GinConfKernel.inclusion_paths_closedEmbedding).injective _ _) w

private def supportData : TransportData P_S supportGood where
  measurable_good := GinConfKernel.supportGood_borel_cap.1
  encodeState := q
  decodeState := invCompact
  encodePath := GinConfKernel.forward
  decodePath := GinConfKernel.decode
  encodeState_measurable := q.continuous.measurable
  decodeState_measurable := measurable_invCompact
  encodePath_measurable := GinConfKernel.measurable_forward
  decodePath_measurable := GinConfKernel.measurable_decode
  good_start := fun _ hx => hx
  row := fun _ => GinConfKernel.P_S_apply_good
  decode_coord := fun _ => GinConfKernel.decode_eval
  encode_coord := fun _ => GinConfKernel.embed_decode_eval
  inverse := fun _ => GinConfKernel.forward_decode
  decode_shift := fun _ => GinConfKernel.decode_shift
  stays := fun w hw t hy => show q (GinConfKernel.decode w t) ∈ GinConfKernel.Y from
    (GinConfKernel.embed_decode_eval hw t).symm ▸ hy

private def confData : TransportData P confGood where
  measurable_good := GinConfKernel.confGood_borel_cap.1
  encodeState := q ∘ invSupport
  decodeState := GinConfKernel.inclusion ∘ invCompact
  encodePath := forwardConf
  decodePath := GinConfKernel.decodeConf
  encodeState_measurable := q.continuous.measurable.comp measurable_invSupport
  decodeState_measurable := GinConfKernel.inclusion.continuous.measurable.comp measurable_invCompact
  encodePath_measurable := measurable_forwardConf
  decodePath_measurable := GinConfKernel.measurable_decodeConf
  good_start := by
    rintro _ ⟨s, hs, rfl⟩
    change q (invSupport (GinConfKernel.inclusion s)) ∈ GinConfKernel.Y
    rwa [invSupport_inclusion]
  row := by
    rintro _ ⟨s, hs, rfl⟩
    change P (GinConfKernel.inclusion s) = (R.law (q (invSupport (GinConfKernel.inclusion s)))).map _
    rw [invSupport_inclusion]
    exact GinConfKernel.P_apply_compact hs
  decode_coord := fun _ hw t => congrArg GinConfKernel.inclusion (GinConfKernel.decode_eval hw t)
  encode_coord := fun _ hw t =>
    (congrArg q (invSupport_inclusion _)).trans (GinConfKernel.embed_decode_eval hw t)
  inverse := fun w hw =>
    (forwardConf_inclusion (GinConfKernel.decode w)).trans (GinConfKernel.forward_decode hw)
  decode_shift := fun _ => GinConfKernel.decodeConf_shift
  stays := fun w hw t hy => mem_image_of_mem GinConfKernel.inclusion
    (supportData.stays w hw t hy)

/-- Compact path mixture for the good-start restriction of a support initial measure. -/
abbrev supportCompactMix (v : Measure GinSupport) : Measure (Paths CompactState) :=
  ((v.restrict supportGood).map q).bind R.law

/-- Compact path mixture for the good-start restriction of a full initial measure. -/
abbrev confCompactMix (v : Measure Conf) : Measure (Paths CompactState) :=
  ((v.restrict confGood).map (q ∘ invSupport)).bind R.law

/-- The support good-start mixture has the completed coordinate correspondence. -/
theorem support_completedTransport (v : Measure GinSupport) [IsFiniteMeasure v] :
    CompletedTransport (supportCompactMix v) ((v.restrict supportGood).bind P_S)
      GinConfKernel.decode GinConfKernel.forward :=
  (transport_good supportData v).1

/-- The full good-start mixture has the completed coordinate correspondence. -/
theorem conf_completedTransport (v : Measure Conf) [IsFiniteMeasure v] :
    CompletedTransport (confCompactMix v) ((v.restrict confGood).bind P)
      GinConfKernel.decodeConf forwardConf :=
  (transport_good confData v).1

section Pasting

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MetrizableSpace X]

private theorem full_laws {L : Kernel X (Path X)} {U : Set X} (T : TransportData L U)
    (v : ProbabilityMeasure X)
    (hn : ∀ x, ∀ᵐ w ∂(L x), ev 0 w = x)
    (ht : ∀ x ∉ U, L x = Measure.dirac (ContinuousMap.const ℝ≥0 x)) :
    let M := (v : Measure X).bind L
    (fixed M).IsRightContinuous ∧ Whole M L ev shift (fixed M) := by
  have hg := (transport_good T (v : Measure X)).2
  refine ⟨rightContinuous_paste_traps (v : Measure X) L T.measurable_good
    measurable_const_path ht ev measurable_ev (fun z _ => hn z) (fun _ _ => rfl) hg.1, ?_⟩
  exact whole_paste_traps (v : Measure X) L T.measurable_good measurable_const_path ht
    measurable_joint_eval measurable_joint_shift (fun _ _ _ => rfl) (fun _ _ _ => rfl) hg.2

omit [SecondCountableTopology X] [MetrizableSpace X] in
private theorem assemble_canonical {L : Kernel X (Path X)}
    (h : ∀ v : ProbabilityMeasure X,
      let M := (v : Measure X).bind L
      (fixed M).IsRightContinuous ∧ Whole M L ev shift (fixed M)) :
    CanonicalHunt L := by
  obtain ⟨hr, hw⟩ := universalHistory_laws (fun v : ProbabilityMeasure X => (v : Measure X).bind L)
    L ev measurable_ev shift (fun v => (h v).1) (fun v => (h v).2)
  exact ⟨fun v => ⟨fixed ((v : Measure X).bind L), fun _ => rfl, h v⟩,
    ⟨universal L, fun _ => rfl, hr, hw⟩⟩

end Pasting

/-- The fixed canonical completed history for every support initial law. -/
theorem support_fixed_laws (v : ProbabilityMeasure GinSupport) :
    let M := (v : Measure GinSupport).bind P_S
    (fixed M).IsRightContinuous ∧ Whole M P_S ev shift (fixed M) :=
  full_laws supportData v GinConfKernel.P_S_normal (fun _ => GinConfKernel.P_S_apply_trap)

/-- The fixed canonical completed history for every full initial law. -/
theorem conf_fixed_laws (v : ProbabilityMeasure Conf) :
    let M := (v : Measure Conf).bind P
    (fixed M).IsRightContinuous ∧ Whole M P ev shift (fixed M) :=
  full_laws confData v GinConfKernel.P_normal (fun _ => GinConfKernel.P_apply_trap)

/-- The support path kernel meets the amended canonical Hunt filtration contract. -/
theorem canonicalHunt_P_S : CanonicalHunt P_S :=
  assemble_canonical support_fixed_laws

/-- The full configuration path kernel meets the amended canonical Hunt filtration contract. -/
theorem canonicalHunt_P : CanonicalHunt P :=
  assemble_canonical conf_fixed_laws


section Strong

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The stopped transition identity with the actual time-`s` evaluation row. -/
def Strong (M : Measure (Path X)) (L : Kernel X (Path X))
    {a : MeasurableSpace (Path X)} (F : Filtration ℝ≥0 a) : Prop :=
  ∀ (τ : Path X → WithTop ℝ≥0), IsStoppingTime F τ →
    ∀ A, AugmentedFiltration.StoppedEvent a F τ A →
    ∀ (s : ℝ≥0) (B : Set X), MeasurableSet B →
      (completedLaw M) ((A ∩ {w | τ w < ⊤}) ∩ {w | ev ((τ w).untopD 0 + s) w ∈ B}) =
        ∫⁻ w in A ∩ {w | τ w < ⊤}, pt L s (ev ((τ w).untopD 0) w) B ∂(completedLaw M)

/-- Taking Borel coordinate events in the future-path identity gives strong Markov. -/
theorem strong_of_whole {M : Measure (Path X)} {L : Kernel X (Path X)}
    {a : MeasurableSpace (Path X)} {F : Filtration ℝ≥0 a}
    (h : Whole M L ev shift F) : Strong M L F := by
  intro τ hτ A hA s B hB
  let _ : MeasurableSpace (Path X) := ContinuousMap.measurableSpace
  have hs := h τ hτ A hA (ev s ⁻¹' B) (measurable_ev s hB)
  have hshift : {w | shift ((τ w).untopD 0) w ∈ ev s ⁻¹' B} =
      {w | ev ((τ w).untopD 0 + s) w ∈ B} := rfl
  rw [hshift] at hs
  simpa only [pt, Kernel.map_apply' L (measurable_ev s) _ hB] using hs

private theorem strong_fixed_universal {L : Kernel X (Path X)} (v : ProbabilityMeasure X)
    (h : let M := (v : Measure X).bind L
      Whole M L ev shift (fixed M)) :
    let M := (v : Measure X).bind L
    Strong M L (fixed M) ∧ Strong M L (universal L) :=
  ⟨strong_of_whole h, strong_of_whole
    (h.monoFiltration (iInf_le _ v) (fun _ => iInf_le _ v))⟩

end Strong

/-- Strong Markov for the support kernel in both completed filtrations. -/
theorem support_strong (v : ProbabilityMeasure GinSupport) :
    let M := (v : Measure GinSupport).bind P_S
    Strong M P_S (fixed M) ∧ Strong M P_S (universal P_S) :=
  strong_fixed_universal v (support_fixed_laws v).2

/-- Strong Markov for the full kernel in both completed filtrations. -/
theorem conf_strong (v : ProbabilityMeasure Conf) :
    let M := (v : Measure Conf).bind P
    Strong M P (fixed M) ∧ Strong M P (universal P) :=
  strong_fixed_universal v (conf_fixed_laws v).2


section QLC

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The quasi-left-continuity formula under the completion of the chosen path law. -/
def QLC (M : Measure (Path X)) {a : MeasurableSpace (Path X)}
    (F : Filtration ℝ≥0 a) : Prop :=
  ∀ (σ : ℕ → Path X → WithTop ℝ≥0) (τ : Path X → WithTop ℝ≥0),
    (∀ n, IsStoppingTime F (σ n)) → IsStoppingTime F τ →
    Monotone σ → τ = ⨆ n, σ n →
    ∀ᵐ w ∂(completedLaw M), τ w < ⊤ →
      Tendsto (fun n => ev ((σ n w).untopD 0) w) atTop (𝓝 (ev ((τ w).untopD 0) w))

omit [MeasurableSpace X] [BorelSpace X] in
/-- On the transported continuous paths QLC holds in either filtration,
including on the constant paths from trap starts. -/
theorem qlc_of_continuous (M : Measure (Path X)) {a : MeasurableSpace (Path X)}
    (F : Filtration ℝ≥0 a) : QLC M F :=
  fun σ τ _ _ hσ hτ => .of_forall fun w hw => qlc_pathwise w σ τ hσ hτ hw

end QLC

end Ginibre.Dyn.GinConfFiltration
