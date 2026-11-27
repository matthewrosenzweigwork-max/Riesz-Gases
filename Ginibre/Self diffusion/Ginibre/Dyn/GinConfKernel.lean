import Ginibre.Dirichlet.FormTransportAux
import Ginibre.Dirichlet.LocalHuntContinuity
import Ginibre.Dirichlet.HuntNestLocalization
import Ginibre.Dirichlet.NestTransport
import Ginibre.Dirichlet.DiffusionUniqueness

/-! Transport of the fixed compact Ginibre realization to continuous paths on
the support and the full configuration space. -/

noncomputable section

namespace Ginibre.Dyn.GinConfKernel

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal
open Ginibre.Dirichlet Ginibre.Dirichlet.ClosedForm
open Ginibre.Dirichlet.FormTransport
open Ginibre.Dirichlet.DiffusionUniqueness (Path ev pt past good CanRefineGood)
open CadlagExtension (Paths)
open Ginibre.ConfSpace (Conf)
open Ginibre.Dyn.ConfQuasiRegular (GinSupport supportMeasure support_closed)
open Ginibre.Dyn.ConfQRAssembly (ginSupportForm)
open Ginibre.Dyn.GinForm (ginForm)

private abbrev witness := ginCompactWitness
private abbrev compactForm := ginCompactForm witness.c
private abbrev R := witness.R
private abbrev q := witness.c.embed

abbrev CompactState := witness.c.Space

private theorem representation_facts :
    IsFiniteMeasure (supportMeasure.map q) ∧ compactForm.IsDirichlet ∧ compactForm.RegularOnCompact ∧
      (∀ k, IsCompact (witness.K k)) ∧ compactForm.IsCapNest (fun k => q '' witness.K k) := by
  have h := witness.hrep
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hfin, hD, hreg, _, _, _, hK, _, _, _, hN, _⟩ := h
  exact ⟨hfin, hD, hreg, hK, hN⟩

private theorem pieces_compact : ∀ k, IsCompact (witness.K k) := representation_facts.2.2.2.1

private theorem pieces_closed (k : ℕ) : IsClosed (q '' witness.K k) :=
  ((pieces_compact k).image q.continuous).isClosed

private theorem compact_localization {C : Set CompactState}
    (hC : MeasurableSet C) (hcap : compactForm.cap Cᶜ = 0) :
    HuntNestLocalization.NestLocalization R (fun k => q '' witness.K k) C := by
  obtain ⟨hfin, hD, hreg, _, hK⟩ := representation_facts
  let := hfin
  exact HuntNestLocalization.exists_nest_localization R hD hreg hK hC hcap

/-- The continuous-path starts for the fixed compact law. -/
def continuousStarts : Set CompactState := {z | 0 < R.law z LocalHuntContinuity.badPaths}ᶜ

theorem measurableSet_continuousStarts : MeasurableSet continuousStarts :=
  (LocalHuntContinuity.measurableSet_badStarts R).compl

theorem cap_compl_continuousStarts : compactForm.cap continuousStartsᶜ = 0 := by
  rw [continuousStarts, compl_compl]
  exact LocalHuntContinuity.ginCompact_cap_badPaths_pos witness.hrep R witness.hunt

private theorem localization :
    HuntNestLocalization.NestLocalization R (fun k => q '' witness.K k) continuousStarts :=
  compact_localization measurableSet_continuousStarts cap_compl_continuousStarts

/-- The start set of the simultaneous localization inside the continuous-path starts. -/
def Y : Set CompactState := localization.choose

theorem measurableSet_Y : MeasurableSet Y := localization.choose_spec.choose_spec.1

theorem cap_compl_Y : compactForm.cap Yᶜ = 0 := localization.choose_spec.choose_spec.2.2.1

theorem Y_subset : Y ⊆ (continuousStarts ∩ R.Y) ∩ (⋃ k, q '' witness.K k) :=
  localization.choose_spec.choose_spec.2.1

theorem Y_nonempty : Y.Nonempty := by
  let μ := supportMeasure.map q
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff q.continuous.measurable.aemeasurable).mpr inferInstance
  have hnull : μ Yᶜ = 0 :=
    le_antisymm ((compactForm.measure_le_cap Yᶜ).trans cap_compl_Y.le) bot_le
  by_contra he
  rw [Set.not_nonempty_iff_eq_empty.mp he, compl_empty, measure_univ] at hnull
  exact one_ne_zero hnull

/-- The shift-stable Borel carrier of continuous paths localized on the P6 pieces. -/
def carrier : Set (Paths CompactState) :=
  NestTransport.localizedPaths (fun k => q '' witness.K k) ∩ LocalHuntContinuity.badPathsᶜ

theorem measurableSet_carrier : MeasurableSet carrier :=
  (NestTransport.measurableSet_localizedPaths pieces_closed).inter
    LocalHuntContinuity.measurableSet_badPaths.compl

theorem ae_compact_carrier {z : CompactState} (hz : z ∈ Y) :
    ∀ᵐ w ∂(R.law z), w ∈ carrier ∧ ∀ t, OrdinaryMarkov.eval t w ∈ Y := by
  obtain ⟨_, _, _, _, _, hfull, hpaths⟩ := localization.choose_spec.choose_spec
  have hzC : z ∈ continuousStarts := (Y_subset hz).1.1
  have hc : ∀ᵐ w ∂(R.law z), w ∉ LocalHuntContinuity.badPaths :=
    measure_eq_zero_iff_ae_notMem.mp (le_antisymm (not_lt.mp hzC) bot_le)
  filter_upwards [hfull z hz, hc] with w hw hwc
  exact ⟨⟨(NestTransport.mem_localizedPaths_iff pieces_closed).mpr (hpaths w hw).2, hwc⟩,
    (hpaths w hw).1⟩

theorem shift_mem_carrier {w : Paths CompactState} (hw : w ∈ carrier) (t : ℝ≥0) :
    ShiftMarkov.shift t w ∈ carrier := by
  refine ⟨(NestTransport.mem_localizedPaths_iff pieces_closed).mpr ?_, ?_⟩
  · intro T
    obtain ⟨k, hk⟩ := (NestTransport.mem_localizedPaths_iff pieces_closed).mp hw.1 (t + T)
    exact ⟨k, fun s hs => by rw [ShiftMarkov.eval_shift]; exact hk _ (add_le_add_right hs t)⟩
  · have hc : Continuous w.val := not_not.mp hw.2
    exact not_not.mpr (hc.comp (continuous_const.add continuous_id))

private theorem continuous_decoded {w : Paths CompactState} (hw : w ∈ carrier) :
    Continuous (NestTransport.decodeSupport witness.c NestTransport.ginSupportFallback
      pieces_compact w).val :=
  NestTransport.continuous_decode q witness.c.measurableEmbedding_embed
    NestTransport.ginSupportFallback pieces_compact (not_not.mp hw.2)

/-- Decode a compact trajectory on the full carrier of continuous localized paths. -/
def decode (w : Paths CompactState) : Path GinSupport :=
  NestTransport.continuousPathDecode NestTransport.ginSupportFallback
    (NestTransport.decodeSupport witness.c NestTransport.ginSupportFallback pieces_compact)
    carrier (fun _ => continuous_decoded) w

theorem measurable_decode : Measurable decode :=
  NestTransport.measurable_continuousPathDecode _ _ _ _
    (NestTransport.measurable_decodeSupport witness.c _ pieces_compact) measurableSet_carrier

theorem decode_eval {w : Paths CompactState} (hw : w ∈ carrier) (t : ℝ≥0) :
    decode w t = NestTransport.inverse q NestTransport.ginSupportFallback
      (OrdinaryMarkov.eval t w) :=
  (NestTransport.continuousPathDecode_apply _ _ _ _ hw t).trans
    (NestTransport.decode_eval q witness.c.measurableEmbedding_embed _ pieces_compact hw.1 t)

theorem embed_decode_eval {w : Paths CompactState} (hw : w ∈ carrier) (t : ℝ≥0) :
    q (decode w t) = OrdinaryMarkov.eval t w := by
  rw [decode, NestTransport.continuousPathDecode_apply _ _ _ _ hw]
  exact NestTransport.embed_decode_eval q witness.c.measurableEmbedding_embed _ pieces_compact hw.1 t

/-- The forward map in the P8 transport contract. -/
def forward (w : Path GinSupport) : Paths CompactState :=
  ⟨q.comp w, (q.comp w).continuous.isCadlag⟩

theorem measurable_forward : Measurable forward :=
  Measurable.subtype_mk (Measurable.of_eval fun t =>
    q.continuous.measurable.comp (ContinuousMap.measurable_eval t))

theorem forward_decode {w : Paths CompactState} (hw : w ∈ carrier) : forward (decode w) = w :=
  Subtype.ext (funext (embed_decode_eval hw))

theorem decode_forward {w : Path GinSupport} (hw : forward w ∈ carrier) :
    decode (forward w) = w :=
  ContinuousMap.ext fun t => witness.c.injective_embed (embed_decode_eval hw t)

theorem forward_shift (w : Path GinSupport) (t : ℝ≥0) :
    forward (DiffusionUniqueness.shift t w) = ShiftMarkov.shift t (forward w) :=
  rfl

theorem decode_shift {w : Paths CompactState} (hw : w ∈ carrier) (t : ℝ≥0) :
    decode (ShiftMarkov.shift t w) = DiffusionUniqueness.shift t (decode w) := by
  apply ContinuousMap.ext
  intro s
  change decode (ShiftMarkov.shift t w) s = decode w (t + s)
  rw [decode_eval (shift_mem_carrier hw t), ShiftMarkov.eval_shift, decode_eval hw]

/-- The support inclusion as a continuous map into the vague configuration space. -/
def inclusion : C(GinSupport, Conf) := ⟨Subtype.val, continuous_subtype_val⟩

private theorem inclusion_closedEmbedding : Topology.IsClosedEmbedding inclusion :=
  support_closed.isClosedEmbedding_subtypeVal

theorem measurable_inclusion_paths : Measurable (inclusion.comp : Path GinSupport → Path Conf) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    inclusion.continuous.measurable.comp (ContinuousMap.measurable_eval t)

/-- The same decoder with its values included into the full configuration space. -/
def decodeConf (w : Paths CompactState) : Path Conf := inclusion.comp (decode w)

theorem measurable_decodeConf : Measurable decodeConf :=
  measurable_inclusion_paths.comp measurable_decode

theorem decodeConf_shift {w : Paths CompactState} (hw : w ∈ carrier) (t : ℝ≥0) :
    decodeConf (ShiftMarkov.shift t w) = DiffusionUniqueness.shift t (decodeConf w) := by
  change inclusion.comp (decode (ShiftMarkov.shift t w)) = _
  rw [decode_shift hw]
  rfl

def supportGood : Set GinSupport := q ⁻¹' Y

def confGood : Set Conf := inclusion '' supportGood

theorem supportGood_borel_cap :
    MeasurableSet supportGood ∧ ginSupportForm.cap supportGoodᶜ = 0 :=
  NestTransport.ginGoodSet_support witness.c witness.hrep measurableSet_Y cap_compl_Y

theorem confGood_borel_cap : MeasurableSet confGood ∧ ginForm.cap confGoodᶜ = 0 :=
  NestTransport.ginGoodSet_conf witness.c witness.hrep measurableSet_Y cap_compl_Y

private def supportInverse : Conf → GinSupport :=
  NestTransport.inverse inclusion NestTransport.ginSupportFallback

private theorem measurable_supportInverse : Measurable supportInverse :=
  NestTransport.measurable_inverse inclusion inclusion_closedEmbedding.measurableEmbedding _

private theorem supportInverse_apply (x : GinSupport) : supportInverse (inclusion x) = x :=
  NestTransport.inverse_apply inclusion inclusion_closedEmbedding.measurableEmbedding _ x

private theorem measurable_const_path {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [RegularSpace X] :
    Measurable (ContinuousMap.const (ℝ≥0) : X → Path X) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => measurable_id

/-- The transported support kernel, patched by the actual starting point's constant path. -/
def P_S : Kernel GinSupport (Path GinSupport) := by
  classical
  exact Kernel.piecewise supportGood_borel_cap.1
    ((R.law.comap q q.continuous.measurable).map decode)
    (Kernel.deterministic _ measurable_const_path)

instance P_S_isMarkovKernel : IsMarkovKernel P_S := by
  let := R.prob
  let := Kernel.IsMarkovKernel.map (R.law.comap q q.continuous.measurable) measurable_decode
  unfold P_S
  infer_instance

theorem P_S_apply_good {x : GinSupport} (hx : x ∈ supportGood) :
    P_S x = (R.law (q x)).map decode := by
  classical
  simp only [P_S, Kernel.piecewise_apply, hx, ↓reduceIte, Kernel.map_apply _ measurable_decode,
    Kernel.comap_apply]

theorem P_S_apply_trap {x : GinSupport} (hx : x ∉ supportGood) :
    P_S x = Measure.dirac (ContinuousMap.const _ x) := by
  classical
  simp only [P_S, Kernel.piecewise_apply, hx, ↓reduceIte, Kernel.deterministic_apply]

/-- The full-space kernel agrees with the support pushforward on retained starts. -/
def P : Kernel Conf (Path Conf) := by
  classical
  exact Kernel.piecewise confGood_borel_cap.1
    ((P_S.comap supportInverse measurable_supportInverse).map inclusion.comp)
    (Kernel.deterministic _ measurable_const_path)

instance P_isMarkovKernel : IsMarkovKernel P := by
  let := Kernel.IsMarkovKernel.map (P_S.comap supportInverse measurable_supportInverse)
    measurable_inclusion_paths
  unfold P
  infer_instance

theorem P_apply_support {x : GinSupport} (hx : x ∈ supportGood) :
    P (inclusion x) = (P_S x).map inclusion.comp := by
  classical
  have hx' : inclusion x ∈ confGood := mem_image_of_mem _ hx
  simp only [P, Kernel.piecewise_apply, hx', ↓reduceIte, Kernel.map_apply _ measurable_inclusion_paths,
    Kernel.comap_apply, supportInverse_apply]

theorem P_apply_trap {x : Conf} (hx : x ∉ confGood) :
    P x = Measure.dirac (ContinuousMap.const _ x) := by
  classical
  simp only [P, Kernel.piecewise_apply, hx, ↓reduceIte, Kernel.deterministic_apply]

theorem P_apply_support_all (x : GinSupport) :
    P (inclusion x) = (P_S x).map inclusion.comp := by
  by_cases hx : x ∈ supportGood
  · exact P_apply_support hx
  · have hx' : inclusion x ∉ confGood := by
      rintro ⟨s, hs, he⟩
      exact hx (inclusion_closedEmbedding.injective he ▸ hs)
    rw [P_apply_trap hx', P_S_apply_trap hx, Measure.map_dirac' measurable_inclusion_paths]
    rfl

theorem P_apply_compact {x : GinSupport} (hx : x ∈ supportGood) :
    P (inclusion x) = (R.law (q x)).map decodeConf := by
  rw [P_apply_support hx, P_S_apply_good hx,
    Measure.map_map measurable_inclusion_paths measurable_decode]
  rfl

/-- Pointwise whole-path transport on the retained starts, as in P8's transportOn. -/
theorem transportOn (x : GinSupport) (hx : q x ∈ Y) :
    (P_S x).map forward = R.law (q x) := by
  rw [P_S_apply_good hx, Measure.map_map measurable_forward measurable_decode]
  simpa only [Measure.map_id] using Measure.map_congr (f := forward ∘ decode) (g := id)
    ((ae_compact_carrier hx).mono fun _ hw => forward_decode hw.1)

theorem P_S_normal (x : GinSupport) : ∀ᵐ w ∂(P_S x), ev 0 w = x := by
  by_cases hx : x ∈ supportGood
  · rw [P_S_apply_good hx, ae_map_iff measurable_decode.aemeasurable (p := fun w => ev 0 w = x)
      ((ContinuousMap.measurable_eval 0) (measurableSet_singleton x))]
    filter_upwards [ae_compact_carrier hx, R.normal (q x)] with w hw h0
    exact witness.c.injective_embed ((embed_decode_eval hw.1 0).trans h0)
  · rw [P_S_apply_trap hx]
    exact (ae_dirac_iff ((ContinuousMap.measurable_eval 0) (measurableSet_singleton x))).mpr rfl

theorem P_normal (x : Conf) : ∀ᵐ w ∂(P x), ev 0 w = x := by
  by_cases hx : x ∈ confGood
  · obtain ⟨s, hs, rfl⟩ := hx
    rw [P_apply_support hs, ae_map_iff measurable_inclusion_paths.aemeasurable
      (p := fun w => ev 0 w = inclusion s)
      ((ContinuousMap.measurable_eval 0) (measurableSet_singleton (inclusion s)))]
    exact (P_S_normal s).mono fun _ hw => congrArg inclusion hw
  · rw [P_apply_trap hx]
    exact (ae_dirac_iff ((ContinuousMap.measurable_eval 0) (measurableSet_singleton x))).mpr rfl

private theorem ae_support_stays {x : GinSupport} (hx : x ∈ supportGood) :
    ∀ᵐ w ∂(P_S x), ∀ t, ev t w ∈ supportGood := by
  have h := (ae_compact_carrier hx).mono fun _ hw => hw.2
  rw [← transportOn x hx] at h
  exact ae_of_ae_map measurable_forward.aemeasurable h

theorem P_S_good : good ginSupportForm P_S supportGood := by
  refine ⟨supportGood_borel_cap.1, supportGood_borel_cap.2, fun x hx => ?_⟩
  exact (P_S_normal x).and (ae_support_stays hx)

private theorem inclusion_paths_closedEmbedding :
    Topology.IsClosedEmbedding (inclusion.comp : Path GinSupport → Path Conf) := by
  have hrange : range (inclusion.comp : Path GinSupport → Path Conf) =
      ⋂ t : ℝ≥0, (fun w : Path Conf => w t) ⁻¹' range inclusion := by
    ext w
    rw [mem_iInter]
    constructor
    · rintro ⟨v, rfl⟩ t
      exact ⟨v t, rfl⟩
    · intro hw
      choose z hz using fun t => (show w t ∈ range inclusion from hw t)
      have he : (inclusion : GinSupport → Conf) ∘ z = w := funext hz
      have hc : Continuous z := inclusion_closedEmbedding.isEmbedding.continuous_iff.mpr
        (he ▸ w.continuous)
      exact ⟨⟨z, hc⟩, ContinuousMap.ext hz⟩
  exact ⟨ContinuousMap.isEmbedding_postcomp inclusion inclusion_closedEmbedding.isEmbedding,
    hrange ▸ isClosed_iInter (fun _ =>
      inclusion_closedEmbedding.isClosed_range.preimage (continuous_eval_const _))⟩

theorem P_good : good ginForm P confGood := by
  refine ⟨confGood_borel_cap.1, confGood_borel_cap.2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [P_apply_support hx, inclusion_paths_closedEmbedding.measurableEmbedding.ae_map_iff]
  filter_upwards [P_S_good.2.2 x hx] with w hw
  exact ⟨congrArg inclusion hw.1, fun t => mem_image_of_mem _ (hw.2 t)⟩

private theorem measurable_ev {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (t : ℝ≥0) : Measurable (ev (X := X) t) :=
  ContinuousMap.measurable_eval t

theorem P_S_mass (x : GinSupport) (t : ℝ≥0) : pt P_S t x univ = 1 := by
  let := Kernel.IsMarkovKernel.map P_S (measurable_ev t)
  unfold pt
  exact measure_univ

theorem P_mass (x : Conf) (t : ℝ≥0) : pt P t x univ = 1 := by
  let := Kernel.IsMarkovKernel.map P (measurable_ev t)
  unfold pt
  exact measure_univ

theorem P_S_continuous (x : GinSupport) :
    ∀ᵐ (w : Path GinSupport) ∂(P_S x), Continuous (w : ℝ≥0 → GinSupport) :=
  .of_forall fun w => w.continuous

theorem P_continuous (x : Conf) :
    ∀ᵐ (w : Path Conf) ∂(P x), Continuous (w : ℝ≥0 → Conf) :=
  .of_forall fun w => w.continuous


theorem cap_transport (A : Set Conf) :
    ginForm.cap A = compactForm.cap (q '' (inclusion ⁻¹' A)) := by
  rw [ginCompact_cap witness.c witness.hrep, witness.c.injective_embed.preimage_image,
    ginSupport_cap_preimage]
  rfl

theorem P_canRefineGood : CanRefineGood ginForm P := by
  apply DiffusionUniqueness.canRefineGood_of_transport ginForm compactForm inclusion_closedEmbedding
    witness.c.measurableEmbedding_embed representation_facts.2.1 cap_transport
    measurableSet_Y cap_compl_Y (OrdinaryMarkov.eval (Z := CompactState)) _
    forward measurable_forward transportOn (fun _ => P_apply_support) (fun x _ => P_S_normal x)
    (fun _ _ => rfl)
  intro B hB hBc
  obtain ⟨U, A, hU, hsub, hUc, _, _, hfull, hpath⟩ := compact_localization hB hBc
  exact ⟨U, hU, hUc, fun _ hx => (hsub hx).1.1,
    fun _ hx => (hfull _ hx).mono fun w hw => (hpath w hw).1⟩

section Ordinary

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem past_le_ambient (t : ℝ≥0) :
    past (X := X) t ≤ (inferInstance : MeasurableSpace (Path X)) :=
  iSup_le fun s => (measurable_ev s.val).comap_le

private theorem measurable_shift [SecondCountableTopology X] [RegularSpace X] (t : ℝ≥0) :
    Measurable (DiffusionUniqueness.shift (X := X) t) :=
  ContinuousMap.measurable_iff_eval.mpr fun s => measurable_ev (t + s)

omit [BorelSpace X] in
private theorem past_representative (d : Paths CompactState → Path X)
    (inv : CompactState → X) (hinv : Measurable inv)
    (hcoord : ∀ w ∈ carrier, ∀ s : ℝ≥0, d w s = inv (OrdinaryMarkov.eval s w))
    (t : ℝ≥0) {A : Set (Path X)} (hA : MeasurableSet[past t] A) :
    ∃ A' : Set (Paths CompactState), MeasurableSet[OrdinaryMarkov.past t] A' ∧
      ∀ w ∈ carrier, (d w ∈ A ↔ w ∈ A') := by
  let hist (w : Path X) (s : Iic t) := ev s.val w
  have hpast : past (X := X) t = MeasurableSpace.comap hist inferInstance := by
    change _ = MeasurableSpace.comap hist MeasurableSpace.pi
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  rw [hpast] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  let hist' (w : Paths CompactState) (s : Iic t) := inv (OrdinaryMarkov.eval s.val w)
  have hm : @Measurable _ _ (OrdinaryMarkov.past t) _ hist' := by
    let : MeasurableSpace (Paths CompactState) := OrdinaryMarkov.past t
    refine Measurable.of_eval fun s => hinv.comp (Measurable.of_comap_le ?_)
    exact le_iSup (fun u : Iic t => MeasurableSpace.comap
      (OrdinaryMarkov.eval (Z := CompactState) u.val) inferInstance) s
  refine ⟨hist' ⁻¹' B, hm hB, fun w hw => ?_⟩
  change hist (d w) ∈ B ↔ hist' w ∈ B
  rw [show hist (d w) = hist' w from funext fun s => hcoord w hw s.val]

variable [SecondCountableTopology X] [RegularSpace X]

private theorem markov_of_decode (P₀ : Kernel X (Path X)) (U : Set X)
    (enc : X → CompactState) (inv : CompactState → X) (hinv : Measurable inv)
    (d : Paths CompactState → Path X) (hd : Measurable d)
    (hcoord : ∀ w ∈ carrier, ∀ s : ℝ≥0, d w s = inv (OrdinaryMarkov.eval s w))
    (henc : ∀ w ∈ carrier, ∀ s : ℝ≥0, enc (d w s) = OrdinaryMarkov.eval s w)
    (hshift : ∀ w ∈ carrier, ∀ t, d (ShiftMarkov.shift t w) = DiffusionUniqueness.shift t (d w))
    (hrow : ∀ x ∈ U, P₀ x = (R.law (enc x)).map d)
    (hfull : ∀ x ∈ U, ∀ᵐ w ∂(R.law (enc x)), w ∈ carrier ∧ ∀ t, d w t ∈ U)
    (htrap : ∀ x ∉ U, P₀ x = Measure.dirac (ContinuousMap.const _ x))
    (x : X) (t : ℝ≥0) {A : Set (Path X)} (hA : MeasurableSet[past t] A)
    {B : Set (Path X)} (hB : MeasurableSet B) :
    P₀ x (A ∩ DiffusionUniqueness.shift t ⁻¹' B) =
      ∫⁻ w in A, P₀ (ev t w) B ∂(P₀ x) := by
  classical
  have hAm : MeasurableSet A := past_le_ambient t A hA
  have hEvent := hAm.inter (measurable_shift t hB)
  have hf : Measurable (fun w : Path X => P₀ (ev t w) B) :=
    (P₀.measurable_coe hB).comp (measurable_ev t)
  by_cases hx : x ∈ U
  · obtain ⟨A', hA', hAeq⟩ := past_representative d inv hinv hcoord t hA
    let M := R.law (enc x)
    have hAae : d ⁻¹' A =ᵐ[M] A' :=
      (hfull x hx).mono fun w hw => propext (hAeq w hw.1)
    have hBae : d ⁻¹' (DiffusionUniqueness.shift t ⁻¹' B) =ᵐ[M]
        ShiftMarkov.shift t ⁻¹' (d ⁻¹' B) := by
      refine (hfull x hx).mono fun w hw => ?_
      change (DiffusionUniqueness.shift t (d w) ∈ B) = (d (ShiftMarkov.shift t w) ∈ B)
      rw [hshift w hw.1]
    calc
      P₀ x (A ∩ DiffusionUniqueness.shift t ⁻¹' B) =
          M (A' ∩ ShiftMarkov.shift t ⁻¹' (d ⁻¹' B)) := by
        rw [hrow x hx, Measure.map_apply hd hEvent, preimage_inter]
        exact measure_congr (EventuallyEqSet.inter hAae hBae)
      _ = ∫⁻ w in A', R.law (OrdinaryMarkov.eval t w) (d ⁻¹' B) ∂M :=
        RealizationShift.markov_future_set R (enc x) t hA' (hd hB)
      _ = ∫⁻ w in d ⁻¹' A, P₀ (ev t (d w)) B ∂M := by
        rw [Measure.restrict_congr_set hAae]
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae (hfull x hx)] with w hw
        change _ = P₀ (d w t) B
        rw [hrow (d w t) (hw.2 t), Measure.map_apply hd hB, henc w hw.1 t]
      _ = ∫⁻ w in A, P₀ (ev t w) B ∂(P₀ x) := by
        rw [hrow x hx]
        exact (setLIntegral_map hAm hf hd).symm
  · have hc : DiffusionUniqueness.shift t (ContinuousMap.const _ x) =
        ContinuousMap.const _ x := by
      apply ContinuousMap.ext
      intro s
      rfl
    rw [htrap x hx, Measure.dirac_apply' _ hEvent, setLIntegral_dirac' hf hAm]
    by_cases ha : ContinuousMap.const (ℝ≥0) x ∈ A <;>
      by_cases hb : ContinuousMap.const (ℝ≥0) x ∈ B <;>
      simp [ha, hb, hc, ev, htrap x hx, Measure.dirac_apply' _ hB]

end Ordinary

/-- At every deterministic time the support kernel has the ordinary
whole-future Markov identity on the raw natural past. -/
theorem P_S_markov (x : GinSupport) (t : ℝ≥0)
    {A : Set (Path GinSupport)} (hA : MeasurableSet[past t] A)
    {B : Set (Path GinSupport)} (hB : MeasurableSet B) :
    P_S x (A ∩ DiffusionUniqueness.shift t ⁻¹' B) =
      ∫⁻ w in A, P_S (ev t w) B ∂(P_S x) :=
  markov_of_decode P_S supportGood q _
    (NestTransport.measurable_inverse q witness.c.measurableEmbedding_embed _)
    decode measurable_decode (fun _ => decode_eval) (fun _ => embed_decode_eval)
    (fun _ => decode_shift) (fun _ => P_S_apply_good)
    (fun x hx => (ae_compact_carrier hx).mono fun w hw =>
      ⟨hw.1, fun s => by
        change q (decode w s) ∈ Y
        rw [embed_decode_eval hw.1]
        exact hw.2 s⟩)
    (fun _ => P_S_apply_trap) x t hA hB

/-- The entire future at each deterministic time has the conditional
configuration-space row, including at exceptional starts. -/
theorem P_markov (x : Conf) (t : ℝ≥0)
    {A : Set (Path Conf)} (hA : MeasurableSet[past t] A)
    {B : Set (Path Conf)} (hB : MeasurableSet B) :
    P x (A ∩ DiffusionUniqueness.shift t ⁻¹' B) =
      ∫⁻ w in A, P (ev t w) B ∂(P x) := by
  apply markov_of_decode P confGood (q ∘ supportInverse)
    (inclusion ∘ NestTransport.inverse q NestTransport.ginSupportFallback)
    (inclusion.continuous.measurable.comp
      (NestTransport.measurable_inverse q witness.c.measurableEmbedding_embed _))
    decodeConf measurable_decodeConf _ _ (fun _ => decodeConf_shift) _ _ _ x t hA hB
  · intro w hw s
    exact congrArg inclusion (decode_eval hw s)
  · intro w hw s
    exact (congrArg q (supportInverse_apply (decode w s))).trans (embed_decode_eval hw s)
  · rintro _ ⟨s, hs, rfl⟩
    change _ = (R.law (q (supportInverse (inclusion s)))).map _
    rw [supportInverse_apply]
    exact P_apply_compact hs
  · rintro _ ⟨s, hs, rfl⟩
    change ∀ᵐ w ∂(R.law (q (supportInverse (inclusion s)))), w ∈ carrier ∧
      ∀ t, decodeConf w t ∈ confGood
    rw [supportInverse_apply]
    exact (ae_compact_carrier hs).mono fun w hw =>
      ⟨hw.1, fun t => mem_image_of_mem inclusion (show q (decode w t) ∈ Y by
        rw [embed_decode_eval hw.1]; exact hw.2 t)⟩
  · exact fun _ => P_apply_trap

/-- The deterministic single-coordinate form with the actual evaluation kernel. -/
theorem P_markov_eval (x : Conf) (t s : ℝ≥0)
    {A : Set (Path Conf)} (hA : MeasurableSet[past t] A)
    {B : Set Conf} (hB : MeasurableSet B) :
    P x (A ∩ ev (t+s) ⁻¹' B) = ∫⁻ w in A, pt P s (ev t w) B ∂(P x) := by
  have h := P_markov x t hA (measurable_ev s hB)
  have hp (y : Conf) : pt P s y B = P y (ev s ⁻¹' B) := by
    rw [pt, Kernel.map_apply _ (measurable_ev s), Measure.map_apply (measurable_ev s) hB]
  have he : (ev s : Path Conf → Conf) ∘ DiffusionUniqueness.shift t = ev (t+s) := rfl
  simpa only [hp, ← preimage_comp, he] using h

end Ginibre.Dyn.GinConfKernel
