import Ginibre.Dirichlet.FormTransport
import Ginibre.Dirichlet.OrdinaryMarkov
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Deterministic decoding along the P6 image nest, with constant-path defaults. -/

noncomputable section

namespace Ginibre.Dirichlet.NestTransport

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal
open CadlagExtension (Paths)
open OrdinaryMarkov (eval measurable_eval constPath measurable_constPath)

section Localization

variable {Z : Type*} [TopologicalSpace Z]

/-- Rational observations in each integer horizon belong to one closed piece. -/
def localizedPaths (L : ℕ → Set Z) : Set (Paths Z) :=
  (fun (w : Paths Z) (q : ℚ≥0) => eval (q : ℝ≥0) w) ⁻¹'
    ClosedForm.PolarHitting.containmentEvent L

theorem mem_localizedPaths_iff {L : ℕ → Set Z} (hL : ∀ k, IsClosed (L k))
    {w : Paths Z} :
    w ∈ localizedPaths L ↔ ∀ T : ℝ≥0, ∃ k, ∀ t : ℝ≥0, t ≤ T → eval t w ∈ L k := by
  constructor
  · intro hw T
    obtain ⟨n, hn⟩ := exists_nat_gt T
    obtain ⟨k, hk⟩ := hw n
    refine ⟨k, fun t ht => ?_⟩
    let := RationalUpcrossings.right_neBot t
    have hlim : Tendsto (fun q : ℚ≥0 => eval (q : ℝ≥0) w)
        (RationalUpcrossings.right t) (𝓝 (eval t w)) :=
      (w.property.isRightContinuous t).tendsto.comp tendsto_comap
    have hbound : ∀ᶠ q : ℚ≥0 in RationalUpcrossings.right t, (q : ℝ≥0) ≤ (n : ℝ≥0) :=
      tendsto_comap (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (ht.trans_lt hn)))
    exact (hL k).mem_of_tendsto hlim (hbound.mono hk)
  · intro hw n
    obtain ⟨k, hk⟩ := hw (n : ℝ≥0)
    exact ⟨k, fun q hq => hk (q : ℝ≥0) hq⟩

theorem measurableSet_localizedPaths [MeasurableSpace Z] [BorelSpace Z]
    {L : ℕ → Set Z} (hL : ∀ k, IsClosed (L k)) :
    MeasurableSet (localizedPaths L) := by
  have htrace : Measurable (fun (w : Paths Z) (q : ℚ≥0) => eval (q : ℝ≥0) w) :=
    Measurable.of_eval fun q => measurable_eval (q : ℝ≥0)
  apply htrace
  rw [ClosedForm.PolarHitting.containmentEvent_eq]
  exact (ClosedForm.PolarHitting.measurableSet_hitEnvelope
    fun k => (hL k).measurableSet.compl).compl

end Localization

section Inverse

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
  [MeasurableSpace X] [MeasurableSpace Z]
  (q : C(X, Z)) (hq : MeasurableEmbedding q) (x₀ : X)

/-- The inverse on the range, extended measurably by a fixed point. -/
def inverse : Z → X := Function.extend q id (fun _ => x₀)

include hq in
theorem inverse_apply (x : X) : inverse q x₀ (q x) = x :=
  hq.injective.extend_apply id _ x

include hq in
theorem measurable_inverse : Measurable (inverse q x₀) :=
  hq.measurable_extend measurable_id measurable_const

variable [T2Space Z]

include hq in
/-- The global measurable inverse is the continuous inverse of the
compact-piece homeomorphism when restricted to that piece. -/
theorem continuousOn_inverse {K : Set X} (hK : IsCompact K) :
    ContinuousOn (inverse q x₀) (q '' K) := by
  let e := ClosedForm.compactPieceHomeomorph q.continuous hq.injective hK
  rw [continuousOn_iff_continuous_domRestrict]
  have h : Continuous (fun z : q '' K => (e.symm z : X)) :=
    continuous_subtype_val.comp e.symm.continuous
  convert h using 1
  funext z
  have hz : q (e.symm z : X) = (z : Z) :=
    congrArg Subtype.val (e.apply_symm_apply z)
  change inverse q x₀ (z : Z) = (e.symm z : X)
  rw [← hz, inverse_apply q hq]

variable {K : ℕ → Set X} (hK : ∀ k, IsCompact (K k))

include hK in
omit [MeasurableSpace X] [MeasurableSpace Z] in
private theorem closed_image (k : ℕ) : IsClosed (q '' K k) :=
  ((hK k).image q.continuous).isClosed

include hq hK in
private theorem tendsto_inverse_eval {w : Paths Z}
    (hw : w ∈ localizedPaths (fun k => q '' K k))
    {t : ℝ≥0} {l : Filter ℝ≥0} [l.NeBot] (hl : l ≤ 𝓝 t) {z : Z}
    (hwz : Tendsto (fun s => eval s w) l (𝓝 z)) :
    Tendsto (fun s => inverse q x₀ (eval s w)) l (𝓝 (inverse q x₀ z)) := by
  obtain ⟨T, hT⟩ := exists_gt t
  obtain ⟨k, hk⟩ := (mem_localizedPaths_iff (closed_image q hK)).mp hw T
  have he : ∀ᶠ s in l, eval s w ∈ q '' K k :=
    (show ∀ᶠ s in l, s ≤ T from hl (Iic_mem_nhds hT)).mono hk
  have hz : z ∈ q '' K k := (closed_image q hK k).mem_of_tendsto hwz he
  exact ((continuousOn_inverse q hq x₀ (hK k)) z hz).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hwz, he⟩)

include hq hK in
/-- Decode every finite time using the same inverse, and patch paths off the
localized carrier by the constant path at the chosen point. -/
def decode (w : Paths Z) : Paths X := by
  classical
  exact if hw : w ∈ localizedPaths (fun k => q '' K k) then
    ⟨fun t => inverse q x₀ (eval t w), by
      constructor
      · intro t
        exact tendsto_inverse_eval q hq x₀ hK hw nhdsWithin_le_nhds
          (w.property.isRightContinuous t)
      · intro t
        by_cases ht : 0 < t
        · obtain ⟨z, hz⟩ := w.property.tendsto_nhdsLT t
          let := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
          exact ⟨inverse q x₀ z, tendsto_inverse_eval q hq x₀ hK hw nhdsWithin_le_nhds hz⟩
        · have ht' : t = 0 := le_antisymm (not_lt.mp ht) bot_le
          subst t
          exact ⟨x₀, by simp⟩⟩
    else constPath x₀

theorem decode_eval {w : Paths Z} (hw : w ∈ localizedPaths (fun k => q '' K k))
    (t : ℝ≥0) :
    eval t (decode q hq x₀ hK w) = inverse q x₀ (eval t w) := by
  simp [decode, hw, eval]

theorem decode_off {w : Paths Z} (hw : w ∉ localizedPaths (fun k => q '' K k)) :
    decode q hq x₀ hK w = constPath x₀ := by
  simp [decode, hw]

theorem embed_decode_eval {w : Paths Z} (hw : w ∈ localizedPaths (fun k => q '' K k))
    (t : ℝ≥0) :
    q (eval t (decode q hq x₀ hK w)) = eval t w := by
  obtain ⟨k, hk⟩ := (mem_localizedPaths_iff (closed_image q hK)).mp hw t
  obtain ⟨x, _, hx⟩ := hk t le_rfl
  rw [decode_eval q hq x₀ hK hw, ← hx, inverse_apply q hq]

theorem measurable_decode [BorelSpace Z] : Measurable (decode q hq x₀ hK) := by
  classical
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro t
  have he : (fun w => eval t (decode q hq x₀ hK w)) =
      (localizedPaths (fun k => q '' K k)).piecewise
        (fun w => inverse q x₀ (eval t w)) (fun _ => x₀) := by
    funext w
    by_cases hw : w ∈ localizedPaths (fun k => q '' K k)
    · rw [decode_eval q hq x₀ hK hw, piecewise_eq_of_mem _ _ _ hw]
    · rw [decode_off q hq x₀ hK hw, piecewise_eq_of_notMem _ _ _ hw]
      rfl
  change Measurable (fun w => eval t (decode q hq x₀ hK w))
  rw [he]
  exact ((measurable_inverse q hq x₀).comp (measurable_eval t)).piecewise
    (measurableSet_localizedPaths (closed_image q hK)) measurable_const

/-- Continuity on a time interval, or any subset of times, is preserved by decoding. -/
theorem continuousOn_decode {w : Paths Z} {I : Set ℝ≥0} (hwc : ContinuousOn w.val I) :
    ContinuousOn (decode q hq x₀ hK w).val I := by
  by_cases hw : w ∈ localizedPaths (fun k => q '' K k)
  · rw [show (decode q hq x₀ hK w).val = fun s => inverse q x₀ (eval s w) from
      funext (decode_eval q hq x₀ hK hw)]
    intro t ht
    let := nhdsWithin_neBot_of_mem ht
    exact tendsto_inverse_eval q hq x₀ hK hw nhdsWithin_le_nhds (hwc t ht)
  · rw [decode_off q hq x₀ hK hw]
    exact continuousOn_const

theorem continuous_decode {w : Paths Z} (hwc : Continuous w.val) :
    Continuous (decode q hq x₀ hK w).val :=
  continuousOn_univ.mp (continuousOn_decode q hq x₀ hK hwc.continuousOn)

end Inverse

section Traps

variable {Ω X : Type*} [TopologicalSpace X]

/-- Patch a deterministic path assignment by the constant path at the actual
starting state outside the retained set. -/
def trapOutside (Y : Set X) (d : Ω → Paths X) (x : X) (w : Ω) : Paths X := by
  classical
  exact if x ∈ Y then d w else constPath x

theorem trapOutside_of_mem {Y : Set X} (d : Ω → Paths X) {x : X} (hx : x ∈ Y) (w : Ω) :
    trapOutside Y d x w = d w := by
  simp [trapOutside, hx]

theorem trapOutside_of_notMem {Y : Set X} (d : Ω → Paths X) {x : X} (hx : x ∉ Y) (w : Ω) :
    trapOutside Y d x w = constPath x := by
  simp [trapOutside, hx]

theorem measurable_trapOutside [MeasurableSpace Ω] [MeasurableSpace X]
    {Y : Set X} (hY : MeasurableSet Y) {d : Ω → Paths X} (hd : Measurable d) :
    Measurable (fun p : X × Ω => trapOutside Y d p.1 p.2) := by
  classical
  exact Measurable.ite (measurable_fst hY) (hd.comp measurable_snd)
    (measurable_constPath.comp measurable_fst)

end Traps

section ContinuousPaths

variable {Ω X : Type*} [TopologicalSpace X] (x₀ : X) (d : Ω → Paths X)
  (A : Set Ω) (hc : ∀ w ∈ A, Continuous (d w).val)

/-- Regard the decoded paths on a continuity carrier as continuous maps, and
use the fixed constant path off that carrier. -/
def continuousPathDecode (w : Ω) : C(ℝ≥0, X) := by
  classical
  exact if hw : w ∈ A then ⟨(d w).val, hc w hw⟩ else ContinuousMap.const _ x₀

theorem continuousPathDecode_apply {w : Ω} (hw : w ∈ A) (t : ℝ≥0) :
    continuousPathDecode x₀ d A hc w t = eval t (d w) := by
  simp [continuousPathDecode, hw, eval]

theorem measurable_continuousPathDecode [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [RegularSpace X] [MeasurableSpace Ω]
    (hd : Measurable d) (hA : MeasurableSet A) :
    Measurable (continuousPathDecode x₀ d A hc) := by
  classical
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have he : (fun w => continuousPathDecode x₀ d A hc w t) =
      A.piecewise (fun w => eval t (d w)) (fun _ => x₀) := by
    funext w
    by_cases hw : w ∈ A <;> simp [continuousPathDecode, hw, eval]
  rw [he]
  exact ((measurable_eval t).comp hd).piecewise hA measurable_const

end ContinuousPaths

open Ginibre.ConfSpace (Conf)
open Ginibre.Dyn.ConfQuasiRegular (GinSupport support_closed supportMeasure)
open Ginibre.Dyn.ConfQRAssembly (ginSupportForm)
open Ginibre.Dyn.GinForm (ginForm)
open Ginibre.Dirichlet.FormTransport (ginCompactForm ginCompact_cap ginSupport_cap_preimage)

section Ginibre

variable (c : ClosedForm.Coordinates GinSupport) {K : ℕ → Set GinSupport}

/-- A fixed fallback point exists because the support law is a probability. -/
def ginSupportFallback : GinSupport :=
  Classical.choice (nonempty_of_isProbabilityMeasure supportMeasure)

/-- The support decoder in the chosen P6 coordinates. -/
abbrev decodeSupport (x₀ : GinSupport) (hK : ∀ k, IsCompact (K k)) (w : Paths c.Space) :
    Paths GinSupport :=
  decode c.embed c.measurableEmbedding_embed x₀ hK w

/-- Include the decoded support path in the vague configuration space. -/
def decodeConf (x₀ : GinSupport) (hK : ∀ k, IsCompact (K k)) (w : Paths c.Space) : Paths Conf :=
  ⟨fun t => (eval (Z := GinSupport) t (decodeSupport c x₀ hK w) : Conf),
    (decodeSupport c x₀ hK w).property.continuous_comp continuous_subtype_val⟩

theorem measurable_decodeSupport (x₀ : GinSupport) (hK : ∀ k, IsCompact (K k)) :
    Measurable (decodeSupport c x₀ hK) :=
  measurable_decode c.embed c.measurableEmbedding_embed x₀ hK

theorem measurable_decodeConf (x₀ : GinSupport) (hK : ∀ k, IsCompact (K k)) :
    Measurable (decodeConf c x₀ hK) := by
  refine Measurable.subtype_mk (Measurable.of_eval fun t => ?_)
  exact measurable_subtype_coe.comp ((measurable_eval t).comp (measurable_decodeSupport c x₀ hK))

theorem continuous_decodeConf (x₀ : GinSupport) (hK : ∀ k, IsCompact (K k))
    {w : Paths c.Space} (hw : Continuous w.val) : Continuous (decodeConf c x₀ hK w).val :=
  continuous_subtype_val.comp (continuous_decode c.embed c.measurableEmbedding_embed x₀ hK hw)

theorem ginGoodSet_support (hrep : ginSupportForm.IsRegularRepresentation c K)
    {Y : Set c.Space} (hY : MeasurableSet Y) (hcap : (ginCompactForm c).cap Yᶜ = 0) :
    MeasurableSet (c.embed ⁻¹' Y) ∧ ginSupportForm.cap (c.embed ⁻¹' Y)ᶜ = 0 := by
  refine ⟨c.measurableEmbedding_embed.measurable hY, ?_⟩
  rw [← preimage_compl, ← ginCompact_cap c hrep]
  exact hcap

/-- The retained starts have a Borel co-polar image in the vague configuration space. -/
theorem ginGoodSet_conf (hrep : ginSupportForm.IsRegularRepresentation c K)
    {Y : Set c.Space} (hY : MeasurableSet Y) (hcap : (ginCompactForm c).cap Yᶜ = 0) :
    MeasurableSet ((Subtype.val : GinSupport → Conf) '' (c.embed ⁻¹' Y)) ∧
      ginForm.cap (((Subtype.val : GinSupport → Conf) '' (c.embed ⁻¹' Y))ᶜ) = 0 := by
  obtain ⟨hS, hScap⟩ := ginGoodSet_support c hrep hY hcap
  refine ⟨support_closed.isClosedEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hS, ?_⟩
  rw [ginSupport_cap_preimage, preimage_compl, Subtype.val_injective.preimage_image]
  exact hScap

end Ginibre

end Ginibre.Dirichlet.NestTransport
