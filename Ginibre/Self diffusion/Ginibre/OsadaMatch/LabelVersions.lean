import Ginibre.Dyn.T6Short
import Ginibre.OsadaMatch.CollapseInvariance

/-! Disintegration and changes of the initial enumeration for the upper diffusion. -/

noncomputable section

namespace Ginibre.OsadaMatch

open Set Filter Topology MeasureTheory ProbabilityTheory Function GinibreCenter
open Ginibre.ConfSpace Ginibre.Dyn Ginibre.Dyn.AtomBranches
open Ginibre.Dyn.UnmarkedCore (mu)
open Ginibre.Dyn.VanIdentification
open Ginibre.Dyn.T6 (labelTrajectory)
open scoped ENNReal NNReal BoundedContinuousFunction

/-- The canonical disintegration for the pinned enumeration, with both indices. -/
theorem pinned_label_disintegration {R : Kernel Conf UPath} (hR : VanUpperAssoc R) :
    IsMarkovKernel (vanConditional R hR.1) ∧
      (VanLabelLaw R).map (fun v => (eval0 v, v)) =
        (mu.map ell) ⊗ₘ vanConditional R hR.1 ∧
      ∀ᵐ ξ ∂mu, vanConditional R hR.1 (ell ξ) = (R ξ).map liftTotal := by
  have hQ := vanConditional_version hR
  refine ⟨hQ.1, hQ.2, ?_⟩
  filter_upwards [ginInf_T5_ID _ _ hR hQ, t5_id_rows hR] with ξ hq hr
  exact hq.symm.trans hr

/-- A Borel initial enumeration of the actual atoms on a Borel conull
simple-infinite carrier. Values off the carrier are arbitrary. -/
structure AdmissibleLabel where
  label : Conf → Init
  good : Set Conf
  measurable_label : Measurable label
  measurableSet_good : MeasurableSet good
  full : mu goodᶜ = 0
  simple : good ⊆ Ssi
  injective_at : ∀ ξ ∈ good, Injective (label ξ)
  range_at : ∀ ξ ∈ good, range (label ξ) = {z | 0 < ξ.toMeasure {z}}

/-- Totalize a Borel enumeration originally supplied only on its conull domain. -/
def AdmissibleLabel.ofOn {G : Set Conf} (hG : MeasurableSet G) (hFull : mu Gᶜ = 0)
    (hSimple : G ⊆ Ssi) (l : G → Init) (hm : Measurable l)
    (hinj : ∀ ξ, Injective (l ξ))
    (hrange : ∀ ξ, range (l ξ) = {z | 0 < ξ.val.toMeasure {z}}) : AdmissibleLabel := by
  classical
  exact
    { label := fun ξ => if hx : ξ ∈ G then l ⟨ξ, hx⟩ else ell ξ
      good := G
      measurable_label := hm.dite
        (g := fun ξ : ↥Gᶜ => ell ξ) (Labeling.measurable_labelTotal.comp measurable_subtype_coe) hG
      measurableSet_good := hG
      full := hFull
      simple := hSimple
      injective_at := fun ξ hx => by simpa only [dite_eq_left hx] using hinj ⟨ξ, hx⟩
      range_at := fun ξ hx => by simpa only [dite_eq_left hx] using hrange ⟨ξ, hx⟩ }

theorem AdmissibleLabel.ofOn_label {G : Set Conf} (hG : MeasurableSet G) (hFull : mu Gᶜ = 0)
    (hSimple : G ⊆ Ssi) (l : G → Init) (hm : Measurable l)
    (hinj : ∀ ξ, Injective (l ξ))
    (hrange : ∀ ξ, range (l ξ) = {z | 0 < ξ.val.toMeasure {z}}) (ξ : G) :
    (AdmissibleLabel.ofOn hG hFull hSimple l hm hinj hrange).label ξ = l ξ := by
  simp only [AdmissibleLabel.ofOn, dite_eq_left ξ.2]

theorem label_sum_dirac (a : AdmissibleLabel) {ξ : Conf} (hξ : ξ ∈ a.good) :
    Measure.sum (fun i => Measure.dirac (a.label ξ i)) = ξ.toMeasure :=
  PathLift.sum_dirac_of_enumeration (a.simple hξ) (a.injective_at ξ hξ) (a.range_at ξ hξ)

def pinnedLabel : AdmissibleLabel where
  label := ell
  good := Ssi
  measurable_label := Labeling.measurable_labelTotal
  measurableSet_good := Labeling.measurableSet_simpleInfinite
  full := ae_iff.1 Labeling.ae_ginInf_simpleInfinite
  simple := subset_rfl
  injective_at _ hξ := Labeling.labelAt_injective hξ
  range_at ξ hξ := PathLift.range_initialLabel PathLift.isInitialLabel_labelAt ⟨ξ, hξ⟩

private theorem exists_matching_index (a b : AdmissibleLabel) (i : ℕ)
    (ξ : ↥(a.good ∩ b.good)) : ∃ j, b.label ξ j = a.label ξ i := by
  have hi : a.label ξ i ∈ range (a.label ξ) := mem_range_self i
  rw [a.range_at ξ ξ.2.1, ← b.range_at ξ ξ.2.2] at hi
  exact hi

/-- Index of the same atom in the second initial enumeration. Outside the
common carrier the indexing convention is the identity. -/
def labelIndex (a b : AdmissibleLabel) (i : ℕ) (ξ : Conf) : ℕ := by
  classical
  exact if h : ξ ∈ a.good ∩ b.good then Nat.find (exists_matching_index a b i ⟨ξ, h⟩) else i

theorem measurable_labelIndex (a b : AdmissibleLabel) (i : ℕ) :
    Measurable (labelIndex a b i) := by
  classical
  have hm : Measurable (fun ξ : ↥(a.good ∩ b.good) =>
      Nat.find (exists_matching_index a b i ξ)) := by
    apply measurable_find (exists_matching_index a b i)
    intro j
    exact measurableSet_eq_fun
      (((measurable_pi_apply j).comp b.measurable_label).comp measurable_subtype_coe)
      (((measurable_pi_apply i).comp a.measurable_label).comp measurable_subtype_coe)
  exact hm.dite (g := fun _ => i) measurable_const (a.measurableSet_good.inter b.measurableSet_good)

theorem labelIndex_spec (a b : AdmissibleLabel) (i : ℕ) {ξ : Conf}
    (ha : ξ ∈ a.good) (hb : ξ ∈ b.good) : b.label ξ (labelIndex a b i ξ) = a.label ξ i := by
  classical
  rw [labelIndex, dite_eq_left (show ξ ∈ a.good ∩ b.good from ⟨ha, hb⟩)]
  exact Nat.find_spec (exists_matching_index a b i ⟨ξ, ⟨ha, hb⟩⟩)

theorem labelIndex_eq_iff (a b : AdmissibleLabel) (i j : ℕ) {ξ : Conf}
    (ha : ξ ∈ a.good) (hb : ξ ∈ b.good) :
    labelIndex a b i ξ = j ↔ a.label ξ i = b.label ξ j := by
  rw [← labelIndex_spec a b i ha hb]
  exact (b.injective_at ξ hb).eq_iff.symm

theorem labelIndex_inverse (a b : AdmissibleLabel) (i : ℕ) {ξ : Conf}
    (ha : ξ ∈ a.good) (hb : ξ ∈ b.good) :
    labelIndex b a (labelIndex a b i ξ) ξ = i :=
  (labelIndex_eq_iff b a _ i hb ha).2 (labelIndex_spec a b i ha hb)

theorem labelEmbedding (a : AdmissibleLabel) : MeasurableEmbedding (fun ξ : a.good => a.label ξ) := by
  let : StandardBorelSpace a.good := a.measurableSet_good.standardBorel
  apply (a.measurable_label.comp measurable_subtype_coe).measurableEmbedding
  intro ξ η h
  apply Subtype.ext
  apply Conf.ext
  change a.label ξ = a.label η at h
  rw [← label_sum_dirac a ξ.2, ← label_sum_dirac a η.2, h]

/-- Decode on the image of the conull carrier, with an empty-configuration fallback. -/
def labelDecoder (a : AdmissibleLabel) : Init → Conf :=
  Function.extend (fun ξ : a.good => a.label ξ) Subtype.val (fun _ => ofTuple (fun i : Fin 0 => i.elim0))

theorem measurable_labelDecoder (a : AdmissibleLabel) : Measurable (labelDecoder a) :=
  (labelEmbedding a).measurable_extend measurable_subtype_coe measurable_const

theorem labelDecoder_label (a : AdmissibleLabel) {ξ : Conf} (hξ : ξ ∈ a.good) :
    labelDecoder a (a.label ξ) = ξ :=
  congrFun (Function.extend_comp (labelEmbedding a).injective Subtype.val
    (fun _ => ofTuple (fun i : Fin 0 => i.elim0))) (⟨ξ, hξ⟩ : a.good)

theorem measurable_labelTrajectory (i : ℕ) : Measurable (labelTrajectory i) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t)

/-- Reorder the existing persistent tracks at time zero. -/
def reindexedLift (a : AdmissibleLabel) (w : PathLift.W) : Labels :=
  PathLift.pack (fun i => labelTrajectory (labelIndex a pinnedLabel i (w.val 0)) (PathLift.lpath w))

theorem reindexedLift_eval (a : AdmissibleLabel) (w : PathLift.W) (t : ℝ≥0) (i : ℕ) :
    reindexedLift a w t i = PathLift.lpath w t (labelIndex a pinnedLabel i (w.val 0)) := rfl

theorem measurable_reindexedLift (a : AdmissibleLabel) : Measurable (reindexedLift a) := by
  apply PathLift.measurable_pack.comp
  apply measurable_pi_iff.mpr
  intro i
  let n : PathLift.W → ℕ := fun w => labelIndex a pinnedLabel i (w.val 0)
  have hn : Measurable n :=
    (measurable_labelIndex a pinnedLabel i).comp
      ((ContinuousMap.measurable_eval 0).comp measurable_subtype_coe)
  have hm : Measurable (fun p : Labels × ℕ => labelTrajectory p.2 p.1) :=
    measurable_from_prod_countable_left measurable_labelTrajectory
  exact hm.comp (PathLift.measurable_lpath.prodMk hn)

/-- Total Borel lift, with the frozen zero-path extension outside WNE. -/
def labelLift (a : AdmissibleLabel) : UPath → Labels :=
  PathLift.extend (reindexedLift a)

theorem measurable_labelLift (a : AdmissibleLabel) : Measurable (labelLift a) :=
  PathLift.measurable_extend (measurable_reindexedLift a)

theorem eval0_labelLift (a : AdmissibleLabel) {w : UPath} (hw : w ∈ WNE)
    (h0 : w 0 ∈ a.good) : eval0 (labelLift a w) = a.label (w 0) := by
  ext i
  change labelLift a w 0 i = a.label (w 0) i
  rw [labelLift, PathLift.extend_coe (reindexedLift a) ⟨w, hw⟩, reindexedLift_eval,
    PathLift.lpath_initial]
  exact labelIndex_spec a pinnedLabel i h0 (hw.1 0)

theorem labelLift_carried (a : AdmissibleLabel) {w : UPath} (hw : w ∈ WNE)
    (h0 : w 0 ∈ a.good) (i : ℕ) (t : ℝ≥0) :
    «continue?» w 0 t (a.label (w 0) i) = some (labelLift a w t i) := by
  rw [labelLift, PathLift.extend_coe (reindexedLift a) ⟨w, hw⟩, reindexedLift_eval]
  have he := labelIndex_spec a pinnedLabel i h0 (hw.1 0)
  rw [← he]
  exact PathLift.lpath_carried ⟨w, hw⟩ _ t

/-- On the given carrier the whole reindexed lift recovers the configuration
at every time, with each occurrence counted once. -/
theorem labelLift_unlabel (a : AdmissibleLabel) {w : UPath} (hw : w ∈ WNE)
    (ha : w 0 ∈ a.good) (t : ℝ≥0) :
    Measure.sum (fun i => Measure.dirac (labelLift a w t i)) = (w t).toMeasure := by
  let J := fun i => labelIndex a pinnedLabel i (w 0)
  have hpin : w 0 ∈ pinnedLabel.good := hw.1 0
  have hbij : Bijective J := by
    refine ⟨?_, fun j => ⟨labelIndex pinnedLabel a j (w 0),
      labelIndex_inverse pinnedLabel a j hpin ha⟩⟩
    intro i j h
    have hi := labelIndex_inverse a pinnedLabel i ha hpin
    have hj := labelIndex_inverse a pinnedLabel j ha hpin
    rw [show labelIndex a pinnedLabel i (w 0) = labelIndex a pinnedLabel j (w 0) from h] at hi
    exact hi.symm.trans hj
  rw [labelLift, PathLift.extend_coe (reindexedLift a) ⟨w, hw⟩, ← PathLift.lpath_unlabel ⟨w, hw⟩ t]
  apply Measure.ext
  intro B hB
  rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  exact (Equiv.ofBijective J hbij).tsum_eq (fun j => Measure.dirac (PathLift.lpath ⟨w, hw⟩ t j) B)

theorem labelLift_track_eq (a b : AdmissibleLabel) {w : UPath} (hw : w ∈ WNE)
    (ha : w 0 ∈ a.good) (hb : w 0 ∈ b.good) (i : ℕ) :
    labelTrajectory i (labelLift a w) =
      labelTrajectory (labelIndex a b i (w 0)) (labelLift b w) := by
  ext t
  change labelLift a w t i = labelLift b w t (labelIndex a b i (w 0))
  have h₁ := labelLift_carried a hw ha i t
  have h₂ := labelLift_carried b hw hb (labelIndex a b i (w 0)) t
  rw [labelIndex_spec a b i ha hb] at h₂
  exact Option.some.inj (h₁.symm.trans h₂)

theorem labelLift_pinned : labelLift pinnedLabel = liftTotal := by
  classical
  funext w
  by_cases hw : w ∈ WNE
  · ext t i
    change labelLift pinnedLabel w t i = liftTotal w t i
    change labelLift pinnedLabel w t i = PathLift.extend PathLift.lpath w t i
    rw [labelLift, PathLift.extend_coe (reindexedLift pinnedLabel) ⟨w, hw⟩, reindexedLift_eval,
      PathLift.extend_coe PathLift.lpath ⟨w, hw⟩]
    have he := (labelIndex_eq_iff pinnedLabel pinnedLabel i i (hw.1 0) (hw.1 0)).2 rfl
    rw [he]
  · simp [labelLift, PathLift.extend, hw]

/-- The lifted rows keep the unmarked configuration as their index. -/
def unmarkedLabelRows (R : Kernel Conf UPath) (a : AdmissibleLabel) : Kernel Conf Labels :=
  R.map (labelLift a)

theorem unmarkedLabelRows_apply (R : Kernel Conf UPath) (a : AdmissibleLabel) (ξ : Conf) :
    unmarkedLabelRows R a ξ = (R ξ).map (labelLift a) :=
  Kernel.map_apply _ (measurable_labelLift a) _

private theorem ae_source_WNE_normal {R : Kernel Conf UPath} (hR : VanUpperAssoc R) :
    ∀ᵐ ξ ∂mu, ∀ᵐ w ∂(R ξ), w ∈ WNE ∧ w 0 = ξ := by
  let : IsMarkovKernel R := hR.1
  have hW := Measure.ae_ae_of_ae_bind R.aemeasurable
    ((measure_WNE_eq_one_iff_ae (mu.bind R)).mp (equilibrium_WNE hR))
  filter_upwards [hW, hR.2.1] with ξ hw hh
  filter_upwards [hw, hh] with w h₁ h₂
  exact ⟨h₁, h₂⟩

theorem ae_unmarkedLabelRows_start {R : Kernel Conf UPath} (hR : VanUpperAssoc R)
    (a : AdmissibleLabel) :
    ∀ᵐ ξ ∂mu, ∀ᵐ v ∂(unmarkedLabelRows R a ξ), eval0 v = a.label ξ := by
  filter_upwards [ae_source_WNE_normal hR, ae_iff.2 a.full] with ξ hξ ha
  rw [unmarkedLabelRows_apply]
  apply (ae_map_iff (measurable_labelLift a).aemeasurable
    (measurableSet_eq_fun measurable_eval0 measurable_const)).2
  filter_upwards [hξ] with w hw
  have hgood : w 0 ∈ a.good := hw.2.symm ▸ ha
  exact (eval0_labelLift a hw.1 hgood).trans (congrArg a.label hw.2)

/-- Equilibrium labelled law and its joint law with the time-zero label. -/
def relabelledLaw (R : Kernel Conf UPath) (a : AdmissibleLabel) : Measure Labels :=
  (mu.bind R).map (labelLift a)

/-- A regular conditional version of this particular lifted law. -/
def RelabelledVersions (R : Kernel Conf UPath) (a : AdmissibleLabel) (Q : Kernel Init Labels) : Prop :=
  IsMarkovKernel Q ∧
    (relabelledLaw R a).map (fun v => (eval0 v, v)) = (mu.map a.label) ⊗ₘ Q

private def decodedRows (R : Kernel Conf UPath) (a : AdmissibleLabel) : Kernel Init Labels :=
  (unmarkedLabelRows R a).comap (labelDecoder a) (measurable_labelDecoder a)

private instance unmarkedLabelRows_isMarkov (R : Kernel Conf UPath) [IsMarkovKernel R]
    (a : AdmissibleLabel) : IsMarkovKernel (unmarkedLabelRows R a) :=
  Kernel.IsMarkovKernel.map _ (measurable_labelLift a)

private instance decodedRows_isMarkov (R : Kernel Conf UPath) [IsMarkovKernel R]
    (a : AdmissibleLabel) : IsMarkovKernel (decodedRows R a) :=
  Kernel.IsMarkovKernel.comap _ _

private theorem decodedRows_label (R : Kernel Conf UPath) (a : AdmissibleLabel) {ξ : Conf}
    (hξ : ξ ∈ a.good) : decodedRows R a (a.label ξ) = unmarkedLabelRows R a ξ := by
  rw [decodedRows, Kernel.comap_apply, labelDecoder_label a hξ]

private theorem relabelledLaw_finite (R : Kernel Conf UPath) [IsMarkovKernel R]
    (a : AdmissibleLabel) : IsFiniteMeasure (relabelledLaw R a) := by
  unfold relabelledLaw
  infer_instance

private theorem decodedRows_version {R : Kernel Conf UPath} (hR : VanUpperAssoc R)
    (a : AdmissibleLabel) : RelabelledVersions R a (decodedRows R a) := by
  let : IsMarkovKernel R := hR.1
  let : IsFiniteMeasure (relabelledLaw R a) := relabelledLaw_finite R a
  refine ⟨inferInstance, ?_⟩
  apply Measure.ext_prod
  intro A B hA hB
  let C : Set Labels := eval0 ⁻¹' A ∩ B
  have hC : MeasurableSet C := (measurable_eval0 hA).inter hB
  have hpair : Measurable (fun v : Labels => (eval0 v, v)) :=
    measurable_eval0.prodMk measurable_id
  rw [Measure.map_apply hpair (hA.prod hB)]
  change relabelledLaw R a C = _
  rw [relabelledLaw, Measure.map_apply (measurable_labelLift a) hC,
    Measure.bind_apply (measurable_labelLift a hC) R.aemeasurable,
    Measure.compProd_apply_prod hA hB, ← lintegral_indicator hA,
    lintegral_map ((Kernel.measurable_coe (decodedRows R a) hB).indicator hA) a.measurable_label]
  apply lintegral_congr_ae
  filter_upwards [ae_unmarkedLabelRows_start hR a, ae_iff.2 a.full] with ξ hs hξ
  rw [← Measure.map_apply (measurable_labelLift a) hC, ← unmarkedLabelRows_apply]
  by_cases h : a.label ξ ∈ A
  · rw [indicator_of_mem h, decodedRows_label R a hξ]
    apply measure_congr
    filter_upwards [hs] with v hv
    simp [C, hv, h]
  · rw [indicator_of_notMem h, ← measure_empty (μ := unmarkedLabelRows R a ξ)]
    apply measure_congr
    filter_upwards [hs] with v hv
    simp [C, hv, h]

/-- The labelled starting marginal is the pushforward by the given enumeration. -/
theorem relabelledLaw_initial {R : Kernel Conf UPath} (hR : VanUpperAssoc R)
    (a : AdmissibleLabel) : (relabelledLaw R a).map eval0 = mu.map a.label := by
  let : IsMarkovKernel (decodedRows R a) := (decodedRows_version hR a).1
  have he := congrArg Measure.fst (decodedRows_version hR a).2
  have hpair : Measurable (fun v : Labels => (eval0 v, v)) :=
    measurable_eval0.prodMk measurable_id
  rw [Measure.fst_compProd, Measure.fst, Measure.map_map measurable_fst hpair] at he
  exact he

/-- Canonical conditional law of the reindexed path given its time-zero label. -/
def labelConditional (R : Kernel Conf UPath) (hR : IsMarkovKernel R) (a : AdmissibleLabel) :
    Kernel Init Labels := by
  let : IsMarkovKernel R := hR
  let : IsFiniteMeasure (relabelledLaw R a) := relabelledLaw_finite R a
  exact condDistrib (id : Labels → Labels) eval0 (relabelledLaw R a)

theorem labelConditional_version {R : Kernel Conf UPath} (hR : VanUpperAssoc R)
    (a : AdmissibleLabel) : RelabelledVersions R a (labelConditional R hR.1 a) := by
  let : IsMarkovKernel R := hR.1
  let : IsFiniteMeasure (relabelledLaw R a) := relabelledLaw_finite R a
  refine ⟨by unfold labelConditional; infer_instance, ?_⟩
  rw [← relabelledLaw_initial hR a]
  simpa only [labelConditional, id_eq] using
    (compProd_map_condDistrib (μ := relabelledLaw R a)
      measurable_eval0.aemeasurable aemeasurable_id).symm

/-- Any regular conditional version agrees with the full lifted row at almost every start. -/
theorem relabelledVersions_rows {R : Kernel Conf UPath} {a : AdmissibleLabel}
    {Q : Kernel Init Labels} (hR : VanUpperAssoc R) (hQ : RelabelledVersions R a Q) :
    ∀ᵐ ξ ∂mu, Q (a.label ξ) = (R ξ).map (labelLift a) := by
  let : IsMarkovKernel Q := hQ.1
  let : IsMarkovKernel (decodedRows R a) := (decodedRows_version hR a).1
  have he := Kernel.ae_eq_of_compProd_eq (hQ.2.symm.trans (decodedRows_version hR a).2)
  filter_upwards [ae_of_ae_map a.measurable_label.aemeasurable he, ae_iff.2 a.full] with ξ hξ ha
  exact hξ.trans ((decodedRows_label R a ha).trans (unmarkedLabelRows_apply R a ξ))

theorem labelConditional_rows {R : Kernel Conf UPath} (hR : VanUpperAssoc R)
    (a : AdmissibleLabel) :
    ∀ᵐ ξ ∂mu, labelConditional R hR.1 a (a.label ξ) = (R ξ).map (labelLift a) :=
  relabelledVersions_rows hR (labelConditional_version hR a)

theorem relabelledVersions_pinned (R : Kernel Conf UPath) (Q : Kernel Init Labels) :
    RelabelledVersions R pinnedLabel Q ↔ VanVersions R Q := by
  unfold RelabelledVersions VanVersions relabelledLaw VanLabelLaw
  rw [labelLift_pinned]
  rfl

/-- The joint version indexed by the unmarked time-zero configuration. -/
theorem unmarked_label_disintegration {R : Kernel Conf UPath} (hR : VanUpperAssoc R)
    (a : AdmissibleLabel) :
    (mu.bind R).map (fun w => (w 0, labelLift a w)) = mu ⊗ₘ unmarkedLabelRows R a := by
  let : IsMarkovKernel R := hR.1
  apply Measure.ext_prod
  intro A B hA hB
  let C : Set UPath := (fun w : UPath => w 0) ⁻¹' A ∩ labelLift a ⁻¹' B
  have h0 : Measurable (fun w : UPath => w 0) := ContinuousMap.measurable_eval _
  have hC : MeasurableSet C := (h0 hA).inter (measurable_labelLift a hB)
  rw [Measure.map_apply (h0.prodMk (measurable_labelLift a)) (hA.prod hB)]
  change (mu.bind R) C = _
  rw [Measure.bind_apply hC R.aemeasurable, Measure.compProd_apply_prod hA hB, ← lintegral_indicator hA]
  apply lintegral_congr_ae
  filter_upwards [hR.2.1] with ξ hξ
  by_cases h : ξ ∈ A
  · rw [indicator_of_mem h, unmarkedLabelRows_apply,
      Measure.map_apply (measurable_labelLift a) hB]
    apply measure_congr
    filter_upwards [hξ] with w hw
    simp [C, show w 0 = ξ from hw, h]
  · rw [indicator_of_notMem h, ← measure_empty (μ := R ξ)]
    apply measure_congr
    filter_upwards [hξ] with w hw
    simp [C, show w 0 = ξ from hw, h]

private theorem integral_labeled_test (R : Kernel Conf UPath) (a : AdmissibleLabel)
    (i : ℕ) (F : C(ℝ≥0, ℂ) →ᵇ ℝ) (ε : ℝ) (ξ : Conf) :
    (∫ v, F (rescale ε (labelTrajectory i v)) ∂(unmarkedLabelRows R a ξ)) =
      ∫ w, F (rescale ε (labelTrajectory i (labelLift a w))) ∂(R ξ) := by
  rw [unmarkedLabelRows_apply]
  have hm : Measurable (fun v => rescale ε (labelTrajectory i v)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact ((ContinuousMap.measurable_eval _).comp (measurable_labelTrajectory i)).const_smul ε
  exact integral_map (measurable_labelLift a).aemeasurable
    (F.continuous.measurable.comp hm).aestronglyMeasurable

theorem publishedCollapse_unmarkedRows_iff (R : Kernel Conf UPath) (a : AdmissibleLabel) :
    PublishedCollapse mu (unmarkedLabelRows R a) labelTrajectory ↔
      PublishedCollapse mu R (fun i => labelTrajectory i ∘ labelLift a) := by
  simp only [PublishedCollapse, Function.comp_apply, integral_labeled_test]

/-- Pull a labelled conditional law back to the unmarked starting measure and rows. -/
theorem publishedCollapse_relabelledVersion_iff_unmarked {R : Kernel Conf UPath}
    {a : AdmissibleLabel} {Q : Kernel Init Labels} (hR : VanUpperAssoc R)
    (hQ : RelabelledVersions R a Q) :
    PublishedCollapse (mu.map a.label) Q labelTrajectory ↔
      PublishedCollapse mu (unmarkedLabelRows R a) labelTrajectory := by
  have he : (⇑Q ∘ a.label) =ᵐ[mu] unmarkedLabelRows R a := by
    filter_upwards [relabelledVersions_rows hR hQ] with ξ hξ
    exact hξ.trans (unmarkedLabelRows_apply R a ξ).symm
  exact (publishedCollapse_map_iff mu a.measurable_label Q.aemeasurable
    measurable_labelTrajectory).trans (publishedCollapse_congr_rows he)

private theorem tendsto_labelIndex_tail (J : Conf → ℕ) (hJ : Measurable J) :
    Tendsto (fun m : ℕ => mu {ξ | m < J ξ}) atTop (𝓝 0) := by
  let s (m : ℕ) : Set Conf := {ξ | m < J ξ}
  have hm (m : ℕ) : MeasurableSet (s m) := measurableSet_lt measurable_const hJ
  have ha : Antitone s := fun _ _ h _ hx => h.trans_lt hx
  have hempty : (⋂ m, s m) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ξ hξ
    exact (lt_irrefl (J ξ)) ((mem_iInter.mp hξ) (J ξ))
  change Tendsto ((⇑mu) ∘ s) atTop (𝓝 0)
  simpa only [hempty, measure_empty] using
    (tendsto_measure_iInter_atTop (μ := mu) (fun m => (hm m).nullMeasurableSet) ha
      ⟨0, measure_ne_top _ _⟩)

/-- Changing the label on the chosen starting configuration costs only an
index tail and a finite sum of fixed-label test probabilities. -/
private theorem collapse_transfer_indices (R : Kernel Conf UPath)
    (X Y : ℕ → UPath → C(ℝ≥0, ℂ)) (J : ℕ → Conf → ℕ)
    (hJ : ∀ i, Measurable (J i))
    (hpath : ∀ i, ∀ᵐ ξ ∂mu, ∀ᵐ w ∂(R ξ), X i w = Y (J i ξ) w)
    (hY : PublishedCollapse mu R Y) :
    PublishedCollapse mu R X := by
  intro i F κ hκ
  change Tendsto (fun ε => mu (collapseBad R X i F κ ε)) (𝓝[>] 0) (𝓝 0)
  have hbound (m : ℕ) (ε : ℝ) :
      mu (collapseBad R X i F κ ε) ≤
        mu {ξ | m < J i ξ} + ∑ j ∈ Finset.range (m + 1), mu (collapseBad R Y j F κ ε) := by
    have hsub : ∀ᵐ ξ ∂mu, ξ ∈ collapseBad R X i F κ ε →
        ξ ∈ {ξ | m < J i ξ} ∪ ⋃ j ∈ Finset.range (m + 1), collapseBad R Y j F κ ε := by
      filter_upwards [hpath i] with ξ hw hξ
      by_cases hm : m < J i ξ
      · exact Or.inl hm
      · apply Or.inr
        have hj : J i ξ ∈ Finset.range (m + 1) := Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.le_of_not_gt hm))
        refine mem_iUnion.2 ⟨J i ξ, mem_iUnion.2 ⟨hj, ?_⟩⟩
        have he : (∫ w, F (rescale ε (X i w)) ∂(R ξ)) =
            ∫ w, F (rescale ε (Y (J i ξ) w)) ∂(R ξ) :=
          integral_congr_ae (hw.mono fun w h => congrArg (fun v => F (rescale ε v)) h)
        simpa only [collapseBad, mem_ofPred_eq, ← he] using hξ
    calc
      _ ≤ mu ({ξ | m < J i ξ} ∪ ⋃ j ∈ Finset.range (m + 1), collapseBad R Y j F κ ε) :=
        measure_mono_ae hsub
      _ ≤ _ := (measure_union_le _ _).trans
        (add_le_add_right (measure_biUnion_finset_le _ _) _)
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  obtain ⟨m, hm⟩ := (ENNReal.tendsto_nhds_zero.1 (tendsto_labelIndex_tail (J i) (hJ i))
    (δ / 2) (ENNReal.half_pos hδ.ne')).exists
  have hsum :
      Tendsto (fun ε => ∑ j ∈ Finset.range (m + 1), mu (collapseBad R Y j F κ ε))
        (𝓝[>] 0) (𝓝 0) := by
    have hfixed (j : ℕ) : Tendsto (fun ε => mu (collapseBad R Y j F κ ε)) (𝓝[>] 0) (𝓝 0) :=
      hY j F κ hκ
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (Finset.range (m + 1)) fun j _ => hfixed j)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hsum (δ / 2) (ENNReal.half_pos hδ.ne')] with ε hε
  exact (hbound m ε).trans ((add_le_add hm hε).trans_eq (ENNReal.add_halves δ))

private theorem publishedCollapse_unmarkedRows_of_relabel {R : Kernel Conf UPath}
    (hR : VanUpperAssoc R) (a b : AdmissibleLabel)
    (h : PublishedCollapse mu (unmarkedLabelRows R b) labelTrajectory) :
    PublishedCollapse mu (unmarkedLabelRows R a) labelTrajectory := by
  apply (publishedCollapse_unmarkedRows_iff R a).2
  refine collapse_transfer_indices R _ _ (labelIndex a b) (measurable_labelIndex a b) ?_
    ((publishedCollapse_unmarkedRows_iff R b).1 h)
  intro i
  filter_upwards [ae_source_WNE_normal hR, ae_iff.2 a.full, ae_iff.2 b.full] with ξ hw ha hb
  filter_upwards [hw] with w h
  simpa only [Function.comp_apply, h.2] using
    (labelLift_track_eq a b h.1 (h.2.symm ▸ ha) (h.2.symm ▸ hb) i)

/-- Relabelling leaves fixed-label collapse invariant under the unmarked start law. -/
theorem publishedCollapse_unmarkedRows_relabel_iff {R : Kernel Conf UPath}
    (hR : VanUpperAssoc R) (a b : AdmissibleLabel) :
    PublishedCollapse mu (unmarkedLabelRows R a) labelTrajectory ↔
      PublishedCollapse mu (unmarkedLabelRows R b) labelTrajectory :=
  ⟨publishedCollapse_unmarkedRows_of_relabel hR b a,
    publishedCollapse_unmarkedRows_of_relabel hR a b⟩

/-- The two labelled starting marginals and their respective conditional laws. -/
theorem publishedCollapse_relabel_iff {R : Kernel Conf UPath} (hR : VanUpperAssoc R)
    {a b : AdmissibleLabel} {Q Q' : Kernel Init Labels}
    (hQ : RelabelledVersions R a Q) (hQ' : RelabelledVersions R b Q') :
    PublishedCollapse (mu.map a.label) Q labelTrajectory ↔
      PublishedCollapse (mu.map b.label) Q' labelTrajectory :=
  (publishedCollapse_relabelledVersion_iff_unmarked hR hQ).trans
    ((publishedCollapse_unmarkedRows_relabel_iff hR a b).trans
      (publishedCollapse_relabelledVersion_iff_unmarked hR hQ').symm)

/-- Row agreement pulled back by the source label suffices even for a raw
attached version. The pushforward step constructs a Borel conull image. -/
theorem ae_attached_labelRows {R : Kernel Conf UPath} (hR : VanUpperAssoc R)
    (a : AdmissibleLabel) {q : Init → Measure Labels}
    (hAttach : ∀ᵐ ξ ∂mu, q (a.label ξ) = (R ξ).map (labelLift a)) :
    q =ᵐ[mu.map a.label] labelConditional R hR.1 a := by
  apply ae_rows_map_of_ae_comp_on a.measurable_label a.measurableSet_good a.full (labelEmbedding a)
  filter_upwards [hAttach, labelConditional_rows hR a] with ξ hq hc
  exact hq.trans hc.symm

theorem publishedCollapse_attached_iff_unmarked {R : Kernel Conf UPath} (hR : VanUpperAssoc R)
    (a : AdmissibleLabel) {q : Init → Measure Labels}
    (hAttach : ∀ᵐ ξ ∂mu, q (a.label ξ) = (R ξ).map (labelLift a)) :
    PublishedCollapse (mu.map a.label) q labelTrajectory ↔
      PublishedCollapse mu (unmarkedLabelRows R a) labelTrajectory :=
  (publishedCollapse_congr_rows (ae_attached_labelRows hR a hAttach)).trans
    (publishedCollapse_relabelledVersion_iff_unmarked hR (labelConditional_version hR a))

/-- OM-E interface for a supplied source label and an a.e. attached labelled law. -/
theorem publishedCollapse_pinned_iff_attached {R : Kernel Conf UPath} (hR : VanUpperAssoc R)
    {Q : Kernel Init Labels} (hQ : VanVersions R Q) (a : AdmissibleLabel)
    {q : Init → Measure Labels}
    (hAttach : ∀ᵐ ξ ∂mu, q (a.label ξ) = (R ξ).map (labelLift a)) :
    PublishedCollapse Labeling.labelledGin Q labelTrajectory ↔
      PublishedCollapse (mu.map a.label) q labelTrajectory := by
  have hstart : Labeling.labelledGin = mu.map pinnedLabel.label := rfl
  exact (publishedCollapse_congr_start hstart).trans
    ((publishedCollapse_relabelledVersion_iff_unmarked hR ((relabelledVersions_pinned R Q).2 hQ)).trans
      ((publishedCollapse_unmarkedRows_relabel_iff hR pinnedLabel a).trans
        (publishedCollapse_attached_iff_unmarked hR a hAttach).symm))

/-- Both published starting conventions for the pinned conditional version. -/
theorem publishedCollapse_pinnedVersion_iff_unmarked {R : Kernel Conf UPath}
    {Q : Kernel Init Labels} (hR : VanUpperAssoc R) (hQ : VanVersions R Q) :
    PublishedCollapse (mu.map ell) Q labelTrajectory ↔
      PublishedCollapse mu (fun ξ => (R ξ).map liftTotal) labelTrajectory := by
  have h := publishedCollapse_relabelledVersion_iff_unmarked hR
    ((relabelledVersions_pinned R Q).2 hQ)
  have he : (⇑(unmarkedLabelRows R pinnedLabel) : Conf → Measure Labels) =
      fun ξ => (R ξ).map liftTotal :=
    funext fun ξ => by rw [unmarkedLabelRows_apply, labelLift_pinned]
  rw [he] at h
  exact h

end Ginibre.OsadaMatch
