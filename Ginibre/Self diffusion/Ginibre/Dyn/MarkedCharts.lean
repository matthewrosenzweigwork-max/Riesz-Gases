import Ginibre.Dyn.KilledRows
import Ginibre.Dyn.TaggedFormCalculus
import Ginibre.Dyn.LocalTensorApprox
import Ginibre.Dyn.TagLift
import Ginibre.Dyn.CoupledCoordinates

/-! Occurrence coordinates on the closed isolation sheets of the unmarked form. -/

namespace Ginibre.Dyn.MarkedCharts

open Filter Function MeasureTheory ProbabilityTheory Set
open Ginibre.ConfSpace Ginibre.ConfSpace.Campbell Ginibre.Core Ginibre.Static
open Ginibre.Dyn.UnmarkedCore Ginibre.Dyn.TaggedCore GinibrePalm
open scoped ContDiff ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

/-- Reinsertion in laboratory coordinates. -/
def kappa (q : Lab) : Conf := GinInst.addDirac q.2 q.1

/-- Erase one occurrence of the specified position. -/
def atomLab (ξ : Conf) (x : ℂ) : Lab := (x, eraseAt ξ x)

theorem measurable_atomLab : Measurable (fun p : Conf × ℂ => atomLab p.1 p.2) :=
  measurable_snd.prodMk (measurable_eraseAt.comp measurable_swap)

theorem continuous_kappa : Continuous kappa := by
  apply continuous_iff_stat.mpr
  intro f
  have h (q : Lab) : (kappa q).stat f = q.2.stat f + f q.1 := by
    simp only [Conf.stat, kappa, GinInst.addDirac]
    rw [integral_add_measure (q.2.integrable f) (integrable_dirac (by simp)),
      integral_dirac]
  simp_rw [h]
  exact ((continuous_stat f).comp continuous_snd).add (f.continuous.comp continuous_fst)

theorem kappa_atomLab {ξ : Conf} {x : ℂ} (hx : 1 ≤ ξ.toMeasure {x}) :
    kappa (atomLab ξ x) = ξ :=
  Conf.ext (eraseAt_add ξ x hx).symm

open private erase_addDirac_self from Ginibre.Dyn.TagLift

@[simp] theorem atomLab_kappa (q : Lab) : atomLab (kappa q) q.1 = q := by
  simp [atomLab,kappa,erase_addDirac_self]

theorem measurable_kappa : Measurable kappa := continuous_kappa.measurable

/-- Marked counterpart of the closed allowed sheet in C3-P. -/
def labSheet (a : ℂ) (r R : ℝ) : Set Lab :=
  {q | q.1 ∈ Metric.closedBall a r ∧ q.2.toMeasure (Metric.ball a R) = 0}

theorem isClosed_labSheet (a : ℂ) (r R : ℝ) : IsClosed (labSheet a r R) := by
  have he : {ξ : Conf | ξ.toMeasure (Metric.ball a R) = 0} =
      {ξ : Conf | ξ.toMeasure (Metric.ball a R) ≤ 0} := by ext; exact eq_bot_iff
  have h : IsClosed {ξ : Conf | ξ.toMeasure (Metric.ball a R) ≤ 0} :=
    (lowerSemicontinuous_count_open Metric.isOpen_ball).isClosed_preimage 0
  exact (Metric.isClosed_closedBall.preimage continuous_fst).inter
    ((he.symm ▸ h).preimage continuous_snd)

private theorem one_le_singleton {ξ : Conf} {z : ℂ} (hz : 0 < ξ.toMeasure {z}) :
    1 ≤ ξ.toMeasure {z} := by
  rw [← mult_cast] at hz ⊢
  exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hz : 0 < mult ξ z)

private theorem atom_ae (ξ : Conf) : ∀ᵐ z ∂ξ.toMeasure, 1 ≤ ξ.toMeasure {z} :=
  (ae_iff.2 (measure_compl_atoms ξ)).mono fun _ hz => one_le_singleton hz

private theorem restrict_eq_dirac_of_counts (ξ : Conf) {A B : Set ℂ}
    (_hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    (ha : 1 ≤ ξ.toMeasure A) (hb : ξ.toMeasure B ≤ 1) :
    ∃ x ∈ A, 1 ≤ ξ.toMeasure {x} ∧ ξ.toMeasure.restrict B = Measure.dirac x := by
  have hn : ξ.toMeasure A ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha)
  have hap : ∃ x ∈ A, 1 ≤ ξ.toMeasure {x} := by
    by_contra! h
    have he : ∀ᵐ x ∂ξ.toMeasure, x ∉ A := (atom_ae ξ).mono fun x hx hxa => (h x hxa).not_ge hx
    exact hn (by simpa using ae_iff.mp he)
  obtain ⟨x,hx,hpos⟩ := hap
  refine ⟨x,hx,hpos,?_⟩
  have hle : Measure.dirac x ≤ ξ.toMeasure.restrict B := by
    calc
      Measure.dirac x = (Measure.dirac x).restrict B :=
        (by classical simp [restrict_dirac' hB, hAB hx])
      _ ≤ ξ.toMeasure.restrict B :=
        Measure.restrict_mono Set.Subset.rfl (CompactCaps.dirac_le_of_one_le_singleton ξ x hpos)
  apply le_antisymm _ hle
  refine Measure.le_iff.2 fun C hC => ?_
  by_cases hxC : x ∈ C
  · rw [Measure.dirac_apply' _ hC, indicator_of_mem hxC, Pi.one_apply]
    exact (measure_mono (Set.subset_univ _)).trans (by simpa using hb)
  · rw [Measure.dirac_apply' _ hC, indicator_of_notMem hxC]
    have he : ξ.toMeasure.restrict B {x} = 1 := by
      rw [Measure.restrict_apply (measurableSet_singleton x), inter_eq_left.2 (singleton_subset_iff.2 (hAB hx))]
      exact le_antisymm ((measure_mono (singleton_subset_iff.2 (hAB hx))).trans hb) hpos
    have hd : Disjoint C {x} := Set.disjoint_singleton_right.2 hxC
    have hsum : ξ.toMeasure.restrict B C + 1 ≤ 0 + 1 := by
      calc
        _ = ξ.toMeasure.restrict B (C ∪ {x}) := by rw [measure_union hd (measurableSet_singleton x), he]
        _ ≤ ξ.toMeasure.restrict B univ := measure_mono (subset_univ _)
        _ ≤ _ := by simpa using hb
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hsum

theorem kappa_mem_sheet {a : ℂ} {r R : ℝ} (hr : r < R) {q : Lab}
    (hq : q ∈ labSheet a r R) : kappa q ∈ KilledRows.isolationSheet a r R := by
  have hx := Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hq.1).trans_lt hr)
  change 1 ≤ (q.2.toMeasure + Measure.dirac q.1) (Metric.closedBall a r) ∧
    (q.2.toMeasure + Measure.dirac q.1) (Metric.ball a R) ≤ 1
  simp [Measure.add_apply, Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet,
    Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet, hq.1,hq.2,hx]

theorem exists_isolated_atom {a : ℂ} {r R : ℝ} (hr : r < R) {ξ : Conf}
    (hξ : ξ ∈ KilledRows.isolationSheet a r R) :
    ∃ x ∈ Metric.closedBall a r, 1 ≤ ξ.toMeasure {x} ∧
      ξ.toMeasure.restrict (Metric.ball a R) = Measure.dirac x :=
  restrict_eq_dirac_of_counts ξ Metric.isClosed_closedBall.measurableSet Metric.isOpen_ball.measurableSet
    (fun _ hx => Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt hr)) hξ.1 hξ.2

private theorem isolate_unique {a : ℂ} {r R : ℝ} (hr : r < R) {ξ : Conf}
    {x y : ℂ} (hx : ξ.toMeasure.restrict (Metric.ball a R) = Measure.dirac x)
    (hy : y ∈ Metric.closedBall a r) (hcount : 1 ≤ ξ.toMeasure {y}) : y = x := by
  have hyR := Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt hr)
  have he := congrArg (fun m : Measure ℂ => m {y}) hx
  rw [Measure.restrict_apply (measurableSet_singleton y), inter_eq_left.2 (singleton_subset_iff.2 hyR)] at he
  by_contra hne
  simp [Measure.dirac_apply', show x ≠ y from Ne.symm hne] at he
  rw [he] at hcount
  exact (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 0) hcount

/-- The single occurrence in the inner disk of the isolation sheet. -/
def isolatedAtom {a : ℂ} {r R : ℝ} (hr : r < R) (ξ : KilledRows.isolationSheet a r R) : ℂ :=
  Classical.choose (exists_isolated_atom hr ξ.property)

theorem isolatedAtom_spec {a : ℂ} {r R : ℝ} (hr : r < R)
    (ξ : KilledRows.isolationSheet a r R) :
    isolatedAtom hr ξ ∈ Metric.closedBall a r ∧ 1 ≤ ξ.val.toMeasure {isolatedAtom hr ξ} ∧
      ξ.val.toMeasure.restrict (Metric.ball a R) = Measure.dirac (isolatedAtom hr ξ) :=
  Classical.choose_spec (exists_isolated_atom hr ξ.property)

theorem continuous_isolatedAtom {a : ℂ} {r R : ℝ} (hr : r < R) :
    Continuous (isolatedAtom (a := a) hr) := by
  let K := KilledRows.isolationSheet a r R
  let A := Metric.closedBall a r
  let b : K → A := fun ξ => ⟨isolatedAtom hr ξ, (isolatedAtom_spec hr ξ).1⟩
  have : CompactSpace A := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hb : Continuous b := by
    apply continuous_of_isClosed_graph
    have he : b.graph =
        (fun p : K × A => (p.1.val, p.2.val)) ⁻¹'
          {p : Conf × ℂ | 1 ≤ p.1.toMeasure {p.2}} := by
      ext ⟨ξ,z⟩
      change b ξ = z ↔ 1 ≤ ξ.val.toMeasure {z.val}
      constructor
      · rintro rfl
        exact (isolatedAtom_spec hr ξ).2.1
      · intro hz
        exact Subtype.ext (isolate_unique hr (isolatedAtom_spec hr ξ).2.2 z.property hz).symm
    rw [he]
    exact (by simpa using AtomBranches.isClosed_singleton_ge 1 :
      IsClosed {p : Conf × ℂ | 1 ≤ p.1.toMeasure {p.2}}).preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk
       (continuous_subtype_val.comp continuous_snd))
  exact continuous_subtype_val.comp hb

/-- Reinsert and erase are inverse homeomorphisms on the closed sheets. -/
def sheetHomeomorph (a : ℂ) {r R : ℝ} (hr : r < R) :
    labSheet a r R ≃ₜ KilledRows.isolationSheet a r R where
  toFun q := ⟨kappa q, kappa_mem_sheet hr q.property⟩
  invFun ξ := ⟨atomLab ξ (isolatedAtom hr ξ), by
    have hx := isolatedAtom_spec hr ξ
    refine ⟨hx.1, ?_⟩
    have he := congrArg (fun m : Measure ℂ => m (Metric.ball a R))
      (eraseAt_add _ _ hx.2.1)
    have hxR := Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx.1).trans_lt hr)
    simp only [Measure.add_apply, Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
      hxR, indicator_of_mem, Pi.one_apply] at he
    have h : (eraseAt ξ (isolatedAtom hr ξ)).toMeasure (Metric.ball a R) + 1 ≤ 1 :=
      he.ge.trans ξ.property.2
    change (eraseAt ξ (isolatedAtom hr ξ)).toMeasure (Metric.ball a R) = 0
    exact le_antisymm ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp (by simpa only [zero_add] using h)) bot_le⟩
  left_inv q := by
    apply Subtype.ext
    change atomLab (kappa q) (isolatedAtom hr _) = q.val
    have hp : 1 ≤ (kappa q).toMeasure {q.val.1} := by
      change 1 ≤ (q.val.2.toMeasure + Measure.dirac q.val.1) {q.val.1}
      simp [Measure.add_apply]
    rw [← isolate_unique hr (isolatedAtom_spec hr ⟨kappa q,kappa_mem_sheet hr q.property⟩).2.2 q.property.1 hp]
    exact atomLab_kappa q
  right_inv ξ := Subtype.ext (kappa_atomLab (isolatedAtom_spec hr ξ).2.1)
  continuous_toFun := (continuous_kappa.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk (continuous_isolatedAtom hr)
    apply continuous_iff_stat.mpr
    intro f
    have he (ξ : KilledRows.isolationSheet a r R) :
        (eraseAt ξ (isolatedAtom hr ξ)).stat f = ξ.val.stat f - f (isolatedAtom hr ξ) := by
      have h := congrArg (fun m : Measure ℂ => ∫ z, f z ∂m)
        (eraseAt_add ξ (isolatedAtom hr ξ) (isolatedAtom_spec hr ξ).2.1)
      rw [integral_add_measure ((eraseAt ξ (isolatedAtom hr ξ)).integrable f)
        (integrable_dirac (by simp)), integral_dirac] at h
      exact eq_sub_of_add_eq h.symm
    simp_rw [he]
    exact ((continuous_stat f).comp continuous_subtype_val).sub (f.continuous.comp (continuous_isolatedAtom hr))

/-- One-mark Campbell identity with the actual full-to-marked map. -/
theorem lintegral_lab {f : Lab → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂Γ = ∫⁻ ξ, ∫⁻ x, f (atomLab ξ x) ∂ξ.toMeasure ∂mu := by
  have hm : Measurable (fun p : Conf × ℂ => f (atomLab p.1 p.2)) :=
    hf.comp measurable_atomLab
  rw [TagLift.lintegral_tag_reinsert hm]
  have h (x : ℂ) (η : Conf) : atomLab (GinInst.addDirac (shift x η) x) x = (x,shift x η) :=
    atomLab_kappa (x,shift x η)
  simp_rw [h]
  rw [← CoupledCoordinates.map_unrecentre, lintegral_map hf CoupledCoordinates.measurable_J]
  change ∫⁻ q, (f ∘ CoupledCoordinates.J) q ∂((CoupledCoordinates.tagMeasure).prod GinibrePalm.palmLaw) = _
  rw [lintegral_prod _ (hf.comp CoupledCoordinates.measurable_J).aemeasurable,
    CoupledCoordinates.tagMeasure, lintegral_smul_measure, smul_eq_mul]
  simp [CoupledCoordinates.J]

theorem gamma_eq_map_particle :
    Γ = (particleMeasure mu).map (fun p => atomLab p.1 p.2) := by
  ext s hs
  let f : Lab → ℝ≥0∞ := s.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hs
  calc
    Γ s = ∫⁻ q, f q ∂Γ := (lintegral_indicator_one hs).symm
    _ = ∫⁻ p, f (atomLab p.1 p.2) ∂particleMeasure mu :=
      by
        rw [lintegral_lab hf, particleMeasure,
          Measure.lintegral_compProd (f := fun p => f (atomLab p.1 p.2)) (hf.comp measurable_atomLab)]
        simp only [confKernel_apply]
    _ = ∫⁻ q, f q ∂(particleMeasure mu).map (fun p => atomLab p.1 p.2) :=
      (lintegral_map hf measurable_atomLab).symm
    _ = _ := lintegral_indicator_one hs

/-- An equilibrium a.e. property pulls back to every mark, in the Campbell a.e. sense. -/
theorem ae_reinsert {P : Conf → Prop} (hp : MeasurableSet {ξ | P ξ})
    (h : ∀ᵐ ξ ∂mu, P ξ) : ∀ᵐ q ∂Γ, P (kappa q) := by
  rw [gamma_eq_map_particle]
  apply (ae_map_iff (p := fun q => P (kappa q)) measurable_atomLab.aemeasurable (measurable_kappa hp)).2
  apply (Measure.ae_compProd_iff (p := fun z => P (kappa (atomLab z.1 z.2)))
    ((measurable_kappa.comp measurable_atomLab) hp)).2
  filter_upwards [h] with ξ hξ
  filter_upwards [atom_ae ξ] with x hx
  simpa only [kappa_atomLab hx] using hξ

private theorem labSheet_iff_tag {a : ℂ} {r R : ℝ} (hr : r < R)
    {ξ : Conf} {x : ℂ} (hx : 1 ≤ ξ.toMeasure {x}) :
    atomLab ξ x ∈ labSheet a r R ↔
      ξ ∈ KilledRows.isolationSheet a r R ∧ x ∈ Metric.closedBall a r := by
  constructor
  · intro h
    exact ⟨kappa_atomLab hx ▸ kappa_mem_sheet hr h,h.1⟩
  · rintro ⟨hξ,hxB⟩
    refine ⟨hxB,?_⟩
    have hxR := Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hxB).trans_lt hr)
    have h := congrArg (fun m : Measure ℂ => m (Metric.ball a R)) (eraseAt_add ξ x hx)
    rw [Measure.add_apply,Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
      indicator_of_mem hxR,Pi.one_apply] at h
    have h1 : (eraseAt ξ x).toMeasure (Metric.ball a R) + 1 ≤ 0 + 1 := by
      simpa only [← h, zero_add] using hξ.2
    exact le_antisymm ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp h1) bot_le

open Classical in
theorem lintegral_labSheet {a : ℂ} {r R : ℝ} (hr : r < R) {f : Lab → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ q in labSheet a r R, f q ∂Γ =
      ∫⁻ ξ, if hξ : ξ ∈ KilledRows.isolationSheet a r R
        then f ((sheetHomeomorph a hr).symm ⟨ξ,hξ⟩) else 0 ∂mu := by
  classical
  rw [← lintegral_indicator (isClosed_labSheet a r R).measurableSet,
    lintegral_lab (hf.indicator (isClosed_labSheet a r R).measurableSet)]
  apply lintegral_congr
  intro ξ
  split_ifs with hξ
  · let x := isolatedAtom hr ⟨ξ,hξ⟩
    have hs := isolatedAtom_spec hr ⟨ξ,hξ⟩
    calc
      _ = ∫⁻ y, (Metric.ball a R).indicator (fun z => f (atomLab ξ z)) y ∂ξ.toMeasure := by
        apply lintegral_congr_ae
        filter_upwards [atom_ae ξ] with y hy
        have he : y ∈ Metric.ball a R ↔ y ∈ Metric.closedBall a r := by
          refine ⟨fun h => ?_, fun h => Metric.mem_ball.mpr ((Metric.mem_closedBall.mp h).trans_lt hr)⟩
          have hm := congrArg (fun m : Measure ℂ => m {y}) hs.2.2
          rw [Measure.restrict_apply (measurableSet_singleton y),
            inter_eq_left.2 (singleton_subset_iff.2 h)] at hm
          by_cases hyx : y = x
          · simpa only [hyx] using hs.1
          have hz : (Measure.dirac x) {y} = 0 := by simp [Measure.dirac_apply',Ne.symm hyx]
          rw [hm,hz] at hy
          exact False.elim ((by norm_num : ¬ (1 : ℝ≥0∞) ≤ 0) hy)
        have hm : atomLab ξ y ∈ labSheet a r R ↔ y ∈ Metric.ball a R :=
          (labSheet_iff_tag hr hy).trans ((and_iff_right hξ).trans he.symm)
        by_cases h : y ∈ Metric.ball a R <;> simp [h, hm]
      _ = _ := by
        have hmeas : Measurable (fun y => f (atomLab ξ y)) :=
          hf.comp (measurable_atomLab.comp (measurable_const.prodMk measurable_id))
        rw [lintegral_indicator Metric.isOpen_ball.measurableSet, hs.2.2, lintegral_dirac' _ hmeas]
        rfl
  · apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [atom_ae ξ] with y hy
    have hh := (labSheet_iff_tag hr hy).not.mpr (not_and_of_not_left _ hξ)
    exact indicator_of_notMem hh _

theorem map_labSheet (a : ℂ) {r R : ℝ} (hr : r < R) :
    (Γ.restrict (labSheet a r R)).map kappa =
      mu.restrict (KilledRows.isolationSheet a r R) := by
  classical
  ext A hA
  let f : Conf → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hA
  calc
    _ = ∫⁻ ξ, f ξ ∂(Γ.restrict (labSheet a r R)).map kappa :=
      (lintegral_indicator_one hA).symm
    _ = ∫⁻ q in labSheet a r R, (f ∘ kappa) q ∂Γ := lintegral_map hf measurable_kappa
    _ = ∫⁻ ξ, (KilledRows.isolationSheet a r R).indicator f ξ ∂mu := by
      rw [lintegral_labSheet hr (hf.comp measurable_kappa)]
      apply lintegral_congr
      intro ξ
      by_cases hξ : ξ ∈ KilledRows.isolationSheet a r R
      · rw [dite_eq_left hξ, indicator_of_mem hξ]
        change f (kappa (atomLab ξ (isolatedAtom hr ⟨ξ,hξ⟩))) = f ξ
        rw [kappa_atomLab (isolatedAtom_spec hr ⟨ξ,hξ⟩).2.1]
      · rw [dite_eq_right hξ, indicator_of_notMem hξ]
    _ = ∫⁻ ξ in KilledRows.isolationSheet a r R, f ξ ∂mu :=
      lintegral_indicator (KilledRows.isClosed_isolationSheet a r R).measurableSet f
    _ = _ := lintegral_indicator_one hA

/-- Splitting the particle energy on a sheet retains every residual occurrence. -/
theorem lintegral_sheet_particles {a : ℂ} {r R : ℝ} (hr : r < R)
    {f : Conf × ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in Prod.fst ⁻¹' KilledRows.isolationSheet a r R, f p ∂particleMeasure mu) =
      (∫⁻ q in labSheet a r R, f (kappa q,q.1) ∂Γ) +
      (∫⁻ p in Prod.fst ⁻¹' labSheet a r R, f (kappa p.1,p.2) ∂Γsharp) := by
  classical
  let K := KilledRows.isolationSheet a r R
  let U := labSheet a r R
  have hK : MeasurableSet K := (KilledRows.isClosed_isolationSheet a r R).measurableSet
  have hU : MeasurableSet U := (isClosed_labSheet a r R).measurableSet
  let g (q : Lab) := ∫⁻ z, f (kappa q,z) ∂q.2.toMeasure
  have hf' : Measurable (fun p : PointedLab => f (kappa p.1,p.2)) :=
    hf.comp ((measurable_kappa.comp measurable_fst).prodMk measurable_snd)
  let κ : Kernel Lab ℂ := confKernel.comap Prod.snd measurable_snd
  have hg : Measurable g := by
    simpa only [g, κ, Kernel.comap_apply,confKernel_apply] using
      hf'.lintegral_kernel_prod_right' (κ := κ)
  have hs : (∫⁻ p in Prod.fst ⁻¹' U, f (kappa p.1,p.2) ∂Γsharp) = ∫⁻ q in U, g q ∂Γ := by
    rw [← lintegral_indicator (measurable_fst hU), ← lintegral_indicator hU]
    change (∫⁻ p, (Prod.fst ⁻¹' U).indicator (fun p : PointedLab => f (kappa p.1,p.2)) p
        ∂(Γ ⊗ₘ (confKernel.comap Prod.snd measurable_snd))) = _
    rw [Measure.lintegral_compProd (hf'.indicator (measurable_fst hU))]
    apply lintegral_congr
    intro q
    rw [Kernel.comap_apply,confKernel_apply]
    by_cases hq : q ∈ U <;> simp [hq, g]
  have htag : Measurable (fun q : Lab => f (kappa q,q.1)) :=
    hf.comp (measurable_kappa.prodMk measurable_fst)
  have hsum : Measurable (fun q : Lab => f (kappa q,q.1) + g q) := htag.add hg
  rw [hs, ← lintegral_add_left htag,lintegral_labSheet hr hsum]
  rw [← lintegral_indicator (measurable_fst hK), particleMeasure,
    Measure.lintegral_compProd (hf.indicator (measurable_fst hK))]
  apply lintegral_congr
  intro ξ
  rw [confKernel_apply]
  by_cases hξ : ξ ∈ K
  · rw [dite_eq_left hξ]
    have hi (z : ℂ) : (Prod.fst ⁻¹' K).indicator f (ξ,z) = f (ξ,z) :=
      indicator_of_mem (show (ξ,z) ∈ Prod.fst ⁻¹' K from hξ) f
    simp only [hi]
    let x := isolatedAtom hr ⟨ξ,hξ⟩
    have hx := (isolatedAtom_spec hr ⟨ξ,hξ⟩).2.1
    change _ = f (kappa (atomLab ξ x),x) + g (atomLab ξ x)
    rw [show g (atomLab ξ x) = ∫⁻ z, f (kappa (atomLab ξ x),z) ∂(eraseAt ξ x).toMeasure from rfl,
      kappa_atomLab hx]
    have he : ξ.toMeasure = (eraseAt ξ x).toMeasure + Measure.dirac x := eraseAt_add ξ x hx
    have hm : Measurable (fun y => f (ξ,y)) := hf.comp (measurable_const.prodMk measurable_id)
    exact (congrArg (fun m : Measure ℂ => ∫⁻ z, f (ξ,z) ∂m) he).trans
      (by rw [lintegral_add_measure, lintegral_dirac' _ hm,add_comm])
  · rw [dite_eq_right hξ]
    have hi (z : ℂ) : (Prod.fst ⁻¹' K).indicator f (ξ,z) = 0 :=
      indicator_of_notMem (show (ξ,z) ∉ Prod.fst ⁻¹' K from hξ) f
    simp only [hi,lintegral_zero]

/-- The two laboratory move directions use the same absolute slots as the unmarked graph. -/
theorem tagGrad_reinsert (f : Conf → ℝ) (q : Lab) :
    tagGrad (f ∘ kappa) q = particleGrad f (kappa q,q.1) := by
  unfold tagGrad particleGrad Kinematics.grad
  change _ = gradient (fun h => f (GinInst.addDirac (eraseAt (kappa q) q.1) (q.1 + h))) 0
  simp only [kappa, erase_addDirac_self, Function.comp_apply]

private theorem erase_reinsert_comm {q : Lab} {z : ℂ} (hz : 1 ≤ q.2.toMeasure {z}) :
    eraseAt (kappa q) z = kappa (q.1,eraseAt q.2 z) := by
  have h1 : 1 ≤ (kappa q).toMeasure {z} := by
    change 1 ≤ (q.2.toMeasure + Measure.dirac q.1) {z}
    exact hz.trans (Measure.le_add_right le_rfl _)
  apply Conf.ext
  apply (Measure.add_left_inj (Measure.dirac z) _ _).mp
  rw [← eraseAt_add _ _ h1]
  change q.2.toMeasure + Measure.dirac q.1 = ((eraseAt q.2 z).toMeasure + Measure.dirac q.1) + Measure.dirac z
  conv_lhs => rw [eraseAt_add _ _ hz]
  ac_rfl

theorem otherGrad_reinsert (f : Conf → ℝ) :
    ∀ᵐ p ∂Γsharp, otherGrad (f ∘ kappa) p = particleGrad f (kappa p.1,p.2) := by
  filter_upwards [MarkedWindowBounds.ae_residual_atom] with p hp
  unfold otherGrad particleGrad Kinematics.grad
  apply congrArg (fun g : ℂ → ℝ => gradient g 0)
  funext h
  change f (kappa (p.1.1, GinInst.addDirac (eraseAt p.1.2 p.2) (p.2 + h))) =
    f (GinInst.addDirac (eraseAt (kappa p.1) p.2) (p.2 + h))
  rw [erase_reinsert_comm hp]
  apply congrArg f
  apply Conf.ext
  change ((eraseAt p.1.2 p.2).toMeasure + Measure.dirac (p.2 + h)) + Measure.dirac p.1.1 =
    ((eraseAt p.1.2 p.2).toMeasure + Measure.dirac p.1.1) + Measure.dirac (p.2 + h)
  ac_rfl

section Pullback

/-- The raw localized laboratory pullback. -/
def pull (θ : Lab → ℝ) (u : Conf → ℝ) (q : Lab) : ℝ := θ q * u (kappa q)

theorem measurable_pull {θ : Lab → ℝ} {u : Conf → ℝ}
    (hθ : Measurable θ) (hu : Measurable u) : Measurable (pull θ u) :=
  hθ.mul (hu.comp measurable_kappa)

open private gradient_mul from Ginibre.Dyn.TaggedFormCalculus
open private hasGradientAt_move from Ginibre.Dyn.UnmarkedCore

theorem tagGrad_pull {θ : Lab → ℝ} (hθ : θ ∈ LabTensor)
    {u : Conf → ℝ} (hu : u ∈ Csector) (q : Lab) :
    tagGrad (pull θ u) q =
      u (kappa q) • tagGrad θ q + θ q • particleGrad u (kappa q, q.1) := by
  have hx : (fun h : ℂ => u (kappa (q.1+h,q.2))) =
      fun h => u (GinInst.kin.move (kappa q,q.1) h) := by
    funext h
    change u (GinInst.addDirac q.2 (q.1+h)) =
      u (GinInst.addDirac (eraseAt (GinInst.addDirac q.2 q.1) q.1) (q.1+h))
    rw [erase_addDirac_self]
  have hd : DifferentiableAt ℝ (fun h : ℂ => u (kappa (q.1+h,q.2))) 0 :=
    hx ▸ (hasGradientAt_move hu (kappa q,q.1)).differentiableAt
  have he := gradient_mul ((TaggedFormCalculus.labTensor_differentiable hθ).1 q) hd
  rw [add_comm]
  simpa only [pull, add_zero,tagGrad, hx,particleGrad,Kinematics.grad,Prod.eta] using he

theorem otherGrad_pull {θ : Lab → ℝ} (hθ : θ ∈ LabTensor)
    {u : Conf → ℝ} (hu : u ∈ Csector) :
    ∀ᵐ p ∂Γsharp, otherGrad (pull θ u) p =
      u (kappa p.1) • otherGrad θ p + θ p.1 • particleGrad u (kappa p.1,p.2) := by
  filter_upwards [MarkedWindowBounds.ae_residual_atom,MarkedWindowBounds.ae_move_zero_lab]
    with p hp h0
  have hx : (fun h : ℂ => u (kappa (p.1.1,GinInst.kin.move (p.1.2,p.2) h))) =
      fun h => u (GinInst.kin.move (kappa p.1,p.2) h) := by
    funext h
    change u (kappa (p.1.1, GinInst.addDirac (eraseAt p.1.2 p.2) (p.2 + h))) =
      u (GinInst.addDirac (eraseAt (kappa p.1) p.2) (p.2 + h))
    rw [erase_reinsert_comm hp]
    congr 1
    apply Conf.ext
    change ((eraseAt p.1.2 p.2).toMeasure + Measure.dirac (p.2 + h)) + Measure.dirac p.1.1 =
      ((eraseAt p.1.2 p.2).toMeasure + Measure.dirac p.1.1) + Measure.dirac (p.2 + h)
    ac_rfl
  have hd : DifferentiableAt ℝ
      (fun h : ℂ => u (kappa (p.1.1,GinInst.kin.move (p.1.2,p.2) h))) 0 :=
    hx ▸ (hasGradientAt_move hu (kappa p.1,p.2)).differentiableAt
  have he := gradient_mul ((TaggedFormCalculus.labTensor_differentiable hθ).2 p) hd
  simpa only [pull, h0, Prod.eta,otherGrad,hx,particleGrad,Kinematics.grad,add_comm] using he

/-- The local tensor approximation specialized to a gated reinstated configuration test. -/
theorem exists_pull_tensor (u : Conf → ℝ) (hu : u ∈ Csector)
    (c : Conf → ℝ) (hc : c ∈ Csector)
    (U : Set ℂ) (hU : IsOpen U) (β : ℂ → ℝ) (hβ : ContDiff ℝ ∞ β)
    (hβc : HasCompactSupport β) (hwindow : tsupport β ⊆ U)
    {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (K : ∀ i, Set (LocalTensorApprox.Chart (n i))) (hK : ∀ i, IsCompact (K i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F ∈ LabTensor, ∀ i, ∀ p ∈ K i,
      let target := fun q : LocalTensorApprox.Chart (n i) =>
        pull (fun w => β w.1 * c w.2) u (q.1,ofTuple q.2)
      let tensor := fun q : LocalTensorApprox.Chart (n i) => F (q.1,ofTuple q.2)
      dist (target p) (tensor p) < ε ∧
        ∀ d : LocalTensorApprox.Chart (n i), ‖d‖ ≤ 1 →
          dist (fderiv ℝ target p d) (fderiv ℝ tensor p d) < ε := by
  let H (x : ℂ) (ξ : Conf) := c ξ * u (kappa (x,ξ))
  have hloc : ∀ x ∈ U, Measurable (H x) ∧ ∃ S, IsLocal S (H x) := by
    obtain ⟨S,hS⟩ := hu.2.1
    obtain ⟨T,hT⟩ := hc.2.1
    refine fun x _ => ⟨hc.1.mul (hu.1.comp (measurable_kappa.comp
      (measurable_const.prodMk measurable_id))), ⟨max S T,?_⟩⟩
    intro ξ ζ h
    apply congrArg₂ (· * ·) (hT.mono (le_max_right _ _) ξ ζ h)
    apply hS
    have he : ξ.toMeasure.restrict (Metric.ball 0 S) = ζ.toMeasure.restrict (Metric.ball 0 S) := by
      have he' := congrArg (fun m : Measure ℂ => m.restrict (Metric.ball 0 S)) h
      simpa only [Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
        inter_eq_left.2 (Metric.ball_subset_ball (le_max_left S T))] using he'
    change (ξ.toMeasure + Measure.dirac x).restrict (Metric.ball 0 S) =
      (ζ.toMeasure + Measure.dirac x).restrict (Metric.ball 0 S)
    rw [Measure.restrict_add, Measure.restrict_add, he]
  have hsm (j : ℕ) : ContDiff ℝ ∞ (LocalTensorApprox.chartRep H j) := by
    have he (p : LocalTensorApprox.Chart j) : kappa (p.1,ofTuple p.2) = ofTuple (Fin.cons p.1 p.2) := by
      apply Conf.ext
      change (ofTuple p.2).toMeasure + Measure.dirac p.1 = (ofTuple (Fin.cons p.1 p.2)).toMeasure
      simp [ofTuple_toMeasure, Ginibre.Finite.conf, Fin.sum_univ_succ, add_comm]
    unfold LocalTensorApprox.chartRep
    simp only [H]
    simp_rw [he]
    refine ((hc.2.2 j).comp contDiff_snd).mul ((hu.2.2 (j+1)).comp ?_)
    refine contDiff_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using (contDiff_fst : ContDiff ℝ ∞ fun p : LocalTensorApprox.Chart j => p.1)
    · change ContDiff ℝ ∞ (fun p : LocalTensorApprox.Chart j => p.2 k)
      exact (contDiff_apply ℝ ℂ k).comp contDiff_snd
  obtain ⟨s,φ,_,hs,ha⟩ :=
    LocalTensorApprox.exists_local_tensor H U hU hloc hsm β hβ hβc hwindow n K hK hε
  let F : Lab → ℝ := ∑ y ∈ s, (fun p : Lab => φ y p.1 * H y p.2)
  refine ⟨F,Submodule.sum_mem _ (fun y hy => ?_),?_⟩
  · exact tensor_mem_LabTensor (hs y hy).1 (hs y hy).2.1 (hs y hy).2.2.2
  · intro i p hp
    have ht : (fun q : LocalTensorApprox.Chart (n i) =>
          pull (fun w : Lab => β w.1 * c w.2) u (q.1,ofTuple q.2)) =
        (fun q : LocalTensorApprox.Chart (n i) => β q.1 * LocalTensorApprox.chartRep H (n i) q) :=
      funext fun _ => mul_assoc _ _ _
    change (let target := fun q : LocalTensorApprox.Chart (n i) =>
        pull (fun w : Lab => β w.1 * c w.2) u (q.1,ofTuple q.2)
      let tensor := fun q : LocalTensorApprox.Chart (n i) => F (q.1,ofTuple q.2)
      dist (target p) (tensor p) < ε ∧ ∀ d, ‖d‖ ≤ 1 →
        dist (fderiv ℝ target p d) (fderiv ℝ tensor p d) < ε)
    rw [ht]
    simpa only [F,Finset.sum_apply] using ha i p hp

end Pullback

section Pushdown

/-- The raw occurrence pushdown. Applying it to a product with θ gives the raw Jθ. -/
def push (F : Lab → ℝ) (ξ : Conf) : ℝ :=
  ∫ x, F (atomLab ξ x) ∂ξ.toMeasure

theorem measurable_push {F : Lab → ℝ} (hF : Measurable F) : Measurable (push F) :=
  ((hF.comp measurable_atomLab).stronglyMeasurable.integral_kernel_prod_right'
    (κ := confKernel)).measurable

open private ofTuple_eq_addDirac integral_ofTuple from Ginibre.Dyn.TagLift

theorem push_ofTuple_succ (F : Lab → ℝ) {n : ℕ} (p : Fin (n+1) → ℂ) :
    push F (ofTuple p) = ∑ j, F (p j,ofTuple (p ∘ j.succAbove)) := by
  rw [push, integral_ofTuple]
  apply Finset.sum_congr rfl
  intro j _
  have he : eraseAt (ofTuple p) (p j) = ofTuple (p ∘ j.succAbove) := by
    rw [ofTuple_eq_addDirac p j,erase_addDirac_self]
  rw [atomLab,he]

private theorem eraseAt_restrict_congr {ξ ζ : Conf} {R : ℝ}
    (h : ξ.toMeasure.restrict (Metric.ball 0 R) = ζ.toMeasure.restrict (Metric.ball 0 R))
    {x : ℂ} (hx : x ∈ Metric.ball 0 R) :
    (eraseAt ξ x).toMeasure.restrict (Metric.ball 0 R) =
      (eraseAt ζ x).toMeasure.restrict (Metric.ball 0 R) := by
  have hpoint := congrArg (fun m : Measure ℂ => m {x}) h
  rw [Measure.restrict_apply (measurableSet_singleton x),Measure.restrict_apply (measurableSet_singleton x),
    inter_eq_left.2 (singleton_subset_iff.2 hx)] at hpoint
  apply Measure.ext
  intro B hB
  have he (S : Set ℂ) (hS : MeasurableSet S) : ξ.toMeasure (S ∩ Metric.ball 0 R) =
      ζ.toMeasure (S ∩ Metric.ball 0 R) := by
    simpa only [Measure.restrict_apply hS] using congrArg (fun m : Measure ℂ => m S) h
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB,
    eraseAt_apply _ _ (hB.inter Metric.isOpen_ball.measurableSet),
    eraseAt_apply _ _ (hB.inter Metric.isOpen_ball.measurableSet), hpoint, he B hB]

/-- Summing a raw laboratory tensor over occurrences is smooth in every full sector.
Repeated atom positions remain separate terms in the labelled chart. -/
theorem push_mem_Csector {F : Lab → ℝ} (hF : F ∈ LabTensor) : push F ∈ Csector := by
  refine ⟨measurable_push (measurable_of_mem_LabTensor hF), ?_, ?_⟩
  · obtain ⟨A,hA,hzero,j,hj⟩ := TaggedCutoff.labTensor_window hF
    obtain ⟨r,hr⟩ := hA.isBounded.subset_ball (0 : ℂ)
    let R := max r ((j : ℝ) + 1)
    have hAR : A ⊆ Metric.ball 0 R := hr.trans (Metric.ball_subset_ball (le_max_left _ _))
    refine ⟨R, fun ξ ζ h => ?_⟩
    have hz (η : Conf) : ∀ᵐ z ∂η.toMeasure, z ∉ Metric.ball 0 R → F (atomLab η z) = 0 :=
      ae_of_all _ fun z hz => hzero _ (fun h => hz (hAR h))
    unfold push
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (hz ξ),
      ← setIntegral_eq_integral_of_ae_compl_eq_zero (hz ζ),h]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    exact (hj z).mono (le_max_right _ _) _ _ (eraseAt_restrict_congr h hz)
  · intro n
    cases n with
    | zero =>
        have h : (fun x : Fin 0 → ℂ => push F (ofTuple x)) = fun _ => (0 : ℝ) := by
          funext x
          rw [push,integral_ofTuple]
          simp
        rw [h]
        exact contDiff_const
    | succ n =>
        simp_rw [push_ofTuple_succ]
        refine ContDiff.sum fun j _ => ?_
        have he (p : Fin (n+1) → ℂ) :
            F (p j,ofTuple (p ∘ j.succAbove)) = labChart F (ofTuple (0 : Fin 0 → ℂ))
              (Fin.cons (p j) (p ∘ j.succAbove)) := by
          change _ = F (_,Dict.addConf _ _)
          congr 1
          apply Prod.ext
          · rfl
          · change ofTuple (p ∘ j.succAbove) =
              Dict.addConf (ofTuple (0 : Fin 0 → ℂ)) (ofTuple (p ∘ j.succAbove))
            apply Conf.ext
            simp [Dict.addConf_toMeasure,ofTuple_toMeasure,Ginibre.Finite.conf]
        simp_rw [he]
        apply (contDiff_labChart hF _).comp
        refine contDiff_pi.2 fun l => ?_
        refine Fin.cases ?_ (fun k => ?_) l
        · simpa using contDiff_apply ℝ ℂ j
        · simpa using contDiff_apply ℝ ℂ (j.succAbove k)

theorem localized_push_mem_Csector {θ F : Lab → ℝ}
    (hθ : θ ∈ LabTensor) (hF : F ∈ LabTensor) :
    push (θ * F) ∈ Csector := push_mem_Csector (TaggedFormCalculus.mul_mem_LabTensor hθ hF)

open private integrable_conf_of_bounded_support from Ginibre.Dyn.TagLift

theorem particleGrad_push {F : Lab → ℝ} (hF : F ∈ LabTensor)
    {ξ : Conf} {z : ℂ} (hz : 1 ≤ ξ.toMeasure {z}) :
    particleGrad (push F) (ξ,z) =
      tagGrad F (atomLab ξ z) +
      ∫ x, otherGrad F (atomLab ξ x,z) ∂(eraseAt ξ z).toMeasure := by
  classical
  let η := eraseAt ξ z
  obtain ⟨A,hA,hzero,_,_⟩ := TaggedCutoff.labTensor_window hF
  obtain ⟨R,hR⟩ := hA.isBounded.subset_ball (0 : ℂ)
  let g (h x : ℂ) := F (x,GinInst.addDirac (eraseAt η x) (z+h))
  let G (x : ℂ) := otherGrad F (atomLab ξ x,z)
  have hgs (h x : ℂ) (hx : x ∉ Metric.ball 0 R) : g h x = 0 :=
    hzero _ (fun h => hx (hR h))
  have hGs (x : ℂ) (hx : x ∉ Metric.ball 0 R) : G x = 0 := by
    have he : (fun h : ℂ => F (x,GinInst.kin.move (eraseAt ξ x,z) h)) = fun _ => 0 :=
      funext fun h => hzero _ (fun h => hx (hR h))
    change gradient (fun h : ℂ => F (x,GinInst.kin.move (eraseAt ξ x,z) h)) 0 = 0
    rw [he,gradient_fun_const]
  have hcomm {x : ℂ} (hx : 1 ≤ η.toMeasure {x}) (h : ℂ) :
      eraseAt (GinInst.addDirac η (z+h)) x = GinInst.addDirac (eraseAt η x) (z+h) :=
    erase_reinsert_comm (q := (z+h,η)) hx
  have hξ : GinInst.addDirac η z = ξ := kappa_atomLab hz
  have hmove (h : ℂ) : push F (GinInst.kin.move (ξ,z) h) =
      F (z+h,η) + ∫ x, g h x ∂η.toMeasure := by
    let ζ := GinInst.addDirac η (z+h)
    change (∫ x, F (atomLab ζ x) ∂(η.toMeasure + Measure.dirac (z+h))) = _
    have hib : Integrable (fun x => F (atomLab ζ x)) η.toMeasure :=
      integrable_conf_of_bounded_support η _ R fun x hx => hzero _ (fun h => hx (hR h))
    rw [integral_add_measure hib (integrable_dirac (by simp)),integral_dirac,add_comm]
    have he : atomLab ζ (z+h) = (z+h,η) := atomLab_kappa (z+h,η)
    rw [he]
    congr 1
    apply integral_congr_ae
    filter_upwards [atom_ae η] with x hx
    change F (x,eraseAt ζ x) = _
    exact congrArg (fun ζ => F (x,ζ)) (hcomm hx h)
  obtain ⟨n,w,hw⟩ := Ginibre.Core.exists_tuple_restrict η 0 R
  have hsum (h : ℂ) : (∫ x, g h x ∂η.toMeasure) = ∑ i, g h (w i) := by
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ (hgs h))]
    rw [hw]
    exact integral_ofTuple (g h) w
  have hsum' : (∫ x, G x ∂η.toMeasure) = ∑ i, G (w i) := by
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ hGs)]
    rw [hw]
    exact integral_ofTuple G w
  have hocc (i : Fin n) : 1 ≤ η.toMeasure {w i} := by
    have hle : 1 ≤ (ofTuple w).toMeasure {w i} := by
      rw [ofTuple_toMeasure,Ginibre.Finite.conf]
      exact (by simp : 1 ≤ (Measure.dirac (w i)) {w i}).trans
        (Measure.le_iff'.mp (Finset.single_le_sum (f := fun i => Measure.dirac (w i))
          (fun _ _ => bot_le) (Finset.mem_univ i)) _)
    exact hle.trans (by rw [ofTuple_toMeasure,← hw]; exact Measure.restrict_le_self _)
  have hvec (i : Fin n) : (fun h => g h (w i)) =
      (fun h => F ((atomLab ξ (w i)).1,
        GinInst.kin.move ((atomLab ξ (w i)).2,z) h)) := by
    funext h
    change F (w i,GinInst.addDirac (eraseAt η (w i)) (z+h)) =
      F (w i,GinInst.addDirac (eraseAt (eraseAt ξ (w i)) z) (z+h))
    have he : eraseAt ξ (w i) = GinInst.addDirac (eraseAt η (w i)) z := by
      calc
        _ = eraseAt (GinInst.addDirac η (z+0)) (w i) := by rw [add_zero,hξ]
        _ = _ := by simpa only [add_zero] using hcomm (hocc i) 0
    rw [he,erase_addDirac_self]
  have htag : HasGradientAt (fun h : ℂ => F (z+h,η)) (tagGrad F (atomLab ξ z)) 0 :=
    ((TaggedFormCalculus.labTensor_differentiable hF).1 (atomLab ξ z)).hasGradientAt
  have hother (i : Fin n) : HasGradientAt (fun h => g h (w i)) (G (w i)) 0 := by
    rw [hvec]
    exact ((TaggedFormCalculus.labTensor_differentiable hF).2 (atomLab ξ (w i),z)).hasGradientAt
  have hs : HasGradientAt (fun h => ∑ i, g h (w i)) (∑ i, G (w i)) 0 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simp only [map_sum]
    exact HasFDerivAt.fun_sum (fun i _ => hasGradientAt_iff_hasFDerivAt.mp (hother i))
  rw [hsum']
  exact (show HasGradientAt (fun h => push F (GinInst.kin.move (ξ,z) h)) _ 0 by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    have ha := (hasGradientAt_iff_hasFDerivAt.mp htag).add (hasGradientAt_iff_hasFDerivAt.mp hs)
    convert ha using 1
    funext h
    exact (hmove h).trans (congrArg (F (z+h,η) + ·) (hsum h))).gradient

/-- Product rule inside the occurrence sum, including the contribution of the
slot that is itself the tag. -/
theorem particleGrad_localized_push {θ F : Lab → ℝ}
    (hθ : θ ∈ LabTensor) (hF : F ∈ LabTensor)
    {ξ : Conf} {z : ℂ} (hz : 1 ≤ ξ.toMeasure {z}) :
    particleGrad (push (θ * F)) (ξ,z) =
      (F (atomLab ξ z) • tagGrad θ (atomLab ξ z) +
        θ (atomLab ξ z) • tagGrad F (atomLab ξ z)) +
      ∫ x, otherGrad (θ * F) (atomLab ξ x,z) ∂(eraseAt ξ z).toMeasure := by
  rw [particleGrad_push (TaggedFormCalculus.mul_mem_LabTensor hθ hF) hz,
    TaggedFormCalculus.tagGrad_mul hθ hF,add_comm (θ _ • _) (F _ • _)]

end Pushdown

section Capacity

open Ginibre.Dirichlet

/-- Localized outer capacity comparison from admissibility on open sets.
The input estimate is on form norms, while the conclusion holds on arbitrary subsets. -/
theorem cap_localized_of_admissible
    {X Y D E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {m : Measure X} {n : Measure Y}
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : ClosedForm (Lp ℝ 2 m) D) (G : ClosedForm (Lp ℝ 2 n) E)
    (f : Y → X) {V : Set Y} (hV : IsOpen V) (hf : ContinuousOn f V)
    (T : D → E) {C : ℝ} (hC : 0 < C) (hb : ∀ u, ‖T u‖ ^ 2 ≤ C * ‖u‖ ^ 2)
    (hadm : ∀ O : Set X, IsOpen O → ∀ u ∈ F.admissible O,
      T u ∈ G.admissible (V ∩ f ⁻¹' O))
    (A : Set X) : G.cap (V ∩ f ⁻¹' A) ≤ ENNReal.ofReal C * F.cap A := by
  have hp : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  unfold ClosedForm.cap
  rw [ENNReal.mul_iInf_of_ne hp ENNReal.ofReal_ne_top]
  apply le_iInf
  intro O
  rw [ClosedForm.capOpen,ENNReal.mul_iInf_of_ne hp ENNReal.ofReal_ne_top]
  apply le_iInf
  intro u
  have h := G.cap_le_capOpen (hf.isOpen_inter_preimage hV O.property.1)
    (inter_subset_inter_right V (preimage_mono O.property.2))
  exact h.trans ((G.capOpen_le (hadm O O.property.1 u u.property)).trans (by
    rw [← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (hb _)))

/-- A checked pullback operator with a unit plateau supplies precisely the local bound
used for whole-fibre polarity. -/
theorem cap_lab_pull_of_map
    {V : Set Lab} (hV : IsOpen V) (θ : Lab → ℝ)
    (hone : EqOn θ 1 V)
    (L : UnmarkedForm.FormSpace →L[ℝ] TaggedForm.FormSpace)
    (hL : ∀ u, (⇑(TaggedForm.i (L u))) =ᵐ[Γ] pull θ (UnmarkedForm.i u))
    {C : ℝ} (hC : 0 < C) (hb : ∀ u, ‖L u‖ ^ 2 ≤ C * ‖u‖ ^ 2)
    (A : Set Conf) :
    TaggedForm.markedForm.cap (V ∩ kappa ⁻¹' A) ≤ ENNReal.ofReal C * GinForm.ginForm.cap A := by
  apply cap_localized_of_admissible GinForm.ginForm TaggedForm.markedForm kappa
    hV continuous_kappa.continuousOn L hC hb _ A
  intro O hO u hu
  have he : GinForm.ginForm.incl = UnmarkedForm.i := rfl
  have hm : TaggedForm.markedForm.incl = TaggedForm.i := rfl
  change ∀ᵐ x ∂mu, x ∈ O → 1 ≤ GinForm.ginForm.incl u x at hu
  rw [he] at hu
  have hp : MeasurableSet {x | x ∈ O → 1 ≤ UnmarkedForm.i u x} :=
    (hO.measurableSet.imp (measurableSet_le measurable_const
      (Lp.stronglyMeasurable (UnmarkedForm.i u)).measurable))
  change ∀ᵐ q ∂Γ, q ∈ V ∩ kappa ⁻¹' O → 1 ≤ TaggedForm.markedForm.incl (L u) q
  rw [hm]
  filter_upwards [hL u,ae_reinsert hp hu] with q hq hq' hmem
  rw [hq,pull,show θ q = 1 from hone hmem.1,one_mul]
  exact hq' hmem.2

/-- Countable plateau estimates imply full marked polarity, without measurability of A. -/
theorem cap_lab_preimage_eq_zero_of_cover {A : Set Conf} (hA : GinForm.ginForm.cap A = 0)
    (V : ℕ → Set Lab) (hcover : ⋃ n, V n = univ)
    (C : ℕ → ℝ≥0∞) (hV : ∀ n,
      TaggedForm.markedForm.cap (V n ∩ kappa ⁻¹' A) ≤ C n * GinForm.ginForm.cap A) :
    TaggedForm.markedForm.cap (kappa ⁻¹' A) = 0 := by
  have h : (⋃ n, V n ∩ kappa ⁻¹' A) = kappa ⁻¹' A := by
    rw [← iUnion_inter, hcover, univ_inter]
  have hc (n : ℕ) : TaggedForm.markedForm.cap (V n ∩ kappa ⁻¹' A) = 0 := by
    refine le_antisymm ?_ (by positivity)
    simpa only [hA,mul_zero] using hV n
  refine le_antisymm ?_ (by positivity)
  rw [← h]
  simpa only [hc,tsum_zero] using TaggedForm.markedForm.cap_iUnion_le
    TaggedFormCalculus.markedForm_isDirichlet (fun n => V n ∩ kappa ⁻¹' A)

open Classical in
/-- A total Borel inverse used only on the unmarked sheet. -/
def sheetInverse (a : ℂ) {r R : ℝ} (hr : r < R) (ξ : Conf) : Lab :=
  if h : ξ ∈ KilledRows.isolationSheet a r R then
    (sheetHomeomorph a hr).symm ⟨ξ,h⟩ else (0,ξ)

theorem sheetInverse_of_mem {a : ℂ} {r R : ℝ} (hr : r < R) {ξ : Conf}
    (hx : ξ ∈ KilledRows.isolationSheet a r R) :
    sheetInverse a hr ξ = ((sheetHomeomorph a hr).symm ⟨ξ,hx⟩).val := by
  classical
  simp only [sheetInverse,dite_eq_left hx]

theorem sheetInverse_kappa {a : ℂ} {r R : ℝ} (hr : r < R) {q : Lab}
    (hq : q ∈ labSheet a r R) : sheetInverse a hr (kappa q) = q := by
  rw [sheetInverse_of_mem hr (kappa_mem_sheet hr hq)]
  exact congrArg Subtype.val ((sheetHomeomorph a hr).symm_apply_apply ⟨q,hq⟩)

theorem continuousOn_sheetInverse (a : ℂ) {r R : ℝ} (hr : r < R) :
    ContinuousOn (sheetInverse a hr) (KilledRows.isolationSheet a r R) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : Set.domRestrict (KilledRows.isolationSheet a r R) (sheetInverse a hr) =
      Subtype.val ∘ (sheetHomeomorph a hr).symm := by
    funext ξ
    exact sheetInverse_of_mem hr ξ.property
  rw [h]
  exact continuous_subtype_val.comp (sheetHomeomorph a hr).continuous_invFun

theorem measurable_sheetInverse (a : ℂ) {r R : ℝ} (hr : r < R) : Measurable (sheetInverse a hr) := by
  apply measurable_of_restrict_of_restrict_compl (KilledRows.isClosed_isolationSheet a r R).measurableSet <;> first
  | exact ((continuousOn_iff_continuous_domRestrict.mp (continuousOn_sheetInverse a hr))).measurable
  | have h : Set.domRestrict (KilledRows.isolationSheet a r R)ᶜ (sheetInverse a hr) =
        fun ξ : ↥(KilledRows.isolationSheet a r R)ᶜ => ((0 : ℂ), ξ.val) := by
      funext ξ
      classical
      simp [Set.domRestrict, sheetInverse, show ξ.val ∉ KilledRows.isolationSheet a r R from ξ.property]
    rw [h]
    exact measurable_const.prodMk measurable_subtype_coe

theorem map_sheetInverse (a : ℂ) {r R : ℝ} (hr : r < R) :
    (mu.restrict (KilledRows.isolationSheet a r R)).map (sheetInverse a hr) =
      Γ.restrict (labSheet a r R) := by
  rw [← map_labSheet a hr, Measure.map_map (measurable_sheetInverse a hr) measurable_kappa]
  calc
    _ = (Γ.restrict (labSheet a r R)).map id := ?_
    _ = _ := Measure.map_id
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (isClosed_labSheet a r R).measurableSet] with q hq
  exact sheetInverse_kappa hr hq

/-- The reverse outer-capacity comparison uses the chart inverse only on its open plateau. -/
theorem cap_sheet_inverse_of_map {a : ℂ} {r R : ℝ} (hr : r < R)
    {V : Set Conf} (hV : IsOpen V) (hVK : V ⊆ KilledRows.isolationSheet a r R)
    (J : TaggedForm.FormSpace →L[ℝ] UnmarkedForm.FormSpace)
    (hJ : ∀ u, ∀ᵐ ξ ∂mu.restrict (KilledRows.isolationSheet a r R), ξ ∈ V →
      UnmarkedForm.i (J u) ξ = TaggedForm.i u (sheetInverse a hr ξ))
    {C : ℝ} (hC : 0 < C) (hb : ∀ u, ‖J u‖ ^ 2 ≤ C * ‖u‖ ^ 2)
    (A : Set Lab) :
    GinForm.ginForm.cap (V ∩ sheetInverse a hr ⁻¹' A) ≤
      ENNReal.ofReal C * TaggedForm.markedForm.cap A := by
  apply cap_localized_of_admissible TaggedForm.markedForm GinForm.ginForm (sheetInverse a hr) hV
    ((continuousOn_sheetInverse a hr).mono hVK) J hC hb _ A
  intro O hO u hu
  change ∀ᵐ q ∂Γ, q ∈ O → 1 ≤ TaggedForm.i u q at hu
  have hq : MeasurableSet {q | q ∈ O → 1 ≤ TaggedForm.i u q} :=
    hO.measurableSet.imp (measurableSet_le measurable_const (Lp.stronglyMeasurable (TaggedForm.i u)).measurable)
  have hm : ∀ᵐ q ∂Γ.restrict (labSheet a r R), q ∈ O → 1 ≤ TaggedForm.i u q :=
    ae_restrict_of_ae hu
  rw [← map_sheetInverse a hr] at hm
  have hk : ∀ᵐ ξ ∂mu.restrict (KilledRows.isolationSheet a r R),
      sheetInverse a hr ξ ∈ O → 1 ≤ TaggedForm.i u (sheetInverse a hr ξ) :=
    (ae_map_iff (measurable_sheetInverse a hr).aemeasurable hq).1 hm
  change ∀ᵐ ξ ∂mu, ξ ∈ V ∩ sheetInverse a hr ⁻¹' O → 1 ≤ UnmarkedForm.i (J u) ξ
  have hh : ∀ᵐ ξ ∂mu.restrict (KilledRows.isolationSheet a r R),
      ξ ∈ V ∩ sheetInverse a hr ⁻¹' O → 1 ≤ UnmarkedForm.i (J u) ξ := by
    filter_upwards [hJ u,hk] with ξ hJξ hbase hξ
    exact (hJξ hξ.1).symm ▸ hbase hξ.2
  filter_upwards [(ae_restrict_iff' (KilledRows.isClosed_isolationSheet a r R).measurableSet).1 hh]
    with ξ hξ hmem
  exact hξ (hVK hmem.1) hmem

end Capacity

/-- The exact value-space isometry for the two restricted measures. -/
def sheetValueIso (a : ℂ) {r R : ℝ} (hr : r < R) :
    KilledRows.SheetL2 (KilledRows.isolationSheet a r R) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (Γ.restrict (labSheet a r R)) := by
  let K := KilledRows.isolationSheet a r R
  let U := labSheet a r R
  let hκ : MeasurePreserving kappa (Γ.restrict U) (mu.restrict K) :=
    ⟨measurable_kappa,map_labSheet a hr⟩
  let hι : MeasurePreserving (sheetInverse a hr) (mu.restrict K) (Γ.restrict U) :=
    ⟨measurable_sheetInverse a hr,map_sheetInverse a hr⟩
  refine LinearIsometryEquiv.ofLinearIsometry (Lp.compMeasurePreservingₗᵢ ℝ kappa hκ)
    (Lp.compMeasurePreservingₗ ℝ (sheetInverse a hr) hι) ?_ ?_
  · ext1 v
    change Lp.compMeasurePreserving kappa hκ
      (Lp.compMeasurePreserving (sheetInverse a hr) hι v) = v
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving (sheetInverse a hr) hι v) hκ,
      hκ.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v hι),
      ae_restrict_mem (isClosed_labSheet a r R).measurableSet] with q h₁ h₂ hq
    exact h₁.trans (h₂.trans (congrArg (fun y => v y) (sheetInverse_kappa hr hq)))
  · ext1 v
    change Lp.compMeasurePreserving (sheetInverse a hr) hι (Lp.compMeasurePreserving kappa hκ v) = v
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving kappa hκ v) hι,
      hι.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v hκ),
      ae_restrict_mem (KilledRows.isClosed_isolationSheet a r R).measurableSet] with ξ h₁ h₂ hξ
    have he : kappa (sheetInverse a hr ξ) = ξ := by
      rw [sheetInverse_of_mem hr hξ]
      exact congrArg Subtype.val ((sheetHomeomorph a hr).apply_symm_apply ⟨ξ,hξ⟩)
    exact h₁.trans (h₂.trans (congrArg (fun y => v y) he))

theorem sheetValueIso_ae (a : ℂ) {r R : ℝ} (hr : r < R)
    (v : KilledRows.SheetL2 (KilledRows.isolationSheet a r R)) :
    (⇑(sheetValueIso a hr v)) =ᵐ[Γ.restrict (labSheet a r R)] (⇑v ∘ kappa) :=
  Lp.coeFn_compMeasurePreserving v ⟨measurable_kappa,map_labSheet a hr⟩

/-- Chart pushdown of a function supported on one marked sheet. -/
theorem push_eq_sheetInverse {a : ℂ} {r R : ℝ} (hr : r < R)
    {F : Lab → ℝ} (hF : Measurable F) (hsupp : ∀ q ∉ labSheet a r R, F q = 0)
    {ξ : Conf} (hξ : ξ ∈ KilledRows.isolationSheet a r R) :
    push F ξ = F (sheetInverse a hr ξ) := by
  have hx := isolatedAtom_spec hr ⟨ξ,hξ⟩
  let x := isolatedAtom hr ⟨ξ,hξ⟩
  unfold push
  have he : ∀ᵐ z ∂ξ.toMeasure, z ∉ Metric.ball a R → F (atomLab ξ z) = 0 := by
    filter_upwards [atom_ae ξ] with z hz hnot
    apply hsupp
    intro hmem
    exact hnot (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hmem.1).trans_lt hr))
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero he, hx.2.2]
  have hm : Measurable (fun z => F (atomLab ξ z)) :=
    hF.comp (measurable_atomLab.comp (measurable_const.prodMk measurable_id))
  rw [integral_dirac' _ _ hm.stronglyMeasurable, sheetInverse_of_mem hr hξ]
  rfl


section GraphNorm

open TagLift (sq measurable_sq norm_Lp_sq)
open private integral_sq_lt_top from Ginibre.Dyn.TagLift

private theorem lintegral_sq_restrict_of_ae_zero {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {m : Measure X} {B : Set X} (hB : MeasurableSet B)
    {f : X → E} (hf : ∀ᵐ x ∂m, x ∉ B → f x = 0) :
    (∫⁻ x in B, sq (f x) ∂m) = ∫⁻ x, sq (f x) ∂m := by
  rw [← lintegral_indicator hB]
  apply lintegral_congr_ae
  filter_upwards [hf] with x hx
  by_cases hxB : x ∈ B
  · rw [indicator_of_mem hxB]
  · rw [indicator_of_notMem hxB, hx hxB]
    simp [TagLift.sq]

/-- Graph data for two elements matched on a closed one-occurrence chart. The
almost-everywhere conditions specify the values and both marked gradient coordinates.
Each uses the measure of its own coordinate. -/
structure SheetCoordinates {a : ℂ} {r R : ℝ} (hr : r < R)
    (u : UnmarkedForm.FormSpace) (v : TaggedForm.FormSpace) : Prop where
  valueBase : ∀ᵐ ξ ∂mu, ξ ∉ KilledRows.isolationSheet a r R → UnmarkedForm.i u ξ = 0
  valueMark : ∀ᵐ q ∂Γ, q ∉ labSheet a r R → TaggedForm.i v q = 0
  valueMatch : (⇑(TaggedForm.i v)) =ᵐ[Γ.restrict (labSheet a r R)] (⇑(UnmarkedForm.i u) ∘ kappa)
  gradBase : ∀ᵐ p ∂particleMeasure mu, p.1 ∉ KilledRows.isolationSheet a r R → UnmarkedForm.grad u p = 0
  gradTag : ∀ᵐ q ∂Γ, q ∉ labSheet a r R → TaggedForm.tagDer v q = 0
  gradOther : ∀ᵐ p ∂Γsharp, p.1 ∉ labSheet a r R → TaggedForm.otherDer v p = 0
  tagMatch : (⇑(TaggedForm.tagDer v)) =ᵐ[Γ.restrict (labSheet a r R)]
    (fun q => UnmarkedForm.grad u (kappa q,q.1))
  otherMatch : (⇑(TaggedForm.otherDer v)) =ᵐ[Γsharp.restrict (Prod.fst ⁻¹' labSheet a r R)]
    (fun p => UnmarkedForm.grad u (kappa p.1,p.2))

/-- Once the two graph elements have been constructed, the sheet identities
give equality of the value, energy and form norms, with the ordinary factor 1/2. -/
theorem norm_and_energy_eq_of_sheetCoordinates {a : ℂ} {r R : ℝ} {hr : r < R}
    {u : UnmarkedForm.FormSpace} {v : TaggedForm.FormSpace} (h : SheetCoordinates (a := a) hr u v) :
    ‖TaggedForm.i v‖ = ‖UnmarkedForm.i u‖ ∧
      TaggedForm.E v v = UnmarkedForm.E u u ∧ ‖v‖ = ‖u‖ := by
  let K := KilledRows.isolationSheet a r R
  let U := labSheet a r R
  have hK : MeasurableSet K := (KilledRows.isClosed_isolationSheet a r R).measurableSet
  have hU : MeasurableSet U := (isClosed_labSheet a r R).measurableSet
  have hi : ‖TaggedForm.i v‖ = ‖UnmarkedForm.i u‖ := by
    have hv : ‖TaggedForm.i v‖ ^ 2 = ‖UnmarkedForm.i u‖ ^ 2 := by
      rw [norm_Lp_sq,norm_Lp_sq,← lintegral_sq_restrict_of_ae_zero hU h.valueMark,
        ← lintegral_sq_restrict_of_ae_zero hK h.valueBase]
      congr 1
      have hm : Measurable (fun ξ => sq (UnmarkedForm.i u ξ)) :=
        measurable_sq.comp (Lp.stronglyMeasurable _).measurable
      rw [← map_labSheet a hr,lintegral_map hm measurable_kappa]
      exact lintegral_congr_ae (h.valueMatch.fun_comp sq)
    nlinarith [norm_nonneg (TaggedForm.i v),norm_nonneg (UnmarkedForm.i u)]
  have hg : ‖UnmarkedForm.grad u‖ ^ 2 =
      ‖TaggedForm.tagDer v‖ ^ 2 + ‖TaggedForm.otherDer v‖ ^ 2 := by
    rw [norm_Lp_sq,norm_Lp_sq,norm_Lp_sq,← lintegral_sq_restrict_of_ae_zero (measurable_fst hK) h.gradBase,
      ← lintegral_sq_restrict_of_ae_zero hU h.gradTag,
      ← lintegral_sq_restrict_of_ae_zero (measurable_fst hU) h.gradOther]
    have hm : Measurable (fun p => sq (UnmarkedForm.grad u p)) :=
      measurable_sq.comp (Lp.stronglyMeasurable _).measurable
    rw [lintegral_sheet_particles hr hm]
    have ht := lintegral_congr_ae (h.tagMatch.fun_comp sq)
    have ho := lintegral_congr_ae (h.otherMatch.fun_comp sq)
    simp only [Function.comp_apply] at ht ho
    rw [← ht, ← ho, ENNReal.toReal_add]
    · rw [lintegral_sq_restrict_of_ae_zero hU h.gradTag]
      exact (integral_sq_lt_top (Lp.memLp (TaggedForm.tagDer v))).ne
    · rw [lintegral_sq_restrict_of_ae_zero (measurable_fst hU) h.gradOther]
      exact (integral_sq_lt_top (Lp.memLp (TaggedForm.otherDer v))).ne
  have hE : TaggedForm.E v v = UnmarkedForm.E u u := by
    rw [TaggedForm.E_apply,UnmarkedForm.E_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,hg]
  refine ⟨hi,hE,?_⟩
  have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      TaggedForm.graph_inner,UnmarkedFormAux.graph_inner,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hi,hE]
  nlinarith [norm_nonneg v,norm_nonneg u]

end GraphNorm

section LevelZero

open private weighted_Lp_limit from Ginibre.Dyn.TaggedFormCalculus

/-- The closed marked derivative vanishes, in both coordinates, on the zero level.
The approximating scalar functions preserve zero, as required on the infinite Campbell space. -/
theorem marked_grad_zero_on_level_zero (u : TaggedForm.FormSpace) :
    (∀ᵐ q ∂Γ, TaggedForm.i u q = 0 → TaggedForm.tagDer u q = 0) ∧
    (∀ᵐ p ∂Γsharp, TaggedForm.i u p.1 = 0 → TaggedForm.otherDer u p = 0) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let ψ (s : ℝ) := s * b s
  have hψ : ContDiff ℝ ∞ ψ := contDiff_id.mul b.contDiff
  have hψc : HasCompactSupport ψ := b.hasCompactSupport.mul_left
  have hψd := hψ.continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := hψd.bounded_above_of_compact_support hψc.deriv
  let M : ℝ≥0 := ⟨C,(norm_nonneg _).trans (hC 0)⟩
  have hψ₀ : deriv ψ 0 = 1 := by
    have h := (hasDerivAt_id (0 : ℝ)).mul
      ((b.contDiff (n := 1)).differentiable (by norm_num) 0).hasDerivAt
    have hb : b 0 = 1 := b.one_of_mem_closedBall (by norm_num [b])
    have he := h.deriv
    change deriv ψ 0 = 1 * b 0 + 0 * deriv b 0 at he
    simpa only [hb,mul_zero,zero_mul,one_mul,add_zero] using he
  have hψz {s : ℝ} (hs : 2 < ‖s‖) : deriv ψ s = 0 := by
    apply deriv_of_notMem_tsupport
    intro h
    have hsupp : tsupport ψ ⊆ tsupport b := tsupport_mul_subset_right
    have hm := hsupp h
    rw [b.tsupport_eq] at hm
    exact (not_le_of_gt hs) (by simpa [b,Metric.mem_closedBall,dist_zero_right] using hm)
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let φ (n : ℕ) (s : ℝ) := ε n * ψ (s / ε n)
  have hφ (n : ℕ) : ContDiff ℝ ∞ (φ n) :=
    contDiff_const.mul (hψ.comp (contDiff_id.div_const _))
  have h0 (n : ℕ) : φ n 0 = 0 := by simp [φ,ψ]
  have hd (n : ℕ) (s : ℝ) : deriv (φ n) s = deriv ψ (s / ε n) := by
    have h := (((hψ.differentiable (by simp) (s / ε n)).hasDerivAt).comp s
      ((hasDerivAt_id s).div_const (ε n))).const_mul (ε n)
    have he := h.deriv
    change deriv (φ n) s = _ at he
    rw [he]
    field_simp [(hε n).ne']
  have hb (n : ℕ) (s : ℝ) : ‖deriv (φ n) s‖ ≤ M := hd n s ▸ hC _
  choose v hv ht ho using fun n => TaggedFormCalculus.smooth_chain_rule u (hφ n) (h0 n) (hb n)
  let b₀ (s : ℝ) : ℝ := if s = 0 then 1 else 0
  have hb₀ : Measurable b₀ := measurable_const.ite (measurableSet_singleton 0) measurable_const
  have hlim (s : ℝ) : Tendsto (fun n => deriv (φ n) s) atTop (𝓝 (b₀ s)) := by
    by_cases hs : s = 0
    · simp only [hd,hs,zero_div,hψ₀,b₀,ite_true]
      exact tendsto_const_nhds
    · have hM : 0 < ‖s‖ := norm_pos_iff.mpr hs
      have hh : Tendsto (fun n => ε n * 2) atTop (𝓝 0) := by simpa using hεt.mul_const 2
      have he : (fun n => deriv (φ n) s) =ᶠ[atTop] fun _ => 0 :=
        (hh.eventually_lt_const hM).mono fun n hn => by
          change deriv (φ n) s = 0
          rw [hd]
          apply hψz
          rw [Real.norm_eq_abs,abs_div,abs_of_pos (hε n)]
          exact (lt_div_iff₀ (hε n)).mpr (by simpa [mul_comm,← Real.norm_eq_abs] using hn)
      simpa only [b₀,hs,ite_false] using tendsto_const_nhds.congr' he.symm
  have hφt (s : ℝ) : Tendsto (fun n => φ n s) atTop (𝓝 0) := by
    by_cases hs : s = 0
    · simpa only [hs,h0] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))
    · have hh : Tendsto (fun n => ε n * 2) atTop (𝓝 0) := by simpa using hεt.mul_const 2
      refine tendsto_const_nhds.congr' ((hh.eventually_lt_const (norm_pos_iff.mpr hs)).mono fun n hn => ?_)
      have he : s / ε n ∉ tsupport b := by
        rw [b.tsupport_eq]
        intro h
        have hnorm : ‖s / ε n‖ ≤ 2 := by simpa [b,Metric.mem_closedBall,dist_zero_right] using h
        rw [Real.norm_eq_abs,abs_div,abs_of_pos (hε n)] at hnorm
        exact (not_le_of_gt hn) (by rw [mul_comm,Real.norm_eq_abs]; exact (div_le_iff₀ (hε n)).mp hnorm)
      simp [φ,ψ,image_eq_zero_of_notMem_tsupport he]
  let i := TaggedForm.i
  let tu := TaggedForm.tagDer u
  let ou := TaggedForm.otherDer u
  let val : Lab → ℝ := i u
  have hm : Measurable val := (Lp.stronglyMeasurable _).measurable
  have hnm : 1 ≤ (max 1 M : ℝ≥0) := le_max_left _ _
  have hLip (n : ℕ) : LipschitzWith M (φ n) :=
    lipschitzWith_of_nnnorm_deriv_le ((hφ n).differentiable (by simp)) (hb n)
  have hmv (n : ℕ) : MemLp (fun q => φ n (val q)) 2 Γ :=
    (hLip n).comp_memLp (h0 n) (Lp.memLp (i u))
  have hV : Tendsto (fun n => i (v n)) atTop (𝓝 0) := by
    have he (n : ℕ) : i (v n) = (hmv n).toLp _ :=
      Lp.ext ((hv n).trans (MemLp.coeFn_toLp (hmv n)).symm)
    simp only [he]
    change Tendsto (fun n => (hmv n).toLp _) atTop (𝓝 ((MemLp.zero : MemLp (0 : Lab → ℝ) 2 Γ).toLp 0))
    refine tendsto_toLp_of_dominated hmv MemLp.zero ((Lp.memLp (i u)).norm.const_smul (M : ℝ))
      (fun n => ae_of_all _ fun q => ?_) (ae_of_all _ fun q => hφt (val q))
    have he := (hLip n).norm_sub_le (val q) 0
    rw [h0 n,sub_zero,sub_zero] at he
    change ‖φ n (val q) - 0‖ ≤ ‖(M : ℝ) * ‖val q‖‖
    rw [sub_zero,Real.norm_of_nonneg (mul_nonneg M.coe_nonneg (norm_nonneg _))]
    exact he

  have hb₁ (s : ℝ) : ‖b₀ s‖ ≤ (max 1 M : ℝ≥0) := by
    by_cases hs : s = 0
    · simpa only [b₀,hs,ite_true,norm_one] using (show (1 : ℝ) ≤ ↑(max 1 M) by exact_mod_cast hnm)
    · simp [b₀,hs]
  have hbt (n : ℕ) (s : ℝ) : ‖deriv (φ n) s‖ ≤ (max 1 M : ℝ≥0) :=
    (hb n s).trans (by exact_mod_cast le_max_right (1 : ℝ≥0) M)
  obtain ⟨T,hT,hTlim⟩ := weighted_Lp_limit
    (fun n => ((hφ n).continuous_deriv (by simp)).measurable.comp hm)
    (hb₀.comp hm) (fun n q => hbt n (val q)) (fun q => hb₁ (val q))
    (ae_of_all _ fun q => hlim (val q)) (tendsto_const_nhds (x := tu)) ht
  have hp : Measurable (val ∘ (Prod.fst : PointedLab → Lab)) := hm.comp measurable_fst
  obtain ⟨O,hO,hOlim⟩ := weighted_Lp_limit
    (fun n => ((hφ n).continuous_deriv (by simp)).measurable.comp hp)
    (hb₀.comp hp) (fun n q => hbt n (val q.1)) (fun q => hb₁ (val q.1))
    (ae_of_all _ fun q => hlim (val q.1)) (tendsto_const_nhds (x := ou)) ho
  have hgraph : ((0 : LabH),T,O) ∈ labGraph.topologicalClosure :=
    labGraph.isClosed_topologicalClosure.mem_of_tendsto (hV.prodMk_nhds (hTlim.prodMk_nhds hOlim))
      (Eventually.of_forall fun n => TaggedForm.T_graph ▸ TaggedForm.triple_mem_graph (v n))
  let w := TaggedForm.ofGraph (0,T,O) hgraph
  have hw : w = 0 := TaggedForm.i_injective (by rw [TaggedForm.i_ofGraph,map_zero])
  have hT0 : T = 0 := by
    have h := congrArg TaggedForm.tagDer hw
    rwa [TaggedForm.tagDer_ofGraph,map_zero] at h
  have hO0 : O = 0 := by
    have h := congrArg TaggedForm.otherDer hw
    rwa [TaggedForm.otherDer_ofGraph,map_zero] at h
  constructor
  · rw [hT0] at hT
    filter_upwards [hT,Lp.coeFn_zero ℂ 2 Γ] with q hq hz he
    simpa only [hz,b₀,he,ite_true,one_smul,Pi.zero_apply, Function.comp_apply, val, i, tu, ou] using hq.symm
  · rw [hO0] at hO
    filter_upwards [hO,Lp.coeFn_zero ℂ 2 Γsharp] with q hq hz he
    simpa only [hz,b₀,he,ite_true,one_smul,Pi.zero_apply, Function.comp_apply, val, i, tu, ou] using hq.symm

end LevelZero

section PartDomain

open Ginibre.Dirichlet

/-- Borel QC versions of elements of the actual marked form.
Density here is in the marked form norm. -/
theorem markedQRep (u : TaggedForm.FormSpace) :
    ∃ g : Lab → ℝ, TaggedForm.markedForm.IsQRep (TaggedForm.i u) g := by
  apply TaggedForm.markedForm.exists_qrep TaggedFormCalculus.markedForm_isDirichlet _ u
  refine (TaggedForm.denseRange_coreEmbed).mono ?_
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨f.val,TaggedCutoff.continuous_of_mem_LabTensor f.property.1⟩,?_⟩
  exact TaggedForm.i_coreEmbed f ▸ MemLp.coeFn_toLp f.property.2.1

/-- The marked part space of a closed sheet is the supported space of the
pinned marked form, equivalently the space of QC versions vanishing q.e. off the sheet. -/
theorem marked_supported_iff_qe_zero {U : Set Lab} (hU : IsClosed U)
    {u : TaggedForm.FormSpace} {g : Lab → ℝ} (hg : TaggedForm.markedForm.IsQRep (TaggedForm.i u) g) :
    u ∈ TaggedForm.markedForm.supportedSpace U ↔
      TaggedForm.markedForm.cap {q | q ∉ U ∧ g q ≠ 0} = 0 := by
  let F := TaggedForm.markedForm
  constructor
  · intro h
    change ∀ᵐ q ∂Γ, q ∉ U → TaggedForm.i u q = 0 at h
    have hz : ∀ᵐ q ∂Γ.restrict Uᶜ, g q = 0 :=
      (ae_restrict_iff' hU.isOpen_compl.measurableSet).mpr (by
        filter_upwards [h,hg.2.2] with q h₁ h₂ hq
        exact h₂.symm.trans (h₁ hq))
    have hn := F.quasiContinuous_nonneg_qe_on_open hU.isOpen_compl hg.2.1
      (hz.mono fun _ e => e.ge)
    have hp := F.quasiContinuous_nonneg_qe_on_open hU.isOpen_compl
      (ClosedForm.QuasiContinuous.neg F hg.2.1)
      (hz.mono fun q e => by simp [e] : ∀ᵐ q ∂Γ.restrict Uᶜ, 0 ≤ (-g) q)
    have hsub : {q | q ∉ U ∧ g q ≠ 0} ⊆ {q | q ∈ Uᶜ ∧ g q < 0} ∪ {q | q ∈ Uᶜ ∧ (-g) q < 0} := by
      rintro q ⟨hu,he⟩
      rcases lt_or_gt_of_ne he with hl | hh
      · exact Or.inl ⟨hu,hl⟩
      · exact Or.inr ⟨hu,neg_lt_zero.mpr hh⟩
    apply le_antisymm _ bot_le
    exact (F.cap_mono hsub).trans ((F.cap_union_le TaggedFormCalculus.markedForm_isDirichlet _ _).trans
      (by rw [hn,hp,zero_add]; exact le_rfl))
  · intro h
    have hn : Γ {q | q ∉ U ∧ g q ≠ 0} = 0 :=
      le_antisymm ((F.measure_le_cap _).trans h.le) bot_le
    have hh : ∀ᵐ q ∂Γ, ¬ (q ∉ U ∧ g q ≠ 0) := ae_iff.mpr (by simpa using hn)
    change ∀ᵐ q ∂Γ, q ∉ U → TaggedForm.i u q = 0
    filter_upwards [hh,hg.2.2] with q h₁ h₂ hq
    exact h₂.trans (by by_contra! hg; exact h₁ ⟨hq,hg⟩)

/-- For actual form vectors supported on the two sheets, the three inside-chart
identities suffice for energy equality. Zero derivatives off the sheet follow from
the level-set calculus on the two pinned forms. -/
theorem sheet_norm_energy_of_supported {a : ℂ} {r R : ℝ} {hr : r < R}
    {u : UnmarkedForm.FormSpace} {v : TaggedForm.FormSpace}
    (hu : u ∈ GinForm.ginForm.supportedSpace (KilledRows.isolationSheet a r R))
    (hv : v ∈ TaggedForm.markedForm.supportedSpace (labSheet a r R))
    (hi : (⇑(TaggedForm.i v)) =ᵐ[Γ.restrict (labSheet a r R)] (⇑(UnmarkedForm.i u) ∘ kappa))
    (ht : (⇑(TaggedForm.tagDer v)) =ᵐ[Γ.restrict (labSheet a r R)]
      (fun q => UnmarkedForm.grad u (kappa q,q.1)))
    (ho : (⇑(TaggedForm.otherDer v)) =ᵐ[Γsharp.restrict (Prod.fst ⁻¹' labSheet a r R)]
      (fun p => UnmarkedForm.grad u (kappa p.1,p.2))) :
    ‖TaggedForm.i v‖ = ‖UnmarkedForm.i u‖ ∧
      TaggedForm.E v v = UnmarkedForm.E u u ∧ ‖v‖ = ‖u‖ := by
  apply norm_and_energy_eq_of_sheetCoordinates (hr := hr)
  refine ⟨hu,hv,hi,?_,?_,?_,ht,ho⟩
  · have he : ∀ᵐ ξ ∂mu, ξ ∉ KilledRows.isolationSheet a r R → UnmarkedForm.i u ξ = 0 := hu
    have he' : ∀ᵐ p ∂particleMeasure mu, p.1 ∉ KilledRows.isolationSheet a r R →
        UnmarkedForm.i u p.1 = 0 := Measure.ae_compProd_of_ae_fst confKernel
      (((KilledRows.isClosed_isolationSheet a r R).measurableSet.compl).imp
        (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable measurable_const)) he
    have h0 : ∀ᵐ p ∂particleMeasure mu, UnmarkedForm.i u p.1 = 0 → UnmarkedForm.grad u p = 0 := by
      simpa only [UnmarkedForm.i_ofDomain,UnmarkedForm.grad_ofDomain,UnmarkedForm.ofDomain_toDomain]
        using (show ∀ᵐ p ∂particleMeasure mu, UnmarkedForm.i (UnmarkedForm.ofDomain
          (UnmarkedForm.toDomain u)) p.1 = 0 → UnmarkedForm.grad
          (UnmarkedForm.ofDomain (UnmarkedForm.toDomain u)) p = 0 from
            by simpa only [UnmarkedForm.i_ofDomain,UnmarkedForm.grad_ofDomain] using
              FormCalculus.level_grad_zero (UnmarkedForm.toDomain u) 0)
    filter_upwards [he',h0] with p h₁ h₂ hp
    exact h₂ (h₁ hp)
  · filter_upwards [show ∀ᵐ q ∂Γ, q ∉ labSheet a r R → TaggedForm.i v q = 0 from hv,
      (marked_grad_zero_on_level_zero v).1] with q h₁ h₂ hq
    exact h₂ (h₁ hq)
  · have h := TaggedFormCalculus.ae_lift_lab_fst
      (show ∀ᵐ q ∂Γ, q ∉ labSheet a r R → TaggedForm.i v q = 0 from hv)
    filter_upwards [h,(marked_grad_zero_on_level_zero v).2] with p h₁ h₂ hp
    exact h₂ (h₁ hp)

end PartDomain

section SupportedPush

open private integrable_conf_of_bounded_support from Ginibre.Dyn.TagLift
open TagLift (sq measurable_sq)
open private integral_sq_lt_top memLp_of_integral_sq_lt_top from Ginibre.Dyn.TagLift

variable {a : ℂ} {r R : ℝ}

private theorem tagGrad_zero_off_sheet {F : Lab → ℝ}
    (hF : ∀ q ∉ labSheet a r R, F q = 0) {q : Lab} (hq : q ∉ labSheet a r R) :
    tagGrad F q = 0 := by
  have hc : Continuous (fun h : ℂ => (q.1+h,q.2)) :=
    (continuous_const.add continuous_id).prodMk continuous_const
  have he : (fun h : ℂ => F (q.1+h,q.2)) =ᶠ[𝓝 0] (fun _ => 0) := by
    have hh : ∀ᶠ h in 𝓝 (0 : ℂ), (q.1+h,q.2) ∈ (labSheet a r R)ᶜ :=
      (hc.tendsto 0).eventually ((isClosed_labSheet a r R).isOpen_compl.mem_nhds (by simpa using hq))
    exact hh.mono fun h hh => hF _ hh
  unfold tagGrad gradient
  rw [he.fderiv_eq]
  simp

private theorem otherGrad_zero_off_sheet {F : Lab → ℝ}
    (hF : ∀ q ∉ labSheet a r R, F q = 0) {q : Lab} (hq : q ∉ labSheet a r R)
    {z : ℂ} (hz : 1 ≤ q.2.toMeasure {z}) :
    otherGrad F (q,z) = 0 := by
  let g (h : ℂ) : Lab := (q.1,GinInst.kin.move (q.2,z) h)
  have hm (h : ℂ) : (g h).2 = kappa (z+h,eraseAt q.2 z) := rfl
  have hc : Continuous g :=
    continuous_const.prodMk (continuous_kappa.comp ((continuous_const.add continuous_id).prodMk continuous_const))
  have h0 : g 0 = q := by
    refine Prod.ext ?_ ?_
    · rfl
    rw [hm,add_zero]
    exact kappa_atomLab hz
  have he : F ∘ g =ᶠ[𝓝 0] (fun _ => 0) :=
    ((hc.tendsto 0).eventually (h0 ▸ (isClosed_labSheet a r R).isOpen_compl.mem_nhds hq)).mono fun h hh =>
      hF _ hh
  change gradient (F ∘ g) 0 = 0
  unfold gradient
  rw [he.fderiv_eq]
  simp

private theorem one_le_residual_after_erase {ξ : Conf} {z : ℂ} (hz : 1 ≤ ξ.toMeasure {z}) :
    ∀ᵐ x ∂(eraseAt ξ z).toMeasure, 1 ≤ (eraseAt ξ x).toMeasure {z} := by
  filter_upwards [atom_ae (eraseAt ξ z)] with x hx
  have he := erase_reinsert_comm (q := (z, eraseAt ξ z)) hx
  change eraseAt (kappa (atomLab ξ z)) x = kappa (z,eraseAt (eraseAt ξ z) x) at he
  rw [kappa_atomLab hz] at he
  rw [he]
  change 1 ≤ ((eraseAt (eraseAt ξ z) x).toMeasure + Measure.dirac z) {z}
  simp [Measure.add_apply]

theorem push_zero_off_sheet (hr : r < R) {F : Lab → ℝ}
    (hF : ∀ q ∉ labSheet a r R, F q = 0) {ξ : Conf}
    (hξ : ξ ∉ KilledRows.isolationSheet a r R) : push F ξ = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [atom_ae ξ] with x hx
  exact hF _ (fun hm => hξ (kappa_atomLab hx ▸ kappa_mem_sheet hr hm))

theorem particleGrad_push_zero_off_sheet (hr : r < R) {F : Lab → ℝ} (hF : F ∈ LabTensor)
    (hFs : ∀ q ∉ labSheet a r R, F q = 0) {ξ : Conf}
    (hξ : ξ ∉ KilledRows.isolationSheet a r R) {z : ℂ} (hz : 1 ≤ ξ.toMeasure {z}) :
    particleGrad (push F) (ξ,z) = 0 := by
  have hnot {x : ℂ} (hx : 1 ≤ ξ.toMeasure {x}) : atomLab ξ x ∉ labSheet a r R :=
    fun hm => hξ (kappa_atomLab hx ▸ kappa_mem_sheet hr hm)
  rw [particleGrad_push hF hz,tagGrad_zero_off_sheet hFs (hnot hz),zero_add]
  apply integral_eq_zero_of_ae
  have hle : (eraseAt ξ z).toMeasure ≤ ξ.toMeasure :=
    (eraseAt_add ξ z hz).symm ▸ Measure.le_add_right le_rfl
  filter_upwards [ae_mono hle (atom_ae ξ),one_le_residual_after_erase hz] with x hx hx'
  exact otherGrad_zero_off_sheet hFs (hnot hx) hx'

private theorem restrict_kappa_sheet {q : Lab} (hq : q ∈ labSheet a r R) (hr : r < R) :
    (kappa q).toMeasure.restrict (Metric.ball a R) = Measure.dirac q.1 := by
  classical
  change (q.2.toMeasure + Measure.dirac q.1).restrict (Metric.ball a R) = _
  rw [Measure.restrict_add,Measure.restrict_eq_zero.mpr hq.2,zero_add,restrict_dirac,
    ite_eq_left (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hq.1).trans_lt hr))]

theorem particleGrad_push_tag (hr : r < R) {F : Lab → ℝ} (hF : F ∈ LabTensor)
    (hFs : ∀ q ∉ labSheet a r R, F q = 0) {q : Lab} (hq : q ∈ labSheet a r R) :
    particleGrad (push F) (kappa q,q.1) = tagGrad F q := by
  have htag : 1 ≤ (kappa q).toMeasure {q.1} := by
    change 1 ≤ (q.2.toMeasure + Measure.dirac q.1) {q.1}
    simp [Measure.add_apply]
  rw [particleGrad_push hF htag,atomLab_kappa]
  suffices hzero : (∫ x, otherGrad F (atomLab (kappa q) x,q.1) ∂(eraseAt (kappa q) q.1).toMeasure) = 0 by
    rw [hzero,add_zero]
  apply integral_eq_zero_of_ae
  have hnull : ∀ᵐ x ∂(eraseAt (kappa q) q.1).toMeasure, x ∉ Metric.ball a R := by
    rw [kappa,erase_addDirac_self]
    apply ae_iff.mpr
    simpa only [not_not, ofPred_mem_eq] using hq.2
  filter_upwards [hnull,one_le_residual_after_erase htag] with x hx hres
  apply otherGrad_zero_off_sheet hFs _ hres
  intro hm
  exact hx (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hm.1).trans_lt hr))

theorem particleGrad_push_residual (hr : r < R) {F : Lab → ℝ} (hF : F ∈ LabTensor)
    (hFs : ∀ q ∉ labSheet a r R, F q = 0) {q : Lab} (hq : q ∈ labSheet a r R)
    {z : ℂ} (hz : 1 ≤ q.2.toMeasure {z}) :
    particleGrad (push F) (kappa q,z) = otherGrad F (q,z) := by
  have hzout : z ∉ Metric.ball a R := by
    intro h
    have hle := (measure_mono (μ := q.2.toMeasure) (show {z} ⊆ Metric.ball a R from singleton_subset_iff.mpr h))
    rw [hq.2] at hle
    exact (by norm_num : ¬(1 : ℝ≥0∞) ≤ 0) (hz.trans hle)
  have hbig : 1 ≤ (kappa q).toMeasure {z} := by
    change 1 ≤ (q.2.toMeasure + Measure.dirac q.1) {z}
    exact hz.trans (Measure.le_add_right le_rfl _)
  rw [particleGrad_push hF hbig,tagGrad_zero_off_sheet hFs (fun hm =>
    hzout (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hm.1).trans_lt hr))),zero_add]
  have he : ∀ᵐ x ∂(eraseAt (kappa q) z).toMeasure, x ∉ Metric.ball a R →
      otherGrad F (atomLab (kappa q) x,z) = 0 := by
    filter_upwards [one_le_residual_after_erase hbig] with x hres hx
    apply otherGrad_zero_off_sheet hFs _ hres
    intro hm
    exact hx (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hm.1).trans_lt hr))
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero he]
  have hrestrict :
      (eraseAt (kappa q) z).toMeasure.restrict (Metric.ball a R) = Measure.dirac q.1 := by
    have hre := congrArg (fun m : Measure ℂ => m.restrict (Metric.ball a R))
      (eraseAt_add (kappa q) z hbig)
    classical
    rw [Measure.restrict_add,restrict_dirac,ite_eq_right hzout,add_zero] at hre
    exact hre.symm.trans (restrict_kappa_sheet hq hr)
  rw [hrestrict,integral_dirac,atomLab_kappa]

/-- Exact unweighted square-integral identities for the single-sheet occurrence sum. -/
theorem push_sheet_lintegrals (hr : r < R) {F : Lab → ℝ} (hF : F ∈ LabTensor)
    (hs : ∀ q ∉ labSheet a r R, F q = 0) :
    (∫⁻ ξ, sq (push F ξ) ∂mu) = (∫⁻ q, sq (F q) ∂Γ) ∧
    (∫⁻ p, sq (particleGrad (push F) p) ∂particleMeasure mu) =
      (∫⁻ q, sq (tagGrad F q) ∂Γ) + (∫⁻ p, sq (otherGrad F p) ∂Γsharp) := by
  let K := KilledRows.isolationSheet a r R
  let U := labSheet a r R
  have hK : MeasurableSet K := (KilledRows.isClosed_isolationSheet a r R).measurableSet
  have hU : MeasurableSet U := (isClosed_labSheet a r R).measurableSet
  have hcore := push_mem_Csector hF
  have hb (q : Lab) (hq : q ∈ U) : push F (kappa q) = F q := by
    rw [push_eq_sheetInverse hr (measurable_of_mem_LabTensor hF) hs (kappa_mem_sheet hr hq),
      sheetInverse_kappa hr hq]
  constructor
  · rw [← lintegral_sq_restrict_of_ae_zero hK
      (ae_of_all _ fun ξ hξ => push_zero_off_sheet hr hs hξ),
      ← map_labSheet a hr]
    have hm : Measurable (fun ξ => sq (push F ξ)) := measurable_sq.comp hcore.1
    rw [lintegral_map hm measurable_kappa]
    have he : (∫⁻ q in U, sq (push F (kappa q)) ∂Γ) = ∫⁻ q in U, sq (F q) ∂Γ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hU] with q hq
      rw [hb q hq]
    rw [he]
    exact lintegral_sq_restrict_of_ae_zero hU (ae_of_all _ hs)
  · have hZ : ∀ᵐ p ∂particleMeasure mu, p.1 ∉ K →
        particleGrad (push F) p = 0 := by
      have hpred : MeasurableSet {p : Conf × ℂ | 1 ≤ p.1.toMeasure {p.2}} := by
        simpa using (AtomBranches.isClosed_singleton_ge 1).measurableSet
      have he : ∀ᵐ p ∂particleMeasure mu, 1 ≤ p.1.toMeasure {p.2} :=
        (Measure.ae_compProd_iff hpred).2 (ae_of_all _ fun ξ => by simp only [confKernel_apply]; exact atom_ae ξ)
      filter_upwards [he] with p hp hpk
      exact particleGrad_push_zero_off_sheet hr hF hs hpk hp
    have hm : Measurable (fun p => sq (particleGrad (push F) p)) :=
      measurable_sq.comp (particleGrad_measurable hcore)
    rw [← lintegral_sq_restrict_of_ae_zero (measurable_fst hK) hZ,
      lintegral_sheet_particles hr hm]
    have he : (∫⁻ q in U, sq (particleGrad (push F) (kappa q,q.1)) ∂Γ) =
        ∫⁻ q in U, sq (tagGrad F q) ∂Γ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hU] with q hq
      rw [particleGrad_push_tag hr hF hs hq]
    have ho : (∫⁻ p in Prod.fst ⁻¹' U, sq (particleGrad (push F) (kappa p.1,p.2)) ∂Γsharp) =
        ∫⁻ p in Prod.fst ⁻¹' U, sq (otherGrad F p) ∂Γsharp := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurable_fst hU),
        ae_restrict_of_ae MarkedWindowBounds.ae_residual_atom] with p hp hres
      rw [particleGrad_push_residual hr hF hs hp hres]
    rw [he,ho]
    have hz : ∀ᵐ p ∂Γsharp, p.1 ∉ U → otherGrad F p = 0 := by
      filter_upwards [MarkedWindowBounds.ae_residual_atom] with p hp hu
      exact otherGrad_zero_off_sheet hs hu hp
    rw [lintegral_sq_restrict_of_ae_zero hU (ae_of_all _ fun q hq => tagGrad_zero_off_sheet hs hq),
      lintegral_sq_restrict_of_ae_zero (measurable_fst hU) hz]

/-- A raw marked core function supported on a closed one-occurrence sheet
pushes down into the finite-energy unmarked core. -/
theorem push_mem_D0_of_sheet (hr : r < R) (F : LabD0)
    (hs : ∀ q ∉ labSheet a r R, F.val q = 0) : push F.val ∈ D0 mu := by
  have hcore := push_mem_Csector F.property.1
  have ⟨hv,hg⟩ := push_sheet_lintegrals hr F.property.1 hs
  refine ⟨hcore,memLp_of_integral_sq_lt_top hcore.1.aestronglyMeasurable ?_,
    memLp_of_integral_sq_lt_top (particleGrad_measurable hcore).aestronglyMeasurable ?_⟩
  · exact hv ▸ integral_sq_lt_top F.property.2.1
  · rw [hg]
    exact ENNReal.add_lt_top.mpr
      ⟨integral_sq_lt_top F.property.2.2.1,integral_sq_lt_top F.property.2.2.2⟩

private theorem toLp_norm_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {m : Measure X} {f : X → E} (hf : MemLp f 2 m) :
    ‖hf.toLp f‖ ^ 2 = (∫⁻ x, sq (f x) ∂m).toReal := by
  rw [TagLift.norm_Lp_sq]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- The supported raw graph pushdown preserves the value and energy norms. -/
theorem push_to_core_norms (hr : r < R) (F : LabD0)
    (hs : ∀ q ∉ labSheet a r R, F.val q = 0) :
    let G : D0Subtype mu := ⟨push F.val,push_mem_D0_of_sheet hr F hs⟩
    ‖UnmarkedForm.coreEmbed G‖ = ‖TaggedForm.coreEmbed F‖ ∧
      ‖UnmarkedCore.value G‖ = ‖TaggedCore.value F‖ ∧
      UnmarkedForm.E (UnmarkedForm.coreEmbed G) (UnmarkedForm.coreEmbed G) =
        TaggedForm.E (TaggedForm.coreEmbed F) (TaggedForm.coreEmbed F) := by
  let G : D0Subtype mu := ⟨push F.val,push_mem_D0_of_sheet hr F hs⟩
  have ⟨hv,hg⟩ := push_sheet_lintegrals hr F.property.1 hs
  have hv' : ‖UnmarkedCore.value G‖ ^ 2 = ‖TaggedCore.value F‖ ^ 2 :=
    (toLp_norm_sq G.property.2.1).trans
      ((congrArg ENNReal.toReal hv).trans (toLp_norm_sq F.property.2.1).symm)
  have hs' : ‖UnmarkedCore.value G‖ = ‖TaggedCore.value F‖ := by
    nlinarith [norm_nonneg (UnmarkedCore.value G),norm_nonneg (TaggedCore.value F)]
  have hg' : ‖gradClass G‖ ^ 2 = ‖tagClass F‖ ^ 2 + ‖otherClass F‖ ^ 2 := by
    change ‖G.property.2.2.toLp _‖ ^ 2 = ‖F.property.2.2.1.toLp _‖ ^ 2 + ‖F.property.2.2.2.toLp _‖ ^ 2
    rw [toLp_norm_sq,toLp_norm_sq,toLp_norm_sq,hg,ENNReal.toReal_add
      (integral_sq_lt_top F.property.2.2.1).ne (integral_sq_lt_top F.property.2.2.2).ne]
  have hE : UnmarkedForm.E (UnmarkedForm.coreEmbed G) (UnmarkedForm.coreEmbed G) =
      TaggedForm.E (TaggedForm.coreEmbed F) (TaggedForm.coreEmbed F) := by
    rw [UnmarkedForm.E_apply,TaggedForm.E_apply,UnmarkedForm.grad_coreEmbed,TaggedForm.tagDer_coreEmbed,
      TaggedForm.otherDer_coreEmbed,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,hg']
  refine ⟨?_,hs',hE⟩
  have he : ‖UnmarkedForm.coreEmbed G‖ ^ 2 = ‖TaggedForm.coreEmbed F‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,UnmarkedFormAux.graph_inner,
      TaggedForm.graph_inner,UnmarkedForm.i_coreEmbed,TaggedForm.i_coreEmbed,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hv',hE]
  nlinarith [norm_nonneg (UnmarkedForm.coreEmbed G),norm_nonneg (TaggedForm.coreEmbed F)]

end SupportedPush

end

end Ginibre.Dyn.MarkedCharts
